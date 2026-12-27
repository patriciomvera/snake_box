import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H3_R1_H2_R1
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
private def s13868 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 120956211920916) (lf 57349) (lf 57349)) (lf 8929061901273685835922) (lf 15503777959) (lf 109964249595968)) (node (node (lf 13624270987) (lf 129753781469226) (lf 13624270987) (lf 13624270987)) (lf 97926681079912863791333380) (lf 134156258083004) (lf 79172890951696)) (node (node (lf 46732801187861) (lf 120960775323736) (lf 46732801187861) (lf 46732801187861)) (lf 130306960629957) (lf 3359055) (lf 112155286831132)) (node (lf 1368227) (lf 66526426882073) (lf 89619862126608) (lf 8053850196))) (node (node (node (lf 7158066364012550996100) (lf 8707836061681529323540) (lf 7158066364012550996100) (lf 7158066364012550996100)) (lf 134702322573477) (lf 1941613) (lf 927853686511222860)) (node (node (lf 918813498284261508) (lf 1605700) (lf 918813498284261508) (lf 918813498284261508)) (lf 8486466157489704943750) (lf 3490065) (lf 98961684070424)) (node (lf 13745439023113) (lf 13893189774) (lf 3490145) (lf 119853210615836)) (node (lf 11208532105) (lf 121510733439179) (lf 13087211544) (lf 134149546344456))) (node (node (node (lf 11074183301) (lf 134151425392676) (lf 11074183301) (lf 11074183301)) (lf 1531963) (lf 7852679219) (lf 13087146068)) (node (node (lf 1187857) (lf 118761349382226) (lf 1187857) (lf 1187857)) (lf 972888033719779464) (lf 3260709) (lf 109959216431128)) (node (lf 51129237020685) (lf 51132995624981) (lf 3178869) (lf 963869282746941492)) (node (lf 4093992997) (lf 14832853197) (lf 13087014940) (lf 8117333081340843999244))) (node (node (node (lf 9740205138888510980100) (lf 9003074047650059616292) (lf 9740205138888510980100) (lf 9740205138888510980100)) (lf 4094074909) (lf 8121147447) (lf 927820693310210064)) (node (node (lf 5570453523) (lf 115461874925636) (lf 5570453523) (lf 5570453523)) (lf 8634058124478159274122) (lf 3408193) (lf 810743593928343580)) (node (lf 87971266216078) (lf 119311441748119) (lf 107212047581200) (lf 963880277863219272)) (node (lf 11745419407) (lf 1990819) (lf 107214061633582) (lf 111060070252556)))) (node (node (node (node (lf 155659) (lf 7969876226739257507860) (lf 155659) (lf 155659)) (lf 64325524299827) (lf 66528037642313) (lf 113262784528448)) (node (node (lf 7453250302387237781643) (lf 134152364916786) (lf 7453250302387237781643) (lf 7453250302387237781643)) (lf 112163609419970) (lf 3187075) (lf 109955994845208)) (node (node (lf 98966046916740) (lf 129757942218856) (lf 98966046916740) (lf 98966046916740)) (lf 1062970472097464516) (lf 3227987) (lf 7516717084)) (node (lf 10773348927598900822020) (lf 66526426865737) (lf 107212048367632) (lf 76974940848136))) (node (node (node (lf 4630585349) (lf 91270471270436) (lf 4630585349) (lf 4630585349)) (lf 134702859460757) (lf 15906717900) (lf 113262784577614)) (node (node (lf 1171471) (lf 129755526299716) (lf 1171471) (lf 1171471)) (lf 57729259986953) (lf 3375385) (lf 900819985864507416)) (node (lf 1269787) (lf 102158438020455122562727954) (lf 3195235) (lf 7600959373956556062766)) (node (lf 1908901) (lf 120410617757850) (lf 107214597963804) (lf 129751499767816))) (node (node (node (lf 4764803079) (lf 9002857874867945439268) (lf 4764803079) (lf 4764803079)) (lf 102816351084699) (lf 16309182643) (lf 117660831383638)) (node (node (lf 1224996691971784712) (lf 127557845188696) (lf 1224996691971784712) (lf 1224996691971784712)) (lf 1044953874296242312) (lf 3211559) (lf 113255335444504)) (node (lf 85837127537679366701088780) (lf 64327672078421) (lf 3342709) (lf 102260219052090)) (node (lf 7315365931) (lf 1585320401323098144) (lf 878301994572759086) (lf 107761535320076))) (node (node (node (lf 13490004101) (lf 129753513033766) (lf 13490004101) (lf 13490004101)) (lf 175926223011872) (lf 1693419988264583256) (lf 79169132396560)) (node (node (lf 14161191059) (lf 7969939303522319876164) (lf 14161191059) (lf 14161191059)) (lf 42336231399437) (lf 3522881) (lf 98961684070428)) (node (lf 6509830173) (lf 118761685926038) (lf 878301992559493136) (lf 112156629172300)) (node (lf 1466419) (lf 7047258181) (lf 918841538581725238) (lf 134149814779916)))) (node (node (node (node (lf 1204357) (lf 108861583835156) (lf 1204357) (lf 1204357)) (lf 33538661720085) (lf 15638257865) (lf 10939531328)) (node (node (lf 1946296333) (lf 134152364916786) (lf 1946296333) (lf 1946296333)) (lf 1630279) (lf 3350935) (lf 6442680344)) (node (node (lf 1677910035) (lf 9003074076237361938520) (lf 1677910035) (lf 1677910035)) (lf 1062970472097415308) (lf 3359067) (lf 112156629106716)) (node (lf 10847144907794593103878) (lf 53332287234073) (lf 107214597963800) (lf 81372987424776))) (node (node (node (lf 2483200005) (lf 97867541135396) (lf 2483200005) (lf 2483200005)) (lf 1098977826827436180) (lf 7584210991) (lf 113260637192270)) (node (node (lf 9731956875) (lf 1654858) (lf 9731956875) (lf 9731956875)) (lf 119310502125765) (lf 3359007) (lf 5637668888)) (node (lf 12550627475) (lf 1089988771729391762) (lf 3211625) (lf 837768491032854580)) (node (lf 3959808043) (lf 53332555816989) (lf 10939269148) (lf 90169349013516))) (node (node (node (lf 13355835527) (lf 111061680865316) (lf 13355835527) (lf 13355835527)) (lf 102816283967642) (lf 13724918087124272316468) (lf 119859854639194)) (node (node (lf 10805715085) (lf 134156257230956) (lf 10805715085) (lf 10805715085)) (lf 99740291233316286277107722) (lf 3440941) (lf 6443139096)) (node (lf 221207) (lf 64327403610133) (lf 3539321) (lf 113255335444544)) (node (lf 7315169293) (lf 942187) (lf 927848737299611694) (lf 129751768203276))) (node (node (node (lf 5033271307) (lf 1392682) (lf 5033271307) (lf 5033271307)) (lf 581699) (lf 2007277) (lf 819734301314039824)) (node (node (lf 14161240211) (lf 9003002007648207601732) (lf 14161240211) (lf 14161240211)) (lf 51132458639373) (lf 3293509) (lf 102258876825628)) (node (lf 4362346513) (lf 53332287348821) (lf 918841536031588368) (lf 113256140800078)) (node (lf 133602945179827) (lf 7315693605) (lf 107214598438966) (lf 90169885884436)))) (node (node (node (node (lf 1204363) (lf 134150351650836) (lf 1204363) (lf 1204363)) (lf 103915996995749) (lf 15906726091) (lf 13087146048)) (node (node (lf 81000833945388945089052676) (lf 118759872987196) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (lf 127008023060679) (lf 3293449) (lf 95663149137944)) (node (lf 14429642899) (lf 1504262753983479822) (lf 3375457) (lf 119852807913500)) (node (lf 12282290311) (lf 1777864) (lf 13086916632) (lf 97865662087176))) (node (node (node (lf 13221568645) (lf 1343524) (lf 13221568645) (lf 13221568645)) (lf 100617260679318) (lf 202317723713640) (lf 113262784872526)) (node (node (lf 13892706443) (lf 1802332) (lf 13892706443) (lf 13892706443)) (lf 128107668906181) (lf 3490079) (lf 109956800512024)) (node (lf 14698373275) (lf 64327403610195) (lf 3457393) (lf 98964100087860)) (node (lf 837765199679471754) (lf 53332555767885) (lf 113262784528412) (lf 7969741114352389636108))) (node (node (node (lf 7305658333200028598407) (lf 127554355527716) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 4094124085) (lf 13724918087123332661300) (lf 13087211632)) (node (node (lf 1812111379) (lf 129754989428796) (lf 1812111379) (lf 1812111379)) (lf 8634058124478226456770) (lf 3162419) (lf 117655797940248)) (node (lf 1319063) (lf 64327135043605) (lf 3359103) (lf 8053751872)) (node (lf 1433647) (lf 1892547) (lf 981891932828155950) (lf 7969840193544191967244))) (node (node (node (lf 10403029131) (lf 8117414162626811232298) (lf 10403029131) (lf 10403029131)) (lf 1630403) (lf 1941693) (lf 963849490866372624)) (node (node (lf 29139004497941) (lf 134153975529546) (lf 29139004497941) (lf 29139004497941)) (lf 112713566560397) (lf 3293511) (lf 102261024309276)) (node (lf 303139) (lf 66526963769431) (lf 963877532305375248) (lf 117655797940308)) (node (lf 133603213631667) (lf 7047274567) (lf 963877535123947578) (lf 107762072190996))))) (node (node (node (node (node (lf 286725) (lf 134150351650836) (lf 286725) (lf 286725)) (lf 1482805) (lf 127558852591782) (lf 112161125400640)) (node (node (lf 11476885643) (lf 134151828045866) (lf 11476885643) (lf 11476885643)) (lf 97926681115941660810297348) (lf 974959) (lf 79172891050000)) (node (node (lf 83418980840616371454885892) (lf 134154915053656) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (lf 121509793800333) (lf 3457359) (lf 113254932676636)) (node (lf 1400995) (lf 53332287332425) (lf 79171280199696) (lf 8053981268))) (node (node (node (lf 872488965) (lf 9003001981259928535060) (lf 872488965) (lf 872488965)) (lf 134702322573461) (lf 7584194667) (lf 963882483530252364)) (node (node (lf 112159850864778) (lf 115461874925636) (lf 112159850864778) (lf 112159850864778)) (lf 1646665) (lf 3522833) (lf 963869282075574296)) (node (lf 48929945329673) (lf 13893157006) (lf 3514795) (lf 7516979228)) (node (lf 1368201) (lf 120960977617098) (lf 95668450738204) (lf 108860778528776))) (node (node (node (lf 13221666949) (lf 103365099356196) (lf 13221666949) (lf 13221666949)) (lf 103916399648939) (lf 7718199347) (lf 13087211604)) (node (node (lf 9346855575561) (lf 120960372670546) (lf 9346855575561) (lf 9346855575561)) (lf 1044945627757707400) (lf 3309861) (lf 112155823800344)) (node (lf 51131384569877) (lf 64327135158341) (lf 3195253) (lf 98964100350004)) (node (lf 2885984269) (lf 14832845004) (lf 10939662364) (lf 97865930522636))) (node (node (node (lf 9740205143286557491204) (lf 103365233573926) (lf 9740205143286557491204) (lf 9740205143286557491204)) (lf 12685107381) (lf 66528440393833) (lf 79170474541072)) (node (node (lf 10134659219) (lf 118760409858116) (lf 10134659219) (lf 10134659219)) (lf 1679437) (lf 3440961) (lf 927837185984806940)) (node (lf 2214830105) (lf 119311441649815) (lf 89619861569552) (lf 963880279473832008)) (node (lf 96218677297294) (lf 1089999768120737954) (lf 878304194132918326) (lf 120955675049996)))) (node (node (node (node (lf 77978150488493595035746308) (lf 8117450179329202356244) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (lf 29140480991253) (lf 13282196226605860044900) (lf 13086916672)) (node (node (lf 1155085) (lf 108863597101106) (lf 1155085) (lf 1155085)) (lf 918844288368394372) (lf 3195139) (lf 112155286536216)) (node (node (lf 98966046916740) (lf 134155988795496) (lf 98966046916740) (lf 98966046916740)) (lf 990904631520952460) (lf 3408215) (lf 8053587996)) (node (lf 12148056197) (lf 48933972287513) (lf 2349039640) (lf 76974940848136))) (node (node (node (lf 1409392645) (lf 93469494558756) (lf 1409392645) (lf 1409392645)) (lf 134702322458773) (lf 7584211051) (lf 963883583041880142)) (node (node (lf 3154255887) (lf 134153572876356) (lf 3154255887) (lf 3154255887)) (lf 48933166948361) (lf 3424537) (lf 109955995140120)) (node (lf 3959660571) (lf 133605092909203) (lf 3309923) (lf 927837187193028654)) (node (lf 1908873) (lf 1810525) (lf 102265520603164) (lf 81373255860236))) (node (node (node (lf 4764852231) (lf 8707745998485074772004) (lf 4764852231) (lf 4764852231)) (lf 103366643826858) (lf 134156727763122) (lf 119859854442586)) (node (node (lf 1224996691971768328) (lf 134154915053656) (lf 1224996691971768328) (lf 1224996691971768328)) (lf 1663051) (lf 3309863) (lf 113256140750872)) (node (lf 85837127663781805736280084) (lf 51133264076821) (lf 3252619) (lf 102261024358458)) (node (lf 7315218445) (lf 193520556802080) (lf 95668450885678) (lf 1146892))) (node (node (node (lf 13490069641) (lf 129753513033766) (lf 13490069641) (lf 13490069641)) (lf 175926223011872) (lf 1693419988264484952) (lf 79170474573840)) (node (node (lf 12013723795) (lf 8117513256112264724548) (lf 12013723795) (lf 12013723795)) (lf 51132458688525) (lf 3547567) (lf 98962489376796)) (node (lf 2214797329) (lf 118761685827734) (lf 837759150552727568) (lf 112158239785036)) (node (lf 63225610018867) (lf 7047258149) (lf 927848737836482614) (lf 8707836057283482812428)))) (node (node (node (node (lf 1335429) (lf 115458653700116) (lf 1335429) (lf 1335429)) (lf 64325524299813) (lf 15638249672) (lf 6442999872)) (node (node (lf 42333143965709) (lf 107764756545596) (lf 42333143965709) (lf 42333143965709)) (lf 98531217785703672605851654) (lf 3178761) (lf 7516422168)) (node (node (lf 3691192343) (lf 9003074085033454960744) (lf 3691192343) (lf 3691192343)) (lf 1695823) (lf 3391835) (lf 112158239719452)) (node (lf 10847144912192639614982) (lf 66526963769369) (lf 13086752792) (lf 7231790284410349322248))) (node (node (node (lf 4630683653) (lf 97867541135396) (lf 4630683653) (lf 4630683653)) (lf 1098981675319459988) (lf 7449731119) (lf 113262784675918)) (node (node (lf 9731956871) (lf 118760812511306) (lf 9731956871) (lf 9731956871)) (lf 128106595147973) (lf 3408159) (lf 6442975256)) (node (lf 14698111123) (lf 1089990970752647314) (lf 3309929) (lf 837768492375031860)) (node (lf 7181033515) (lf 51133398294605) (lf 13086752796) (lf 7969732107153134878732))) (node (node (node (lf 11208417415) (lf 115459727441956) (lf 11208417415) (lf 11208417415)) (lf 1548349) (lf 13724918087124272185396) (lf 10939662432)) (node (node (lf 720655664502898824) (lf 107764756545596) (lf 720655664502898824) (lf 720655664502898824)) (lf 129207314784459) (lf 3457325) (lf 7516880920)) (node (lf 188431) (lf 64327672045637) (lf 3187075) (lf 113257214492736)) (node (lf 7315365901) (lf 106994141370981130044981282) (lf 95668451049518) (lf 134149814779916))) (node (node (node (lf 5033287691) (lf 129753781469226) (lf 5033287691) (lf 5033287691)) (lf 614467) (lf 2007261) (lf 819734303461523472)) (node (node (lf 14161436819) (lf 9003074065242245660740) (lf 14161436819) (lf 14161436819)) (lf 59928551661581) (lf 3342661) (lf 900822184887795740)) (node (lf 6509830161) (lf 66526426882133) (lf 927831143100301328) (lf 113257751412814)) (node (lf 102816485367955) (lf 7852564549) (lf 102265520652346) (lf 93468420816916)))) (node (node (node (node (lf 1335435) (lf 7969939277134040809492) (lf 1335435) (lf 1335435)) (lf 103915996995733) (lf 15906726059) (lf 13087211584)) (node (node (lf 112709673787531) (lf 127555966140476) (lf 112709673787531) (lf 112709673787531)) (lf 118210990497927) (lf 3326217) (lf 98960341893144)) (node (lf 12282159239) (lf 1504262753983447054) (lf 3408225) (lf 6443139100)) (node (lf 15503646887) (lf 1794139) (lf 117658683621400) (lf 103363220307976))) (node (node (node (lf 10000375941) (lf 118758262374436) (lf 10000375941) (lf 10000375941)) (lf 12282380454) (lf 1990771) (lf 117660831105108)) (node (node (lf 11745222791) (lf 1900648) (lf 11745222791) (lf 11745222791)) (lf 119310502109321) (lf 3522847) (lf 963880277192015896)) (node (lf 15944730714125) (lf 48933972369429) (lf 3482023) (lf 98962489638964)) (node (lf 1053944579064422562) (lf 53332555767837) (lf 13086916636) (lf 93467883945996))) (node (node (node (lf 1122313) (lf 129753378816036) (lf 1122313) (lf 1122313)) (lf 4094124061) (lf 16443662517) (lf 79166716444688)) (node (node (lf 3422724115) (lf 134153036005436) (lf 3422724115) (lf 3422724115)) (lf 8043708269824413548682) (lf 3424567) (lf 7516979224)) (node (lf 1269911) (lf 1761367) (lf 3383707) (lf 8053850176)) (node (lf 1360147563759878158) (lf 1990891) (lf 95668451147822) (lf 8117414146134136815628))) (node (node (node (lf 11476770955) (lf 9002857878166480322602) (lf 11476770955) (lf 11476770955)) (lf 1663171) (lf 16443613405) (lf 79171280175120)) (node (node (lf 46731190542357) (lf 118761349382226) (lf 46731190542357) (lf 46731190542357)) (lf 130306960629963) (lf 3342663) (lf 102262098051100)) (node (lf 319523) (lf 53332287348761) (lf 981874338628845584) (lf 119853210615892)) (node (lf 8929061901273753084066) (lf 7047274535) (lf 102265520914490) (lf 1212436))))) (node (node (node (node (node (lf 548869) (lf 103364025614356) (lf 548869) (lf 548869)) (lf 33538661834789) (lf 1908841) (lf 112163272884288)) (node (node (lf 13624369291) (lf 103366038880306) (lf 13624369291) (lf 13624369291)) (lf 97926681115943859833552900) (lf 210014909153390) (lf 100059182235672)) (node (node (lf 10000416900) (lf 129757136912476) (lf 10000416900) (lf 10000416900)) (lf 130305886822541) (lf 3490127) (lf 5637668892)) (node (lf 1466531) (lf 66526963769429) (lf 107212048171024) (lf 117655798022230))) (node (node (node (lf 1409359877) (lf 9003074038853966594068) (lf 1409359877) (lf 1409359877)) (lf 103915996881045) (lf 7584194637) (lf 112163273048140)) (node (node (lf 112159649513604) (lf 118760409858116) (lf 112159649513604) (lf 112159649513604)) (lf 40136939708425) (lf 3178773) (lf 98962489376792)) (node (lf 10330573015638421454868) (lf 113813011087502) (lf 3539297) (lf 927837185984954414)) (node (lf 1908903) (lf 120960977617050) (lf 107214061027356) (lf 115457848393736))) (node (node (node (lf 13221798021) (lf 7969840206738331500580) (lf 13221798021) (lf 13221798021)) (lf 103916399648923) (lf 16443662547) (lf 117660831187030)) (node (node (lf 18143082815497) (lf 134154512400466) (lf 18143082815497) (lf 18143082815497)) (lf 8560262138234951729288) (lf 3326245) (lf 112156629106712)) (node (lf 51131384569869) (lf 46734814781461) (lf 3277173) (lf 900822184887844922)) (node (lf 7315218469) (lf 193520556802136) (lf 13087146012) (lf 97865930522636))) (node (node (node (lf 9740205143287027277830) (lf 1359910) (lf 9740205143287027277830) (lf 9740205143287027277830)) (lf 12685099188) (lf 66528306077785) (lf 79171279847440)) (node (node (lf 10403094675) (lf 120959433146436) (lf 10403094675) (lf 10403094675)) (lf 51132458688581) (lf 3473729) (lf 837768490630152220)) (node (lf 2214830097) (lf 118761685926086) (lf 107212047613968) (lf 109959216627784)) (node (lf 1433745) (lf 7315726437) (lf 107214598045750) (lf 127552744914956)))) (node (node (node (node (lf 1106053) (lf 8707745989688981749780) (lf 1106053) (lf 1106053)) (lf 64324987412517) (lf 13282160193960349040712) (lf 117660831105088)) (node (node (lf 1140957195) (lf 115460666966066) (lf 1140957195) (lf 1140957195)) (lf 109964384813188) (lf 3219847) (lf 113254932381720)) (node (node (lf 12080816260) (lf 134156257230956) (lf 12080816260) (lf 12080816260)) (lf 1062962225558880396) (lf 3424599) (lf 112155823800348)) (node (lf 98967120789636) (lf 66526426865689) (lf 13086457880) (lf 7969624018563054534664))) (node (node (node (lf 2483134469) (lf 7969759141945038684196) (lf 2483134469) (lf 2483134469)) (lf 1098981675319574692) (lf 7584211047) (lf 981897979403911246)) (node (node (lf 5301739535) (lf 1622086) (lf 5301739535) (lf 5301739535)) (lf 57729259970569) (lf 3391773) (lf 112155286831128)) (node (lf 6107144219) (lf 1089990970954113218) (lf 3342691) (lf 95663954755630)) (node (lf 127554490237064) (lf 53332555817045) (lf 107214866432028) (lf 81373255860236))) (node (node (node (lf 4765048839) (lf 9002893903664964468772) (lf 4765048839) (lf 4765048839)) (lf 103366643826842) (lf 2007157) (lf 119857707090010)) (node (node (lf 9731956877) (lf 129757136912476) (lf 9731956877) (lf 9731956877)) (lf 50033081294923) (lf 3326247) (lf 113257751363608)) (node (lf 85837127663781805736280076) (lf 64327403610181) (lf 3424633) (lf 102262098100282)) (node (lf 4093943821) (lf 193520556769312) (lf 107214061174830) (lf 118756651761676))) (node (node (node (lf 1138699) (lf 97867943788586) (lf 1138699) (lf 1138699)) (lf 21475368992) (lf 8255266875) (lf 79171279880208)) (node (node (lf 14161207443) (lf 9002956971651933814852) (lf 14161207443) (lf 14161207443)) (lf 59928551710733) (lf 3178821) (lf 98963563118620)) (node (lf 4362346521) (lf 118211594469526) (lf 89619861864464) (lf 981896875395989580)) (node (lf 92487031319405306755432466) (lf 7852630117) (lf 107214598209590) (lf 9002983962463372509196)))) (node (node (node (node (lf 1597573) (lf 120956211920916) (lf 1597573) (lf 1597573)) (lf 64325524299797) (lf 1925227) (lf 13087014976)) (node (node (lf 5167521805) (lf 1540156) (lf 5167521805) (lf 5167521805)) (lf 98531217821732469624815622) (lf 3211529) (lf 8053293080)) (node (lf 5838675991) (lf 61028197556295) (lf 3490139) (lf 113255335444508)) (node (lf 12282355879) (lf 66526426767385) (lf 112161125400600) (lf 90169080578056))) (node (node (node (lf 4630814725) (lf 103365099356196) (lf 4630814725) (lf 4630814725)) (lf 1396180759362289686) (lf 1657386792662171752) (lf 113260637323342)) (node (node (lf 13892722831) (lf 1720402) (lf 13892722831) (lf 13892722831)) (lf 128107668906183) (lf 3440927) (lf 7516717080)) (node (lf 12550627467) (lf 51133264076883) (lf 3285391) (lf 98961684168756)) (node (lf 102816082649227) (lf 51133398294557) (lf 112163272884252) (lf 8117306059743079727116))) (node (node (node (lf 13355901063) (lf 118758262374436) (lf 13355901063) (lf 13355901063)) (lf 4362575931) (lf 112434528969722038816768052) (lf 13087146080)) (node (node (lf 1204243) (lf 111063291478076) (lf 1204243) (lf 1204243)) (lf 120410282221707) (lf 3506477) (lf 8053751832)) (node (lf 1288047087359016974) (lf 51132995510293) (lf 3219847) (lf 6443139136)) (node (lf 1351112876378849292) (lf 1925351) (lf 107214061338670) (lf 7231970430594467725324))) (node (node (node (lf 5033385995) (lf 103365502009386) (lf 5033385995) (lf 5033385995)) (lf 680003) (lf 2007229) (lf 918813493921579024)) (node (node (lf 1220629) (lf 134153707094086) (lf 1220629) (lf 1220629)) (lf 59929625468941) (lf 3162439) (lf 927843783054671900)) (node (lf 6510092321) (lf 48934106603545) (lf 927848735286345744) (lf 113257751511118)) (node (lf 133603213615283) (lf 7852564517) (lf 927843788759089210) (lf 97866467393556)))) (node (node (node (node (lf 1597579) (lf 8117513229723985657876) (lf 1597579) (lf 1597579)) (lf 134702859460787) (lf 15772246187) (lf 918844286085726280)) (node (node (lf 112709673787525) (lf 129754989428796) (lf 112709673787525) (lf 112709673787525)) (lf 8486430125394151096454) (lf 3244301) (lf 900818886352863256)) (node (lf 14429642887) (lf 13893189830) (lf 3440993) (lf 7516880924)) (node (lf 8486322024707295297670) (lf 51133398278219) (lf 117660831105048) (lf 1114120))) (node (node (node (lf 11074117765) (lf 120957285662756) (lf 11074117765) (lf 11074117765)) (lf 12282380438) (lf 8255348851) (lf 119859854393428)) (node (node (lf 13892706439) (lf 1933420) (lf 13892706439) (lf 13892706439)) (lf 128106595131529) (lf 3178789) (lf 109957605818392)) (node (lf 51129505521677) (lf 51132995625029) (lf 3506545) (lf 98963563380788)) (node (lf 1053937981793255562) (lf 53332555702301) (lf 117660831105052) (lf 93467883945996))) (node (node (node (lf 13745036271623) (lf 134151425392676) (lf 13745036271623) (lf 13745036271623)) (lf 4362575925) (lf 16443654324) (lf 810727101253746704)) (node (node (lf 5570207763) (lf 8707836083671761879100) (lf 5570207763) (lf 5570207763)) (lf 8634004080183119200394) (lf 3506487) (lf 8053850136)) (node (lf 1269903) (lf 12618104419557713788950) (lf 3506559) (lf 109957605916744)) (node (lf 11745452199) (lf 1925315) (lf 107214061436974) (lf 9002857861673805905932))) (node (node (node (lf 13624254603) (lf 111062083518506) (lf 13624254603) (lf 13624254603)) (lf 1728707) (lf 16443613373) (lf 918813494458548240)) (node (node (lf 46732801155093) (lf 120960372670546) (lf 46732801155093) (lf 46732801155093)) (lf 121509793849485) (lf 3162443) (lf 102262634922012)) (node (lf 417827) (lf 66526426882121) (lf 981891930814890000) (lf 119854821228628)) (node (lf 8929043885775664726162) (lf 6912794663) (lf 102265521045562) (lf 115458653700116))))) (node (node (node (node (node (lf 155655) (lf 7748515297854340235284) (lf 155655) (lf 155655)) (lf 33538661834773) (lf 66528037642343) (lf 113260637044800)) (node (node (lf 13624500363) (lf 1458226) (lf 13624500363) (lf 13624500363)) (lf 112713432342661) (lf 3162371) (lf 4295196696)) (node (node (lf 12080816274) (lf 134155183489116) (lf 12080816274) (lf 12080816274)) (lf 130306960629901) (lf 3162451) (lf 6442975260)) (node (lf 1351717) (lf 53332287332377) (lf 89619862257680) (lf 8053981280))) (node (node (node (lf 2483101701) (lf 7305658340891777351716) (lf 2483101701) (lf 2483101701)) (lf 134702859460773) (lf 15906726093) (lf 112163273244748)) (node (node (lf 112159850864772) (lf 120959433146436) (lf 112159850864772) (lf 112159850864772)) (lf 48933166964745) (lf 3293461) (lf 98963563118616)) (node (lf 10330573015638421454856) (lf 50033618231379) (lf 3162467) (lf 95663149285422)) (node (lf 1351817) (lf 120960977551514) (lf 107214463729692) (lf 127552476479496))) (node (node (node (lf 2617319431) (lf 8117414159328276348964) (lf 2617319431) (lf 2617319431)) (lf 103916399583387) (lf 16443662515) (lf 117660831318102)) (node (node (lf 1224996691971784716) (lf 120960775323736) (lf 1224996691971784716) (lf 1224996691971784716)) (lf 1044953874296258696) (lf 3162407) (lf 112158239719448)) (node (lf 85835946946058649289785356) (lf 64327135158293) (lf 3309941) (lf 927843783054721082)) (node (lf 4093992973) (lf 1585320401323098144) (lf 13087211548) (lf 103363488743436))) (node (node (node (lf 9740205143287027277828) (lf 120957419880486) (lf 9740205143287027277828) (lf 9740205143287027277828)) (lf 175926223011872) (lf 1693419988264583272) (lf 79172890460176)) (node (node (lf 12013707411) (lf 129755526299716) (lf 12013707411) (lf 12013707411)) (lf 59928551710789) (lf 3506497) (lf 98960341893148)) (node (lf 4362346525) (lf 972895731106496662) (lf 878297594512916496) (lf 981896874993287244)) (node (lf 1425552) (lf 7852597349) (lf 900827140072210486) (lf 129751768203276)))) (node (node (node (node (lf 1138821) (lf 9002893894868871446548) (lf 1138821) (lf 1138821)) (lf 64324987412501) (lf 13282196222757368004680) (lf 119859854393408)) (node (node (lf 1140957189) (lf 129754318340146) (lf 1140957189) (lf 1140957189)) (lf 112163408068740) (lf 3293443) (lf 5637373976)) (node (node (lf 1237015) (lf 9003002015344788996178) (lf 1237015) (lf 1237015)) (lf 1062970472097464460) (lf 3490135) (lf 981896874993221660)) (node (lf 1368103) (lf 66526963769417) (lf 95668450738200) (lf 6051198663690790535176))) (node (node (node (lf 4630618117) (lf 8117333094534983532580) (lf 4630618117) (lf 4630618117)) (lf 1098981675319574676) (lf 7584211023) (lf 981897981551394894)) (node (node (lf 5301985295) (lf 129755660517446) (lf 5301985295) (lf 5301985295)) (lf 57730333745161) (lf 3490077) (lf 113254932676632)) (node (lf 6107389979) (lf 981902380672499858) (lf 3178857) (lf 95665565368366)) (node (lf 1400875) (lf 53332555817037) (lf 4295254044) (lf 7969660049559096819724))) (node (node (node (lf 11208351879) (lf 108862657576996) (lf 11208351879) (lf 11208351879)) (lf 103366643761306) (lf 66528305913909) (lf 119859854573658)) (node (node (lf 9731940489) (lf 134155183489116) (lf 9731940489) (lf 9731940489)) (lf 99740291233317385855918146) (lf 3391789) (lf 117653516222488)) (node (lf 270359) (lf 48933972254741) (lf 3449251) (lf 102262634971194)) (node (lf 7315365925) (lf 942181) (lf 918841538044854318) (lf 127552744914956))) (node (node (node (lf 1812045835) (lf 103365502009386) (lf 1812045835) (lf 1812045835)) (lf 565315) (lf 8255135803) (lf 810727103401459728)) (node (node (lf 12013756563) (lf 8707836088069808390212) (lf 12013756563) (lf 12013756563)) (lf 59929625468997) (lf 3195205) (lf 98964099989532)) (node (lf 6509830169) (lf 1777753) (lf 107212047908880) (lf 112158239883340)) (node (lf 102816619602099) (lf 7315693637) (lf 107214598307894) (lf 7231862348601457147924)))) (node (node (node (node (lf 1597575) (lf 129752305074196) (lf 1597575) (lf 1597575)) (lf 64324987297813) (lf 7315742795) (lf 10939662400)) (node (node (lf 5167620109) (lf 115461338054716) (lf 5167620109) (lf 5167620109)) (lf 118211393167559) (lf 3227913) (lf 810743593928343576)) (node (lf 12282159251) (lf 43435743043599) (lf 3318163) (lf 113256140750876)) (node (lf 15503581351) (lf 1777878) (lf 112163272884248) (lf 7231862342004387381256))) (node (node (node (lf 9463472261) (lf 107763145932836) (lf 9463472261) (lf 9463472261)) (lf 1396180759362191382) (lf 202317723713644) (lf 113262784806990)) (node (node (lf 11745222795) (lf 1769560) (lf 11745222795) (lf 11745222795)) (lf 119310502125705) (lf 3473695) (lf 8053587992)) (node (lf 14698111115) (lf 48933972369477) (lf 3375473) (lf 98962489475124)) (node (lf 129205167055019) (lf 51133398229021) (lf 113260637044764) (lf 91268860657676))) (node (node (node (lf 13356032135) (lf 120957285662756) (lf 13356032135) (lf 13356032135)) (lf 35738222026781) (lf 13724904574675183108148) (lf 13087211616)) (node (node (lf 1543675923) (lf 120958896275516) (lf 1543675923) (lf 1543675923)) (lf 129206509461643) (lf 3359023) (lf 117654187327512)) (node (lf 1319067) (lf 64327672045589) (lf 3416479) (lf 7516880960)) (node (lf 1351139265865875468) (lf 1990887) (lf 963877534318641198) (lf 103363488743436))) (node (node (node (lf 9597722763) (lf 7969840210036866383914) (lf 9597722763) (lf 9597722763)) (lf 1614019) (lf 1941725) (lf 79170474868752)) (node (node (lf 46730922074131) (lf 129755928952906) (lf 46730922074131) (lf 46730922074131)) (lf 130305886871749) (lf 3211591) (lf 102260219002908)) (node (lf 1319056) (lf 53332287348809) (lf 107212048072720) (lf 117654187327572)) (node (lf 133602810945683) (lf 6778560549) (lf 107214866645050) (lf 103364025614356)))) (node (node (node (node (lf 1597587) (lf 9002956945263654748180) (lf 1597587) (lf 1597587)) (lf 99517816152213) (lf 129758144315562) (lf 963880284506996808)) (node (node (lf 79174300680324) (lf 134153036005436) (lf 79174300680324) (lf 79174300680324)) (lf 8486466154191170060422) (lf 3457297) (lf 927840484519739416)) (node (lf 14429905047) (lf 113813011087502) (lf 3473761) (lf 8053751836)) (node (lf 1368229) (lf 12765696388745191374874) (lf 13087014936) (lf 118756383326216))) (node (node (node (lf 13221601413) (lf 129753378816036) (lf 13221601413) (lf 13221601413)) (lf 12282282134) (lf 7852679251) (lf 13087014996)) (node (node (lf 13892968591) (lf 1998964) (lf 13892968591) (lf 13892968591)) (lf 128107668906121) (lf 3195173) (lf 109958679560216)) (node (lf 33537050976269) (lf 64327672045651) (lf 3539313) (lf 98964100251700)) (node (lf 1053944578863022218) (lf 51132995575837) (lf 119859854393372) (lf 7969759128750899150860))) (node (node (node (lf 40133852274697) (lf 8707836070477622345764) (lf 40133852274697) (lf 40133852274697)) (lf 4362575901) (lf 8121147479) (lf 79169132363792)) (node (node (lf 5570256915) (lf 111063828348996) (lf 5570256915) (lf 5570256915)) (lf 8634058123378647646346) (lf 3350935) (lf 8053981208)) (node (lf 1237135) (lf 119311441748167) (lf 3539327) (lf 109959216529480)) (node (lf 11745452175) (lf 1990851) (lf 107214061568046) (lf 107761535320076))) (node (node (node (lf 11476787339) (lf 120957688315946) (lf 11476787339) (lf 11476787339)) (lf 1613893) (lf 16443482301) (lf 79171280338960)) (node (node (lf 46731190509573) (lf 134154512400466) (lf 46731190509573) (lf 46731190509573)) (lf 130305886871693) (lf 3244363) (lf 109955995140124)) (node (lf 1351843) (lf 48934106505241) (lf 79171279937552) (lf 7516979284)) (node (lf 8929061900174174208146) (lf 15638257863) (lf 107214866939962) (lf 118757188632596))))))
set_option maxRecDepth 524288 in
private def p13868 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x1ae436a83830d8103c61bb839101e11aee08f836c86ef0ddc3b183930d750dde1bc837b0d8103c61c783770db103b607880ed02c11d7e1c883870ebd1ae61c783850d71266605f8322932f087c4c3499580f6106c0de498b82ea09aa29bc5290a6d246648c80c68a0705cc4c544b7896e031a01bc037013d12e61bd811509720f3218cc3190a06147a4c9c11f06d50b5616a8137074d264604884a28e73016c064400b808e0fec005439f825a0e7a277c48d09dd1bbe25584e304d91566377855904be1ce23a1c3db08b91566377874302d2156439c414981f60522289c5130a350536135814d095e139a4c7c0ad018d26364bd8282931710bc05684a29313044c09344b7893e12da29bc537086d213621880ab0a32147c26b849f0a6a21344c480c6859b0b34219831883b710cc0ed4989839610da4c3c0411239261627389838a420f324c0c15d049d25fe20d81ba8abb05d42ae45538aa610da4bec2cb063125ee26284f292f324641e6497781f604924bac0ad06360aa421c455f84d6157c063497391be25c62ab8436896712b4259496f83a21ef24b6c42f0631253e200829e9293057406945598ab215724a1c139074d24ee14b832291bf059c135473f8362076a2afc4a109cd075e13581d709a6139227ec4fd029915764a4826a8ab714d421c455987761cfa2abc4e90a7d154e2a583cc8a9f0f2c2a5c5210a79151608a81248a7714a428c44b9891e1462005c00b0971032e06589688947031c21b84a30a7d14e605680c8836b06140da45238076027a0a7c45f029d145e0b488de8a2b0fb449d426f84de253a275c17912850a561388294832705ec0c9419182f606420c4c179031107b60be81ec850309bc140428584de0a12149c271052512d627584b489d313ac27444a389d6128a0aac52302a912be29184ae8a0b148c28244df8a461452250c5230941131626f84c48937137c24d400b8a2e002a29ac53b0a71140e29d850289a714ec269450d8a9e1432289c5570a25133e2ab84ce8a53156c294448f8ab6123a280c55b0a0114b629a854489ff152c27f449d8a961272293c5530a4d121e2a984868a0f154c28344858abe1212295c55d090914a62ac848487a714a41e945278a4e0f4a25dc52d07a512e629583d282ab12e40aa44b7896e055225ac4bb02a912c625a8154891f12c40aa400b891e002a245c48b0015121e243800a85a309cc16842cf84e60b3a194c275065125ae0ba83c8807309dc01c493784ee24da147c277051d256e0c1895a92d305cc1e542db84f60b6a3f0c27b0fc1250613889408373060c0dc41bd830606f20ddc1830375245613d8914851309dc14442e184f60b8216cc27b05b10cb613e832c833b06040ce41bf830606fa0fec18503f90cbe13e832e853f09e414f4201830a08020fdc18503f507fe0c281fe854309e4150429d84f20a7216ec27b05b90b7e13d82de866709f419940bb84f202ea4aac18312a9259e021892892cb0494475c51d0957153c25544b389660552287c5230a1d136e2a784da91d313c42a3481b826e0e9205dc05708020a8205bc0bb016e0082141c26f05052026404833906a20d34403480990360d1c1a188089037206c1ac88e8866309f4198451184be0eec4ae450b868e23aa0a7c963064e1444289855b0aae14642858953029e0d724aec17512b9258e097846f064e0e7a146c1b7049500e601c828c92c30e341c283730dad243e28e854d8a9e1532478c16907760f223a7c82311e20d14487433188920cc237ec74f0e16095437e495f85320daa198c0f3066125761e4894704d5256e13d841d07c5256601d8930926f00fc49b428f808a0a3a0dac201004206d409a824e8e9f096c12f874e92af09f419845338a66126628b849892ab107404381be8ec30e543b0437f87020dec1bf87648f571f3409187aa831b05fc0c644f18a2e13c2253c517094d063601e818c92a70e141e44951816a0c82426c4310156076a26cc55309b1212e42583f507e223ca425c84b07da213224ac49509dd253e014828091cf09e402880bf05410b6e03e82da89af156c26b48df8796052427ec51b095b155c25640a7887213f428040a38146003c05347e180fa0b723efc7e111ce1f7c46f47e18fc20ba417387e68fc323dc17987e08fbf0bb417387de929b02fc190494b883210a24a4c3cb128f139c290c5230a4125160ba826c92870fac0c4494187fa013414a493f80c2155625f84958aaa125249ec48909d924ee1ab84569273047c11e493786060a3a49ac34701ba040a499c11f06d104360b48155079212c42ad8518820f04340088106926301ec04f492f84f6107404382dc925b09dc15c828c899b03940718160898f24b4263428b84ee0a2a248c491099913e628b84f889fb156c29b44f58aa613f2244c48909e9000e001800107f60642496c5530a5d24ae182885a925309dc1474531881e1236246853089ef123427b492784ee0a32264c5550991249601380230f61042e073810a924706a445d49218aa6131a48fc3fb081d24760bf818c923703a408540cb8196246628f849f8a76127a48bc119023a0082444c11b022e0082420c387070a0dc436c483184b21d22102c353067a2312029c053040a08241098830840b2104102888880a720d4442820d113d013e027805302c1245601f82f9051d) (q (ReplayFast.packedGroup 6 0x13602681929477257c1f142118422206251cc16d02c619a251bc8bb08ca22fa3aec17507990e560798332828f058c07c814687170ddc1c58395071a1d720f8c1f1089503be45f87fb042a2252075c0eb01dd264e1cc88b6863f0d7c16140b3816a0c7a02cc0b300b122160ba816902de1a1a1bec99301e1083e44f87f7041e2212078c0f106f928865128a2094071acc0b1870680f30fbc501407780f201dc0b04a35807e027a3b2c08302c11b3e1bc86ce8ebf1a4408086a487171d7c3c0838b0ec928ce373844f0e091d561c9838d0ea914ee29d859c8297097c07d83b5029525de0b18976946300f44984a2f85760c2250cc11308c22862516ca2306d909a628284e68297058c13484e309ce12ac257814a8eb704d40de44b18eb612c228dc181030a08ea256c1630792147428d84ab095a052e0a581249457005400e80a4945313340824a2780760412512c27d04f20d92511c18504fa11241f1423d83e208f24b2c38702de03ec4b288f09443245c1b54a1f888a117250ec3c1074d06ee12181ba8e7b1cf450e86ec8e7b03e407d873c943b03f438e49db93b621743f8820f1065126e02482950936018227cc4f90a8d07be0f78948846b044c11a4a1b822604924ffc0bb0585137611b839309b90a1601a828481df03bc0b0429f816a01e403e89ff053e0c7a3c3c11f047d151e1fe8546848b22843ce82a5115905460778244829705440a5475b89b608d23acc079013d1b7e50d86df0f060e1c3c346b78d6e1d6c1c38758898f011c501440d87f62774263840c9437286c36d83850da5286e1c9838d0efd0a7e02a8363053d091612281fe86ef1d7c1bb4a198956136c2a68235024a083c2344a1782de0e4c1e644f9899613e44a04a1582ea2832509c38112811e5e01287969423091c0df4a0f82da283a0a3c12502a2051a507c393141b26144c54a0b8a66018229dc46f0a75282600c809e940f0e3c48783cc940b11842354a038052018424a826e92d70bf43f0496189e225aa050c07b0141246601482ad008e27744c6806089df13bc14044b982de12e2289c3ad0a25129e1a084a6829f0de40a7459d82d216723c2c9610f090ba60b98918806f033c01b402f805e0ba2194c34106511d7e1c9875e859b02bc166419987ee280a08dc11b0331237e12f88de940700d4140496b87d225aa16fc3a105bd28061f083df122e008414d836a846b118411a405180a205820ccc199047d276e4ed820b042e22424edc9db103127fe05a816093fb05b4092459d87620f222cdc59b0b3a0f8a4fdc16702e205b432d4841908227ec39a80f90d6127ee08080fb0d35210634386e701fa1c123c2c8410dba21041ba878492eb10bc05684e709ca1284282853512ea032248cc0ab123225a218dc0ad085e0c6a4f2c07b037d272e0f78263049a056c11c4963885e2792289c37112c6144c1e3432981ba272a175c39d06520baa253c215094d27e602289f293c300c44f049f78546249a253c143094d263649084928e8300d44c64191808e103c263819089f701ec0de449b893613ea2aac027008e1552351c6a30e821a92351c37907261a8a145c03f051527d601f892693e70ac449340cb82e6032a4f8c019001e04124b5c2ad04dd1df61fd840c8e3f106c0df449782ea09b44a3896a827b1df43c083b10e3d0316056817312f2032204cc13d018a125c04c45318a62150a4f7c39d0ef9152e2a58436892f125c0304293809a0ff414944a7887e129a4d5c03f1355243e487846a86ff0e4c1bf404b8096121a4f6c30512cd27ae180896685d30ba414249e9810e107417049b9847a08fc0f8819b83360f8a0edc0af03b5127602089b8892f127424b49e7885e05c42adc55b04d927964b489e38a9610e22adc55b09c91d061c0874093c3085c0c449c3844a261a16cc41905b1255e09c824e929f015c4a7494984c60932277c4ef081903b60768956926b055c4a44547809a0642175c07105d6270a194c3d10651129e49a84a70a8e115a4efc41b08510b7620c82dc8d871b0c1c9876881bf09d406f806f090d27761fd80470321276e10687f493b307443d449d787f20aa4024829293ab0fe4154840e93a70fdc01a8188829b059c0a649d18882115a4e7c12300c52736274855081d303a408249cb873a0ca2248c49109e5272624384a4935b26b42a449c7808e018a4e2c43f08ad270e1ce82d093470aa44d149c180c214cc20649bf87f210324dec44512ad26ee0c4897b05010a0e0148283092a01824dcc22b123926de24c89a281c3038424349b587aa10a24d9c0e70401268e0248062931b26340c449839346145226ec98309b926c61fa820d031113de0d282c6891713dc24549af8802015c0ce49ad898a06224d5c305125126a607984490401269e01f8928934b010c496428b860a0a2a14ac2a907f2012414a4039857600e24d1c52d0981268615e8038933f110422a499d886210da36bc3810dad157e0b8855e93370cac1b647398ff622fc10b8838858b101439c82c4863305cc05683190799155603185550311263e09c83a48eef02c405980208ec713a44a2476182e6263a36cc17307991b5e08a845f06b91ae61fb828289fb10bc21b439182d204b41d8838389fa0f2211bc11308c208da1bfc381071a1dda1bec37f0dba1af41be86d686ff0dfc3b0878486ef) (ReplayFast.packedGroup 6 0x16920f4c129025e16b44a481ef03d208d42d4459182e621321efc5e7081217c21ecc3df07ba0f6413c827d08be11842cd86bb0b2116ce13c827d08be11842de459784f209f42f586bb0c5515a613c827d0ad1164e13c827d0b921aec2eb43cb84f209f422f846109b90dee1b78a2506f60f2a2a7c01f002e007400a8594870310bc2188633064a17720a4c0ad015605221bdc37b06e60e042cc43cb8c760f7c1ee83d90b360e3432443c7864a17521bdc5a106ea190a1b8c091029901ce0e88844809701cc02541498b9e0c9431040cb886210bc31c83250bc101361fe804c8193185430c805f0b9a007c00b801d04ee005413d80b30c1203240578597078e032c2d981690a9e0dc4186860d0116179430581490b250dc606583710a320dea065c017002a007c00e8619016603242cb82cd0c1e032c30a437b8c2a164c1bd83c886e3005c00a801f003a186405980c90b2e0f1c02f85cd0c1202bc1b8848e878f0b34307812d0b650b361e0838e816709e413d80b28193185402f85cd0c1202bc166860f071e18142d983ab025205a406483c70a32123c2f2860d06e304542c940c98c0a056c305861504f209f41b7837101910b36304861500be173416685010a320f2c2d9461980be079a302c27b04fa0ea2300c173018d179613c827d0d76179408985928a9f108430c842f0a9d17a603582c280bf079402f44b388521f7a0a4c4b3029116f62f786bb0c8915e63118a530d7617a22b4c5690d7615e22b0ca170ac115be4f183c489bb16a435d85bc871f09ec13e83a286cf10bc2a942c583a61d82064c3670c19024e1c786dc80bf186419286090ade0764049805f0c360a8c30a8173085e02b413b827904fa164c50b85190a3e140424f8535063610e4162839706b61aec27c84dd0bc9017e300805f0b25024e2b783250c121854049860f015a05cc064849f0a3e25a4065c3ad0c15024e13d827d0b660e8c1d583c10c0a185404980ca864b09e413d8324826f09e413d80ad026d17b613c827d022604541de4325817e0c92017c3f3005d0ef62f686bb0c7504de1928628825704ac1de825b012e04da1d7c3af077a0ee438c41018e7a1a4c08086a685cf0b9c4584825888a0cca16bc0b905ad20864888821069a2092488c34f06b22442195c24d0371046613c829902320caa0f6c44103d90cae1b4832b07c50b5e16b83208e830fdc3a043cb82d20ec41e54a579492210a0cec40112720672043c087083a06f21ebc3d7082526de4db84c292fb139c282842f015a25f405684e709ca128429a80c709fa022c210830e927702d449d4a53822612d2523c3e9055a0a0a3b2c1b900fe1d92462c9e30db1213642686d88c07231452345978c0a180c01045958b2e165401046ef82da1bba4d6c30b14ae0c42452c8a511820d143ff492787aa104a474c18314a501160228926805f0d0c01788e91389251e1fa89ad13890e7e36c894704d90e0e1da839e826f05a41c14133826e04ca532c399072e0a5c532832281f303e439d413382660082169c2d30782109c1844a6780d628f2532c15f06d9298e09c83a894c3010c493432d8432247216fc35f07420b7c1ed832c94bf00f404f4a5d8086042a4fbc04313ed28ee13b8a3a94b7010c17b89289323105c16844b1808a247206bc0d901ae036c258429d80ae0a72027c04f03390a76200829c928b05944c846d784aa09aa286c17512890d1e08a845f04da138c255850d0a9a27f436b834708d129460f38067817e2942032c29713310006033800100c92966113818c94af10641704729885e10c43944a55924e0c2a529c18103c529464a6895503c525d60b8826a906305c44ba826a8e6720c412e82550e6520c64188734949f10bc43b4a4d815a157a0a7c3ad029d1d162108744947305ac51c4a4b804e13aa4cdc1191335026601180988f0b278c1e6477b917a1f2c17988a08d9f072c43845578f9621c40e1883885e30bc43e5437f8f0a0dfc2ab878086ff0dfc36746ff92de1bfa1dbc3b7077a1dea524c1c310e926ee1fb80351375152e2a583c48a9f153c21b497192e209b2501c3850a2125be50181c512dd280e50187b08f270fac154804908911bfe41f87930fa11b5636a86fe90ef25c4135481b8fb221140e1887685bb206c16e4827808e01244134a478ff2200c1a187fc948b08cc520822c918b29141ac834511892916455834711451eae450879d055a22ea3c5c7ab0f15290e0e88a03839620aa4c2c047089124fe023888587e21126013893f03110e5622483948f27070c439476f80621e4a3a5c3f103111d161f7884a8dff1d2c38346f38de61bfc12d87448327064c442476787621d9a379c25f04aa1bca3aac9850edd1be60b6826c8d6f1adc3aa86f8910b2214501474b84b61d2a4c2c6c5071a1da240ec1c711011bee12f82550df5202e12a895c8dbb0f3420489e28d7b0e64344c377116d059e0b681670d11193640e834310150e2e1fb84c68713170c1d8864c86ef0ddc1c586bd0da20e2436e46f98df21aca4a2c9851289290607381048ef306040bf81ac8df30e1435846d584be095437c45578ef20dec36a4435886a155c1354a3f8f9a20ec0e688988d9f1b3c36849b981360274444423d8a3626e20cdc51b023e1e1c11e819a8eb7092c3ad824c947b05640af80d2832722140b681670d21))) (q (ReplayFast.packedGroup 6 0x82c3fd40138152004a028c05500a1095e212897084a31d8c29240bd817a0082120c25f0ab908f64c7896b14c5034e04d80d283df010c48d4133804a273a00ac015026507a600a89b883b7005411e419b802a066a0dac0150eed06c600a81b4833b0054444417f802a245a010c0150041053e00a83e2829b1a8c2ac4139874a26b209bc397058d04be02b819c825b05d41cf41298452041a05bc01503b2004c05b410f8552126a076c44501d903261df83b680bf017c00981b1025e043c0e281850306092c2d58013030a060c12585fd08620322087c12f02fe210a064c9730be502a60ec81e680bf06140c1824b0152017c2f940a98152060c12d8874815302a412a85b08153060c437405f830a060c125812d10e9005e20281ac8027053402f80a903ca15b42c380130ad6005c087857b04a615741d88562802703242b9842f02ea05fc00d8183002609540f440a98152030402f80c902fe006c0c180130c2e181c0ed80ad085e25142d840a9829a017c09c8129026e03240a780a911d107a643b81db813e25ba0a7c1730aba262c506836f03b6157c04885b6825309040f48129015a157c04885c28273053402f814f0272094c08785fc8273017c0a6814f0aba17f400b813883d3032431a414f82e603240a7855d131628341b781db0bea005c31683b10b6d076e272853509ce141425083ab085e29344188a4f12fa14e418d843905ea016c1488405058e18720a7c0c904a6043c2fa817f0306053c28181718392073c415414f82fe060c0e381cd1055053602f80c90c62194c0f286110b0205341298255021e17ea0a6c171085e05fc0c18a4d148621da0a5c90510ae071443f414984a2099209cc3890ca504de129812f821e04b42d8825b0be504b612a825f0b5504ae0b8826c8253185c12a85fc821f06140c1824a821b0aec0d640cb82e2293a064c0bf11d1017e2d185cb00be176c28885d280bf176c02f858e816729243eb40af838a236202fc3870ba5005e09c8016803f05d4217855a803b1f5c46b81411009005e0c2818304a1005613e827b002e298c00e80af00be05bc065837b003e09dc00a8279020a16ec1e585bf0252254c28e854d08d611a4202844f1012169c1cc83970d7616a408981db03d1005e00e80170b59007602f80af002e02cc2fb8965015e005c0898115003902ce13e827b14c60324059805f06f618f41d884968167017c057837b04f209f44b2810f116e0db41cb405f80be1894166864b015e18fc1bd85c102960322057c59f015e02cc086840503b504362cc80cb06f61634478851d0a9a0f6423540b381660b3408681290c7a16ec1d8863e825304a41d683bb0b7d04a62e083b50c95043605982cd01960434094859f06f6254c47881730ac904a61bd863d0b76167431f410d8a3a1534065837b003e00541ec810508d21664226827704fa180a059c05f0a9d02be1bd899281571184234405f80be0b8c1ee827704f612ca02fc2e31455007613c827d0bf21aec2f14017802e017c1c783ab0c0a04a4166837b0192095c0a6895d012e189200bc01700be0e3c1d582cd0b6a17042e280b30b7210bc1bd84250a95005e02f838f07561814094837b002e17042b28173079214940f7858d04f209f425c8a5309b9005e00e805f059a0054302812906f6007c00b80ab015e18942b8816911e20524292859504f209f425c8578815f032412b805f071e0eac302812906f60dc409585848157017c1c783ab0c0a0574094837b0c7e15dc09b810d0bda166202fc0cb04f209ec05586410caa193c1d680af025a017c2ef8433063a18da096c37b101502be13c827d029e191c35d85f108c20dec29d85c481570dec055863d0c9602bc3178325016617642c8857c815f04b426b842f015e0dec3ae852509d205d436b40af80be1764057873e825b0dec28c88f10b7d02ae065827904fa11bc05585b30c7e0e0429584df025e17bc35d8645064e04b2097c381019616cc29484a90c7e0dec2e0859f022625da096c3830b8102ae1bd80ab025a02cc097842f086218a42e883ad092e017a097c0cb04f209f409782e908be11841de42e986f614ec2dd412f815604b423780cb06f609e413e814f075a0f1428c852908c204bc202840903b60f7c35d861e83b709dc13c85e8825f0dec2b7412d88de032c2bb814f0ad2118409685290a321582096c42f086215d41928566815704bc23780cb06f605cc36c85190156117c289812c815702ac065412d8a5210bc21883c70c5102ae1bd86d90a3202ac09684610a5210bc218862b064a175a096c37b02e60e7c2c8805f0b2502ae1bd86d90a4a05cc13c827d025a0db408784b5015602b42cb83250b2504b61bd86d90a3205cc2308529085e10c4096839f00bd04b613c827b063a1742065c5c705d2194409681db0cae190c06586270772166c28b42e98b8e195c065862706f609ec13e8a63025617fa0edc5c70196025c31340cb8cae190c13b827b0cb20b3432883ad0b4a147c29a85bd0bc2032c2c482e90b422672065c5bd0bc2169428f85350a32135c16686510cb2032c32b837b016618e421b81db0392072c1c885c68b7b169429284e900be237c2e345a58cae190c1668651075a0dec1e245a18842022c186459b81f61682247c8eb079107a628e84db0a3215940f4848f03df02b405585b9064a) (q (ReplayFast.packedGroup 6 0x8e6420870b1466200a077c3ab06de03bc1ac8372839b098412e8706812f08144554015802a025c0e684290832062c4b38203014603a4017420f8e3e02ca0fec41b0eb625fa00ac09704660a3c00a40bf835202e200ac097046606a400a8097046602e60d382c8802b025c11981a9012e08cc14780970466069c00a402f916a22fc45888a1005e1f2a00ac097046608bc051818b085210644ef8203136a004c0bb80b9058607f414d835f002a0f0c14983de817302e407580bf03cd07f619081e68173004c05c4195886205a42a94097820e025a0b4c16f02d1025e1518421039a12c40ca8359012d06560e6891d0022277c08481fd123a00444ef8109033e079c0ca846b130207fa0fec1fd041e092c37e87330276113c1fb4195832a08e40af846a83af06a416141cd8146277c059c535039a02ca0b2c13b099a1cc204bc0a30dd219bc39a809702ca097c0eb87410fa9128626b84b28447128411186a0839b07340e087bc8a6b1ec441581c7108514c60d181a513fd0d0e1a189c481bb037406d888c8a5701941cb4451946e22da109c8bf042620e21fbc84110050c8647380bb03c502e605c8320828b051400e43a99202240c19f88fa802b00541d4435586aa21521b4c9f101d20da21d9c6df07661ada0a2c143028a1eb21d9c9fb12e102f605e820e84470fdc2ac4215805200cc3c7420988ca1142064c22307660322103c735142a1cea05ec0bd0fea085444840bd840e082440c40b9817202f20fcc1f904950b760b9836685b30b7416c43af8d421cd4128873a86a72404481835311c5032e38e87050cd6032c38a40c9844603241d743bf92ae0e5412543b3875e0ecc1df87208a530d0c472452583e602da1b8c33f11c108461b889a882830504108885d042a1fc228bc71b012219fa289c1c50fe5142e0088a0887b3028c3bd43bd87b21eba1dcc3bd0ff20ee4401408181020582283c3bd0fed05a60b981690cb512a645e8453912a074c3e54171914226ec41c40af88a605c4057438789521d541c383850d8d14163d082170f2112e611689b304650bd617a87ca894315641c2838d0d490b9e17388a085db0bb4458449b8f3a125e09187fa812f125c04b80950cd5125e38680910cf908361068886892b0d343fc8351115511ae4ef81e28867277448c84cb012a25821a7c0bf03c506de0db80b6869b0d341a7880285c310cc17087d088b3289c4f880e501c60e0c2914453892a20fa1e7c459079e114a109c21311290dee43888bd038a20e2106c8bf041a20e2178c83b1132084c465420b85e22282039c20b00e60dea108c213042105060a088428193032438d407383a601ca1eec4a1093607440e98842878b11ac41943ad87ea244a1cfc431085e1b8a1a0c0eb00410bae37d83ac85270f74175835706810666149819886e71cec24b8734865f0e84197413f91ae1f8c09f8814852724f4149430d861a0f14188404b84e2012a1a3c16d068d04ee12e84b881a700ac09d40b18162034a1a3c373068d04e617d813886770b8c1cf42e785ce22f219bc3370ff20cec4514337866e0d3c3fe435991421fec1ac88be86ab0994471434186820d5447642ef917a228417788b886d305fc1b443dd8e9e0f7428582ea8a070fa41c444ef87ce0e2226fc74904b61c1226ec7b5038e20ba26bc1cd03821f02081c3410205133612d86e68973095412f86e4896b295c3e344b390f21f6c0e18846876b206c1da87bf03821eca1dac1c7039a20b21d7c2230eda1da41da871084470ebc11141e983d228f2178c2f1117102be43780af106912a6361876a894b133451344a18fce216c0e688d886f71ecc1bd87d889371ec40e787d685c31eec0e487c6810b021400a82e083d70274010404d83d6013224ac87303822272237c8710f96072c45e446b88822172105c8dd0416217a22ac78913b21e5221fc1d1115110de41c87cb03a222f2219c43303a62072219c89d039621ba1fec083142107ee12181fb07b627921fbc3930e7504665008119133508f611e830887e70fcc1fb874510c10f8e1ff836a87630ec43b243df8ff622d43e588b1020622e2080c73d02021b4a1bec36f06f90d561aa82ea87bb0bac1ac874e87b30d643f643cb8532100a1e4c98d00c50f1e0b7865e878b0e844f443bd877a0d541ab88aa877b229c1ac88ce87730d4c40042018f3a22ec15488ac837f06fc1ed8200876f208447743b1848e05821d6c70904b61d321cfc92f0fbd0b9617288d2833b05840ce804e847b01ec20e8955047a0b821c8c359042e1d021c7c3f9071d05060a088da85cb235c17288d4871f0fa42774389808e0fec4e0438381a203340b0438187ea278213dc95b061d050610b8804820703740a0802b04f612940814329887e0ca21bdc1cf041707343f541358ff6082c4434131826a04c4010425184a2285a1b8c957072902de05b81e2867b07740434331855a1d02193c3e7123d0c963c3833085d70bac192881f06a6201a192c33d067e203a175c64d10450ba61f3853108a90b364a4845c8277036409d810285430ff429342858822053a13ec0270d72125401389c684f713d428382ea84f30ffc150427787ea08344e8426593a60fdc4bd8284847f069411f422384460eec3b342238e1e0eb4386410987b610a2073c38d070e1dd2054c0e70446042202ac8871072) (ReplayFast.packedGroup 6 0x1caa17fc10710821fea15ec2ff1295085633186d30d62279c3644033806a0852018c03300621e5a0ffc9830701061643888bd03922252040c08109bd03ae0ff89f50572269c04d82bd007e06a422c80d1019a0694118818501d6008402c81c284b7096c4d342f185e223f419c890683ff00fc285893103ce069405b41fb8a1624c405b415187fe104a08bc24313ca07ec1ed81ff02a2004408b838312610f5e2828794878f0ad420940ef81de0dae38987110e020944345432381221a320afc32302be0daa1e1c0270edd0dce0188372843b111c10e845c8773077c0dc43b5802a0e621d9c9b508250ebe114805f144109a611384b0811324d4044420f841e0f72095c12b04d20c6a07cc6d101f21c6a1afc1e506bd0dc60c381d48103097c040435f8e5a1cbc34c825103ca1c9a1a2c7fb06ae22e20cac4eb03290cbe04887ca864f292c01389b6864b0b1c4fa4321815a031a18ec49b116d08f6150823c861705b44c4416382c6286a049c09308120d1216fc45b029d03b61af80ec817726bc49980ba85432664043831c831b080c0c681408077010c01d83108307060c168400b80e2105c00542758dde27f2104c3f10aa907f6023802907d20fec15683208267011c099846503f904ce157813283fb14cc19341bb86be0cbc00c82de83070e6c199401f8da61b24358801f0da105a613882a0814b00f4052415b902e144c3f840f187b603c2070c27501c105160ae815a823305a40a240b180d602c2078c3e10231020e1f3820880ef0d4c03b81bb0616106c0c181e5132a25fc0fe81f5029e28f404181a907c60a140788a3e8107060c20d81bb061607940fe807712fe07d40a789df010e06f44ca847108ee28f40418a1d0032003c192837f12be2952192c899119623243cf8a3f118e1f341f38023132e1ffc2538333118106ee20d83fd00ee07944bf81bb129101de23c81e5083606f40078995061611c448e832500ed0d4e03586bc86170794185806b07310c2e23b839913be106c0de8083010e0e9c4ca8a3d06160ac41cb836d08f20e540fe42a5923a06b20d0c1a5035606a41a982b90342079423c8471002906860f380c110722194450838b0f3903660d0890c81a703644e480d2818f05cc4bc80c684df0a942a3849104dd0816024848b052903860be80e0812f081404b88ce840b081429488c2840b08141b843ad83ba06b20adc15b0761092e44d879b148e092c431439380d60b221b4c41906d105c639c817085db22f417687ca85e708cc116803b148101e61798078870b04bc4a74373842e251a1b4c2f708510d761598a6081bf143c0aa80df06b90d8e1778386818f031c300814483c307840d6416f872605bc247812486ab0d5441b436183a220e21aac43f0f910d4e1c388b6864b080c029410b8436042a108c325042105d60ba86a502da1cda1a2c483140d0cee1dd84ac866f10a420c895084b70c14181848080b30a6c02c417582de05d434d425584b61bd412a870284b7096c12f874680b305fc02c4335804a13ba18fc397063e0e62190ca0b081d0bee0e8886a85e30cd41a488fe85bb0cdc452425987ae1172125c0470f3509263fd88a1068a22d2103c92703ca13ea0f1c3f3109506fe15c89f48343220c0e2885c833b020c0758249037d059612686f2827704ec0b2419b87d60f9c1f28860832b06243a583ac828b27ec0a2816b0cf505164fd81450d65060619d86fe828b05cc1e3413f8cee143433f413980862912081c0e5020903ce0c0819c81cf1ba439a825f040d02fe215842d0a4d00760a287dc802b005405f82f703ce253409c81a9050e11dc00e84210026039c074813f06d20dfa073c015017e0bdc0f3894d0842039c09c80bf096208bc00a82f703ce25340d4819f08ee0a1c182801d084203cc0cd8395027d03ce1178203016e03cc46088c711661f3408187fe827f11441d48194817f04e400e80be8273005409c8287148a04fa073c6b70dbe0ecc21781a101ce1b341c286ca83870dfc45b413f802a04e4143801d027e22da09cc1c30466116400a801d08ee070c185841903ce08cc1168013148a27c403482c9082206941428a2303ea1c7c52881e302ba04e20e1c01d08ee005417181c30446041c0a041c386a60bc41aa41a18d921dc412887728337250c16a871e828b21ec0e18848827f014c111408586fe0ed2029c1410216014a03bc223147d00be25084dd096500760bb801d005e096452f839706c601da040c2550ded00be00a801d060a075c12c401d85460e5c12c801d05620d6c0cf81e703b2051200ec01d04b2062c1cb8015005e0c2c20c819b01020d841af80e9010a04fc11740858586068411783cb049502060178259003a0054185841903160e5c0bb801314ca075c14d8363010a020409c41d7834e075a017c015003a096417d8397040606a40d382c306be00ba12cc015003a291414380ca8497084420d8a228197080c0654239840605c20cac7810d021e0c16e8772828b22b427c8864827f104415a8a2c803b041c00e413b84c204ec12c86f081970b8c1518170803b0054210801d06020c1415c82bb09620dbc0a081ad027e0774065413f896202ca065c0cb01df051409f40cb8dd61bb40ca86e0803b0e5c07781e700ca00742ac83b9075d00762108141031a032c130801c819708e412e85070195)))) (q (q (ReplayFast.packedGroup 6 0x15542448a12802b006400a4073855622da02fc02307ea062425f848d097a1224038830105c60dbc3fd89a514c20a8c15888ad11760a544ea845f0046062426184bf091a126425e848902f2108445688b900921e4c4eb8295134626fc04c80c309fa045406f853c809b0e6c167403b8512006423c83b480430aa4193401f835a07944d7401d88a208342ac4011856a0a82006c0bb0076079400681a9124e11c423a81bd015d00362388011007622dc0068387003e0bbc4d3801d05d9007e00888b7070e0dfc23f81a901fa0b9c065892f015d0036008803b116e0dfc23881e5035602ec0d2801f08fe017c00681a9015e0f740dc809d0262047200fc011007622dc1bf893b08e202ec0268021050e03c422e83af002200ec45b837f017611c449d804d050e03c422e8203034a06ac3ce82a3080a1fec091801f069606a4059404d83561e7400888b703ca101418883090352116404387fb0296048c1a5801e80770134039803b07b6039c15182e3035208e422e403b81ce01cc0808011009a11c400981ab017610141428445116e1e741bf80cb01e200ec05340e780221a22039c0210202004402681a908e2004c05d8073082222dc07383db146a09ec37f4073802206a423889f506ee11d40394101835211c423f8084809b11cc02640fd88fe06a4238893707b901360d484710356013400888b70f3a0d8c00888b7124e0a8c0d2802112ce1fec091808906fe0d9450f89a704060bd4059404d802204642388013035622dc1c382ef0042259c073837d0099039e0088285088a0d941bf40b390ce2334104883c809b104c1ff8011089a101445b80b30f3a02b436086ab009a1aa2065c01102be0ffc14b8412810b225404288bc817706a4238807b917a20e41bd81d100f61f2a059c011063902c63af80fb01fa1baa056c2a71159029e45b87fb05ba048c10a404d88c2119c4e6826c8023004423881a906f500462398011073e0514238804d047a0c4204bc42f08710206056842f014e25b2018c0310fdd004622280810026013400881bf0a16209416980b08023025c238804d01662094008892d08e60c42059c471009a0f0418882b9008a11d40594097888a02040098097083a02c61428398812f11c4040804d012e20941e082d5061228d41874097828a0a842388081009a0044496850b061902060268081028a117412c839707c211144cd836d02b202c2040c399057201340d480ca809b0e6415c804d0102025c23d83d8812f0ae4026847105dd020600c804d05721dec00c82b5010206a4150837a81030064060804d057e0ad415c82a305de1e7417388a1115a22f43f082db07420fbc02487430506080c1248885045620e2026c1a9009a0c4c15a82b90546069445088ad10720664432404d88e20afc15a82b9054622f43ce88a1115a00a41f78281010213b427988b1098a105c04b8895043a221c0d481a51072248443280b7009a274a04bc1a9010b073c41c4081925e108443881c51072072c0c28a590f95014e36987830e3a1dfc3ab825f141d00be0bc817d106500861598150803b079404381a912961bfa00dc77b08ee082a00cc01b084e0074035807700420e4c3bc82f7060a299c00c81c3050e03c451d402188f20084238805f08ee0e5c00d842700ee24e43c3802f00a60ac414c8097029e07e40f88081020e20140cf83de805f006c00e806b063e00bc1ca402188e2006c00e806b00ee008418f83bf13520c1414380e9045e12c409d84b4804311dc1cb847100be006c213801d00d601dc02982b105320a6c04b814f06be112c0ec89af010a027404d802103ee0a92042c0c1126a093c040824b1125014e00d801d00d60b0c1b6830514cd006e23b8109003a01ac00d82c708520cdc164841903ca26ac494828f126a00440d683a7066602ea00dc477066e014c16c83a30035014e00e806b00ee0c7c14789ab08f202ca017c9ab06d224d450e401d810a11dc23c801d08e200bc4d58077020e04ec0c683bf0526088c073402f803a0af423c847708e225444d5808503521014151842105ca068404e810700a620140f2811a803b0214083847108f201dc0358935049e021423b813b100a064c0d4840508422104080801d005e10d41ab843106bd046e0ba82230202210419c8434810b069423c8471023611dc035807702d224d40d4824f046608b425c8211148204244f883a5050e26b449d8a65010905a623c847103520bca08dc47100d6046c28d817f066e08fc08f8a3d04f20e5c0b4417f884e07a40ed411d82fe0e0a058c11d14ce02c40f540ab82262814055830b046e0cd44fe420580b20c6a0dac2f1075105a616080eb058d057625882c882af0cfc1b940b782f605a2007c00f016d01fe03f83b8828b0ffc1e34035806a0f0a069c157028903260ae80c880df01bc069405984e20812006c00d00b105961298164833b0d341de40c982ae0672044c6ad0d8a0dac12f83871429006e06488b88033006c00c800f036a01ac04440b7803201ec05b43f787ea0fc448643f38d62097c347416182ee05821dbc495116d0d461db8821101a0d4447943e3855a00a41f784cb124213c42978281084a1df2005c27300150f7e44f889706e620d217ac2f5117904ce15781328017008c1f2800a8153010c054439f85720e6219cc42f08620d7c1cf87250a22) (q (ReplayFast.packedGroup 6 0x22fa01ac00d017100ce26d82350956044c0b6855108c204940938a19140a11a405580db008e00941fd83e70882018424984d9017e149c0f6846d090900c6019803500610006000809e81db000419040e9800204fa009c01305bd039e00081fa81cb000428b40c78002031a071c00114690386000850a81bf000451840d3800228e2068c0010eb1033e0008522819b00044ac40cb800224c2051c0010145030600081e6817700040bb40b58002198a059c0010b0502c6000857e815b000432e40a98026053a053c0010cc1029600086828143000433b409b800219ca043c0010cc901de000866680d700043384057800219a2027c0010cb50116000866c8087000432f403d800219e201dc0010cf500b6000867480270004009401986ea1512005c00d0359000e09c8232800300b401d827f000a00041a98003035222ec3ce819f10ca1f2c016803b04d222fc2588219110e110400c88bd03ca1fec06d800b1162021c058400b82f6002a01dc019117a0d4c3ce80010006067c432804703521f2c06088a10f5601e2016c019117a000c229402983a6225200cc00106a6000c0d488bb126a1e7400c8029005a261c4e1821f055a059444a4029800200a400c804506a61e74000819f10ca011c0d488bb018222841ac8a46805301dc438847d00061f2c0e38894800700040018029117a0f9449140298006000405488a107d2248a001c001124600041a9879d018210140f2819f10ca011c014803d11421eac26381fd0506000c45b82c9071a00ea001c043000500f601e8001080a0d4c3ce80c1008a27e422c88ad0ff60094087835b026d00f601e830311720004258819f10ca0d4c3ce88b708b21fec18e813306961a3c45f8143044e225201ec001007a24a2014c405000200f4014809b00fa0b5c21489290002067c43283530f3a030445087ab05ce131a014c3530f3a0004202819f10ca030401488a10f56131c17180a48087109445e8019073100a6000803d12520be44a8400186a61e7441c804300020a8c0f2804f117606b43bc87ab04020abc1c2840100ae0a7445b80b50052034401f829f0681013e01483530f3a20e40218001009e0aac45b827f048a0a8c00688bf004e033406880a70312130429680a105c601ac1d982e703760d0c45a40a184fe0994252835880d70b8c1d982ee809f20e40218001054622844fa802880870fc41fa88bd08e222fa000c839000222540e781c1117a01dc4384001805211640008739043a0152000c3530f3a20e4014804310ca069445d845901a2033401380c103121e4c26188ad0932000418e804f11420ac44fa404f8ff609fc1c88331117e03b4124404390720d4c3ce80c1031e26140d68203001a0282014c7cb010601dc2ab40038176079406088bd00d61e7401482a300062284059808306f602b441c87cb010e0f540e7895101a2033417388950716034c1d88865009e047c298400380520a8c05d806b0f3a22f40f280c104fe010c041807b06f602b441c87cb03720f540e780d1019a00fc44a82430006034c09a80f3127e2192021c029054602ec035879d117a03040cf81a910ca22ec1f28389004a1fec4e1849d008500a605d806b0052011445e81e5010601ec1bd80ad10721f2c0dc820707aa073c06880cd007e06b40798247112901ae067806a8053228405d81e50f3a00a4059808306f61f2c043820712a20b9c45d87ab035a0a741c788ac8167067c0d480b310c902ee03b80bb10e220e40e08479112902ee0d4819f034e00644328045016722ec3ce80c111421eac014850281631b3c45e40ad80f606f41bd40a980320a2a04fc06d013d029e10180a1820e1ce204ec3eb0159026617d882881070d8445e407187c62772035c1a7086d017e08387fb016203e201dc6ab0d7e059c3948256803f2284002802d0076007c021c06b00860794494848100860c0c4f88a4105c224d4195401f91420014016803b0902010c00f830307ba0b844cb810501ca09340bb807f1451007e147801e8077005424e80a913da010c083810513e2116c07282cd041d00b653088a0803f02bc05083dc800b228453080039142000c002801f020e270c52d89ab034a04a415d879d0562010c101821b005a20e452d89ab01ea00ec3e5805f116100b647a885d121622443f488f90092009c5258071097a038407488fe803f000c0838459044a1bfc0ee89f104c606e2002c003114222dc0d1837f06de010c53084f70566041c1128004803b0eb41bd40058216041449c812f01c6039400f81e102c1000e450809d10ca270c0948099016602ec00e81ad117e086c101819b008620e40018441111e07140e8886d0f8a033c498400386de114404183fb02f615042a485431242131424681950816001401680030a4e07640d984150846220427d87e6803b270c094836f0132029c00e40bb816604a41b7809913d611441b480bb03de06d41d188b5117227bc45840bb93d622e410d8887040622fc1fd8349088227dc17440b3813222ea056c3e510b5029e10d8a5c813b228405380430132247404e40a79142089404c809d916e04345304099934a041c10182250452086c07588b7134222fc1ae879d0132249441c886507ea0624260852d097a12241fa8887015a22b44cf855506ea250204cc8650f3a221c05688ad107224944d883f5097a) (ReplayFast.packedGroup 6 0x2a2010c01901820dbc01d4013818206a4027836f003211d41cb8033079600841108013051a00ee36a803b03a600b40768254804311d4060803d000212c42398020807b01040608001132e270c00a80bb020628a4126807f05c100ee0c980c106de00b412a86d506ce0baa019c023005f030400087c68057013c3ce87cf0f6e03040ec8027004a1fea010c0150622008200cc0190071004637c84e1099e008c0088019002e008c526802b0e2d00b602780668057006400b836f0046157c0a98275149a1be427084cf01f600443b8401780320dbc0968019002e010c016401780660064015819301821af40ec836f002a00f40458091002e1c0c385825303a600ec01780b8807b00cc00c80c10d7a14ac1b780c702a61c0c4b28750807726641588310806700641b7802b032603b41b381d3004500ae015801901821af41b7839700ca1d4c07680910e11006600c803b016202cc35e82a306de013c05286f909c613a426d83970f0e026c019823680330064015c36f0a19006602b836f009e00ac05080fb11e21474255801902c61e1c03540198326006401e402b86de097c50a40298072285407686ae8023030435e8007009e0d3c00881af06e20eb2011c0170046024401c4023802e1a4400b836f142a1a1a00bc02b0046005c072801501f61fec4e18029113900ae011809106de00ac05080fb067500ae048851101d1008e1b7805f005602ec06086bd002e01ec01180d301160dbc046807d0a1a01c438485af05fe077c36c818b0a320e5c3858a290a020d6c03280b90ff61c0c07b82048057005c069804500a600ac383405380de0302015c26709ce030435e807b00ba030c0d482a303b2005402784b10562080c44a89c30ff6048443288bb115a22f40aa817b09f20f94138802b068e014a00bc01701ca005c03b809106de01f650a8704802f01dc04a809106d6023c04680d301160dbc00a807d002e143438487030db210bc06283190a321e14165850106360c3c2d783ab072e0d6c02c870b022203dc0b7401780ee024403e80170e2d01f606086bd000e013c1a780110359005e03b80910e0e1c8c35e8007009e005c4f340778d7a01dc03cc00700a901de04580c10d7a0a8c0ec8015009e0ad415c800d00f61dec1aa81e300c20744413807880eb0004038c01508dd01be0d481d900dd000603681d903520004037c07b002a013c45088bd10ca01c445d406d8352069c35e82c9034e116445b807b0ff6048c01f8039008e06a448a8303064a253445c829106961ac409586c880d3013c00f81ac80c7005422a405f80ae2854022400b809e002a025c0bd0095016e41f80f111a1015602781ac80a703040ec83fb0321013e00a80c103ba067c1bd404d8462276c01b404b845e00da01fc03f011101260a08233006d011e02986db008e0eec34940478d261b6c12086b48087025404f403f80de00e605a8087009e01dc5018042806f017c17f803704a2156201bc6a700be156401f805f006e053428682fe806f156405f805f044600e42c881730ab21a5c01b869f00ca024c34e40378db2147c24f82c5006d00fe056803984a20bfa01bca1505fd00be00387a91332253415882fd11421f2c1708433067a21aa013c9dd008e0f22010c20b01dd007e02d807a800f069c00387cb002a020a003c00700fa00da003c069000e007c18380cb06f5007e0038015145d002610189bb1141001e05187cb056e0aec00a81d70105000600080390012001c41c80270f3900264d588bd04d2225401f81c9019621c2003c007107226ac00f8894800f269c17c88b1005e000410e89a7007e034402a883902f227cc01c800d05f226ac13980070f521e9c3d1879907e2105c3a583f9098a12ec21d84430f4a28740708332800f000410e8839005e27d4151803f13e600344d382e3060626ac04580550042002400380d5117602742758449097a130c25f848909ea1264246806302d601244eb8295137e0c5c18a835b137a128c06e881313220e7440a40499022036c4454021915a09cc0bc808b009222ec2758793004212f40b58489090e012c14a8075022a12da017c27f13560014042401f839e22f2000c8bf134e0be4181803f1356000422c819f0962080c12d832d13f20d1445e888707da11044e88541116222b44328417016d000613f801f134e0c0c01f89ab0002032c0a54001807e26ac00080cb02b500064d382f905c600fc4d58357005e0fdc10b8381097a130427a852d00da06fc00088f7009a2422000c35700a60e0400084bd09ea071405584230876032c070818310f901b60ab88b4805f269c17c82e31256214420b802f10a60ca41ce850909fe0b4403680e2805f06fc42c89a712560be401f80d106ae014c428841704e60fb450e839513b600bc1e285150a82149c203813c809b014c1e7845704ee118c1e8843d111e14dc1ca842f009900760608015003a003400582c3075a065c01f891501a202bc10e814908b603ca00ec4590039018643488a904de22ba00ec0c1002a018415c801c81e7107c054407b8f3a069c3ce80bf002a20e40e8807b006e1f2a078c2170ff502fe00a88bc805b00b41b580a3065d02e646283cd0906243a037c09505c6027a015c02b00dd02ae10b81fe814f0c8c053401588e211e400a86bc813f028c3e54061854622843fd88390722))) (q (ReplayFast.packedGroup 4 0x1c048800f00da1f2a007c32f0146030400886bd009e039c007828705c60a8c0b8400f809e003c06740118d7a001c009849d034e00341518091009e03040ec806d0f16005c13487e5005e00441f987b90f5e1e3407f8026802f1af4003803500270034034401184be1ada002c8b7024601ea001c27f001a06a400880370026001400140138d7a003413f81a9002200dc07587cb0572268400a82b3080a0c74024803f0072011c12980c11332029c0408097059614fc18784e9075625d44b186b28023084c0028738800f004406081d9002a001c00982b5057200344cc801d03c6005c00c8021002a013c45087cb03a20264137884e8043001c0088013056a00740314019802a078c06081d9009e018422a4017802a0602009c0790023004c01e80c106de008412980230032098c0168011002e00a2008c04f018200f4009802104a6006410c8023035200040ec8015000e0a8c3ce87cf0f6e1f443e1802b0fa60f9c0bd89dd081a0fec21184410992004430983d28033008c0c980c1007a06a40008187000e0a8c1b7803700e206bc0ea84d109aa134c2558521095e139400c826b0056051c383401980320dbc36c4021817603040d4804f0066012c010803b006e097413081cd002e1a1a01dc18b139607d40f98525036206dc06480510806) (q (ReplayFast.packedGroup 3 0x2415186bc801300240084003830e000a005c187003e0034005804c8023041c0068135006d00360c3800d0007000c034400d802e00340098015030e00441ee40138026086c0834013843a00640098187002a007401b81170ff6085c06c401d830e00540f1801f0062080c0c484c309e2228400e82808033008c00f8187003200dc1eb80730041006601180130406028c17180191141008e00386bc803b0b8c0514013802a228435e82a3003e061c0038013003a0f5c02d88b7009e074424b827d0f6d008607888aa803b004c3a04019876e099200bc01f030e0152009c19d03a20d42008c049019a02ba007c0c10d7a) (ReplayFast.packedGroup 2 0xa86bd003e000c0d48005095200040604005800e000c0ae8003033e098c11282190476064c060879d116e1fec00280250072011c03a80df12aa253400787cb0d2a1a1c2c586910d1a1a1404680c306f2279c09580d700b1001600287fa800720e4004800b08b2000c00d40098006)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok13868 : (runProg 6 (evenMask 217) (s13868,get4 s13868 0) p13868).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H3_R1_H2_R1.H2 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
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
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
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
  have Z250 := (m.upC 5 0 [4, 7, 21] (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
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
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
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
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z686 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z727 := (m.upC 14 0 [15, 10] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
  have Z741 := (m.lowC 14 0 [15, 12, 10, 6, 30, 46] (by decide))
  have Z742 := (m.upC 14 1 [15, 12] (by decide))
  have Z743 := (m.upC 14 1 [15, 10] (by decide))
  have Z747 := (m.upC 14 1 [12, 10] (by decide))
  have Z748 := (m.upC 14 1 [12, 6] (by decide))
  have Z751 := (m.upC 14 1 [10, 6] (by decide))
  have Z757 := (m.lowC 14 1 [15, 12, 10, 6, 30, 46] (by decide))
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
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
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
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1295 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1298 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1307 := (m.upC 25 0 [29, 9, 57] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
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
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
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
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1941 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1944 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1958 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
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
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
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
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
  have Z2518 := (m.upC 48 0 [52, 56] (by decide))
  have Z2524 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2530 := (m.upC 48 1 [50, 52] (by decide))
  have Z2531 := (m.upC 48 1 [50, 56] (by decide))
  have Z2532 := (m.upC 48 1 [50, 32] (by decide))
  have Z2534 := (m.upC 48 1 [52, 56] (by decide))
  have Z2535 := (m.upC 48 1 [52, 32] (by decide))
  have Z2537 := (m.upC 48 1 [56, 32] (by decide))
  have Z2538 := (m.upC 48 1 [56, 16] (by decide))
  have Z2540 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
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
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2917 := (m.upC 56 0 [57, 60, 48] (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2988 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3073 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3139 := (m.upC 60 0 [62, 52, 28] (by decide))
  have Z3140 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3216 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3217 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3218 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [63, 60] (by decide))
  have Z3249 := (m.upC 62 1 [63, 58] (by decide))
  have Z3250 := (m.upC 62 1 [63, 54] (by decide))
  have Z3251 := (m.upC 62 1 [63, 46] (by decide))
  have Z3252 := (m.upC 62 1 [63, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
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
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3992 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z4000 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 44] [16] 1 0 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4033 := (m.poolC true [7, 47] [16] 0 0 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4035 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4049 := (m.poolC true [11, 13] [16] 0 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4072 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4136 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4145 := (m.poolC true [13, 31] [16] 0 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4320 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4326 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4336 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4342 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4344 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [22, 44] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4424 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4428 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4482 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4488 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4508 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [31, 44] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4539 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4540 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4554 := (m.poolC true [35, 37] [16] 1 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4630 := (m.poolC true [38, 44] [16] 1 0 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4638 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4660 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [44, 55] [16] 1 0 (by decide))
  have Z4700 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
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
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z6465 := (m.poolC false [27, 39] [30] 0 0 (by decide))
  have Z6467 := (m.poolC false [27, 39] [46] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 39, 40] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 20, 45] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 24, 39] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 39, 40] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 40, 43] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [17, 20, 45] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [17, 39, 40] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [20, 24, 39] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [20, 29, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [20, 29, 45] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [20, 39, 45] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [20, 39, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [24, 34, 39] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [24, 39, 40] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [24, 39, 53] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [27, 29, 40] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [27, 39, 40] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [27, 40, 43] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [27, 40, 45] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [29, 36, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [29, 43, 53] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 39, 40] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 40, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 39, 53] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 39, 57] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [39, 40, 43] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [39, 40, 45] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [39, 40, 57] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [39, 45, 57] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h22 h28 h40 h76 h78 h84 h86 h88 h92 h104 h106 h114 h126 h128
  have u22 := posOk (f:=f) (i:=22) ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mpr h22)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u40 := negOk (f:=f) (i:=40) (fun eq => h40 ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u20 := (R u84 Z970 84)
  have u24 := (R u88 Z1182 88)
  have u49 := Z2507
  have u113 := Z2508
  have u62 := (R u126 Z3177 126)
  have u63 := Z3230
  have u127 := Z3231
  have u125 := (R u128 (R u127 Z3248 127) 128)
  have u123 := (R u128 (R u127 Z3249 127) 128)
  have u119 := (R u128 (R u127 Z3250 127) 128)
  have u111 := (R u128 (R u127 Z3251 127) 128)
  have u95 := (R u128 (R u127 Z3252 127) 128)
  have u64 := (R u128 Z3264 128)
  have u124 := (R u128 (R u127 (R u126 Z3291 126) 127) 128)
  have u120 := (R u128 (R u127 (R u126 Z3292 126) 127) 128)
  have u112 := (R u128 (R u127 (R u126 Z3293 126) 127) 128)
  have u96 := (R u128 (R u127 (R u126 Z3294 126) 127) 128)
  have u31 := (R (R (R (R Z6465 u28 28) u40 40) u92 92) u104 104)
  have u47 := (R (R (R (R Z6467 u28 28) u40 40) u92 92) u104 104)
  have good : Claims4 f s13868 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R (R Z7114 u28 28) u92 92),(R u1 Z3 1),(R u1 Z3 1)⟩,Z1287,(R u113 Z2636 113),(R Z4516 u96 96)⟩,⟨⟨(R u65 Z233 65),(R (R Z7472 u40 40) u104 104),(R u65 Z233 65),(R u65 Z233 65)⟩,Z1735,(R u126 (R Z3228 u125 125) 126),(R (R Z4887 u106 106) u124 124)⟩,⟨⟨Z478,(R (R Z7823 u40 40) u104 104),Z478,Z478⟩,Z1967,Z3680,(R (R Z5139 u78 78) u96 96)⟩,⟨(R u113 (R u65 Z853 65) 113),Z2252,(R Z4034 u112 112),(R (R (R Z5848 u106 106) u112 112) u124 124)⟩⟩,⟨⟨⟨(R u65 Z34 65),Z7165,(R u65 Z34 65),(R u65 Z34 65)⟩,Z1323,Z2753,Z4592⟩,⟨⟨(R Z296 u86 86),(R (R (R (R Z7645 u28 28) u40 40) u92 92) u104 104),(R Z296 u86 86),(R Z296 u86 86)⟩,Z1817,Z3397,(R (R Z4972 u76 76) u106 106)⟩,⟨Z567,(R (R (R Z2027 u104 104) u111 111) u119 119),Z3762,(R (R Z5183 u78 78) u112 112)⟩,⟨(R u84 Z999 84),Z2326,(R (R Z4116 u76 76) u124 124),(R (R Z6828 u28 28) u92 92)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z7237 u28 28) u92 92),(R u65 Z69 65),(R u65 Z69 65)⟩,Z1447,(R u49 Z2921 49),(R (R Z4664 u106 106) u120 120)⟩,⟨⟨Z353,(R (R Z7673 u28 28) u92 92),Z353,Z353⟩,(R Z1866 u104 104),Z3493,(R (R Z5019 u76 76) u124 124)⟩,⟨Z689,Z2143,Z3842,(R Z5573 u112 112)⟩,⟨(R u22 Z1081 22),(R u126 Z2382 126),(R (R Z4176 u78 78) u112 112),Z6942⟩⟩,⟨⟨⟨(R Z164 u20 20),Z7292,(R Z164 u20 20),(R Z164 u20 20)⟩,(R u22 Z1517 22),(R u63 Z3025 63),(R Z4743 u76 76)⟩,⟨⟨(R u1 Z426 1),(R (R Z7748 u40 40) u104 104),(R u1 Z426 1),(R u1 Z426 1)⟩,Z1923,Z3615,(R Z5088 u78 78)⟩,⟨(R (R (R u79 Z757 79) u95 95) u111 111),Z2219,(R Z3976 u76 76),(R Z5775 u112 112)⟩,⟨(R u88 Z1161 88),(R u113 Z2538 113),(R Z4364 u124 124),(R (R Z7009 u40 40) u104 104)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z7132,(R u1 Z12 1),(R u1 Z12 1)⟩,Z1295,Z2664,(R Z4524 u96 96)⟩,⟨⟨Z244,(R (R Z7577 u28 28) u92 92),Z244,Z244⟩,(R (R Z1759 u106 106) u114 114),Z3318,(R (R Z4911 u76 76) u78 78)⟩,⟨⟨(R (R Z509 u76 76) u106 106),(R (R Z7830 u40 40) u104 104),(R (R Z509 u76 76) u106 106),(R (R Z509 u76 76) u106 106)⟩,(R Z1971 u104 104),Z3701,(R (R (R Z5145 u78 78) u96 96) u120 120)⟩,⟨(R Z888 u20 20),Z2256,(R Z4044 u124 124),(R (R Z6719 u28 28) u92 92)⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z7181 u40 40) u104 104),(R u1 Z39 1),(R u1 Z39 1)⟩,Z1333,(R (R (R Z2802 u86 86) u114 114) u120 120),(R Z4624 u106 106)⟩,⟨⟨Z300,(R (R Z7650 u28 28) u92 92),Z300,Z300⟩,Z1828,Z3432,(R Z4981 u76 76)⟩,⟨Z618,Z2108,Z3767,Z5465⟩,⟨(R u88 (R u84 Z1009 84) 88),(R (R Z2347 u111 111) u125 125),(R Z4140 u78 78),(R (R Z6867 u40 40) u104 104)⟩⟩,⟨⟨⟨(R u1 Z92 1),Z7247,(R u1 Z92 1),(R u1 Z92 1)⟩,Z1490,(R u113 Z2958 113),(R Z4688 u124 124)⟩,⟨⟨(R (R Z378 u24 24) u40 40),(R (R Z7679 u28 28) u92 92),(R (R Z378 u24 24) u40 40),(R (R Z378 u24 24) u40 40)⟩,(R Z1870 u104 104),Z3500,(R (R Z5029 u76 76) u106 106)⟩,⟨Z693,Z2148,Z3849,(R (R Z5656 u96 96) u106 106)⟩,⟨(R u22 Z1085 22),(R (R Z2477 u47 47) u64 64),Z4320,(R (R Z6972 u28 28) u92 92)⟩⟩,⟨⟨⟨(R u84 Z183 84),(R (R Z7341 u28 28) u92 92),(R u84 Z183 84),(R u84 Z183 84)⟩,(R (R (R Z1629 u28 28) u31 31) u64 64),(R (R Z3094 u28 28) u64 64),(R (R Z4757 u78 78) u96 96)⟩,⟨⟨(R u65 Z441 65),Z7754,(R u65 Z441 65),(R u65 Z441 65)⟩,Z1931,Z3619,(R (R Z5108 u78 78) u106 106)⟩,⟨(R u15 Z762 15),(R (R Z2238 u111 111) u123 123),Z4000,(R (R Z5798 u106 106) u112 112)⟩,⟨Z1235,(R u49 Z2544 49),Z4436,(R (R Z7021 u40 40) u104 104)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z7138 u40 40) u104 104),(R u65 Z21 65),(R u65 Z21 65)⟩,Z1305,(R u84 Z2683 84),(R (R Z4538 u96 96) u112 112)⟩,⟨⟨(R u22 Z261 22),(R (R Z7617 u40 40) u104 104),(R u22 Z261 22),(R u22 Z261 22)⟩,Z1765,Z3328,(R (R (R Z4917 u76 76) u78 78) u112 112)⟩,⟨⟨(R u15 Z513 15),Z7848,(R u15 Z513 15),(R u15 Z513 15)⟩,(R Z1976 u104 104),Z3733,(R (R Z5161 u78 78) u112 112)⟩,⟨(R Z940 u20 20),Z2260,(R Z4072 u76 76),(R (R Z6736 u28 28) u92 92)⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R Z7215 u28 28) u92 92),(R u1 Z43 1),(R u1 Z43 1)⟩,(R Z1338 u92 92),(R u63 Z2815 63),(R Z4634 u112 112)⟩,⟨⟨(R u79 Z328 79),(R (R (R (R Z7660 u28 28) u40 40) u92 92) u104 104),(R u79 Z328 79),(R u79 Z328 79)⟩,Z1846,Z3460,(R (R (R Z5005 u76 76) u96 96) u106 106)⟩,⟨(R u79 Z656 79),(R Z2133 u106 106),Z3794,(R Z5521 u96 96)⟩,⟨(R u22 Z1025 22),Z2352,(R (R Z4146 u78 78) u96 96),(R (R Z6910 u40 40) u104 104)⟩⟩,⟨⟨⟨(R u65 Z127 65),(R (R Z7265 u40 40) u104 104),(R u65 Z127 65),(R u65 Z127 65)⟩,(R (R Z1499 u95 95) u125 125),(R Z2987 u62 62),(R Z4704 u124 124)⟩,⟨⟨(R u88 Z393 88),(R (R Z7687 u28 28) u92 92),(R u88 Z393 88),(R u88 Z393 88)⟩,Z1896,Z3530,(R (R (R Z5038 u76 76) u106 106) u112 112)⟩,⟨(R u15 Z731 15),Z2152,Z3864,(R (R Z5725 u96 96) u106 106)⟩,⟨(R u22 Z1095 22),(R u49 Z2518 49),Z4340,(R (R Z6980 u28 28) u92 92)⟩⟩,⟨⟨⟨(R u1 Z201 1),(R (R (R (R Z7427 u28 28) u40 40) u92 92) u104 104),(R u1 Z201 1),(R u1 Z201 1)⟩,(R u49 (R u1 Z1675 1) 49),(R u128 (R u126 Z3214 126) 128),(R Z4827 u96 96)⟩,⟨⟨(R u65 Z450 65),Z7765,(R u65 Z450 65),(R u65 Z450 65)⟩,Z1942,Z3639,(R (R Z5127 u78 78) u96 96)⟩,⟨(R u15 Z766 15),Z2243,Z4016,(R (R Z5819 u106 106) u112 112)⟩,⟨Z1265,(R u49 Z2548 49),(R Z4460 u120 120),(R (R Z7046 u40 40) u104 104)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R Z7157 u40 40) u104 104),(R u65 Z28 65),(R u65 Z28 65)⟩,Z1319,(R u113 Z2732 113),(R (R Z4544 u96 96) u120 120)⟩,⟨⟨Z269,(R (R Z7638 u28 28) u92 92),Z269,Z269⟩,Z1799,Z3357,(R (R Z4959 u76 76) u106 106)⟩,⟨(R u79 Z551 79),(R (R Z2001 u40 40) u47 47),Z3758,(R (R Z5173 u78 78) u106 106)⟩,⟨(R u84 Z951 84),(R (R (R (R Z2294 u76 76) u106 106) u112 112) u124 124),(R (R Z4096 u76 76) u106 106),(R (R Z6811 u40 40) u104 104)⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R (R (R Z7231 u28 28) u40 40) u92 92) u104 104),(R u65 Z65 65),(R u65 Z65 65)⟩,(R (R Z1388 u92 92) u95 95),(R (R (R Z2884 u24 24) u40 40) u64 64),(R Z4644 u124 124)⟩,⟨⟨(R u79 Z341 79),(R (R (R (R Z7669 u28 28) u40 40) u92 92) u104 104),(R u79 Z341 79),(R u79 Z341 79)⟩,Z1858,Z3465,(R (R Z5014 u76 76) u106 106)⟩,⟨(R u79 Z660 79),Z2139,Z3829,(R (R Z5540 u96 96) u124 124)⟩,⟨(R Z1070 u86 86),Z2359,(R Z4160 u78 78),Z6927⟩⟩,⟨⟨⟨Z139,(R (R Z7275 u40 40) u104 104),Z139,Z139⟩,(R u22 Z1505 22),(R Z2991 u62 62),(R (R Z4724 u120 120) u124 124)⟩,⟨⟨(R u1 Z411 1),(R (R Z7716 u40 40) u104 104),(R u1 Z411 1),(R u1 Z411 1)⟩,Z1918,Z3553,(R (R Z5045 u76 76) u124 124)⟩,⟨(R u79 Z743 79),Z2156,Z3880,(R (R (R Z5736 u96 96) u106 106) u124 124)⟩,⟨Z1129,(R u113 Z2532 113),Z4352,Z6987⟩⟩,⟨⟨⟨(R u65 Z225 65),Z7440,(R u65 Z225 65),(R u65 Z225 65)⟩,(R u113 (R u65 Z1701 65) 113),(R u128 (R u126 Z3218 126) 128),(R Z4853 u96 96)⟩,⟨⟨Z471,(R (R Z7802 u40 40) u104 104),Z471,Z471⟩,Z1957,Z3649,(R (R Z5134 u78 78) u112 112)⟩,⟨(R u49 (R u1 Z821 1) 49),Z2248,Z4028,(R (R Z5841 u106 106) u124 124)⟩,⟨Z1274,(R u49 Z2597 49),Z4492,(R (R Z7108 u28 28) u92 92)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R (R Z7117 u28 28) u92 92),(R u1 Z6 1),(R u1 Z6 1)⟩,Z1288,(R (R Z2645 u119 119) u123 123),(R Z4518 u96 96)⟩,⟨⟨(R u65 Z237 65),(R (R Z7473 u40 40) u104 104),(R u65 Z237 65),(R u65 Z237 65)⟩,Z1736,(R u63 Z3241 63),(R (R Z4899 u112 112) u124 124)⟩,⟨⟨Z484,(R (R Z7826 u40 40) u104 104),Z484,Z484⟩,Z1968,Z3684,(R (R Z5140 u78 78) u96 96)⟩,⟨(R u113 (R u65 Z856 65) 113),Z2253,(R Z4035 u112 112),(R (R (R Z5850 u106 106) u120 120) u124 124)⟩⟩,⟨⟨⟨(R u1 Z36 1),Z7169,(R u1 Z36 1),(R u1 Z36 1)⟩,Z1324,(R u22 Z2757 22),Z4600⟩,⟨⟨(R (R Z297 u78 78) u86 86),(R (R Z7646 u28 28) u92 92),(R (R Z297 u78 78) u86 86),(R (R Z297 u78 78) u86 86)⟩,Z1818,Z3399,(R Z4973 u76 76)⟩,⟨Z580,(R (R (R Z2028 u104 104) u111 111) u119 119),Z3763,(R (R (R Z5187 u78 78) u112 112) u120 120)⟩,⟨(R u88 (R u84 Z1002 84) 88),(R (R Z2342 u111 111) u125 125),(R Z4130 u78 78),(R (R Z6849 u40 40) u104 104)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z7241 u40 40) u104 104),(R u65 Z70 65),(R u65 Z70 65)⟩,Z1478,(R u49 Z2932 49),(R (R Z4668 u106 106) u124 124)⟩,⟨⟨Z354,(R (R Z7674 u28 28) u92 92),Z354,Z354⟩,(R Z1867 u104 104),Z3495,(R (R Z5022 u76 76) u106 106)⟩,⟨Z690,Z2144,Z3843,(R (R Z5582 u112 112) u124 124)⟩,⟨(R u22 Z1082 22),(R (R (R Z2396 u78 78) u106 106) u112 112),(R (R Z4178 u78 78) u120 120),(R (R Z6959 u28 28) u92 92)⟩⟩,⟨⟨⟨(R Z165 u20 20),(R (R Z7332 u28 28) u92 92),(R Z165 u20 20),(R Z165 u20 20)⟩,(R u126 Z1533 126),Z3073,(R (R Z4744 u76 76) u106 106)⟩,⟨⟨(R u65 Z434 65),(R (R Z7749 u40 40) u104 104),(R u65 Z434 65),(R u65 Z434 65)⟩,Z1924,Z3616,(R Z5094 u78 78)⟩,⟨(R u15 Z759 15),Z2224,(R Z3978 u78 78),(R Z5777 u124 124)⟩,⟨(R (R Z1181 u95 95) u119 119),(R (R u113 Z2540 113) u114 114),Z4424,(R (R Z7018 u40 40) u104 104)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z7133,(R u1 Z18 1),(R u1 Z18 1)⟩,Z1296,(R Z2669 u20 20),(R (R Z4528 u96 96) u106 106)⟩,⟨⟨Z247,(R (R Z7598 u40 40) u104 104),Z247,Z247⟩,(R Z1760 u106 106),Z3319,(R (R Z4912 u76 76) u78 78)⟩,⟨⟨(R (R Z510 u78 78) u106 106),(R (R Z7831 u40 40) u104 104),(R (R Z510 u78 78) u106 106),(R (R Z510 u78 78) u106 106)⟩,(R Z1972 u104 104),Z3718,(R (R (R Z5146 u78 78) u96 96) u124 124)⟩,⟨(R u84 Z904 84),Z2257,(R (R Z4049 u76 76) u78 78),(R (R Z6724 u40 40) u104 104)⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R Z7195 u40 40) u104 104),(R u1 Z40 1),(R u1 Z40 1)⟩,Z1334,(R u63 Z2808 63),Z4628⟩,⟨⟨(R u15 Z308 15),(R (R Z7651 u28 28) u92 92),(R u15 Z308 15),(R u15 Z308 15)⟩,Z1833,Z3434,(R (R Z5002 u76 76) u96 96)⟩,⟨(R u15 Z621 15),Z2125,Z3773,(R Z5484 u112 112)⟩,⟨(R u88 (R u84 Z1015 84) 88),Z2348,(R Z4142 u78 78),(R (R Z6889 u28 28) u92 92)⟩⟩,⟨⟨⟨(R u1 Z101 1),Z7255,(R u1 Z101 1),(R u1 Z101 1)⟩,(R (R Z1495 u95 95) u125 125),(R (R Z2961 u123 123) u125 125),(R Z4696 u112 112)⟩,⟨⟨(R (R Z379 u24 24) u40 40),(R (R Z7681 u28 28) u92 92),(R (R Z379 u24 24) u40 40),(R (R Z379 u24 24) u40 40)⟩,Z1871,Z3505,(R (R Z5032 u76 76) u112 112)⟩,⟨Z694,Z2149,Z3854,(R (R Z5659 u96 96) u112 112)⟩,⟨(R u22 Z1086 22),(R (R (R Z2478 u40 40) u47 47) u64 64),(R Z4326 u96 96),(R (R (R (R Z6975 u28 28) u40 40) u92 92) u104 104)⟩⟩,⟨⟨⟨(R u84 Z186 84),(R (R Z7381 u40 40) u104 104),(R u84 Z186 84),(R u84 Z186 84)⟩,(R (R (R Z1630 u24 24) u31 31) u64 64),(R (R Z3096 u28 28) u64 64),(R (R Z4761 u78 78) u106 106)⟩,⟨⟨(R u65 Z446 65),Z7755,(R u65 Z446 65),(R u65 Z446 65)⟩,Z1933,Z3620,(R (R Z5111 u78 78) u112 112)⟩,⟨(R u15 Z763 15),(R (R Z2240 u111 111) u123 123),Z4002,(R (R Z5800 u106 106) u124 124)⟩,⟨Z1239,(R u49 Z2545 49),Z4440,Z7029⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z7152 u40 40) u104 104),(R u65 Z22 65),(R u65 Z22 65)⟩,Z1306,(R (R (R Z2694 u114 114) u120 120) u124 124),(R (R Z4539 u96 96) u112 112)⟩,⟨⟨Z262,(R (R Z7633 u28 28) u92 92),Z262,Z262⟩,Z1788,Z3351,(R (R (R Z4918 u76 76) u78 78) u120 120)⟩,⟨⟨(R u15 Z518 15),Z7852,(R u15 Z518 15),(R u15 Z518 15)⟩,Z1977,Z3735,(R (R Z5163 u78 78) u124 124)⟩,⟨(R Z941 u20 20),Z2261,(R (R Z4080 u76 76) u96 96),Z6738⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z7220 u40 40) u104 104),(R u1 Z44 1),(R u1 Z44 1)⟩,(R Z1340 u92 92),(R u63 Z2826 63),(R Z4636 u112 112)⟩,⟨⟨(R u79 Z331 79),(R (R Z7662 u28 28) u92 92),(R u79 Z331 79),(R u79 Z331 79)⟩,Z1847,Z3462,(R (R (R Z5008 u76 76) u96 96) u112 112)⟩,⟨(R u79 Z657 79),(R Z2134 u106 106),Z3799,(R Z5525 u106 106)⟩,⟨(R u22 Z1027 22),Z2353,(R (R Z4148 u78 78) u96 96),Z6912⟩⟩,⟨⟨⟨(R u65 Z128 65),(R (R Z7272 u40 40) u104 104),(R u65 Z128 65),(R u65 Z128 65)⟩,Z1500,(R Z2988 u62 62),(R (R Z4710 u112 112) u120 120)⟩,⟨⟨(R Z401 u104 104),(R (R Z7690 u40 40) u104 104),(R Z401 u104 104),(R Z401 u104 104)⟩,Z1905,Z3531,(R (R (R Z5039 u76 76) u106 106) u120 120)⟩,⟨(R u15 Z735 15),Z2153,Z3866,(R (R Z5729 u96 96) u120 120)⟩,⟨(R u22 Z1096 22),(R u49 Z2524 49),(R Z4342 u106 106),(R (R Z6981 u28 28) u92 92)⟩⟩,⟨⟨⟨(R u1 Z207 1),(R (R Z7432 u28 28) u92 92),(R u1 Z207 1),(R u1 Z207 1)⟩,(R u49 (R u1 Z1678 1) 49),(R u128 (R u126 Z3215 126) 128),(R Z4834 u112 112)⟩,⟨⟨(R u65 Z452 65),Z7768,(R u65 Z452 65),(R u65 Z452 65)⟩,Z1943,Z3641,(R Z5128 u78 78)⟩,⟨(R u15 Z767 15),Z2245,Z4018,(R (R Z5821 u106 106) u124 124)⟩,⟨Z1267,(R u49 Z2549 49),(R Z4470 u96 96),(R (R Z7075 u40 40) u104 104)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z7158,(R u65 Z29 65),(R u65 Z29 65)⟩,Z1320,(R u113 Z2733 113),(R (R Z4548 u96 96) u124 124)⟩,⟨⟨Z277,(R (R Z7640 u28 28) u92 92),Z277,Z277⟩,Z1800,Z3359,(R (R Z4968 u76 76) u96 96)⟩,⟨(R u79 Z555 79),(R (R Z2002 u40 40) u47 47),Z3759,(R (R (R Z5174 u78 78) u106 106) u112 112)⟩,⟨(R u84 Z952 84),Z2295,(R Z4098 u76 76),(R (R Z6818 u28 28) u92 92)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z7233 u28 28) u92 92),(R u65 Z66 65),(R u65 Z66 65)⟩,(R (R (R Z1389 u92 92) u95 95) u123 123),Z2912,(R Z4652 u106 106)⟩,⟨⟨(R u79 Z343 79),(R (R (R (R Z7670 u28 28) u40 40) u92 92) u104 104),(R u79 Z343 79),(R u79 Z343 79)⟩,Z1859,Z3467,(R Z5015 u76 76)⟩,⟨Z676,Z2140,Z3830,(R (R Z5568 u106 106) u112 112)⟩,⟨(R Z1071 u86 86),Z2361,(R (R Z4164 u78 78) u106 106),(R (R Z6934 u28 28) u92 92)⟩⟩,⟨⟨⟨Z141,(R (R Z7276 u40 40) u104 104),Z141,Z141⟩,(R u22 Z1508 22),(R u126 Z2998 126),(R (R Z4733 u76 76) u78 78)⟩,⟨⟨(R u1 Z414 1),(R (R Z7717 u40 40) u104 104),(R u1 Z414 1),(R u1 Z414 1)⟩,Z1919,Z3575,(R (R (R Z5051 u76 76) u112 112) u120 120)⟩,⟨(R u79 Z747 79),Z2189,Z3881,(R (R (R Z5748 u96 96) u112 112) u124 124)⟩,⟨(R (R Z1153 u24 24) u31 31),(R u113 Z2534 113),(R Z4354 u112 112),Z6988⟩⟩,⟨⟨⟨(R u65 Z226 65),Z7443,(R u65 Z226 65),(R u65 Z226 65)⟩,(R u113 (R u65 Z1704 65) 113),(R u126 Z3220 126),(R (R Z4855 u96 96) u112 112)⟩,⟨⟨Z472,(R (R Z7818 u40 40) u104 104),Z472,Z472⟩,Z1958,Z3651,(R (R Z5135 u78 78) u120 120)⟩,⟨(R u49 (R u1 Z827 1) 49),Z2249,Z4030,(R (R Z5843 u106 106) u112 112)⟩,⟨Z1283,(R u49 Z2598 49),(R Z4498 u112 112),(R (R (R (R Z7111 u28 28) u40 40) u92 92) u104 104)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R (R Z7121 u40 40) u104 104),(R u1 Z7 1),(R u1 Z7 1)⟩,Z1293,Z2647,(R Z4520 u96 96)⟩,⟨⟨(R u65 Z238 65),(R (R Z7567 u28 28) u92 92),(R u65 Z238 65),(R u65 Z238 65)⟩,Z1737,(R (R u63 (R (R Z3247 u31 31) u47 47) 63) u64 64),(R (R Z4908 u76 76) u78 78)⟩,⟨⟨(R (R (R Z507 u76 76) u78 78) u106 106),(R (R Z7828 u40 40) u104 104),(R (R (R Z507 u76 76) u78 78) u106 106),(R (R (R Z507 u76 76) u78 78) u106 106)⟩,Z1969,Z3686,(R (R (R Z5141 u78 78) u96 96) u106 106)⟩,⟨(R u113 (R u65 Z857 65) 113),Z2254,(R Z4036 u112 112),(R (R Z5858 u112 112) u124 124)⟩⟩,⟨⟨⟨(R u1 Z37 1),Z7172,(R u1 Z37 1),(R u1 Z37 1)⟩,Z1331,(R u22 Z2769 22),(R Z4608 u112 112)⟩,⟨⟨(R (R Z298 u78 78) u86 86),(R (R Z7647 u28 28) u92 92),(R (R Z298 u78 78) u86 86),(R (R Z298 u78 78) u86 86)⟩,Z1822,Z3412,(R (R Z4975 u76 76) u112 112)⟩,⟨(R Z588 u28 28),(R (R Z2029 u111 111) u119 119),Z3764,(R Z5456 u96 96)⟩,⟨(R u88 (R u84 Z1003 84) 88),(R (R Z2344 u111 111) u125 125),(R Z4132 u78 78),(R (R Z6863 u40 40) u104 104)⟩⟩,⟨⟨⟨(R u65 Z71 65),Z7243,(R u65 Z71 65),(R u65 Z71 65)⟩,Z1479,(R u113 Z2946 113),(R Z4680 u112 112)⟩,⟨⟨Z364,(R (R Z7677 u28 28) u92 92),Z364,Z364⟩,Z1868,Z3496,(R (R Z5025 u76 76) u112 112)⟩,⟨Z691,Z2145,Z3847,(R Z5653 u96 96)⟩,⟨(R u22 Z1083 22),(R (R (R Z2475 u40 40) u47 47) u64 64),(R (R Z4180 u78 78) u120 120),(R (R Z6964 u40 40) u104 104)⟩⟩,⟨⟨⟨(R Z166 u20 20),(R (R (R (R Z7336 u28 28) u40 40) u92 92) u104 104),(R Z166 u20 20),(R Z166 u20 20)⟩,(R (R (R Z1547 u78 78) u86 86) u96 96),Z3085,(R (R Z4747 u76 76) u112 112)⟩,⟨⟨(R u65 Z437 65),(R (R Z7750 u40 40) u104 104),(R u65 Z437 65),(R u65 Z437 65)⟩,Z1929,Z3617,(R Z5103 u78 78)⟩,⟨(R u15 Z760 15),(R (R Z2236 u111 111) u123 123),(R Z3980 u78 78),(R (R Z5784 u112 112) u124 124)⟩,⟨(R u88 (R u84 Z1214 84) 88),(R u49 Z2542 49),(R Z4428 u96 96),(R (R Z7019 u40 40) u104 104)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z7135,(R u65 Z19 65),(R u65 Z19 65)⟩,Z1297,(R Z2670 u20 20),(R Z4532 u96 96)⟩,⟨⟨(R u22 Z250 22),(R (R Z7612 u40 40) u104 104),(R u22 Z250 22),(R u22 Z250 22)⟩,(R (R Z1762 u106 106) u114 114),Z3320,(R (R Z4913 u76 76) u78 78)⟩,⟨⟨(R (R (R Z511 u76 76) u78 78) u106 106),(R (R Z7832 u40 40) u104 104),(R (R (R Z511 u76 76) u78 78) u106 106),(R (R (R Z511 u76 76) u78 78) u106 106)⟩,(R Z1973 u104 104),Z3719,(R (R Z5158 u78 78) u106 106)⟩,⟨(R (R Z915 u86 86) u114 114),Z2258,(R (R Z4052 u76 76) u78 78),Z6726⟩⟩,⟨⟨⟨(R u1 Z41 1),Z7197,(R u1 Z41 1),(R u1 Z41 1)⟩,(R Z1336 u92 92),(R u63 Z2811 63),Z4630⟩,⟨⟨(R u15 Z309 15),(R (R (R (R Z7653 u28 28) u40 40) u92 92) u104 104),(R u15 Z309 15),(R u15 Z309 15)⟩,Z1834,Z3452,(R (R Z5003 u76 76) u96 96)⟩,⟨(R u15 Z622 15),(R Z2130 u106 106),Z3774,(R (R Z5490 u106 106) u112 112)⟩,⟨(R (R u84 Z1020 84) u92 92),Z2349,(R Z4144 u78 78),(R (R Z6894 u40 40) u104 104)⟩⟩,⟨⟨⟨(R u1 Z104 1),Z7256,(R u1 Z104 1),(R u1 Z104 1)⟩,(R (R Z1496 u95 95) u125 125),Z2965,(R Z4698 u120 120)⟩,⟨⟨(R u88 Z382 88),(R (R Z7683 u28 28) u92 92),(R u88 Z382 88),(R u88 Z382 88)⟩,Z1873,Z3506,(R (R Z5034 u76 76) u124 124)⟩,⟨Z695,Z2150,Z3860,(R (R Z5660 u96 96) u120 120)⟩,⟨(R u22 Z1093 22),(R (R (R Z2479 u40 40) u47 47) u64 64),(R Z4328 u96 96),(R (R Z6977 u28 28) u92 92)⟩⟩,⟨⟨⟨Z194,(R (R Z7416 u40 40) u104 104),Z194,Z194⟩,(R (R (R (R Z1631 u24 24) u28 28) u31 31) u64 64),(R u63 Z3139 63),(R (R Z4764 u78 78) u112 112)⟩,⟨⟨(R u65 Z447 65),Z7758,(R u65 Z447 65),(R u65 Z447 65)⟩,Z1934,Z3632,(R (R Z5112 u78 78) u120 120)⟩,⟨(R u15 Z764 15),(R (R Z2241 u111 111) u123 123),(R Z4006 u96 96),(R Z5807 u112 112)⟩,⟨Z1260,(R u49 Z2546 49),(R Z4444 u106 106),Z7030⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z7154 u40 40) u104 104),(R u65 Z23 65),(R u65 Z23 65)⟩,Z1307,Z2700,(R (R Z4540 u96 96) u112 112)⟩,⟨⟨(R u22 Z263 22),(R (R (R (R Z7636 u28 28) u40 40) u92 92) u104 104),(R u22 Z263 22),(R u22 Z263 22)⟩,Z1789,Z3352,(R (R (R Z4919 u76 76) u78 78) u124 124)⟩,⟨(R u15 Z519 15),Z1989,Z3739,(R (R Z5165 u78 78) u106 106)⟩,⟨(R u84 Z948 84),Z2262,(R Z4086 u76 76),(R (R Z6752 u28 28) u92 92)⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z7227 u28 28) u92 92),(R u1 Z45 1),(R u1 Z45 1)⟩,(R (R Z1364 u28 28) u31 31),(R (R Z2881 u24 24) u64 64),(R Z4638 u120 120)⟩,⟨⟨(R u79 Z335 79),(R (R (R (R Z7667 u28 28) u40 40) u92 92) u104 104),(R u79 Z335 79),(R u79 Z335 79)⟩,Z1852,Z3463,(R (R (R Z5009 u76 76) u96 96) u120 120)⟩,⟨(R u79 Z658 79),Z2137,Z3823,(R (R Z5535 u96 96) u106 106)⟩,⟨Z1063,Z2355,(R Z4156 u78 78),Z6913⟩⟩,⟨⟨⟨(R u65 Z129 65),(R (R Z7273 u40 40) u104 104),(R u65 Z129 65),(R u65 Z129 65)⟩,(R u22 Z1502 22),Z2989,(R (R Z4712 u112 112) u120 120)⟩,⟨⟨Z406,(R (R Z7705 u40 40) u104 104),Z406,Z406⟩,Z1906,Z3533,(R (R (R Z5040 u76 76) u106 106) u124 124)⟩,⟨(R (R (R u15 Z741 15) u31 31) u47 47),Z2154,Z3868,(R (R (R Z5734 u96 96) u106 106) u112 112)⟩,⟨(R (R u22 Z1097 22) u24 24),(R u113 Z2530 113),(R Z4344 u106 106),Z6982⟩⟩,⟨⟨⟨(R u1 Z212 1),(R (R Z7437 u40 40) u104 104),(R u1 Z212 1),(R u1 Z212 1)⟩,(R u49 (R u1 Z1679 1) 49),(R u128 (R u126 Z3216 126) 128),(R Z4850 u96 96)⟩,⟨⟨Z459,(R (R Z7781 u40 40) u104 104),Z459,Z459⟩,Z1944,Z3642,(R Z5130 u78 78)⟩,⟨(R u15 Z768 15),Z2246,Z4020,(R (R Z5833 u112 112) u124 124)⟩,⟨Z1268,(R u49 Z2550 49),Z4482,(R (R Z7100 u40 40) u104 104)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z7159,(R u65 Z30 65),(R u65 Z30 65)⟩,Z1321,(R u113 Z2745 113),Z4554⟩,⟨⟨Z286,(R (R Z7641 u28 28) u92 92),Z286,Z286⟩,Z1814,Z3375,(R Z4969 u76 76)⟩,⟨(R u79 Z556 79),(R (R (R Z2024 u104 104) u111 111) u119 119),Z3760,(R (R (R Z5175 u78 78) u106 106) u120 120)⟩,⟨Z969,Z2300,(R Z4100 u76 76),(R (R (R (R Z6822 u28 28) u40 40) u92 92) u104 104)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z7234 u28 28) u92 92),(R u65 Z67 65),(R u65 Z67 65)⟩,(R (R (R Z1390 u92 92) u95 95) u123 123),(R u49 Z2917 49),(R Z4656 u106 106)⟩,⟨⟨(R u79 Z344 79),(R (R (R (R Z7671 u28 28) u40 40) u92 92) u104 104),(R u79 Z344 79),(R u79 Z344 79)⟩,Z1860,Z3488,(R (R Z5017 u76 76) u112 112)⟩,⟨Z686,Z2141,Z3831,(R (R Z5569 u106 106) u120 120)⟩,⟨(R Z1072 u86 86),Z2363,(R Z4168 u78 78),(R (R Z6939 u40 40) u104 104)⟩⟩,⟨⟨⟨Z146,(R (R Z7277 u40 40) u104 104),Z146,Z146⟩,(R u22 Z1511 22),(R (R (R Z3015 u106 106) u114 114) u124 124),(R Z4737 u76 76)⟩,⟨⟨(R u1 Z415 1),Z7725,(R u1 Z415 1),(R u1 Z415 1)⟩,Z1920,Z3578,(R (R (R Z5052 u76 76) u112 112) u124 124)⟩,⟨(R u79 Z748 79),(R Z2212 u47 47),Z3885,(R (R Z5770 u106 106) u112 112)⟩,⟨(R u88 Z1156 88),(R u113 Z2535 113),(R Z4356 u112 112),Z6991⟩⟩,⟨⟨⟨(R u65 Z227 65),(R (R Z7461 u40 40) u104 104),(R u65 Z227 65),(R u65 Z227 65)⟩,(R u113 (R u65 Z1705 65) 113),(R u126 Z3221 126),(R Z4869 u106 106)⟩,⟨⟨Z475,(R (R Z7819 u40 40) u104 104),Z475,Z475⟩,Z1959,Z3661,(R (R Z5136 u78 78) u124 124)⟩,⟨(R u49 (R u1 Z831 1) 49),Z2250,Z4032,(R (R Z5845 u106 106) u124 124)⟩,⟨Z1285,(R u49 Z2610 49),(R Z4502 u120 120),(R (R Z7112 u28 28) u92 92)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z7131,(R u1 Z9 1),(R u1 Z9 1)⟩,Z1294,Z2652,(R Z4522 u96 96)⟩,⟨⟨(R u65 Z239 65),(R (R (R (R Z7571 u28 28) u40 40) u92 92) u104 104),(R u65 Z239 65),(R u65 Z239 65)⟩,Z1751,Z3317,(R (R (R Z4910 u76 76) u78 78) u96 96)⟩,⟨⟨(R (R (R Z508 u76 76) u78 78) u106 106),(R (R Z7829 u40 40) u104 104),(R (R (R Z508 u76 76) u78 78) u106 106),(R (R (R Z508 u76 76) u78 78) u106 106)⟩,Z1970,Z3697,(R (R (R Z5144 u78 78) u96 96) u112 112)⟩,⟨Z864,Z2255,(R Z4038 u120 120),(R (R (R Z5869 u112 112) u120 120) u124 124)⟩⟩,⟨⟨⟨(R u1 Z38 1),Z7179,(R u1 Z38 1),(R u1 Z38 1)⟩,Z1332,(R u126 Z2787 126),(R Z4616 u124 124)⟩,⟨⟨(R (R Z299 u78 78) u86 86),(R (R Z7648 u28 28) u92 92),(R (R Z299 u78 78) u86 86),(R (R Z299 u78 78) u86 86)⟩,Z1827,Z3418,(R (R Z4976 u76 76) u120 120)⟩,⟨(R Z590 u28 28),Z2084,Z3765,(R (R Z5457 u96 96) u106 106)⟩,⟨(R u88 (R u84 Z1008 84) 88),(R (R Z2345 u111 111) u125 125),(R Z4136 u78 78),(R (R Z6866 u40 40) u104 104)⟩⟩,⟨⟨⟨(R u1 Z91 1),Z7244,(R u1 Z91 1),(R u1 Z91 1)⟩,Z1481,(R u113 Z2947 113),(R Z4684 u120 120)⟩,⟨⟨(R (R Z377 u24 24) u40 40),(R (R Z7678 u28 28) u92 92),(R (R Z377 u24 24) u40 40),(R (R Z377 u24 24) u40 40)⟩,(R Z1869 u104 104),Z3498,(R (R Z5027 u76 76) u124 124)⟩,⟨Z692,Z2146,Z3848,(R Z5655 u96 96)⟩,⟨(R u22 Z1084 22),(R (R Z2476 u40 40) u47 47),(R (R Z4184 u78 78) u124 124),(R (R Z6971 u28 28) u92 92)⟩⟩,⟨⟨⟨(R Z167 u20 20),(R (R Z7339 u28 28) u92 92),(R Z167 u20 20),(R Z167 u20 20)⟩,(R (R (R Z1627 u24 24) u28 28) u31 31),(R (R Z3093 u28 28) u64 64),(R (R Z4749 u76 76) u124 124)⟩,⟨⟨(R u65 Z440 65),(R (R Z7752 u40 40) u104 104),(R u65 Z440 65),(R u65 Z440 65)⟩,Z1930,Z3618,(R (R Z5104 u78 78) u96 96)⟩,⟨(R u15 Z761 15),(R Z2237 u111 111),Z3992,(R Z5797 u106 106)⟩,⟨(R (R (R u88 (R Z1232 u86 86) 88) u96 96) u120 120),(R u49 Z2543 49),Z4432,(R (R Z7020 u40 40) u104 104)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z7136,(R u65 Z20 65),(R u65 Z20 65)⟩,Z1298,(R Z2671 u20 20),(R Z4536 u96 96)⟩,⟨⟨(R u22 Z259 22),(R (R Z7616 u40 40) u104 104),(R u22 Z259 22),(R u22 Z259 22)⟩,(R (R Z1763 u106 106) u114 114),Z3325,(R (R (R Z4914 u76 76) u78 78) u106 106)⟩,⟨⟨Z512,Z7839,Z512,Z512⟩,(R Z1974 u104 104),Z3722,(R Z5160 u78 78)⟩,⟨Z917,Z2259,(R Z4062 u76 76),Z6731⟩⟩,⟨⟨⟨(R u1 Z42 1),Z7198,(R u1 Z42 1),(R u1 Z42 1)⟩,(R Z1337 u92 92),(R u63 Z2814 63),Z4632⟩,⟨⟨(R u15 Z320 15),(R (R Z7658 u28 28) u92 92),(R u15 Z320 15),(R u15 Z320 15)⟩,Z1838,Z3456,(R (R Z5004 u76 76) u96 96)⟩,⟨(R u15 Z634 15),(R Z2131 u106 106),Z3793,(R (R Z5492 u106 106) u124 124)⟩,⟨Z1023,Z2350,(R (R Z4145 u78 78) u96 96),Z6896⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R Z7258 u40 40) u104 104),(R u65 Z126 65),(R u65 Z126 65)⟩,(R (R Z1497 u95 95) u125 125),Z2981,(R Z4700 u120 120)⟩,⟨⟨(R u88 Z391 88),(R (R Z7684 u28 28) u92 92),(R u88 Z391 88),(R u88 Z391 88)⟩,Z1892,Z3528,(R (R Z5036 u76 76) u106 106)⟩,⟨(R u15 Z727 15),Z2151,Z3861,(R (R Z5661 u96 96) u124 124)⟩,⟨(R u22 Z1094 22),(R u49 Z2511 49),Z4336,(R (R Z6979 u28 28) u92 92)⟩⟩,⟨⟨⟨(R u1 Z199 1),(R (R Z7423 u28 28) u92 92),(R u1 Z199 1),(R u1 Z199 1)⟩,(R u49 (R u1 Z1669 1) 49),(R u63 Z3140 63),(R Z4819 u106 106)⟩,⟨⟨(R u65 Z449 65),Z7761,(R u65 Z449 65),(R u65 Z449 65)⟩,Z1941,Z3633,(R (R Z5113 u78 78) u124 124)⟩,⟨(R u15 Z765 15),Z2242,(R Z4008 u96 96),(R (R Z5812 u112 112) u124 124)⟩,⟨Z1262,(R u49 Z2547 49),(R Z4456 u112 112),Z7043⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R (R Z7156 u40 40) u104 104),(R u65 Z27 65),(R u65 Z27 65)⟩,Z1308,(R u49 Z2706 49),(R (R Z4542 u96 96) u120 120)⟩,⟨⟨(R u22 Z267 22),(R (R Z7637 u28 28) u92 92),(R u22 Z267 22),(R u22 Z267 22)⟩,Z1796,Z3353,(R Z4952 u76 76)⟩,⟨(R u79 Z550 79),Z1990,Z3756,(R (R Z5168 u78 78) u112 112)⟩,⟨(R u84 Z950 84),(R (R (R (R Z2291 u76 76) u106 106) u112 112) u124 124),(R Z4088 u76 76),Z6754⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z7228 u28 28) u92 92),(R u65 Z62 65),(R u65 Z62 65)⟩,(R (R Z1366 u28 28) u31 31),(R (R (R Z2883 u24 24) u40 40) u64 64),(R Z4640 u120 120)⟩,⟨⟨(R u79 Z340 79),(R (R (R (R Z7668 u28 28) u40 40) u92 92) u104 104),(R u79 Z340 79),(R u79 Z340 79)⟩,Z1853,Z3464,(R (R (R Z5010 u76 76) u96 96) u124 124)⟩,⟨(R u79 Z659 79),Z2138,Z3826,(R (R Z5538 u96 96) u112 112)⟩,⟨Z1064,Z2357,(R Z4158 u78 78),(R (R Z6920 u28 28) u92 92)⟩⟩,⟨⟨⟨(R u65 Z130 65),(R (R Z7274 u40 40) u104 104),(R u65 Z130 65),(R u65 Z130 65)⟩,Z1503,(R Z2990 u62 62),(R (R Z4716 u112 112) u124 124)⟩,⟨⟨(R u1 Z408 1),(R (R Z7714 u40 40) u104 104),(R u1 Z408 1),(R u1 Z408 1)⟩,Z1913,Z3536,(R (R Z5043 u76 76) u112 112)⟩,⟨(R u79 Z742 79),Z2155,Z3875,(R (R (R Z5735 u96 96) u106 106) u120 120)⟩,⟨(R (R u22 Z1102 22) u24 24),(R u113 Z2531 113),Z4348,(R (R Z6985 u40 40) u104 104)⟩⟩,⟨⟨⟨(R u65 Z221 65),Z7439,(R u65 Z221 65),(R u65 Z221 65)⟩,(R u113 (R u65 Z1695 65) 113),(R u128 (R u126 Z3217 126) 128),(R (R Z4852 u96 96) u106 106)⟩,⟨⟨Z463,(R (R Z7801 u40 40) u104 104),Z463,Z463⟩,Z1956,Z3644,(R (R Z5131 u78 78) u106 106)⟩,⟨(R (R (R (R Z810 u76 76) u78 78) u96 96) u112 112),Z2247,(R Z4024 u106 106),(R (R Z5839 u106 106) u112 112)⟩,⟨Z1271,(R u49 Z2551 49),(R Z4488 u106 106),(R (R Z7107 u28 28) u92 92)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z7162,(R u65 Z32 65),(R u65 Z32 65)⟩,Z1322,(R (R Z2750 u119 119) u125 125),Z4568⟩,⟨⟨(R (R Z294 u78 78) u86 86),(R (R Z7642 u28 28) u92 92),(R (R Z294 u78 78) u86 86),(R (R Z294 u78 78) u86 86)⟩,Z1815,Z3395,(R Z4971 u76 76)⟩,⟨(R u79 Z557 79),(R (R Z2025 u104 104) u111 111),Z3761,(R (R (R Z5176 u78 78) u106 106) u124 124)⟩,⟨(R u88 (R u84 Z997 84) 88),(R Z2318 u47 47),(R (R Z4108 u76 76) u112 112),(R (R Z6824 u28 28) u92 92)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z7236 u28 28) u92 92),(R u65 Z68 65),(R u65 Z68 65)⟩,(R (R (R Z1392 u92 92) u95 95) u123 123),(R u49 Z2920 49),(R (R Z4660 u106 106) u112 112)⟩,⟨⟨(R u79 Z346 79),(R (R (R (R Z7672 u28 28) u40 40) u92 92) u104 104),(R u79 Z346 79),(R u79 Z346 79)⟩,Z1864,Z3489,(R (R Z5018 u76 76) u120 120)⟩,⟨Z688,Z2142,Z3832,(R (R Z5570 u106 106) u124 124)⟩,⟨(R Z1074 u86 86),Z2366,(R Z4172 u78 78),Z6941⟩⟩,⟨⟨⟨Z159,Z7285,Z159,Z159⟩,(R u22 Z1514 22),(R u63 Z3024 63),(R (R Z4740 u76 76) u96 96)⟩,⟨⟨(R u1 Z424 1),(R (R Z7741 u40 40) u104 104),(R u1 Z424 1),(R u1 Z424 1)⟩,Z1922,Z3613,(R (R (R Z5054 u76 76) u120 120) u124 124)⟩,⟨(R u79 Z751 79),Z2217,Z3886,(R (R Z5772 u106 106) u124 124)⟩,⟨(R u88 Z1158 88),(R u113 Z2537 113),(R Z4360 u120 120),(R (R Z6994 u40 40) u104 104)⟩⟩,⟨⟨⟨(R u65 Z232 65),(R (R Z7470 u40 40) u104 104),(R u65 Z232 65),(R u65 Z232 65)⟩,Z1712,(R u126 Z3222 126),(R (R Z4885 u106 106) u112 112)⟩,⟨⟨Z477,(R (R Z7822 u40 40) u104 104),Z477,Z477⟩,Z1960,Z3665,(R (R Z5138 u78 78) u96 96)⟩,⟨(R u113 (R u65 Z847 65) 113),Z2251,(R Z4033 u112 112),(R (R (R Z5847 u106 106) u112 112) u120 120)⟩,⟨Z1286,(R u113 Z2623 113),(R Z4508 u124 124),(R (R Z7113 u28 28) u92 92)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p13868 ok13868)
