import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H1_R1_H3_R1_H3_R1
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
private def s29266 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 3375473) (lf 1098986073835339836) (lf 155653)) (node (lf 1044936279962468516) (lf 1080958476085461008) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 12249124504285802479628) (lf 102259413696564) (lf 12249124504285802479628) (lf 12249124504285802479628)) (node (lf 62129722695761) (lf 8560036929110215540756) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 1140957189) (lf 878294296783290396) (lf 1140957189) (lf 1140957189)) (node (lf 92487031319405306755432466) (lf 6862963500321660567580) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 134705007206549) (lf 102262903472186) (lf 134705007206549) (lf 134705007206549)) (node (lf 16577880279) (lf 115459727441956) (lf 16577880279) (lf 16577880279))) (node (node (lf 1237139) (lf 954870335063883822) (lf 1237139) (lf 1237139)) (node (lf 16711622839) (lf 7822203205952626606120) (lf 16711622839) (lf 16711622839)) (node (lf 17248788689) (lf 81370236518420) (lf 17248788689) (lf 17248788689)) (node (lf 2023615) (lf 1044942876830400550) (lf 2023615) (lf 2023615))) (node (node (lf 778263) (lf 1116998271643877440) (lf 778263) (lf 778263)) (node (lf 1564855) (lf 819749695013699628) (lf 1564855) (lf 1564855)) (node (lf 108807751488355205487820872) (lf 6567779557548658819084) (lf 108807751488355205487820872) (lf 108807751488355205487820872)) (node (lf 3408183) (lf 129756465823826) (lf 3408183) (lf 3408183)))) (node (node (node (lf 1597579) (lf 3408249) (lf 945864786552963142) (lf 1597579)) (node (lf 8633913990596238000266) (lf 8321925136) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 1071971074416656526) (lf 113254932742196) (lf 1071971074416656526) (lf 1071971074416656526)) (node (lf 1153054011731804368) (lf 7305712375291212873748) (lf 1153054011731804368) (lf 1153054011731804368))) (node (node (lf 5301739535) (lf 963877533110681628) (lf 5301739535) (lf 5301739535)) (node (lf 64324987412517) (lf 85766739230748) (lf 64324987412517) (lf 64324987412517)) (node (lf 135254360342726) (lf 9150548936441364922432) (lf 135254360342726) (lf 135254360342726)) (node (lf 113643749955257345633878072) (lf 7453313358275015016484) (lf 113643749955257345633878072) (lf 113643749955257345633878072))) (node (node (lf 3959660571) (lf 116559171977268) (lf 3959660571) (lf 3959660571)) (node (lf 138001394393259) (lf 8855256902879259574312) (lf 138001394393259) (lf 138001394393259)) (node (lf 1892515) (lf 13557555274) (lf 1892515) (lf 1892515)) (node (lf 3162371) (lf 129754318340146) (lf 3162371) (lf 3162371))) (node (node (lf 1368227) (lf 981897979403911246) (lf 1368227) (lf 1368227)) (node (lf 1614019) (lf 1080958476085690412) (lf 1614019) (lf 1614019)) (node (lf 7449976939) (lf 108861046964236) (lf 7449976939) (lf 7449976939)) (node (lf 3473729) (lf 7748461271151486107698) (lf 3473729) (lf 3473729)))) (node (node (node (lf 13221666949) (lf 3506559) (lf 129755526299736) (lf 13221666949)) (node (lf 130303739125925) (lf 119852807815184) (lf 130303739125925) (lf 130303739125925)) (node (lf 1728595) (lf 116556554731572) (lf 1728595) (lf 1728595)) (node (lf 16846315731) (lf 909834886801080340) (lf 16846315731) (lf 16846315731))) (node (node (lf 3422724115) (lf 1116985077504344104) (lf 3422724115) (lf 3422724115)) (node (lf 65424767508519) (lf 864776895194464284) (lf 65424767508519) (lf 65424767508519)) (node (lf 104576584825608357357961242) (lf 1117024657037197384) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 8389615675) (lf 909834887874822180) (lf 8389615675) (lf 8389615675))) (node (node (lf 8043618171440365453450) (lf 100066497462326) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 33539064504365) (lf 92367298822184) (lf 33539064504365) (lf 33539064504365)) (node (lf 15638241477) (lf 13154115672) (lf 15638241477) (lf 15638241477)) (node (lf 3375389) (lf 12617187388) (lf 3375389) (lf 3375389))) (node (node (lf 1026915284114751620) (lf 1117010368419266646) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 1035945575865442498) (lf 837765192095268910) (lf 1035945575865442498) (lf 1035945575865442498)) (node (lf 8389501035) (lf 8560136003903971360780) (lf 8389501035) (lf 8389501035)) (node (lf 3440975) (lf 8117414170323392626744) (lf 3440975) (lf 3440975)))) (node (node (node (lf 11275387012) (lf 105564055535632) (lf 1098992666073038928) (lf 11275387012)) (node (lf 11142328850567594819598) (lf 1117024657037197328) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 48933972369429) (lf 1080963973643829302) (lf 48933972369429) (lf 48933972369429)) (node (lf 1117027414004498644) (lf 91270471270436) (lf 1117027414004498644) (lf 1117027414004498644))) (node (node (lf 46732801187861) (lf 981879287706239020) (lf 46732801187861) (lf 46732801187861)) (node (lf 1515577) (lf 8855401011470265925660) (lf 1515577) (lf 1515577)) (node (lf 8389369947) (lf 8855419057754612645974) (lf 8389369947) (lf 8389369947)) (node (lf 114852675792886373586534460) (lf 93469628776486) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 103914386137229) (lf 1080966176089964602) (lf 103914386137229) (lf 103914386137229)) (node (lf 106115557187757) (lf 7822203208151649861676) (lf 106115557187757) (lf 106115557187757)) (node (lf 6912794663) (lf 1044950575089516626) (lf 6912794663) (lf 6912794663)) (node (lf 3424553) (lf 127556637229126) (lf 3424553) (lf 3424553))) (node (node (lf 1384489) (lf 954848888546885648) (lf 1384489) (lf 1384489)) (node (lf 129206509461643) (lf 1116988373153153070) (lf 129206509461643) (lf 129206509461643)) (node (lf 7584210991) (lf 7748542315054057996300) (lf 7584210991) (lf 7584210991)) (node (lf 3391835) (lf 8560226100085774745656) (lf 3391835) (lf 3391835))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3482023) (lf 9002920938456868274236) (lf 77978150488493595035746308)) (node (lf 90068884532266470469812234) (lf 954858784151683088) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 100948774286038799349235726) (lf 981886979388424244) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 13577380161132323242064) (lf 13154549780) (lf 13577380161132323242064) (lf 13577380161132323242064))) (node (node (lf 3020136461) (lf 89620667072540) (lf 3020136461) (lf 3020136461)) (node (lf 837769598262853778) (lf 7822194192156302082076) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 1098999269653364884) (lf 9150566947541339553850) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 16577650871) (lf 129753378816036) (lf 16577650871) (lf 16577650871))) (node (node (lf 12282159251) (lf 1080959579020197934) (lf 12282159251) (lf 12282159251)) (node (lf 16711622825) (lf 864783491727261736) (lf 16711622825) (lf 16711622825)) (node (lf 2097360) (lf 12819136548) (lf 2097360) (lf 2097360)) (node (lf 8658067577) (lf 127554758180906) (lf 8658067577) (lf 8658067577))) (node (node (lf 1564827) (lf 113262784528456) (lf 1564827) (lf 1564827)) (node (lf 11806492703664705601592) (lf 837764093523214380) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 132506789404841) (lf 7305649320498383061004) (lf 132506789404841) (lf 132506789404841)) (node (lf 3522871) (lf 15838576728) (lf 3522871) (lf 3522871)))) (node (node (node (lf 1089541) (lf 3187075) (lf 945866985576218698) (lf 1089541)) (node (lf 24741897609229) (lf 100063880069136) (lf 24741897609229) (lf 24741897609229)) (node (lf 5436465225) (lf 136347495497780) (lf 5436465225) (lf 5436465225)) (node (lf 7852679251) (lf 8560090972305744085012) (lf 7852679251) (lf 7852679251))) (node (node (lf 11745222791) (lf 1080971123422527516) (lf 11745222791) (lf 11745222791)) (node (lf 64325524332597) (lf 981870486713958428) (lf 64325524332597) (lf 64325524332597)) (node (lf 1108003719927611542) (lf 954876376337989704) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 141303956283625) (lf 8560118002699601379364) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 3959644171) (lf 119859854393396) (lf 3959644171) (lf 3959644171)) (node (lf 138001260109979) (lf 9150422822457658785832) (lf 138001260109979) (lf 138001260109979)) (node (lf 1990851) (lf 14094426194) (lf 1990851) (lf 1990851)) (node (lf 3293443) (lf 111063023042616) (lf 3293443) (lf 3293443))) (node (node (lf 29140078370853) (lf 113260637421646) (lf 29140078370853) (lf 29140078370853)) (node (lf 125358554259650) (lf 8855364991469339918380) (lf 125358554259650) (lf 125358554259650)) (node (lf 16040960235) (lf 120955675049996) (lf 16040960235) (lf 16040960235)) (node (lf 3162439) (lf 891820490304831538) (lf 3162439) (lf 3162439)))) (node (node (node (lf 9666409167489918418951) (lf 107212852920336) (lf 1062977068562481256) (lf 9666409167489918418951)) (node (lf 103915460010125) (lf 954876376337989648) (lf 103915460010125) (lf 103915460010125)) (node (lf 102158438002440724053245970) (lf 1117012562409111604) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 2007157) (lf 1044942875622440980) (lf 2007157) (lf 2007157))) (node (node (lf 10403094675) (lf 94568939159596) (lf 10403094675) (lf 10403094675)) (node (lf 101717107957927) (lf 954848888547246108) (lf 101717107957927) (lf 101717107957927)) (node (lf 121510733439131) (lf 954876379022393422) (lf 121510733439131) (lf 121510733439131)) (node (lf 16846250203) (lf 1044942876696182820) (lf 16846250203) (lf 16846250203))) (node (node (lf 51131384569877) (lf 1080963977066709046) (lf 51131384569877) (lf 51131384569877)) (node (lf 68723570860077) (lf 954855488301465640) (lf 68723570860077) (lf 68723570860077)) (node (lf 15906676901) (lf 990900776048754758) (lf 15906676901) (lf 15906676901)) (node (lf 3522845) (lf 134153036005436) (lf 3522845) (lf 3522845))) (node (node (lf 56628540153895) (lf 119857707188314) (lf 56628540153895) (lf 56628540153895)) (node (lf 8486466157489704943750) (lf 954858784151732270) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 8389501029) (lf 909834886264209420) (lf 8389501029) (lf 8389501029)) (node (lf 3162451) (lf 909834889216999480) (lf 3162451) (lf 3162451)))) (node (node (node (lf 10403029131) (lf 113260637044752) (lf 9003056058540317540434) (lf 10403029131)) (node (lf 131403384938639) (lf 756690502795198492) (lf 131403384938639) (lf 131403384938639)) (node (lf 64327403610133) (lf 9150539923744552026166) (lf 64327403610133) (lf 64327403610133)) (node (lf 134706416615636) (lf 9002758795676143108132) (lf 134706416615636) (lf 134706416615636))) (node (node (lf 10182981059645083369476) (lf 94568939749420) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 35737953558569) (lf 1116978477817331740) (lf 35737953558569) (lf 35737953558569)) (node (lf 6241820701) (lf 12818939916) (lf 6241820701) (lf 6241820701)) (node (lf 1007727) (lf 13154697254) (lf 1007727) (lf 1007727))) (node (node (lf 846763051944411276) (lf 107214866972730) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 864795044787617948) (lf 819749693805723692) (lf 864795044787617948) (lf 864795044787617948)) (node (lf 15638257831) (lf 1044956072647655516) (lf 15638257831) (lf 15638257831)) (node (lf 3391789) (lf 115462277578826) (lf 3391789) (lf 3391789))) (node (node (lf 57728185999397) (lf 92362466721808) (lf 57728185999397) (lf 57728185999397)) (node (lf 1053962173196812426) (lf 8855392014166615818286) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 16175194347) (lf 8707854071681992327180) (lf 16175194347) (lf 16175194347)) (node (lf 3293533) (lf 990893079266000952) (lf 3293533) (lf 3293533))))) (node (node (node (node (lf 1335429) (lf 3178869) (lf 1044938474623008828) (lf 1335429)) (node (lf 102815948431499) (lf 105557411659792) (lf 102815948431499) (lf 102815948431499)) (node (lf 131405666967755) (lf 105557948629044) (lf 131405666967755) (lf 131405666967755)) (node (lf 132507192074449) (lf 115458653700116) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 85771370446980) (lf 837759151358033948) (lf 85771370446980) (lf 85771370446980)) (node (lf 8929061901273685835922) (lf 9150359765465805717532) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 48934106587207) (lf 981890277923422272) (lf 48934106587207) (lf 48934106587207)) (node (lf 66528306077785) (lf 882803394505752612) (lf 66528306077785) (lf 66528306077785))) (node (node (lf 14429905047) (lf 107214597963828) (lf 14429905047) (lf 14429905047)) (node (lf 94902964506261946789871642) (lf 963862685005807656) (lf 94902964506261946789871642) (lf 94902964506261946789871642)) (node (lf 1892581) (lf 90166329540644) (lf 1892581) (lf 1892581)) (node (lf 8658034753) (lf 1098986072627380266) (lf 8658034753) (lf 8658034753))) (node (node (lf 2214830097) (lf 119859854393416) (lf 2214830097) (lf 2214830097)) (node (lf 141300197728441) (lf 7822284272944942678060) (lf 141300197728441) (lf 141300197728441)) (node (lf 136904835899561) (lf 93467883945996) (lf 136904835899561) (lf 136904835899561)) (node (lf 3440955) (lf 134155183489116) (lf 3440955) (lf 3440955)))) (node (node (node (lf 1155205) (lf 3416479) (lf 1062960575888064586) (lf 1155205)) (node (lf 59926403964941) (lf 105557948629008) (lf 59926403964941) (lf 59926403964941)) (node (lf 44535523123217) (lf 981897974504865844) (lf 44535523123217) (lf 44535523123217)) (node (lf 7718199347) (lf 9002839851673342902292) (lf 7718199347) (lf 7718199347))) (node (node (lf 44531361898509) (lf 107212853706780) (lf 44531361898509) (lf 44531361898509)) (node (lf 33538661720085) (lf 7084369465202851627036) (lf 33538661720085) (lf 33538661720085)) (node (lf 66526426865737) (lf 981901273039798344) (lf 66526426865737) (lf 66526426865737)) (node (lf 1153058410315284712) (lf 7453331372673524531236) (lf 1153058410315284712) (lf 1153058410315284712))) (node (node (lf 10537361547) (lf 136350381572148) (lf 10537361547) (lf 10537361547)) (node (lf 9224227824150620029082) (lf 9150449844055423057960) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 7315726437) (lf 15570108511) (lf 7315726437) (lf 7315726437)) (node (lf 3457297) (lf 127555697705016) (lf 3457297) (lf 3457297))) (node (node (lf 88255274414891845003001860) (lf 981901280086278228) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 1630279) (lf 954857687324721196) (lf 1630279) (lf 1630279)) (node (lf 16040943819) (lf 7305712370893166362636) (lf 16040943819) (lf 16040943819)) (node (lf 3375433) (lf 9002902918560800620594) (lf 3375433) (lf 3375433)))) (node (node (node (lf 1630343) (lf 95668450738192) (lf 1044943972181147718) (lf 1630343)) (node (lf 846771849111306380) (lf 1080980466318344208) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 120410819158163) (lf 136347764326452) (lf 120410819158163) (lf 120410819158163)) (node (lf 68727329169461) (lf 8560181044298291658772) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 14161207443) (lf 864785697394393132) (lf 14161207443) (lf 14161207443)) (node (lf 135802102669479) (lf 1116978477548503068) (lf 135802102669479) (lf 135802102669479)) (node (lf 120410684874907) (lf 8855401042256591503444) (lf 120410684874907) (lf 120410684874907)) (node (lf 68727732084845) (lf 8560181053094384680996) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 85837127663781805736280076) (lf 107214598537270) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 68723839311925) (lf 8855419032465845207080) (lf 68723839311925) (lf 68723839311925)) (node (lf 9003074085041038983332) (lf 111057050468426) (lf 9003074085041038983332) (lf 9003074085041038983332)) (node (lf 3490079) (lf 1605720) (lf 3490079) (lf 3490079))) (node (node (lf 127005338443943) (lf 131954482577520) (lf 127005338443943) (lf 127005338443943)) (node (lf 57730333810761) (lf 95665833541678) (lf 57730333810761) (lf 57730333810761)) (node (lf 131957302051044) (lf 990899679557025804) (lf 131957302051044) (lf 131957302051044)) (node (lf 3391829) (lf 1062957276547874872) (lf 3391829) (lf 3391829)))) (node (node (node (lf 13624270987) (lf 119857706909712) (lf 9003056064037875679324) (lf 13624270987)) (node (lf 1071961176664227982) (lf 7822176177757792567324) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 121510330785989) (lf 1116992771468492854) (lf 121510330785989) (lf 121510330785989)) (node (lf 8121147479) (lf 8707628904894762926116) (lf 8121147479) (lf 8121147479))) (node (node (lf 14295408787) (lf 819750800632234030) (lf 14295408787) (lf 14295408787)) (node (lf 66524816023605) (lf 7084324435803647606824) (lf 66524816023605) (lf 66524816023605)) (node (lf 14832853205) (lf 76972190007308) (lf 14832853205) (lf 14832853205)) (node (lf 2105595) (lf 120957419880486) (lf 2105595) (lf 2105595))) (node (node (lf 990895282651824268) (lf 927847087293972544) (lf 990895282651824268) (lf 990895282651824268)) (node (lf 103916332482716) (lf 927836086473228332) (lf 103916332482716) (lf 103916332482716)) (node (lf 16577781927) (lf 6051198665889813790732) (lf 16577781927) (lf 16577781927)) (node (lf 3457327) (lf 134153975529546) (lf 3457327) (lf 3457327))) (node (node (lf 11342766245) (lf 1080956277062172688) (lf 11342766245) (lf 11342766245)) (node (lf 7315628107) (lf 864791188308672564) (lf 7315628107) (lf 7315628107)) (node (lf 16040943823) (lf 6789140490831622602772) (lf 16040943823) (lf 16040943823)) (node (lf 3195235) (lf 9003056044246666379320) (lf 3195235) (lf 3195235))))) (node (node (node (node (lf 1335431) (lf 3342709) (lf 8707908141265799938108) (lf 1335431)) (node (lf 129205167022219) (lf 117653515960336) (lf 129205167022219) (lf 129205167022219)) (node (lf 131405666967695) (lf 981890277923356724) (lf 131405666967695) (lf 131405666967695)) (node (lf 9445818464107210014928) (lf 129752305074196) (lf 9445818464107210014928) (lf 9445818464107210014928))) (node (node (lf 94568470126724) (lf 107212853280796) (lf 94568470126724) (lf 94568470126724)) (node (lf 33538661834789) (lf 783712105391308828) (lf 33538661834789) (lf 33538661834789)) (node (lf 103367511432038939215052822) (lf 7896161332227578953792) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 113643749955258445950943288) (lf 8560090981101837107236) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 1515669) (lf 10939334708) (lf 1515669) (lf 1515669)) (node (lf 103916399648939) (lf 92367298658344) (lf 103916399648939) (lf 103916399648939)) (node (lf 1876131) (lf 12819300408) (lf 1876131) (lf 1876131)) (node (lf 17249018049) (lf 103366038880306) (lf 17249018049) (lf 17249018049))) (node (node (lf 319523) (lf 13087244360) (lf 319523) (lf 319523)) (node (lf 1597507) (lf 927836086473392172) (lf 1597507) (lf 1597507)) (node (lf 1080992019110461608) (lf 97865930522636) (lf 1080992019110461608) (lf 1080992019110461608)) (node (lf 3350935) (lf 6936804531906789441586) (lf 3350935) (lf 3350935)))) (node (node (node (lf 10000375941) (lf 3359103) (lf 1098992671441977424) (lf 10000375941)) (node (lf 59927477723149) (lf 105561438289936) (lf 59927477723149) (lf 59927477723149)) (node (lf 7583965201) (lf 963886874261880884) (lf 7583965201) (lf 7583965201)) (node (lf 16443662547) (lf 8560136008302017871892) (lf 16443662547) (lf 16443662547))) (node (node (lf 10035389081661512728588) (lf 864783498371137576) (lf 10035389081661512728588) (lf 10035389081661512728588)) (node (lf 93091568025198314593337380) (lf 7084387479601361141788) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 1549304248486494280) (lf 1117010363385823304) (lf 1549304248486494280) (lf 1549304248486494280)) (node (lf 1153058410315186360) (lf 8560136017098110894116) (lf 1153058410315186360) (lf 1153058410315186360))) (node (node (lf 14698111123) (lf 13087244340) (lf 14698111123) (lf 14698111123)) (node (lf 35738222026805) (lf 963862685005971496) (lf 35738222026805) (lf 35738222026805)) (node (lf 7315693605) (lf 16375513183) (lf 7315693605) (lf 7315693605)) (node (lf 3195157) (lf 108864268189756) (lf 3195157) (lf 3195157))) (node (node (lf 774711505958748292) (lf 116561319788628) (lf 774711505958748292) (lf 774711505958748292)) (node (lf 98531217785703672605851654) (lf 9150566939844758159404) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 15772246187) (lf 8707691942095406694412) (lf 15772246187) (lf 15772246187)) (node (lf 3391821) (lf 8560280139982768406578) (lf 3391821) (lf 3391821)))) (node (node (node (lf 13355901063) (lf 100066497314832) (lf 8707809069770579001418) (lf 13355901063)) (node (lf 8707709974640019669132) (lf 117656066375696) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 8929206032956583854226) (lf 9150449851752004452406) (lf 8929206032956583854226) (lf 8929206032956583854226)) (node (lf 112434676543674628493180980) (lf 8560235087493820203028) (lf 112434676543674628493180980) (lf 112434676543674628493180980))) (node (node (lf 7748434236364146507923) (lf 927836092177694764) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 9076653869361651925158) (lf 8043735265026314502172) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1126020867820175514) (lf 981901275321548884) (lf 1126020867820175514) (lf 1126020867820175514)) (node (lf 114852675792889672658419772) (lf 9002947946860493013028) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 121506572230805) (lf 927848738104918074) (lf 121506572230805) (lf 121506572230805)) (node (lf 33538661785629) (lf 1080956277868068904) (lf 33538661785629) (lf 33538661785629)) (node (lf 7047274535) (lf 114355585351760) (lf 7047274535) (lf 7047274535)) (node (lf 3260709) (lf 16376168564) (lf 3260709) (lf 3260709))) (node (node (lf 8486322024707362447522) (lf 774704900767711248) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 1477237858288402505) (lf 7822284274044454305838) (lf 1477237858288402505) (lf 1477237858288402505)) (node (lf 130307833233580) (lf 7453376395475658784780) (lf 130307833233580) (lf 130307833233580)) (node (lf 3178841) (lf 8707755016679445807160) (lf 3178841) (lf 3178841)))) (node (node (node (lf 7453250302387237781643) (lf 136350381572112) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 30240126951443) (lf 756690507627036700) (lf 30240126951443) (lf 30240126951443)) (node (lf 117112149942421) (lf 864793391358541882) (lf 117112149942421) (lf 117112149942421)) (node (lf 16712130803) (lf 13154680868) (lf 16712130803) (lf 16712130803))) (node (node (lf 954848892909928580) (lf 95668450951214) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 12953526455) (lf 9150359772062875484200) (lf 12953526455) (lf 12953526455)) (node (lf 121510666338460) (lf 107762072412180) (lf 121510666338460) (lf 121510666338460)) (node (lf 2056439) (lf 9002812839971183280166) (lf 2056439) (lf 2056439))) (node (node (lf 221207) (lf 981890282822516800) (lf 221207) (lf 221207)) (node (lf 516151) (lf 1080958476085526572) (lf 516151) (lf 516151)) (node (lf 66528037642313) (lf 882786900220477452) (lf 66528037642313) (lf 66528037642313)) (node (lf 3227955) (lf 129756331606096) (lf 3227955) (lf 3227955))) (node (node (lf 12416524453) (lf 819749693805658128) (lf 12416524453) (lf 12416524453)) (node (lf 7315529741) (lf 963870381587218484) (lf 7315529741) (lf 7315529741)) (node (lf 16040714415) (lf 7674584206371291693076) (lf 16040714415) (lf 16040714415)) (node (lf 3178857) (lf 945863686504464444) (lf 3178857) (lf 3178857)))))) (node (node (node (node (node (lf 155655) (lf 3408241) (lf 8117459208518689669180) (lf 155655)) (node (lf 1400875) (lf 1116987273641295888) (lf 1400875) (lf 1400875)) (node (lf 1495254456089575436) (lf 927843783054671924) (lf 1495254456089575436) (lf 1495254456089575436)) (node (lf 111225898279995991999184976) (lf 97866467393556) (lf 111225898279995991999184976) (lf 111225898279995991999184976))) (node (node (lf 24740957921293) (lf 774708756574732316) (lf 24740957921293) (lf 24740957921293)) (node (lf 102816619585683) (lf 7084324429206577840156) (lf 102816619585683) (lf 102816619585683)) (node (lf 134704470204565) (lf 8855392020763685584954) (lf 134704470204565) (lf 134704470204565)) (node (lf 16577880247) (lf 11006574628) (lf 16577880247) (lf 16577880247))) (node (node (lf 1237127) (lf 963865988708352046) (lf 1237127) (lf 1237127)) (node (lf 12953526441) (lf 9150368779262130241576) (lf 12953526441) (lf 12953526441)) (node (lf 1802448) (lf 990873288258060308) (lf 1802448) (lf 1802448)) (node (lf 1958079) (lf 1044926379995103270) (lf 1958079) (lf 1958079))) (node (node (lf 86441664369572614215221262) (lf 105564056027200) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 1564847) (lf 7822239236948668891180) (lf 1564847) (lf 1564847)) (node (lf 108807456308923179341512744) (lf 6789140486433576091660) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (node (lf 3424567) (lf 134154512400466) (lf 3424567) (lf 3424567)))) (node (node (node (lf 1335443) (lf 3424633) (lf 1062958376864809030) (lf 1335443)) (node (lf 8633913991695749628042) (lf 864791188308672528) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 1071971074416623758) (lf 116553870278708) (lf 1071971074416623758) (lf 1071971074416623758)) (node (lf 1153054011597586640) (lf 7453286327881157722132) (lf 1153054011597586640) (lf 1153054011597586640))) (node (node (lf 5301985295) (lf 981874339434151964) (lf 5301985295) (lf 5301985295)) (node (lf 64324987412501) (lf 927827290380206108) (lf 64324987412501) (lf 64324987412501)) (node (lf 118211594469526) (lf 9150666030031676768320) (lf 118211594469526) (lf 118211594469526)) (node (lf 136905775554793) (lf 7674674287159932289060) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 6107144219) (lf 116561319460916) (lf 6107144219) (lf 6107144219)) (node (lf 138001394393243) (lf 9150404808059149271080) (lf 138001394393243) (lf 138001394393243)) (node (lf 1990891) (lf 13556768842) (lf 1990891) (lf 1990891)) (node (lf 3187075) (lf 134152364916786) (lf 3187075) (lf 3187075))) (node (node (lf 1400995) (lf 1080977171206242382) (lf 1400995) (lf 1400995)) (node (lf 1630403) (lf 1116987273641525292) (lf 1630403) (lf 1630403)) (node (lf 7315742795) (lf 111060070252556) (lf 7315742795) (lf 7315742795)) (node (lf 3506497) (lf 9002839868166017318962) (lf 3506497) (lf 3506497)))) (node (node (node (lf 13221798021) (lf 3539327) (lf 134153572876376) (lf 13221798021)) (node (lf 103915460059277) (lf 131948912115728) (lf 103915460059277) (lf 103915460059277)) (node (lf 50033618231379) (lf 1080981565829988404) (lf 50033618231379) (lf 50033618231379)) (node (lf 16846315699) (lf 945863683820109844) (lf 16846315699) (lf 16846315699))) (node (node (lf 5570207763) (lf 92369916493864) (lf 5570207763) (lf 5570207763)) (node (lf 65424633159703) (lf 7822284264148849655836) (lf 65424633159703) (lf 65424633159703)) (node (lf 104576584825608357357895706) (lf 131949717749832) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 8255135803) (lf 945863684893851684) (lf 8255135803) (lf 8255135803))) (node (node (lf 1286173) (lf 963877534855512118) (lf 1286173) (lf 1286173)) (node (lf 33539064504349) (lf 9150512894450206359592) (lf 33539064504349) (lf 33539064504349)) (node (lf 15638241445) (lf 120959433171036) (lf 15638241445) (lf 15638241445)) (node (lf 3391773) (lf 120958896275516) (lf 3391773) (lf 3391773))) (node (node (lf 1368103) (lf 117660831416406) (lf 1368103) (lf 1368103)) (node (lf 963883583311200390) (lf 864786790262145070) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 8389533805) (lf 8707709956493916209164) (lf 8389533805) (lf 8389533805)) (node (lf 3457359) (lf 8560136028093227171896) (lf 3457359) (lf 3457359)))) (node (node (node (lf 2885787659) (lf 107215269134352) (lf 8560280156475442823248) (lf 2885787659)) (node (lf 96218744414351) (lf 131949717749776) (lf 96218744414351) (lf 96218744414351)) (node (lf 64327135158293) (lf 1116992771199664182) (lf 64327135158293) (lf 64327135158293)) (node (lf 136355885498596) (lf 6567788577942053109796) (lf 136355885498596) (lf 136355885498596))) (node (node (lf 10182836931262867980292) (lf 1080958479508570156) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 35737953558581) (lf 963856090486456348) (lf 35737953558581) (lf 35737953558581)) (node (lf 6241869853) (lf 981902374833176662) (lf 6241869853) (lf 6241869853)) (node (lf 1056891) (lf 97867675353126) (lf 1056891) (lf 1056891))) (node (node (lf 121506572181645) (lf 1080971125435793466) (lf 121506572181645) (lf 121506572181645)) (node (lf 106115557187741) (lf 7895990184446622285868) (lf 106115557187741) (lf 106115557187741)) (node (lf 16040927463) (lf 1044950569250971730) (lf 16040927463) (lf 16040927463)) (node (lf 3162411) (lf 129755660517446) (lf 3162411) (lf 3162411))) (node (node (lf 31338833174565) (lf 1116978477548142608) (lf 31338833174565) (lf 31338833174565)) (node (lf 1053962173398212802) (lf 7822347324439237607470) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 7449960527) (lf 8560235083095773691916) (lf 7449960527) (lf 7449960527)) (node (lf 3473755) (lf 9002947957855609290808) (lf 3473755) (lf 3473755))))) (node (node (node (node (lf 1106053) (lf 3506545) (lf 9002947960054632546364) (lf 1106053)) (node (lf 102816082665643) (lf 95665833492496) (lf 102816082665643) (lf 102816082665643)) (node (lf 100949364644900102929465358) (lf 1080966172666970164) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 13577380161132323209296) (lf 108861583835156) (lf 13577380161132323209296) (lf 13577380161132323209296))) (node (node (lf 95118293049483) (lf 107212853116956) (lf 95118293049483) (lf 95118293049483)) (node (lf 1089973376620322978) (lf 7895981168451274506268) (lf 1089973376620322978) (lf 1089973376620322978)) (node (lf 1098995421161226388) (lf 927847081589669952) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 9150697582724241866934) (lf 134151425392676) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 14429642899) (lf 1116988376039227438) (lf 14429642899) (lf 14429642899)) (node (lf 1116998273120780456) (lf 92363808997416) (lf 1116998273120780456) (lf 1116998273120780456)) (node (lf 942181) (lf 891802892548751396) (lf 942181) (lf 942181)) (node (lf 8658067569) (lf 129753781469226) (lf 8658067569) (lf 8658067569))) (node (node (lf 1237135) (lf 116561319460936) (lf 1237135) (lf 1237135)) (node (lf 96718788228421268288241696) (lf 8855274919476792344620) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 136904835915945) (lf 738667310608580620) (lf 136904835915945) (lf 136904835915945)) (node (lf 3277113) (lf 16375513176) (lf 3277113) (lf 3277113)))) (node (node (node (lf 1409392645) (lf 3219847) (lf 111063828463690) (lf 1409392645)) (node (lf 59926403964965) (lf 954865381221548048) (lf 59926403964965) (lf 59926403964965)) (node (lf 7583965263) (lf 8322089012) (lf 7583965263) (lf 7583965263)) (node (lf 7852679219) (lf 9002812830075578630164) (lf 7852679219) (lf 7852679219))) (node (node (lf 13892706439) (lf 1116982328255512604) (lf 13892706439) (lf 13892706439)) (node (lf 31339638464533) (lf 1080949679992504348) (lf 31339638464533) (lf 31339638464533)) (node (lf 48934106603593) (lf 1080977167783411784) (lf 48934106603593) (lf 48934106603593)) (node (lf 141303956283577) (lf 8707691955289546227748) (lf 141303956283577) (lf 141303956283577))) (node (node (lf 6107127819) (lf 131952334995508) (lf 6107127819) (lf 6107127819)) (node (lf 138001260044443) (lf 864783492264230952) (lf 138001260044443) (lf 138001260044443)) (node (lf 1990819) (lf 1564760) (lf 1990819) (lf 1990819)) (node (lf 3457287) (lf 114361557975096) (lf 3457287) (lf 3457287))) (node (node (lf 29139809902597) (lf 113262784905294) (lf 29139809902597) (lf 29139809902597)) (node (lf 116561454579844) (lf 7896161321232462676012) (lf 116561454579844) (lf 116561454579844)) (node (lf 16846266603) (lf 127552744914956) (lf 16846266603) (lf 16846266603)) (node (lf 3211591) (lf 945863685833375794) (lf 3211591) (lf 3211591)))) (node (node (node (lf 1171591) (lf 92369915805712) (lf 1099008064604766316) (lf 1171591)) (node (lf 130304812884133) (lf 1080977167783411728) (lf 130304812884133) (lf 130304812884133)) (node (lf 120410953392339) (lf 119855089664052) (lf 120410953392339) (lf 120410953392339)) (node (lf 68727597867093) (lf 1062957274131955732) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 12013707411) (lf 107213926858796) (lf 12013707411) (lf 12013707411)) (node (lf 101717107957911) (lf 963856087936204828) (lf 101717107957911) (lf 101717107957911)) (node (lf 138003542139083) (lf 8043744299713359953998) (lf 138003542139083) (lf 138003542139083)) (node (lf 16846250171) (lf 1062957275205697572) (lf 16846250171) (lf 16846250171))) (node (node (lf 51131384569869) (lf 1116992774085738550) (lf 51131384569869) (lf 51131384569869)) (node (lf 68723570860061) (lf 8855401018067335692328) (lf 68723570860061) (lf 68723570860061)) (node (lf 16443547845) (lf 1062958370959122502) (lf 16443547845) (lf 16443547845)) (node (lf 3359007) (lf 13289160774) (lf 3359007) (lf 3359007))) (node (node (lf 88859811120682653817520134) (lf 119859854671962) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 48933703852103) (lf 963865983540690990) (lf 48933703852103) (lf 48933703852103)) (node (lf 8389500973) (lf 936856484028481548) (lf 8389500973) (lf 8389500973)) (node (lf 3195219) (lf 945863686236028984) (lf 3195219) (lf 3195219)))) (node (node (node (lf 11476770955) (lf 113262784528400) (lf 1044956066809086040) (lf 11476770955)) (node (lf 855780147877691534) (lf 6715371533333206204444) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 64327672045589) (lf 954863184882860086) (lf 64327672045589) (lf 64327672045589)) (node (lf 136355885383892) (lf 93469494558756) (lf 136355885383892) (lf 136355885383892))) (node (node (lf 83418980840616371454885892) (lf 107213927448620) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 66524816023607) (lf 774711498374479912) (lf 66524816023607) (lf 66524816023607)) (node (lf 68725718556701) (lf 9396019212) (lf 68725718556701) (lf 68725718556701)) (node (lf 1007679) (lf 114360350015526) (lf 1007679) (lf 1007679))) (node (node (lf 990878240020267148) (lf 105564055601216) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 105565801365676) (lf 837764092583641132) (lf 105565801365676) (lf 105565801365676)) (node (lf 16040911047) (lf 1044956066809110620) (lf 16040911047) (lf 16040911047)) (node (lf 3506477) (lf 13556711498) (lf 3506477) (lf 3506477))) (node (node (lf 1333122668064743462) (lf 819747494782369808) (lf 1333122668064743462) (lf 1333122668064743462)) (node (lf 8634058124478159274122) (lf 9150539919346505515054) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 16175194343) (lf 9003056020057410568204) (lf 16175194343) (lf 16175194343)) (node (lf 3318163) (lf 8560280143281303289912) (lf 3318163) (lf 3318163))))) (node (node (node (node (lf 1597573) (lf 3195253) (lf 1098981670956761148) (lf 1597573)) (node (lf 129205167038635) (lf 4832264208) (lf 129205167038635) (lf 129205167038635)) (node (lf 114912858300559) (lf 927847081589604404) (lf 114912858300559) (lf 114912858300559)) (node (lf 132507057856721) (lf 9932832788) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 94567463469188) (lf 878304192388087836) (lf 94567463469188) (lf 94567463469188)) (node (lf 33538930286643) (lf 774704906136551452) (lf 33538930286643) (lf 33538930286643)) (node (lf 48934106587159) (lf 1080969471201968192) (lf 48934106587159) (lf 48934106587159)) (node (lf 66528306077753) (lf 7305712384087305895972) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 1237141) (lf 102265520603188) (lf 1237141) (lf 1237141)) (node (lf 94905178124558541550665770) (lf 981877083783725096) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 1925349) (lf 1044925280483532836) (lf 1925349) (lf 1925349)) (node (lf 8657969217) (lf 8560235099588448108586) (lf 8657969217) (lf 8657969217))) (node (node (lf 4362346525) (lf 131954482479176) (lf 4362346525) (lf 4362346525)) (node (lf 1153027620231151800) (lf 8855301941074556616748) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 136905372803241) (lf 6936741460621285212172) (lf 136905372803241) (lf 136905372803241)) (node (lf 3473723) (lf 129757942218856) (lf 3473723) (lf 3473723)))) (node (node (node (lf 1220741) (lf 3441021) (lf 1098989372907094090) (lf 1220741)) (node (lf 33538124849165) (lf 954868679756480528) (lf 33538124849165) (lf 33538124849165)) (node (lf 62127843434513) (lf 1080977167783411764) (lf 62127843434513) (lf 62127843434513)) (node (lf 111830139851395719213236274) (lf 882808890990231572) (lf 111830139851395719213236274) (lf 111830139851395719213236274))) (node (node (lf 1224996691971784716) (lf 774711505823563816) (lf 1224996691971784716) (lf 1224996691971784716)) (node (lf 64325524299813) (lf 819740898920677404) (lf 64325524299813) (lf 64325524299813)) (node (lf 12691900403601495457864) (lf 1080980466318344264) (lf 12691900403601495457864) (lf 12691900403601495457864)) (node (lf 9445854497302812360888) (lf 7674692301558441803812) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 12550643867) (lf 136347495456820) (lf 12550643867) (lf 12550643867)) (node (lf 9224227824150619963546) (lf 864783495753891880) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 7852597349) (lf 15839256684) (lf 7852597349) (lf 7852597349)) (node (lf 3490065) (lf 129754720993336) (lf 3490065) (lf 3490065))) (node (node (lf 88255274414894044026257412) (lf 1080980471888609364) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 47834058006599) (lf 8855401020266358947884) (lf 47834058006599) (lf 47834058006599)) (node (lf 16040943787) (lf 882806691430072332) (lf 16040943787) (lf 16040943787)) (node (lf 3408201) (lf 9002947954557074407474) (lf 3408201) (lf 3408201)))) (node (node (node (lf 11208351879) (lf 107214061027344) (lf 8560280150977884684358) (lf 11208351879)) (node (lf 1062952877763674276) (lf 1117009263874179088) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 8929206034056162730178) (lf 864791188845625398) (lf 8929206034056162730178) (lf 8929206034056162730178)) (node (lf 112434676557187077582389332) (lf 9002902902068126203924) (lf 112434676557187077582389332) (lf 112434676557187077582389332))) (node (node (lf 12013756563) (lf 878307491996762156) (lf 12013756563) (lf 12013756563)) (node (lf 100617327796375) (lf 85770229055516) (lf 100617327796375) (lf 100617327796375)) (node (lf 138003407855771) (lf 9150548947436481200212) (lf 138003407855771) (lf 138003407855771)) (node (lf 68727329366109) (lf 9002902910864219226148) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 85837127663780156267462668) (lf 864793393975787578) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 35738221912093) (lf 9150566937645734903848) (lf 35738221912093) (lf 35738221912093)) (node (lf 1892455) (lf 990902975072010314) (lf 1892455) (lf 1892455)) (node (lf 3522847) (lf 14765555804) (lf 3522847) (lf 3522847))) (node (node (lf 127005875314855) (lf 136350381604984) (lf 127005875314855) (lf 127005875314855)) (node (lf 1477229061658452038) (lf 7822239238048180518958) (lf 1477229061658452038) (lf 1477229061658452038)) (node (lf 1080994218402152620) (lf 1044942875085570060) (lf 1080994218402152620) (lf 1080994218402152620)) (node (lf 3424597) (lf 1098986073566904376) (lf 3424597) (lf 3424597)))) (node (node (node (lf 11476885643) (lf 119859854393360) (lf 11476885643) (lf 11476885643)) (node (lf 8781505959233624260750) (lf 8043537106642709839900) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 134705007206611) (lf 864793387868880954) (lf 134705007206611) (lf 134705007206611)) (node (lf 8121147447) (lf 97867541135396) (lf 8121147447) (lf 8121147447))) (node (node (lf 10537312389) (lf 837765199141748782) (lf 10537312389) (lf 10537312389)) (node (lf 66524279119913) (lf 774711499716657192) (lf 66524279119913) (lf 66524279119913)) (node (lf 14832853149) (lf 990868890211549196) (lf 14832853149) (lf 14832853149)) (node (lf 2105591) (lf 127554489745446) (lf 2105591) (lf 2105591))) (node (node (lf 270363) (lf 927848738507571264) (lf 270363) (lf 270363)) (node (lf 105565801250972) (lf 954857684640104492) (lf 105565801250972) (lf 105565801250972)) (node (lf 15503777959) (lf 6124985642184786214924) (lf 15503777959) (lf 15503777959)) (node (lf 3506479) (lf 115462680232016) (lf 3506479) (lf 3506479))) (node (node (lf 12416524455) (lf 1116985074618007568) (lf 12416524455) (lf 12416524455)) (node (lf 6241738765) (lf 100060390408244) (lf 6241738765) (lf 6241738765)) (node (lf 16040943791) (lf 6936714443421567451156) (lf 16040943791) (lf 16040943791)) (node (lf 3260771) (lf 891820490975920188) (lf 3260771) (lf 3260771))))) (node (node (node (node (lf 1597575) (lf 3252619) (lf 9003056046445689634876) (lf 1597575)) (node (lf 6862972516324592599178) (lf 119852807651344) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 113813078204559) (lf 1080969471201902644) (lf 113813078204559) (lf 113813078204559)) (node (lf 1153054011731837160) (lf 134150351650836) (lf 1153054011731837160) (lf 1153054011731837160))) (node (node (lf 1171471) (lf 927831143905607708) (lf 1171471) (lf 1171471)) (node (lf 33538661834773) (lf 819740897712701468) (lf 33538661834773) (lf 33538661834773)) (node (lf 135804116164807) (lf 8855392024062220468288) (lf 135804116164807) (lf 135804116164807)) (node (lf 113643749955258445950812216) (lf 9002812838871671652388) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 12349259924) (lf 13086818356) (lf 12349259924) (lf 12349259924)) (node (lf 103916399648923) (lf 7084369471799921393704) (lf 103916399648923) (lf 103916399648923)) (node (lf 1925351) (lf 1605823) (lf 1925351) (lf 1925351)) (node (lf 2105585) (lf 13154795570) (lf 2105585) (lf 2105585))) (node (node (lf 352291) (lf 954876381639639118) (lf 352291) (lf 352291)) (node (lf 581699) (lf 954857684640268332) (lf 581699) (lf 581699)) (node (lf 1117020816129425576) (lf 101164465455116) (lf 1117020816129425576) (lf 1117020816129425576)) (node (lf 3375425) (lf 882806693980209202) (lf 3375425) (lf 3375425)))) (node (node (node (lf 11074117765) (lf 3383707) (lf 115461874974802) (lf 11074117765)) (node (lf 11068532865973856059404) (lf 113254932742160) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 62127843385361) (lf 981901273039798324) (lf 62127843385361) (lf 62127843385361)) (node (lf 16443662515) (lf 8707709960891962720276) (lf 16443662515) (lf 16443662515))) (node (node (lf 1225023081257508878) (lf 92369916067880) (lf 1225023081257508878) (lf 1225023081257508878)) (node (lf 93091568025198314593337364) (lf 837755297430192156) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 1794139) (lf 1080983764853276744) (lf 1794139) (lf 1794139)) (node (lf 1153058410180968632) (lf 8707709969688055742500) (lf 1153058410180968632) (lf 1153058410180968632))) (node (node (lf 12550627467) (lf 837769597188259894) (lf 12550627467) (lf 12550627467)) (node (lf 35738222026797) (lf 981877083783888936) (lf 35738222026797) (lf 35738222026797)) (node (lf 7852564517) (lf 111063828521034) (lf 7852564517) (lf 7852564517)) (node (lf 3277077) (lf 111063291478076) (lf 3277077) (lf 3277077))) (node (node (lf 1026915284316102818) (lf 981902377450422358) (lf 1026915284316102818) (lf 1026915284316102818)) (node (lf 98531217821732469624815622) (lf 9150666019036560490540) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 9224444023324234301610) (lf 882808890453360652) (lf 9224444023324234301610) (lf 9224444023324234301610)) (node (lf 3490125) (lf 9003056040948131495986) (lf 3490125) (lf 3490125)))) (node (node (node (lf 13356032135) (lf 107214597963792) (lf 8707854105766852788298) (lf 13356032135)) (node (lf 1062952877763625100) (lf 1080983764853276688) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 8929206034056095482002) (lf 864791192335286326) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 112434676557187076642734132) (lf 8560280123490093989908) (lf 112434676557187076642734132) (lf 112434676557187076642734132))) (node (node (lf 1220629) (lf 927848737165393964) (lf 1220629) (lf 1220629)) (node (lf 9076653869361651925142) (lf 8855392004271011168284) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1126020317460381850) (lf 9150666041026793046100) (lf 1126020317460381850) (lf 1126020317460381850)) (node (lf 114852675792889672658288700) (lf 1044925280483475492) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 103914386186381) (lf 954870335869190202) (lf 103914386186381) (lf 103914386186381)) (node (lf 68723570810925) (lf 1116985074887098408) (lf 68723570810925) (lf 68723570810925)) (node (lf 7449927751) (lf 990906273606893648) (lf 7449927751) (lf 7449927751)) (node (lf 3309861) (lf 114362497499206) (lf 3309861) (lf 3309861))) (node (node (lf 8486285992611741450374) (lf 85765396856848) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 1663051) (lf 927837185985019950) (lf 1663051) (lf 1663051)) (node (lf 131957302001836) (lf 7748524300655548481548) (lf 131957302001836) (lf 131957302001836)) (node (lf 3211609) (lf 7748542339243313807416) (lf 3211609) (lf 3211609)))) (node (node (node (lf 1155085) (lf 136352529055760) (lf 1155085) (lf 1155085)) (node (lf 63225610018867) (lf 6420241642551826022428) (lf 63225610018867) (lf 63225610018867)) (node (lf 134704470319253) (lf 954865381221662778) (lf 134704470319253) (lf 134704470319253)) (node (lf 16712130791) (lf 108862657576996) (lf 16712130791) (lf 16712130791))) (node (node (lf 1237015) (lf 927837191689322542) (lf 1237015) (lf 1237015)) (node (lf 136902151184567) (lf 774711503206318120) (lf 136902151184567) (lf 136902151184567)) (node (lf 778331) (lf 891794096455729172) (lf 778331) (lf 778331)) (node (lf 2056431) (lf 6936804525309719674918) (lf 2056431) (lf 2056431))) (node (node (lf 221199) (lf 981891934036115520) (lf 221199) (lf 221199)) (node (lf 516143) (lf 1116987273641361452) (lf 516143) (lf 516143)) (node (lf 66528037642281) (lf 8559955859918876213260) (lf 66528037642281) (lf 66528037642281)) (node (lf 3375413) (lf 134154378182736) (lf 3375413) (lf 3375413))) (node (node (lf 128105521160357) (lf 864785690750451728) (lf 128105521160357) (lf 128105521160357)) (node (lf 7315628045) (lf 1080963973643681844) (lf 7315628045) (lf 7315628045)) (node (lf 8855513644349823500462) (lf 8560027921910960783380) (lf 8855513644349823500462) (lf 8855513644349823500462)) (node (lf 3211625) (lf 107764756709436) (lf 3211625) (lf 3211625)))))) (node (node (node (node (node (lf 155659) (lf 3441009) (lf 8707755018878469062716) (lf 155659)) (node (lf 32438747504683) (lf 94566321848336) (lf 32438747504683) (lf 32438747504683)) (node (lf 1695823) (lf 954865381221548084) (lf 1695823) (lf 1695823)) (node (lf 13577380161132323242088) (lf 101165002326036) (lf 13577380161132323242088) (lf 13577380161132323242088))) (node (node (lf 1946296333) (lf 783715955829489692) (lf 1946296333) (lf 1946296333)) (node (lf 133603213631667) (lf 774704902646890524) (lf 133603213631667) (lf 133603213631667)) (node (lf 1098999269653364932) (lf 9150539925943575281722) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 16577781975) (lf 120957285662756) (lf 16577781975) (lf 16577781975))) (node (node (lf 1499287) (lf 963877534318641198) (lf 1499287) (lf 1499287)) (node (lf 136902151184553) (lf 819747494782468136) (lf 136902151184553) (lf 136902151184553)) (node (lf 2097372) (lf 1044940126843371540) (lf 2097372) (lf 2097372)) (node (lf 1153058960071049406) (lf 9003056034351061729318) (lf 1153058960071049406) (lf 1153058960071049406))) (node (node (lf 1269911) (lf 107215269625920) (lf 1269911) (lf 1269911)) (node (lf 1581121) (lf 8855256905078282829868) (lf 1581121) (lf 1581121)) (node (lf 108807751456828358694338600) (lf 6936714439023520940044) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (node (lf 3473719) (lf 14764703832) (lf 3473719) (lf 3473719)))) (node (node (node (lf 1597587) (lf 3449251) (lf 1098987173883838534) (lf 1597587)) (node (lf 1417261) (lf 954863182198259728) (lf 1417261) (lf 1417261)) (node (lf 1071970524325265550) (lf 119852807815220) (lf 1071970524325265550) (lf 1071970524325265550)) (node (lf 1990771) (lf 7674647256766074994708) (lf 1990771) (lf 1990771))) (node (node (lf 11745222795) (lf 981891931620196380) (lf 11745222795) (lf 11745222795)) (node (lf 33538930286629) (lf 954848888547082268) (lf 33538930286629) (lf 33538930286629)) (node (lf 135254360342678) (lf 1080969472007602240) (lf 135254360342678) (lf 135254360342678)) (node (lf 136905775554745) (lf 7748461263454904713252) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 3959644179) (lf 117660831105076) (lf 3959644179) (lf 3959644179)) (node (lf 102816351084699) (lf 837761894499958824) (lf 102816351084699) (lf 102816351084699)) (node (lf 1925315) (lf 13960208464) (lf 1925315) (lf 1925315)) (node (lf 3219847) (lf 103366441533496) (lf 3219847) (lf 3219847))) (node (node (lf 1466531) (lf 1080977173353726030) (lf 1466531) (lf 1466531)) (node (lf 1663171) (lf 94566322077740) (lf 1663171) (lf 1663171)) (node (lf 7315742763) (lf 115458116829196) (lf 7315742763) (lf 7315742763)) (node (lf 3522881) (lf 7674692309255023198258) (lf 3522881) (lf 3522881)))) (node (node (node (lf 1105927) (lf 131952334995523) (lf 1044956072983199836) (lf 1105927)) (node (lf 130304812884139) (lf 136347495497744) (lf 130304812884139) (lf 130304812884139)) (node (lf 63228026200147) (lf 117656066375732) (lf 63228026200147) (lf 63228026200147)) (node (lf 16309182643) (lf 107762072354836) (lf 16309182643) (lf 16309182643))) (node (node (lf 5570453523) (lf 107213659013160) (lf 5570453523) (lf 5570453523)) (node (lf 93696104730989123407855638) (lf 9150449837458353291292) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 121510733439179) (lf 136347764326472) (lf 121510733439179) (lf 121510733439179)) (node (lf 16846315739) (lf 107763146096676) (lf 16846315739) (lf 16846315739))) (node (node (lf 33537050976269) (lf 981884785264377910) (lf 33537050976269) (lf 33537050976269)) (node (lf 68723570860085) (lf 8855392010868080934952) (lf 68723570860085) (lf 68723570860085)) (node (lf 16443613413) (lf 909835982755938374) (lf 16443613413) (lf 16443613413)) (node (lf 3473693) (lf 127555966140476) (lf 3473693) (lf 3473693))) (node (node (lf 30239724216359) (lf 1080983768276009050) (lf 30239724216359) (lf 30239724216359)) (node (lf 1035941177349128326) (lf 95662343880750) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 68727060930605) (lf 9002857861673805905932) (lf 68727060930605) (lf 68727060930605)) (node (lf 3490127) (lf 9002857885863061717048) (lf 3490127) (lf 3490127)))) (node (node (node (lf 5033517067) (lf 10939334672) (lf 8707854109065387671632) (lf 5033517067)) (node (lf 131403384971431) (lf 136347764326416) (lf 131403384971431) (lf 131403384971431)) (node (lf 64327672078421) (lf 100063880216630) (lf 64327672078421) (lf 64327672078421)) (node (lf 136355885498580) (lf 6936723459416915230756) (lf 136355885498580) (lf 136355885498580))) (node (node (lf 10182981046450943836164) (lf 1080971124496269356) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 31339772813353) (lf 9150566931048665137180) (lf 31339772813353) (lf 31339772813353)) (node (lf 68725718605853) (lf 1117012562677792858) (lf 68725718605853) (lf 68725718605853)) (node (lf 1056887) (lf 101166210285606) (lf 1056887) (lf 1056887))) (node (node (lf 121508719730837) (lf 1116999922454822970) (lf 121508719730837) (lf 121508719730837)) (node (lf 103916399599773) (lf 8855220876281263800364) (lf 103916399599773) (lf 103916399599773)) (node (lf 16577798375) (lf 120952655151192) (lf 16577798375) (lf 16577798375)) (node (lf 3244331) (lf 134153707094086) (lf 3244331) (lf 3244331))) (node (node (lf 57727112241189) (lf 85770228695056) (lf 57727112241189) (lf 57727112241189)) (node (lf 981897982089117834) (lf 7896161322331974303790) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 7449927759) (lf 1044912086343942156) (lf 7449927759) (lf 7449927759)) (node (lf 3490139) (lf 8560235107285029503032) (lf 3490139) (lf 3490139))))) (node (node (node (node (lf 1138821) (lf 3539313) (lf 945859281747066940) (lf 1138821)) (node (lf 96218878664843) (lf 100059182432272) (lf 96218878664843) (lf 96218878664843)) (node (lf 100949364644900102929432590) (lf 1116994970222805044) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 13577380161132188991568) (lf 111060607123476) (lf 13577380161132188991568) (lf 13577380161132188991568))) (node (node (lf 95118293049477) (lf 819744752848519196) (lf 95118293049477) (lf 95118293049477)) (node (lf 1089971177395601554) (lf 8043555121041219354652) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 1098999269653250196) (lf 954868679756546112) (lf 1098999269653250196) (lf 1098999269653250196)) (node (lf 2039929) (lf 6789203550022498926628) (lf 2039929) (lf 2039929))) (node (node (lf 12282159239) (lf 1116999921649516590) (lf 12282159239) (lf 12282159239)) (node (lf 1531963) (lf 927833887449972776) (lf 1531963) (lf 1531963)) (node (lf 942183) (lf 909817291058266148) (lf 942183) (lf 942183)) (node (lf 8658067521) (lf 846770194340085802) (lf 8658067521) (lf 8658067521))) (node (node (lf 1564823) (lf 117660831105096) (lf 1564823) (lf 1564823)) (node (lf 11806492703664705601568) (lf 837764097012875308) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 136905372803301) (lf 8707601870102859120652) (lf 136905372803301) (lf 136905372803301)) (node (lf 3359035) (lf 127558113624156) (lf 3359035) (lf 3359035)))) (node (node (node (lf 2483134469) (lf 3375485) (lf 990902981850005578) (lf 2483134469)) (node (lf 33538124898317) (lf 1116994970222805008) (lf 33538124898317) (lf 33538124898317)) (node (lf 5436465169) (lf 954876376337989684) (lf 5436465169) (lf 5436465169)) (node (lf 7986896979) (lf 6936804515414115024916) (lf 7986896979) (lf 7986896979))) (node (node (lf 13892968591) (lf 1116999920441557020) (lf 13892968591) (lf 13892968591)) (node (lf 64325255864357) (lf 1116978477548339228) (lf 64325255864357) (lf 64325255864357)) (node (lf 66526426882133) (lf 1117005965339246664) (lf 66526426882133) (lf 66526426882133)) (node (lf 136905641238713) (lf 9002839860469435924516) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 6107389979) (lf 131954482479156) (lf 6107389979) (lf 6107389979)) (node (lf 7010609527555859234970) (lf 7822284270745919422504) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 8929278100447367282850) (lf 14764728412) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3375377) (lf 12348751928) (lf 3375377) (lf 3375377))) (node (node (lf 88255274414894044227608610) (lf 963886881576763476) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 125357547602052) (lf 8855392013067104190508) (lf 125357547602052) (lf 125357547602052)) (node (lf 15906726091) (lf 129751768203276) (lf 15906726091) (lf 15906726091)) (node (lf 3260743) (lf 107764085620786) (lf 3260743) (lf 3260743)))) (node (node (node (lf 1237127) (lf 94568939094032) (lf 8707773038774536716358) (lf 1237127)) (node (lf 130303739076749) (lf 1117005965339246608) (lf 130303739076749) (lf 130303739076749)) (node (lf 133605092925651) (lf 1117024657037197364) (lf 133605092925651) (lf 133605092925651)) (node (lf 68727597867061) (lf 1098986071150985236) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 14161191059) (lf 819749701120606252) (lf 14161191059) (lf 14161191059)) (node (lf 135802102669491) (lf 981870486714122268) (lf 135802102669491) (lf 135802102669491)) (node (lf 121510733373595) (lf 963883578277150798) (lf 121510733373595) (lf 121510733373595)) (node (lf 16846119099) (lf 1098986072224727076) (lf 16846119099) (lf 16846119099))) (node (node (lf 85835946946058649289785356) (lf 1116999922186387510) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 35738221977645) (lf 9150548923247225389096) (lf 35738221977645) (lf 35738221977645)) (node (lf 16443547813) (lf 936859779543466058) (lf 16443547813) (lf 16443547813)) (node (lf 3408159) (lf 13557596234) (lf 3408159) (lf 3408159))) (node (node (lf 100617059377319) (lf 1117024662070427760) (lf 100617059377319) (lf 100617059377319)) (node (lf 57729796874311) (lf 1080959575597154350) (lf 57729796874311) (lf 57729796874311)) (node (lf 132507057873069) (lf 945863683283238924) (lf 132507057873069) (lf 132507057873069)) (node (lf 3277139) (lf 107764488273976) (lf 3277139) (lf 3277139)))) (node (node (node (lf 13624254603) (lf 116561319460880) (lf 1098999263142838360) (lf 13624254603)) (node (lf 1071961176664260774) (lf 7084306414808068325404) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 12544308438262711230546) (lf 9150548930943806783542) (lf 12544308438262711230546) (lf 12544308438262711230546)) (node (lf 2023543) (lf 6936741473815424745508) (lf 2023543) (lf 2023543))) (node (node (lf 10182981059645553156100) (lf 95668450787374) (lf 10182981059645553156100) (lf 10182981059645553156100)) (node (lf 66524279136297) (lf 6715389554328785485864) (lf 66524279136297) (lf 66524279136297)) (node (lf 8389369885) (lf 891789696731439116) (lf 8389369885) (lf 8389369885)) (node (lf 974959) (lf 115459861659686) (lf 974959) (lf 974959))) (node (node (lf 990895282651873428) (lf 105557948653632) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 105565801365660) (lf 864785690750517292) (lf 105565801365660) (lf 105565801365660)) (node (lf 16040911015) (lf 1062977062656868447) (lf 16040911015) (lf 16040911015)) (node (lf 3522861) (lf 120959835799626) (lf 3522861) (lf 3522861))) (node (node (lf 1333122668064743460) (lf 864783491727163408) (lf 1333122668064743460) (lf 1333122668064743460)) (node (lf 7315529803) (lf 954858786836348974) (lf 7315529803) (lf 7315529803)) (node (lf 16175194319) (lf 90169885884436) (lf 16175194319) (lf 16175194319)) (node (lf 3514795) (lf 8707854095871248138296) (lf 3514795) (lf 3514795))))) (node (node (node (node (lf 1138823) (lf 3277173) (lf 8560280145480326545468) (lf 1138823)) (node (lf 129204227498123) (lf 113254932578320) (lf 129204227498123) (lf 129204227498123)) (node (lf 131405666967751) (lf 954868679756480564) (lf 131405666967751) (lf 131405666967751)) (node (lf 141303419347153) (lf 120956211920916) (lf 141303419347153) (lf 141303419347153))) (node (node (lf 94568470126730) (lf 864780749122306076) (lf 94568470126730) (lf 94568470126730)) (node (lf 31339638579237) (lf 783712100559470620) (lf 31339638579237) (lf 31339638579237)) (node (lf 48934106488855) (lf 1116998268757803072) (lf 48934106488855) (lf 48934106488855)) (node (lf 66528305946681) (lf 7674647265562168016932) (lf 66528305946681) (lf 66528305946681))) (node (node (lf 12416376981) (lf 107214866432052) (lf 12416376981) (lf 12416376981)) (node (lf 94905178124558541550665754) (lf 1080956277062271016) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 1990885) (lf 12819152934) (lf 1990885) (lf 1990885)) (node (lf 17249018097) (lf 8560280135584721895466) (lf 17249018097) (lf 17249018097))) (node (node (lf 4362346513) (lf 136352529055816) (lf 4362346513) (lf 4362346513)) (node (lf 140750441922748) (lf 9150449846254446313516) (lf 140750441922748) (lf 140750441922748)) (node (lf 1117024664621465828) (lf 765688908372852748) (lf 1117024664621465828) (lf 1117024664621465828)) (node (lf 3506491) (lf 134155988795496) (lf 3506491) (lf 3506491)))) (node (node (node (lf 1351813) (lf 3506557) (lf 114362363347024) (lf 1351813)) (node (lf 59927477723173) (lf 1080969471201902608) (lf 59927477723173) (lf 59927477723173)) (node (lf 7583965257) (lf 1117005965339246644) (lf 7583965257) (lf 7583965257)) (node (lf 16577896691) (lf 7453331363877431509012) (lf 16577896691) (lf 16577896691))) (node (node (lf 10035389081661512728588) (lf 92369915904040) (lf 10035389081661512728588) (lf 10035389081661512728588)) (node (lf 64325524299797) (lf 9150404801462079504412) (lf 64325524299797) (lf 64325524299797)) (node (lf 1549287205854937160) (lf 1117009263874179144) (lf 1549287205854937160) (lf 1549287205854937160)) (node (lf 1153058410315284664) (lf 846766895805202468) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 14698127515) (lf 136352529055796) (lf 14698127515) (lf 14698127515)) (node (lf 9224227823600260169882) (lf 927833887450136616) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 7047258149) (lf 15838576735) (lf 7047258149) (lf 7047258149)) (node (lf 3522833) (lf 134152767569976) (lf 3522833) (lf 3522833))) (node (node (lf 95119098552453) (lf 1117009268907638868) (lf 95119098552453) (lf 95119098552453)) (node (lf 43435608825863) (lf 9150548925446248644652) (lf 43435608825863) (lf 43435608825863)) (node (lf 16846250187) (lf 7748461250260765179916) (lf 16846250187) (lf 16846250187)) (node (lf 3424585) (lf 8560235103986494619698) (lf 3424585) (lf 3424585)))) (node (node (node (lf 13355835527) (lf 10939170832) (lf 8707854103567829532742) (lf 13355835527)) (node (lf 1062944631225090188) (lf 116556554731536) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 8043744303020015894674) (lf 7822284278442500816950) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 112434676557187077582258228) (lf 8560226080294565445652) (lf 112434676557187077582258228) (lf 112434676557187077582258228))) (node (node (lf 14161240211) (lf 94568939323436) (lf 14161240211) (lf 14161240211)) (node (lf 135801968418983) (lf 9150512887853136592924) (lf 135801968418983) (lf 135801968418983)) (node (lf 990912328639266970) (lf 963886876812034132) (lf 990912328639266970) (lf 990912328639266970)) (node (lf 68727329366077) (lf 7748542328248197529636) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 85837127663781805736230924) (lf 878307492936286266) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 68723839311917) (lf 981877086065737768) (lf 68723839311917) (lf 68723839311917)) (node (lf 7449944167) (lf 1044946171204460618) (lf 7449944167) (lf 7449944167)) (node (lf 3178789) (lf 15570862184) (lf 3178789) (lf 3178789))) (node (node (lf 127005875364007) (lf 136352529088632) (lf 127005875364007) (lf 127005875364007)) (node (lf 1477237857751474246) (lf 7822257252446690033710) (lf 1477237857751474246) (lf 1477237857751474246)) (node (lf 1080994218402152620) (lf 1062957273595084812) (lf 1080994218402152620) (lf 1080994218402152620)) (node (lf 3408215) (lf 7453376419664914595896) (lf 3408215) (lf 3408215)))) (node (node (node (lf 13624369291) (lf 131952334995472) (lf 13624369291) (lf 13624369291)) (node (lf 1466419) (lf 8855193845887406506012) (lf 1466419) (lf 1466419)) (node (lf 121510330785941) (lf 7822284280641524072506) (lf 121510330785941) (lf 121510330785941)) (node (lf 7986667575) (lf 101166076067876) (lf 7986667575) (lf 7986667575))) (node (node (lf 14295474325) (lf 864786796906020910) (lf 14295474325) (lf 14295474325)) (node (lf 66524816023593) (lf 7822194198753371848744) (lf 66524816023593) (lf 66524816023593)) (node (lf 121510733455517) (lf 1062926485121916940) (lf 121510733455517) (lf 121510733455517)) (node (lf 2105583) (lf 129753513033766) (lf 2105583) (lf 2105583))) (node (node (lf 270359) (lf 954870336271843392) (lf 270359) (lf 270359)) (node (lf 532543) (lf 963864884029063212) (lf 532543) (lf 532543)) (node (lf 9076870068535266164902) (lf 81373255860236) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3522863) (lf 13959364688) (lf 3522863) (lf 3522863))) (node (node (lf 128105521160359) (lf 92367298560016) (lf 128105521160359) (lf 128105521160359)) (node (lf 7315480589) (lf 927841584031383604) (lf 7315480589) (lf 7315480589)) (node (lf 16040911055) (lf 882795696850501652) (lf 16040911055) (lf 16040911055)) (node (lf 3309923) (lf 909834889485434940) (lf 3309923) (lf 3309923))))) (node (node (node (node (lf 1204363) (lf 3277175) (lf 9003074060844199149628) (lf 1204363)) (node (lf 8633913991695816810658) (lf 131948911951888) (lf 8633913991695816810658) (lf 8633913991695816810658)) (node (lf 1071971074416656582) (lf 1116998268757737524) (lf 1071971074416656582) (lf 1071971074416656582)) (node (lf 1085498367919587536) (lf 6936777493816350752788) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 1140973579) (lf 927848736091652124) (lf 1140973579) (lf 1140973579)) (node (lf 64325524299827) (lf 837755296490618908) (lf 64325524299827) (lf 64325524299827)) (node (lf 118211661586583) (lf 9150539929242110165056) (lf 118211661586583) (lf 118211661586583)) (node (lf 113643491687329514818043960) (lf 6936804524210208047140) (lf 113643491687329514818043960) (lf 113643491687329514818043960))) (node (node (lf 1269787) (lf 113260637044788) (lf 1269787) (lf 1269787)) (node (lf 138001394393267) (lf 819747495990444072) (lf 138001394393267) (lf 138001394393267)) (node (lf 1990887) (lf 1605727) (lf 1990887) (lf 1990887)) (node (lf 17248952513) (lf 114361155321906) (lf 17248952513) (lf 17248952513))) (node (node (lf 417827) (lf 954876383787122766) (lf 417827) (lf 417827)) (node (lf 614467) (lf 963864884029227052) (lf 614467) (lf 614467)) (node (lf 1117024664621465768) (lf 103363488743436) (lf 1117024664621465768) (lf 1117024664621465768)) (node (lf 3408193) (lf 7305739413381651562546) (lf 3408193) (lf 3408193)))) (node (node (node (lf 13221601413) (lf 3408255) (lf 1062964973934575698) (lf 13221601413)) (node (lf 11068532865973856010252) (lf 116553870278672) (lf 11068532865973856010252) (lf 11068532865973856010252)) (node (lf 16174948559) (lf 1080980466318344244) (lf 16174948559) (lf 16174948559)) (node (lf 16577880275) (lf 9002857866071852417044) (lf 16577880275) (lf 16577880275))) (node (node (lf 1225023081257508876) (lf 1080956280485314600) (lf 1225023081257508876) (lf 1225023081257508876)) (node (lf 1499191) (lf 9150422815860589019164) (lf 1499191) (lf 1499191)) (node (lf 51133398278219) (lf 1117012562409111624) (lf 51133398278219) (lf 51133398278219)) (node (lf 2056315) (lf 9002857874867945439268) (lf 2056315) (lf 2056315))) (node (node (lf 14698111115) (lf 878304194132918326) (lf 14698111115) (lf 14698111115)) (node (lf 35738222026781) (lf 1080956277062434856) (lf 35738222026781) (lf 35738222026781)) (node (lf 15906709733) (lf 114362363404368) (lf 15906709733) (lf 15906709733)) (node (lf 3293461) (lf 114361826410556) (lf 3293461) (lf 3293461))) (node (node (lf 8412490009117514285188) (lf 981902379597906006) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 127008023109831) (lf 1080958476891324460) (lf 127008023109831) (lf 127008023109831)) (node (lf 1941613) (lf 7453331359479384997900) (lf 1941613) (lf 1941613)) (node (lf 3359055) (lf 882808893406150712) (lf 3359055) (lf 3359055)))) (node (node (node (lf 1384583) (lf 102265520603152) (lf 8560235120479169036368) (lf 1384583)) (node (lf 1433647) (lf 1117012562409111568) (lf 1433647) (lf 1433647)) (node (lf 1744981) (lf 954863182198407222) (lf 1744981) (lf 1744981)) (node (lf 136905641320661) (lf 9003056024455457079316) (lf 136905641320661) (lf 136905641320661))) (node (node (lf 29139004465171) (lf 954857689941966892) (lf 29139004465171) (lf 29139004465171)) (node (lf 9076653869361651826838) (lf 9150539909450900865052) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1810525) (lf 1080980467123880020) (lf 1810525) (lf 1810525)) (node (lf 114852675792889672121417788) (lf 9003001990056021557284) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 121506572230797) (lf 963877535123947578) (lf 121506572230797) (lf 121506572230797)) (node (lf 68723570810909) (lf 783720896652492844) (lf 68723570810909) (lf 68723570810909)) (node (lf 7986798663) (lf 1062963868517261392) (lf 7986798663) (lf 7986798663)) (node (lf 3326245) (lf 115462009143366) (lf 3326245) (lf 3326245))) (node (node (lf 8486322021408760414342) (lf 864776894657298448) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 6107553867) (lf 954858784151896110) (lf 6107553867) (lf 6107553867)) (node (lf 1957999) (lf 891789697939456012) (lf 1957999) (lf 1957999)) (node (lf 3277145) (lf 8707773031077955321912) (lf 3277145) (lf 3277145)))) (node (node (node (lf 15944059559947) (lf 10939760656) (lf 15944059559947) (lf 15944059559947)) (node (lf 63225878470707) (lf 774704901304713244) (lf 63225878470707) (lf 63225878470707)) (node (lf 134705007206597) (lf 1080966172667084858) (lf 134705007206597) (lf 134705007206597)) (node (lf 16712130775) (lf 111061680865316) (lf 16712130775) (lf 16712130775))) (node (node (lf 3691175955) (lf 954858789453594670) (lf 3691175955) (lf 3691175955)) (node (lf 12416639145) (lf 783718697629237288) (lf 12416639145) (lf 12416639145)) (node (lf 778327) (lf 909808494965243924) (lf 778327) (lf 778327)) (node (lf 2056383) (lf 8560136018197622521894) (lf 2056383) (lf 2056383))) (node (node (lf 778267) (lf 1080969474624847936) (lf 778267) (lf 778267)) (node (lf 1581247) (lf 94566321913900) (lf 1581247) (lf 1581247)) (node (lf 62129453998121) (lf 6272631652368769122316) (lf 62129453998121) (lf 62129453998121)) (node (lf 3424565) (lf 120960372670546) (lf 3424565) (lf 3424565))) (node (node (lf 15637749925) (lf 94562832187408) (lf 15637749925) (lf 15637749925)) (node (lf 1495254456089575498) (lf 100063880069172) (lf 1495254456089575498) (lf 1495254456089575498)) (node (lf 1974385) (lf 9002749779680795328532) (lf 1974385) (lf 1974385)) (node (lf 3260777) (lf 1044942878306795580) (lf 3260777) (lf 3260777)))))) (node (node (node (node (node (lf 286739) (lf 3457393) (lf 9002902924058358759484) (lf 286739)) (node (lf 90068884478223274941366282) (lf 95661001654288) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 44535523139655) (lf 963872580610506804) (lf 44535523139655) (lf 44535523139655)) (node (lf 13577312605488510992464) (lf 103364025614356) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 3020038157) (lf 878297595318222876) (lf 3020038157) (lf 3020038157)) (node (lf 133603213598867) (lf 7600833263271384809500) (lf 133603213598867) (lf 133603213598867)) (node (lf 990909030104334484) (lf 954865383906115642) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 16577781943) (lf 127554355527716) (lf 16577781943) (lf 16577781943))) (node (node (lf 1761431) (lf 981880387217866798) (lf 1761431) (lf 1761431)) (node (lf 16711688377) (lf 837761893560385576) (lf 16711688377) (lf 16711688377)) (node (lf 17181671632) (lf 1044916484390510612) (lf 17181671632) (lf 17181671632)) (node (lf 2105473) (lf 103365502009386) (lf 2105473) (lf 2105473))) (node (node (lf 1269903) (lf 113260637044808) (lf 1269903) (lf 1269903)) (node (lf 11806208975238779568160) (lf 7084387488397454164012) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 136905372803303) (lf 882795696313630732) (lf 136905372803303) (lf 136905372803303)) (node (lf 3506487) (lf 15570108504) (lf 3506487) (lf 3506487)))) (node (node (node (lf 7158066364012550996100) (lf 3539321) (lf 936859786321461322) (lf 7158066364012550996100)) (node (lf 33538124898341) (lf 1116992771199516688) (lf 33538124898341) (lf 33538124898341)) (node (lf 1712209) (lf 131948912115764) (lf 1712209) (lf 1712209)) (node (lf 7986913395) (lf 7748434233061047418900) (lf 7986913395) (lf 7986913395))) (node (node (lf 13892706443) (lf 1080953531236483100) (lf 13892706443) (lf 13892706443)) (node (lf 33538930286613) (lf 963856087936040988) (lf 33538930286613) (lf 33538930286613)) (node (lf 135254360244374) (lf 1116998269026631744) (lf 135254360244374) (lf 135254360244374)) (node (lf 136905775456441) (lf 8117396144929766834212) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 6107127827) (lf 119857706909748) (lf 6107127827) (lf 6107127827)) (node (lf 138001260109995) (lf 8855274917277769089064) (lf 138001260109995) (lf 138001260109995)) (node (lf 1925283) (lf 13959422032) (lf 1925283) (lf 1925283)) (node (lf 3285391) (lf 13154844728) (lf 3285391) (lf 3285391))) (node (node (lf 1351717) (lf 1117005970372755534) (lf 1351717) (lf 1351717)) (node (lf 1728707) (lf 7896134299634698403884) (lf 1728707) (lf 1728707)) (node (lf 7181262891) (lf 9395961868) (lf 7181262891) (lf 7181262891)) (node (lf 3547567) (lf 9002857882564526833714) (lf 3547567) (lf 3547567)))) (node (node (node (lf 4765048839) (lf 89620666875920) (lf 1062970471492714588) (lf 4765048839)) (node (lf 130303739125901) (lf 8322088976) (lf 130303739125901) (lf 130303739125901)) (node (lf 102158438020456222141603906) (lf 1080983764853276724) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 9224480056519836713138) (lf 990899680093896724) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 10134659219) (lf 783720904101576748) (lf 10134659219) (lf 10134659219)) (node (lf 93696104730989123407757334) (lf 864776898684125212) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 138003542139091) (lf 9150539936938691559502) (lf 138003542139091) (lf 138003542139091)) (node (lf 16846315707) (lf 990899681167638564) (lf 16846315707) (lf 16846315707))) (node (node (lf 51129237020685) (lf 981891933365026870) (lf 51129237020685) (lf 51129237020685)) (node (lf 33539064438813) (lf 9150539916047970631720) (lf 33539064438813) (lf 33539064438813)) (node (lf 15906676933) (lf 945864779774967878) (lf 15906676933) (lf 15906676933)) (node (lf 3490077) (lf 129754989428796) (lf 3490077) (lf 3490077))) (node (node (lf 30239321546759) (lf 1080983770423492698) (lf 30239321546759) (lf 30239321546759)) (node (lf 1035945575395639430) (lf 927837185984856110) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 7584194605) (lf 891820487754694668) (lf 7584194605) (lf 7584194605)) (node (lf 3539279) (lf 891820490707484728) (lf 3539279) (lf 3539279)))) (node (node (node (lf 9597722763) (lf 13086818320) (lf 9003056057440805912656) (lf 9597722763)) (node (lf 131403384971407) (lf 6346436651858344083484) (lf 131403384971407) (lf 131403384971407)) (node (lf 51133264076821) (lf 8855392018564662329398) (lf 51133264076821) (lf 51133264076821)) (node (lf 1117027414004498644) (lf 747687704002871332) (lf 1117027414004498644) (lf 1117027414004498644))) (node (node (lf 10182981059645553156114) (lf 1116987276527599660) (lf 10182981059645553156114) (lf 10182981059645553156114)) (node (lf 66524279136309) (lf 981870488995971100) (lf 66524279136309) (lf 66524279136309)) (node (lf 8389369941) (lf 1117024657305698416) (lf 8389369941) (lf 8389369941)) (node (lf 1056879) (lf 103365233573926) (lf 1056879) (lf 1056879))) (node (node (lf 121508719730829) (lf 102265521143866) (lf 121508719730829) (lf 121508719730829)) (node (lf 106115557073053) (lf 9150368781461153497132) (lf 106115557073053) (lf 106115557073053)) (node (lf 15638257863) (lf 129749620613208) (lf 15638257863) (lf 15638257863)) (node (lf 3326251) (lf 114362765934666) (lf 3326251) (lf 3326251))) (node (node (lf 57728185999399) (lf 774711497837576208) (lf 57728185999399) (lf 57728185999399)) (node (lf 1053955576127045770) (lf 8043735274921919152174) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 7449731119) (lf 8560280119092047478796) (lf 7449731119) (lf 7449731119)) (node (lf 3539291) (lf 8707809059874974351416) (lf 3539291) (lf 3539291))))) (node (node (node (node (lf 1204357) (lf 3539315) (lf 8560235109484052758588) (lf 1204357)) (node (lf 129204361732267) (lf 102258474123280) (lf 129204361732267) (lf 129204361732267)) (node (lf 114912858300615) (lf 102262903357492) (lf 114912858300615) (lf 114912858300615)) (node (lf 132507192107217) (lf 114359142055956) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 774704907278172292) (lf 878301993364799516) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 1089973376418857106) (lf 8855211860285916020764) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 1761367) (lf 963875879145504832) (lf 1761367) (lf 1761367)) (node (lf 70926621122649) (lf 6936777502612443775012) (lf 70926621122649) (lf 70926621122649))) (node (node (lf 14429642887) (lf 95668451377198) (lf 14429642887) (lf 14429642887)) (node (lf 33539064487979) (lf 954855485616848936) (lf 33539064487979) (lf 33539064487979)) (node (lf 106994141370981130044981282) (lf 936838888822538276) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 8658034801) (lf 8707709972986590625834) (lf 8658034801) (lf 8658034801))) (node (node (lf 104463940632718) (lf 119857706909768) (lf 104463940632718) (lf 104463940632718)) (node (lf 11806492703664705568800) (lf 864785691287486508) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 132506789388457) (lf 91268860657676) (lf 132506789388457) (lf 132506789388457)) (node (lf 3391803) (lf 129757136912476) (lf 3391803) (lf 3391803)))) (node (node (node (lf 2483200005) (lf 3391869) (lf 1044946177378549834) (lf 2483200005)) (node (lf 59927477723179) (lf 102262903357456) (lf 59927477723179) (lf 59927477723179)) (node (lf 62127843434569) (lf 963883575726948404) (lf 62127843434569) (lf 62127843434569)) (node (lf 8255332403) (lf 8560117993903508357140) (lf 8255332403) (lf 8255332403))) (node (node (lf 927837190347636870) (lf 89620667662364) (lf 927837190347636870) (lf 927837190347636870)) (node (lf 64325255864341) (lf 85770228891676) (lf 64325255864341) (lf 64325255864341)) (node (lf 66526426882121) (lf 113258019799112) (lf 66526426882121) (lf 66526426882121)) (node (lf 141303956185273) (lf 882808892063973412) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 10537361555) (lf 136347495333923) (lf 10537361555) (lf 10537361555)) (node (lf 9224227824150620029098) (lf 8855301938875533361192) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 1876069) (lf 15570821224) (lf 1876069) (lf 1876069)) (node (lf 3408145) (lf 120958627840056) (lf 3408145) (lf 3408145))) (node (node (lf 88255274378863047984037892) (lf 981901277938794580) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 1026937276495052932) (lf 9150539918246993887276) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 15906726059) (lf 134149814779916) (lf 15906726059) (lf 15906726059)) (node (lf 3293511) (lf 1098986073164251186) (lf 3293511) (lf 3293511)))) (node (node (node (lf 1368199) (lf 107213926793232) (lf 8560235114981610897478) (lf 1368199)) (node (lf 130304812884109) (lf 113258019799056) (lf 130304812884109) (lf 130304812884109)) (node (lf 118211795902611) (lf 131949717749812) (lf 118211795902611) (lf 118211795902611)) (node (lf 66528305913909) (lf 7453376399873705295892) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 12013723795) (lf 837764099630121004) (lf 12013723795) (lf 12013723795)) (node (lf 101717107859607) (lf 1080949679992668188) (lf 101717107859607) (lf 101717107859607)) (node (lf 138003542139035) (lf 9150666037728258162766) (lf 138003542139035) (lf 138003542139035)) (node (lf 1130536563082215610) (lf 7453376408669798318116) (lf 1130536563082215610) (lf 1130536563082215610))) (node (node (lf 85837127663781805736280084) (lf 100066497888310) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 35738221977629) (lf 963862687556223016) (lf 35738221977629) (lf 35738221977629)) (node (lf 15369543845) (lf 945866978798223434) (lf 15369543845) (lf 15369543845)) (node (lf 3473695) (lf 13960249424) (lf 3473695) (lf 3473695))) (node (node (lf 96218610196615) (lf 131952335093872) (lf 96218610196615) (lf 96218610196615)) (node (lf 57730333745223) (lf 1116988373152989230) (lf 57730333745223) (lf 57730333745223)) (node (lf 132507057823917) (lf 107761535483916) (lf 132507057823917) (lf 132507057823917)) (node (lf 3342675) (lf 990899682509815864) (lf 3342675) (lf 3342675)))) (node (node (node (lf 11476787339) (lf 117660831105040) (lf 1062977062656868440) (lf 11476787339)) (node (lf 1071961176664260750) (lf 756690504137375772) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 12544308438262509879316) (lf 9150666024534118629430) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 8121147507) (lf 765702102512386084) (lf 8121147507) (lf 8121147507))) (node (node (lf 10537312403) (lf 107214061076526) (lf 10537312403) (lf 10537312403)) (node (lf 35737953542185) (lf 6862963506918730334248) (lf 35737953542185) (lf 35737953542185)) (node (lf 12839492372788973043740) (lf 945832893937762316) (lf 12839492372788973043740) (lf 12839492372788973043740)) (node (lf 115457138689183988937637950) (lf 11140792358) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 990895282651873420) (lf 107215269199936) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 864795044787617948) (lf 94562832252972) (lf 864795044787617948) (lf 864795044787617948)) (node (lf 16577781959) (lf 1099005865245966440) (lf 16577781959) (lf 16577781959)) (node (lf 3359023) (lf 127556905664586) (lf 3359023) (lf 3359023))) (node (node (lf 101716168335525) (lf 92363808899088) (lf 101716168335525) (lf 101716168335525)) (node (lf 5436432397) (lf 837769590141796404) (lf 5436432397) (lf 5436432397)) (node (lf 16175194287) (lf 6567779561946705330196) (lf 16175194287) (lf 16175194287)) (node (lf 3162467) (lf 9003002001051137835064) (lf 3162467) (lf 3162467))))) (node (node (node (node (lf 1204359) (lf 3309941) (lf 9003002003250161090620) (lf 1204359)) (node (lf 102816082649227) (lf 116553870114832) (lf 102816082649227) (lf 102816082649227)) (node (lf 114912858267791) (lf 963875879145439284) (lf 114912858267791) (lf 114912858267791)) (node (lf 141303419314385) (lf 127553281785876) (lf 141303419314385) (lf 141303419314385))) (node (node (lf 774704907278172292) (lf 878307490923020316) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 64325255864371) (lf 7822203199355556839452) (lf 64325255864371) (lf 64325255864371)) (node (lf 103367511432038939215151126) (lf 105561438355520) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 66527500640313) (lf 7748434241857140441124) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 1515671) (lf 105564055535668) (lf 1515671) (lf 1515671)) (node (lf 94905178124558541550600218) (lf 1116985074618105896) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 1876163) (lf 12819251250) (lf 1876163) (lf 1876163)) (node (lf 2105593) (lf 101167015591986) (lf 2105593) (lf 2105593))) (node (node (lf 303139) (lf 10939760712) (lf 303139) (lf 303139)) (node (lf 140750441922744) (lf 864785694777147436) (lf 140750441922744) (lf 140750441922744)) (node (lf 9150666052579048063144) (lf 8707628891700623392780) (lf 9150666052579048063144) (lf 9150666052579048063144)) (node (lf 3522875) (lf 134156257230956) (lf 3522875) (lf 3522875)))) (node (node (node (lf 1613957) (lf 3539325) (lf 1062963874422947920) (lf 1613957)) (node (lf 59926403915789) (lf 1116998268757737488) (lf 59926403915789) (lf 59926403915789)) (node (lf 5436416017) (lf 113258019799092) (lf 5436416017) (lf 5436416017)) (node (lf 16846332147) (lf 7674692292762348781588) (lf 16846332147) (lf 16846332147))) (node (node (lf 1225023080250851340) (lf 819747502097350696) (lf 1225023080250851340) (lf 1225023080250851340)) (node (lf 64324987297813) (lf 819740902410338332) (lf 64324987297813) (lf 64324987297813)) (node (lf 1549304248486510676) (lf 116556554731592) (lf 1549304248486510676) (lf 1549304248486510676)) (node (lf 1121531563521933496) (lf 8117414159328276348964) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 12550627475) (lf 10939760692) (lf 12550627475) (lf 12550627475)) (node (lf 1548349) (lf 954855485617012776) (lf 1548349) (lf 1548349)) (node (lf 7852630117) (lf 16376127604) (lf 7852630117) (lf 7852630117)) (node (lf 3178773) (lf 13154877500) (lf 3178773) (lf 3178773))) (node (node (lf 125905692598437) (lf 116559172304980) (lf 125905692598437) (lf 125905692598437)) (node (lf 98531217821735768226848834) (lf 8855419034664868462636) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 16846250155) (lf 8560117989505461846028) (lf 16846250155) (lf 16846250155)) (node (lf 3539273) (lf 9002956961756329164850) (lf 3539273) (lf 3539273)))) (node (node (node (lf 11208417415) (lf 13086654480) (lf 9003056051943247773766) (lf 11208417415)) (node (lf 1062952877763674252) (lf 1080981565829988368) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 8929188018558074372242) (lf 8855301946572114755638) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 112434528969722038816768052) (lf 9002947938064399990804) (lf 112434528969722038816768052) (lf 112434528969722038816768052))) (node (node (lf 14161436819) (lf 107213927022636) (lf 14161436819) (lf 14161436819)) (node (lf 7010591510958326464662) (lf 927827293467426844) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1126020867820241050) (lf 8855419056655101018196) (lf 1126020867820241050) (lf 1126020867820241050)) (node (lf 114852675792889672658419804) (lf 8560226089090658467876) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 86322065875085) (lf 107214866546746) (lf 86322065875085) (lf 86322065875085)) (node (lf 68723839311901) (lf 9150666016837537234984) (lf 68723839311901) (lf 68723839311901)) (node (lf 7047274567) (lf 945870277333106768) (lf 7047274567) (lf 7047274567)) (node (lf 3195173) (lf 15839297644) (lf 3195173) (lf 3195173))) (node (node (lf 6715398561535624495238) (lf 756690501989793808) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 12101532535098593321030) (lf 864786790799114286) (lf 12101532535098593321030) (lf 12101532535098593321030)) (node (lf 131957302050988) (lf 1098986070614114316) (lf 131957302050988) (lf 131957302050988)) (node (lf 3424599) (lf 7748524324844804292664) (lf 3424599) (lf 3424599)))) (node (node (node (lf 13624500363) (lf 131954482479120) (lf 13624500363) (lf 13624500363)) (node (lf 32439284441139) (lf 9150341751067296202780) (lf 32439284441139) (lf 32439284441139)) (node (lf 134704470319301) (lf 8855301948771138011194) (lf 134704470319301) (lf 134704470319301)) (node (lf 113038991888536552793096246) (lf 103365099356196) (lf 113038991888536552793096246) (lf 113038991888536552793096246))) (node (node (lf 14295408773) (lf 878307492130979886) (lf 14295408773) (lf 14295408773)) (node (lf 11511308765289750364200) (lf 8855211866882985787432) (lf 11511308765289750364200) (lf 11511308765289750364200)) (node (lf 14832803997) (lf 12819005460) (lf 14832803997) (lf 14832803997)) (node (lf 2105535) (lf 134151559610406) (lf 2105535) (lf 2105535))) (node (node (lf 270351) (lf 963877535526600768) (lf 270351) (lf 270351)) (node (lf 516155) (lf 981879282806980652) (lf 516155) (lf 516155)) (node (lf 1908841) (lf 6936642381429482881036) (lf 1908841) (lf 1908841)) (node (lf 3162419) (lf 127557308317776) (lf 3162419) (lf 3162419))) (node (node (lf 15637749927) (lf 94561490010128) (lf 15637749927) (lf 15637749927)) (node (lf 7315628113) (lf 954863182198259764) (lf 7315628113) (lf 7315628113)) (node (lf 16040911023) (lf 7305649324896429572116) (lf 16040911023) (lf 16040911023)) (node (lf 3342691) (lf 936856487249707068) (lf 3342691) (lf 3342691))))) (node (node (node (node (lf 1335435) (lf 3375481) (lf 909835989533933638) (lf 1335435)) (node (lf 8633859947400709554314) (lf 136347495333904) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 936862535504150670) (lf 105561438289972) (lf 936862535504150670) (lf 936862535504150670)) (node (lf 1153054011731837136) (lf 882803393432010772) (lf 1153054011731837136) (lf 1153054011731837136))) (node (node (lf 3154255887) (lf 954870333855924252) (lf 3154255887) (lf 3154255887)) (node (lf 29140480991253) (lf 864776894657495068) (lf 29140480991253) (lf 29140480991253)) (node (lf 135804116066455) (lf 954868682440998976) (lf 135804116066455) (lf 135804116066455)) (node (lf 113643749955258445145505848) (lf 7305739405685070168100) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 1946378259) (lf 113262784528436) (lf 1946378259) (lf 1946378259)) (node (lf 103916399583387) (lf 7822239234749645635624) (lf 103916399583387) (lf 103916399583387)) (node (lf 1892547) (lf 13289119814) (lf 1892547) (lf 1892547)) (node (lf 2105537) (lf 127555295051826) (lf 2105537) (lf 2105537))) (node (node (lf 1351843) (lf 963883583041880142) (lf 1351843) (lf 1351843)) (node (lf 680003) (lf 981879282807144492) (lf 680003) (lf 680003)) (node (lf 1117024664621449384) (lf 13154484236) (lf 1117024664621449384) (lf 1117024664621449384)) (node (lf 3440961) (lf 7674674294856513683506) (lf 3440961) (lf 3440961)))) (node (node (node (lf 11074183301) (lf 3473791) (lf 1098993770953605202) (lf 11074183301)) (node (lf 103915460059301) (lf 117653516124176) (lf 103915460059301) (lf 103915460059301)) (node (lf 16107839694) (lf 1117009263874179124) (lf 16107839694) (lf 16107839694)) (node (lf 16577880243) (lf 891820488291565588) (lf 16577880243) (lf 16577880243))) (node (node (lf 1204243) (lf 1080971124227833896) (lf 1204243) (lf 1204243)) (node (lf 31339772796967) (lf 837755300919853084) (lf 31339772796967) (lf 31339772796967)) (node (lf 104576584825608357357961290) (lf 119855089664072) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 8389615707) (lf 891820489365307428) (lf 8389615707) (lf 8389615707))) (node (node (lf 14698373275) (lf 864791194952532022) (lf 14698373275) (lf 14698373275)) (node (lf 68723839311931) (lf 1116985074618269736) (lf 68723839311931) (lf 68723839311931)) (node (lf 16443580645) (lf 115461875032146) (lf 16443580645) (lf 16443580645)) (node (lf 3326229) (lf 115461338054716) (lf 3326229) (lf 3326229))) (node (node (lf 1026913085091496068) (lf 1080981571400237142) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 127007486173319) (lf 1116987273910353964) (lf 127007486173319) (lf 127007486173319)) (node (lf 68727060930667) (lf 846753701665669132) (lf 68727060930667) (lf 68727060930667)) (node (lf 3408207) (lf 846777890921480248) (lf 3408207) (lf 3408207)))) (node (node (node (lf 1384581) (lf 107214866432016) (lf 1044949469739286608) (lf 1384581)) (node (lf 11142328850567594852366) (lf 119855089664016) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 64327403610195) (lf 963870381587365942) (lf 64327403610195) (lf 64327403610195)) (node (lf 136905641205973) (lf 9003074038853966594068) (lf 136905641205973) (lf 136905641205973))) (node (node (lf 29139004465157) (lf 954870334929666092) (lf 29139004465157) (lf 29139004465157)) (node (lf 9076653868811560468630) (lf 954848891231698972) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 6241869909) (lf 1117009264142909524) (lf 6241869909) (lf 6241869909)) (node (lf 114852565098911132447113276) (lf 9003056033251550101540) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 121508719730843) (lf 981891933633462330) (lf 121508719730843) (lf 121508719730843)) (node (lf 68723570745373) (lf 783720897994670124) (lf 68723570745373) (lf 68723570745373)) (node (lf 7986798631) (lf 115455096979538) (lf 7986798631) (lf 7986798631)) (node (lf 3309863) (lf 120959567364166) (lf 3309863) (lf 3309863))) (node (node (lf 8486322024707295297670) (lf 85766739034128) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 120410416439435) (lf 1080959575597318190) (lf 120410416439435) (lf 120410416439435)) (node (lf 7584211023) (lf 9002902897670079692812) (lf 7584211023) (lf 7584211023)) (node (lf 3359067) (lf 936849883469054008) (lf 3359067) (lf 3359067)))) (node (node (node (lf 15944059559941) (lf 13087244304) (lf 15944059559941) (lf 15944059559941)) (node (lf 92487031301390908245950482) (lf 6715389547731715719196) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 121510330671253) (lf 1116994970222919738) (lf 121510330671253) (lf 121510330671253)) (node (lf 16712130743) (lf 114360215797796) (lf 16712130743) (lf 16712130743))) (node (node (lf 5838921751) (lf 954858784151855150) (lf 5838921751) (lf 5838921751)) (node (lf 136901614297257) (lf 783718698971414568) (lf 136901614297257) (lf 136901614297257)) (node (lf 778319) (lf 936830092729516052) (lf 778319) (lf 778319)) (node (lf 2023663) (lf 9002857875967457067046) (lf 2023663) (lf 2023663))) (node (node (lf 188431) (lf 1080971125838446656) (lf 188431) (lf 188431)) (node (lf 1564859) (lf 7084369473998944649260) (lf 1564859) (lf 1564859)) (node (lf 66527500509225) (lf 90169349013516) (lf 66527500509225) (lf 66527500509225)) (node (lf 3359031) (lf 127557442535506) (lf 3359031) (lf 3359031))) (node (node (lf 15637881001) (lf 954857684640038928) (lf 15637881001) (lf 15637881001)) (node (lf 1495245659191197708) (lf 864793387331960884) (lf 1495245659191197708) (lf 1495245659191197708)) (node (lf 62129856946281) (lf 91269397528596) (lf 62129856946281) (lf 62129856946281)) (node (lf 3285391) (lf 1062957276816310332) (lf 3285391) (lf 3285391)))))))
set_option maxRecDepth 524288 in
private def p29266 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x67c8545027874a409a86bc39b21ad0eb61d083aca1630e8485850ad870642b2136c38304d909ce1c182728373067c0dc41bb833e06ea10dc1a30435087e0d1821e843b068c10e43ab87420eaa8c1c3a1075d0ea61d083a887d70e941f543e5874a0f921f1c3a507c519ae0d2866a85b30e0416c42dd87020b7216fc38105bd114e1d38452866b0dfc19a432f86fe0cba196c37f065907760d081dc83b306840ec41df8342077a110c1a304410a260d28288851b0694146445b874e116a22ac3a708a9075e0d081d6878f0e8c1e342d787020b5a16dc38105b52c8e1bf8b2285230694148428b834a0a2a147c1a5051d088e0d1822287930e8c1e443c587460f121e0c3a307810f0e1d183c287cf0e941f343e9874a0fa222cc3a708b10e4e1be8392a0ff0e9483f516d860245b289cc1a3227146062a690fc837f067c0df50dd834a4372861c381218545fe01e9096a14b0684852477980821de28bec53f0cc545ee0b280cd01f11d363a681828e7b1fac39e80e8a2af14743314761904a1d82850c10722ad1e0e412878284ff428413f51798bde186a8bbc20b065945d60998168a2e7448c40b51718a8e0eba134c70504d2063a8b7c0a9014a009a04cc0130a2e02628b6c3810cfe041416d516b9c2a3d0c0a28da8a10304ec8405169a2d2117c2348e42a2d340ec2318e4488af0e9c22b51678242053a3a4c7a70e91459609686c3088613028b1c5690b3545862f585e90a59457e1c0810505ad208e4128822a2bb39348218461207d115e3228456a2b70e9c1d0848aa2b304c40458168a2af31648a591558d0a129a22bc0d708ad0cc61d285b90a59081e1bf833080c71694031850f040e1fdc3b3c7990ecd454e02183aea2a306140b6514f819a11628a6d1492297013c0ee51498ae215b4382514784160cba13fc19d04fd451611c8d7ea2870e9c0668456a2830e9c22b513f820a0b723d4c1a10ad207623b7c7a90edd44f604f826086670dfc199513b826605ba89cc5b900ee088289bc7090c9a1b6a138c38304e107060cf854d038144d613691338bee17cc29651318e361422897c71f072d44b66268c49222231426e8cdd11baa0fc46e4512b8df21bc435c5129820e1292823c3f3208d01960cd8065041106fe2a78043037d449e2a68662a24b030c01782b708c61c9c85d51238fd61cf2890c03b0381447e2a286628e7f1e6439f511d8a361474367511b8a2614543674c598ae6316288cc0e1029d445e1be871f07251cc640487310175445638f8394a22717841bd809f04bd444638586bf0b86138436e8609221f20bc4188802a21b17842e28608a2171c341c551098ec61d52883c62b08d20304074827f220b1ddc39b51038e3e1422880c6a70d5e1c1287fc065040d1dde4148776a1fb067c01f81bea1f743ec29d8539209543ee76585371d9943e606b845a858b0de416250f78a86026287ac2c918b140de03683e48e8720ec3b741bd90621d0a04cc19f0379025604a800d0131076e0d081daa04f01b41f34c59834231626e5d0371b96409a879c37d072d43c625f84c107ea43be0bd80b8a1db048c2614dcb87ea372a875c5e10c1543a62f081c504c1439e03683e8a1cb0de40e285e104c205fc16350e38d8604b418a50e186fe1b2c2f48704a1bf13dc28243ad80820eb286ec64501ae0a3286dc6350a5a19ec33350d98a6a06c286bc561008e0eea86ac5ef0c3d434e15982350365434601880908d77030c15b80e88d6f1aec37986b6a19f145c28883c4a19b065c01682370365432e18f818ea193056c04750c785661b5432c50c582c600e404850c38d12044416d50c180d2019c85fc113031d42f632186cd051d42ee29d82b7036542e63448111094903ae07590b78eb21cee3ff873a8e4f1d64393873b01d142d60c187e110621d32859c6a30d521c12858c03d075942be2f6861ea15b17bc13850ab8d3e1dfc41d881ea153150c0dd50a780d6023a851c3a5214542962b481f5059e015c0ee4623822a063a30ec61d0dea188a851c5b900ee0f9a063c0c9018e063a850c77710522042137c38304dd420e2fc84248f5f0694841475f8ebe1fac3d747a990762002391c7230f51427e0cf81be8ef30e843bc476390521d8a84ec3f11ea5426e083818ea1331fe440890988f9b1c9c3e647fb8aae0ee2392c7250ff542662c2850d0ca5425e2a0881a8f571c943d550958d2236ba849c54f2121206e1d083ac8ef3152c24183ae84d70e0c13547658ef2206c3b25091833e07022edc8090e61175e085810f004d04362ed85130bad04260868109004d423e0818101004d0e561be8394a11b04d426b508b813e02ea200c5cb010e100262cc05b03b92c8e1b18394871b0dd41c6466b81960a32332c66b0a2a199258dcb1b05e20b8c1778b2296372c6c62c82e516612c6e17382f3163542266c882371e15421e6bf8e89046239aa842c2371b5d420e065863b051941fe098813507d13f267e483f51fa13e667f782b31d4d06be0cb81ae9d1b3a347cc907f1d7a0a547d350818dee1bc410883329d1b3a341548293054a3a6a83dd07b05520a94745507f852e0ab4747507d9cee0a8478c4f999f323a3683e829d05663a3283ecead05323e8a83dce7505663cd27ccce9d1f320a847e2507980a6015c0c75077807a0eba83ac03901f141ce11782351cd5) (ReplayFast.packedGroup 6 0x1c7c8f6460d813605ec306520d807a0eaa2f9c26b04e217cc110520b82f647da904c7430e59481e36183dd0985481608482dca407028c206513fa37e1e8c3a38193010a44fa900c6cd09b5047e08f814ea3ff173c29651fd876647e633a80ff0931479608282daa363177c8d8512f962e44bc8f2839706e547c628a828ca3cb44bc38d8aad18a2479458b8337126a24c48f88c1d06da1c340c98a1f010a47e48fdc09f23ed47e65e785ef23e6062c0c3820b04da07448fc85cd0b9e14b436382690c7e0cd28fcc5ef04da07dc8bc51f7871a46d405c42878d8e04dc1438334a3e32c5c1cbc37d06060e5a897d1e518a22ab419b8c4d0e16170c89786f50e3e30741b9836d23ea2f3c105826f015a30d42ef91f0a3eb17848f851f3841609ba897d12f189947be04a8daca25f31442e1870b155a13b48f2833723de30748df91f10f3a1ba489751f1a37e46b430451c78b861c2c27681230d7e0f7436e91c7098547be58b91ed860643ca8f5c7df0e811d360de874ca3d31b748f3c749106d479650f91e3886e30a28f0c15123bf461c05c51dd825a130a8dcc04f03b543be8778150a27f44fc0a84b17962e1c6c62891b90a11475e2b481daa3ab151c1d451b9a3aa2c5c19b843d143e30d405091d7183a1c340ca91b8a3b746d41c651d7a3aa2c5c50f843d186a02848eb8aad0e360d9c1b18b7b181a172c04386c1016e1cbc3ff8505066e13740b3816509ee1b7c6d38d7508d230fa8ebc33709da064404280b50e5e176c0de87b90f4205440908c0d23ae2dec1b08c1d23b31c341c651d78b96100a8eac42722622c5a8e9c427220547462a481baa39f04d426c51cd8bbe102a8e5c573078d472609184e5225b1afc2614b17a25a1c1c6268b17066e1c7c6288c1d0b86287c0ca8439071a1e8440386070afa30a28e3c7991069471621c8a1ea387177c61a51c181ea05aa8cdd19b0c114696360883f0bc2081440087430f1a469412f51bb827e1b3426c460d862e080c13746078c1a1b9c303512d98522c5c62684350afa31442e1870b0c1a202c3dd88030ffe20343d291c1155a0cdc8e1810d227e1b7437491bb2259470e385833706ca3034360913f0db947066268c510b861c2c21a833709da1b743608c0d237e30741b08b7b0112100a8dfc193237b1c4c1c651bb89e63e3a8dcc38d236f02ec8dac7330f4546ce082811aa363028420551af900e182a8d6c7a5101946ae04485c7047946a601a9164a34f0f747a651a582f60c5a8d1c03123431d3c030519f84de17e461a519d8e6a1f9a8cdd145017546663de872ca32f17bc13751958bf209ba8c9c5e704c146461e78e791cf6463e01b918d80a201828c5c5410751462605d91450c15461e2ed8744a30b1afc260510fa21e1b72897c7ff0db91d9e1be912e8ea31d9c3a85177807e45962a1909ea2bb03c408d514d826a31223a7c04b009a063a004c0090e9d451e05c8609228b1cd440646198bda186289fc4dd0a0944f635f8808a26b028405d5125806a06e2886c0a504d5442e2f7826ca20f035c322828ea1ff00d484f50f18016005c07c50ed8ffe1b8286cc6db0a6e1b72863c4fb21e109a61c1826880c7066c03150a18342428285dc381227d42661c19134a08f06848a6419d833a441a421c533213121068b4915c907f1c2c886483d8a76431a41dc37f22ed20e627d916490630fd482343af874a0eba417c235228920ae1bd913c90530e0c8a3482586ea442a40ec197224920562d390fe901313ec87643978e360e5a3fdc39b0ff51fb601790ba8fd7065c86c47e5806201821c7c375071d097e1bd825e8413066c10447a7832a422a1dbc39b076d0eee1cd83ba858f0de416341cb8332072a130c37b04c10c4e1bb83128363065c0d841ad832e06b20d9c19703650a060ce828087170dd41c5438986ea0e221c3c375070d11261cf844887730e6c1dc4447873e111a261c4fb0985102e27f840a897f13ec25f472b8f4e1caa3d2c7a70f491e5e3d387968f131e9c3c447758f4e1dd23b6c7a70ed91cd63d3873483071fb40c147478fda1d1a3ddc7ed0f751f163f687c48f331fb43f247338fda1cca3aec7990eb900263f580088fd31fac3f4404990120122403c809100d1f0e40487c28ee320243b847d3904a1f4a3bec8250ef91f5e41287d68f6b20943da47ff906220ba3f0c8310fc11f4641887d08f7320c43dc478f90621e3a3b4c8310ed11fc641d87f08e5320ec39447df90761f7a3dec83b0f791e3641d878c8eff20ec3bf46778ffe19da407c7ff10291f763ff87dc8f171ffc3c547db90561f6a3a9c8290ea51c8641487208f9320a43e446ef907e1bba3fbc8430ddd1fd641e86ee8fe7210437747f190721bba33bc81d0ced18ce40786328a1f1fcc28747ef8fe2143a3a9c7ef0a1d1d463fb850e8e9f1fd428741838ea2060a3a5c74f03051cae3a981828e531d2c0c140498e560122004c72900111c863908008a1a7065c29b90d286230ddc188431586ee0c5218bc377062d130627d84c0892f13f424b449989fa1262204c4ff0811103627f840ca2e30e848b8514b8342452a83bc3a120ed454e1d091528663068c198514f874e453a87ac57321e944860cf912080cb169c0325037874a40da87cc64521f1439e1d290e6a19b14e486650cf80a2433a85ec1a52179438e1bb90e2a153)) (q (ReplayFast.packedGroup 6 0x1b0436e4f43804e45bc7a15291810a06440a8528f8a9642c2946c1070a0a1bcc253528b8bc210ec3055231814648c2944c6f30dfe186a943c13f0d9a135a942c7170d694a0e27b92818e2e141293fd1b5071d49f609086c1062949ee34382dea4f31c5c93bc43f0a1149d61b38394858f19d407f82c6a4e30c14938527389da3de23fac78f0fe949c638c90f29ef30d2c7bc526f9d1207a47c9526d8bae129a935cdab046e3a1a934cd9b046e39d2933ce831f1208dc6d352658ce21a6a931c12f02d140b66e888312059034606a80d1031d49862e385c3177d497e22584a0a0df170c837525d89ee140a92dc70d0d7e13841ff525986fe04cc0c74ccf82660cca530ca61199e33042198cac999f10c421d8cce94c32984526842f1489495e0e68272a4ab17e40568422a4a739dc6ce82291e0d467e07f919ea4a34874746524f8b5e087a926c2e3144d444e0ca91130e261d0c3cd838e8b3f06443858085187d16762ce85110b3d43be0c887330e8e43ba07bc0f101ee009a2e4c5c90171492e018808ea493112c252522fa45e04e4144524780da24c2922c2450219490e21f91c38bf2470a917d0dd245e0a2a920c71f0a0948fe2db8220a47b03d40b6523b8e3e437a91cc6bf0db948de81b814ea45f190c26b52258df242f416d50e384ee438a90ec0cb0511486e08884a6a42b45bc13851e9874e0e9426a51e384ee3c628e1c0ad04e1467e33a82c4a2bb017402f908f22ba009a8cac70b032217140419146a27748543e0512f8d821afc64450c7a3ce054281bc7470f293de609086c123d205427b3c039011d3d0e106826e9e7b1e643ca4c4d839a09b413586ff189931460e68271189b062c16e4c49889642e2499c3611265287e105811f815a465206ec0dd023d020650f91e3010130d61bf922e985300cc3a78026983b00dc1d54c0d8ade0f1a5e7c5130a46199a0ddc54d03752dee01a854921212c5e3cc84c2955b0e3441dc1510a1f1d1c3d14127814202e2040c0810a1e2dec41d8c1d024e3cf41aa8c50926b01ac498c0310125143e41d8a1f155a30740408127126a24c479e8c29011a314419f8c0d189a2f3c2878b1709e602b46248c35206e0f747b34c4d81023144386807b024e3cf491291c50e5e1ee461f8c4d0e36141c26e84f70cca3dec36a8402987f170c90e4c29983a02040938f3d126a24c4628870d067e3034099923722762f3c27b86651ef61b5489880811ef2049c62685e10c1220043a191130406094419985490d961742556caad10763074040812724363cf2499d12f072924be37d91f29077049c88a474b840618b6090862c8ddf04bc09880268cef041c253462d869619da2e4c5db0e950b063f087be82df15f48c44081943e48947a1808116f605bc38d843d186a021c05080b90e5e1ee4160850488031c341aa812a858313742798c4918a20f74200416f810231345bd8127222a3074628810d0b8e0d547a340819e8605bc38d843d0102023416085048b831c3419f91f68a1f04cc41d8b1702da032c8b742c1986a13cc27b8c49206e0eac8d3408182de10f461a8c290e363d0c50f8505024e445460e9225126a24c4499892f09ba13cc27b8c49187e314438682c1179e48dc606833f01010b0638685e7014213fc1ba8933125e137427984f7189230fc35f923307ba1efc3e387c30f721f8439a87750f4a1bbc1fe90c710560e3c160855f0c5a17042e484430a1d466e1ee914d8f7a102a0b7cf43143e049c88a8c1d189a48948cd816f18a21c4c9128127229a170c8e18b17181a0cfc8fb8f470142091c8cf51c3813602b48e19146a29b049c49a89311b3a48dc8a6416f943e48948cd8c4d024e445460e8f43126a24c403d9237181a314438981270b861b0419f83ff09ba13840b75237826620ec1058b1702d2032c128803f22dd48d63408704a4670f74918c5e7081548be3638207245b18fc382425f8bce097a915c03f212148a62c292278e4a1d5a58bc133162d48960938195222a30728cdcbcf23363142911cf5307e63d32910c5b70445466e6268127222a307438985e1143e027c2e1919aa43f1b2c199514d867e30320b7d14d02dd487604f85e1228d3d0e5568a1f1e86313421e8c35143e02840939115183a2ab404281910172176c3d08c5123b30d5c8ec4f43810a48747a184ed18a1487609391152436307289fd19901713d0e0939115183a1c4c0c891f71e8605ec280913ea4370d5c62852198e3a0e521ebc7b507ad471604f80b8a25f082c37886f50666061c8f94b17841647cc37d83328cef1b0418b45e38e36141a2adc5af0439143e33b850e824f287c8f18126888b1c341ff4127943e471438d81270a110ffe1c686dd076b1ffc3ce4127a38a1c6c09385048257065404391f6824f471421e8c3518522c5c60e8195225e0cdc499892f09ba13cc27b8c51189230fc3868081871a0f7435f80a10f461e743cc87c50f761ffc26184bf081610241ff90d90256049c22285e30ab60ed40408008962f2c5c1cb91c4a42f03cc0778026a427073416e818b2159471662691c5242548563eb8498a427287c8978c4d066e314438585c3242630740ca91bd0f461e743d087330ffe201c30486e90dba137427384e1187e312409a91c100f602f2909cc4d18a2170c897871f06ce2dec08680871b5a48460b38504a41f) (ReplayFast.packedGroup 6 0x4f6e0c393db04d54fc618d828ea7df09dc9d553ed8dea1bfc35c53eb8e12193434d53e9a14a063a9f3ced9052e3a52731c2a31cc54f9618183070b394f8e2fc843ea7c30b3c0ee53df8b862e92864c06921914f760b2850487af0f5c3e053db863e01cc2f953d9863e08822fdc411214617ea9ebc1f922494f560b38094a7a71bd437f86b0a7a3073499f53cf8ce61a7a763cec707e23b029e6c05126754f2e2e18afaa21b2e4c2e18b96971b19341788fc4970f2e1c1a8833917192e1e5c38345172d361e76083f51b0d17ee2fd910d07cd4f26067828ca78f0ccc667813b012d4f1657b85cb16b14f0e02883c483731ddc140403f807e06e29e0c12f01b146de21d91b6962f1c3458b41c98c620722866c02d21991c9e01687268b4f0e742d34f43a52e3d0a031c23100c54b0601792c0a54f49ac7c9459f8872167a8fac71323e946961a491a4a3f706548fd5047a54e411a0cec2a303394e862b193a0a73b034c9ce5305805a4c12957c02f255d09fe151827ea67b065c99e52e586f64b92919c0a32465481e0969206a1d30dec874531388e64c4a9dfc71d21e54cfe082933ea5a300f4968527d869649f28ecc19323b11fb60cb87eca1cb0bb433990e4a1ef00d487b53bd834a068c9ddc36b27730dcc0998334a76f13141f453b58be6086a9d9c03f2763059407c53af818e03e290dc68924354eb62b185650e094c5e0f18295262d4eae33982c4a75313cc2f153a780d6019c13750f783fa43da9d2c05907854e8e0c2816aa74316a429e852c9f7715ac1e24e5d80aa063a075c0c101d53896712829f056e3eca712ce5705423892729ce5d05420a7c7294e5d9c420adc7d84e299cba3eec15b8e289cbb0a8414f8e5ca35307f48d4539fa29241e40ee539d83124e6e916828ea73309dc15d51b7814246da9cbc5c50e1618229cac0a10866177c206539380ea13341f4539180d608829a2c71926892c5e27086bf2472496c41a8173162d07be0f7934ca71f091c049538d8f9211229c5c491257d1bae26086eb0e514e2617c811aa70f18e422d53858c76198a075c02f01d606c2957c2ab036107c60f88060a2134abc5fb427f818218ac13f92e2902b065c3f6910910294e0e06580f8a70315fc32b52f5855e4bd29bfc03100d602429bec4630cad4dee2768ce4a6f300bc074537783e6452a9bac5230a2a17629b9c16120e94dc6164828aa457151c85851f1819647c4915536f851a0cd22dfc5bf0b014db63a487f6a6d7193c66e51538a9e454a65cc49119714da62d7822088171f1420553678c764d96065828ea6c707e487f53618a9a00d484843b9808e15841dc535f83e24cfa97ec51125f90fae03b85b907d54d7631d828ea6b71ffc36c436986320da29acc0e922e6196212fc0a304bd4d5e2a392b4a6ab46bc1c747f58d861fd487153538e260e228d7d1af0f414d460668454a1f30e9c87c534f8a9243fa9a6c24b23a14d2e15b81b0a693092c2a4922aa68f16b41f1520b80a20f0a556c4ed087202140c8870b06ae482c55643ff8e1a1afc1ff5223a446367a317c62f0d820a029a2c30721e54d0e0d0819f0401472e02d91caa6831c5435c533f85fa0b72882c0c10c560a8c074910505014b6629992d8a67b08dc3f6478f8f1e0c5299dc5670789433607590cca6731a4425953378b5e09142ec53358b5a0f9a999c6530b861602998c5b907d1489e91381aea65f42e4146532d859207726c0c2b71b014cae164828c8e4f1c9c8665329820e128a993c5130a22103c1e2801507cd4c96108813b065907260628299050207240d95323898a453a990c1ff02354c7e388838b26221a6a98ec01d012507263bb8754838f06640e381c900114c6e0c98aaca63315143345317857e0bda98ac33f16d94c4e2a292c6a6231e94413530f8e220e3a2e0c1950b814c361298092a617005404952ad85c24ab2984c37f070248728a3c5c3228d4c1e007801d01214c1611b81aea607155c2c153018c72450297fc37f07061d4612d82510b5e088a2d3c5a70ea2019297ec51b0bb1345668a8d1aa5f7146c2e852f98a8a198429185d0a5ef151433052f58d260202979c5d125e3148c33152ef82ce094a976c5b900ee088a68acd1507020e0c95a8511009e077a975c1ef21f94ba628d83e6a5cf0dfc1c092cca5c714cc15192e28f9b1f343d652298a6a48a43f552e589fe028c0c152c181820a7c96052e38c564b62970c7230ff54b7e2b9805b03bd4b7600a80908a1f143c0a743b78aae0eda96dc051078d4b6634884690cad41de2a5847d20ed4b5e1bf838101ae191414852d58b5a1742969c54125694b4629e881a8eeb1dd43fb455b86fe0e0c2ad52cf81d245cc32b52cd8c760a2a890c549049a4482965c33d181d4b2603680908ccf14fc33352c78c7219a2962ca9f153a0cfc55752c38d220202960c0e9216e1faa95ec02f25794afe31880c508914af639381b0a57706cc95cc657101e1d6295bc14306d94aae955830aa56b00dc40d52b38a960ea2958c62b0cad4abe58782e918294ab60c6811aa5571bdc38086b0a55300d42a6909ea54f0e041c192a5809e075a951c5e10c114a8621e9130a53f0d44412529d86ee1b043f8529ba536304419f8c00a5370d141a88c72a5331c4c8fbc19523ed4a5e0d181a104d94a5638a85930c3548b6321922ca527))) (q (q (ReplayFast.packedGroup 6 0x135e0c284d6aa032f545ec833d152d53fe6d581e51b1d53f6a7b8f44a9f738242358f58a9f339fc7bb81e51dd553de73b81e51dcd15b625884af19a107662b681d8a9eb11c48a94dbf9b7e534aa79d08704564222736c231047239b2393c0c10e4d53c66df91bc9e1b15fc2be8cda9b7f46b4a6840479b7e3ad41148f0c8013011c00454ef8a763e5aa76c5350a7241220edc56d03b553ae2ac94e983ca48a2a73cf591ea211a470446598c521962a72c4af096226b234ec57b0d39538e2be91ae9e1f0cf478754e1a082412c22f903ca9bf14e40d854dd9ea246fe7aa83cf1e953c2e78591bea9b73a1c784822b1f25533e1f68f4ca0e73d3ca678f549e1741cc78582271d1146fe7838f47045639da8d7c713235e46fa787c1212635370e6e18f0f04523aea34ec7110d3a0e3aa6cc70329af034422a40978022007c04b54d58af2182aa69c713071d53463898608a99f0f347a554cd9e5a3e1c3498f8a8c0b1c4c30294cba35a46f2a64c0d709154dee105813306ca0cca672c4e326f53226644862d062e1b0c67254a18dea1bfca5050ed86a243b4a3254c78a8a4e12a62c77d2731128622684a0a9870a34294908ea98306140c58079211d52fe2d8841107c51e3e3c793aaa97b0ddc33982e704ee1fdc3c48797205b4eac6e8c179062920c66e8902d10620fec81854bb89e61412205c40b0f4543b627690ec8d3b4c4434e54b98346067c12854b794720d7450841cb808e072a63bc35118ed1d2e3c6874a8f1f1e3c3c0434386860d1456351cf89e6473aa5ac7710f0952ce1ae946299b313b427184e919b150be3848f78a0c31934384819505e24a7c98892649caf0ac472b4fe19fc21a447f14fdf9fbe50bc83054b18b521742a57cc1f05ce316a63bc34518ed52b6100940580ba077a926d24d280a28da926d24d05e20bac506524da49a020202bc10500ad4fce33982eb27e552ae326864f14a952a627b85e2a94f529c1a8835713b5529e4f2834f1441529600980210121528e8f38150a94319dc20a8508a93f004400f8090a5bb002c96e549d8c72449aa4dc5450ba150860679420a9330d9412b5497842201e2490c2b7124152562bc8dfaa9271c441c54fb39f660a6476c4fa59d663e94150900aa90318ec14653f38e224fca02bc057290152461ae8ca6a4db5144936548f86720d3c1a88abea91b095412d83650445522e0d1819f04a9318e1788c6299331c443898cc0991f323c64c84af095a3232644c12302423222a44c67117f12e361a88b8ca90f0d3c1a88ae8a90b064c1a7883b28c9520e54a835717a12a661a783511531520638186fb0dea51c2a3fc5b107cd51f631d9126a7b701a4033818e84cb1c0c132826727b550a638194292882432aa3dc0d306360a22a3cc0550789509633883b3284a1262a3bc5b3043d51d6039818ea8e71bfca398676993332542558c9c991f328464784b1193151ce2b593c2a8e345240ef440d88620284206546f851e0b7a188d037062151b62d89026a7f70e9c9fd546b8c9a192c55254638d7e13940919462a85316cc10e45f3802a02a42f948d7811250a246ac8d711aa14b2a34c1c5058d519e2b18598a33b17ac2f6919ca8cb064c1a7838aa8ab064c1ab882526225152a31c14f23cf479c89b4a81950229f419e8b6a95030d3c19c8a80a8c3198c746543b89d650eaa2fc5c320815176090834322310b660d081a505b1516e88390b8a8b316a42ea5457951e0d5c5de54558e12192c34d545386ba2a0a372c6e5173a2e8c2568b9a976b15e45da44a1a8a214b2087c4a50942043c1e25451874e0e8c250544f834a0e9c322852ca33b1bfca214bb585d64f3a5d5c2f115d51b9637284af09562eba372cbab09622ed2350c5790afe2bda226c44d225102d61ee8809233a02d234ec6a10dca1a726eec4af076602146ee544d86124d02a25c0851b9d1036257840ca893192c36d5409820e5022a23c0af031d5116327864d1691510e08393c3094d394e2538e5309415106037821ea87f331465b864f185550f690382c1858248ca206c0ff081950ee36d91e7029d50e632880809cbf194472f54378c9a192c58754358c9a192c5e4543389ce1944370440d876619d420654318c9a2c2aa17c69320bd50b6326864b16e550ae2bf83d8a82b1bd437f94149043208434d47f589f61fd2a14c3590e1219342e584ed02a6479c3705277810a2a1276fc017015d38960b28e249d33044416f449781fe125a3fac3790fe938a60e682009bf738a46fd8e991dbd38967128ed91bf20a8c74a4e9985460adc74c513b8dea49da206d13b0819509e0de81529ca7042c22c48218ffe20826fdce291bf537de7298df6a84b05fc20653dba7b6063aa11c55724515086069818ea1db43b43ce4fc99f9236caa0fc13f026e1162a0ec02d1ba9506e08882dca83328742188c32a15742ac16353f181a64fc2a0bc19306ae2092a0ac65f0d61504e3f0879ca823034422c540f8246431c91c540d85f207720aad3451521054e0a9817302a9502e01781aea8130ec42535407878a02a4135540594460b9c508540380ae0772a00cb2105c62c52769c117031d37de7698df705463a4a9ffc4f124814ff60368092a7f7113c01353f9827e0cd29fbc5cb19853b1e7638ecaa7eb016c0ed53e180ae4f829f9c38b26221a7a9b5c64d26d5) (ReplayFast.packedGroup 6 0x4e6c9b8828b003a09b416682210b6e1c1205ac71d23da17bc3b382d125a602d2168c513041e55aa05ac71d24ea17bc3b392a12ae24904abb837d016a42942b489e309f20b44a06818e85a315a485284c9099e128c382910105a2458c28a868a93c71d9c8529275126649041be84f1062e0834131818f02820324068848a862f15a41be826f2ad602a488d81dd06230b4438240b58bde440c95095830e3a49d488a89330ece55cc92084dd0c26109c1348337215a09b404d82032b02331c28a858d062213c418b80b51896303c5108c37155e048c90386c3a3d64a4205ac6c3016a286c50a8a0f240e3cf431646c395522a7455186bf19a502d60c8808518d6302460186bf01690c5e18b864d225e1b0c6648ad515ca334c55e46c394ba293451689e3240e3cf46444317957e332452f8a2f149e1b0c0918316957f2afc5738ad70d86334e0968317a40e3cf418b4cc98322021466482b723be054a664cd871b190c4692084dd062250e4664943f19a6020455784b12895334ea1c8cc90c9e2ba40708085023235e2664ca2129562992188c311142e52ac5294311862231046028aa518d70484316903725210c4617c828b062219346348c8515ba09dc0428d81246d0c4656f8c8718d6048413b83112521331e3b39539060e490488a871d24ea13e42f7826d2b02080c856818b12661d9cab992a12ae21374134833706fa166c9d68565098e129ca1f8cc7199204648b44cc995be335452a8cdf1bba3322663d43928d602045298c85198e334c56e923707660adc75f546b8c9a51ac61c8a171bba30b2a1fd43f2872308c3268cb4aa731c74499876724820df427883072a72166a95dc53b257548de0c88121246e18b2ab9d5732add4fa69f490acab0b005405281dd215950e63259438ab07428cabd83e6ab03090c04a4ce599ca2a42abfc12325213db67c78f6d07ea36a2abec6410c7a1c12abbc7670bde1c741be95752aee1ab48be557786fa1c742f795750ece45e42a2911f0cd21a94920870509e216acabb86ceaaf7029413741ef8bde07bc2a4933704d955e60528220a81b02a4a065573847e150cab55571a676159ca3c805b215955be0fd90a8aadb15a40ee556b84da09bc02981f50ad255ac17d81dcaad3059c86842698e3a09a48bc95690a8214fc7ac55698e3a47b438e826922f244543b385ef06fa0c1cab5859b248209b428d851d275a55a427883210d9d09a63b385ef0e3a0df4ab6826d04de014c0c3818b2ade55c413495750cc649c40ee851b2ae655de49985d8aaeb18dc31a870484d30bec16886630c6e09a2ab9c37d0a3a452433493ff223955c6ab792b51eb155b6ab6956f8a8a151c7ac556da66e4452ab5c1f522c555a63b3871d22f2462c7ac86ad0cc9559e0c8835f01060542ab2c54d0cd1558e0ca8355071955860ca84310175464e0519192aabf179c0e2882aaabb14f42ca555b8cf619e4296528b88761c4c3d39145251518262ef84330c11554e0ca9552aab30cdc88a5367820a19fc8b6830102364d9c9425557860242eaaaac67d0d61554e93f80baaaa30c24100554f8cfe4f4213cc2790589553621e85ed2a971c6c31055498cfa0c1caa3c1070cee046c019918caa8b1bb43055543803e0fa223bc4772305550633e84a6aa7f178404f816e9ca7144428a810f1ca6116400b83c49db73b6c7ddcfbb03d2079c7305517aa2e2cdaa9ec56f0e0954ee38f9274a88b5114a995539a23a4eb2a9bc1f9037d54a694d9528a84b12bca12413181e603bc1c1916f031e04c490b5535a52e009c8b7804f04e154ce0408b470ca22d6aa98c579162954be008801900c15066a0c952f142610bc50a552f887610cc6105419a832309aa96c19529e14e1e2469387090d31d61a2835118e954ae0ca838caa53325c19c8c80aa4f065438991b707191dbe2f082610ede535638794d48ee7179c918877304c11dd627f837b0bce1dd413054258bbe1c3c2bc860b100a202c3eb9424aa4b49fc05c5523805e06c485bd0b701c550963e29424a3b706548ed80b2aa4315e434f551faa3e2dbc5c783511749547ea8f8c1106aa30aaa8fc34d06b6325aa8ec4ab1369546e28e9478a9f753ec7a9551980c2012c0288422a98710cc94c4edb9e623b6c73a5315834a040408294c296d72dac98a8b7caa2f2d1c2bc8b44aa2b06441af8083281d544e02083aaaa2316d41f1478f8b56174a0b9c17502e61e3a6e8c79f0f361e0c3c68dd10589543e37d86f10c35516ea2d90c2aa1b1bc437c86b0aa17041416f550984be48c43b9c7c50ee5541e38b8508aa0b1c5431040ed806e0182073c0ed0002039aa79c53d0a3616ac88085968297051c0a58e069e1315f430342299b5608a478452038bce480a982c53926091136340844ca8371a24a0d53f58ae64fd239ec0c30e7905be21d816e987f10e461f4fbb9de6078c7434f03882a3eea76dc1e51dc9399e76d81e903ce399a76dcedb03c63c0a6e5cdcb1afb35f41fc83ed1b9108e62fc83a5047251fa844d4cd0d2a1a5c7ca4dc3845e370a843d08729e642241148daca063079477a4d9383d61d843cf49c7937e271c22189b2845f08bc6c94e6d8b620f8a6becdd507de40c211cc01f226508be11c822f046a35f26c9ce6d1b0a08ac6c94e6d846e39b2777ce831f0e079477755038a7a17520edc04f03b5)) (q (ReplayFast.packedGroup 6 0x1c3409184e526354ce605094c2a66f0d8488a53318e3a0e4a991c2a31d1508f604485cb04794c76288851d0cd101261a28048a59355f4a0852af843648260379474905720ac90480baa4ef19fc35c5261a86e2c62816d02d1bad3b0673f8ec11afd40e62bd81ea9d830fbc760502da0960fe481c4ee58b5a0fa22c8c58b0b2214b26cbc5270a3217626c6cd8d044e365a726c791291537460d382691f5e0a7c7264b1787ba2c5a673d2611776172c6734a358a3e145c2cb496d8a4214642cb47918a4e14642e847858a4a145c2e8477b8a220f1a39cc51b0a261652390d21b27ea506a319c3830e3617bc38245ff85e20d4432682ba8ab7164c38a82ff0d7112d63778168862b458430d4313881e4f3215cc5590b050666122855a830300cc9d78159217d05f68208e4b08c240f20bcc10507021c1416f8329273905ce17481c51dc9052e0a58d7502923672004c199001104a62a792b4824b02d421f404985ce09dc33986c10e1219346e8902d02e61dec40f882d104a4e6415c93eb0d321b6c36c802f032e119c29884dd03021e4493e8315062605ec0bc817d024a04a42d2822b275652f43c287890aaa17fc2bf81e501ca1cdc39c87db096a25b43a987210c661244024496da48225b22ffc02f035e1d6c89180e483031934360870904ee0b9c816882d0db21b6c26e8673103e1a646e88173104a1cb43c193ab02fe0604a5e85ff146948fe181811a946b49042818505084e1c6c05d8a34a46f1c7430d417385ce09dc0b9502d8efe1e34816520184ee49f407094c50f21172604f85c88fab1f843ea465d8cbe197429645f7870617dc38243a988fa0ea28ffc03301f104e609e8138984b00c461251eb86ce48628b4c5230cd1431e03883e694b7431c36d46bb8d76296a8a7c1f70b3944be1da94928d77109c28184f10d75446e1da838c8d7733d435d90938e2e199281bc2eb28a93cf609f86cd040d3a4618383929bef4c4434c4ddd8a96460c008852c949310e45244d818fb612d209cc139004d1f6639f87d89a633504232845f1a86131469f4d2d8ace4b6a691c6f30a11340eaa1852c99eb109c2844cf3810a4c6a52dc4270a121c6c27d8a5b086a10e45204a5b89f632ec21b8a5a8d9304fc90046c58d8a1b242964cf1844a1fb2677c07507d133562b286810a590ebe2388037075d31ae01e92c88d77347435d92b48fb3340c2348d648e7f11942358d008d7734e468e85410a8e1f6435d8d6d07a2359a35dc54f0a8231ac6898c1d0d76358c23883f71ad51aee22e83f7088e35ac3e7847f0e7e341c01786ba98d70f446358c1d1abe11c466a4c6b8a9e14bc01b862907a20eac22e8d11088e33bc3e787c908fe1d744088c6b1a0133be1e88cd587ee3592635c02f18d5334e38a95548ffb1c5caaa47d99a72144c68e8cd30fb21ff41fb83ed1a4634b4873806d007a13cc04847fd8a8e34d23eec7dd0ff91f6666a8c1d0a8e33d422e87d90f92111c677847107ee33ca3ecc45d09fa1f6499c8cf099ab151c1fc8d3499a734742a08d30999311d48a74cc788ea4c8a644c07500e242fa223c4fb09fa18a42234c6b856e4e043f54c4b80624b22612c06d004d302622f8d4098071f743d64b7788ba30721dbc4ff09fa0eda572c03703fe018256bc1e9255d2b560668026957f19f48944abd8e361862554c47f2a252976264845908aa1a0433b40438086424a3b9c0a30ee507c601a804f03e129361c0867f0e0928b62e691fe93c701dc99841f580b607d2347c58d0b0e14b21b8c00f26390b46008801f012502d638e91ed016909a64f182b70542387a0f7c08724ed02d62f7871d016a45e4310843d0ece4454134837d03de24cc122826d04de061c05481f5060e0be49cf81dd223a4ffc8ea837083eb15cc1e241ef8ece0be438e80b522f217bc31092fd087a1d9c88a81ef2aee09a42fe837d2b0a07d4856826d28f24cdc9b488090a5e14542a3836306321c143b381190ece0c1c920868b091e0b44a6e8eef14990b461688371a9ba50fa168c4dd08ba13c416894dd0d1e12d46fd8df70fba1a442ab87fd0b010b46a6e8ba516de19345d141f583ba4f84054818f04de0c7c9b440b58bde1d9c1be9115016a55cc881861324824f540fa908706e22024880871d23da0b42404c321247d0b461be87670bde4454ab991030c26490405a93d503ea421c1b8871d05a209a494b831704420c3418f832127d24eb4054859b0a2e15045168808949b2cfca188b408d1f02046158aa11426309434785cb2a2928b622e80f7145a00a48d04a2d9c12441478d49e39bea0a8c7484809a4ce50fc40489e3035239e24f1c081096231042e58f56901354cca2284b1161d1b0e2f790ad2af209b21b8c0a500e64fa218bc51b0a26166a0fac6c32482445405a85ef0ece1c741be837102be13cc9f480a503ea09b4404822083eb07d4131831690131c741be851b0a2616dc88091ed0b351b0e1be85ef0ece445405a924122064f54ab992a109ba184c2138269066e0d8c4f190ad04da026c8518321220229345168b7d13ee29f45b8942d09e22ddc35f83dd02461b0c4044a2d89ba19345498a2d1409293626e84270102280c5488a2da5a633224f1d11506fa1d9c85289e3063e098c0c749e38ad207d42f7940d04dd0b461688319063a09b413793ad03ea02a499642d1a45a) (ReplayFast.packedGroup 6 0x213c29485170042004c27b953b0cd21e1404985e50c5a26e44d985c5010e217a316c5e50f0a0e8431689d10ca2172c825462d8b8e0e841d394e08bcb1e141d083a711d6239446f85c329c1147e70e8e2a8013168c0044183816a483c9a28182873304646fd418391622204454888b0a52145c4568a350cc615ec3268f9481331c3c05084330bbe15ec8c44063825a25dc04c8933109e568c03180a1135625649a28183123e01244d34063813224cc42784dd00c6060e0c884dd0a5200949a2828f030609f44a68951122224f4384864d0d820d2c0428a5a84fb0be4082956b05b5060e01283a5074e0474091812112be24f426d82f9020a4892031d5a3030624cc00d851f074a0e9c15e837900c60474091812112be25a44ac84db268a1af437886fb122a25948f6839506ba1c24339913705ce19340ee8833105a09b441187f1048a1a642ef857722f2258a0c1c3a3074e13f427f9329133d018e49981910e564d1446985290a2e198c1bc872903061d043c3879500c625a448a835d2232053c4ad80db22b5018e031893913aa0b9c9f74063906e0de4ad1825d07321b041a5940f0c5a49f413b827d123e020438486732b4a43643fb85e500c51cae1bc893303221cac469c0fb01fe236c9a288d3124a257402489c091b756844e148d387460e9c2514099909e026404295a311b602844758191016a2394462c4330bbe451a04cc0b5013122fe1d283a712ae1b244c84099a41e213c0a180210026023c04c85170a4a174c04188bf1afe36b42e288c5035224e245fc8bf11a624b242fc3a11ba9213e38f80b52b4621ac28b80210a4a004c88a885f109e397c4248b2302ce17649494e5f9cbe21fa949c2212122421a72fc0130286213c88a833710ee14a401285170a4a171494985d310da215c07c866901c2397a42fd115066e1d9c17080b510ee1c7cad1886b24ea24cc424885f10ae21fc949886d0ca2480417c885aa52713c48e38872a42717149494977a48204b2469c083035235fa254c3dd125104b609685ef2b5504b6ad1897310c614a4012851700260e941d395ab025a2554364897b07ba12a46e48085010e225c469937b06ca04cc105958d0df20cb4136825125d6427c909828c8953568c4b995ab025a2554ac883a7074a1b244bd83dd00420e8400983a3012602448f984f726f6062c4ba86f9095225dc22190289b930e841d28dc8825b04b4ac895aa825b218cad1897307420e8c1d283a7130a04b40c8889723d225ec4b783dd2b5f407c1d9932912ed04b626e95a312e610b4050812d112e0214903d1df2b5904b626e83772b4625cc21680a109fe0e8c1d391e912f60f74903812d0fc61f9c39587c301f610244b784a3076625daad6c085281d50ee0708651287556ae43195a312e625fc219843f2b5547a627991e8ab570e847a755a99016569e39980b6ab4b0d2c94955a38bf20e8c1d280ad0849514633e9450ab430e8c1d39328a3d304d48f4559f87420e944185083815a420aacec30123653b2e62c91c297572bc45d58af89b0f361c765559b80624632a47c35715714b2e55c948f2595566638e82f921e53aee8e591c324153a6e007800d02be050271dce3b1d760adc80e4def9bde0acc7154def9d3637f414e8dee9d370a6c15a8e9aab2f00d48c655958a8a555a267c4cf0281564eabe8458ab231c6c282558fa5424f0aac6c36522e91d460b481330ea1562e2b7868925b50f5e1eb9202ab130be48af55878de642eaa4bc13b292d2c9659280491681561619f9292ab0744a496d55818e2e1ac4a5e86b8aaf315bc33e92da8fdf16dc190822284d309a43f755778b5216ac3825573a7b6511a97dc51125f555ae37990f2aaaf44cc29685af04dd55568e1947f2aa94bc628992f0aaab428c136554585e22c52aa1c10b266554e631c8458a9db53b476585311d9104c6098811aaa673fec71984692001548603a818eaa230d7463c54c586da095a7e9cfcb08be3f4aa61c23f27ad086e10f821b0b6e081aa5ec1f92551429e0b390a6a8eb0074057546b848a493a3d5c5230f5527ae4f682eb13d5515612d806b04a51cf6230873ca86f437478e54038e2e19f435c53338cfa129274cc5691d314a8e1768bf09d9b10e49514e99820a500a417c82f1d1208cc6d64dd18d123a623fccf23053e386a3f7cdd11d991eb636583348f57083c84c41ef83de27f2329c40f2749132e2da84cb07d116fe4f1811f07c90eee038841307c90e6e28e85150b29001e2659510800712442ab839b0d22117c3149333000e000c1dd87ad0e461eac40787f90fde16fc32952e9a64e103c40d800b001a4ba41e253338c52155c29b84910d2211243e587c90e4a20449994fa78a9619a270ec2a105660adc70e4e2b9c560a7c1588fa69c5738f414c8e2aa86319fcaab51b5a36a02daa16c671095e5482a08c35d0c9a1b823a5c4ed1ef2503c2de87410e96094aa07c12106960542748c4e5281d1c6638c8e90a2d3144c8b452c588fa199255cd2c5291e0d0c55c540d8a7a184c2e853eb8a3a14542cd53e9852e02029f0d22d05214f367468080a28f1c2c8a353b78a2a17429d6c43329e14e7e24693b709154b3e31480c3259d2b5623e854b230505de10386c70cd102f60198ad4816f02dc0bb80bca73b1c3c3cf87a11046201caa2869ea733119c2328e1aa703)))) (q (q (q (ReplayFast.packedGroup 6 0x1d041d083a70f86270c2408649124a13d44de87192b3a04b44a183510e551d063a0876513861c64096835112491d964e094e513191d064d689c30a52145c1d087411382198432590008e831c640968741138613748f489bd0d7e0f744cf84a910de26fc0ca85c308891d061d083a51fe91cc603195a104fa0e2a2ffc0f50bfd156e050873087170e2c2ad89b9095626622adc38b0ab612b4257898a8ab70e2c29485170ab626d43308765287220ca2adc49507160e941d3855b09f21c64364812d067e224a2adc49507420e941d391e911de1d0425488db0956110c2ad902891b71c64096835112451d068f488ef2a0e109c3c2874111b6568c47b886d1366240438c870b0b863b3409691450f4d23de3c283a1074e12ac475899291df26c4255899091d7170c3ca94e091b70e841d383dd133a2694221888b8b8640f23a0c3a1074a0e9c3a085c3138e40a23a0c3a3074a0e9c3a0438b89ee0e2a3a0d059092241321c5c8b1092a1d041c588ac8e831c6409683511115018e03188db095e1d044cc835d12351d063a088dbab4209f44e1886f11b618b604283a11b75018ead0827d074a018c4e0862d135a13c44e189bd11b623944cf83dd1b7a021443748e5ab4612a4482886f0b3e26fa46dc35d124918b60a1862d111f223c431462d88ba00941d080130c5a03e4719488f869e2492440c88112d120ce1d083a7207d1d961d083a308be1244812437587420e9c6e6845f1bad018e3a0827d06ea018c09687650e32243490c89cd0b3e21ea3b2c71913a91d0613e84948e570b8c419462d87420e9c2308ff88bcb40a4248901e8a1f0e8c1d283a71d9e124476a449587420e8c1d38ff909223fca203c50f2a550dd61ab834f12710c3e1ee913c84fb568418784070a52009428b827d0bca26b431689b50cd2236c1ba8495056e1d92394c6c912b518b6203827d29ca262a13ec5290a2e18b4346827d0bff198c8ad427d8c5a059413e88a1071712bc44c427d861e1204316838b04fa04642948025051a0e842ff86951f3517fe2948025051a3e8c3b282e7128509f601280db066e14a41d283a705f209f4147872b13861b244de9463032221ba1c5c0db066e137409682f10e22064c1c5879f0f461df43a385ff0f021d044e5462d8e52046431647818326048c0a7462d8e520b84294851722b6198c316916d0f020c1c0968741137a272c4a3919f0efe1e6ca0b84f711491e06394915b0c9214a428b86630c5a45b41708337060e04b4447883313861e048cf483389ba215c41988370f061e948cf941709ee2282447c4dd12a2215c41b84f70f4a505c447478189ba1e043bf87ff0f36215c27b88b103260e1a42bc6bf0e1a1b6a3a0c3a5074e1b2427a836c8c5b456c29485170cc600943164729861e14a40128729051a1cac4e0867f2b3a1204942472b8e820a04395885707420e8c7e382ab1c7d1cae1d083a709221cac76183a1074e0aac721474187420e9c3a088e5092240fa472c3a1074640923a0c3a107461d0442b82ad1f8d215e1d18e7a8e830e841d384910e560ab4761472b87420e9c7e54729861e0e8c1d387410e5612542408765055a1ca23b2c3a3074e3edc2488fb08e830c3c4e0916d12860e849a2812d05c63e6a395c3a3074e0dd424a82ab0e533e742488fa0892b0e8c1d38e9709223a4a1bac3a3074e389c2488e20861f1374187816506ea1252000c81100024e32375c6951f911256ad0892486eb0cdc2948025074a0e9c3b2888b051e1b244948375024613f406d83a107460e9c42b81910e56053c3a084950e52124c810437586ea0dec03188ee892b1f7c27e8491092a1baa3b2c3a107460e9c7d584911f510c3e3b28407061d237e041931a8ecb14a401285170502198c3b288dbab3a0a323b2c5290a2e0e841d3866328a224943b284911f551d961d083a31f51101e22e80250742004c1d3840727622102203c45d080d0c3e8ad8922850312042f240c587423d42032c0c5061e0a043b2806491a704cc19648cb82a606448ef48978de21412395c0a10e56247cad188ee91031b2427c48638e3204b242fd48f2595213e820902b07ea373a3fbd2810cc51f0e27b84848f2b14a428b87878cd24a0c331472b813e215a316c3010519179601280132761156e4c483dd23d22642283c67f0ab5101e29485170cd1072e37c86f10d69060e2b081ca825b26140c1889723d225ec20384a912e60f7409644078306225c20384f712fe1e142e189750a52145c1d083a70cd25382203c4072b2225fc3c285c32b3e01ec2138183112e47a44bd84e100c623dc1d2905b07ba25cc254897f10c61c2cad48ecc880f060c44b91e912f613841d183a50a0e178c37a897f0f0a10742e1905512e64194203905a8307218c1d383a503061e1425489730bca1b244aa806311ee028c2768191010a10b490345e592f613b403188f707ba44f43f187c3246610b44314183828600841d08013074a060c4bf85e50122372a2f2c06311ee12a44b980a309da050c0108013074a0e9c2138863012206440428dc907ba25ec364920712a912a61d183a50bda10f420e418380c623dc2cf8862825b25cc1d083a3074a0e9cad7896e80c7568c0968977109e018c05a81830bca247c49684330952202ca9d892d123e177c4659397127112a621980a10f8a473427984a88bcb) (ReplayFast.packedGroup 6 0x23f2429c19510a121264878649012e23d4295851911da198c33483510e2e4a0c4428193104a1e743ff882d120e20ce2788504905b139442b4825812e23d41a881a50342209417082e322be23c23fbc1a503460d944694097834a068404b958911e1025e9a280968fcf25b476d40979216025c47988ed0092243a3cac79104a504b63859212812f06940d1812d110a14ac28c88ed012e0cbc48786f106ba0e4c3ca81190f860c1c33147c3834a067c7158ebc8f2b23b432683071215025e0d281a3025a0d84463819f0346025c3c2cd97210d14a609f85288f030c1c33247658e22554a371c717250211cc35846e189ee05aa36fc6e10dc61b7a3a6c56903ee452a3a0c60f0c2a55d2398ce8308c23a02395c5590a6a07942c247299c264e6470a469d856e1fb401790b68d3719ec2ba467580261b1c365868e8c630a8495d414b829645aa316c5ed2a0917fe21e95068bcb0d2c60f4529834a068c36683348a4b064c0c88860817b004c0c580a7015602f408d45178a2e0d441a78ade8a2f31041ab8aa489531c4c9aa44978a7a174224ad1b729a50c16182859304010a061218808818b19d4140401380260312242d20323321e9a1d3c36307250e9638d8cf487471374ac843a18ce60bac34d438b85ea1a721bad04b20660fd46eb42818886125a096c36311a500861a59166802756840099281025a008213ec2e528d104b61d380130742121429485170fed00861c587648037177c9d6401380360dd425495a104fa00840098091028647a4419812d05022622096d5a104fa12ac1ba871b0952006c03d8021002602440a1816709ee47a428492191066223c4368427025a0f7405083b3032a44fc204438b87162654256898a871712bca8e437580360084009837509ee02421bac01b0042004c04895a104fa050c8f4883306ea12ac140874086eb1e14ad0827d136626e42e187c285030f742f2427d80360e841d394a502c613dc3ca884113590196318806480c705a4012c1850235006e00d806309ee009413e95a106ea22844e1812d06ae18b4437427d804a13dc0318517002656842ff88a11386427c84889c1047e541c938830911ca0db41c5843f0502164c35b402580c6145c00980252122092c13e438b8a520084009915b0236449c8d48185262a44ac19a402589e2009424a43758a2e004c38f83930606427a012c48f0716145c292827d0ba212a439892190fce04b41ab89aa8037006c01283a306ea12540a183a5074e26e427c834b0e510dd600d80630a2e14941ba43a38036123c03185170a4a0e2c1bac27d067b092c2ec40258036123c03180250716006c2568529067a21ec13e808525ee0dd219ec01b00c6009438c812d028612543a6833d074a0e9c44040258a5200941d083a727665594420401b80c656844d6898d0962270400d872b1141006e4c6801b0742004c1d183a523d21e044de84a9133e0f7480f83cf205e07f403047f38e1a554a3a6c33706ae218a301c3b32405143e12d825506c2088a249c7130c1509f61d083a3074e1f0c2f283f50e9a3732031c06304fa124c43684ab10cd018e13e84930e62143c03184dd07420e9427887850c06361a2f2c3a107460e941d385e48f870e841d183a7207a12448114603874a0e843c28d7d1b9613f413a886710ee10fc43f8873095e568c2e1870b02461afc43d8853283a45b41bd85e110b619d43f887f3100220b43cc8603107e48e4ad284c10a6a0722398c3a107460e94254886710d612ac1d9886d09e221cc1ee901e8a1f212443384f7095621b2249c27d091e0e841d184930a1e1cc41c58833066e1d0425784ab086e1f0ca83888f2b4612a444587850922221c27b89c71372170c811488f933a13dc44e488b891e0e2c19b8833087e568c44584f7110f22c445488870bc24442445c78507420e9c4dc888b13651d063a08899131212a447b89988e6309f41d083a3010a1cc43a6c4911b8d1cc61d083a71b99143e25d84f123d2223c28784ab13722674ad184a91202167c4d9450f810a1cc2249c27d09ba0e941d3850f09761b2427891e9111e02142498731917e262c4cc834b0e61124e0428191014213f41d183a709560ecc4ad89b91bb633b409095ad09261d32447c8990956227a287c27d091e018c294851707420e9c3f3838b10660f74287888f1126262c44c81650cd22102449c3a3074a12ac1d9889f02ca393c14f8922911f0e841d183a508ba1d041d9901e9067229427b88ee8fcf0e841d180850fce0f744c883b31b8d1f9e1d183a5074e37642488de084fb568413e47c3936a13dc4564741931613dc44c427d87420e941d3827d135a1d0445091e9137a1e04254899f07ba40a422f879520651e064e183a1074e26fc3c288ea8e8309f44d6898d09622704395c72b10de0214398c3a1074e0dd46dd8dcd050211846bc472b866e223a2ffc9c30e120cdc26e84f709e222844de86bf024621bc0c8808514b61934492427d84fa270c19b84dd09ee13c445089bd11ca048c4cf83dd227a1f9c3a4929110dd09f64e1827d09ee22844e085290a2e0e84492866306ba1934800427d89ee228403184dd0e3204b44e18275124a09f48b6894284fb1c341ab83a5074e09dc171895d282e1b243d1879d137a1d1c3ff86bf0f020a8c36d40638a52145c13e95a100c61cc445087410bfe)) (q (ReplayFast.packedGroup 6 0x4c84c48678026436a084c01302111dde009908e8baf004c2eb40278026009a296c0130a5918be1ab9417076a1b7a2dfd0a30b7e39b4abd427f802642cc2db865c84570674115819f03423b6c7458eef08d209fa0cec19d037109fe08c8dec8373067c0d08edb0372046431741b9833e068476d81191bfd06760cf81a11dde1d2c1158097034a06e40e2819d034a067c7438e7304fe3a2a0cec02f03ca3c7c0ce8f948373025c0d2819f0342068c7308ef31dc63b8477b802f0c56030497186910c62204410281b88e97036c11581a5033e23e46fd81e50e6f4c8c739422b833e06841158eda8c5f37b40f28e1684571464295866310ce19a422e82e10c92025c1809345023208ac0e287870e9508ae2e08337034a067c0d081a31dc23b8c7308ef31bfe03040178535053e03a448b89370e6e1cec38687770eb20e2431781b30f3a08ac9ad474b927e170419b836d061a1d2a318c62b0c6123e60d2819f034223e4734829f1df123e60d2819f03420adc73148f78cfa4d0247ac1890e0923ce3858c3e8bab1c342ea482d86ae20b2096c34902590c3e270830e91e31c34ac244938bc2124a42fc38510bd23be19b8dee91db0d5c9c042798e1e50b207ec0fd04f1223e050956084cb099444748eba77a1702473c53515ad23960ca94d2850301ac14046bb8d7633fa46dc6bb1a4d235635d8d3c918f1aec6ad48bf8d76343a458c6bb1ab922b635d8d4c91531aec6ab48a58d763562450c01304ba025c8b7489f8e1a43b244ec2e12111224ea509472911f16cca1445a78e222ed20cdc19b0b4d0d0e19c8342911b164ca2648678a561464356866290a317042958023033e00442f194a90f0e05948b884591082382476089211eb120de6c882271afd1fde21395068b831704112819f0346365c78547c38f460e1a3cac70d2a564764423474b929e1d2c44688370f4a47623a5c88d127620b429489448b8344540d281a3111e1704474874b10ce0d5c196813311051d2ea9785c10e960c2429585191192198c3e18f488e9754bc9a185770342170444780970a56069428c85270a42457c466884d11aa027c94588e30b26239c17583a50ec91706447952f033e146429381a304a617049a1874b112652e488a8795293e1fdc42847958a5606940cf851928c11d2ea97888f0b824d0c0cf81a304a652e49688f368b8314ac28c85c1126e1d2c457834f0f863d2418486628e9724dc3fb8967067222722e0d1150e961fdc2e0835110a11706a5c874b0f2a1fdc0cf81a304a616f403d85c1113b1f0c3c38f488f8706940cf907c8b83025c4898855013e06542e0925b084e4ea4493474b8e1a0b840cf94b900f6227c44e81930f86228449385290e96244a450c19f0346094c0d2907d0e1a16f4876489d913e0c24444852b0a32198c44e88aa913f0d441ab888891331c6c86f488faa5e4454468888f11320c2444f48998346067c1298899113f445448b89830a5614644c08663113b19347a448998a32149c9a188938b261742447d11511a244544c18893111e254a449d4b90fee527a447c345122d219e43388d09117027c443c1950165221609a923c8f2b067c0d1879491031e8c3e2923090ff23244738049119d21ee090943a90ef06940d09588898301ec2604873820e5502437c5d3210d21b6386956290d70284aa94867867e233a24ac1950929218e050876490b70bd42bd84a890a721a4042889a8f0f14ac28c878690a3245c49b833f1225212619b8527003e0f9c29580230a3200448c184590cd220c40b28841135e266c4db85df222120e68e784f3112d209636084e107ba47723eac7d5113622bc44a85c30037065400d47d5810a06443ea85df01424ce48a389828fab26a4556897088170cdc412840b010a06443ea89a913424e044b8482590d221f443891c7108d1f562ef80a1267202e44bc919b0e59102e44d88a3112a177c05083dd032a102c8de45d5867e54aa11cc7d51071025e0d181a1012e09ac94b809b0bba442c8e1852b033e146411c85d5293e1e44726908711c6220c42688e9010a064421c91468bab1bd428c801121be460c28286fb239e067c0d187910baa421c72688d9234e23822eac19f03464bbc16843a38a4e14642ea819f03460b448434097812e0b441d180971b2d0e8e04b88c7029f067c0d19086812f025c47a819f03460e8c4428193029e243c386835704a21f0c03d89070a521d2c47947c3833e068c12982510b7a01ec748414f8746053a260c5bd2915053e4878885012e23b41b6814f0a52241a1d1c4c107461fdc47987c3066e243c47688510d82025c47a870d032a20943ce87ff226e216c36d47c38fee23cc26088510026025c47a852b0a32149c29080112b2213dc2799183121e241c681833f11f210dc7fb8ff5087a0f7447d44c19092025c47a890f10a622140c9835711da20943d1879b0e8e1e340a789070a5223cc1b6927d10ce036c15187c2829f025c47a8193104a1e743ff87a30f321d1c3cf878310c60d5c0d0812309ca1afc4169137029e130448582a3088250c455f88f1233e240a433c09711ea0d5c0c98121029a01eca5c485390a623b4431c09711ea068417882e3121650c44784853921e2424476809711ea218c429929e90c7170c3fb88f30d82025c47a833f0e261e743ff86d90c9a216e328890b2506) (ReplayFast.packedGroup 6 0x109c03d85090de239344754231813206940cf81a1268a45b403e82310612554429285770a4e0afe15f8f23055a39ca293c097127e25249458940846302649a2807d034a45b43fb80dd812e027c2e083370a52071449f8949032a149c2f080dd222636fc94c8231119914a604b809f0b820cdc45c88bd032a149c2f080dd222636fc94c8231116501f60d2819f034201f2293c2ef05c622da292c1a5033e130e79a8e7505423c5a04cc4c30131130621e90ae81331e1c28c852b0cc617049a28098881726044b5857912f90e8e8e080f500490e361f48424829f139449d4099a93e39341b9407d9dc639841508ef6801301f4004842d086e261a047c19109da56b203ec869001210a44324009811e025c04c809f001201f42f085c1066e053c44a88af2a5a4a642de85c500f6522c441414f811e002404c814f012e027c2f085c1066e26a44c187132a5a4a64a9583f51101053e2938009003e0f9c2e0814f011e025c04c85e1066e0374888883912f10b0e04b85e10b820cdc49b89170b8654b20a7c08f0012026446785fd0745023e004807d0bfa007c2e085190a4e1c7c04783670ba60f9c16890df10722122047c5fd011e03eea4f8e4c811f17f40cf8519003e149c0d18011011e21bc441409980fa0024423887d0132170404b836706c62574426409990c21c2c04b85e110aa02643d088070b86534204cc5c1066e06940d0838905c20b8c8af885880fb025c00485e100fa0264434885d014621f438580fb012e215443b885904ee012493e88790f2649c43b890e9109503ee0908097014613fc2e08337034a06842928861071a1e8c3cd92e50e864a7407d82610cda0b0c16f885881bb025c04f85e10b820cdc06e4099812e00240a780990b3e26a204cc1910336483c9a288c30132274a182ce1b1c060a846f6419b8b3e025a0a7c0090286170419b87d481bb54b4260929880fb050c00485c10a5201f406e88e901ba21f40c880970a52020c8e2872d0f7a26a491989c881bb0024294809701ba167c38585c1066e025c438884d0d7e13942e2910f107d037600485290286170403ec3610815008e474887f119900260a780231346273c43a88a7001201f44b080850322025c04f807f81721cbc0de84ed281d01f60c885c1012e14a41b089c511c6048c27280832ace461c8e240099256273c43a88a70322025c2f384ff108a170419b837b06da25f4294870d0f2a27148fd87a30f361e7435f84e500fa01fc3a387990f8a1d0c3ff87f10db61b7406e90d92392480c8c9855f0c4e0022011c14f033e0684011891d10aa17540cd83052a5d066e04b85e709fe22240c889370b820cdc1bd837306da245c112830d0a521c348ec89270f461e6c3ce86bf09ca0ffc3cc87c50e861fc43ff86db0a6e4724901825f0aba189c0cd45d590aa025c2f384ff1112064449b85c1066e0dec04087090baa0dcc1b68917044a0c3429491d9124e1e8c3cd879d0d7e13941ff87990f8a1d0c3f887ff0db614dc8e4920304be1574337819a8bab0e5ca9740238046130e28c852b0cc654bc2c9819f03425544a974023834a067c28c80110046206c13440238e36008c00c8521002203e4a4f83c50a0a137427884750baa4ca404b809f003214841e280db003e097405785c1066e130c44d88531195130e2e08337012e178c919943d0f7e06f43f087ff098655fc45744c387ba170419b81a503461afc18784c3226e224408e88ab06fe0cd431181ca8bc706940cf898f114626ec04283b31b6236241508dde8bab025c423886910fa21c4160c2c1061d053e2e085190022053c3c385d50e36178c42a881b27ba06940cf82688bc717043c38367034a067c28c852703420044412891710a2522ca9785e3281a206c100811904d1178e2e081a5033e38942f148518e3648442e048258e36170441292110a4e007c1f3948b11a24ea442848d18032146429385210022503440d83c529ba265a412c0970b820cdc386952b0f461ccc3d345d58a4e007c2e0814f06ce0f9c1b28875134625844e7897d0baa1e8c3cc8839104a27123c2c2ad0101053e0cf81a305a21e14293801f07ce053c42688cf91b2234447480970b820cdc38691fb2a561e8c3ce87c50ffe48cc91888e107ea0fcc29488f1119d053e168851900221c7c6cb8787029e23a446488dd2476460a46ec37521be194446e495da34a21724adc53f0cd1256602c8e5c92af1394a8a46d9810a43ba1dac70b0c9a0bc436c83b526a5255617881950951254e04191f692a31bbc0b5494f80ee16e410f412b81420654043812b07ba02e4373914d0e5925361478e8c928f3af41518e8e928b02ac013494385d6524a43dc6c110f5221627a8884927b023404585d69277048c8c29413282d24e6035938e925b163433a86c502810c8e191836c8ad71bfc37a86b2847311d48a141318ad654f2062c2390189004e00981309253004caab492580265652491c01324291eae00987aa8b23004c2c8465d80261972490c0131bb9247e0098c248d8b004c362491b8026335218ac013062904e60098138896b004c25a4915802654d2377c0130ddd2446009955a921f004c902468f80261a3a486c0131459242e00994c09213004c9d0490780263d0a482c013242d03de00980f69207004c8994901802630a247ec01322b923ee009916091f3))) (q (q (ReplayFast.packedGroup 6 0x37444d9c1f5243519be337808105ea4a8a1a3c347157126c64d88f408acb1594345434786a60d7c1a38c78936326c464b834918e526c61aa833b190126be70382b71e9126b61a6835906b62b1a41bd253106e08cc1168e6a935720bc73b8d9d046e3d1a4d4c5cb162d269e1e88f54934b31fc5f08cbd287a32b24d1c53929dd268634382da933f1a1c8f245f78316046a140c5650ad217dc140910a933b062c852827093371c54353885d06d5266603993d885bf1a1c16f499789361c124cac5bb0a59264e03982209323252c4c282cd06691b1e8b1927a88a70cd43638452931f14fcaba8662931b01b4212498baaea55f424549898dfe1bd435a49878ace45524c2c37f0e0a2526870894893071c040c684a693031b1c19a497b8df225ea4bfd0cb255d25f648886b08a0f0804027820126821c04283497b8b761a1a4bcc0cf10c925de36693f892eb55dc36749738a9a1ada0efc67b03bd25c62a287410cd125be2a292f10ba525b6aba911e92d755f48a04969992e30443268c9492cf25641e34965a0f2075a4b1c673206d2586343870492bf014c0ee48d9802a23624aed14903b9252e2d589498d8e14b246cc00b11b1251e91a86850a5925062918220927f3afc1e78ec88d97295450b8a53144a012451544538d9614b2143c287066a1b34229493b81a2450246ec13107891a1e34386830a590e0e12e80970706085c18f88dc926f16d4382492d8d4a1aac382492ba1ba4ca2493c031127124762d7852c8feb177c3fa49198e0a0cd4916868a893f314c1738c9480b3016424f491780de02ba475c8eb122e406c34a9010922f1a4c34b90128e071bdc381861a922b3ff41e78ff29227022404389de9207020c56048f1a7da4a52475cfc51f861a447df48e9aaee1762471d0a31b9523860e18d15245a0b54abb852c91bb1ddc0c748d9802e2452468c18702d9232646888c9158123461aa835315a5233e0ae818e919b3f1415b8e2c90d321a480548cb83e646e2464c35f192d230e08b93da91830adc6e2409980de026245ec2af1d7922ee38a93ed0c41141e2c987152256141ca3848b9a7b6024a45bd3410d6e151448848b38a8a1762457c6ef031d22ae06580268ff3048c35f8a5a8e6f1fe439b48a79b4e0f3c6d048a385560abc745489b8eee046a44ace8b210a3e5a448c2eb010122264fd89f905d6280a440c6f30dfe187a43fc141031d21f606190cc90f3095418f825a8ff30adc3fc48778a7600bc9a54875a4d23cca2ebc5d7094512ce60184b2821f19f408748718cba178a437c2eb18bd2096339882486370acc15b82a11c6a0c6c7114869856e38da432d22d0519218685d94310aca166a00cc017003200542c3892c89a7134c47a44d98d8a136242ec37f0cea1c1242cd107237643e242ac2b10566386a429cd831d4e051c6f848518276213609b802690971ad433c828c909317b4a33449f893e30323e6c03902264f6c3e6809102ae1d3a423c53d25a921166cf8f4f07de3d3241fcf4f1073533c7ab4825838a0bb485547f1870204140c747e7a7720cba3f0c3090e2e19fca1881f70d71147e28f89471be51f5618c91068f9b00249ed8039120a02423dfc4f124921bcc28247958936131c264870512b23c0a336c4eb0cd91e4e083811a8f0f2284139477381ae19149954477806e152c23b416f8142177c0b7436382660d8c0b447718ee24f7c5d047718b8e4fda3a5c13f0666081c851944f0d9119be58d8b0501020bac584466d8e125122313d3a30235178e48886b48bab25641e24597809e07dc8eb455f838a1dca001c3cf0a66000a2aec51d0a2a1662295c7570e4a4c0a293c5150b2d149600683e48817305c1d98c12873311f495942bf8a8a0afa161c3cf09220b0c3e692be85a30e5418542c38922435a15fc5af048a174a118c02f29d108ae018930b00c106e600a8060833f002c985419d8cf619e437f890d2529066e09184fb014242d418740dd9206248a04cc0731da5007e05380ab01ed004629f86ad2709002600f8937003e215400f8009086e2462004c0110a32206c7a78009084e026421e801f01ba24aa07dc0850e1a47ea06ec01f012e03740cd80fb033a23248d28912833b17041b182c281f7007c44440dd803e03ec2e083670585026600f885480fb0fec7ab401f803e4a8400440238cfa1ad200fc099003e21d4011887900fa0374425896d05a1037603e801f10ea008c43c8099034a067c06e8119292a219206ec1ff00fb007c01185190a4201f42ca934280fb067c0d087e71095008e00f8099012e06948b6885900fa008c0e285250612212a00fc1a5034208c400f80dd1296457c17e88c112da1d2c0dc40dd81ba08c404c85c1066e025c0d281a1057e457c17082fd12da067445c88bd032a0e1c2f087a11176201c21d94d4833b06940ce822b0232193c3fc42d1834a067c2bd8398857f037404c82310816149a06ed20f2a5d008e03e81a5033e0afa00fc0dd057a08c404c801f0a56021c04280231c9a220a011c5c106ce0d8c011401f8b82007c00882d106ce024206ec099057a025c03e81c501b914ae0d2819f0a5335fc6cc82a11b5d149e1858b1b0a49037604c807d081622ec06e843b1179102e11885210a32165404b809f0132170419b825d034a067ca5682e1023237ec2058195070e1e8c39980bb0166) (ReplayFast.packedGroup 6 0x2b4139465ba43e14b232ac5b30b6e42ca285c65b0a1619527d5c5c50e16255a751c7a1100e3a72150cfe305423a8a7d4c6a92aea256a7d1c5791f0d3a762e28606852f0a5c73948cd919a3a727d0c2ad1ced3e76a10828e9f3741ec7924c638b8e4f12268c4d10911145e28b8c6318293d4e7a98c9706ba2b027adce451d8a0a7c7d64f178d5655d478b4f5386a20d3c5694f0f9e1e0f1a7a5d29b2a5230aa759cc8d196e0d5c5644e578566395a434c8691d6529262158a48841f083c3434f43aaee125a4e0d497004d08be11789c084631a441184f178d9e24b2477d00108be3fe228fc8ef0a3d36ee4ba816887df3fd47fb83ef1b753c3e88e81309dfb06140b44efb82be063a77ccf77079e3d6a74ac48d1d2a122a778c13909b53b860ad818e9dab228c767c89d010125ee37f897a9cd714448ab42a39c0e3d241518f18964b39ac6f645758bd615d258ecb1d164a2cfa49fc93f1d893b3638b92769d9319fc35846b38e021bdc3594ec195e62e8c2bd8ba09af335e472583f51c81397e12a8e5f04b53afeabb949a9d7b148c1f144d389a64b22736ce0b1cda3d92753d4810c76271606980cf138a0a2a451c8a31cea381415b8f349d2f020474b8b0b0af6309a74bc57f2a613a56264845a9d1b0ac4746487f86fa0d8443f407d9b3e01f47a94e93a1463892747d087063226aa746c29f1e3138967128f4c9d0718ec33449a7934e3d424b9c03522ca25cc87f4e719cea381414f8f16926f16c449b4dfb844a37ea22ac4c508a939be978949a9147228c6f682ad1c3539b615b8e7a9cd70ad47454e69853a0acc74a472b8e5614d49134e339c663a1a732d1692935398e0f28ef692bb29344ae4e5f84160db272ec6311dc5269e4d38f4e935f26bc73b4e4f86be0d4c60f4e4d81965322721cd3d051d38de2db85b3125938d615b92c29c67385c15b8f94944b0e0433f95768e6f1aac51243058e6e0c126cdcd9b07f23cca718c599092d11163748444945728ac5c74e2d8e2e1ac22e8d5770ba125861c089609c4b38947ab4e2ba2822102713c4f921f2122a712c3f51b3d079e0f38f549c47047c89c908283cf079c77445998a36144c2cc4e21a0623a2270ec9e31e7a4bb26fdc94f210d149e28e85268e631cc46f64defa7321ca42348f909bc33bc47c681e51d0937666ec8f54913b2274a668f310d223cd26efc6f3072937766cf802b1c11376e37c86fb0ae9376677481e51cf10b6634382d89baf148c9db4a81891a122c278845a944b1a94abb865c90bb1c5442e495386a6254a095c42d025521ee082946e868b0d1443d4929801224a2492c00912490d2e328834a896b170425a4227844e2a024d6c9ad1449089e1a682269b9f090c8534979831a25e21d0c711074137361cb954892474a5c49147ab8a261eaa11ec35f04793726217942491f3002447c4bb58c862ed26e3c4332361370e26284710a260fa400e851508b1101e0c8840688c7118c9674177826605da1a5c34b2401237e1a988de9b7b1c24a084a5d81aa29722d4c5a929e508c62ac82309b63430c0ea944e9b5b0ac41598e309b4328d45ca4d979cf23d5c11b8d9e9b2b456444d4d8d9c1239e414f8f1a91f7002447d4d8b80de01cc85f4d898916123427a845a9afb003c8d04d5d9eb239e415b8e08837300340dc4d5b8b8224140b449a19342068416b46c78d8e166a6acc2551a7a088a6abd491158935366cf8f4f07f23d5a69ec2550632096a631cc9f06ba2b0a487c645283e441a26cd335268e007485e423989b608e426c42d985b2243a24fc49f05c6318a693cc1324622f0a687d57d0949340e2a592b499ff06749a04cf58e2a1ad2676ca6f16820d5c5954cd5803a04ec9b74cbd8e2a1aca640cac505da2ac263fcee703ce3d12559caa115662b4262fc7090c9a1a62381c70322fe346a2f2c5e517fd0d0e1a19510861f307c1878c18932b148c2db85650e0923ee47d8994957709148bc4ab395762b4c0248ab2987f01cc11140d1890e03449c34c29954230441ab8c2a984b2e3c5d182f116dd30365d18b8f05d62e0257dc35115f526ce4d9941a972f2dec1004947928e1c12516cb7d145a2db25b5cb8716d51cde06d8736944b2894a298b96980717bc0ec4bbf85e6296c5ca4bb5863a0a2a5c1d21b06150f2e7a783cb1ea12c6e03a83e482e72e0c5c8817316c12b5e6f681e51bfd2b1e18e939a92eb04d44ba47758ce6028e38480a3038a1b043ba4a6b838a2da252dc2ef05ea020251aca9106ae2efa516c35714f925d60c488f5026625d2515cba506ae2a12512c351069e2a4a197c32f1d3a39940f38eb8865f0cbc0f481e31df927ee388838893f31fc49f8915e93ab146c291868b21c1274e5d28b8f150a23b45cf44d58cba4aca197cefb03ca3f0a119c13909a904260c28079021108b64d68a9f06aa2aba113c33b06a62a7209bc333026e2194197413d827a04ec3674047808e08b46ca82271b1508b611682331cdd27460518774939f0a349dd49cd9082308a4e5c7111e1d076e2f781da939353fc6bf49c7922221724e2c37f031d19be58d866e87970f2c7a549c394ee29ac1758a6c9383370c6c6822d046639c2063c777004e031c08d49bf9d120fc473e49b9937236ea4decb0b16560b8c58e49bb8a96206a4dcc3f51fe926de1c081110d12063c1958704936b)) (q (ReplayFast.packedGroup 6 0x37be1458381059a55da20fc421083e17d41e34729809e03b2235cdef0e523e2c2358f849bf302146d541d998b2420c0ec4dbfa6ae006a6becdff056e3982118ce0f1ef639fc7bb8eeb056e08c2530d0951b55075e13181d6839f073c4834a4b9e8a1a447a4444f819a175a00dc01b03fe38c200dc44f06fa416400d844f05f2292c1b0934f060e04645304affa8f635f41444a619bae0a2c7884a4ba22a113a48ad0330615113e2278d1b20b123d61c092aa90d324547fd444f8036113c5258245269e04642de82e125f623d443494dd1aba36fa525c01b03724d3c08c844f05c24bec6eb88f51496537484f8a6104a200c40488d1b00c2468400b8133051d298610182470b5e088c57f958d185253f2525d1c310d210fc10590731e963cda47ac119009e452c99683011e2121a68e188688037006c2a2830925e5006e18182fd003607e42de82e102320c2478888f51aba37e200dc1f300360914136902d03e6006c12293e304d9006e0f991c30036091c434d13b04d9006e0f981f9089e09441058a4b214e21a437a927527a6006a434c1192149006e0f991c303f216f48398f4b0036375c4348ffd14c1429e0f991c306060d0c85183ee949707cc9214429886a10a421b8a4aa14b09b413882471aad427e28f89519ea22544774431d859a0c743825089928a108a832c37f051140b637a85089e233c447a84f0380a23c0a227c44f2a0e0144816911f1cd6199422683c6a05b40b42a49362a05b113c4d381191e9e35747d94f11860a3d5404086911eb137e6a738f1092a33d547ac8e7904623822227c44f060e55e418481b9231a4d3c018895095730db41bf908892a3002438b86b120ca4bfc55c444f8232014497d8dd7087e0f1c88f8417089e46349a7800f12a20c1487a828d1bf2427c79b49519d2e3d52227c43f081e105c08b8119001201440fc805f0606113c68d84b5a1364f6c37790d0889f002422784b506da254468d8efa909b50fc7ac44b586fe525c426909a889f002412884b529ce4294245844f004e346c039902ca14b145c79b509f8702374408893f1031d4266659857b1969424647c92dea11f19cca445089831e0c8c38248f9823e23e40fa8511280d421639c849684d72284135507d94ee02144f94ffd9ff640043488ffca0f743c49d7947501f1265eabe8996a0cb375c55c8e65223e0dfc941836c9b7f3ecc6df505b8e2e25f282cc7911571174628085d0a0ab30ac2768aa0a09b54cc28f8c2291df23bc7fd504b823e278c8414aff96562cf44f7911315fd0a6e14d8e8d1ce52ae66eb92fb15723992820cdff028a363a81fcbc906722f52819c6871f490b3e83c82cf288d23e608f81f511f2546c1354df99c120ad47ac4d57830e05a247ad4c721ba122a2e4c8a104dd0ca689487010b910b2e16582cd065223d40c74ab98e6e447a42fcc9319860d5c56745e5a90e355a00dcc211426304400d8c268687179455c885f068507669fa81d703b2014c21245e590be179455c4945814e2512434c86926ca37e27d2d50b06152b2e56884ad15953d4e9c98f529b7f2f146138a131b7e30426fccdf91f4905660ac818e9f67309c21c8a129e23285c61e84392081265e66484c7132e3eca032d03f20663ebc0328f10a083285c60a8bc9187a36fe0ca8dbea07b48743358643199d0ca60c783291f3940de5238439198540c600b932c9f6755f48a14ae789d2139c53c44df89ce13a426f8ae698eb31d464f8339190d1d7e3af94d29db32afc85c830a8b93041c25286f30b9136fe2f08dbe9cd315ec87545c98df21bfc4a3437b86f61722489c1911225395e04280b68ebf46b430341838ebe060a6fcce691f6533be37c86ff0e02251a5dfc5ad19dd27164e2828c90d321a472b8ed9056a37e25d5cbbf1755136e36284da97ef51149308080956b2ad45fb82f105c631a2817cb9b191a28f465b8f9f19513206a578ca6956b2fdc62a82e71939270e4e18c8105ea0ba455a4fc59f8a2bca650c8eb27992fde0408c1505d62fda636cc6d05c632824acc959031e17540538026a05b25640c7806f004d40ae34390baa05350fc816502586fe25ac3645023802e0f1a24fc49f01022fcc1758c108cb730d432d4fd1a88225fa7b3d3db1ecd3f3e065939a9457065492d4913810a50ba464c8c9145507be48981ee9f9b24dc03c4fc38e2247ea7d6c67b1f593d4e209818e95f73f345758afb15e1240e4818a30864f0c9c7e1498d80ce26324eed4a7296e2772614cf53185127b64f689d706ae27d2084c18b021101c6038818e9f9b3f34599834d16313f361ad8355161136ce9ed80909a1f3f447e783fb1b65261e7e98fcc9237261c296891b1a1d408603682150b75407e2f789229f433e845958b0b05e22cfa805c54707593fe655485049fef15f45dd4ff5a7962bda7f9c6950f090ea62a583a924813f8e212843e9f97022404389e09f8f27bc5958b3500362cf27e2c9ef010629ba7e1c5b70d9d3efe3099130878307d41e04f9f81421002150c2a11f3d2cb67cd8080963f2c7c59682e3161d016602c842484ff068c13f49eb93d627ca4b3c56712cd3e8652d8c9505e630425dfca5b177e2db27cdd07b1f363e847a4427f84fe3ea2198c67906613ede34382dc8783506c1e093a50ade0b727d8c089010e275a139c5f904e53eb633e83c684e7) (ReplayFast.packedGroup 6 0x2a2c33883b30c061f043e387d70e6a12640ba91348f8b1dbc8ce8a8e8edf275426a8a91150a177437f94d510161f144ec876f1b92267c9ca49d5950a17e454385ed086a2a3a2fcc43113b1135626a9507087e541c940809509aa1bfc20885f91c5a04341cc8e248bf317e453d89d909aa2a3c54285772516275226aca85110617ac2f486ff2a0e184471684d52b1e53724ead3451505267ea048a8a932b21cc545486f887227623b7ca870bf229ec04f85f914f617b454785dd0dfe52845428a8b29aa1dbc40281c3104609e417090bb14fe0b9c53e474b85e229f2381c71915211c063268a7c8dd7006c08645a596ba29ac57542098b4a08222d4c5a92a051b96a65849284230954a2a821106d9191e38686dc8c4b110c55f8b1089b73c0c91b41fba17212946d892de831b07fc0fd85932262462c38d85050c260e5c004858f0b1207f426d86250a5a06340b2811303ee017c9c182d71a3627544ca825506dd06362c780090b1214b42c9811b030a062c0c68101009a041402f80270d1626547e64625a26207ec38d85050c221894abe818d2642017c8bd462589b6164c898918b03fa07ec38d85050c22184c1cb92a10b1e189438086fd031a4c8402f88ab02ca4e0c32346258a461894647800903c255d4916899f0dd61b947e9849f010212ac63646e5a1f631a476e86e504aa428c7e48d8706ea0b8c95c81ac8dd7323c3818fbd05e221d4372825521461baa381c4ad1fa612c443744db8b2644c48c581fd03f61c6c28286110012163c2c484db0a5a1c0c68d95752afa48b4420874b060a3ef23a5c26901011c0e38d850502ce4c1c9b944db82ce4c1c9b993070a464504004811b030a312c26d84f883f7164c898918b0c261c6c004858f0b121d2c29681fb03fa2e1c824806b1aee346c08d8105132907ee2c780090b121d2c29685932262184c38d81fb05fa2e1c824870313291d2e0ff874aa093094c78586e48e9700242c9871b0b1244c4309858f2092148c8c585050c224a841cb81fd0e962e1c0b182a71a360204abe88411f7b308c2578c38970f096c4d586e48e9713e43a586c5068625845c38fbd01021a5480050498b261992819c02d035d3fd6522808315a13ac6007801700c1387602580ae9b5b262c54043bd877a129a6c2cacd15a535de8628504994b10946d68e1c98c7172c6524baf98c63fd2188d1c30bf20c42566c4ed09c22b3256ccbad0af22eba460cd7711823612562c4e119b22b623bdc77b10350c6e758831b201105b60b68ca706be2b127fdc54700353fde4768bb6994b171c6524b959dfa4abc77e925896cf2d9c5ca8bbb1522339c8fa4ff380063a027f0d457172514de79f8f411e8e3ce47a280031e910c9e91683270e0914c629b85311f293ebe24d856f0c7a1a2a786c9050235199e61e85c31881149e29386669ba330ac2e18c2695eb12c44b148f586fa52f447a417382e62bd211cc23909f129769468a5d265104c609883c68793374493d83c898ab0e6c33342e593c60762154d10905de0b9462a429385520a4c7d74c6faa2e3c3484c4b9f8b8a29e25c4c5c11ff52dfe17782e516fd2506039832512823e72062cb8917362e045ce80c5173d28b675d904a93f30be48af90bb0de618fc4fc8392935b0ac495e422d935a08b2448c2e305e231ba427c89117f508b61168a2c8dd7213c37583749d83213c7e483751fe6361a350cfe11d821a847fb502d8de63e927ffc4cd163536de00d8254937326e47ff4ae99ba641241fd9044946b1ddc07b811a828f3fac71781471b6d0d4e90593c30d0a44a20b6ca3506aa0d4c574415ba4b2056c0b681891f39056e0ad87f1051540864d18e890a623a1a80bc57927393f8657c86a115e53f7e40b912326f13e660c2837306da0cd40d182110eed3bae1dd8b1b21353b7674990869d6f045c756c0311b653a36810821504ad393e73c85351ea908a61148e869257486c49542998532380a726c1cd238503ae18280ea9c7b3934432422d9c9e08b26fece071d1a39da432d06510c903ae73c8e0901d63c6a25ecf711f2212f47c14df3a32e257c1364df180ce02ba470c8e1205536c637f826e85873b9c1618f389b17065493f80b299df2274775808091c323844cf4cbd9b1603da5dfc263122d22f64888cbc854b3e6445e82a9054a3b724e3c58d138d128667784a0970f494415342878de20a1a06ac45701a90d061a08b8683af014c0eb48ab890219923d5c0090f5516ce2d98bbe834b0694455491d8346247248cc37f123108e636282388a0f164c2834c7f832247824cac5b31329271e38a89c68ff313943fc48e1834a23823a5c6cd0e95066e0c8819a876b0d441da4c7998fe3c92563cdb128350a1e37d8ac681ab0354143494b82123eda1adc94b199d0d061a6834106b631e26d6d04b1e7a388a6becd7d1ded2efe133944080e32efc0388ee4919b0734a0d48bd9d6e0ab480b4751a2b21d42153c8cd1c7a0a9c45e8df2854f0aa41538dfc919b23346d68ead056a37c2677c6f319dd3f067ef8fe10d2a1a5c8334f999f323f027fdc94b06653bae7fd8eea9c7b0aac15282ad1c793fbe08482d69fd33fbc7f486911fd5265e23a89969ffb4b544854a2385ea0bb45114ffb9ff6386c1538f489ff70aa41578e069dd73c9479a82b51c09188e048806900ce188a2f2c5e50101))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2f6a06ad1d5084e16f44418a4706aa2c5c52091cf1e6e0dbc36480d52049220e26e81950142021c05c872f0f72100a435d131100a4dd421e8b99268a21ac5c7410f887a3efc087931319a521ae5d2870d13fa109c44182e110d5220e7df885490df3efc3d8830910ab4c6435b4805a3aa4bf4898843d1f7e4f0c8df47fd947a32a4216902e8fc74f0c83947d18b5617623c3c2452149119e00e800d042e1e1a084c10912f60b720a4c4670292039a17bc2bd05ed1e3e2a2878f28b224b44b747c783ee1f1602787e48f6f0c3495b452b8a6a14aca054161806243248d0411582c204547b347b58f6a0d741ab8b088f6b29a41a88a6c8263251c09847b3935e215459247b18a3616bc6f9474ba36a239239ac5c1127a3bf2390c4611d891c0e07793c08e031ddc46742a985522c7a373c7110d310b3e16789648d7b2eac5b8808113ee218c5b646039c96391c1f88e408b6720242d98704816305ec058815080b3062c02c45f983021e4a28fc033023512fe37f958b08491266086846d8a7a1524069846d0c2a151424c80330ece12fc28281651f36135635b8ece897f1adc9c18373045a328224cc46d01ea14f42a480d30a8a1adc24c9331045a23ac596449981a64efc1b94485845a23aa236c53d0a92034c2a281798d6e3b52069c11901a614f42a285490a8e05e428f848529ce11b2242c1792432151c30a860f0a8a1454245848d090a0dc404a893100ce346c6c4815d213512162a3853d0a2a144479b951f045a53746dd849b25b505e6069853d0a8a15242a38485091a4f542458511060a367c0bc8b6f13ee346ca6e8085219e4b6c24e80bb082e3bea0bccd9f02f212fa242c0d30a7a15142a4854729ce0c14236cc2302f3537421e90ce81a714f42a285490a8e183c30a817903e61454288846d0cd60a3486e8e3d0516007400b80d310820dfc1cb8309059612145da8319221624640578417125512161b89263045a12147e58d9c890b2dcc4ff80bb010a2302236c53d0a8a15242a3860f0c2a0bf40bcc51504560464242849908da3ac4146828f070256641668179063a05a411694fc8933046411583051b3e1264263c4bf16dd126628884991ea912fe0438a12893353742bf92db19a60202242c11904561214a73830515d627a40438d991b5635d49608d7e890b046428a848529ba346c867841705970b2c4e244859aba2c2a236c5150a2240c499544619d8611846fa4409a1ba4a1c91743fd8012266a1ecd1c32ae10f5e1cc918b0ff90f5628185050e3610fa1e9c35326510ec644c843e82ab1ff433e8abf1ca64b1a05dc9d907ae2a240aa8a8f0e362a141ea8a91250217fc1d28a87076202ec1e984ab1516373433e8abf150612140ca84c6817702ec1d8c155151e0f5454885ff150e2a141d883b313290f564ec83d5150e02841eb8a8902aa2a3c54285f909620f641fe83d328560ecc5338a8b072e486c5418a7f0e220bacaa943fd87b20f5c5448a8507aa2a1c25887b30fa202ec1d98a8b26524a3422084dd08da192c54940bb8f6e1cd43d887bd13b20f5454380a102aa2a3c54285f9240629ec05a8a83032a02ea1ecc3d7151205545478a8513b20f5454385f909621c6c44183b103ea0f4c3d887b70f7a1cd49018a7b016a2a0c24c94792ae2144428e92fd06290f560aa92a1151d05561eb8a8913b221bc0aa8a8307aa2a4454284b10e961f021eac3d50b862a4a1eac3d7151221bc2fe83d50c0e15dc5428f0914ce0c2435b940325662a2c25587c487ab0f5c544928109ba27640aa8a83032a21bc402880b101a1ed439987bb0f4a44d435e88e5150e0b8454283fd07b6420c1d883d307aa12ac2bb9403151505561eb8a8902aa1b9c3748a9309ce170c1ec88030ffe1b7436b83370c961c0a1ecca930b862a1443786071e1215e45339271152105560aa87210e1e0f5c544886f0c1620143da8a8509620f621ebc9d908122a3c21c8a7d0c06135454884bf07ae2a0c2048a8f0e021c862bc8a848e030bc4798460389aa2a441eb8a8308122a3c4ec81950aee29f4178895529a61bb43cf882318be2a4a26ac60309aa299c2048a8f0fee0f5c541871313b2065453e82e3045a29fca95954f0f461ccc35e460387ae12fc2afc373045a3c9225fc4bf13b20f5c541819508122a3c2828a9309e2170c30144bf85c212fc38b8a90897f27641eb8a83032a102454794d30f42201c5498a85087615e42e1860688130e944ec83d71506065438d92a115262a142828a8709ba13c40509135151a1cb435f83dd0f7a1f7c25f840908820ec41d99329151513561eb8a8305de29f21ebc155241e1a345338a850afe49049ff84d51526137454687090d7e0f5c2578a8b0abe2a3c2e18f0910061ffc38086d68abf299c95080b5150e29ec1ee855f0e4229fa1ebca8514ce1f1c95080b5150e29ec1ee83d70abe0ecc53f8a8b0e430be439047c795262a3c2ce810d20dd1f165498a8f021a517a3e0d01711c91dbe1ee8dc68d7b422c53d4609887a1862301ca8d045a496a2adc70b0b86182224cc4990f4e09c453d448593b21264382863306fa260c53d8a8307621212263c6bd09ba2764a83843d150e109c22084c7151a0f7425f855b0fc5135621b89d8893313545488a85093212bc3e28a8a89331dbc54785ef14f617b454389d913aa13545488a850f8a) (ReplayFast.packedGroup 6 0x1ec42ec484ba54a08a42bf8950845308a42d28ef28e634efcacc9219072e19ac3e6871d268a0df44b681191d622194380836123d61cc2380d34d060919ae3e68397268a1c7490c959906fa25b43358b0b167e2d04402864d16460d8404a8fc51b5d19ae33593450f9a0df438e896d277e48641cb934d2b321c0441cceb110c919ae9a287cd06fa1c744b68397277e20e408c94e70cd62c3a41cc3970cd64752402cb1d16151f3630791308f1f3ec405d808513cd1cc6acc93450e6202042de8ab314263004615905512251cc69ab9345010215fc7aa470182320c12357c7b516662c641a78a78833316bc12281991fa10f1625284a30ade0f1233ac03106120182290ca1301062a8220ec45d1c550efe2fa841d0ace0efcaa592fa877f144495a8dcb0bea10740188421014e43441df85210dde144485887771a36063c7a7841b107112d6004803700a21dec20b81070969188e036800900621c0462545d3852a3c8a2d4c0951b3913d69e9950482e305c405d42db83160b6c4af4461a60e03e21d3d43906750e0e2528ddf1db10d261a087cc80730d0401c86228683346c37b8ff8867702045fe82eb183d0cc629681d383a640aa15fc0e722e64ac2154c30903fa1ada0ebd391132605a20bbc34102ee075a10cc15506d5075e60f8b7d0676303a0bbcb6b06920d545ff415586fe04cc33a959d02aa05dc0eb925902364c843a786a70d5e08648d4813306fe1d3c5728eb1234206e42ae859900620a340b4958d0f1e16a484394e7060a2dcc9cf8e248433002442e85ed0bde06e405741d78cea05dcace8133022e072c4c481d7066a1c5c4bc41d78cea05dc08b89892b3a05543a684cb0316002449a81d7001a00dc02f82191f7e161c2c683311c4908662cc8271043d075e33a8177022e132c49a898902aa00243bb80770432271c96995031c4905de0aa86750d5a046c26590f7020e56743a6810103161aa41d3853f0aee04cc1bf80090d1a3a9c9419169263a05dc98086692316114c7d4893503ae078402f85931bba0e0c2e98f5105523c9c3988ee902fa13d429c81b10eb21e2c98b8f1a85530aa46c68c3d142e30549458bc885532e6c6118c8d18ba0b8c43a41d78aba06e42f7821e82ab19d4ace837f01d6046c9f686b72256062c026810703ae132c49a82bf06c6018c38a9341063255d433d880500be4b6c0ee81550cbe247430d415582364e8c43593610202041c9808f27055205544de8e67109611820aac93f1096055427a8f5a9097078c0f48f00900b19d4075811b2b3a1adc895818b03ae132c9f682bf0e2a00243bb8219116e186a27ac46105560a5470f44cb80120d94ac69159011a1dda15fc6752b3a03ac35b912b0236062c0eb893500c60afc9b0833727460d8c08393ed099600dc02f87ad04e23aec8a594dd263a1dc427a8f3324de28b47e347ad929e3892265c67501d6046cace86b72256062c0eb89352746018c15f80090eee2b5403b8e2483af04cc40240eb909a0c2426581331096543419a811724b21eb433a959d03ae44941bf874f0286215481080ed29ce3764075485582660cd492282068f5b4f4c38a86b10cf619e4a82928901a62472265c84d109619d408b925902660dfc00486a50d5621540b4816b0f1e0cd44c087ad10d6132c437865d25fa543a437d3192a1d21ae23e8fa68f1f01bc2d944cb86fe19d4426878f061204cc42a816b10960cd40dc84cb1c492156426811724b20dfc087484d8cea0c24099837f2b1a02348d0484b8012212c29185150c76416a425c3090cea56743d7ceb1051905560aa8b0a8ceb046494081650f5e19d2414c133207a0cb23d7c0f301de04cc1bf800928621fc483c88a1128a245c2cb912b199d19d60b280f301de04cc1bf80090cea251492c909b0eee20a410388d3264a1bec8958967194919d6004813302ca49e438a8675040e1ebc42546758cea44aa414c7af051a18fc94243318e2a0cc44c248059d4e0cd21d3c307074d1f9e2d7920904410b2e91682ca8f7f0a9c04046258342508431289c11f3918960d0942105a6548401344439082122c65a415582aa1efc58c8b0f09ce1f9c2798b1308864acc3328625207618e4402462588821892221c443183a410a221cb131a562c3c45a94392a0e1c5c4148abf1622110c60e903a9053201429185152afa25f43089466900b3ac422c47e7a5021994a1c906c8f7f055494190df0e36167474b8f8682ab055404084b1095e2c3c58887e7020e13dc2ce8e970f7e2c64946918f162613848224155900a4a0c38a8b0f0956141495094bb162205541eb8abf10e6224c2c38d1b28f24b22402d283161e12ac38b85052a0e52ec58883d7157e21cc4498d1b087e105c96447e789622264587466b93d210dc38e8b19016a437c9ff8afd14d24a8458982c1161916b637982cd10c91006497882886df18a49be4347a2564fb44ae42058316147a087c18b006222e206ac80501aa4dd497b91d5109903569a2886b22624bf48ea810f0e3612642ec8a25100a16b49ba891d0fa210f4307842709ba40bc06a8c8b1462021c4378bd706de31cca1e8205192236448e793d5068e3c1a1b7c71b09321764512937525fa24743e8860f1f7e0dfc42a892d0fce19aca7340d58bb216b49ba92fd123a1f4421380d5147632bc043835508021c348fd809b1252)) (q (ReplayFast.packedGroup 6 0x330435b82ff0006309c70583050c42408c146410b8a96386c2388e111c26151c70c810b0006382a085c54b0a9e14bc70d84711c2218a422e8e130d220a4432b88a30f660c141cf8ded032e151c70c851519ee4ba470685a3021637fc2ac87530eaa4c140d68d74821707d48e5932b26e2105c085831903f50a462a58e1b1c261a442a78ded0a8e38642978cf71032204c3ae8725260a35d412e81ad1c1509762ab83cf0b0908266818dab07f20fec0ad829104ba082417b8aa920a50bde9748aa920c509761fc83fb02b60bdc12e839d075e4ba432d43af82523b421cec4d326790bde17b92e920a6078c82742f7a0c6078c82e4291a0ce4ba482b425da0be4ba482842099caa4ba472841e39b860eba0adc5bd0cb2069c0f192a71ede0fd40f18dd302b619641048aa91af508266f28209073237aa104c7ed09a606c46f141e39eaa00067b783ed00023dda002c49104b900060ad86590a72000483b8d6f007a30741a4845d08e2386c83480c3000a3fc408b93db1b6655a40ae901b234607844d6400585564af40f081e30e523c12000cf8702b619640008c1d256a11c42888515000a0974224848f25b5001623482b70a7235841ce87550eb61d643b191230f1603a40738005017e03040a18fb526fe434404a8f1300d2019c0dc822504123b4c0f0830d1fca0bdc14844498cb209742488f60873b00bc3f690d3044a4f54807425d88d20adc29c80c30c52134c22487ed0f92172c40885fa8003056c2308d05000206b68588511241a0f4c96d40018cb214e40ad8f8708c200f40cb8f6f0b460e747288c1d08ba11c472c8629092200043aa87590ea6203c2b08e010e5207cc71782ad0d2a195a000c6290a7216f40d68e3921a6000441e41ad9a0a069cab48dcf00d2019c0dc94db1da6078471782ad035906c62388c1c82b73dbc1f8906b1ede0fc41fa8de706923dbc1f89045183a3dbc1f8904502b6340c838415b88ba19242448f6f07e2396c12e8659056e1924017904507ea379c01e8d690a7218ac7dc864502b606c43ad87592246203c073850b02861a547f481171b65056e0f080ed009a012c0ad92dc81d30adc01780e9257a1cec0f0875919e208aa12ec659056e3dbc1fa83f11bce41142e587ed0eb6448c07381430fda1d643c582b71ad2069c95a937f21a24b7428880ed1e2a01a403381e1102a3b4c12e8feb295a0bde34a82f68c57030431593588cb319647aa465b82523b5a32cc1291d0d0f4e2389329096a0f4a310d543265d17ee22f865888c300f423f816308c1134e3ad802f056e1cf20c4c18909a5179e7df88b6822b0d0408a40d38b9e034a2d6c3412181130638d84c08b4b1bfc2d6457f82021c0a02cc6ff00b10ef634283bc80a7014c5df42878dfa0a1a2b2c5cf1ff50d9e1b3887e8a4316c42fd44db8b82196a09bc37f026d11b62918dee85370cdc14d418383060ee2206c439085a32aa1d4c4f125010df633d86b883bf1c5c35c8ecd03bd0c863108fbf0c3d06760ce888c85030b848d9849e84fb482410f422986121ada0ccc25b045901fe1be93bf2b32486438e9345072e066403f923722f217b460182810232045c19081bf01da00dc75881b92342012ca3d840d21be4ffc1d490d1028221fc18f9087060a09f40408aeb0afe08a2206cc1d06434efc90c819900fe48dc38e9179022e0e5c2f6832103720ddea3f8e2486430df49ed80311c3a3b84048427d96de2e745af8b9906422e044fe827d296a557a190caf306c22012140c19900fe4a2433b819900fe136c30e407f864247ac290807f06fa028e0838eac80ff566490c871d072e4d14236832106c247ac2f3852104860a040408199066e0df426093eb062e159405184fd00fe177430f8705084e45fc98386cf27fe41d44b5884118820ddc60240a3a11e2c446038c4517f22f2c0518c2e850317bc1408df280ff566423693450102423c19091eb24320d842bb8199277e0b841cb871d016a13042d2840d0cd62c446038bf9143230bc218807e8cd71c24257869f103e4a745838bef104a2f02206cbfd144231142068c368bcf0e5c9f5917c8a431484213832123d648641b0934508da0cdc1cb9599016a10f43d4866b06ee2abc58c8bfd1442179c5e8466b97822c1c54e8bef141e179e0e280851b1d0dde040870906ee1b043358b0d13d22c145348afd09fe023c33985e726d919ae335807f141a2a6c0508085024213b463f466b942a2a8c5e384ed013e02140908c7e80ff19ac5038a9501420644042807e8cd71dd404045a5961630ac5f98c2118021dd45e24521872e066438e861f0bd217ac86a8321268a4efc1be859b0a86095404c850e864306641cb871d24324efc1be956f0a420c8430f8161210e045c1324321a4320e5c1be81610c224efc90c956f03324d141cb93eb0a420c5c38e959906fa421c10e83210e0a159408380b51fa114869a2846d010256645b4867316fa1c241cb819927d645f405a87a90b4a2d7477b8ef50da24a844e88b70843b0874110899d241111b68d493bf02321c748988611072e566441c934506fa1c748988611131e0c120cccfbf0cd61f349df9219072e4d349a2871d2b320df4310896d0232045c9ab8eb110ca1c04040873102c2367c3f38b2308da066495282290afe14845b7446d88da1ec23f3d357269a11b43f3884b0f63) (ReplayFast.packedGroup 6 0x38841fa8e7c81c700c4049c243012503760f081e71db60d9c13294fd01ba03ac071829b0c7607ec11a803104f90ac60a18db284fb0a7c75891a1064a0a3a11ad4c704b507ee14f80990721038e1b381fb005e038a0fdc29f01ba079c13294fd1db602641b3811904fa493c11a89c903f6051441780ba84fb079c13281c904b608d60f3928f1cf107260f38149a6ae3762071c29f01c603740f3826529fa3b6c04c81e503920524727935706dd07261128235249e3e4a0a4c1e704ca53f41b38eef03661d6c89181491bc20e6416840e3853e03ac06e81e704ca53f476d809906ce3bbc7308ef3005e14d415881c903661d6c891814901c637840618eed08e619920e4c225046a493c77a40e386ce079c73082b1005e3b6c77781190292038c6f0904120ee3ba2075c29f01ba079c13294fd03c23b6c04c8367022e50c41838e3704fa088c112830d01d610041e48e611de63b8c017853503923bb423b8dd8880318ec3d743c9853612440e28395a9062f0a06ed1c301ba0e542f79278872b0a7c0f081e71db6037418394310d560994a7e809904e22364aba81871d6219d46ad828d0686100411640dd84ca0372168c1e71bb103760f38dd903c2079c76d8009006e152c06e801701d9037649180dd0dfe1bd431d83951f4909960f381e11db600242d1826504860b448e1820b0f56131c758935d090e37841e4854b248224521e4c1e703c23b6c08b94dd00a20f242c2830a890f4b14332847306a65372168c29f03ce099412182451db6168c0f0809900124bc42878d5905a22452132c29f0b46079c76d809904ca0e46978821e84cb168c978829f0b46079c76d81e10132088418c8265090e1bcc1c88fa484cb0a7c2d181e71db6199404c82210632470c08b85b3030e099408c847d08e60364491803106a653742634487853e07840f38edb022e099404c88090e0a55d42d985a302321994331854b090e17cc1b9924b05f2131c7d794dc8be70a7c0c3816102d516ce14f826504e225fa2d1c29f03ce3b6c04c81170d561a9471b85a304fa09942d982708b470a7c0f38edb060e168c769831f06da057c94045a3853e079c76d80990d56168c70e87ef125a106428445a3853e1aac71b83070416099caba892d0d9e52ec1b644c7850e131c0f385851bc24b146ec458589ba4902263c1e1050e16140f38edb1f4a0c2c34184c68b0b079c76d863b06320a2c18084c783ce198c168c54b1bb10a1e8e181e703c23b6c777811702323eec75882d10b4a1f5418c8289050e129418082f91d76131c7198d7d03ca3a2c73d8e810d2232e2263cc211426020460880a10c663ecc3b242d183ce27240f08edb02320c1426385850f56091416881e11d62470c2d18037203e10fa2d1c1e71db604640048f110aa2416a2c2c1e103ce17cc0768dd8898f082c263436783ce3b6c08c8ad71c2d0b4688185092a0e40b20f3c1e103ce09ac1b3406d80da385a135d3630a2a4494a5e80351d62065c13586ff0dea4f4ca61820b10f60b421b3c1e1006a079c89281bf0ece4634758826b047e082c63c94dd1e95079e0f081bf06ce079a2b5c0091b29079e0f38f26888721441b64367853e4d8c28a81e1023254dca5e94e7224a4d3c08b82e1006a00240dc918d1d6201848d094dd0096110c2b593451eaa31bc246848b1d2a132493683671bbd15ae14f81e1006a4684758918d26c61454a9b94bd05c215ac74a921b10e60c2a2b5c035034e07846598a3d17ba32340ca809f29a61c4c3cf95530ec2109c52481ed2a324f4c6374443a9ba539c03f92890c3a19dc2138e95147a45045ee8c8d013e554c3b287070d62110a2b0c9110ab301fc1854557853e1bcc37c86ff06663f3a2a3c29f0a7e3efca4d94b10b5642cc7374533853e3c5c332427d853e09f2248c4910a662fc41ab8bfc8a670d741a78c5a89232ac454d8351156d123e27286bf0246064c3d1879d0e8e1e643ff8151225a0fd4323446b94ea020c57b4461921215aa200c20b065a061c2004451853e00f46d9444980ba017c4284381a8aa434412d437f9eee3cac7bd92f51c1d0dbe29c85351f250d063ac880f06dd0abe2698876853f0a7c1578d192352112214fcd151a120a7c0f2837e853f0e0469b8d1b0dee0a7c34692c50a090a7e1a08cf71a120abc68c83811a6e4b9c68b829f08a21ab40404451868233dc68483811a6e4b9c68b829f1a36152c0178d151a5e14d43f594eb0eae1c94695825d07a2347c69292e926ae42c46908d3307ea33a21c0cd2b06fe34241a08cf7056e00bc68a81e50fd61d64269880f1a524b8c96b8d16855f0abc1bfcd2f25a6346a157c37f0702114468b92cd08a2345c9848cf725ae34a468d8d370a661a4c157836f10321d7447381291a11114622892ad0ef2346a228c57705c234dc359869327d111260fc88f4875f017402f8026873f185c308898e86434e2c2488d810f950bde8c6886885231c7419041fb9aae2e520d6c8010e861dfc872419791b20182085c4272a0e0202036ce090a8e38642a58e1b0a9e37b40cb810b1c2a1b4c2358e130d22146428983fb07ee0fc46ba8e0f1c1a00f4906806d21ce409c993848908a210147058027079e01149708842832f07840f287291bfd042e60e854b1c36151c70c854f0a2a14442bb84711c263844348810b1c1e187430083d1167a))) (q (q (ReplayFast.packedGroup 6 0x52635b8399021a3752096c13925021374a838427141205545ea812d010e569c41a40978272025c1de814917d10ef65048139268a2f640ca8717250213741de8a9702aa52ec3ea8bed17ce170c1ff43bd82724d145ec83bd17d9128e083851f0341101e1778bc8877b2ab45044139880e2fac09c83bd00fe10fa203cbeb02722f643888a0917c602845ee84310f62554a1decbdd220644c45ec87b10efd04e65ee8beb14121edc9508be90e1e10ec2bc85f917b2065409c850309ba2fb42e18aad0c0e2a5c401880d09e61ffc3d28be7071e1afc34a86d682732fac5ee87b7254212bc5f28107077a04e4580859d2372000209ccbeb17ba1edc2578be5141217e45ec819525422fa42bc843b0e1e04e417088e509522f243cf86ed1046317c5f641398fce2f6408394a11412025c08d805f00ba036c2518417031e068408e844902722a5ca808be709c6101a251c107094602f421245f997d62f743db92a1095e2f9408380972206490460e87eb060648fc2fc8033014e105c05e85d68fd72fac5ee8be90af216747aa47e7820e103c2098a5d031d1f5681f8bd88f6f1edc3e6d2a117d11ede5ee87b717b2483c2fe859d1f462faa3dbca0917ba10ec5f587c10f630bc45e447af921e063a1a8c351069a0d54620435197620d445b947a98e1649ca3cacc3d26d6336a3c5d2d3009e080215fc2bf01011dfe5ec8be917c6125450447759846317465a8c8d195232c46598c7b0ce61c443fa429faa4e2c320f2cd731ae207946bd40a3853e028a1e9c29f07a5087614f821c873f0a7c1cf4763853e3b4a25ac29f0969188e14f86228c4b0a7c3124753853e3222087c29f021d04c614f81308e9f0a7c8d142cf853e0b3a1a3c29f068d17e614f85f885970a7c1654741853e36b2188c29f06211cf614f8940864f0a7c1934737853e3baa18ec29f06391cc614f8cbc80e30a7c0384727853e2bfa2e8c29f0ba11c7614f899682b30a7c0ac4707853e41ea382c29f1ea51c0e14f891a8e030a7c46746fd853e256237bc29f1e1d1b5614f8f428da30a7c7ce427f853e09fa32ac29f0ca91ad614f893a8d670a7c77046b1853e24da355c29f1d7d1a8614f92c881a30a7c068469f853e1cda335c29f12e1031e14f80c68cb70a7c4c54659853e263a32bc29f12d9191e14f88dc8c8b0a7c496462b853e2592314c29f0f29188614f90788bf70a7c47445d5853e17522f9c29f0e8116ce14f95728b4b0a7cabb45a3853e564a2c2c29f27c1060614f81808ae30a7ca6b450f853e4e6a26bc29f27b5134614f957c898f0a7caba448b853e4682243c29f275d11de14f909a88a70a7c85f4401853e48b21e4c29f0e9d0e4614f910087070a7c859436f853e1c120c7c29f031d0d9e924844b09ad0ce60408b6f16f22dc46e48b7486332b645cd42d19742020c56742bf987a30e46e48c2c85633c2c5788aef15d62bb419c91e2850f0a7c0fb8eb1051e4e6c0ed855c850b00cc9c1421984320dca13ed16d060219fc38b928126ce567435a8ecd050a12044ad42658df2252211ac29f120107ee14f8eb683cf0c0c9a2807f0b3905c6006801d02e107462e685cf0bde002410591f32216061c0e8852d130a18fc22941cf8b5e072624c85d883430a7c4574171839e248a0b0c71b1065052e2b886b88293164c67f41459356052c0b840e38b9e173438a8fbf001225f206ec29f034225842b0870481af3d5404cc00103c21ca2000c1e103ce3b6c08c800103923e4c0ad8dd901270a7c01b92b5183a06e48d085130a960fa49c984d08003079c6ec81e7012627240008de126ae0fec7104001a6ae0a7c0f381e11dde0e640fd8691006e463404989c90002421c12a809901da468495a83ab0096144c9c980d725121c6c86f8e2d0176021450140d7887e1a84a0a84248133079c0498e2113920fe4a7c409383ce024c6ec922b053e00c40f38edb118600049864093853e079c76d8031022e36cc14f81e703c23b6c16881171dc200ae02580ec80030a7c0f381e10056000404994f704860582049c29f01ba07ec0f38edb1dde0004348802b00620d9c23480e3022e24e471086d50a16205c89182b101cd0006015803103ce024ca7e800112723e4a049c29f03ce00ac0188edb0132024a000c36703ce3a1c017802b1dde03740fd846901c6434c3ad912301ce0b440a18c6b000100ae0f389c901ae05140a481e71db63bbc1b380dd03f611a4071902100563a1c7c987271e3d00ae01584691c421a440408307046a39cc15f87b7220908d60f282371cb907ee0f38e8b1cc63e520a2c29f03ce272476d809906ce0464a7e81450392096c4d580bb1aae45d49da40eba9ba254206bc1e71392038c06e836703c23b6c7778fbb03f653f40a280d7046a03aa06bc29f0132046400480d721ba441c18082f9064a45d40408a9f1da61d3c4ed87110136009caa98037084e269c5504235853e051408b8119070608d419291750e9e2a9c55080ed0956122c5524235853e16bc04c936904463ac42d2828f0c8618cc6df41fb853e079c76d80990faa0c64075824526d103ae1b381e7139200ac07180dd1dde40840fd80eb1f2a3dfc953881c81d7079477b80eb1dd907ee7438e8b1d0203ae348846281c70a7c06e81e103ce3b6c04c8eef023238cc3d98d7d060a07948c8831901c62724143946b25da) (ReplayFast.packedGroup 6 0x13dc09c87fd001a3cdc0bb8351199e20a46478b910df24d7c023400d82aa49e42c9817710d1002e068800b01ca046c0c2806b02d200a4265800d00c21d9c07781032416041427984f70ae204e400480c5020206743328281287e3cd2080c33701a213cc27b813924f21dd433288408053034400580e5023601ac014800d00c21d9c07781032416041427984f70ae204e406287fd10823c9c0e081010a0e49e2080cbcf181a22cc76e40c58796537421f818d1ea101ae01480d10016003403080e50236040400480270ece03bc081920b020a13cc27b84dd0272059c311808b00d604ac2138501087e05247df92fd01aa12641ad94dd136203120a4cf510292063430d950f27da3d5479393c70d2e26920a4cf51031a5372095c1392262043441f402981a2002c00680e5023604040048027020600a403593a7232e44ea014c10301a213cc2df800b01ca046c0808009001a009c082890b041a00a4280843f039e17bc856874d0c3500a608180d109e616fc00680090016039408d890b030a05a409c9131248a238a006c0d10206002c072811b020a06142798139001a017c01883e502d200a44228501087e42b48cb874d208e2aec404402981a2002c072811b030a00c40b48337020613cc00683e5006a017c014876701de482c08284f70ae204e49528149226204ac3098e248257537476d8b37166a2ce45958b3b13de3d547a887211dd212b4095872a82930344279800d07ca00c409c843f1089040e068800b01ca046c082818509e613dc077857102724a84081800d00be00c401a8169145a05244f192450fde016420f850106de17c4a469476829313cc516876709ee052402c841f0a02055c12a8e650daa05e20abc10d1c49052695283e91dca37ec28d859904aa05cc96d94dd02d5040e95080d1001603bc09c81030a12107c37a862308464b6c97d8d4c826b53743b8817d1f123d8c79083211f01040e06885010016039408d81010012009c95084f309ee03bc09c810302aa1bdc0a4813521e6055c0c4c9e31c4905ae3b8817c82af034400580e502360404004802702724a84280810302aa13cc07786f709ee052409a890b07c206140b4806106d6055c12a41599c7e0f3c7244157801246a415481b710ce1ae209ac16701160e4c097c1771e6d040e068850121e604e4068800b01ca13cc27b80ef0ae204b4420811b020a2ad4793400b8012002c00a810302b2226a068c13900121414920928107aa1bcc37a80d1014e04bc005801500a2040c02e804f0792226c21290bb02ae04d4038866f1a1d04be1ea80d1014e141437a86f12482002425180e50236189c082810122a200c448f8027084a022c03592db0a3a273a072c00901e6044c0d040a78012062c02580a71e1903461ea92810a06564409c81430012046406881870096029c209816b00621d3c087802703c207e40ff8dbf044a02fca768ec70c0600bca0587590e76039422e866529f5034608b81190a060f54940959102721d8c09781350312103c83f807113c64a3428985230e7203449b18661083a071c63781ab15d1071e004805f00ba06820d5c22b0d66094a0c4c1170a06141437a83d52b2204e42128189006220c40bfcdbf021904e660e803702fe13dc92e90df02720f5437a8117031206ac02e80ab012610920d5cc1d09ee05fc95a854b091200dc92e83d50272045c0c4928d02524b4c9ab8143001203b40d081e1128a104c42c80bf060a14bc0369523137e3a120c4c009082e01440d0417f81ea544a0a4ce651bae118435b8847084903be27984f70012041c3c980ef01e606040258945078a332428e8681288504e600484f721be03d43c983a30de21bd408d80310206040451a891f239e4e1c1ea877b131904b627b866481fb06443fc40df8cd625f204ecea310d9025e09c8a09012e0b841838bd91792065404e8387066e0d3406f8b60813b2f745048139012e0c245808bc906022f4c1838bd905c223fc3d18733111e2f8c3e687a1100e1e7c3c18761087615f438986072aa6182c0f681eb0a7205fc04e86ed0b4206ac16280fd04f6071a06fca090272025c1838bd9032a2f241848b0105c22f740968155152e0d3c1c387a30e66223c5f180df0bba17b45f4843b29c5037e5ee8a090272025c1838bd906122c040ca82e1179204b40aa8a97069e0e1c3d18733111e2f8c18092a50292037c353800082930c241e4848b0cea03b42ff80350036096a06fc139012e2f241838bd9025a055454b834f0232381c08b8717027e2f9c0c3813902aa2a5c04b8bc901be28241838bd9032a0b841a783870f3a1ffc3cf8783061a0c045e9818926662fb45f2882d220a467a096ca090272025c1838bd9032a2f241808bd305c22f5481f8277070e1e7c3c1919f17ca2afc8838f18812f04e49a28bd917da1c345048195012e2f745808139025a15dc0a4838f0f3e1e8c5e487610e6607b40f5888f034e070c5f19431077a101c758828d0985101e2ae867919e90ef6351895b0a7e1aa431b884906dd052604b8bd9080e2c02096c09717922f645808bdd02720bbc096934117d215f4798412d8d6e4c748b4867912423c9a04bc09716c204e45048bed2a0e109c0968be9072e4a845ec8f9f17c504b609c928109ba541c2138b61141217f42e2812d152e0254041835f21de052440585771d39)) (q (ReplayFast.packedGroup 6 0x2a41a3410f8012043c2e683090bcd043e8908371033e183c01889270b9219d428340e381c6043c309819f0cea1ada087cfbf09e9040e7a5835b185103be29f84c70a5903ae00590d081a31e4497d89090a7e5574068852c80b3016408d40658cfa0192074c00b21e1039641986f301c9030e0618d1c81cb1bc41b340a7881e014405340c39a06030a068c5ab0705030e0778ceb1a3a2ddc68e8c1d069234740688d3909f6030c23880e51a02359c6b283f10da635440949247189603a468840e59a723474061847101d6043c34883490206039467d41039a3a236c85884b5219d039668e80d11a7213ec6a48d4b02521b4c1f88d0b1a8a0adc625850b0286039440b40eb869234748bf80d11a7213ec6b68d071ad61b4c1f88d550252491c6258d1301d308940a180eb0fd9030e1a4848911b634748bf8d390186358c6af810f256a351c28883d325b5030e1a48d1d22fe34e422387cb0fb604a495a852f01d2040c68380c31a2503a66808d110187030c074410389fa1a4425b41018016312a077c0ef01a222c408083fb118d04060778d3901a222c446a81011152078c1fa88ac820323541fd88c7114a040423f86bb073a04a445f4101983a2352077cd39020603bc0808d1d025606c409a81391aca4ba46a4810f25a635aa09cc3fb020504d61fd8d52825b11e4a89412b9a3a040407781031a7204ac6a784470f9e1d741fd8d53155204a467e933d1a1904ae68e810302563074974812d24be1bcc419412d81a204a4081807b09fe13f409690a3199a172c12a8ba6825b13f421e812d026a29642e18a56826b13f40428ae30b862b82096c4f3112e4232095c4ff09f613f40958ccb087a33842e18ce282574ba4994410187ea040a077cd3908ba04ac07787d92a26350a077c45d020634e4077812d155203341fa8d3b198e040422a863d0ced04b622e812d08d2307467c412d9a82078c1fa8d5081df2ddc077412b9a72119422e873f2a263502087c4fd079e1a4425983b68207034469a4101881e34c475e8cc681e716bc2ec40ef981234fa075c75b01cb1fa427740d1a6ae3472062c717004502fe1a48792815f002c04a40a7800e1404323406b89ae01ac2d18edf0d4101ae27984c925ba16ca032d1290cee1c5c94086292a0d011e1098258803726ac49a8f0a801b0654a92400b808e006c006800b0232034427984f702724f5c03292a100fe05dc1b5806b025a45a498e827d06121ab40eb9377259a0004158406ba7ae54cc3d98b73188230ec61689a918290196005800d27ae011c08b811901a213dc09c806506d60c1c9f2923f0f020be43938f1080cb002c00693d7008e006c08c80d109e613dc09c911502ee0194849812d22d2142413e86ad24f214cc96694a108321054a6c813480cb54cc3d9806a808f006c006800b022e046406884f309ee04e40aa813324b2043c0b48363066e4f5c332804700ca07fca73806b060a38cc747831880d730546208c3b142e199c51540658b3a539c63792a71c662dca023c10f22620eec712401b801a002c08c80d109ee04e400492fd021a4dd4ac791310e36183c30980d300fe19ac5bd85d90bf61f4448e801b02660cd44c8892b02aa1a2a00dc17706d611b4434904c801b002c08c80d109e613dc09c8009001a3ac4023958d00ca00d4035801b0aca44c438d860f0b9a184c287853312fa3c42035c0d100ca00d4006804704aa0344006804709e604e40c4406580160464068800d008e5634030848b009e057c03293630a264d3c8d4826b187e095a032c0d1001a122c0af80610096013c023800b023204e4032801b215a1d42032c0d1001a122c0af825b008f00c40ae848a801b089400581170232034427984f70272050c004830903f2017c0ff81f3038e199400692a1128a006c05f801313c6011c0b3883f0f66105c07540479af2361c34e837480274bbc12a400d81a213dc00583090cca045c0e382fd03e607fc02e81f9023213cc09c800d02ce0d9400980af003a0a2478840138b7e004c8858db68027099c3c38029087e372a006c00b022e071c04d805d0012017c37780d109ee0c2417e830303e607fc0fc8119027205a42d9800d04ce24e4105801300531c6c30d40138cca1ecc33282e10102004c3658c231882305421b87f2802710fca998f4b283212c481a400d84a6442c6df400b81a213cc27b8139001203bc00581870316012c053811b0026245c079816302ca24149a88061222e1d4c006822500521994023806b130e0314072921d05260e9c03240e580c2094400481f126be155c7f740c580c2333c41486f926be0942035c665222e01ac65a8c23191a2e3465b406ba22e01ac21f82bf0a12420463a406b8012095c12885cd0b9e07c4793894b1569011e332920b137240040238fbf10d250fa023c43f07dd00a6004819d24f10036005818b0236002402589050ea603440b2911701e6018427980ef09ee4d440b180a7027200a4006951f008e541c93c85930d6e19ac4dc40478cca23ba006c00b0316046c02580d102ca445c079806101de13dc053920b02720034332812f0016012c0c5811b01e6018406881650012004c0538917030e04e46678829243e234c37c86f10c864cfc9af85090662165c24c855080530344005818b0236059488b804b01e601840b180090026029c48b80ef2416) (ReplayFast.packedGroup 6 0x18e4ab2424f8d6e0dfa123c75301ed08f608293c88457021404380ba84470074233828e81b314f406c42218cca50e470d40d19bae034210ec1f71d31084e276823d0db21daa072c4f101c9081628d851301b1051612d814483db4b4c6d595371afe07b43948119000235d46d388a702d6340c6d741ed83c24b4c6d595371afe369c4538d031b5e05ac08c8d748207105c08141d9886e10d453141d7991610b451841b38366138c6c241b3959a32fa0cbd2b50a224b6a0bbc71b0c1105b615685d2828f05b46d04139854e121404040ef93d6288c0a340d98b36001c2ca409183de274a01ec03d012a0244915945481a73efc05480d301de46a406c85ef11b2241c01880a5000e4fac721825504160cdc03f92d302322674170857706161b1c29f81390386098c3b1830529ce02040bb8e9518923a6c2464177982a2c3c3888d93071104e67df80d3235203642f788d9120e00c496991c31d26095206cc0071d61003e00780d90afe110a077c0d3000e17bc7df8197006200d412d40d3a262034c69680a9000e42a4052807f0bde236408c8fbf0012109c30b81b90fca0c5c0bb81b304421b0c71190870ad21af40778138836702a40bb8427014a001c03f81190366075c21e86bc83af075c0548177000e17bc46c87e50372185c8548fbf1356421c40483112145075e00385ef11b21f949698fbf1c4906ce0038617215217bc1cf8305063a1eca0bbc0a5000e156405440d38152001c052807f01a60c5c5c18617000e17bc46c933b062623e41ec80ad03b226dc10e40d38152001c96985ef133a3efc44084a7231a00c46a640a9800e17bc0548033032d02a601285f7215a1fc43a640a58bde002438a80a5000e161c2c681b3015221c4069867f149a21742db919722160a1c16d40a9816a02942c3858d001217bc1c886c50d4e217435681b308ba3efc05480070e2a1a340eb90a907fa05dc4d58d9d1e9239dc0f6802d0c62080c78c910b08024dc20f6c9ab1b3a3d2473b8f07005a18c41938f1883af029400485ef07221a9c42e81b31f7e02a4003871503ae53142db868f06da096c0df91770cb5075e94181b3814a3efc054858d0b0e001c2f7800903660e4436281d71be61d3496991c307d638920ebc301036702942c687150bde034c33f8a4d19ea18dc33440d3814a001c2f7874d032e081413840a58e2a17bc8bc81b303da17bc004871522f2034c35b9341098e197c492867f014a23f40eb40d383da17bca82871522f20024069869f1d920c240eb41ed83da1c5428241ed8e2a45e4004851b0bce0c2403f851112fa154c22e868d262611f476c8ebb255217f4a6e8e4f1eaa3d442c087dd097106ce06f851b0b5e28946f983090e2a45e42f780df22d21ada06fc0092a0a1c542f380d301bd051e4f98a3705d2289a073c0e71a063cd2073d3571c0a19240f680e7036604a49748875028d039e32480e6836719240f693571c0a30742388129256a3cb443a852f042600bc15b81b309a636d47f383f51fb5084e7558ea107ea360a0a3d2b51e5a3074238852f25a604a49ab81471d4a3a7c75480031d55051e01782b7036602643ab84d30e4a3f5c7f2869104b9039e0f68f35256a3cb428c8c1d006e0e8c44d8c1d08ba4d5c094887525a638140dc81e104264ba403b82550176214c0a380e702d60f3c7ec42139cea039c7f68db907e63f72073ce05056e00bca6f875b0eb2448c40780e7028e1a4428586d31e5d07b68bf812902f107ae95a8511183a4b6c1e9848883a70024288851b03a50776a2789a083af1c5430d8df30b5e19744be41cf86e623240e3c1ef0b5107067a28f3f1e320b0c7a041ab800e18720d0c6e929e1067e13a8f3c833b40e40e18000831b021400641899eae42747a6417d820a4e220b5c691005e0adc43b92290eb2143440792d882cf117435a884082c738942908d4c81530234054800711e20c24046415f801607ea0aec4f9248102360dc80ea8117012c212406b8f560b62009c36d1a7a0dca003c58f000e42c40af801300d61c6c86f93070b1e42c42c9865906921d02035c0070e36004c86f80a2802705f40038fbf0e36163c858815f098202bcac881fd0b120634051800902ba059c0b180130e6a023404585d50e021c0c2eb80530f5601aa003d5910e36164c7df858909824b4c6a68e250c223ffc003836f02d613c41f183bb0a461fc423b868a82d705f40c6816b098a1cda0becfbf02fa3e247c283fb1ea245fc6d3417d82fa13c40c48fbf1f123d442608da707ea425c2928f6a8313163c8588f5082fb462c7a8417390f205020b5c589031a563c994415f9f7e1bd430885ed02bd05a6004836b04ca4eea0b2c4131c39057e30f946d107d055e00e82830445030e061837a829737f414d82991bd9052608b811911a2071a095cbab025609f45bf8af105c62bb209cc3050592228a09ac62103b904ae5b68aeb17560ba413e8b68821f254c0bd88de82070f141e140a99f7e040c05488ba820702a407185450d5a043c9158247049e541431685eb0fc644542f5800902063cda087c0e30e2a1a942d288b281534d5c087860f01c617cc38a80a90d4a07ec4ba874e815301fc0718927021e184c30785f30a8a00240548031231a04ac000869b286224341b887d115f6273c79b412b821e184c38a814b237102a638a826f2216)))) (q (q (q (ReplayFast.packedGroup 6 0xd7c276870b039643bc5a388352866020205ac1fb15f2002c53b8089167e065c05a89f31606064421b91c50e5e1ee45ad85cb09da100a0fdcb5b032e002c03f89f314ee2d5c0c8870b01020d740e58b47068a4cdc59441cb8e16002c53b89f30322065c38f883316a6170c83e8e90838f170c2738199888a53c20cbc197001629da0cbcb3116b613b40a1907d06ae1c344f9931b02f6476a0b4c43d0181059e26f8ac515bd013638d8c1d01da013408d847f0a09028e5308da680d3170c3d440679896059c051806900ce07fc79340678146019c8684069a1a24b4c033c06900ce1d8c79840a38146434403380690ec63c9a051c0a302d24344033806903320fb40604169a45607ec79940a381464344915806700d21d8c7ee40a382d2028c0cb4169812a4344033806902d203040ccc3490ec6039a0b4d0d100d2019c11287630c02059c0f08f2d1faa0f4429583491c09059e0dc90d0829711cca9c41418bc210e404f88f301721ccc40584930c161c3c653412f825e315c60d82e7194504be448884e8257064c0ca89da802f353400b8e2481eb130c0b682971d1503a60119506808f0cdc0cc40238e2e00642ae8eb125a6109c8d4800b01d2256c01182e102320c041838047051a0c1450b8c3d154a3054042874a8047002400c855d01d2256c0dc8eb1039626240118a4d01ea061c11a85f681eb00642ae928112b64b4c0c0816725020604758855d051a256c00591a925a64d141348a17187a30545528aad188103a600c88330b3206e41f48e3125a63892023c41d108253ec439862908b100660038019060e16349b183011f7e06e475892d3001202943fb80470c220302023c6a70b1a161c38a8391130a2194910825502d204ba00cd1a9000e011c13e801903723ac49698009268a029407480a51f7e16342c3871510ca1eb40b440e98b1a161c38a86fb0bd22624a3b88711d064eea023c0470c22541a023cfbf04aa163496985870e2a002413f85e30b72389200ccfbf2352096c0238007003200942fb81b91d6209f43a68715014a4ed4a3b821b186a0a32023d1a9000e00640dc824f004a3efc758822f04b209f43a6910b000e1c642c685870e2a541c21e84270c22136c2c2814b025627dc5b68227038d006608c8007003226242c680090e2a178c0e5803300c20f247df81b91d6203a407a80472a0e10f40b08b1b02820c7c2dd4047800e4b4c08c80190b1a43f407480f50e2a00242f18fbf0e323cdc1168047068503a601980e900c10066003803300c20f247df81190b1a161c38a86a304d6148c32a86b111f6006407a916884d716342c38715001221c4074426782da0a82114c67b0b0e15d20a4c945004e052421040ab8156106c1df83c683d708b41b98014838f06541c387a30e6644d43d38bc6829301d40c7414581a6165a09dc70d2236215a078c70910421b6a010c6c123ce008200bd0a30b721c1200acd03002a04649ab801725a60054a9b80f1018218743d9941881e34d5c60e80152a6e005c96980371e823d1440d83b1219e0e0479c83cf038d005696980151a061ada00ac12926ae3074078847f0906005c96988eb08f200dc2e0813b002a0144027878b0bae0cbc5a18b5b169a2cfc1d99007200a1b4c801413ba5a63074078848311d611fc23c9357006e01842e080f500ba091c07b87310b5a02041198259045e339415240f1a5a600dc094881b0a96099a01ec26b1e81005e60e80370b82005c09492d3256a144c28a854b007a03c400f845302321adc4758081129a04ec09f885107d2022a01ec129007a05249ab8144829300f495a854b0a264b4c0948017183a17041a482670912045c26b845104e22344442838c807b052495a854b25a604a460e847f006e099c703826f036200f4289801726ae045c382808b00c208a44d581eb1cee38d480e8dc507ea40220f5ceb5202620748064149a56a152c9698c1d08fe09bc0d8935703d614da01ed2d3256a4d5c80c8513002e307401e801501160fa44428c4b1b8205241fd901482934ad42a592d302524d5c60e847f036209ec703403da5a64ad42a5901b02523ae460e803700c2078401e847f0362381c80882af201d00f696982750692099c0a4803c84eb4b4c80a935720320fec6e04017a56a17b41378411082a1bd437f9357183a00dc28a854b0a9e150413a80610372005c33b850509ee20cca0a845b08fe4b742458e07028209ec74b8e3b11820fd418d427ba02240646e08eb9201e0e7480d427583c215042a7854b04ea381c7a08f451e9239dc79c83cf02d509d62a5854126ae04b429b4271806e01449fd819684df04a495a854b183a140c2a0847f04ce11c428893570a12045c37984a525b614da123c05d048d09ae79286971e89099e47586b70f7d0996184918e84c70c247584257868221da045c0510115093e2e080630062226a118c01f0bed03060608f7b1a063d3a060cf4f049e39fc29d82571c1e0adc0178f7508d2192413192d31eee1a44132918f1df2118c1188f730ee63c740608fdf25c5099612b8e0f049e39fc15b80810a763dd423481e105fe21dc3ac84d3101e3dcc958943684c7093c12b864925a605e2127c6491e9e095c8d49537049d095e12b8f4f0a9e0eb212bc26304ae39fc08c8f751eee3dec3488f2b0d6e1e12131d2d31e9d095e3bc8f4e84a7) (ReplayFast.packedGroup 6 0x53740f788c91b39014e03b871b0aca1734898860f087a002c06e934f0f8a06e4758811704a21414029818f0656133a03bd13100ee002c00086af011a10f42e6934f001e0004307825101f219ac06f8bf7200103e608b8119001e17342b2871b0012058432d80f9121a156411495790dc60d4a03bd1310932000400580950f1e01da07cc687064e0b7a03bd2b51b3d009e2199134801f04a403f80090232045c9ab92b5006e307430e92892a1e144428983b10c66232c228871b0a0a00040d8807700ba07ac108825b1ab2003c0134077822e30741d88451256a433c09480770f1e07b203bc00b03723ac49ab808d006e3074245816102e501be0378077084903464b0856106dd02fe151824b06090246878848701f203340814075a7ea31648e58ac72171005e00b815f069203449698075001602fc2fb8c4b1a5a109493c8205012101d637d86f50dfe46a400b815f0ece1f1c1a4803100f601d406892d3001602fc08d85f721761414868930707024dfc26e80bb250a539c451839b010233545408c05154a272c60a40bb9d4e3e62048c43f204e20fa00bc07501a24b4c0a381fd03ee024400b856302c502460488254802f051c03a80d103fa095402f81ff00124b4c05d877700120954907805d00be002c0d080170a0502ee03b806f00e602ea0d0c211018e104c7124075815e01d40ff814781d2167203ac0750dea03449698509087e104471240bb884a11dc6964091887e238a03ac0910016025406892d300ea490c13691c311c502463a6827d229d01d600580950ece43dc068800925a615dc6a68f511e4e01f4712842704d610fc28084131bf6017c02e80c70176030c3a983df00ea0f843c984f901221fc432d85911112051c10784af16c50346068853d2961034600580d11c6207fc29e849725f6375c96a8205250a55e406280092502541c21f8425030e17dc118823882a7002c8ff40218042002c53a4021852e2d2c0a980890ce206845a284ad13e2064458a864f00422cbc1a782f1263d054e0108b2f02a609f4a004153a5022c540108b2f069e06845a280e109ba27c40428153037a2d643ce9416852f06845a28021165e2d642758297157e19f4220954705c2505c58a879f01c219443e9846e852f008459780892a8a0a5c4f88021165e2d640d08b4509d60d5ca0b87a30e8e02140a9429783422d140708b1484a71c4417894848343002c53a802104a62d442788b590042094c0d08b5084a727c45978b5906ae048c12941a1962a03945a589f100422cbc940808920c212bc59e4021828627c401080c308d64d14044829716b21c2404a810d175e06844ab8de909e22d4214bcb45268a022401080c316b22c5407088d68043445438f89f103220cdc1b08b59162a2c9c9a2808900922c8417c81050a0a046c26e80db0041094e597870d034233ca107c191010a0502106c00b270507a6628820f189905161f38e248037089400d40118d5a45f431a801100fe001c0a28fa4837f4d5c89886ea837706ec0df81f90ecd06fe0f8803500c2012c4fc8051037e4d148d48001222a07961b094dd100906ee9eb876680d73134106806a833707a4044417d8d6e02220b3ccd902cd04ee1998ddb1711030e061800b0175030e50080c3028602541158bad02762ecc5d084ab1b4d030e0be80c317262ef400580bb1402109c281822b09e23fda0beca01177a06ec5dd87090016030c7f08b932a561e8c05d80ff89da1b62061c1bb1776280400580bb03222ef409d8bb322064ffc213822b176e048c0f2817d170a0de407f819b01862ea45168b648377280400580bb177a4a042788bb7045623b49a28b928277280400580bb02762eb40728bbd176e06ec5c9822b11d906ee09d8bad01ca2edc5de800b0176041c0dd8bbb03ca48fc0be90a10b3a000457b41e59402064406d94b316f106ee92081072a922afc23a923e8277041c09d871f248206ecaa48abf10e648fc449871c8377002c05d8b7901c204ec04a845d14022eec327876706060be457b82531c36428429381bb04560792129c13b033f04643b3413b801628045c9813b17764a04a83827d084e2e145bc84dd0176064412982e3070e1e8c11590ee82772e4c500800b017606445de8fe109d64764325879f02761df45db829716f20dcc07082f1033e0aea14bc0bb177a2e4c386819317160d145bc42678542099c9f3406983220214034428785ea15ec42d838f0dda37da0d0c00b052e13741438a7909c206845394287852e13b4271828716a90a5e5738a7109da2d22143c4dd050e29e40d0d24113ae29b40ca928102c2140c0448a75084e170c5368a690f6a06841da42878976137427689f5050e064458c924116661abc940816101122d6417894930f3e208c13c8b4085270be43b3428796aa03945a74283a3b2504c8e4428189da505c1ab883a84ff002c01c426998ee09a213dc417087d09d600e844e84e30004137c89d011109ae011859c84d3306c19f8c0a84b30cec64082e305e231c2129c34f069a02ea127c70f1cd108d621b840c844f061c39e421b88f6094a0e9c2fd03a507ee0d39086828f051c5b341d98c4a27120e5c43b0f8102c60c880b08347076481b419783461cc2071c5cd0b9e038c00c88bc816b047c17291c281132d6c0058a7713e607ec57c80b516ae171c59f84350112)) (q (ReplayFast.packedGroup 6 0x35601e8007157902c600580d501c60bd45a08a6f19da47643d187470e6613b404280b1110d038e662800b15a2109c556842d198232b401e871b215d03564f782f5148901e652282f1142501d601e81aa80c7322c0eb92332332049a01ec3a50079016e0c88195158100f60b480c102e6016c9ab806300ea00f47df935720e5018e02987671ea203541d881ce80b7014c9ab80c100b63c9c031860f0c2a07c407180530b9e173401a80790c260004126824104961d9c9ab803d0012002c098805d02760682098d35705ee27b407bc9c3010a367a031c60f0c2a07c407180530b9e173403c8767093e018a071c03d0012014c11480e3098e243203cc0092055018e9ab80531e4d016e9ab805300c6016c79340638b9a002402985e680b701e402d805301821d9c30a860f0b9a173c0048063093d024604f80a117b501e606080758c264d5c01e94dc80c7014c0e988e080b7014c2e680090bce030430993571ea239e47aa8f270d2e066a01ec03d03923efc029805b23a24634acd93310066018c0ee88f702721994226911e80b7016c0fa8fbf2a99016e7df8053172e00f689886150c1e17342e78009007a15cc02d91cb121a04c43208328807b185430785cd0b9e002402881310df200f428e86412b0500f6029803d1f7e08041208009049a017c0bf890b0b9a183c2e7861500a204c447c902b0392002c03c807501ee024203cc0091216014400e813d10ca01e41968417020617dc367920b08961c1a0bfc40f014e05fa03ac0530bee031a01ec053001217342f381c92662173c7df80750002022400586af0079072689881c903bb3efcaa6920a839307fc30a8fbf040e16940fb81f103ba42e40f781c883ef07dc89442078d0a0024340890d039216bc0298fbf0d1242445cb41ff9f7e014c02881ff1f5a4d020ffc6150c1e463401a80330cae3efc029817883ef44c424d86150b4a014c7df82010a920cf20eec49b093a3efc00480530ae6016c0fa85ed03ee0a440ee80bd09460dca0eec0530b9e07bc2e681dc83ef17b4004861509a2169448681c883df014c1008245212104ee428813a83d74efc1b641b58a76095a049c63b047a046a015d281036a07ac015871500a64b4c30d402b836a0c2408c8093036a0c24a8381eb005609947f141eba5a60e649e941b5a5a60e6435b406b836a06dc0e6806a83ab127c0e68e29020a1eac0db8fb68093304462980491929074654c8394838b532c30341ad835a093a088d0b9136a04443d741bf80660692093c42d024d06861b6834310d103461b680d082ff10fc0b9c6150a09059e105897682bb00cc08c80090ea6104c06341538d6e3f041338080829f1adc13840dd8ce6037207cc663068618dc10340118022005a06fc6d90f8503763739311261d02fe05f934501bd02fe61e80bf0042037c0058adb14a203e406191d3035203741098cdc81f3336c06f8c3d19ba1e5433280f91266320c024829318cd03e661e80df017e008417980f905f23cd207cc09700162b6c61e835d01f2037c05f802118ce01240e28c8306c204fc3158efe81f3037c005815c81bf29440058adb193602fc61e834f00420bbc66e870d01be06441c387a30e661d1c0428e570162362a06fc00b09da2b6a05fc0df00162b6c52880bf0186020c0c88c3d06b24a04a8384dd084e43bc3d1814f193603e41c3414fa4e2037a07cc0df05c609f463340df81be33740058adb09da337452880bf018621b43d1874719b6002c56d835f0e12020c87780b123b502fe05f80dfa41e326a05fc0df017e1f8463382e31879037e0a78cdb01f2037c2b68cb281bf053c66d80df0f3e208c38880f919a21e54932414f86124a0400b86b707323c9a07cc00b15b603e455f844119ba053c0328cd681f303e400581478012041c02f815304ea03340488d23225103e666d80df0f461ccc3cf88230e22294461e879303e60bf4659889318ce1e543398cdd07421a6402483d119061e9c04b820b04d9037e388800b15b6519461e40dd86b230f205fccdb05e230f203bc0850501014e0058119037e01dc184805280ef4d5c02982fd02fe1854307865700ee001c71e81f91e2101de0df807702fe19ac8ea94e680ef05fc0df860f01ba1734029800701be05fc0df8615084e0b842de807701f202fc52a89e11466294ca55889e817f06fc213817f0c2a01dc07c80dd0a2e19ac30791d50b9a15940298007028e13740b3954d001202fc2048961217a13649839222828f06fc213817f0c2a01dc07c80dd0a2e014c17085bd034205cc0f5808503aa07441298097113e051a0f5cadf15861b7c0ca912e83ab145c0428fc303a3327c6de88350f76100a0d0c17f01ba014c2de8add193a337c0c880850e1a3de48fd8c8503a2025a0b9c17f01ba014c3268c9f15be1c4404291fb04a6025c0a3c12103a2321a07cc17f01ba145c02982e10b7a020460a8c41142e2a94388812b09da02148fd862f1ef250d40e88c0481bb014c1818373045a4d5c79b40d18686005203bc30300a7014c6df810d00a701fc03b8053014b002c1b9407780ee00242b280531f7e44c4307871b0b9a034437c954d00160c8c1b681b9130a0b3c05281d50ab101de004856500a63efc898860f0e361734068954d048a442c0058323037238743b140539f7e44c40298077087a002c0fa8095001e) (ReplayFast.packedGroup 6 0x291c388800c80b700f4009800700524674005811d02524a24a87863302ee109c06a8049070a01e4386800d13be28fc0c98357148a192c33884ad263d0036048800d010a2b2c7a84013807a004c38d80e28027002c02d806300920e14003803d00ce09540bb90a30026027c1b64013807a016c031807500ce0954003833702ee428c06a8049070a01e407087a30026021a04fc4dd237606ca043c03d1c4a109c19b8f6d258a2aa41828a130db22a82033c049070a0dca031c007023a109c03d80d500920e1403c805b066e03843d1873300c602dc94780d5000e00f4522889d02ee003a031c0d500920e1403c80671cf1016e01e805b28aa03ac12d405b8092018c01e80871e160354024838500f203843ce8769010e016c03d82030476043406a8049070a01e407087a30e6601ec0ca80ef013e02ca077c07b000e00f40778177012103be02480d517c21c44003838500f203bc00640e193f60e1c0ca8a44810f016c03d80d5009227f45d18b5f0e2203fc8fd4063870a547a02dc049070a547c024803d00b608bc4fe819501aa0e1403c8ba3261e1e6c3a18b5f013e001c0f085fd1e8a018c29a8d9d20661d5c3928583057215541304063802a3aba02dc049070a547c4a78d9d00b60fd479d405b807a3d1a024c39714620124005805a809300f40d580d5021e19941cb8c8d007a001c0bb8c8b12d2304464b8a3109ce01246488063158230a404280e10275018e2798f9080930e5c213803d0e36038c5eb800702ee322c0248c9714620b041ee80631582542403d8087040652645c7410f872e00f438d80e317ae001c0bb8c8b192e01d4213816119220b0444c8ac080930e5c64b80d518e601247a5807905fa002c0f58f24821b27f42e58a4681c31cbc070942681ff001c077c427023903564468007017300f4944403980724d1401c9507084e002c5678a431926330c077809ba3b203fc3d1403980162b3c04d8767017200e41838c92807300e405c800b159e1c5c19b82e103260e1c3d185092502290c21384dd0db102e601c80d3017e3304613864f1986199405c800b159e03841108a43022a0b446d740b980162b3c05c809b8136324a01cc03900162b3a01ccc2700720d74661403981a6050c0298a43007201ec168825b22a63cda01cc0d3028602fc61380e11c0e00e46ce40d399860354649800b159e034c65d80fd89ca03da06ac10f01a632ec07e80d509ee330c086877109c23e3a06ac10f01a603f406a8ace821f034c65d9283159e4a0426e8cc301ee324c090810e81ef064c476828306ae0fd41ff40d389e24a049ff800b01a6324a077c3370e32217a069c09b159d02a609986e08077092402193d5224200ec02bd3fd031101363b183250da1008e898803d0e36008c02680e302524b4c30d82012b22015c554811a80471d9c38d803d1e4e008c00392890c364d0478194dd00f1008e7938767011a03bc011866f087a023401193eb037202a470e8597001600f4430915f0fe214fc2a193f10702034a077c00b011a3c9c3b3871b007a4a2430d934103b642ec07b80ee827b017c02e80c68273076c0008089166a2cac43189ee81a7023406980190d6d034e0269125007a10f4046842701a61544004871b0272148c18a4139809a06e4005924b224a00f41f38ec081a74fac1029125037201fc09c80d30d7a228c07a803327e2122a069d125007a421c069821e827300f44d58f9b0d7904c62a59384823b00f430e40b1807a043204dc09b069e309a04dc0b11932290c04291fb23ee2f7c050809b195502c66608a43010a064c1c280b1046a4c3c04d87a317be1ccc445409b823a00841c280090136290c0428c99032604c40bd813c8263290c0428d8a823b290c64c8cc1070a078417a8131015a05340bd811d02721fc4765414d948602140c9813d8502330a09dc085024d04e692a8427031904c66608c931932324c17a8a43010a290c5ef809f1b16324a05cc0fd024202e207eccc319761c7c07e9275159d03f66608a43184e1c241ae864d010a03f2090c085148502e605c8121266e31f205cca4303224ffc05f80b917be24cc3b38c7d19860b84613834506961c2463082fb198102e6521809f27fe02fcaac8191184e03840a687450bb6474c05c410f8ece048c35f84ed148606441838c2719820d74a5140d59486050c168810d0ee247ba04dc49f039a0b849e8915f0dfe1a0c111800b11fa017406a88c90136309206ac49f039a0b848af88cd08ae4f4437f8683044601e40ea806b037e07a462a85411146273204dc2e1093e2334005805d01aa07348af93d10dfe078403c8225021e04c409d9257013604f41788139195904f65188c931582322c21985df232a325a09dc225093e0b848af8079057a0da47738f39030604e448185a882730bc45228cc11fea4ce2098c0ad04e6089c3f8410f801601e45098c1118462a840588c9909d2043a071c00722f101e603c80e3007a3e84003871b22f22f5c5f082f1178901e603c8a3081c70b8424f803d1f42002c02d809f000e06ac2139289005242ec2ee81c3105503568e583c70ade42ea058c0b101c62912058c0b10e22002c2138131148e277c1ab91d9032613b43ce87ff0272035452185c30dba1b7c37486930c0904e62138a3b085601d4521413185e2109c7d9803d000e1c6c21686191841))) (q (q (ReplayFast.packedGroup 6 0xcc00586f30dea1c7c38b80a100a2019c212875302ba02dc02790bb0ea619bc79383ad01a2144c09f83e880cf00cc08980c90dea046405080510a021c7c1a4800b231a103c04880d1244501460338051013d0286011843f00b60302047d2db0ace15bc35c407b8b160df2034cc1f1422002c54f819100d2032c60d8085014101a60658c1b142210e4609807b1422002c54f8c11183e032c60d87170056023c034859f00ca20cc5ff8bc3182e305450f84ab012a512a03dcc131422002c54f81910196306c0408c110af201ec047808501c602b48e180cf043a2ffc09f818e81c7032c60d8a1102822f0a03dc00b153e032c60d80810af201ea067c00b153e032c60d8a1100d2307a03dca11018201ec6fc40cb9822002c54f8c1f14224a846098431018201ec04284ed01c636a439687df1b4e0c3c0b08c15096212ac6cf808107ae305a047c08f1422306c60f80cb00162a7c2cf806901ed032e60c8c1b183e2db45088fab00162a7a047ca1118363064609876f0f7a20042ad8c1e80f7023c60d8143012a28440c8807b0196307c0348bff0142287c60940a181422312065cc1b14222f0c2cf8c1e811f050c04a92dd14220644213807b183e10f460981270e5a1cbc3a187bd0fbe06f4187808f17fe032c5e18d271be2480c12f83db04061b244bb90dd1822102c072811081971b3438d85ef041618cc06780cb02ce09b416a956c81ef2ffc50f8bc281eb06140c38181023503be2fb80bc81c7064409d40558316015206cc03d25f1033e01e9178819700f407140c780b23b02038c357091d018e1128ce680ab0154081405b8852031c01c405981de016402d8053002603d402c805309a9016601e8e6f007a151473287170d564b5438b803d00a6141493c848100b1016e02d8063051a18fc28e948100a64a1406c807101d609c2038c05b00c60a3428e863f0a2a0a248a59405016e017c10b85c90dea03da031c0cb019e014c08d405b80e20b4c02980f9007a4d5c027811b01f60d24065803301624bec6eb81d9030e018c02d843f20e6034c0638f4e80e3014cac3810526ae00f4284843f00a6141407f941b05ba042486f84f11c4e01c400f84be8213014c07dc00b01f503fe02980f91d9a531a07dc285023503e602980f90cfe151c94240f9807a421207bc03d0a0a174428440ab882e02aa077c03d002d03ae009820081c34d1410c40d581d61d9c53280eb00fe298c07088271452035418189f501de2964850859d000103be13c8a4681d70cdc51c8a65001627940c9836d06e6291c07592a114c615e421a86e5143e282a075ca4f1472002c5238a6501d612bc52c8893066e27940778a630af2177c21791ae81df00f438d861b000e156401140eb94ca28a406a8a3901c2291c38888271e5a4f3c2d3857714c64a840078f5081c328a406a8a65066e1e940708a392926064c00589e481c328a400589e50e3e1e5c3c4874901aa299419b8a210ece0c0c0708361145e09dc87193ab14be05d4419924114aa1374a2e40e180fe298c4fa800b13ca1db450281a92355035653282e71441031e11a842b147501ae21b843514390026004806a817b002409e40b780120eba059c009048d027e0048148812f0024118409180121122043c00910a101e60048ef080eb0024119406780124222031c0091289016e00486fc803f002400f4049801202f201dc00911f900d615b81b4805300f4014401582b23912009c013009200ec02d801523524fb435b936100c6153489585f7006a002409e958102362444746821522423ff2031c03d2529016e0098049006a005402d93610ad6153401d805d222e00948d481f10012527433292f11cd651f422e84a1078e03e40e0405b802a012400991a919dd00ee02481f1235200044b9803a809307c48d48013006a07e4a5e93632a6e0124acb8eb10a2a122c0dd800100b60c2a00ac035002a46a402486b72256004c2fb934503e250c4031800b0175018e00a91a90092004c08d404983e20004009803503f252f49b19537022e098cacb8515091655040244015802600d40f8801527ae07e4a5e9363235254dcacb8eb10a2a0004245805b03ca0c2a02dd21b0093107474a94dd166d00ee954826e802b1d9c0058015047e0dca00ac013023600ec0048035121600942fb91a90ece11dc3f880490ca604a4a6e8014809304a44d38015893e3c9a009c013002a460402440158252004c02480152a0e22ac2814015802600d402e81f100b61d4caaa801480b74d241a48e24802b0464004875302ca031a009d1a90232445c00581130012005410d8779230201740098343185211244d394dd0206114a00ac1f10002046400a889d02f901260cf8119235222740f880010d6e0224094805d2692002c1a48113006a00241b9836d036e08fc42884531e4e012424f82d702121d4c0d24049a35204644d394dd004609ea00ac00b0232445c00981fd0d6e22742f24013802a3cda006c03901aa01240068cc5148e1c44009400d8e360034419959109ba002c024870d0026277c07b8a40802700f400381772512543c08e8633084e0354024838500f20244aa9400d807a001c00592892a1e18cc08e842700920e140068cb7012e28f475980fb1591003601e8013000e00a48ce800b023a04a4944950f0c6605dc21380d500920e1403c805b198a) (ReplayFast.packedGroup 6 0x14c01595070e2e002c20a9579082e2ae40238f36802b007c38b801d1d62019404780130056002c02a80250e9e03a4793893f1b3e00541558a21010a2aba00ec01d003e03ba00ed2710e2e01ec00e806525b6017c015827d0016015400f811b0bee013c00786b722564fb40d080bb00de04da032d28100ca041c03e405580fe325c02a808904fa31941718c2a811301fc64b8055198a0bc4615405580aa01fc64b8a47007223943d187330016395c569407f8072483c5a08767060e33142bd81e700162b4c523808502be36aa03ec0c502964cca035c5c30031001e003806a8073001c01c4075800e02fa010c007004101b6003826880cf001c0614063800e04ba030c0071ba1016e003833880ab001c0d14051800e3a5a027c00724f10136003859c8087001c5554041800e2fea01fc007179900d60038c328067001c50e402d800e310a014c007189d008e003843e802f001c623400d80a63534712807d022e00cc2d885b5001900166cf8003805e00fc00b800f0082000c00281291afd001602080a31b5e008c0d88051006a3692001c04d005a0fe406083f5008600fc00b800f0082001400181b1009d000e02683f901820fd4021803f001e005c0018029073a014695a8aa900d900a67b280a71ee1000e003804d008600fc00b800f008200141e78003183a4ad455480d308ba01b4014805110f9013e7c18f690d224ad401192e915523d7403683cf056e508a026c3f901820fd4021800f007e005c0208005009a04a47458ff31cfa4ba473d404d83c653d473e4043801e00fc025801700860fe41fa80c11ed6001c95a843f0a26104c9c987628087005c0078da7008341dc0264005807e04a4002403f8732005a002c00f1b563a1c06b93050eaa1f2400b8f870412056c0f18f7f1f2a001422f8e172716010423f820d1e3d005e0038017007e4a3c026403f9a0600fc6d483f701820fc46d192e903da012a01fc1290b7a0fec7428f8d1a0600fc0278e15025a010a027c3fb07f203042de8f6d25d23d7c7c283cf004605aa026c15f009700dc026804b069201b440d404b8096069c027404d8096069c026804f81b605e2026c89d0d6e019c0258023011201345548c1d00ba00dc9ab81a708f202cc0cb8075010207ec12a8bb9055a12f2026c06d2569012e094804b1d0a2aa40bc404b825205e4805801906920fec6bf4045800e018a021c01907f60fe47b68f7d1f0a3e3406092e900063d7a01fcdaf07f63e4201ec00700b200f400c804518c60d3401f8ce7250602541b989ab00863cda01fc03f000e00f402c8019008a318c1a6804b02be016c026404b800e00f402c8019008a318c1a6827f009601364d58f412ade292a025c0a5008b016401e80190b96001c02c803d0032171c53180072482016401e80190ece4d14031815f0e3e013c9698054807b001c02c80190096013401e804519ce0bc4005855e808b001c022803d8096001c02c80190186170c502800b015e0dcc115803c8097001c02c80190ece4d1438f815f19ce012c502804f25a6490402ac4f70456028a027c0591c4a01f427b84f1045635341dd94bf01460b2cab785288097001c02c80190ece4d1467380c30c9a079c7ca857b00950136003910c80970c0c5d74045802e1ada01fc007002e227201ecdaf1b3a0ad414e82b31aea36646bf91f105fa00fa017c059003100a67ac92d30252228c029801902be36bc1fc80c10252228c02980190f663e547c5815f1b5e00a474589a3060a008c98287570e4a0974736918f05fa045c86e947b00aa063a014c89d2a6e001c44e8f951f160164182815f112a00a42bc83d1079e030c0608e6d04aa4ad486784170a2a0132014c0071b5e225470d8e8b005e3e5400c853107f2030401c843f0af610140d787550e460fd47b892e91eca1fec1dc80451afa07cc076401980263a2400c8f891eae4b4c7c980291f2e1a4408c802b0f0a3cca014cf570ef200667ab8e1900263a249698f9300563e2400c802325a6004c7448f932566117496081311e41008e9698098803338d47cb400f802e001e00c80072542003c01b81b9012200f41bb8028801f001c030804f231a006405c85750096047421380b9000e01fc011843d005238b4170800f011604e2025c019023a001c030804b012200f44dd871b004610f428287631ffe389200cd13125a600f400381b901220064102843d02890246003808c801b19149784007800e008c2fe800d005255342f5800f01174f0ca6e4079844a02c2039cf2700cf01cc060806700f24d5c6cd407982020fb47944073803e039a033d3571e65016e1b980a906d5014604285c3148d00ce9c98705218e063a00fc05108a60d2408c8059003e140c1ea8413012e544c418401f8066014424584530792046401180170026044c1a4800b1552007c8ff814701f6033402d80ab00ce424c2848413115644ac03c84f880cf016435b80c7082641cc814405b887e016c93c866502a5007e554803300a2122c22981190046004c1a4801f090249e405980c680a304640118017069200cc00580510a12141421f8aa900ce018402780730902053a039c061009e005c27c84cd01164fb42fa816301b2053a033c0510a0a14245548119004610fc0c3801700260d2405e805d0ea601cc075811f03be03d424080c680a303240c381190226)) (q (ReplayFast.packedGroup 5 0x4a95879b0f1a00640058aaf235e177437481950dca2f445be8a1f010a303c3069298802300240008019032a004400d85790b86071200dc061005d00461ab801100162a82008c00100120e142bc800b045a0d0c50f928b03a100260048007004200e400882fd0049005e17e90b91366516c02e804900be021c3f840118052002c021835701021c340008195070a010403189430f461e743a387990ffe2bd403a8011005a039400b91c909ca048c91c83f502a10046000819500520d5c4a187a30e661e7c3c187d7095e47e416391fd27e60f340e180350f4e470c01f400980520004346800b0216007404d8042800f004401c8007003600040ca800b25020074004804309ba0ba406f401b800e000401481950102296c3b2817b001601dc0214011800207840ca80110102013452d930f0f3e1d840ce40118002004447287a1100e002c00a801900022ab42e18f091541004600082e9001609f400a8aad1535002613e80408003002450b8001268a002c4ee8069002200cc00c81c71441002600093450016276c0348a210752006a000ca210002002c27689da8003000400482f90061000602289e9010200cc00c8a0d000206b45034001801244540048767010201144f48a0d05da19cc01580091442008c1b08a1303ce283c00086c118b2011c50b9439096203c2023c71f1066440c8258124808b002418180318ece0022015d5590011008e00289f6801300cc00c8a2100d200244fb85c506aa00440cc400980d20204510800b13b604ac0118a170cca50e4015800905fa28344b184b1142500260408a2128720022015c069006628843858019050e27a2004c069025627744ed80330032288402c8a13096215e41c589630dca27a45068a071c9a23340048c4d1cbe28541e08a1904860ecc8034023801601a44ed808100460b849268025820a007c08d402380662884a0b879f00e2208c50d80e5143209e4509401d870a00a41ab806d02aa010a00dc0fd1435006621c800714250046005812a800b000c1128005016200c4008801300f2006a008c22527aa015a002c225002201e40708019008a004c00e8023000a225493380190d2a079c93440238026001444a9267003249ac3488044803b004411280a48023004c02c89aa800b004c1128005135620dc2a280f2800b0894070801300b2007400c8011046e0012008d087044a4bc44cc86651cd600646bf8023002247049628d9680230044112837306060be409a8001173e0082011ce6b002208940a1808306e60c0c17c813501aa00042e28020803b08943b380a4802b0154a838015004600ac00794dd0612023408b8013060e) (q (ReplayFast.packedGroup 4 0x40d388a2800b00040d38e71052a0aac7014001800a00040058043000e01a40429345001e1d9c181815f00a236aa002c05900d600140038069268a020438f800100523104387876700162abc0c8800916320154a9f816f17a230dc41982f901690026003920f00d100160038069241e001c03493450102002425880050af201347c34009800e01a43b3934508ba1994a1f920f03ce01447ca4005800e01a400480052a76019a004c0430052001c03493452872117433280010ece057c0428dae800f002400380150101002602c806b0011001e0008009032a004400d80071842002c55091d90f461ccc0134007803600440048007070a00040058019002e1ed414f4019870a000400c84952a4e0bac2484019804200742bc8001003206545fa8aa305d62bd406e835723b21d7c61686d30f4603948778c3107ea0a0a010c001095e37240e582eb17e9005e00580090032006c0008579013a0044346819505fa005c02d801d1b922a8c1ab91d90dca46bc3ce8bc70dd217743ff81710cda00ec616401d800230bc55383572a4d006e008868d0002002400383851632015461b84951b92096400b8c4480231a340008009070a004402a857900162abc00d822d0686287c10781d08037004400480550af200040048195003207142e380090e26) (ReplayFast.packedGroup 2 0x980031cf2001c002800900021de408c816d00e5002601b820d09064b4c08c804a800b001c6818001034e0c14002815f000a001c01b93570002069c1d592b5007a144c28a8d3d04aa0a3c1458eb102ae0b349e84007800e04640af81a7000200346ae4007803e0016002801f0126)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok29266 : (runProg 6 (evenMask 217) (s29266,get4 s29266 0) p29266).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H1_R1_H3_R1_H3_R1.H1 := by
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
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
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
  have Z260 := (m.upC 5 0 [7, 1, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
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
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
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
  have Z565 := (m.sepC 11 (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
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
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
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
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z734 := (m.upC 14 0 [12, 46] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
  have Z737 := (m.upC 14 0 [10, 46] (by decide))
  have Z741 := (m.lowC 14 0 [15, 12, 10, 6, 30, 46] (by decide))
  have Z747 := (m.upC 14 1 [12, 10] (by decide))
  have Z748 := (m.upC 14 1 [12, 6] (by decide))
  have Z749 := (m.upC 14 1 [12, 30] (by decide))
  have Z751 := (m.upC 14 1 [10, 6] (by decide))
  have Z752 := (m.upC 14 1 [10, 30] (by decide))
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
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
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
  have Z925 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z979 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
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
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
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
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1238 := (m.upC 24 0 [25, 26, 8] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1289 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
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
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1350 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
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
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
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
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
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
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1772 := (m.upC 34 0 [35, 38, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1932 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1938 := (m.upC 37 0 [39, 45, 53] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1944 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2037 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2139 := (m.upC 41 0 [40, 43, 57] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2148 := (m.upC 41 0 [43, 45, 57] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2155 := (m.upC 41 0 [45, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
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
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2331 := (m.upC 44 1 [45, 60, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2353 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2357 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2366 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2371 := (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2381 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2387 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2399 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2494 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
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
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2608 := (m.upC 50 0 [48, 58, 34] (by decide))
  have Z2609 := (m.upC 50 0 [48, 58, 18] (by decide))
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
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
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
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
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
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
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
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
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
  have Z2914 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2926 := (m.upC 56 0 [58, 48, 40] (by decide))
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
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2984 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2988 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z3005 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3014 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3037 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3042 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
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
  have Z3083 := (m.upC 59 0 [57, 63, 43] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3101 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3108 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3110 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3140 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3162 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3163 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3164 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3165 := (m.upC 60 1 [62, 52, 28] (by decide))
  have Z3166 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3175 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3182 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3202 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3240 := (m.upC 62 0 [60, 30] (by decide))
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
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3345 := (m.bitC 2 3 (by decide))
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
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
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
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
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
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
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
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3963 := (m.poolC true [55] [16, 32] 1 0 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3986 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3988 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3994 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z3996 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4000 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 44] [16] 1 0 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4048 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4198 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4214 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4242 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4244 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4250 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4252 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4258 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4260 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4272 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4274 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4282 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4284 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4286 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4288 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [21, 44] [16] 1 0 (by decide))
  have Z4302 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4304 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4310 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4312 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4330 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4338 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4342 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4343 := (m.poolC true [22, 41] [32] 0 0 (by decide))
  have Z4344 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4346 := (m.poolC true [22, 42] [16] 1 0 (by decide))
  have Z4348 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [22, 44] [16] 1 0 (by decide))
  have Z4358 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4362 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4372 := (m.poolC true [25, 26] [32] 0 1 (by decide))
  have Z4374 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4376 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4378 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4382 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4384 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4390 := (m.poolC true [25, 38] [16] 1 0 (by decide))
  have Z4392 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4394 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4396 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [25, 44] [16] 1 0 (by decide))
  have Z4404 := (m.poolC true [25, 44] [32] 0 1 (by decide))
  have Z4410 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4412 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4413 := (m.poolC true [25, 59] [16] 0 0 (by decide))
  have Z4414 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4415 := (m.poolC true [25, 59] [32] 0 0 (by decide))
  have Z4416 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4418 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4420 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4424 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4430 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4448 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [26, 44] [16] 1 0 (by decide))
  have Z4452 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4462 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4464 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4504 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 44] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [31, 44] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4552 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4558 := (m.poolC true [35, 38] [16] 1 0 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [35, 44] [16] 1 0 (by decide))
  have Z4572 := (m.poolC true [35, 44] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4588 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4622 := (m.poolC true [38, 41] [16] 1 0 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4630 := (m.poolC true [38, 44] [16] 1 0 (by decide))
  have Z4638 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4646 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4654 := (m.poolC true [41, 44] [16] 1 0 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4670 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4672 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4674 := (m.poolC true [42, 44] [16] 1 0 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [44, 55] [16] 1 0 (by decide))
  have Z4700 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [44, 61] [16] 1 0 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4728 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 25, 44] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 44, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 44, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [19, 44, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 44, 61] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z6046 := (m.poolC false [5, 23] [30] 1 0 (by decide))
  have Z6047 := (m.poolC false [5, 23] [46] 0 0 (by decide))
  have Z6065 := (m.poolC false [5, 34] [30] 0 0 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6083 := (m.poolC false [5, 43] [46] 0 0 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6114 := (m.poolC false [9, 23] [30] 1 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6143 := (m.poolC false [9, 39] [46] 0 0 (by decide))
  have Z6151 := (m.poolC false [9, 43] [46] 0 0 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6158 := (m.poolC false [9, 51] [30] 1 0 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6178 := (m.poolC false [17, 23] [30] 1 0 (by decide))
  have Z6199 := (m.poolC false [17, 34] [46] 0 0 (by decide))
  have Z6203 := (m.poolC false [17, 36] [46] 0 0 (by decide))
  have Z6207 := (m.poolC false [17, 39] [46] 0 0 (by decide))
  have Z6215 := (m.poolC false [17, 43] [46] 0 0 (by decide))
  have Z6223 := (m.poolC false [17, 51] [46] 0 0 (by decide))
  have Z6238 := (m.poolC false [18, 23] [30] 1 0 (by decide))
  have Z6350 := (m.poolC false [23, 24] [30] 1 0 (by decide))
  have Z6354 := (m.poolC false [23, 27] [30] 1 0 (by decide))
  have Z6362 := (m.poolC false [23, 33] [30] 1 0 (by decide))
  have Z6363 := (m.poolC false [23, 33] [46] 0 0 (by decide))
  have Z6366 := (m.poolC false [23, 34] [30] 1 0 (by decide))
  have Z6370 := (m.poolC false [23, 36] [30] 1 0 (by decide))
  have Z6371 := (m.poolC false [23, 36] [46] 0 0 (by decide))
  have Z6374 := (m.poolC false [23, 39] [30] 1 0 (by decide))
  have Z6375 := (m.poolC false [23, 39] [46] 0 0 (by decide))
  have Z6378 := (m.poolC false [23, 40] [30] 1 0 (by decide))
  have Z6382 := (m.poolC false [23, 43] [30] 1 0 (by decide))
  have Z6387 := (m.poolC false [23, 45] [46] 0 0 (by decide))
  have Z6390 := (m.poolC false [23, 51] [30] 1 0 (by decide))
  have Z6391 := (m.poolC false [23, 51] [46] 0 0 (by decide))
  have Z6394 := (m.poolC false [23, 53] [30] 1 0 (by decide))
  have Z6395 := (m.poolC false [23, 53] [46] 0 0 (by decide))
  have Z6398 := (m.poolC false [23, 57] [30] 1 0 (by decide))
  have Z6399 := (m.poolC false [23, 57] [46] 0 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6543 := (m.poolC false [33, 39] [46] 0 0 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6551 := (m.poolC false [33, 43] [46] 0 0 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6571 := (m.poolC false [34, 36] [46] 0 0 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6603 := (m.poolC false [36, 39] [46] 0 0 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6611 := (m.poolC false [36, 43] [46] 0 0 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6631 := (m.poolC false [39, 40] [46] 0 0 (by decide))
  have Z6635 := (m.poolC false [39, 43] [46] 0 0 (by decide))
  have Z6639 := (m.poolC false [39, 45] [46] 0 0 (by decide))
  have Z6647 := (m.poolC false [39, 53] [46] 0 0 (by decide))
  have Z6655 := (m.poolC false [40, 43] [46] 0 0 (by decide))
  have Z6662 := (m.poolC false [40, 51] [30] 1 0 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6675 := (m.poolC false [43, 45] [46] 0 0 (by decide))
  have Z6683 := (m.poolC false [43, 53] [46] 0 0 (by decide))
  have Z6690 := (m.poolC false [45, 51] [30] 1 0 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 23, 24] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 23, 40] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 24, 34] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 27, 40] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 29, 36] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 40] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 23, 40] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 24, 36] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 29, 36] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [17, 23, 40] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [17, 27, 40] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [17, 29, 36] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [18, 23, 24] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [18, 23, 40] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [20, 29, 43] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [20, 40, 51] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [20, 45, 51] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [23, 24, 33] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [23, 24, 51] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [23, 29, 36] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [23, 29, 40] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [23, 34, 40] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [23, 34, 57] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [23, 36, 40] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [23, 36, 45] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [23, 36, 57] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [23, 39, 40] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [23, 40, 45] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [23, 40, 51] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [23, 40, 53] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [23, 40, 57] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [23, 43, 57] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [23, 45, 57] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [24, 27, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [24, 27, 34] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [24, 27, 40] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [24, 33, 43] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [24, 40, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [24, 45, 51] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [27, 34, 40] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [27, 36, 40] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [27, 40, 51] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [27, 40, 53] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 40] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [29, 34, 57] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [29, 36, 57] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [29, 40, 43] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 40, 51] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 40, 43] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 53] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 40, 51] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [36, 40, 53] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 45, 53] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [39, 40, 51] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 57] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  intro h24 h34 h38 h68 h72 h76 h88 h90 h100 h102 h108 h112 h126
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u34 := negOk (f:=f) (i:=34) (fun eq => h34 ((cell (p:=z) (x:=33) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := posOk (f:=f) (i:=38) ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mpr h38)
  have u68 := posOk (f:=f) (i:=68) ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mpr h68)
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := (R u68 Z141 68)
  have u12 := (R u76 Z565 76)
  have u15 := Z724
  have u79 := Z725
  have u80 := (R u112 (R u79 (R u76 Z791 76) 79) 112)
  have u48 := (R u112 Z2454 112)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u111 := (R u127 (R u112 (R u79 Z2437 79) 112) 127)
  have good : Claims4 f s29266 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3826,(R Z7696 u34 34),(R u1 Z5 1)⟩,⟨(R Z1018 u88 88),(R Z4796 u72 72),(R Z1018 u88 88),(R Z1018 u88 88)⟩,⟨(R u38 Z1948 38),(R (R Z5522 u90 90) u100 100),(R u38 Z1948 38),(R u38 Z1948 38)⟩,⟨Z2871,Z7065,Z2871,Z2871⟩⟩,⟨⟨(R u38 Z260 38),Z4124,(R u38 Z260 38),(R u38 Z260 38)⟩,⟨Z1260,Z5076,Z1260,Z1260⟩,⟨Z2181,(R (R Z5671 u100 100) u126 126),Z2181,Z2181⟩,⟨(R u127 Z3056 127),(R (R Z7209 u24 24) u88 88),(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R u79 (R u76 Z539 76) 79),Z4344,(R u79 (R u76 Z539 76) 79),(R u79 (R u76 Z539 76) 79)⟩,⟨(R u76 Z1430 76),Z5215,(R u76 Z1430 76),(R u76 Z1430 76)⟩,⟨(R u112 Z2494 112),(R Z6151 u108 108),(R u112 Z2494 112),(R u112 Z2494 112)⟩,⟨(R u127 Z3259 127),(R Z7359 u34 34),(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨(R u15 Z737 15),Z4546,(R u15 Z737 15),(R u15 Z737 15)⟩,⟨(R u127 (R u79 Z1598 79) 127),(R Z5342 u100 100),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨Z2668,Z6904,Z2668,Z2668⟩,⟨Z3574,(R (R Z7555 u24 24) u88 88),Z3574,Z3574⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3859,(R Z7735 u34 34),(R u65 Z30 65)⟩,⟨Z1074,(R (R (R Z4825 u72 72) u90 90) u126 126),Z1074,Z1074⟩,⟨(R Z2027 u111 111),(R (R Z5543 u90 90) u100 100),(R Z2027 u111 111),(R Z2027 u111 111)⟩,⟨(R Z2910 u88 88),Z7098,(R Z2910 u88 88),(R Z2910 u88 88)⟩⟩,⟨⟨(R u15 Z309 15),Z4168,(R u15 Z309 15),(R u15 Z309 15)⟩,⟨Z1297,(R (R Z5105 u90 90) u100 100),Z1297,Z1297⟩,⟨(R (R Z2236 u108 108) u111 111),Z5741,(R (R Z2236 u108 108) u111 111),(R (R Z2236 u108 108) u111 111)⟩,⟨Z3097,Z7230,Z3097,Z3097⟩⟩,⟨⟨(R u15 Z621 15),(R Z4394 u90 90),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨Z1482,Z5244,Z1482,Z1482⟩,⟨(R u113 Z2533 113),(R (R Z6370 u24 24) u88 88),(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨Z3317,(R (R Z7499 u24 24) u88 88),Z3317,Z3317⟩⟩,⟨⟨(R u113 (R u65 Z853 65) 113),Z4630,(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z5379 u100 100),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u49 Z2701 49),(R (R Z6950 u24 24) u88 88),(R u49 Z2701 49),(R u49 Z2701 49)⟩,⟨Z3617,Z7572,Z3617,Z3617⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3885,(R (R Z7761 u34 34) u108 108),(R u65 Z70 65)⟩,⟨Z1109,(R (R Z4863 u72 72) u100 100),Z1109,Z1109⟩,⟨Z2083,(R (R Z5571 u90 90) u126 126),Z2083,Z2083⟩,⟨(R u113 Z2955 113),(R Z7129 u34 34),(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R u1 Z414 1),Z4246,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1350,(R Z5138 u100 100),Z1350,Z1350⟩,⟨Z2318,(R Z5786 u100 100),Z2318,Z2318⟩,⟨(R u63 Z3128 63),(R Z7249 u34 34),(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨Z669,(R Z4430 u100 100),Z669,Z669⟩,⟨Z1505,(R (R Z5276 u100 100) u126 126),Z1505,Z1505⟩,⟨(R u113 Z2570 113),(R (R Z6551 u34 34) u108 108),(R u113 Z2570 113),(R u113 Z2570 113)⟩,⟨Z3451,(R (R (R Z7517 u24 24) u88 88) u108 108),Z3451,Z3451⟩⟩,⟨⟨(R Z915 u90 90),Z4688,(R Z915 u90 90),(R Z915 u90 90)⟩,⟨(R Z1812 u100 100),(R Z5419 u90 90),(R Z1812 u100 100),(R Z1812 u100 100)⟩,⟨(R u38 Z2761 38),Z6989,(R u38 Z2761 38),(R u38 Z2761 38)⟩,⟨Z3683,Z7639,Z3683,Z3683⟩⟩⟩,⟨⟨⟨(R (R (R u68 Z190 68) u72 72) u100 100),(R Z4006 u72 72),(R Z7826 u108 108),(R (R (R u68 Z190 68) u72 72) u100 100)⟩,⟨(R Z1154 u24 24),(R Z4901 u72 72),(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨Z2140,(R Z5614 u100 100),Z2140,Z2140⟩,⟨(R Z3012 u126 126),(R (R Z7174 u24 24) u88 88),(R Z3012 u126 126),(R Z3012 u126 126)⟩⟩,⟨⟨Z478,Z4294,Z478,Z478⟩,⟨Z1394,Z5180,Z1394,Z1394⟩,⟨(R u38 Z2356 38),Z5854,(R u38 Z2356 38),(R u38 Z2356 38)⟩,⟨Z3203,(R (R Z7293 u24 24) u88 88),Z3203,Z3203⟩⟩,⟨⟨Z714,Z4502,Z714,Z714⟩,⟨Z1528,Z5320,Z1528,Z1528⟩,⟨(R u49 Z2610 49),Z6662,(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3510,(R (R Z7536 u24 24) u88 88),Z3510,Z3510⟩⟩,⟨⟨Z970,(R Z4761 u72 72),Z970,Z970⟩,⟨Z1913,(R Z5471 u100 100),Z1913,Z1913⟩,⟨(R u63 Z2815 63),Z7010,(R u63 Z2815 63),(R u63 Z2815 63)⟩,⟨Z3735,Z7670,Z3735,Z3735⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3830,Z7711,(R u1 Z18 1)⟩,⟨Z1048,(R Z4806 u72 72),Z1048,Z1048⟩,⟨Z1999,(R Z5527 u90 90),Z1999,Z1999⟩,⟨(R Z2883 u24 24),(R (R (R Z7085 u24 24) u34 34) u88 88),(R Z2883 u24 24),(R Z2883 u24 24)⟩⟩,⟨⟨(R u38 Z267 38),(R Z4134 u90 90),(R u38 Z267 38),(R u38 Z267 38)⟩,⟨(R Z1282 u90 90),Z5081,(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨(R Z2185 u108 108),Z5700,(R Z2185 u108 108),(R Z2185 u108 108)⟩,⟨(R u127 Z3063 127),(R (R Z7213 u24 24) u88 88),(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R u79 Z550 79),Z4358,(R u79 Z550 79),(R u79 Z550 79)⟩,⟨(R u76 Z1440 76),(R Z5224 u90 90),(R u76 Z1440 76),(R u76 Z1440 76)⟩,⟨(R u112 (R (R (R Z2505 u80 80) u108 108) u111 111) 112),(R (R Z6178 u24 24) u88 88),(R u112 (R (R (R Z2505 u80 80) u108 108) u111 111) 112),(R u112 (R (R (R Z2505 u80 80) u108 108) u111 111) 112)⟩,⟨(R u63 Z3265 63),(R (R Z7408 u24 24) u88 88),(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨(R u79 Z749 79),(R Z4560 u100 100),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨(R Z1628 u24 24),(R Z5353 u100 100),(R Z1628 u24 24),(R Z1628 u24 24)⟩,⟨Z2680,Z6908,Z2680,Z2680⟩,⟨Z3579,(R (R (R Z7559 u24 24) u88 88) u108 108),Z3579,Z3579⟩⟩⟩,⟨⟨⟨Z35,Z3866,(R Z7742 u34 34),Z35⟩,⟨Z1082,(R (R Z4837 u72 72) u126 126),Z1082,Z1082⟩,⟨(R u38 Z2031 38),(R (R Z5549 u90 90) u100 100),(R u38 Z2031 38),(R u38 Z2031 38)⟩,⟨(R u49 Z2920 49),Z7104,(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨(R u79 Z343 79),Z4180,(R u79 Z343 79),(R u79 Z343 79)⟩,⟨Z1301,(R Z5110 u90 90),Z1301,Z1301⟩,⟨(R Z2241 u111 111),(R Z5761 u100 100),(R Z2241 u111 111),(R Z2241 u111 111)⟩,⟨Z3108,Z7235,Z3108,Z3108⟩⟩,⟨⟨(R u15 Z632 15),(R Z4404 u90 90),(R u15 Z632 15),(R u15 Z632 15)⟩,⟨Z1492,Z5256,Z1492,Z1492⟩,⟨(R u113 Z2537 113),(R (R Z6378 u24 24) u88 88),(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3325,(R (R Z7504 u24 24) u88 88),Z3325,Z3325⟩⟩,⟨⟨Z875,(R Z4646 u126 126),Z875,Z875⟩,⟨(R (R Z1759 u100 100) u102 102),Z5394,(R (R Z1759 u100 100) u102 102),(R (R Z1759 u100 100) u102 102)⟩,⟨(R u113 Z2727 113),(R (R Z6955 u24 24) u88 88),(R u113 Z2727 113),(R u113 Z2727 113)⟩,⟨Z3642,(R Z7588 u34 34),Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R Z113 u4 4),(R Z3980 u72 72),(R Z7766 u34 34),(R Z113 u4 4)⟩,⟨Z1119,(R Z4876 u72 72),Z1119,Z1119⟩,⟨Z2107,(R Z5579 u90 90),Z2107,Z2107⟩,⟨Z2965,(R Z7134 u34 34),Z2965,Z2965⟩⟩,⟨⟨(R u65 Z437 65),(R Z4258 u90 90),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1369,(R Z5150 u100 100),Z1369,Z1369⟩,⟨Z2328,(R Z5822 u126 126),Z2328,Z2328⟩,⟨(R u127 Z3164 127),(R Z7254 u34 34),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨Z690,Z4458,Z690,Z690⟩,⟨Z1509,(R Z5297 u126 126),Z1509,Z1509⟩,⟨(R u113 Z2574 113),Z6587,(R u113 Z2574 113),(R u113 Z2574 113)⟩,⟨Z3458,(R (R Z7521 u24 24) u88 88),Z3458,Z3458⟩⟩,⟨⟨Z926,(R Z4706 u126 126),Z926,Z926⟩,⟨Z1817,(R Z5424 u90 90),Z1817,Z1817⟩,⟨(R u38 Z2770 38),(R Z6993 u34 34),(R u38 Z2770 38),(R u38 Z2770 38)⟩,⟨Z3697,(R Z7644 u34 34),Z3697,Z3697⟩⟩⟩,⟨⟨⟨(R u65 Z225 65),(R Z4018 u72 72),Z7841,(R u65 Z225 65)⟩,⟨Z1174,(R Z5059 u90 90),Z1174,Z1174⟩,⟨Z2152,Z5636,Z2152,Z2152⟩,⟨(R (R Z3016 u90 90) u126 126),Z7187,(R (R Z3016 u90 90) u126 126),(R (R Z3016 u90 90) u126 126)⟩⟩,⟨⟨(R Z483 u12 12),(R Z4310 u126 126),(R Z483 u12 12),(R Z483 u12 12)⟩,⟨Z1399,(R Z5192 u126 126),Z1399,Z1399⟩,⟨(R u38 Z2366 38),(R (R Z6046 u24 24) u88 88),(R u38 Z2366 38),(R u38 Z2366 38)⟩,⟨(R u63 Z3238 63),(R (R (R Z7310 u24 24) u34 34) u88 88),(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨(R Z718 u80 80),(R Z4512 u126 126),(R Z718 u80 80),(R Z718 u80 80)⟩,⟨(R Z1547 u90 90),(R Z5327 u90 90),(R Z1547 u90 90),(R Z1547 u90 90)⟩,⟨(R u113 Z2624 113),Z6690,(R u113 Z2624 113),(R u113 Z2624 113)⟩,⟨Z3528,(R (R Z7540 u24 24) u88 88),Z3528,Z3528⟩⟩,⟨⟨Z985,(R (R Z4770 u72 72) u90 90),Z985,Z985⟩,⟨(R Z1922 u102 102),Z5491,(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨(R u127 Z2834 127),Z7032,(R u127 Z2834 127),(R u127 Z2834 127)⟩,⟨Z3747,(R Z7678 u108 108),Z3747,Z3747⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3842,(R Z7724 u108 108),(R u65 Z22 65)⟩,⟨Z1057,(R (R Z4815 u72 72) u90 90),Z1057,Z1057⟩,⟨Z2006,(R (R Z5532 u90 90) u100 100),Z2006,Z2006⟩,⟨Z2891,(R (R Z7089 u24 24) u88 88),Z2891,Z2891⟩⟩,⟨⟨(R (R Z295 u72 72) u102 102),Z4142,(R (R Z295 u72 72) u102 102),(R (R Z295 u72 72) u102 102)⟩,⟨Z1287,Z5086,Z1287,Z1287⟩,⟨Z2191,(R Z5712 u100 100),Z2191,Z2191⟩,⟨Z3085,(R Z7217 u34 34),Z3085,Z3085⟩⟩,⟨⟨(R u79 Z557 79),(R Z4372 u90 90),(R u79 Z557 79),(R u79 Z557 79)⟩,⟨Z1468,(R Z5229 u90 90),Z1468,Z1468⟩,⟨(R u113 Z2525 113),(R Z6215 u108 108),(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨(R u63 Z3271 63),(R Z7452 u34 34),(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩,⟨⟨(R u15 Z760 15),(R Z4572 u100 100),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨Z1645,Z5366,Z1645,Z1645⟩,⟨Z2688,(R (R Z6932 u24 24) u88 88),Z2688,Z2688⟩,⟨Z3593,(R (R Z7563 u24 24) u88 88),Z3593,Z3593⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3875,(R Z7746 u34 34),(R u68 (R u65 Z62 65) 68)⟩,⟨Z1086,(R (R Z4849 u72 72) u100 100),Z1086,Z1086⟩,⟨Z2037,(R Z5561 u90 90),Z2037,Z2037⟩,⟨(R u49 Z2932 49),Z7117,(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨Z357,(R Z4188 u126 126),Z357,Z357⟩,⟨Z1305,Z5116,Z1305,Z1305⟩,⟨Z2256,(R Z5769 u100 100),Z2256,Z2256⟩,⟨(R Z3118 u108 108),Z7240,(R Z3118 u108 108),(R Z3118 u108 108)⟩⟩,⟨⟨(R u79 Z646 79),(R Z4414 u90 90),(R u79 Z646 79),(R u79 Z646 79)⟩,⟨Z1496,Z5266,Z1496,Z1496⟩,⟨(R u49 Z2542 49),(R (R Z6391 u24 24) u88 88),(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨Z3395,(R (R Z7509 u24 24) u88 88),Z3395,Z3395⟩⟩,⟨⟨Z888,Z4656,Z888,Z888⟩,⟨Z1765,(R Z5402 u126 126),Z1765,Z1765⟩,⟨(R u113 Z2738 113),Z6962,(R u113 Z2738 113),(R u113 Z2738 113)⟩,⟨Z3652,Z7604,Z3652,Z3652⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),(R Z3990 u72 72),(R Z7788 u108 108),(R u68 (R u65 Z118 65) 68)⟩,⟨(R Z1123 u88 88),(R Z4886 u72 72),(R Z1123 u88 88),(R Z1123 u88 88)⟩,⟨Z2116,(R (R Z5586 u90 90) u126 126),Z2116,Z2116⟩,⟨Z2984,Z7142,Z2984,Z2984⟩⟩,⟨⟨(R u65 Z447 65),Z4270,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1376,(R Z5155 u100 100),Z1376,Z1376⟩,⟨Z2339,Z5840,Z2339,Z2339⟩,⟨Z3182,Z7262,Z3182,Z3182⟩⟩,⟨⟨Z695,(R Z4468 u126 126),Z695,Z695⟩,⟨Z1513,Z5304,Z1513,Z1513⟩,⟨Z2593,(R Z6611 u108 108),Z2593,Z2593⟩,⟨Z3465,(R (R (R (R Z7526 u24 24) u34 34) u88 88) u108 108),Z3465,Z3465⟩⟩,⟨⟨Z950,(R Z4728 u126 126),Z950,Z950⟩,⟨Z1835,(R (R Z5430 u90 90) u126 126),Z1835,Z1835⟩,⟨(R (R Z2800 u102 102) u126 126),(R Z6997 u34 34),(R (R Z2800 u102 102) u126 126),(R (R Z2800 u102 102) u126 126)⟩,⟨Z3708,(R Z7650 u34 34),Z3708,Z3708⟩⟩⟩,⟨⟨⟨(R u65 Z233 65),(R Z4030 u72 72),Z7850,(R u65 Z233 65)⟩,⟨(R Z1180 u88 88),Z5066,(R Z1180 u88 88),(R Z1180 u88 88)⟩,⟨Z2167,(R Z5652 u126 126),Z2167,Z2167⟩,⟨(R u63 Z3024 63),Z7200,(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R u76 Z489 76),Z4318,(R u76 Z489 76),(R u76 Z489 76)⟩,⟨Z1407,Z5197,Z1407,Z1407⟩,⟨(R u112 Z2375 112),(R Z6083 u108 108),(R u112 Z2375 112),(R u112 Z2375 112)⟩,⟨(R u127 Z3248 127),(R (R Z7316 u24 24) u88 88),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨(R Z723 u80 80),Z4522,(R Z723 u80 80),(R Z723 u80 80)⟩,⟨(R (R Z1551 u90 90) u126 126),(R Z5332 u90 90),(R (R Z1551 u90 90) u126 126),(R (R Z1551 u90 90) u126 126)⟩,⟨(R u113 Z2635 113),Z6884,(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3540,(R (R Z7545 u24 24) u88 88),Z3540,Z3540⟩⟩,⟨⟨(R u68 Z999 68),(R Z4781 u72 72),(R u68 Z999 68),(R u68 Z999 68)⟩,⟨(R u38 Z1932 38),(R Z5510 u90 90),(R u38 Z1932 38),(R u38 Z1932 38)⟩,⟨(R u127 Z2846 127),Z7041,(R u127 Z2846 127),(R u127 Z2846 127)⟩,⟨Z3767,Z7686,Z3767,Z3767⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3849,Z7730,(R u65 Z26 65)⟩,⟨Z1069,(R (R Z4820 u72 72) u90 90),Z1069,Z1069⟩,⟨Z2013,(R Z5537 u90 90),Z2013,Z2013⟩,⟨Z2906,(R (R Z7093 u24 24) u88 88),Z2906,Z2906⟩⟩,⟨⟨(R (R Z299 u72 72) u102 102),(R Z4152 u100 100),(R (R Z299 u72 72) u102 102),(R (R Z299 u72 72) u102 102)⟩,⟨Z1293,(R Z5101 u126 126),Z1293,Z1293⟩,⟨Z2214,Z5732,Z2214,Z2214⟩,⟨Z3093,Z7224,Z3093,Z3093⟩⟩,⟨⟨(R u76 (R u68 Z605 68) 76),(R (R Z4382 u90 90) u100 100),(R u76 (R u68 Z605 68) 76),(R u76 (R u68 Z605 68) 76)⟩,⟨Z1478,(R (R Z5234 u90 90) u126 126),Z1478,Z1478⟩,⟨(R u113 Z2529 113),(R (R Z6354 u24 24) u88 88),(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨(R u127 Z3297 127),(R (R Z7490 u24 24) u88 88),(R u127 Z3297 127),(R u127 Z3297 127)⟩⟩,⟨⟨(R u49 (R u1 Z827 1) 49),(R (R Z4588 u100 100) u126 126),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨Z1659,(R Z5374 u100 100),Z1659,Z1659⟩,⟨(R Z2696 u100 100),(R (R Z6946 u24 24) u88 88),(R Z2696 u100 100),(R Z2696 u100 100)⟩,⟨Z3613,Z7567,Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3880,(R Z7753 u34 34),(R u65 Z66 65)⟩,⟨Z1096,(R (R Z4858 u72 72) u126 126),Z1096,Z1096⟩,⟨(R u38 Z2046 38),(R Z5566 u90 90),(R u38 Z2046 38),(R u38 Z2046 38)⟩,⟨(R u113 Z2946 113),Z7125,(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨(R Z377 u24 24),Z4210,(R Z377 u24 24),(R Z377 u24 24)⟩,⟨Z1310,Z5127,Z1310,Z1310⟩,⟨(R (R Z2268 u12 12) u48 48),(R Z5777 u100 100),(R (R Z2268 u12 12) u48 48),(R (R Z2268 u12 12) u48 48)⟩,⟨(R Z3122 u108 108),Z7245,(R Z3122 u108 108),(R Z3122 u108 108)⟩⟩,⟨⟨(R u79 Z657 79),(R (R Z4420 u90 90) u126 126),(R u79 Z657 79),(R u79 Z657 79)⟩,⟨Z1501,(R Z5271 u100 100),Z1501,Z1501⟩,⟨(R u49 Z2548 49),(R (R Z6399 u24 24) u88 88),(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨Z3413,(R (R Z7513 u24 24) u88 88),Z3413,Z3413⟩⟩,⟨⟨(R Z911 u90 90),(R Z4672 u126 126),(R Z911 u90 90),(R Z911 u90 90)⟩,⟨Z1788,Z5410,Z1788,Z1788⟩,⟨(R u113 Z2745 113),Z6980,(R u113 Z2745 113),(R u113 Z2745 113)⟩,⟨Z3672,Z7627,Z3672,Z3672⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z3998 u72 72),Z7806,(R u65 Z129 65)⟩,⟨Z1127,(R (R Z4893 u72 72) u126 126),Z1127,Z1127⟩,⟨Z2134,Z5606,Z2134,Z2134⟩,⟨Z2990,Z7160,Z2990,Z2990⟩⟩,⟨⟨Z455,Z4282,Z455,Z455⟩,⟨Z1389,Z5173,Z1389,Z1389⟩,⟨(R Z2345 u111 111),(R Z5846 u126 126),(R Z2345 u111 111),(R Z2345 u111 111)⟩,⟨Z3199,Z7277,Z3199,Z3199⟩⟩,⟨⟨Z704,Z4484,Z704,Z704⟩,⟨Z1517,(R Z5311 u126 126),Z1517,Z1517⟩,⟨(R u49 Z2598 49),(R Z6635 u108 108),(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3493,(R (R (R Z7530 u24 24) u34 34) u88 88),Z3493,Z3493⟩⟩,⟨⟨Z965,(R Z4752 u72 72),Z965,Z965⟩,⟨(R (R Z1844 u4 4) u34 34),Z5457,(R (R Z1844 u4 4) u34 34),(R (R Z1844 u4 4) u34 34)⟩,⟨(R (R Z2804 u102 102) u126 126),Z7001,(R (R Z2804 u102 102) u126 126),(R (R Z2804 u102 102) u126 126)⟩,⟨Z3725,Z7658,Z3725,Z3725⟩⟩⟩,⟨⟨⟨Z244,(R Z4042 u72 72),Z244,Z244⟩,⟨Z1238,(R Z5072 u126 126),Z1238,Z1238⟩,⟨Z2171,(R Z5662 u126 126),Z2171,Z2171⟩,⟨(R u127 Z3045 127),(R (R (R Z7205 u24 24) u34 34) u88 88),(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨(R Z510 u90 90),(R Z4330 u100 100),(R Z510 u90 90),(R Z510 u90 90)⟩,⟨(R u76 Z1426 76),Z5206,(R u76 Z1426 76),(R u76 Z1426 76)⟩,⟨(R (R Z2399 u102 102) u126 126),(R Z6131 u34 34),(R (R Z2399 u102 102) u126 126),(R (R Z2399 u102 102) u126 126)⟩,⟨(R u127 Z3253 127),Z7331,(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R u15 Z731 15),Z4534,(R u15 Z731 15),(R u15 Z731 15)⟩,⟨(R u63 (R u15 Z1572 15) 63),(R Z5337 u90 90),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨Z2664,(R Z6891 u34 34),Z2664,Z2664⟩,⟨Z3557,(R (R Z7550 u24 24) u88 88),Z3557,Z3557⟩⟩,⟨⟨(R u68 Z1010 68),(R Z4786 u72 72),(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨(R u38 Z1940 38),(R Z5515 u90 90),(R u38 Z1940 38),(R u38 Z1940 38)⟩,⟨(R u127 Z2852 127),Z7046,(R u127 Z2852 127),(R u127 Z2852 127)⟩,⟨Z3793,(R Z7691 u34 34),Z3793,Z3793⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3827,Z7701,(R u1 Z9 1)⟩,⟨Z1023,(R Z4797 u72 72),Z1023,Z1023⟩,⟨(R u38 (R Z1950 u34 34) 38),(R Z5524 u90 90),(R u38 (R Z1950 u34 34) 38),(R u38 (R Z1950 u34 34) 38)⟩,⟨Z2880,(R (R Z7082 u24 24) u88 88),Z2880,Z2880⟩⟩,⟨⟨Z261,Z4126,Z261,Z261⟩,⟨Z1273,Z5077,Z1273,Z1273⟩,⟨Z2182,Z5690,Z2182,Z2182⟩,⟨(R u127 Z3057 127),(R (R (R Z7210 u24 24) u88 88) u108 108),(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R u79 (R u76 Z543 76) 79),Z4346,(R u79 (R u76 Z543 76) 79),(R u79 (R u76 Z543 76) 79)⟩,⟨(R u76 Z1437 76),Z5220,(R u76 Z1437 76),(R u76 Z1437 76)⟩,⟨(R u112 (R (R (R Z2502 u80 80) u108 108) u111 111) 112),Z6155,(R u112 (R (R (R Z2502 u80 80) u108 108) u111 111) 112),(R u112 (R (R (R Z2502 u80 80) u108 108) u111 111) 112)⟩,⟨(R u127 Z3261 127),(R Z7389 u108 108),(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨(R u15 Z741 15),(R Z4550 u126 126),(R u15 Z741 15),(R u15 Z741 15)⟩,⟨(R u127 (R u79 Z1599 79) 127),Z5345,(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨Z2670,Z6905,Z2670,Z2670⟩,⟨Z3575,(R (R Z7556 u24 24) u88 88),Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3860,(R Z7739 u34 34),(R u65 Z31 65)⟩,⟨Z1075,(R Z4827 u72 72),Z1075,Z1075⟩,⟨(R Z2028 u111 111),(R (R Z5544 u90 90) u100 100),(R Z2028 u111 111),(R Z2028 u111 111)⟩,⟨(R Z2911 u88 88),Z7099,(R Z2911 u88 88),(R Z2911 u88 88)⟩⟩,⟨⟨(R u15 Z320 15),Z4170,(R u15 Z320 15),(R u15 Z320 15)⟩,⟨Z1298,(R Z5107 u90 90),Z1298,Z1298⟩,⟨(R (R Z2237 u108 108) u111 111),Z5750,(R (R Z2237 u108 108) u111 111),(R (R Z2237 u108 108) u111 111)⟩,⟨Z3099,Z7231,Z3099,Z3099⟩⟩,⟨⟨(R u15 Z622 15),(R Z4396 u90 90),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨Z1483,Z5245,Z1483,Z1483⟩,⟨(R u113 Z2534 113),(R (R Z6371 u24 24) u88 88),(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3318,(R (R Z7500 u24 24) u88 88),Z3318,Z3318⟩⟩,⟨⟨(R u113 (R u65 Z856 65) 113),Z4638,(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z5380 u100 100),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u49 Z2706 49),(R (R Z6951 u24 24) u88 88),(R u49 Z2706 49),(R u49 Z2706 49)⟩,⟨Z3618,Z7577,Z3618,Z3618⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3886,(R (R Z7762 u34 34) u108 108),(R u65 Z71 65)⟩,⟨Z1110,(R (R Z4865 u72 72) u100 100),Z1110,Z1110⟩,⟨Z2084,(R Z5574 u90 90),Z2084,Z2084⟩,⟨(R u113 Z2956 113),(R Z7131 u34 34),(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R u1 Z415 1),(R Z4250 u126 126),(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1361,Z5141,Z1361,Z1361⟩,⟨Z2319,(R (R Z5787 u100 100) u126 126),Z2319,Z2319⟩,⟨(R u63 Z3140 63),(R Z7251 u34 34),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨Z671,Z4448,Z671,Z671⟩,⟨Z1506,Z5290,Z1506,Z1506⟩,⟨(R u113 Z2571 113),(R Z6555 u34 34),(R u113 Z2571 113),(R u113 Z2571 113)⟩,⟨Z3452,(R (R Z7518 u24 24) u88 88),Z3452,Z3452⟩⟩,⟨⟨Z917,(R Z4692 u126 126),Z917,Z917⟩,⟨(R Z1813 u100 100),(R Z5420 u90 90),(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨(R u38 Z2767 38),Z6990,(R u38 Z2767 38),(R u38 Z2767 38)⟩,⟨Z3684,Z7640,Z3684,Z3684⟩⟩⟩,⟨⟨⟨(R u1 Z200 1),(R Z4008 u72 72),Z7827,(R u1 Z200 1)⟩,⟨Z1167,(R (R Z4902 u72 72) u126 126),Z1167,Z1167⟩,⟨Z2146,(R Z5615 u100 100),Z2146,Z2146⟩,⟨(R (R Z3013 u90 90) u126 126),Z7175,(R (R Z3013 u90 90) u126 126),(R (R Z3013 u90 90) u126 126)⟩⟩,⟨⟨(R Z480 u12 12),Z4302,(R Z480 u12 12),(R Z480 u12 12)⟩,⟨Z1395,(R Z5182 u126 126),Z1395,Z1395⟩,⟨(R u38 Z2357 38),(R Z5856 u126 126),(R u38 Z2357 38),(R u38 Z2357 38)⟩,⟨(R u63 Z3232 63),(R (R Z7307 u24 24) u88 88),(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨Z715,Z4504,Z715,Z715⟩,⟨Z1529,Z5321,Z1529,Z1529⟩,⟨(R u113 Z2621 113),Z6663,(R u113 Z2621 113),(R u113 Z2621 113)⟩,⟨Z3517,(R (R Z7537 u24 24) u88 88),Z3517,Z3517⟩⟩,⟨⟨Z972,(R Z4766 u72 72),Z972,Z972⟩,⟨(R Z1918 u102 102),Z5481,(R Z1918 u102 102),(R Z1918 u102 102)⟩,⟨(R u63 Z2820 63),Z7024,(R u63 Z2820 63),(R u63 Z2820 63)⟩,⟨Z3738,Z7672,Z3738,Z3738⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3831,Z7717,(R u65 Z19 65)⟩,⟨Z1051,(R (R Z4812 u72 72) u126 126),Z1051,Z1051⟩,⟨Z2001,(R Z5529 u90 90),Z2001,Z2001⟩,⟨(R Z2884 u24 24),(R (R Z7086 u24 24) u88 88),(R Z2884 u24 24),(R Z2884 u24 24)⟩⟩,⟨⟨Z281,(R Z4136 u90 90),Z281,Z281⟩,⟨(R Z1283 u90 90),Z5082,(R Z1283 u90 90),(R Z1283 u90 90)⟩,⟨(R Z2186 u108 108),(R Z5709 u100 100),(R Z2186 u108 108),(R Z2186 u108 108)⟩,⟨Z3068,(R (R Z7214 u24 24) u88 88),Z3068,Z3068⟩⟩,⟨⟨(R u79 Z551 79),Z4362,(R u79 Z551 79),(R u79 Z551 79)⟩,⟨(R Z1442 u90 90),(R (R Z5225 u90 90) u100 100),(R Z1442 u90 90),(R Z1442 u90 90)⟩,⟨(R u49 Z2511 49),Z6199,(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨(R u63 Z3266 63),(R (R Z7409 u24 24) u88 88),(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨(R u79 Z751 79),(R Z4564 u100 100),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨Z1629,Z5360,Z1629,Z1629⟩,⟨Z2682,(R Z6912 u108 108),Z2682,Z2682⟩,⟨Z3585,(R (R (R Z7560 u24 24) u88 88) u108 108),Z3585,Z3585⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3868,(R (R Z7743 u34 34) u108 108),(R u1 Z40 1)⟩,⟨Z1083,(R Z4842 u72 72),Z1083,Z1083⟩,⟨(R u38 Z2033 38),(R (R (R Z5550 u90 90) u100 100) u126 126),(R u38 Z2033 38),(R u38 Z2033 38)⟩,⟨(R u49 Z2921 49),Z7106,(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨(R u79 Z344 79),Z4182,(R u79 Z344 79),(R u79 Z344 79)⟩,⟨Z1302,(R Z5112 u90 90),Z1302,Z1302⟩,⟨Z2244,(R Z5765 u100 100),Z2244,Z2244⟩,⟨Z3110,Z7236,Z3110,Z3110⟩⟩,⟨⟨(R u15 Z633 15),(R Z4410 u90 90),(R u15 Z633 15),(R u15 Z633 15)⟩,⟨Z1493,(R Z5258 u100 100),Z1493,Z1493⟩,⟨(R u113 Z2538 113),(R (R (R Z6382 u24 24) u88 88) u108 108),(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨Z3345,(R (R Z7505 u24 24) u88 88),Z3345,Z3345⟩⟩,⟨⟨Z878,(R Z4648 u126 126),Z878,Z878⟩,⟨(R (R Z1760 u100 100) u102 102),Z5397,(R (R Z1760 u100 100) u102 102),(R (R Z1760 u100 100) u102 102)⟩,⟨(R u113 Z2731 113),(R (R Z6956 u24 24) u88 88),(R u113 Z2731 113),(R u113 Z2731 113)⟩,⟨Z3644,(R Z7591 u34 34),Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),(R Z3982 u72 72),(R Z7768 u34 34),(R u68 (R u65 Z115 65) 68)⟩,⟨Z1120,(R Z4880 u72 72),Z1120,Z1120⟩,⟨Z2110,(R (R Z5580 u90 90) u126 126),Z2110,Z2110⟩,⟨Z2977,(R Z7135 u34 34),Z2977,Z2977⟩⟩,⟨⟨(R u65 Z440 65),(R Z4260 u90 90),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1370,(R Z5151 u100 100),Z1370,Z1370⟩,⟨Z2329,Z5823,Z2329,Z2329⟩,⟨(R u127 Z3165 127),(R Z7255 u34 34),(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨Z691,Z4462,Z691,Z691⟩,⟨Z1510,Z5300,Z1510,Z1510⟩,⟨(R u113 Z2575 113),Z6595,(R u113 Z2575 113),(R u113 Z2575 113)⟩,⟨Z3460,(R (R (R Z7522 u24 24) u34 34) u88 88),Z3460,Z3460⟩⟩,⟨⟨Z941,(R Z4708 u126 126),Z941,Z941⟩,⟨Z1823,(R Z5425 u90 90),Z1823,Z1823⟩,⟨(R u38 Z2773 38),(R Z6994 u34 34),(R u38 Z2773 38),(R u38 Z2773 38)⟩,⟨Z3699,(R Z7646 u34 34),Z3699,Z3699⟩⟩⟩,⟨⟨⟨(R u65 Z226 65),(R Z4020 u72 72),(R Z7843 u108 108),(R u65 Z226 65)⟩,⟨(R Z1176 u88 88),Z5060,(R Z1176 u88 88),(R Z1176 u88 88)⟩,⟨Z2155,(R Z5637 u126 126),Z2155,Z2155⟩,⟨(R (R Z3017 u90 90) u126 126),(R (R Z7188 u24 24) u88 88),(R (R Z3017 u90 90) u126 126),(R (R Z3017 u90 90) u126 126)⟩⟩,⟨⟨Z484,(R Z4312 u126 126),Z484,Z484⟩,⟨Z1401,(R Z5194 u90 90),Z1401,Z1401⟩,⟨Z2367,(R (R Z6047 u24 24) u88 88),Z2367,Z2367⟩,⟨(R u63 Z3240 63),(R (R Z7313 u24 24) u88 88),(R u63 Z3240 63),(R u63 Z3240 63)⟩⟩,⟨⟨(R Z719 u80 80),(R Z4514 u100 100),(R Z719 u80 80),(R Z719 u80 80)⟩,⟨(R (R Z1548 u90 90) u126 126),(R Z5328 u90 90),(R (R Z1548 u90 90) u126 126),(R (R Z1548 u90 90) u126 126)⟩,⟨(R u113 Z2632 113),Z6691,(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3533,(R (R (R Z7541 u24 24) u88 88) u108 108),Z3533,Z3533⟩⟩,⟨⟨(R (R Z995 u4 4) u24 24),(R Z4771 u72 72),(R (R Z995 u4 4) u24 24),(R (R Z995 u4 4) u24 24)⟩,⟨Z1923,Z5492,Z1923,Z1923⟩,⟨(R u127 Z2837 127),Z7035,(R u127 Z2837 127),(R u127 Z2837 127)⟩,⟨Z3756,Z7682,Z3756,Z3756⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3843,(R Z7726 u108 108),(R u65 Z23 65)⟩,⟨Z1058,(R (R (R Z4816 u72 72) u90 90) u100 100),Z1058,Z1058⟩,⟨Z2007,(R Z5534 u90 90),Z2007,Z2007⟩,⟨Z2897,(R (R (R Z7090 u24 24) u88 88) u108 108),Z2897,Z2897⟩⟩,⟨⟨(R (R Z296 u72 72) u102 102),Z4144,(R (R Z296 u72 72) u102 102),(R (R Z296 u72 72) u102 102)⟩,⟨Z1289,(R Z5087 u126 126),Z1289,Z1289⟩,⟨Z2193,(R Z5714 u100 100),Z2193,Z2193⟩,⟨Z3086,Z7218,Z3086,Z3086⟩⟩,⟨⟨(R u76 (R u68 Z593 68) 76),(R Z4374 u90 90),(R u76 (R u68 Z593 68) 76),(R u76 (R u68 Z593 68) 76)⟩,⟨Z1469,(R Z5230 u90 90),Z1469,Z1469⟩,⟨(R u113 Z2526 113),Z6223,(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨(R u63 Z3273 63),Z7476,(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩,⟨⟨(R u15 Z761 15),(R Z4580 u100 100),(R u15 Z761 15),(R u15 Z761 15)⟩,⟨(R Z1655 u80 80),Z5370,(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨Z2691,Z6935,Z2691,Z2691⟩,⟨Z3594,(R (R Z7564 u24 24) u88 88),Z3594,Z3594⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3876,(R Z7747 u34 34),(R u68 (R u65 Z63 65) 68)⟩,⟨Z1093,(R Z4852 u72 72),Z1093,Z1093⟩,⟨Z2040,(R Z5563 u90 90),Z2040,Z2040⟩,⟨Z2935,(R Z7118 u34 34),Z2935,Z2935⟩⟩,⟨⟨(R (R Z374 u4 4) u24 24),Z4190,(R (R Z374 u4 4) u24 24),(R (R Z374 u4 4) u24 24)⟩,⟨Z1306,(R Z5117 u100 100),Z1306,Z1306⟩,⟨(R Z2263 u48 48),(R Z5771 u100 100),(R Z2263 u48 48),(R Z2263 u48 48)⟩,⟨Z3119,Z7241,Z3119,Z3119⟩⟩,⟨⟨(R u79 Z647 79),(R Z4415 u90 90),(R u79 Z647 79),(R u79 Z647 79)⟩,⟨Z1497,(R Z5267 u126 126),Z1497,Z1497⟩,⟨(R u49 Z2543 49),(R (R Z6394 u24 24) u88 88),(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨Z3397,(R (R Z7510 u24 24) u88 88),Z3397,Z3397⟩⟩,⟨⟨Z889,Z4664,Z889,Z889⟩,⟨Z1770,Z5405,Z1770,Z1770⟩,⟨(R u113 Z2739 113),(R Z6972 u34 34),(R u113 Z2739 113),(R u113 Z2739 113)⟩,⟨Z3653,Z7617,Z3653,Z3653⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z3992 u72 72),Z7791,(R u65 Z126 65)⟩,⟨(R Z1124 u88 88),(R Z4887 u72 72),(R Z1124 u88 88),(R Z1124 u88 88)⟩,⟨Z2130,(R Z5598 u100 100),Z2130,Z2130⟩,⟨Z2986,Z7144,Z2986,Z2986⟩⟩,⟨⟨(R u65 Z449 65),Z4272,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1381,(R (R Z5156 u100 100) u126 126),Z1381,Z1381⟩,⟨Z2340,Z5841,Z2340,Z2340⟩,⟨Z3194,Z7264,Z3194,Z3194⟩⟩,⟨⟨Z696,Z4470,Z696,Z696⟩,⟨Z1514,Z5305,Z1514,Z1514⟩,⟨Z2594,Z6615,Z2594,Z2594⟩,⟨Z3467,(R (R (R Z7527 u24 24) u34 34) u88 88),Z3467,Z3467⟩⟩,⟨⟨Z952,(R Z4730 u126 126),Z952,Z952⟩,⟨(R (R Z1840 u4 4) u34 34),Z5436,(R (R Z1840 u4 4) u34 34),(R (R Z1840 u4 4) u34 34)⟩,⟨(R Z2801 u126 126),(R Z6998 u34 34),(R Z2801 u126 126),(R Z2801 u126 126)⟩,⟨Z3710,(R Z7651 u34 34),Z3710,Z3710⟩⟩⟩,⟨⟨⟨(R u65 Z237 65),(R Z4032 u72 72),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1181,Z5068,Z1181,Z1181⟩,⟨Z2168,(R Z5653 u100 100),Z2168,Z2168⟩,⟨(R u63 Z3025 63),(R (R Z7202 u24 24) u88 88),(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R u76 Z496 76),Z4322,(R u76 Z496 76),(R u76 Z496 76)⟩,⟨Z1409,(R Z5198 u100 100),Z1409,Z1409⟩,⟨(R u112 Z2378 112),Z6087,(R u112 Z2378 112),(R u112 Z2378 112)⟩,⟨(R u127 Z3249 127),(R (R Z7317 u24 24) u88 88),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨(R u15 Z726 15),Z4524,(R u15 Z726 15),(R u15 Z726 15)⟩,⟨(R (R Z1552 u90 90) u126 126),(R Z5333 u90 90),(R (R Z1552 u90 90) u126 126),(R (R Z1552 u90 90) u126 126)⟩,⟨(R u113 Z2636 113),Z6885,(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3542,(R (R Z7546 u24 24) u88 88),Z3542,Z3542⟩⟩,⟨⟨(R u68 Z1004 68),(R Z4782 u72 72),(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨(R u38 Z1933 38),(R (R Z5511 u90 90) u100 100),(R u38 Z1933 38),(R u38 Z1933 38)⟩,⟨(R u127 Z2847 127),Z7042,(R u127 Z2847 127),(R u127 Z2847 127)⟩,⟨Z3771,(R Z7688 u34 34),Z3771,Z3771⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3854,Z7731,(R u65 Z27 65)⟩,⟨Z1070,(R (R Z4821 u72 72) u90 90),Z1070,Z1070⟩,⟨Z2016,(R Z5539 u90 90),Z2016,Z2016⟩,⟨(R Z2907 u88 88),(R (R Z7094 u24 24) u88 88),(R Z2907 u88 88),(R Z2907 u88 88)⟩⟩,⟨⟨Z300,Z4158,Z300,Z300⟩,⟨Z1294,(R Z5102 u90 90),Z1294,Z1294⟩,⟨Z2229,Z5735,Z2229,Z2229⟩,⟨Z3094,Z7226,Z3094,Z3094⟩⟩,⟨⟨(R (R (R u76 Z614 76) u80 80) u108 108),(R (R Z4384 u90 90) u100 100),(R (R (R u76 Z614 76) u80 80) u108 108),(R (R (R u76 Z614 76) u80 80) u108 108)⟩,⟨Z1479,Z5236,Z1479,Z1479⟩,⟨(R u113 Z2530 113),(R (R (R Z6362 u24 24) u34 34) u88 88),(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨(R u127 (R u112 Z3298 112) 127),(R (R (R Z7491 u24 24) u34 34) u88 88),(R u127 (R u112 Z3298 112) 127),(R u127 (R u112 Z3298 112) 127)⟩⟩,⟨⟨(R u49 (R u1 Z830 1) 49),Z4622,(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z5375 u100 100),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R Z2697 u100 100),(R (R Z6947 u24 24) u88 88),(R Z2697 u100 100),(R Z2697 u100 100)⟩,⟨Z3614,(R Z7568 u34 34),Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3881,(R (R Z7754 u34 34) u108 108),(R u65 Z67 65)⟩,⟨(R Z1100 u24 24),(R (R Z4860 u72 72) u100 100),(R Z1100 u24 24),(R Z1100 u24 24)⟩,⟨Z2049,(R Z5567 u90 90),Z2049,Z2049⟩,⟨(R u113 Z2947 113),Z7126,(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨(R (R Z378 u4 4) u24 24),(R Z4214 u100 100),(R (R Z378 u4 4) u24 24),(R (R Z378 u4 4) u24 24)⟩,⟨Z1311,(R Z5128 u100 100),Z1311,Z1311⟩,⟨Z2295,(R Z5780 u100 100),Z2295,Z2295⟩,⟨(R Z3123 u108 108),Z7246,(R Z3123 u108 108),(R Z3123 u108 108)⟩⟩,⟨⟨(R u79 Z658 79),Z4422,(R u79 Z658 79),(R u79 Z658 79)⟩,⟨Z1502,(R Z5272 u100 100),Z1502,Z1502⟩,⟨(R u49 Z2550 49),(R Z6539 u34 34),(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨Z3417,(R (R Z7514 u24 24) u88 88),Z3417,Z3417⟩⟩,⟨⟨(R Z912 u90 90),Z4674,(R Z912 u90 90),(R Z912 u90 90)⟩,⟨Z1789,Z5415,Z1789,Z1789⟩,⟨Z2750,(R Z6982 u34 34),Z2750,Z2750⟩,⟨Z3677,Z7631,Z3677,Z3677⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z4000 u72 72),Z7813,(R u65 Z130 65)⟩,⟨(R Z1128 u88 88),(R Z4895 u72 72),(R Z1128 u88 88),(R Z1128 u88 88)⟩,⟨Z2135,(R Z5607 u126 126),Z2135,Z2135⟩,⟨Z2991,Z7167,Z2991,Z2991⟩⟩,⟨⟨Z459,Z4284,Z459,Z459⟩,⟨Z1390,Z5175,Z1390,Z1390⟩,⟨(R Z2347 u111 111),Z5850,(R Z2347 u111 111),(R Z2347 u111 111)⟩,⟨Z3200,(R Z7284 u108 108),Z3200,Z3200⟩⟩,⟨⟨Z705,Z4488,Z705,Z705⟩,⟨Z1518,(R Z5312 u126 126),Z1518,Z1518⟩,⟨(R u49 Z2606 49),Z6639,(R u49 Z2606 49),(R u49 Z2606 49)⟩,⟨Z3495,(R (R Z7532 u24 24) u88 88),Z3495,Z3495⟩⟩,⟨⟨Z966,(R (R Z4754 u72 72) u90 90),Z966,Z966⟩,⟨Z1871,(R Z5465 u100 100),Z1871,Z1871⟩,⟨(R (R Z2805 u102 102) u126 126),Z7003,(R (R Z2805 u102 102) u126 126),(R (R Z2805 u102 102) u126 126)⟩,⟨Z3726,Z7661,Z3726,Z3726⟩⟩⟩,⟨⟨⟨Z247,(R Z4044 u72 72),Z247,Z247⟩,⟨Z1239,Z5073,Z1239,Z1239⟩,⟨Z2172,(R Z5665 u100 100),Z2172,Z2172⟩,⟨(R u127 Z3049 127),(R (R Z7206 u24 24) u88 88),(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨Z512,Z4338,Z512,Z512⟩,⟨Z1427,(R Z5207 u126 126),Z1427,Z1427⟩,⟨(R u63 (R u15 Z2417 15) 63),Z6135,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨(R u127 Z3254 127),Z7332,(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R u15 Z732 15),Z4536,(R u15 Z732 15),(R u15 Z732 15)⟩,⟨(R u63 (R u15 Z1573 15) 63),(R Z5338 u90 90),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨Z2665,Z6898,Z2665,Z2665⟩,⟨Z3563,(R (R Z7551 u24 24) u88 88),Z3563,Z3563⟩⟩,⟨⟨Z1011,(R Z4788 u72 72),Z1011,Z1011⟩,⟨(R u38 Z1944 38),(R Z5518 u90 90),(R u38 Z1944 38),(R u38 Z1944 38)⟩,⟨Z2855,Z7050,Z2855,Z2855⟩,⟨Z3794,(R (R Z7692 u34 34) u108 108),Z3794,Z3794⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3828,Z7703,(R u1 Z12 1)⟩,⟨Z1025,(R (R Z4798 u72 72) u126 126),Z1025,Z1025⟩,⟨Z1977,(R Z5525 u90 90),Z1977,Z1977⟩,⟨(R Z2881 u24 24),(R (R Z7083 u24 24) u88 88),(R Z2881 u24 24),(R Z2881 u24 24)⟩⟩,⟨⟨(R u38 Z262 38),Z4130,(R u38 Z262 38),(R u38 Z262 38)⟩,⟨Z1274,(R Z5078 u100 100),Z1274,Z1274⟩,⟨(R Z2183 u108 108),Z5691,(R Z2183 u108 108),(R Z2183 u108 108)⟩,⟨(R u127 Z3061 127),(R (R Z7211 u24 24) u88 88),(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R u79 (R u76 Z544 76) 79),Z4348,(R u79 (R u76 Z544 76) 79),(R u79 (R u76 Z544 76) 79)⟩,⟨Z1438,(R Z5222 u90 90),Z1438,Z1438⟩,⟨(R u112 (R (R (R Z2503 u80 80) u108 108) u111 111) 112),Z6158,(R u112 (R (R (R Z2503 u80 80) u108 108) u111 111) 112),(R u112 (R (R (R Z2503 u80 80) u108 108) u111 111) 112)⟩,⟨(R u127 (R Z3263 u111 111) 127),Z7396,(R u127 (R Z3263 u111 111) 127),(R u127 (R Z3263 u111 111) 127)⟩⟩,⟨⟨(R u79 Z747 79),(R Z4552 u126 126),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨Z1606,Z5349,Z1606,Z1606⟩,⟨Z2671,Z6906,Z2671,Z2671⟩,⟨Z3577,(R (R (R Z7557 u24 24) u88 88) u108 108),Z3577,Z3577⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3861,(R Z7740 u34 34),(R u65 Z32 65)⟩,⟨Z1076,(R Z4831 u72 72),Z1076,Z1076⟩,⟨(R Z2029 u111 111),(R (R Z5546 u90 90) u100 100),(R Z2029 u111 111),(R Z2029 u111 111)⟩,⟨Z2912,Z7100,Z2912,Z2912⟩⟩,⟨⟨(R u79 Z340 79),Z4172,(R u79 Z340 79),(R u79 Z340 79)⟩,⟨Z1299,(R Z5108 u90 90),Z1299,Z1299⟩,⟨(R (R Z2238 u108 108) u111 111),(R Z5751 u126 126),(R (R Z2238 u108 108) u111 111),(R (R Z2238 u108 108) u111 111)⟩,⟨Z3101,Z7232,Z3101,Z3101⟩⟩,⟨⟨(R u15 Z630 15),(R Z4400 u90 90),(R u15 Z630 15),(R u15 Z630 15)⟩,⟨Z1490,(R Z5248 u100 100),Z1490,Z1490⟩,⟨(R u113 Z2535 113),(R (R Z6374 u24 24) u88 88),(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨Z3320,(R (R Z7501 u24 24) u88 88),Z3320,Z3320⟩⟩,⟨⟨(R u113 (R u65 Z857 65) 113),Z4640,(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R Z5381 u100 100) u126 126),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u49 Z2707 49),(R (R Z6953 u24 24) u88 88),(R u49 Z2707 49),(R u49 Z2707 49)⟩,⟨Z3619,Z7581,Z3619,Z3619⟩⟩⟩,⟨⟨⟨Z88,Z3963,(R Z7763 u34 34),Z88⟩,⟨Z1111,(R (R Z4866 u72 72) u100 100),Z1111,Z1111⟩,⟨Z2089,(R (R Z5576 u90 90) u126 126),Z2089,Z2089⟩,⟨(R u113 Z2958 113),(R (R Z7132 u34 34) u108 108),(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R u1 Z426 1),(R Z4252 u126 126),(R u1 Z426 1),(R u1 Z426 1)⟩,⟨Z1364,Z5146,Z1364,Z1364⟩,⟨Z2326,(R (R Z5788 u100 100) u126 126),Z2326,Z2326⟩,⟨(R u127 Z3162 127),(R (R Z7252 u34 34) u108 108),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨Z688,Z4450,Z688,Z688⟩,⟨Z1507,Z5295,Z1507,Z1507⟩,⟨(R u113 Z2572 113),Z6571,(R u113 Z2572 113),(R u113 Z2572 113)⟩,⟨Z3455,(R (R Z7519 u24 24) u88 88),Z3455,Z3455⟩⟩,⟨⟨Z922,Z4698,Z922,Z922⟩,⟨(R Z1814 u100 100),(R (R Z5421 u90 90) u100 100),(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨Z2768,Z6991,Z2768,Z2768⟩,⟨Z3686,Z7642,Z3686,Z3686⟩⟩⟩,⟨⟨⟨(R u1 Z213 1),(R (R Z4010 u72 72) u100 100),Z7828,(R u1 Z213 1)⟩,⟨Z1168,(R (R Z4903 u72 72) u126 126),Z1168,Z1168⟩,⟨Z2148,(R (R Z5616 u100 100) u126 126),Z2148,Z2148⟩,⟨(R (R Z3014 u90 90) u126 126),Z7177,(R (R Z3014 u90 90) u126 126),(R (R Z3014 u90 90) u126 126)⟩⟩,⟨⟨(R Z481 u12 12),Z4304,(R Z481 u12 12),(R Z481 u12 12)⟩,⟨Z1396,Z5185,Z1396,Z1396⟩,⟨Z2358,(R Z5868 u126 126),Z2358,Z2358⟩,⟨(R u63 Z3233 63),(R (R Z7308 u24 24) u88 88),(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨Z716,Z4508,Z716,Z716⟩,⟨Z1534,Z5324,Z1534,Z1534⟩,⟨(R u113 Z2622 113),(R Z6675 u108 108),(R u113 Z2622 113),(R u113 Z2622 113)⟩,⟨Z3521,(R (R Z7538 u24 24) u88 88),Z3521,Z3521⟩⟩,⟨⟨Z974,(R (R Z4767 u72 72) u126 126),Z974,Z974⟩,⟨(R Z1919 u102 102),Z5488,(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨(R u63 Z2823 63),(R Z7028 u108 108),(R u63 Z2823 63),(R u63 Z2823 63)⟩,⟨Z3739,Z7675,Z3739,Z3739⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3832,(R Z7718 u108 108),(R u65 Z20 65)⟩,⟨Z1052,(R (R Z4813 u72 72) u90 90),Z1052,Z1052⟩,⟨Z2002,(R Z5530 u90 90),Z2002,Z2002⟩,⟨(R Z2885 u24 24),(R (R Z7087 u24 24) u88 88),(R Z2885 u24 24),(R Z2885 u24 24)⟩⟩,⟨⟨Z290,Z4138,Z290,Z290⟩,⟨(R Z1285 u90 90),Z5083,(R Z1285 u90 90),(R Z1285 u90 90)⟩,⟨(R Z2188 u108 108),(R Z5710 u100 100),(R Z2188 u108 108),(R Z2188 u108 108)⟩,⟨Z3071,Z7215,Z3071,Z3071⟩⟩,⟨⟨(R u79 Z555 79),Z4364,(R u79 Z555 79),(R u79 Z555 79)⟩,⟨Z1447,(R Z5227 u90 90),Z1447,Z1447⟩,⟨(R u49 Z2515 49),Z6203,(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨(R u63 Z3268 63),(R Z7439 u108 108),(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨(R u79 Z752 79),(R Z4568 u100 100),(R u79 Z752 79),(R u79 Z752 79)⟩,⟨(R Z1630 u24 24),(R Z5362 u126 126),(R Z1630 u24 24),(R Z1630 u24 24)⟩,⟨Z2684,Z6915,Z2684,Z2684⟩,⟨Z3589,(R (R Z7561 u24 24) u88 88),Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3873,(R Z7744 u34 34),(R u1 Z41 1)⟩,⟨Z1084,(R Z4847 u72 72),Z1084,Z1084⟩,⟨(R u38 Z2034 38),(R Z5559 u90 90),(R u38 Z2034 38),(R u38 Z2034 38)⟩,⟨(R u49 Z2926 49),Z7107,(R u49 Z2926 49),(R u49 Z2926 49)⟩⟩,⟨⟨(R u79 Z346 79),Z4184,(R u79 Z346 79),(R u79 Z346 79)⟩,⟨Z1303,(R Z5113 u90 90),Z1303,Z1303⟩,⟨Z2245,(R Z5766 u100 100),Z2245,Z2245⟩,⟨Z3112,Z7237,Z3112,Z3112⟩⟩,⟨⟨(R u15 Z634 15),(R Z4412 u90 90),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨Z1494,Z5261,Z1494,Z1494⟩,⟨(R u113 Z2540 113),(R (R Z6387 u24 24) u88 88),(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨Z3392,(R (R (R Z7507 u24 24) u88 88) u108 108),Z3392,Z3392⟩⟩,⟨⟨Z886,Z4652,Z886,Z886⟩,⟨(R (R Z1761 u100 100) u102 102),Z5400,(R (R Z1761 u100 100) u102 102),(R (R Z1761 u100 100) u102 102)⟩,⟨(R u113 Z2732 113),(R (R Z6957 u24 24) u88 88),(R u113 Z2732 113),(R u113 Z2732 113)⟩,⟨Z3647,(R (R Z7592 u34 34) u108 108),Z3647,Z3647⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),(R Z3986 u72 72),Z7774,(R u68 (R u65 Z116 65) 68)⟩,⟨Z1121,(R Z4881 u72 72),Z1121,Z1121⟩,⟨Z2112,(R Z5584 u90 90),Z2112,Z2112⟩,⟨Z2978,(R Z7136 u34 34),Z2978,Z2978⟩⟩,⟨⟨(R u65 Z441 65),Z4262,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1371,(R Z5152 u100 100),Z1371,Z1371⟩,⟨Z2330,(R Z5827 u126 126),Z2330,Z2330⟩,⟨(R u127 Z3166 127),(R Z7256 u34 34),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨Z692,Z4464,Z692,Z692⟩,⟨Z1511,Z5301,Z1511,Z1511⟩,⟨(R u113 Z2576 113),Z6603,(R u113 Z2576 113),(R u113 Z2576 113)⟩,⟨Z3462,(R (R (R Z7523 u24 24) u34 34) u88 88),Z3462,Z3462⟩⟩,⟨⟨Z948,Z4724,Z948,Z948⟩,⟨Z1824,(R Z5428 u90 90),Z1824,Z1824⟩,⟨Z2783,(R Z6995 u34 34),Z2783,Z2783⟩,⟨Z3703,(R (R Z7647 u34 34) u108 108),Z3703,Z3703⟩⟩⟩,⟨⟨⟨(R u65 Z227 65),(R Z4024 u72 72),(R Z7845 u108 108),(R u65 Z227 65)⟩,⟨(R Z1177 u88 88),Z5062,(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨(R Z2157 u34 34),Z5641,(R Z2157 u34 34),(R Z2157 u34 34)⟩,⟨Z3018,Z7191,Z3018,Z3018⟩⟩,⟨⟨(R Z485 u12 12),(R Z4314 u90 90),(R Z485 u12 12),(R Z485 u12 12)⟩,⟨Z1403,Z5195,Z1403,Z1403⟩,⟨(R u38 Z2368 38),Z6065,(R u38 Z2368 38),(R u38 Z2368 38)⟩,⟨(R u63 Z3241 63),(R (R Z7314 u24 24) u88 88),(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨(R Z720 u80 80),(R Z4515 u100 100),(R Z720 u80 80),(R Z720 u80 80)⟩,⟨(R (R Z1549 u90 90) u126 126),(R Z5329 u90 90),(R (R Z1549 u90 90) u126 126),(R (R Z1549 u90 90) u126 126)⟩,⟨(R u113 Z2633 113),Z6703,(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3534,(R (R Z7542 u24 24) u88 88),Z3534,Z3534⟩⟩,⟨⟨(R (R Z996 u4 4) u24 24),(R Z4773 u72 72),(R (R Z996 u4 4) u24 24),(R (R Z996 u4 4) u24 24)⟩,⟨(R u38 Z1927 38),(R Z5493 u126 126),(R u38 Z1927 38),(R u38 Z1927 38)⟩,⟨(R u127 Z2840 127),(R (R Z7039 u24 24) u88 88),(R u127 Z2840 127),(R u127 Z2840 127)⟩,⟨Z3763,Z7683,Z3763,Z3763⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3847,Z7727,(R u65 Z24 65)⟩,⟨Z1059,(R (R Z4818 u72 72) u90 90),Z1059,Z1059⟩,⟨Z2009,(R Z5535 u90 90),Z2009,Z2009⟩,⟨Z2899,(R (R Z7091 u24 24) u88 88),Z2899,Z2899⟩⟩,⟨⟨(R (R Z297 u72 72) u102 102),Z4146,(R (R Z297 u72 72) u102 102),(R (R Z297 u72 72) u102 102)⟩,⟨Z1290,(R Z5088 u90 90),Z1290,Z1290⟩,⟨Z2198,(R Z5715 u100 100),Z2198,Z2198⟩,⟨Z3087,Z7220,Z3087,Z3087⟩⟩,⟨⟨(R u76 Z594 76),(R Z4376 u90 90),(R u76 Z594 76),(R u76 Z594 76)⟩,⟨Z1470,(R Z5232 u90 90),Z1470,Z1470⟩,⟨(R u113 Z2527 113),(R (R Z6238 u24 24) u88 88),(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨(R u127 Z3295 127),Z7483,(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩,⟨⟨(R u15 Z766 15),(R Z4584 u100 100),(R u15 Z766 15),(R u15 Z766 15)⟩,⟨(R (R Z1656 u80 80) u88 88),Z5371,(R (R Z1656 u80 80) u88 88),(R (R Z1656 u80 80) u88 88)⟩,⟨(R Z2694 u100 100),(R Z6941 u108 108),(R Z2694 u100 100),(R Z2694 u100 100)⟩,⟨Z3595,(R (R Z7565 u24 24) u88 88),Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3878,(R (R Z7749 u34 34) u108 108),(R u68 (R u65 Z64 65) 68)⟩,⟨Z1094,(R Z4856 u72 72),Z1094,Z1094⟩,⟨(R u38 Z2042 38),(R Z5564 u90 90),(R u38 Z2042 38),(R u38 Z2042 38)⟩,⟨(R u113 Z2940 113),Z7120,(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨(R Z375 u4 4),(R Z4198 u90 90),(R Z375 u4 4),(R Z375 u4 4)⟩,⟨Z1307,Z5125,Z1307,Z1307⟩,⟨(R (R Z2264 u12 12) u48 48),(R Z5772 u100 100),(R (R Z2264 u12 12) u48 48),(R (R Z2264 u12 12) u48 48)⟩,⟨(R Z3120 u108 108),(R Z7243 u108 108),(R Z3120 u108 108),(R Z3120 u108 108)⟩⟩,⟨⟨(R u79 Z648 79),(R Z4416 u90 90),(R u79 Z648 79),(R u79 Z648 79)⟩,⟨Z1499,(R Z5269 u100 100),Z1499,Z1499⟩,⟨(R u49 Z2545 49),(R (R Z6395 u24 24) u88 88),(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨Z3399,(R (R Z7511 u24 24) u88 88),Z3399,Z3399⟩⟩,⟨⟨Z902,Z4668,Z902,Z902⟩,⟨Z1772,Z5406,Z1772,Z1772⟩,⟨(R u113 Z2743 113),Z6976,(R u113 Z2743 113),(R u113 Z2743 113)⟩,⟨Z3654,Z7620,Z3654,Z3654⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),(R (R Z3994 u72 72) u90 90),Z7792,(R u65 Z127 65)⟩,⟨(R Z1125 u88 88),(R (R Z4888 u72 72) u126 126),(R Z1125 u88 88),(R Z1125 u88 88)⟩,⟨Z2131,Z5601,Z2131,Z2131⟩,⟨Z2988,Z7155,Z2988,Z2988⟩⟩,⟨⟨(R u65 Z450 65),(R Z4274 u100 100),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1382,Z5170,Z1382,Z1382⟩,⟨(R Z2343 u111 111),(R Z5842 u126 126),(R Z2343 u111 111),(R Z2343 u111 111)⟩,⟨Z3195,Z7266,Z3195,Z3195⟩⟩,⟨⟨Z697,Z4472,Z697,Z697⟩,⟨Z1515,(R Z5306 u126 126),Z1515,Z1515⟩,⟨(R u49 Z2595 49),Z6619,(R u49 Z2595 49),(R u49 Z2595 49)⟩,⟨Z3488,(R (R (R Z7528 u24 24) u34 34) u88 88),Z3488,Z3488⟩⟩,⟨⟨Z961,(R Z4732 u126 126),Z961,Z961⟩,⟨(R (R Z1841 u4 4) u34 34),Z5447,(R (R Z1841 u4 4) u34 34),(R (R Z1841 u4 4) u34 34)⟩,⟨(R Z2802 u102 102),(R Z6999 u34 34),(R Z2802 u102 102),(R Z2802 u102 102)⟩,⟨Z3718,Z7652,Z3718,Z3718⟩⟩⟩,⟨⟨⟨(R u65 Z238 65),(R Z4038 u72 72),(R u65 Z238 65),(R u65 Z238 65)⟩,⟨Z1235,Z5070,Z1235,Z1235⟩,⟨Z2169,Z5656,Z2169,Z2169⟩,⟨(R u63 Z3037 63),(R (R Z7203 u24 24) u88 88),(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R u76 Z498 76),Z4326,(R u76 Z498 76),(R u76 Z498 76)⟩,⟨Z1412,Z5201,Z1412,Z1412⟩,⟨Z2381,Z6095,Z2381,Z2381⟩,⟨(R u127 Z3250 127),(R (R Z7318 u24 24) u88 88),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨(R u15 Z727 15),Z4528,(R u15 Z727 15),(R u15 Z727 15)⟩,⟨(R u63 (R u15 Z1563 15) 63),(R Z5334 u90 90),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨Z2645,(R (R Z6887 u24 24) u88 88),Z2645,Z2645⟩,⟨Z3543,(R (R (R Z7547 u24 24) u88 88) u108 108),Z3543,Z3543⟩⟩,⟨⟨Z1005,(R (R Z4783 u72 72) u126 126),Z1005,Z1005⟩,⟨(R u38 Z1934 38),(R Z5513 u90 90),(R u38 Z1934 38),(R u38 Z1934 38)⟩,⟨(R u127 Z2849 127),(R Z7043 u34 34),(R u127 Z2849 127),(R u127 Z2849 127)⟩,⟨Z3773,(R Z7689 u34 34),Z3773,Z3773⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3855,Z7732,(R u65 Z28 65)⟩,⟨Z1071,(R (R Z4823 u72 72) u90 90),Z1071,Z1071⟩,⟨(R Z2024 u111 111),(R Z5540 u90 90),(R Z2024 u111 111),(R Z2024 u111 111)⟩,⟨(R Z2908 u88 88),Z7096,(R Z2908 u88 88),(R Z2908 u88 88)⟩⟩,⟨⟨(R u15 Z302 15),Z4160,(R u15 Z302 15),(R u15 Z302 15)⟩,⟨Z1295,(R Z5103 u90 90),Z1295,Z1295⟩,⟨Z2230,Z5736,Z2230,Z2230⟩,⟨Z3095,Z7227,Z3095,Z3095⟩⟩,⟨⟨Z618,(R Z4390 u90 90),Z618,Z618⟩,⟨Z1480,(R Z5237 u100 100),Z1480,Z1480⟩,⟨(R u113 Z2531 113),(R (R (R Z6363 u24 24) u34 34) u88 88),(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨(R u127 Z3299 127),(R (R Z7494 u24 24) u88 88),(R u127 Z3299 127),(R u127 Z3299 127)⟩⟩,⟨⟨(R u49 (R u1 Z831 1) 49),Z4624,(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5376 u100 100),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R Z2698 u100 100),(R (R Z6948 u24 24) u88 88),(R Z2698 u100 100),(R Z2698 u100 100)⟩,⟨Z3615,Z7569,Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3882,(R Z7757 u34 34),(R u65 Z68 65)⟩,⟨(R Z1102 u24 24),(R (R Z4861 u72 72) u100 100),(R Z1102 u24 24),(R Z1102 u24 24)⟩,⟨(R u112 Z2064 112),(R Z5569 u90 90),(R u112 Z2064 112),(R u112 Z2064 112)⟩,⟨(R u113 Z2952 113),Z7127,(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R (R Z379 u4 4) u24 24),Z4242,(R (R Z379 u4 4) u24 24),(R (R Z379 u4 4) u24 24)⟩,⟨Z1341,Z5136,Z1341,Z1341⟩,⟨Z2300,(R Z5781 u100 100),Z2300,Z2300⟩,⟨Z3124,Z7247,Z3124,Z3124⟩⟩,⟨⟨(R u79 Z659 79),Z4424,(R u79 Z659 79),(R u79 Z659 79)⟩,⟨Z1503,(R Z5274 u100 100),Z1503,Z1503⟩,⟨(R u113 Z2568 113),(R Z6543 u34 34),(R u113 Z2568 113),(R u113 Z2568 113)⟩,⟨Z3418,(R (R Z7515 u24 24) u88 88),Z3418,Z3418⟩⟩,⟨⟨Z913,Z4676,Z913,Z913⟩,⟨Z1808,(R Z5416 u126 126),Z1808,Z1808⟩,⟨Z2753,Z6984,Z2753,Z2753⟩,⟨Z3680,(R Z7633 u34 34),Z3680,Z3680⟩⟩⟩,⟨⟨⟨(R u76 (R u68 Z175 68) 76),(R Z4002 u72 72),Z7820,(R u76 (R u68 Z175 68) 76)⟩,⟨Z1129,(R Z4896 u72 72),Z1129,Z1129⟩,⟨Z2136,(R Z5610 u100 100),Z2136,Z2136⟩,⟨Z2994,Z7171,Z2994,Z2994⟩⟩,⟨⟨Z465,Z4286,Z465,Z465⟩,⟨Z1392,Z5176,Z1392,Z1392⟩,⟨Z2348,(R Z5851 u126 126),Z2348,Z2348⟩,⟨Z3201,Z7289,Z3201,Z3201⟩⟩,⟨⟨Z706,Z4492,Z706,Z706⟩,⟨Z1519,(R Z5313 u90 90),Z1519,Z1519⟩,⟨(R u49 Z2608 49),Z6647,(R u49 Z2608 49),(R u49 Z2608 49)⟩,⟨Z3496,(R (R Z7533 u24 24) u88 88),Z3496,Z3496⟩⟩,⟨⟨Z967,(R Z4757 u72 72),Z967,Z967⟩,⟨(R u38 Z1873 38),(R Z5466 u100 100),(R u38 Z1873 38),(R u38 Z1873 38)⟩,⟨Z2806,(R Z7004 u108 108),Z2806,Z2806⟩,⟨Z3729,Z7665,Z3729,Z3729⟩⟩⟩,⟨⟨⟨Z249,(R (R Z4046 u72 72) u126 126),Z249,Z249⟩,⟨Z1248,(R Z5074 u90 90),Z1248,Z1248⟩,⟨Z2179,(R Z5669 u100 100),Z2179,Z2179⟩,⟨(R u127 Z3050 127),(R (R Z7207 u24 24) u88 88),(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨(R u15 Z524 15),Z4342,(R u15 Z524 15),(R u15 Z524 15)⟩,⟨(R u76 Z1428 76),(R Z5208 u90 90),(R u76 Z1428 76),(R u76 Z1428 76)⟩,⟨(R u63 (R u15 Z2420 15) 63),Z6139,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨(R u127 Z3256 127),Z7350,(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨(R u15 Z734 15),Z4542,(R u15 Z734 15),(R u15 Z734 15)⟩,⟨(R u127 (R u79 Z1589 79) 127),(R (R Z5339 u90 90) u126 126),(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨Z2666,Z6902,Z2666,Z2666⟩,⟨Z3566,(R (R Z7553 u24 24) u88 88),Z3566,Z3566⟩⟩,⟨⟨(R u68 Z1012 68),(R (R Z4789 u72 72) u100 100),(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨(R u38 (R Z1945 u34 34) 38),(R (R Z5520 u90 90) u126 126),(R u38 (R Z1945 u34 34) 38),(R u38 (R Z1945 u34 34) 38)⟩,⟨Z2859,Z7052,Z2859,Z2859⟩,⟨Z3797,(R Z7694 u34 34),Z3797,Z3797⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z3829,Z7704,(R u1 Z15 1)⟩,⟨Z1046,(R (R Z4799 u72 72) u90 90),Z1046,Z1046⟩,⟨Z1978,(R Z5526 u90 90),Z1978,Z1978⟩,⟨(R Z2882 u24 24),(R (R Z7084 u24 24) u88 88),(R Z2882 u24 24),(R Z2882 u24 24)⟩⟩,⟨⟨(R u38 Z263 38),Z4132,(R u38 Z263 38),(R u38 Z263 38)⟩,⟨Z1280,Z5080,Z1280,Z1280⟩,⟨(R Z2184 u108 108),(R Z5692 u126 126),(R Z2184 u108 108),(R Z2184 u108 108)⟩,⟨(R u127 Z3062 127),(R (R Z7212 u24 24) u88 88),(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R u79 (R u76 Z545 76) 79),Z4350,(R u79 (R u76 Z545 76) 79),(R u79 (R u76 Z545 76) 79)⟩,⟨(R u76 Z1439 76),(R Z5223 u90 90),(R u76 Z1439 76),(R u76 Z1439 76)⟩,⟨(R u112 (R (R Z2504 u80 80) u111 111) 112),Z6159,(R u112 (R (R Z2504 u80 80) u111 111) 112),(R u112 (R (R Z2504 u80 80) u111 111) 112)⟩,⟨Z3264,(R (R Z7400 u24 24) u88 88),Z3264,Z3264⟩⟩,⟨⟨(R u79 Z748 79),(R Z4558 u100 100),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R Z1627 u24 24),Z5352,(R Z1627 u24 24),(R Z1627 u24 24)⟩,⟨Z2678,(R Z6907 u34 34),Z2678,Z2678⟩,⟨Z3578,(R (R (R Z7558 u24 24) u88 88) u108 108),Z3578,Z3578⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3864,(R Z7741 u34 34),(R u65 Z34 65)⟩,⟨Z1081,(R Z4836 u72 72),Z1081,Z1081⟩,⟨Z2030,(R (R Z5548 u90 90) u100 100),Z2030,Z2030⟩,⟨(R u49 Z2914 49),Z7101,(R u49 Z2914 49),(R u49 Z2914 49)⟩⟩,⟨⟨(R u79 Z341 79),Z4178,(R u79 Z341 79),(R u79 Z341 79)⟩,⟨Z1300,(R Z5109 u90 90),Z1300,Z1300⟩,⟨(R (R Z2240 u108 108) u111 111),(R Z5752 u126 126),(R (R Z2240 u108 108) u111 111),(R (R Z2240 u108 108) u111 111)⟩,⟨Z3106,Z7234,Z3106,Z3106⟩⟩,⟨⟨(R u15 Z631 15),(R Z4402 u90 90),(R u15 Z631 15),(R u15 Z631 15)⟩,⟨Z1491,Z5255,Z1491,Z1491⟩,⟨(R u113 Z2536 113),(R (R Z6375 u24 24) u88 88),(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨Z3324,(R (R (R Z7502 u24 24) u34 34) u88 88),Z3324,Z3324⟩⟩,⟨⟨Z864,Z4644,Z864,Z864⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5391,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u49 Z2719 49),(R (R (R Z6954 u24 24) u88 88) u108 108),(R u49 Z2719 49),(R u49 Z2719 49)⟩,⟨Z3620,Z7587,Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z3978 u72 72),(R Z7764 u34 34),(R u1 Z104 1)⟩,⟨Z1112,(R (R (R Z4867 u72 72) u100 100) u126 126),Z1112,Z1112⟩,⟨Z2104,(R Z5578 u90 90),Z2104,Z2104⟩,⟨Z2961,(R Z7133 u34 34),Z2961,Z2961⟩⟩,⟨⟨(R u65 Z434 65),Z4254,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1366,(R Z5147 u126 126),Z1366,Z1366⟩,⟨Z2327,Z5821,Z2327,Z2327⟩,⟨(R u127 Z3163 127),(R Z7253 u34 34),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨Z689,Z4452,Z689,Z689⟩,⟨Z1508,Z5296,Z1508,Z1508⟩,⟨(R u113 Z2573 113),Z6579,(R u113 Z2573 113),(R u113 Z2573 113)⟩,⟨Z3456,(R (R Z7520 u24 24) u88 88),Z3456,Z3456⟩⟩,⟨⟨Z925,Z4700,Z925,Z925⟩,⟨(R Z1815 u100 100),(R Z5423 u90 90),(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨(R u38 Z2769 38),(R Z6992 u34 34),(R u38 Z2769 38),(R u38 Z2769 38)⟩,⟨Z3688,(R Z7643 u34 34),Z3688,Z3688⟩⟩⟩,⟨⟨⟨(R u65 Z221 65),(R (R Z4012 u72 72) u100 100),Z7831,(R u65 Z221 65)⟩,⟨Z1171,Z5057,Z1171,Z1171⟩,⟨Z2149,Z5635,Z2149,Z2149⟩,⟨(R Z3015 u90 90),(R Z7183 u108 108),(R Z3015 u90 90),(R Z3015 u90 90)⟩⟩,⟨⟨(R Z482 u12 12),Z4306,(R Z482 u12 12),(R Z482 u12 12)⟩,⟨Z1398,(R Z5186 u126 126),Z1398,Z1398⟩,⟨(R u38 Z2365 38),(R Z5872 u126 126),(R u38 Z2365 38),(R u38 Z2365 38)⟩,⟨(R u63 Z3234 63),(R (R Z7309 u24 24) u88 88),(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨Z717,(R Z4510 u126 126),Z717,Z717⟩,⟨Z1540,Z5325,Z1540,Z1540⟩,⟨(R u113 Z2623 113),(R Z6683 u108 108),(R u113 Z2623 113),(R u113 Z2623 113)⟩,⟨Z3525,(R (R Z7539 u24 24) u88 88),Z3525,Z3525⟩⟩,⟨⟨Z979,(R Z4768 u72 72),Z979,Z979⟩,⟨(R Z1920 u102 102),Z5489,(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨(R u63 Z2826 63),Z7031,(R u63 Z2826 63),(R u63 Z2826 63)⟩,⟨Z3741,Z7676,Z3741,Z3741⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3841,Z7720,(R u65 Z21 65)⟩,⟨Z1053,(R (R Z4814 u72 72) u90 90),Z1053,Z1053⟩,⟨Z2004,(R (R Z5531 u90 90) u126 126),Z2004,Z2004⟩,⟨Z2888,(R (R Z7088 u24 24) u88 88),Z2888,Z2888⟩⟩,⟨⟨(R Z294 u72 72),Z4140,(R Z294 u72 72),(R Z294 u72 72)⟩,⟨(R Z1286 u90 90),Z5085,(R Z1286 u90 90),(R Z1286 u90 90)⟩,⟨Z2189,(R Z5711 u100 100),Z2189,Z2189⟩,⟨Z3083,Z7216,Z3083,Z3083⟩⟩,⟨⟨(R u79 Z556 79),(R Z4366 u126 126),(R u79 Z556 79),(R u79 Z556 79)⟩,⟨Z1452,(R Z5228 u90 90),Z1452,Z1452⟩,⟨(R u49 Z2524 49),Z6207,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨(R u63 Z3269 63),Z7442,(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨(R (R (R u79 Z757 79) u80 80) u111 111),(R Z4570 u100 100),(R (R (R u79 Z757 79) u80 80) u111 111),(R (R (R u79 Z757 79) u80 80) u111 111)⟩,⟨(R Z1631 u24 24),(R Z5363 u100 100),(R Z1631 u24 24),(R Z1631 u24 24)⟩,⟨Z2686,(R (R Z6918 u24 24) u88 88),Z2686,Z2686⟩,⟨Z3591,(R (R Z7562 u24 24) u88 88),Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3874,(R Z7745 u34 34),(R u1 Z43 1)⟩,⟨Z1085,(R (R Z4848 u72 72) u126 126),Z1085,Z1085⟩,⟨Z2036,(R Z5560 u90 90),Z2036,Z2036⟩,⟨(R u49 Z2930 49),Z7115,(R u49 Z2930 49),(R u49 Z2930 49)⟩⟩,⟨⟨(R Z349 u72 72),(R Z4186 u126 126),(R Z349 u72 72),(R Z349 u72 72)⟩,⟨Z1304,(R (R Z5114 u90 90) u126 126),Z1304,Z1304⟩,⟨Z2250,(R (R Z5767 u100 100) u126 126),Z2250,Z2250⟩,⟨Z3115,(R Z7238 u34 34),Z3115,Z3115⟩⟩,⟨⟨(R u79 Z645 79),(R Z4413 u90 90),(R u79 Z645 79),(R u79 Z645 79)⟩,⟨Z1495,Z5265,Z1495,Z1495⟩,⟨Z2541,(R (R Z6390 u24 24) u88 88),Z2541,Z2541⟩,⟨Z3393,(R (R Z7508 u24 24) u88 88),Z3393,Z3393⟩⟩,⟨⟨Z887,Z4654,Z887,Z887⟩,⟨(R Z1763 u102 102),Z5401,(R Z1763 u102 102),(R Z1763 u102 102)⟩,⟨(R u113 Z2733 113),(R (R Z6958 u24 24) u88 88),(R u113 Z2733 113),(R u113 Z2733 113)⟩,⟨Z3649,(R Z7596 u34 34),Z3649,Z3649⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),(R Z3988 u72 72),Z7784,(R u68 (R u65 Z117 65) 68)⟩,⟨Z1122,(R (R Z4882 u72 72) u126 126),Z1122,Z1122⟩,⟨Z2113,(R (R Z5585 u90 90) u126 126),Z2113,Z2113⟩,⟨Z2981,Z7137,Z2981,Z2981⟩⟩,⟨⟨(R u65 Z446 65),Z4266,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1375,(R Z5154 u100 100),Z1375,Z1375⟩,⟨Z2331,Z5835,Z2331,Z2331⟩,⟨(R Z3175 u126 126),Z7257,(R Z3175 u126 126),(R Z3175 u126 126)⟩⟩,⟨⟨Z694,(R Z4466 u126 126),Z694,Z694⟩,⟨Z1512,(R Z5302 u126 126),Z1512,Z1512⟩,⟨(R u113 Z2577 113),Z6607,(R u113 Z2577 113),(R u113 Z2577 113)⟩,⟨Z3464,(R (R (R Z7524 u24 24) u34 34) u88 88),Z3464,Z3464⟩⟩,⟨⟨Z949,(R Z4726 u126 126),Z949,Z949⟩,⟨Z1826,(R Z5429 u90 90),Z1826,Z1826⟩,⟨Z2792,(R (R Z6996 u34 34) u108 108),Z2792,Z2792⟩,⟨Z3706,(R Z7648 u34 34),Z3706,Z3706⟩⟩⟩,⟨⟨⟨(R u65 Z232 65),(R Z4028 u72 72),(R Z7846 u108 108),(R u65 Z232 65)⟩,⟨(R Z1179 u88 88),(R Z5063 u100 100),(R Z1179 u88 88),(R Z1179 u88 88)⟩,⟨(R Z2161 u34 34),Z5650,(R Z2161 u34 34),(R Z2161 u34 34)⟩,⟨(R u63 Z3019 63),(R Z7197 u108 108),(R u63 Z3019 63),(R u63 Z3019 63)⟩⟩,⟨⟨(R u76 Z486 76),(R Z4316 u90 90),(R u76 Z486 76),(R u76 Z486 76)⟩,⟨Z1405,Z5196,Z1405,Z1405⟩,⟨(R Z2371 u48 48),Z6079,(R Z2371 u48 48),(R Z2371 u48 48)⟩,⟨(R u63 Z3247 63),(R (R (R Z7315 u24 24) u88 88) u108 108),(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨(R Z721 u80 80),(R Z4516 u100 100),(R Z721 u80 80),(R Z721 u80 80)⟩,⟨(R Z1550 u126 126),(R (R Z5330 u90 90) u100 100),(R Z1550 u126 126),(R Z1550 u126 126)⟩,⟨(R u113 Z2634 113),Z6706,(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3536,(R (R Z7543 u24 24) u88 88),Z3536,Z3536⟩⟩,⟨⟨Z998,(R (R Z4774 u72 72) u100 100),Z998,Z998⟩,⟨(R u38 Z1928 38),(R Z5509 u90 90),(R u38 Z1928 38),(R u38 Z1928 38)⟩,⟨(R u127 Z2841 127),Z7040,(R u127 Z2841 127),(R u127 Z2841 127)⟩,⟨Z3765,Z7684,Z3765,Z3765⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3848,Z7729,(R u65 Z25 65)⟩,⟨Z1063,(R (R Z4819 u72 72) u90 90),Z1063,Z1063⟩,⟨Z2010,(R Z5536 u90 90),Z2010,Z2010⟩,⟨Z2902,(R (R Z7092 u24 24) u88 88),Z2902,Z2902⟩⟩,⟨⟨(R Z298 u102 102),Z4148,(R Z298 u102 102),(R Z298 u102 102)⟩,⟨Z1292,Z5095,Z1292,Z1292⟩,⟨Z2212,(R (R Z5716 u100 100) u126 126),Z2212,Z2212⟩,⟨Z3091,Z7221,Z3091,Z3091⟩⟩,⟨⟨(R u76 (R u68 Z599 68) 76),(R Z4378 u90 90),(R u76 (R u68 Z599 68) 76),(R u76 (R u68 Z599 68) 76)⟩,⟨Z1471,(R Z5233 u90 90),Z1471,Z1471⟩,⟨(R u113 Z2528 113),(R (R Z6350 u24 24) u88 88),(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨(R u127 (R u112 Z3296 112) 127),(R (R Z7489 u24 24) u88 88),(R u127 (R u112 Z3296 112) 127),(R u127 (R u112 Z3296 112) 127)⟩⟩,⟨⟨(R u49 (R u1 Z821 1) 49),(R (R Z4586 u100 100) u126 126),(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨(R (R Z1657 u80 80) u88 88),(R Z5372 u126 126),(R (R Z1657 u80 80) u88 88),(R (R Z1657 u80 80) u88 88)⟩,⟨Z2695,Z6944,Z2695,Z2695⟩,⟨Z3596,(R (R Z7566 u24 24) u88 88),Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3879,(R Z7752 u34 34),(R u68 (R u65 Z65 65) 68)⟩,⟨Z1095,(R Z4857 u72 72),Z1095,Z1095⟩,⟨(R u38 Z2043 38),(R (R Z5565 u90 90) u126 126),(R u38 Z2043 38),(R u38 Z2043 38)⟩,⟨(R u113 Z2943 113),Z7121,(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨(R (R Z376 u4 4) u24 24),Z4202,(R (R Z376 u4 4) u24 24),(R (R Z376 u4 4) u24 24)⟩,⟨Z1308,(R Z5126 u126 126),Z1308,Z1308⟩,⟨(R (R Z2265 u12 12) u48 48),(R (R Z5773 u100 100) u126 126),(R (R Z2265 u12 12) u48 48),(R (R Z2265 u12 12) u48 48)⟩,⟨(R Z3121 u108 108),Z7244,(R Z3121 u108 108),(R Z3121 u108 108)⟩⟩,⟨⟨(R u79 Z656 79),(R (R Z4418 u90 90) u126 126),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨Z1500,(R Z5270 u100 100),Z1500,Z1500⟩,⟨(R u49 Z2546 49),(R (R Z6398 u24 24) u88 88),(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨Z3412,(R (R (R Z7512 u24 24) u34 34) u88 88),Z3412,Z3412⟩⟩,⟨⟨Z903,(R Z4670 u126 126),Z903,Z903⟩,⟨Z1786,Z5409,Z1786,Z1786⟩,⟨(R u113 Z2744 113),Z6979,(R u113 Z2744 113),(R u113 Z2744 113)⟩,⟨Z3660,Z7622,Z3660,Z3660⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),(R (R Z3996 u72 72) u90 90),Z7795,(R u65 Z128 65)⟩,⟨(R Z1126 u88 88),(R Z4891 u72 72),(R Z1126 u88 88),(R Z1126 u88 88)⟩,⟨Z2133,Z5605,Z2133,Z2133⟩,⟨Z2989,Z7157,Z2989,Z2989⟩⟩,⟨⟨(R u65 Z452 65),(R Z4276 u100 100),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1388,(R Z5171 u126 126),Z1388,Z1388⟩,⟨(R Z2344 u111 111),Z5844,(R Z2344 u111 111),(R Z2344 u111 111)⟩,⟨Z3198,Z7275,Z3198,Z3198⟩⟩,⟨⟨Z702,(R Z4476 u100 100),Z702,Z702⟩,⟨Z1516,Z5310,Z1516,Z1516⟩,⟨(R u49 Z2597 49),Z6631,(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3489,(R (R (R Z7529 u24 24) u34 34) u88 88),Z3489,Z3489⟩⟩,⟨⟨Z964,(R Z4751 u72 72),Z964,Z964⟩,⟨(R Z1843 u4 4),(R Z5454 u100 100),(R Z1843 u4 4),(R Z1843 u4 4)⟩,⟨(R (R Z2803 u102 102) u126 126),(R Z7000 u34 34),(R (R Z2803 u102 102) u126 126),(R (R Z2803 u102 102) u126 126)⟩,⟨Z3719,Z7654,Z3719,Z3719⟩⟩⟩,⟨⟨⟨(R u65 Z239 65),(R Z4040 u72 72),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1236,Z5071,Z1236,Z1236⟩,⟨Z2170,Z5660,Z2170,Z2170⟩,⟨Z3042,(R (R Z7204 u24 24) u88 88),Z3042,Z3042⟩⟩,⟨⟨(R u76 Z500 76),Z4328,(R u76 Z500 76),(R u76 Z500 76)⟩,⟨(R Z1418 u12 12),Z5205,(R Z1418 u12 12),(R Z1418 u12 12)⟩,⟨(R u112 Z2387 112),(R (R Z6114 u24 24) u88 88),(R u112 Z2387 112),(R u112 Z2387 112)⟩,⟨(R u127 Z3252 127),(R (R Z7319 u24 24) u88 88),(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨(R u15 Z728 15),Z4532,(R u15 Z728 15),(R u15 Z728 15)⟩,⟨(R u63 (R u15 Z1569 15) 63),(R Z5335 u90 90),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨Z2647,Z6890,Z2647,Z2647⟩,⟨Z3553,(R (R Z7549 u24 24) u88 88),Z3553,Z3553⟩⟩,⟨⟨(R u68 Z1006 68),(R (R Z4785 u72 72) u90 90),(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨(R u38 Z1938 38),(R Z5514 u90 90),(R u38 Z1938 38),(R u38 Z1938 38)⟩,⟨(R u127 Z2850 127),Z7044,(R u127 Z2850 127),(R u127 Z2850 127)⟩,⟨Z3774,(R Z7690 u34 34),Z3774,Z3774⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3858,(R Z7733 u34 34),(R u65 Z29 65)⟩,⟨Z1072,(R (R Z4824 u72 72) u90 90),Z1072,Z1072⟩,⟨(R Z2025 u111 111),(R (R Z5541 u90 90) u126 126),(R Z2025 u111 111),(R Z2025 u111 111)⟩,⟨(R Z2909 u88 88),(R Z7097 u34 34),(R Z2909 u88 88),(R Z2909 u88 88)⟩⟩,⟨⟨(R u15 Z308 15),Z4164,(R u15 Z308 15),(R u15 Z308 15)⟩,⟨Z1296,(R Z5104 u90 90),Z1296,Z1296⟩,⟨Z2235,(R Z5737 u126 126),Z2235,Z2235⟩,⟨Z3096,Z7229,Z3096,Z3096⟩⟩,⟨⟨(R u15 Z619 15),(R Z4392 u90 90),(R u15 Z619 15),(R u15 Z619 15)⟩,⟨Z1481,Z5240,Z1481,Z1481⟩,⟨(R u113 Z2532 113),(R (R Z6366 u24 24) u88 88),(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨(R u127 (R u112 Z3300 112) 127),(R (R Z7498 u24 24) u88 88),(R u127 (R u112 Z3300 112) 127),(R u127 (R u112 Z3300 112) 127)⟩⟩,⟨⟨(R u113 (R u65 Z847 65) 113),Z4628,(R u113 (R u65 Z847 65) 113),(R u113 (R u65 Z847 65) 113)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z5377 u100 100),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R Z2699 u100 100),(R (R (R Z6949 u24 24) u34 34) u88 88),(R Z2699 u100 100),(R Z2699 u100 100)⟩,⟨Z3616,Z7571,Z3616,Z3616⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3884,(R Z7758 u34 34),(R u65 Z69 65)⟩,⟨Z1107,(R (R Z4862 u72 72) u100 100),Z1107,Z1107⟩,⟨(R (R (R Z2079 u72 72) u100 100) u102 102),(R Z5570 u90 90),(R (R (R Z2079 u72 72) u100 100) u102 102),(R (R (R Z2079 u72 72) u100 100) u102 102)⟩,⟨(R u113 Z2953 113),(R Z7128 u34 34),(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨Z406,Z4244,Z406,Z406⟩,⟨Z1343,(R Z5137 u126 126),Z1343,Z1343⟩,⟨Z2316,(R (R Z5782 u100 100) u126 126),Z2316,Z2316⟩,⟨(R u63 Z3127 63),(R Z7248 u34 34),(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R u79 Z660 79),Z4426,(R u79 Z660 79),(R u79 Z660 79)⟩,⟨Z1504,(R Z5275 u100 100),Z1504,Z1504⟩,⟨(R u113 Z2569 113),(R Z6547 u34 34),(R u113 Z2569 113),(R u113 Z2569 113)⟩,⟨Z3420,(R (R Z7516 u24 24) u88 88),Z3420,Z3420⟩⟩,⟨⟨(R Z914 u90 90),Z4684,(R Z914 u90 90),(R Z914 u90 90)⟩,⟨Z1810,(R Z5417 u126 126),Z1810,Z1810⟩,⟨Z2755,(R Z6987 u108 108),Z2755,Z2755⟩,⟨Z3682,(R Z7638 u108 108),Z3682,Z3682⟩⟩⟩,⟨⟨⟨(R u76 (R u68 Z181 68) 76),(R Z4004 u72 72),(R Z7824 u108 108),(R u76 (R u68 Z181 68) 76)⟩,⟨(R Z1153 u24 24),(R (R Z4897 u72 72) u126 126),(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨Z2139,(R Z5611 u100 100),Z2139,Z2139⟩,⟨Z3005,Z7172,Z3005,Z3005⟩⟩,⟨⟨Z476,Z4288,Z476,Z476⟩,⟨Z1393,(R Z5177 u126 126),Z1393,Z1393⟩,⟨(R u38 Z2353 38),(R Z5852 u126 126),(R u38 Z2353 38),(R u38 Z2353 38)⟩,⟨Z3202,Z7291,Z3202,Z3202⟩⟩,⟨⟨Z707,Z4496,Z707,Z707⟩,⟨Z1520,(R Z5317 u100 100),Z1520,Z1520⟩,⟨(R u49 Z2609 49),(R Z6655 u108 108),(R u49 Z2609 49),(R u49 Z2609 49)⟩,⟨Z3505,(R (R Z7535 u24 24) u88 88),Z3505,Z3505⟩⟩,⟨⟨Z969,(R (R Z4758 u72 72) u100 100),Z969,Z969⟩,⟨Z1912,(R Z5470 u100 100),Z1912,Z1912⟩,⟨(R u63 Z2814 63),Z7008,(R u63 Z2814 63),(R u63 Z2814 63)⟩,⟨Z3733,(R Z7668 u108 108),Z3733,Z3733⟩⟩⟩,⟨⟨⟨Z258,(R (R Z4048 u72 72) u126 126),Z258,Z258⟩,⟨Z1259,Z5075,Z1259,Z1259⟩,⟨Z2180,(R Z5670 u100 100),Z2180,Z2180⟩,⟨(R u127 Z3051 127),(R (R Z7208 u24 24) u88 88),(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R u15 Z531 15),Z4343,(R u15 Z531 15),(R u15 Z531 15)⟩,⟨Z1429,(R Z5212 u100 100),Z1429,Z1429⟩,⟨(R u63 (R u15 Z2421 15) 63),Z6143,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨(R u127 Z3257 127),Z7352,(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R u15 Z735 15),Z4544,(R u15 Z735 15),(R u15 Z735 15)⟩,⟨(R u127 (R u79 Z1595 79) 127),Z5341,(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨Z2667,(R (R Z6903 u24 24) u88 88),Z2667,Z2667⟩,⟨Z3572,(R (R Z7554 u24 24) u88 88),Z3572,Z3572⟩⟩,⟨⟨(R u68 Z1016 68),(R Z4792 u72 72),(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨(R u38 (R Z1946 u34 34) 38),(R Z5521 u90 90),(R u38 (R Z1946 u34 34) 38),(R u38 (R Z1946 u34 34) 38)⟩,⟨Z2860,(R (R Z7054 u24 24) u88 88),Z2860,Z2860⟩,⟨Z3823,(R Z7695 u34 34),Z3823,Z3823⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p29266 ok29266)
