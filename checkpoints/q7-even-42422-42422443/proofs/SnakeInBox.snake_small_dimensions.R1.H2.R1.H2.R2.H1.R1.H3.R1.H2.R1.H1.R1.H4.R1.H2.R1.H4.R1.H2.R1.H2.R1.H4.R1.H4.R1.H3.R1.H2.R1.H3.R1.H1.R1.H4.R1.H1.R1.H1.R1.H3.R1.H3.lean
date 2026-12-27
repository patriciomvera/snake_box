import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H1_R1_H4_R1_H1_R1_H1_R1_H3_R1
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
private def s38249 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3457327) (lf 13153894436) (lf 90117)) (node (lf 100617059360903) (lf 109962102538312) (lf 9003002015344788996178) (lf 100617059360903)) (node (lf 119310502109321) (lf 8855337974269622157364) (lf 119310502109321) (lf 119310502109321)) (node (lf 7047274535) (lf 16376389748) (lf 7047274535) (lf 7047274535))) (node (node (lf 11476770955) (lf 3408225) (lf 1098969576328626214) (lf 11476770955)) (node (lf 131954281660560) (lf 783705508053106704) (lf 131954281660560) (lf 131954281660560)) (node (lf 131405532717255) (lf 900822188109135930) (lf 131405532717255) (lf 131405532717255)) (node (lf 7584211051) (lf 9002893888271801679880) (lf 7584211051) (lf 7584211051))) (node (node (lf 12013723795) (lf 1080953530431176720) (lf 8117540267814424346674) (lf 12013723795)) (node (lf 7010591510958326464662) (lf 7084360458003596869660) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 8120901719) (lf 1080973869785677896) (lf 8120901719) (lf 8120901719)) (node (lf 8121147507) (lf 118756651761676) (lf 8121147507) (lf 8121147507))) (node (node (lf 85837127663781805736280076) (lf 107214464286772) (lf 111063828348996) (lf 85837127663781805736280076)) (node (lf 11806492703664705568800) (lf 810743598760230958) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 123160135041180) (lf 129755190755348) (lf 123160135041180) (lf 123160135041180)) (node (lf 2023663) (lf 13288128532) (lf 2023663) (lf 2023663)))) (node (node (node (lf 1335435) (lf 3277117) (lf 14496235556) (lf 1335435)) (node (lf 7046897701) (lf 1080977171206242382) (lf 7046897701) (lf 7046897701)) (node (lf 99740291233316286277107722) (lf 8265105214304626065460) (lf 99740291233316286277107722) (lf 99740291233316286277107722)) (node (lf 7584161893) (lf 990866690986377224) (lf 7584161893) (lf 7584161893))) (node (node (lf 10537246859) (lf 3285391) (lf 8707836071577133973542) (lf 10537246859)) (node (lf 133603213615283) (lf 7084387473004291375120) (lf 133603213615283) (lf 133603213615283)) (node (lf 1089990970954113218) (lf 900825486644019264) (lf 1089990970954113218) (lf 1089990970954113218)) (node (lf 16040714415) (lf 9003001974662858768392) (lf 16040714415) (lf 16040714415))) (node (node (lf 1761431) (lf 918823944650850332) (lf 8707746009480191049784) (lf 1761431)) (node (lf 106115288719541) (lf 8264979100320919928860) (lf 106115288719541) (lf 106115288719541)) (node (lf 104576584825608357357961290) (lf 1080977168588996686) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 66528305946681) (lf 4026826772) (lf 66528305946681) (lf 66528305946681))) (node (node (lf 221199) (lf 100066497855542) (lf 8560262135479863541828) (lf 221199)) (node (lf 125907840344261) (lf 864786794288775214) (lf 125907840344261) (lf 125907840344261)) (node (lf 123709890961569) (lf 134153237332004) (lf 123709890961569) (lf 123709890961569)) (node (lf 17248952545) (lf 1098997064119549972) (lf 17248952545) (lf 17248952545)))) (node (node (node (lf 13221568645) (lf 3227975) (lf 1062977062656868388) (lf 13221568645)) (node (lf 15772115115) (lf 119857707188314) (lf 15772115115) (lf 15772115115)) (node (lf 42336231399437) (lf 7379562420672666271798) (lf 42336231399437) (lf 42336231399437)) (node (lf 8255283307) (lf 747672308961034248) (lf 8255283307) (lf 8255283307))) (node (node (lf 5301985295) (lf 3187075) (lf 118758665027626) (lf 5301985295)) (node (lf 29140480991253) (lf 7896107262643771342864) (lf 29140480991253) (lf 29140480991253)) (node (lf 7852499033) (lf 8855401031261475225664) (lf 7852499033) (lf 7852499033)) (node (lf 7986913395) (lf 1044912086343516172) (lf 7986913395) (lf 7986913395))) (node (node (lf 118759605059720) (lf 819750800632234030) (lf 8707908139066776682552) (lf 118759605059720)) (node (lf 855786745484361882) (lf 8043681221830785957916) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 9224371956933029675162) (lf 105012487749640) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 16846315707) (lf 990883183660941332) (lf 16846315707) (lf 16846315707))) (node (node (lf 8191210140627507527822) (lf 900825489529700416) (lf 8560280150977884684358) (lf 8191210140627507527822)) (node (lf 113812943986823) (lf 1080959576134516782) (lf 113812943986823) (lf 113812943986823)) (node (lf 1876163) (lf 127556167467068) (lf 1876163) (lf 1876163)) (node (lf 3375377) (lf 93462515236900) (lf 3375377) (lf 3375377)))) (node (node (node (lf 1122313) (lf 3490127) (lf 8117369124431514189862) (lf 1122313)) (node (lf 16040452267) (lf 7084252365015470014480) (lf 16040452267) (lf 16040452267)) (node (lf 130306960629957) (lf 927841586850152502) (lf 130306960629957) (lf 130306960629957)) (node (lf 68727060930667) (lf 7748461248061741924360) (lf 68727060930667) (lf 68727060930667))) (node (node (lf 1224988445433233416) (lf 13087244323) (lf 107764085456946) (lf 1224988445433233416)) (node (lf 12349513906) (lf 1008885489690476560) (lf 12349513906) (lf 12349513906)) (node (lf 103367511432038939215151126) (lf 8265060189303468556360) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 66528306159669) (lf 9395732492) (lf 66528306159669) (lf 66528306159669))) (node (node (lf 12550627467) (lf 107214061633582) (lf 14764703804) (lf 12550627467)) (node (lf 11658900736126696767540) (lf 963856090486456348) (lf 11658900736126696767540) (lf 11658900736126696767540)) (node (lf 68725987057741) (lf 1004410478438940684) (lf 68725987057741) (lf 68725987057741)) (node (lf 1056887) (lf 1044936275599491092) (lf 1056887) (lf 1056887))) (node (node (lf 1335331) (lf 1080969471201902627) (lf 134154512400466) (lf 1335331)) (node (lf 48933166964745) (lf 8855274923874838855732) (lf 48933166964745) (lf 48933166964745)) (node (lf 7047258149) (lf 1044946177043005514) (lf 7047258149) (lf 7047258149)) (node (lf 3178789) (lf 945857082320945188) (lf 3178789) (lf 3178789))))) (node (node (node (node (lf 155659) (lf 3227955) (lf 1044942872669356068) (lf 155659)) (node (lf 819750800901554310) (lf 963882483530252364) (lf 8707908156658962727000) (lf 819750800901554310)) (node (lf 972888033719779464) (lf 7896125296833490157620) (lf 972888033719779464) (lf 972888033719779464)) (node (lf 16577798375) (lf 6124949611188743929864) (lf 16577798375) (lf 16577798375))) (node (node (lf 11476885643) (lf 3514795) (lf 8707745999584586399782) (lf 11476885643)) (node (lf 63225878454323) (lf 7084360451406527102992) (lf 63225878454323) (lf 63225878454323)) (node (lf 1071978770998050958) (lf 981886981401952314) (lf 1071978770998050958) (lf 1071978770998050958)) (node (lf 7449960495) (lf 115457848393736) (lf 7449960495) (lf 7449960495))) (node (node (lf 14161436819) (lf 107212048400400) (lf 9003056040948131495986) (lf 14161436819)) (node (lf 9076653868811560468630) (lf 8043591149838238384156) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 6510288969) (lf 963882478497087564) (lf 6510288969) (lf 6510288969)) (node (lf 7986798647) (lf 134149814779916) (lf 7986798647) (lf 7986798647))) (node (node (lf 121506840682637) (lf 107214464319540) (lf 115461874925636) (lf 121506840682637)) (node (lf 1597507) (lf 819750797746552878) (lf 1597507) (lf 1597507)) (node (lf 778319) (lf 105015708942372) (lf 778319) (lf 778319)) (node (lf 9445859000902036996286) (lf 14093533204) (lf 9445859000902036996286) (lf 9445859000902036996286)))) (node (node (node (lf 7158066364012550996100) (lf 3440961) (lf 16375513124) (lf 7158066364012550996100)) (node (lf 1333122666856742920) (lf 113260637421646) (lf 1333122666856742920) (lf 1333122666856742920)) (node (lf 129207314784459) (lf 8265123228703135580212) (lf 129207314784459) (lf 129207314784459)) (node (lf 7584161865) (lf 801715503818375176) (lf 7584161865) (lf 7584161865))) (node (node (lf 112710479126669) (lf 3457393) (lf 8707908129171172032550) (lf 112710479126669)) (node (lf 6863008549520194945170) (lf 837748703850086416) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 8929206034056095482002) (lf 8043699256020504772672) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 13577380161132323242088) (lf 747674506507747340) (lf 13577380161132323242088) (lf 13577380161132323242088))) (node (node (lf 14429642887) (lf 963877533110681628) (lf 115461069619256) (lf 14429642887)) (node (lf 105565532897460) (lf 7379562406379015110684) (lf 105565532897460) (lf 105565532897460)) (node (lf 104576584825607806998102042) (lf 117656066654294) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 113643749955258445950812216) (lf 118753161674772) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 1319067) (lf 878307492936286266) (lf 8707854102468317904964) (lf 1319067)) (node (lf 8412634141899923931268) (lf 900815591307804718) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1013431976714764448) (lf 11409285162) (lf 1013431976714764448) (lf 1013431976714764448)) (node (lf 3162371) (lf 1099005860212703252) (lf 3162371) (lf 3162371)))) (node (node (node (lf 4764803079) (lf 3457353) (lf 765703200144965670) (lf 4764803079)) (node (lf 1941675) (lf 123158389522528) (lf 1941675) (lf 1941675)) (node (lf 59929625468997) (lf 8043645207327418089526) (lf 59929625468997) (lf 59929625468997)) (node (lf 7181262891) (lf 8560036922513145774088) (lf 7181262891) (lf 7181262891))) (node (node (lf 13892722831) (lf 3441021) (lf 134151828045866) (lf 13892722831)) (node (lf 33538930286613) (lf 900799098364952592) (lf 33538930286613) (lf 33538930286613)) (node (lf 7852466197) (lf 8855419045659984740416) (lf 7852466197) (lf 7852466197)) (node (lf 16577896691) (lf 747674507984289804) (lf 16577896691) (lf 16577896691))) (node (node (lf 1946378259) (lf 900815593925050414) (lf 945863679390810172) (lf 1946378259)) (node (lf 9224227823600260169882) (lf 900805695703154716) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 6510321755) (lf 12818907144) (lf 6510321755) (lf 6510321755)) (node (lf 1130536563082215610) (lf 11408850964) (lf 1130536563082215610) (lf 1130536563082215610))) (node (node (lf 4362346513) (lf 918839882200670272) (lf 127556905664586) (lf 4362346513)) (node (lf 118211393151111) (lf 7379517383576880857140) (lf 118211393151111) (lf 118211393151111)) (node (lf 1892547) (lf 13154115652) (lf 1892547) (lf 1892547)) (node (lf 3490065) (lf 828760191729549348) (lf 3490065) (lf 3490065)))) (node (node (node (lf 9731907719) (lf 3359063) (lf 101166210285606) (lf 9731907719)) (node (lf 96218744414351) (lf 7895909104260166680592) (lf 96218744414351) (lf 96218744414351)) (node (lf 1062970472097464516) (lf 7379562422871689527354) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 13429788193594314408036) (lf 9002839845076273135624) (lf 13429788193594314408036) (lf 13429788193594314408036))) (node (node (lf 9731956877) (lf 810737552788455440) (lf 9002893911361545863218) (lf 9731956877)) (node (lf 16376045746) (lf 6641611578635998052380) (lf 16376045746) (lf 16376045746)) (node (lf 119311441748119) (lf 8855365006862502707272) (lf 119311441748119) (lf 119311441748119)) (node (lf 8121131109) (lf 107761535320076) (lf 8121131109) (lf 8121131109))) (node (node (lf 1286173) (lf 878301994975412276) (lf 972892974139195452) (lf 1286173)) (node (lf 516155) (lf 1008892086491807772) (lf 516155) (lf 516155)) (node (lf 6241755165) (lf 945860934504169484) (lf 6241755165) (lf 6241755165)) (node (lf 1007727) (lf 118753161871380) (lf 1007727) (lf 1007727))) (node (node (lf 417827) (lf 105561169854499) (lf 134154915053656) (lf 417827)) (node (lf 57729259970569) (lf 7527136372163099492404) (lf 57729259970569) (lf 57729259970569)) (node (lf 7852564549) (lf 14966997074) (lf 7852564549) (lf 7852564549)) (node (lf 3326245) (lf 1062950674377408548) (lf 3326245) (lf 3326245))))) (node (node (node (node (lf 1204357) (lf 3424565) (lf 972886377069330468) (lf 1204357)) (node (lf 8486322024707295297670) (lf 1080976073842098252) (lf 9003074085033454960744) (lf 8486322024707295297670)) (node (lf 1044953874296242312) (lf 918833288083767348) (lf 1044953874296242312) (lf 1044953874296242312)) (node (lf 16040911015) (lf 8559919828922833928200) (lf 16040911015) (lf 16040911015))) (node (node (lf 1155085) (lf 3228003) (lf 8707773021182350671910) (lf 1155085)) (node (lf 92484965266054652776169490) (lf 8855247882485865283600) (lf 92484965266054652776169490) (lf 92484965266054652776169490)) (node (lf 6107619411) (lf 1080966173472718906) (lf 6107619411) (lf 6107619411)) (node (lf 16175194347) (lf 129751499767816) (lf 16175194347) (lf 16175194347))) (node (node (lf 3557007381) (lf 878300893853155356) (lf 1044936275599523896) (lf 3557007381)) (node (lf 66524279136309) (lf 810733703155580956) (lf 66524279136309) (lf 66524279136309)) (node (lf 123709622509769) (lf 1008918474770874444) (lf 123709622509769) (lf 123709622509769)) (node (lf 16577781975) (lf 8560262104693537964044) (lf 16577781975) (lf 16577781975))) (node (node (lf 990879889489084556) (lf 918834390481076278) (lf 129755526299716) (lf 990879889489084556)) (node (lf 680003) (lf 837765196256067630) (lf 680003) (lf 680003)) (node (lf 1827023) (lf 111063492804644) (lf 1827023) (lf 1827023)) (node (lf 8658067553) (lf 15838576660) (lf 8658067553) (lf 8658067553)))) (node (node (node (lf 4630585349) (lf 3547567) (lf 1098993765584617508) (lf 4630585349)) (node (lf 10994520702000933650442) (lf 1008923977362178134) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 8634058124478226456770) (lf 8855446060660679245876) (lf 8634058124478226456770) (lf 8634058124478226456770)) (node (lf 132506789388489) (lf 9127100424) (lf 132506789388489) (lf 132506789388489))) (node (node (lf 13758603405) (lf 3252619) (lf 11408998442) (lf 13758603405)) (node (lf 8929061901273685835922) (lf 7896071233846752313360) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 5973368853) (lf 918839885421969472) (lf 5973368853) (lf 5973368853)) (node (lf 1657395039200706664) (lf 1044912086343385100) (lf 1657395039200706664) (lf 1657395039200706664))) (node (node (lf 14564139159) (lf 1080953531236483100) (lf 129754720993336) (lf 14564139159)) (node (lf 67623924949035) (lf 8043645193033766928412) (lf 67623924949035) (lf 67623924949035)) (node (lf 138003542139083) (lf 1080987063925211232) (lf 138003542139083) (lf 138003542139083)) (node (lf 2056315) (lf 134148203511828) (lf 2056315) (lf 2056315))) (node (node (lf 1826977) (lf 927848738104918074) (lf 9003074065242245660740) (lf 1826977)) (node (lf 47834058006599) (lf 918829989817319470) (lf 47834058006599) (lf 47834058006599)) (node (lf 876645) (lf 12819251250) (lf 876645) (lf 876645)) (node (lf 3285391) (lf 882796790993436708) (lf 3285391) (lf 3285391)))) (node (node (node (lf 11208302727) (lf 3195211) (lf 7748398214159633039398) (lf 11208302727)) (node (lf 25841409253391) (lf 131952335093872) (lf 25841409253391) (lf 25841409253391)) (node (lf 12249052438445024641036) (lf 864791192335286326) (lf 12249052438445024641036) (lf 12249052438445024641036)) (node (lf 15906726059) (lf 8560054936911655288840) (lf 15906726059) (lf 15906726059))) (node (node (lf 13892706439) (lf 3383707) (lf 101167015591986) (lf 13892706439)) (node (lf 64325255864341) (lf 8043708236831480463376) (lf 64325255864341) (lf 64325255864341)) (node (lf 7852302357) (lf 1008911877701107776) (lf 7852302357) (lf 7852302357)) (node (lf 16577880275) (lf 7969741114352389636108) (lf 16577880275) (lf 16577880275))) (node (node (lf 6107127827) (lf 927848737299611694) (lf 1062957271447273532) (lf 6107127827)) (node (lf 33539064504349) (lf 8265060165114212745244) (lf 33539064504349) (lf 33539064504349)) (node (lf 6241869901) (lf 1044940126038065160) (lf 6241869901) (lf 6241869901)) (node (lf 68727329235005) (lf 11945787412) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 10805813393) (lf 963875884313002048) (lf 8560262138778398425162) (lf 10805813393)) (node (lf 8486430125394151096454) (lf 8855256909476329340980) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 1925283) (lf 1044942878508122180) (lf 1925283) (lf 1925283)) (node (lf 3375389) (lf 11945787428) (lf 3375389) (lf 3375389)))) (node (node (node (lf 13490069641) (lf 3359067) (lf 9002839861568947552294) (lf 13490069641)) (node (lf 1433745) (lf 702640714760290320) (lf 1433745) (lf 1433745)) (node (lf 8707854107422429315212) (lf 8043645209526441345082) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 13429788193594314358860) (lf 972852292208787464) (lf 13429788193594314358860) (lf 13429788193594314358860))) (node (node (lf 720655664502898824) (lf 864770297789153296) (lf 8560199075189475590194) (lf 720655664502898824)) (node (lf 93696104730989123407757334) (lf 7527055294175667142684) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 9076798002144061571270) (lf 8855401035659521736776) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 8389566517) (lf 8707745985290935238668) (lf 8389566517) (lf 8389566517))) (node (node (lf 51131384602653) (lf 963877534721294388) (lf 1044953867785797692) (lf 51131384602653)) (node (lf 1564859) (lf 85770229448732) (lf 1564859) (lf 1564859)) (node (lf 123709890977949) (lf 12818087956) (lf 123709890977949) (lf 123709890977949)) (node (lf 2105595) (lf 909834881834975252) (lf 2105595) (lf 2105595))) (node (node (lf 3557072901) (lf 105564056027200) (lf 129757942218856) (lf 3557072901)) (node (lf 12101532535098123517960) (lf 8265006135112823734324) (lf 12101532535098123517960) (lf 12101532535098123517960)) (node (lf 16443580645) (lf 14967079004) (lf 16443580645) (lf 16443580645)) (node (lf 3506473) (lf 491556) (lf 3506473) (lf 3506473))))) (node (node (node (node (lf 1204359) (lf 3391803) (lf 972888576092618788) (lf 1204359)) (node (lf 3825524745) (lf 112163273277516) (lf 3825524745) (lf 3825524745)) (node (lf 58829979639883) (lf 8855364995867386429492) (lf 58829979639883) (lf 58829979639883)) (node (lf 9076870068535266164902) (lf 74770817384456) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 9887797105876965343236) (lf 3211625) (lf 129753513033766) (lf 9887797105876965343236)) (node (lf 102816619602099) (lf 7379517363785671557136) (lf 102816619602099) (lf 102816619602099)) (node (lf 102158438020456222074355730) (lf 7896107289032050409536) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 16040943823) (lf 9002956938666584981512) (lf 16040943823) (lf 16040943823))) (node (node (lf 5838921751) (lf 864780749122306076) (lf 7748515317645549535288) (lf 5838921751)) (node (lf 4362543157) (lf 819740902141902876) (lf 4362543157) (lf 4362543157)) (node (lf 123159866687688) (lf 112158508515404) (lf 123159866687688) (lf 123159866687688)) (node (lf 66528440393817) (lf 9003001976861882023948) (lf 66528440393817) (lf 66528440393817))) (node (node (lf 270359) (lf 981884785264377910) (lf 8560235113882099269700) (lf 270359)) (node (lf 1728707) (lf 8043645202929371578414) (lf 1728707) (lf 1728707)) (node (lf 106390194929471084095537184) (lf 115461539381284) (lf 106390194929471084095537184) (lf 106390194929471084095537184)) (node (lf 8658034753) (lf 1044950569250865172) (lf 8658034753) (lf 8658034753)))) (node (node (node (lf 2483200005) (lf 3293509) (lf 1098997064119549988) (lf 2483200005)) (node (lf 12550791339) (lf 1008926174237950042) (lf 12550791339) (lf 12550791339)) (node (lf 8634058124478159274122) (lf 1080962874937835572) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 128108541542600) (lf 1044909887320260616) (lf 128108541542600) (lf 128108541542600))) (node (node (lf 1140973575) (lf 3449251) (lf 8560172049193664806954) (lf 1140973575)) (node (lf 64325255864371) (lf 864770301345923088) (lf 64325255864371) (lf 64325255864371)) (node (lf 7852417093) (lf 927847084408291392) (lf 7852417093) (lf 7852417093)) (node (lf 17248952557) (lf 76969840771084) (lf 17248952557) (lf 17248952557))) (node (node (lf 14564139145) (lf 89620667662364) (lf 9002956965054864048184) (lf 14564139145)) (node (lf 102816351084699) (lf 864776898684125212) (lf 102816351084699) (lf 102816351084699)) (node (lf 120410684874907) (lf 105012487421960) (lf 120410684874907) (lf 120410684874907)) (node (lf 8389615675) (lf 909818389160312852) (lf 8389615675) (lf 8389615675))) (node (node (lf 1826971) (lf 102265521111098) (lf 127556637229126) (lf 1826971)) (node (lf 98531217785703672605851654) (lf 981880384332185646) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 106994141370981130044981282) (lf 1044940129259290680) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3178765) (lf 972868784883023908) (lf 3178765) (lf 3178765)))) (node (node (node (lf 11208417415) (lf 3391821) (lf 6789203551122010554406) (lf 11208417415)) (node (lf 11142328850567594852366) (lf 6420169578360718196752) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 130305886871749) (lf 900819989085880374) (lf 130305886871749) (lf 130305886871749)) (node (lf 16846250155) (lf 8117369107938839773192) (lf 16846250155) (lf 16846250155))) (node (node (lf 9346855575561) (lf 3506559) (lf 11945869362) (lf 9346855575561)) (node (lf 64324987297813) (lf 963849493416689680) (lf 64324987297813) (lf 64324987297813)) (node (lf 48934106587207) (lf 105561438748736) (lf 48934106587207) (lf 48934106587207)) (node (lf 16309182643) (lf 101164465455116) (lf 16309182643) (lf 16309182643))) (node (node (lf 12550643867) (lf 1008913530592428078) (lf 13556596796) (lf 12550643867)) (node (lf 68723839311925) (lf 8043708243428550230044) (lf 68723839311925) (lf 68723839311925)) (node (lf 68725718605853) (lf 105012755988492) (lf 68725718605853) (lf 68725718605853)) (node (lf 114852675792889672658288700) (lf 882806686598234132) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 1581217) (lf 1008911876090232867) (lf 118761349382226) (lf 1581217)) (node (lf 48933166964805) (lf 7379535397975390371892) (lf 48933166964805) (lf 48933166964805)) (node (lf 1876069) (lf 13288333382) (lf 1876069) (lf 1876069)) (node (lf 3490077) (lf 1098976173398310948) (lf 3490077) (lf 3490077)))) (node (node (node (lf 5033271307) (lf 3490139) (lf 972868784883204134) (lf 5033271307)) (node (lf 1581201) (lf 7379481334988652527632) (lf 1581201) (lf 1581201)) (node (lf 12322848423038629232654) (lf 864793391358541882) (lf 12322848423038629232654) (lf 12322848423038629232654)) (node (lf 16175177933) (lf 7305793433487435923464) (lf 16175177933) (lf 16175177933))) (node (node (lf 5570207763) (lf 927831143100301328) (lf 127555295051826) (lf 5570207763)) (node (lf 101717107859607) (lf 783712105122873372) (lf 101717107859607) (lf 101717107859607)) (node (lf 9076798001593970114710) (lf 8855419050058031251528) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 134706416615604) (lf 7969903243938975268876) (lf 134706416615604) (lf 134706416615604))) (node (node (lf 51131384569869) (lf 1080962874132037667) (lf 1062977062656868412) (lf 51131384569869)) (node (lf 11806208975238779568160) (lf 7527082325669036064814) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 1008927827197264028) (lf 111063492804628) (lf 1008927827197264028) (lf 1008927827197264028)) (node (lf 2056439) (lf 990899676335603732) (lf 2056439) (lf 2056439))) (node (node (lf 3154436103) (lf 981894683016511560) (lf 8560262143176444936274) (lf 3154436103)) (node (lf 128107668906183) (lf 7527172400960118521908) (lf 128107668906183) (lf 128107668906183)) (node (lf 16443547845) (lf 15838576735) (lf 16443547845) (lf 16443547845)) (node (lf 3260715) (lf 129749620326436) (lf 3260715) (lf 3260715)))))) (node (node (node (node (node (lf 155653) (lf 3506479) (lf 945863679390810148) (lf 155653)) (node (lf 127005875364007) (lf 109964250021960) (lf 9003056058540317540434) (lf 127005875364007)) (node (lf 128106595131529) (lf 900818889574252596) (lf 128106595131529) (lf 128106595131529)) (node (lf 7986798663) (lf 1062977068226936936) (lf 7986798663) (lf 7986798663))) (node (node (lf 13624254603) (lf 3440993) (lf 107763280150566) (lf 13624254603)) (node (lf 1466419) (lf 783705508321542160) (lf 1466419) (lf 1466419)) (node (lf 113813078204559) (lf 900822188377571386) (lf 113813078204559) (lf 113813078204559)) (node (lf 7584211047) (lf 108860778528776) (lf 7584211047) (lf 7584211047))) (node (node (lf 14161207443) (lf 89619862323216) (lf 9002983983354093436978) (lf 14161207443)) (node (lf 9076653869361651925158) (lf 7379508363183486566428) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 53332287348809) (lf 1080973870054113352) (lf 53332287348809) (lf 53332287348809)) (node (lf 8121147495) (lf 120955675049996) (lf 8121147495) (lf 8121147495))) (node (node (lf 85837127663780156267462668) (lf 98964368424995) (lf 7969903274725300846660) (lf 85837127663780156267462668)) (node (lf 12953526433) (lf 7379517380278345973806) (lf 12953526433) (lf 12953526433)) (node (lf 794719) (lf 134153237331988) (lf 794719) (lf 794719)) (node (lf 2023615) (lf 13556596756) (lf 2023615) (lf 2023615)))) (node (node (node (lf 1597579) (lf 3350935) (lf 14764703780) (lf 1597579)) (node (lf 7046733833) (lf 1080977173353726030) (lf 7046733833) (lf 7046733833)) (node (lf 99740291233317385788735498) (lf 8855401024664405458996) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 8121032805) (lf 1044909887320129544) (lf 8121032805) (lf 8121032805))) (node (node (lf 13758472331) (lf 3375473) (lf 8560280133385698639910) (lf 13758472331)) (node (lf 133602810945683) (lf 7379535378184181071888) (lf 133602810945683) (lf 133602810945683)) (node (lf 981902380672499858) (lf 900825486912454720) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 8855513644349823500462) (lf 8707908112678497615880) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 12282159251) (lf 927831143905607708) (lf 9002893914660080746552) (lf 12282159251)) (node (lf 12416639157) (lf 8855274910680699322396) (lf 12416639157) (lf 12416639157)) (node (lf 104575551798932480008470554) (lf 8265123247394833252438) (lf 104575551798932480008470554) (lf 104575551798932480008470554)) (node (lf 66527500640313) (lf 107756703219732) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 188431) (lf 100066497888310) (lf 8707836088069808390212) (lf 188431)) (node (lf 112713432342661) (lf 7527172397661583638574) (lf 112713432342661) (lf 112713432342661)) (node (lf 141302345474209) (lf 12819152934) (lf 141302345474209) (lf 141302345474209)) (node (lf 17248952513) (lf 1044956066809085972) (lf 17248952513) (lf 17248952513)))) (node (node (node (lf 13221601413) (lf 3293511) (lf 1099005860212703268) (lf 13221601413)) (node (lf 15771984011) (lf 119859854671962) (lf 15771984011) (lf 15771984011)) (node (lf 59929625469003) (lf 7527136373262611120182) (lf 59929625469003) (lf 59929625469003)) (node (lf 7315742795) (lf 91268592222216) (lf 7315742795) (lf 7315742795))) (node (node (lf 9731956875) (lf 3375485) (lf 120957688315946) (lf 9731956875)) (node (lf 64324987412517) (lf 8043681215233716191248) (lf 64324987412517) (lf 64324987412517)) (node (lf 6241853461) (lf 963875881427320896) (lf 6241853461) (lf 6241853461)) (node (lf 7852679251) (lf 6272640659568023879692) (lf 7852679251) (lf 7852679251))) (node (node (lf 972878685320429704) (lf 837765199141748782) (lf 9003056044246666379320) (lf 972878685320429704)) (node (lf 1126004372998078634) (lf 8265042150715703230492) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 9224371956933029609626) (lf 882810539452432392) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 16846250203) (lf 1044926379994693652) (lf 16846250203) (lf 16846250203))) (node (node (lf 2214830097) (lf 900827140743299136) (lf 115462277578826) (lf 2214830097)) (node (lf 127008023060679) (lf 95665834098734) (lf 127008023060679) (lf 127008023060679)) (node (lf 1876131) (lf 134153237332028) (lf 1876131) (lf 1876131)) (node (lf 3408145) (lf 909820588183601188) (lf 3408145) (lf 3408145)))) (node (node (node (lf 1140924423) (lf 3539279) (lf 8707664934791293583398) (lf 1140924423)) (node (lf 11745419407) (lf 7379400270195359711248) (lf 11745419407) (lf 11745419407)) (node (lf 121509793800333) (lf 1008906380142968886) (lf 121509793800333) (lf 121509793800333)) (node (lf 68727060930661) (lf 7969822176946659196936) (lf 68727060930661) (lf 68727060930661))) (node (node (lf 1224996691971784716) (lf 734172510832263184) (lf 7748515314347014651954) (lf 1224996691971784716)) (node (lf 134152768102578) (lf 1080943083460100112) (lf 134152768102578) (lf 134152768102578)) (node (lf 103367511432038939215052822) (lf 8855355999663247949896) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 68727597867109) (lf 990868890009960460) (lf 68727597867109) (lf 68727597867109))) (node (node (lf 14698111115) (lf 95668451377198) (lf 15570108476) (lf 14698111115)) (node (lf 11658900734477227950108) (lf 8265123215508996046876) (lf 11658900734477227950108) (lf 11658900734477227950108)) (node (lf 53332555702301) (lf 909832137485139980) (lf 53332555702301) (lf 53332555702301)) (node (lf 1056879) (lf 1098979471933243412) (lf 1056879) (lf 1056879))) (node (node (lf 303139) (lf 1080969474624847936) (lf 120960775323736) (lf 303139)) (node (lf 57729259986953) (lf 837768494790950964) (lf 57729259986953) (lf 57729259986953)) (node (lf 7852630117) (lf 1062960575552520266) (lf 7852630117) (lf 7852630117)) (node (lf 3227941) (lf 972878680487821348) (lf 3227941) (lf 3227941))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3277107) (lf 1062957271447273508) (lf 77978150488493595035746308)) (node (lf 1035927981531652258) (lf 981896882039767116) (lf 9003056061838852423768) (lf 1035927981531652258)) (node (lf 1044945627757707400) (lf 8043699249423435006004) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 15638257863) (lf 630578718649188360) (lf 15638257863) (lf 15638257863))) (node (node (lf 13624369291) (lf 3539297) (lf 9002893904764476096550) (lf 13624369291)) (node (lf 63225878470707) (lf 7379508356586416799760) (lf 63225878470707) (lf 63225878470707)) (node (lf 1071978770998018190) (lf 1008908579166224442) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 7449927759) (lf 118756383326216) (lf 7449927759) (lf 7449927759))) (node (node (lf 945853788618670227) (lf 783715955829489692) (lf 12348522552) (lf 945853788618670227)) (node (lf 1515577) (lf 8264952078723155656732) (lf 1515577) (lf 1515577)) (node (lf 8120967257) (lf 963882478765523020) (lf 8120967257) (lf 8120967257)) (node (lf 7986667575) (lf 8117513225325939146764) (lf 7986667575) (lf 7986667575))) (node (node (lf 87971467575436) (lf 837769597188259894) (lf 118760409858116) (lf 87971467575436)) (node (lf 565315) (lf 819750798014988334) (lf 565315) (lf 565315)) (node (lf 1843423) (lf 12818284580) (lf 1843423) (lf 1843423)) (node (lf 2105473) (lf 14496235540) (lf 2105473) (lf 2105473)))) (node (node (node (lf 1089541) (lf 3473729) (lf 972892974139195428) (lf 1089541)) (node (lf 1333122668064718856) (lf 113262784905294) (lf 1333122668064718856) (lf 1333122668064718856)) (node (lf 120410282221707) (lf 8855419039062914973748) (lf 120410282221707) (lf 120410282221707)) (node (lf 8121032777) (lf 828737101985251336) (lf 8121032777) (lf 8121032777))) (node (node (lf 13758505101) (lf 3482023) (lf 9003056034351061729318) (lf 13758505101)) (node (lf 8929061901273753084066) (lf 7379562399781945344016) (lf 8929061901273753084066) (lf 8929061901273753084066)) (node (lf 6241853523) (lf 8265060184905422045248) (lf 6241853523) (lf 6241853523)) (node (lf 1657386792662171752) (lf 882782497342128140) (lf 1657386792662171752) (lf 1657386792662171752))) (node (node (lf 14429905047) (lf 981874339434151964) (lf 118759604551736) (lf 14429905047)) (node (lf 1531963) (lf 7527136358968959959068) (lf 1531963) (lf 1531963)) (node (lf 121510733439179) (lf 1008926171620704346) (lf 121510733439179) (lf 121510733439179)) (node (lf 113643491687329514818043960) (lf 120952453365780) (lf 113643491687329514818043960) (lf 113643491687329514818043960))) (node (node (lf 1319063) (lf 900822190994817082) (lf 9003002007648207601732) (lf 1319063)) (node (lf 1026930679425286276) (lf 8265060175009817395246) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 9445746397716005191840) (lf 1044940128319766570) (lf 9445746397716005191840) (lf 9445746397716005191840)) (node (lf 3187075) (lf 765703198936973348) (lf 3187075) (lf 3187075)))) (node (node (node (lf 4765048839) (lf 3490121) (lf 7231889380094826070054) (lf 4765048839)) (node (lf 1941645) (lf 123156242071648) (lf 1941645) (lf 1941645)) (node (lf 51132458639373) (lf 8265006136212335362102) (lf 51132458639373) (lf 51132458639373)) (node (lf 16040960235) (lf 8707610875103090622472) (lf 16040960235) (lf 16040960235))) (node (node (lf 11745222795) (lf 3506557) (lf 8117540263416377835562) (lf 11745222795)) (node (lf 64325524332597) (lf 900799098633388048) (lf 64325524332597) (lf 64325524332597)) (node (lf 7852499013) (lf 981890279936835648) (lf 7852499013) (lf 7852499013)) (node (lf 16846332147) (lf 7231871351402665394188) (lf 16846332147) (lf 16846332147))) (node (node (lf 1946378251) (lf 918829992434565166) (lf 972885277557686332) (lf 1946378251)) (node (lf 35738222026805) (lf 7600977378459460927516) (lf 35738222026805) (lf 35738222026805)) (node (lf 53332555817037) (lf 9127583752) (lf 53332555817037) (lf 53332555817037)) (node (lf 68727732019261) (lf 1062942977795899412) (lf 68727732019261) (lf 68727732019261))) (node (node (lf 6509830161) (lf 918841539252813888) (lf 129755928952906) (lf 6509830161)) (node (lf 127007486173319) (lf 7527091336166825705524) (lf 127007486173319) (lf 127007486173319)) (node (lf 1892515) (lf 14966882372) (lf 1892515) (lf 1892515)) (node (lf 3522833) (lf 97860561813540) (lf 3522833) (lf 3522833)))) (node (node (node (lf 13490004103) (lf 3408215) (lf 7969822193439333613606) (lf 13490004103)) (node (lf 131403384938639) (lf 8043483056850111528976) (lf 131403384938639) (lf 131403384938639)) (node (lf 990904631520952460) (lf 7527136375461634375738) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 13429734148749317144652) (lf 882780298319200264) (lf 13429734148749317144652) (lf 13429734148749317144652))) (node (node (lf 9731956873) (lf 837759150552727568) (lf 8560181060790966075442) (lf 9731956873)) (node (lf 16376070325) (lf 6715398554930970476572) (lf 16376070325) (lf 16376070325)) (node (lf 135804250415303) (lf 927851482454802504) (lf 135804250415303) (lf 135804250415303)) (node (lf 8121131061) (lf 7969876222341210996748) (lf 8121131061) (lf 8121131061))) (node (node (lf 15944730714125) (lf 837768497676632116) (lf 1044950569250865212) (lf 15944730714125)) (node (lf 516151) (lf 1008892086760243228) (lf 516151) (lf 516151)) (node (lf 8389369885) (lf 1044940126306500620) (lf 8389369885) (lf 8389369885)) (node (lf 974959) (lf 120952453562388) (lf 974959) (lf 974959))) (node (node (lf 1368227) (lf 105564055994432) (lf 127558113624156) (lf 1368227)) (node (lf 57730333745161) (lf 7600923348458071916596) (lf 57730333745161) (lf 57730333745161)) (node (lf 7852564517) (lf 14497079384) (lf 7852564517) (lf 7852564517)) (node (lf 3375401) (lf 1098979471933243428) (lf 3375401) (lf 3375401))))) (node (node (node (node (lf 1335429) (lf 3359031) (lf 990900775847247908) (lf 1335429)) (node (lf 3825524773) (lf 112161125761100) (lf 3825524773) (lf 3825524773)) (node (lf 1663051) (lf 918833288352202804) (lf 1663051) (lf 1663051)) (node (lf 16577781959) (lf 74769206771720) (lf 16577781959) (lf 16577781959))) (node (node (lf 15944059559941) (lf 3260771) (lf 118758396592166) (lf 15944059559941)) (node (lf 92487031319406406334308386) (lf 810727105817378832) (lf 92487031319406406334308386) (lf 92487031319406406334308386)) (node (lf 7718232147) (lf 102262903865402) (lf 7718232147) (lf 7718232147)) (node (lf 16175194343) (lf 134149546344456) (lf 16175194343) (lf 16175194343))) (node (node (lf 10182836931262867980292) (lf 819744752848519196) (lf 1062950674377441336) (lf 10182836931262867980292)) (node (lf 4362543159) (lf 7084369465202851627036) (lf 4362543159) (lf 4362543159)) (node (lf 15101272279) (lf 1008918475039309900) (lf 15101272279) (lf 15101272279)) (node (lf 16577781943) (lf 8707836057283482812428) (lf 16577781943) (lf 16577781943))) (node (node (lf 120956816408716) (lf 918841538581725238) (lf 134153572876356) (lf 120956816408716)) (node (lf 1614019) (lf 7379562416274619760686) (lf 1614019) (lf 1614019)) (node (lf 1843297) (lf 516132) (lf 1843297) (lf 1843297)) (node (lf 8658067521) (lf 16375513108) (lf 8658067521) (lf 8658067521)))) (node (node (node (lf 1409392645) (lf 3178821) (lf 990910671452045348) (lf 1409392645)) (node (lf 10994736881380318601250) (lf 117660831383638) (lf 10994736881380318601250) (lf 10994736881380318601250)) (node (lf 8043708269824413548682) (lf 1008905280631341108) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 1080992019110461640) (lf 945830694041714696) (lf 1080992019110461640) (lf 1080992019110461640))) (node (node (lf 7526974222789667537028) (lf 3375481) (lf 7453367404769078444074) (lf 7526974222789667537028)) (node (lf 1482805) (lf 8043645186436697161744) (lf 1482805) (lf 1482805)) (node (lf 6241804357) (lf 8043708263219759530048) (lf 6241804357) (lf 6241804357)) (node (lf 16175194349) (lf 1062926485121302540) (lf 16175194349) (lf 16175194349))) (node (node (lf 12416458889) (lf 1080971123422527516) (lf 134152767569976) (lf 12416458889)) (node (lf 94905178124558541550665754) (lf 8265006121918684200988) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 121510733373595) (lf 1080987064193646688) (lf 121510733373595) (lf 121510733373595)) (node (lf 8389615731) (lf 801731996492808212) (lf 8389615731) (lf 8389615731))) (node (node (lf 1269911) (lf 981886984287633466) (lf 8560199086184591867974) (lf 1269911)) (node (lf 56630687948871) (lf 927837188803641390) (lf 56630687948871) (lf 56630687948871)) (node (lf 942181) (lf 1044940128856637490) (lf 942181) (lf 942181)) (node (lf 3293443) (lf 909818389160312868) (lf 3293443) (lf 3293443)))) (node (node (node (lf 13355786375) (lf 3244363) (lf 8117333095634495160358) (lf 13355786375)) (node (lf 61026049810471) (lf 131954482577520) (lf 61026049810471) (lf 61026049810471)) (node (lf 12249124504285601153036) (lf 7527172402059630149686) (lf 12249124504285601153036) (lf 12249124504285601153036)) (node (lf 16040943819) (lf 7305712368694143107080) (lf 16040943819) (lf 16040943819))) (node (node (lf 13892968591) (lf 3408255) (lf 7969822200036403380274) (lf 13892968591)) (node (lf 33538661720085) (lf 927820696397660176) (lf 33538661720085) (lf 33538661720085)) (node (lf 12544308438262711205908) (lf 1008911877969543232) (lf 12544308438262711205908) (lf 12544308438262711205908)) (node (lf 16577880243) (lf 8560036924712169029644) (lf 16577880243) (lf 16577880243))) (node (node (lf 6107389979) (lf 981880387217866798) (lf 1098986069003108412) (lf 6107389979)) (node (lf 68723570860085) (lf 8855355975473992138780) (lf 68723570860085) (lf 68723570860085)) (node (lf 8389369947) (lf 1062954524547579912) (lf 8389369947) (lf 8389369947)) (node (lf 68726792364093) (lf 972875381952888852) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 12953329821) (lf 963877535526600768) (lf 8707836091368343273546) (lf 12953329821)) (node (lf 8486466154191170060422) (lf 819754096281436212) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 1990851) (lf 1062957277017636932) (lf 1990851) (lf 1990851)) (node (lf 3391773) (lf 972875381952888868) (lf 3391773) (lf 3391773)))) (node (node (node (lf 900799099506311300) (lf 3391835) (lf 882796790993616934) (lf 900799099506311300)) (node (lf 1974447) (lf 702640715028725776) (lf 1974447) (lf 1974447)) (node (lf 1062970472097415308) (lf 8265006138411358617658) (lf 1062970472097415308) (lf 1062970472097415308)) (node (lf 16175177963) (lf 990866690986704904) (lf 16175177963) (lf 16175177963))) (node (node (lf 1204243) (lf 878307490117713936) (lf 115460666966066) (lf 1204243)) (node (lf 101717107957927) (lf 7600842270470639566876) (lf 101717107957927) (lf 101717107957927)) (node (lf 8191327264458147414166) (lf 963880279473832008) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 16443654372) (lf 9002893890470824935436) (lf 16443654372) (lf 16443654372))) (node (node (lf 33537050976269) (lf 981891933230809140) (lf 1098997064119550012) (lf 33537050976269)) (node (lf 1564855) (lf 6862999539014284247086) (lf 1564855) (lf 1564855)) (node (lf 121510733389981) (lf 105014769303572) (lf 121510733389981) (lf 121510733389981)) (node (lf 2105591) (lf 13153894420) (lf 2105591) (lf 2105591))) (node (node (lf 10773348927598900822020) (lf 107215269625920) (lf 134155988795496) (lf 10773348927598900822020)) (node (lf 119310502125765) (lf 8855301945472603127860) (lf 119310502125765) (lf 119310502125765)) (node (lf 15638241477) (lf 15570821224) (lf 15638241477) (lf 15638241477)) (node (lf 3522857) (lf 118753161871396) (lf 3522857) (lf 3522857))))) (node (node (node (node (lf 1335431) (lf 3522875) (lf 990902974870536228) (lf 1335431)) (node (lf 7046897703) (lf 963883583041880142) (lf 7046897703) (lf 7046897703)) (node (lf 99740291233317385855918146) (lf 927840487338524724) (lf 99740291233317385855918146) (lf 99740291233317385855918146)) (node (lf 1908841) (lf 882780298318872584) (lf 1908841) (lf 1908841))) (node (node (lf 9887797112474035109892) (lf 3178861) (lf 134151559610406) (lf 9887797112474035109892)) (node (lf 100617462112403) (lf 8264961079325340647440) (lf 100617462112403) (lf 100617462112403)) (node (lf 120410953375891) (lf 8043681241621995257920) (lf 120410953375891) (lf 120410953375891)) (node (lf 16040943791) (lf 8117540244724680163336) (lf 16040943791) (lf 16040943791))) (node (node (lf 1237139) (lf 878307490923020316) (lf 7969876246530466807864) (lf 1237139)) (node (lf 66524816023605) (lf 7084387479601361141788) (lf 66524816023605) (lf 66524816023605)) (node (lf 1794139) (lf 8265123242996786741326) (lf 1794139) (lf 1794139)) (node (lf 70926621122649) (lf 9003056020057410568204) (lf 70926621122649) (lf 70926621122649))) (node (node (lf 270351) (lf 981891933365026870) (lf 8707809066472044118084) (lf 270351)) (node (lf 1613893) (lf 8265006131814288850990) (lf 1613893) (lf 1613893)) (node (lf 12987084341976450695200) (lf 120959097602084) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 8657969249) (lf 1098993765584617492) (lf 8657969249) (lf 8657969249)))) (node (node (node (lf 4630683653) (lf 3342661) (lf 1044956066809085988) (lf 4630683653)) (node (lf 11745452171) (lf 1008926176385433690) (lf 11745452171) (lf 11745452171)) (node (lf 1679437) (lf 98964368982068) (lf 1679437) (lf 1679437)) (node (lf 131957033582792) (lf 1062924286098178056) (lf 131957033582792) (lf 131957033582792))) (node (node (lf 3154255887) (lf 3473785) (lf 8707746001783609655338) (lf 3154255887)) (node (lf 33538661834789) (lf 864770301614358544) (lf 33538661834789) (lf 33538661834789)) (node (lf 5570600981) (lf 927847084676726848) (lf 5570600981) (lf 5570600981)) (node (lf 17248952553) (lf 882782497342259212) (lf 17248952553) (lf 17248952553))) (node (node (lf 101165808402568) (lf 107212853706780) (lf 8117540271112959230008) (lf 101165808402568)) (node (lf 138001260109995) (lf 7527172387765978988572) (lf 138001260109995) (lf 138001260109995)) (node (lf 138003407855771) (lf 105012487553032) (lf 138003407855771) (lf 138003407855771)) (node (lf 8255332443) (lf 11140382740) (lf 8255332443) (lf 8255332443))) (node (node (lf 1237135) (lf 107214866939962) (lf 129755660517446) (lf 1237135)) (node (lf 98531217821732469624815622) (lf 8855446057362144362542) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 1892581) (lf 107764957872188) (lf 1892581) (lf 1892581)) (node (lf 3244301) (lf 990883183660941348) (lf 3244301) (lf 3244301)))) (node (node (node (lf 13355901063) (lf 3359055) (lf 801731997163995174) (lf 13355901063)) (node (lf 11142328850567594819598) (lf 6641530507245635469328) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 112713566560397) (lf 900819989354315830) (lf 112713566560397) (lf 112713566560397)) (node (lf 15772246187) (lf 8560090965708674318344) (lf 15772246187) (lf 15772246187))) (node (node (lf 18143082815497) (lf 3539327) (lf 990889780730888242) (lf 18143082815497)) (node (lf 93091568025198314593337364) (lf 981863891657768976) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 65426781003847) (lf 7600977402648716738632) (lf 65426781003847) (lf 65426781003847)) (node (lf 9224480056519836713138) (lf 7969822179145682452492) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 14698127515) (lf 1080959579020197934) (lf 1044946171204288572) (lf 14698127515)) (node (lf 68723839311901) (lf 8265069172313467502620) (lf 68723839311901) (lf 68723839311901)) (node (lf 6510321741) (lf 860280996711710732) (lf 6510321741) (lf 6510321741)) (node (lf 114852675792889672121417788) (lf 12348489748) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 1843361) (lf 1008911880586788928) (lf 120960372670546) (lf 1843361)) (node (lf 57729259987013) (lf 7527109350565335220276) (lf 57729259987013) (lf 57729259987013)) (node (lf 7315726437) (lf 1044943978019749958) (lf 7315726437) (lf 7315726437)) (node (lf 3522845) (lf 101159096746020) (lf 3522845) (lf 3522845)))) (node (node (node (lf 5033517067) (lf 3539291) (lf 990883183661121574) (lf 5033517067)) (node (lf 1974465) (lf 7527055287578597376016) (lf 1974465) (lf 1974465)) (node (lf 12322920488879339945998) (lf 7527172404258653405242) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 15906676941) (lf 107761266884616) (lf 15906676941) (lf 15906676941))) (node (node (lf 5570224147) (lf 963877532305375248) (lf 129754318340146) (lf 5570224147)) (node (lf 135802102669479) (lf 783712105391308828) (lf 135802102669479) (lf 135802102669479)) (node (lf 1777753) (lf 8855446071655795523656) (lf 1777753) (lf 1777753)) (node (lf 134706416615604) (lf 8117477196528920117260) (lf 134706416615604) (lf 134706416615604))) (node (node (lf 85835946946058649289785356) (lf 1080962877555081268) (lf 1099005860212703292) (lf 85835946946058649289785356)) (node (lf 11806492703664705601592) (lf 8264952088618760306734) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 123160135155868) (lf 1564692) (lf 123160135155868) (lf 123160135155868)) (node (lf 2056431) (lf 1044942872669356052) (lf 2056431) (lf 2056431))) (node (node (lf 6912598055) (lf 1008916278633300040) (lf 9002984000946279481426) (lf 6912598055)) (node (lf 119310502125705) (lf 7600959377255090946100) (lf 119310502125705) (lf 119310502125705)) (node (lf 1099008067021611204) (lf 15839518828) (lf 1099008067021611204) (lf 1099008067021611204)) (node (lf 3309867) (lf 134148203708452) (lf 3309867) (lf 3309867)))))) (node (node (node (node (node (lf 286725) (lf 3522863) (lf 972885277557686308) (lf 286725)) (node (lf 127005338427527) (lf 927853684363739212) (lf 8560280160873489334360) (lf 127005338427527)) (node (lf 128107668906121) (lf 900818889842688052) (lf 128107668906121) (lf 128107668906121)) (node (lf 6912794663) (lf 630578715964833800) (lf 6912794663) (lf 6912794663))) (node (node (lf 11476787339) (lf 3473761) (lf 7748515307749944885286) (lf 11476787339)) (node (lf 32439284441139) (lf 6715425569931664982032) (lf 32439284441139) (lf 32439284441139)) (node (lf 1071978770998051014) (lf 8265060181606887161914) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 7584211023) (lf 111059801817096) (lf 7584211023) (lf 7584211023))) (node (node (lf 12013756563) (lf 107212048367632) (lf 8560280139982768406578) (lf 12013756563)) (node (lf 9076653869361651925142) (lf 7527082315773431414812) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 66526963769431) (lf 109959485259848) (lf 66526963769431) (lf 66526963769431)) (node (lf 8121147479) (lf 127552744914956) (lf 8121147479) (lf 8121147479))) (node (node (lf 85837127663781805736230924) (lf 98966986260532) (lf 8117477227315245695044) (lf 85837127663781805736230924)) (node (lf 17248559289) (lf 8264961095818015064110) (lf 17248559289) (lf 17248559289)) (node (lf 778331) (lf 105014769303588) (lf 778331) (lf 778331)) (node (lf 1958111) (lf 1044946171204288532) (lf 1958111) (lf 1958111)))) (node (node (node (lf 1335443) (lf 3375425) (lf 15570108452) (lf 1335443)) (node (lf 7046897673) (lf 113260637388878) (lf 7046897673) (lf 7046897673)) (node (lf 120410416455883) (lf 963869284357554228) (lf 120410416455883) (lf 120410416455883)) (node (lf 66528037642313) (lf 1098953083653881864) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 9731940485) (lf 3408241) (lf 8707854085975643488294) (lf 9731940485)) (node (lf 102816619585683) (lf 8264979093723850162192) (lf 102816619585683) (lf 102816619585683)) (node (lf 1089988771729391762) (lf 7600977398250670227520) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 1974385) (lf 9003056017858387312648) (lf 1974385) (lf 1974385))) (node (node (lf 14429642899) (lf 927848736091652124) (lf 108863999754296) (lf 14429642899)) (node (lf 12953526455) (lf 837755300651417628) (lf 12953526455) (lf 12953526455)) (node (lf 104576584825608357357961242) (lf 1008923972329013334) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 113643749955258445950943320) (lf 294932) (lf 113643749955258445950943320) (lf 113643749955258445950943320))) (node (node (lf 778255) (lf 107214598537270) (lf 9002983993249698086980) (lf 778255)) (node (lf 1026932878649893058) (lf 8265042160611307880494) (lf 1026932878649893058) (lf 1026932878649893058)) (node (lf 141302345441441) (lf 882810541734133802) (lf 141302345441441) (lf 141302345441441)) (node (lf 17248821441) (lf 1098999263142838292) (lf 17248821441) (lf 17248821441)))) (node (node (node (lf 107761535877253) (lf 3375433) (lf 1099008059235991588) (lf 107761535877253)) (node (lf 8633913991695749628042) (lf 1080987066810892384) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 51132458688525) (lf 7600923349557583544374) (lf 51132458688525) (lf 51132458688525)) (node (lf 7315742763) (lf 7969741112153366380552) (lf 7315742763) (lf 7315742763))) (node (node (lf 9731956871) (lf 3391869) (lf 127554758180906) (lf 9731956871)) (node (lf 64324987412501) (lf 8265042144118633463824) (lf 64324987412501) (lf 64324987412501)) (node (lf 7852466245) (lf 963875881695756352) (lf 7852466245) (lf 7852466245)) (node (lf 7852679219) (lf 6567788564747913576460) (lf 7852679219) (lf 7852679219))) (node (node (lf 118759605141640) (lf 864786796906020910) (lf 891820483057057852) (lf 118759605141640)) (node (lf 1126004372998078618) (lf 8855337961075482624028) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 9224371956382669815962) (lf 891817738707189768) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 16846250171) (lf 1062940778772611092) (lf 16846250171) (lf 16846250171))) (node (node (lf 4362346525) (lf 918839882200645667) (lf 118760812511306) (lf 4362346525)) (node (lf 118210990497927) (lf 6863008549512073887796) (lf 118210990497927) (lf 118210990497927)) (node (lf 1925351) (lf 909834889686761540) (lf 1925351) (lf 1925351)) (node (lf 3440913) (lf 11408850980) (lf 3440913) (lf 3440913)))) (node (node (node (lf 1140924421) (lf 3293523) (lf 828753594928267302) (lf 1140924421)) (node (lf 16040452263) (lf 7526974222785304559632) (lf 16040452263) (lf 16040452263)) (node (lf 130305886822541) (lf 1080963974181027894) (lf 130305886822541) (lf 130305886822541)) (node (lf 62129722662989) (lf 8117396129536604045320) (lf 62129722662989) (lf 62129722662989))) (node (node (lf 1224996691971784712) (lf 878287698908119056) (lf 7969876243231931924530) (lf 1224996691971784712)) (node (lf 134152768102578) (lf 1080943083728535568) (lf 134152768102578) (lf 134152768102578)) (node (lf 119311441748167) (lf 918844283200045128) (lf 119311441748167) (lf 119311441748167)) (node (lf 8389599349) (lf 1044912086343712780) (lf 8389599349) (lf 8389599349))) (node (node (lf 14698373275) (lf 107214061666350) (lf 15838576700) (lf 14698373275)) (node (lf 11658900736126696718364) (lf 981870488727535644) (lf 11658900736126696718364) (lf 11658900736126696718364)) (node (lf 68725987057693) (lf 9396019212) (lf 68725987057693) (lf 68725987057693)) (node (lf 1056863) (lf 107756703416340) (lf 1056863) (lf 1056863))) (node (node (lf 319523) (lf 1080969471201927232) (lf 127557845188696) (lf 319523)) (node (lf 57730333745221) (lf 837768495059386420) (lf 57730333745221) (lf 57730333745221)) (node (lf 7315693637) (lf 14094426194) (lf 7315693637) (lf 7315693637)) (node (lf 3260709) (lf 990893079265738788) (lf 3260709) (lf 3260709))))) (node (node (node (node (lf 1106053) (lf 3326259) (lf 1098986069003108388) (lf 1106053)) (node (lf 1035923583015338118) (lf 1008918479804039244) (lf 9003056064037875679324) (lf 1035923583015338118)) (node (lf 8560262138234951729288) (lf 8265060178308352278580) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 15638257831) (lf 76974940848136) (lf 15638257831) (lf 15638257831))) (node (node (lf 13624500363) (lf 3162467) (lf 111061815083046) (lf 13624500363)) (node (lf 63225610002451) (lf 7527082309176361648144) (lf 63225610002451) (lf 63225610002451)) (node (lf 8781650092016033906830) (lf 1008908579434659898) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 7449927727) (lf 120955406614536) (lf 7449927727) (lf 7449927727))) (node (node (lf 29139004465171) (lf 878297595318222876) (lf 972878680487854136) (lf 29139004465171)) (node (lf 35737953558581) (lf 8855247889082935050268) (lf 35737953558581) (lf 35737953558581)) (node (lf 8120901705) (lf 8265123241897275113548) (lf 8120901705) (lf 8120901705)) (node (lf 16577880279) (lf 9002956940865608237068) (lf 16577880279) (lf 16577880279))) (node (node (lf 990879889489084556) (lf 864791194952532022) (lf 120959433146436) (lf 990879889489084556)) (node (lf 581699) (lf 7600896323561772761134) (lf 581699) (lf 581699)) (node (lf 1827035) (lf 107764957872164) (lf 1827035) (lf 1827035)) (node (lf 8658067577) (lf 14764703764) (lf 8658067577) (lf 8658067577)))) (node (node (node (lf 1409359877) (lf 3506497) (lf 990907372917112868) (lf 1409359877)) (node (lf 1333122668064702472) (lf 981902379597906006) (lf 1333122668064702472) (lf 1333122668064702472)) (node (lf 129207314800843) (lf 981883682867068980) (lf 129207314800843) (lf 129207314800843)) (node (lf 108807751488355205487820872) (lf 74770817515528) (lf 108807751488355205487820872) (lf 108807751488355205487820872))) (node (node (lf 10537246853) (lf 3506545) (lf 101166478721066) (lf 10537246853)) (node (lf 8929043885775664726162) (lf 7527136352371890192400) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 5973368901) (lf 8855355995265201438784) (lf 5973368901) (lf 5973368901)) (node (lf 1657395039200723052) (lf 909804095509004300) (lf 1657395039200723052) (lf 1657395039200723052))) (node (node (lf 12416376969) (lf 1008895937198424092) (lf 120958627840056) (lf 12416376969)) (node (lf 33539064487979) (lf 7600923335263932383260) (lf 33539064487979) (lf 33539064487979)) (node (lf 138003542139091) (lf 1080983765390327898) (lf 138003542139091) (lf 138003542139091)) (node (lf 113643749955258445145505848) (lf 127550328438804) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 1319055) (lf 900827140340645946) (lf 8707908145663846449220) (lf 1319055)) (node (lf 1026932878448541828) (lf 8855355985369596788782) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 1153045214564941984) (lf 1098983323848310826) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 3219847) (lf 801731996492808228) (lf 3219847) (lf 3219847)))) (node (node (node (lf 9597689991) (lf 3539273) (lf 7453250308979743342630) (lf 9597689991)) (node (lf 15839084684) (lf 123158389555296) (lf 15839084684) (lf 15839084684)) (node (lf 59928551661581) (lf 8855301946572114755638) (lf 59928551661581) (lf 59928551661581)) (node (lf 16846266603) (lf 9002758780282980319240) (lf 16846266603) (lf 16846266603))) (node (node (lf 13892706443) (lf 3539325) (lf 9003001993354556440618) (lf 13892706443)) (node (lf 31339638464533) (lf 8855355968876922372112) (lf 31339638464533) (lf 31339638464533)) (node (lf 6241689621) (lf 981890280205271104) (lf 6241689621) (lf 6241689621)) (node (lf 16443662547) (lf 7453232280287582666764) (lf 16443662547) (lf 16443662547))) (node (node (lf 3959660571) (lf 918841538044854318) (lf 990899676335603772) (lf 3959660571)) (node (lf 35738222026781) (lf 7896125283639350624284) (lf 35738222026781) (lf 35738222026781)) (node (lf 68725987057755) (lf 945860934235734024) (lf 68725987057755) (lf 68725987057755)) (node (lf 68727329366109) (lf 97860561813524) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 6510092321) (lf 927847087293972544) (lf 134153975529546) (lf 6510092321)) (node (lf 8486466157489772093634) (lf 7896026217641687826484) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 1990891) (lf 945863686705791044) (lf 1990891) (lf 1990891)) (node (lf 3293461) (lf 882803388063301668) (lf 3293461) (lf 3293461)))) (node (node (node (lf 9731907717) (lf 3424599) (lf 8117396146029278461990) (lf 9731907717)) (node (lf 8781505959233624260750) (lf 8264843985735028801552) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 1062962225558880396) (lf 7600923351756606799930) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 13429788193594314408012) (lf 909801896486076424) (lf 13429788193594314408012) (lf 13429788193594314408012))) (node (node (lf 9731940489) (lf 864770297587589136) (lf 111062620389426) (lf 9731940489)) (node (lf 1499191) (lf 7084333436405832597532) (lf 1499191) (lf 1499191)) (node (lf 119311441649815) (lf 927851482723237960) (lf 119311441649815) (lf 119311441649815)) (node (lf 8389566565) (lf 8117450174931155845132) (lf 8389566565) (lf 8389566565))) (node (node (lf 33537051025421) (lf 864790095440904244) (lf 1098993765584617532) (lf 33537051025421)) (node (lf 516143) (lf 1080949680529866780) (lf 516143) (lf 516143)) (node (lf 68725718491165) (lf 1062954524816015372) (lf 68725718491165) (lf 68725718491165)) (node (lf 909407) (lf 127550328635412) (lf 909407) (lf 909407))) (node (node (lf 1400995) (lf 105561169879104) (lf 129757136912476) (lf 1400995)) (node (lf 12101532526851584983048) (lf 7896071253637961613364) (lf 12101532526851584983048) (lf 12101532526851584983048)) (node (lf 6778560549) (lf 14496292952) (lf 6778560549) (lf 6778560549)) (node (lf 3424553) (lf 107756703416356) (lf 3424553) (lf 3424553))))) (node (node (node (node (lf 1597573) (lf 3424567) (lf 1044943972181000228) (lf 1597573)) (node (lf 2617548809) (lf 112163273244748) (lf 2617548809) (lf 2617548809)) (node (lf 50033081294923) (lf 7896134304032744914996) (lf 50033081294923) (lf 50033081294923)) (node (lf 16577781927) (lf 747672307484491784) (lf 16577781927) (lf 16577781927))) (node (node (lf 42333143965709) (lf 3309923) (lf 120957419880486) (lf 42333143965709)) (node (lf 92487031301390908245950482) (lf 810727106085814288) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 7718264915) (lf 7527172407557188288576) (lf 7718264915) (lf 7718264915)) (node (lf 16175194319) (lf 8117513223126915891208) (lf 16175194319) (lf 16175194319))) (node (node (lf 1237015) (lf 878301993364799516) (lf 1098979471933276216) (lf 1237015)) (node (lf 66524816023607) (lf 7379517370382741323804) (lf 66524816023607) (lf 66524816023607)) (node (lf 14564384969) (lf 1080976068808933452) (lf 14564384969) (lf 14564384969)) (node (lf 16577650871) (lf 8560280119092047478796) (lf 16577650871) (lf 16577650871))) (node (node (lf 120957017759884) (lf 927848737836482614) (lf 7969939303522319876164) (lf 120957017759884)) (node (lf 1630403) (lf 7527136368864564609070) (lf 1630403) (lf 1630403)) (node (lf 12987084341976450695256) (lf 1564708) (lf 12987084341976450695256) (lf 12987084341976450695256)) (node (lf 8658034801) (lf 972892974139195412) (lf 8658034801) (lf 8658034801)))) (node (node (node (lf 2483134469) (lf 3195205) (lf 1044953867785797668) (lf 2483134469)) (node (lf 10994736874783047434250) (lf 117658683932758) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 8634004080183119200394) (lf 1008905280899776564) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 131957033582820) (lf 972852292208590856) (lf 131957033582820) (lf 131957033582820))) (node (node (lf 1171471) (lf 3408249) (lf 107763548586026) (lf 1171471)) (node (lf 33538930286643) (lf 8265006115321614434320) (lf 33538930286643) (lf 33538930286643)) (node (lf 7852499027) (lf 8265069192104676802624) (lf 7852499027) (lf 7852499027)) (node (lf 16175194345) (lf 747674506507878412) (lf 16175194345) (lf 16175194345))) (node (node (lf 14563942537) (lf 89620667629596) (lf 7969939296925250109496) (lf 14563942537)) (node (lf 94905178124558541550600218) (lf 8855301932278463594524) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 138003542139035) (lf 123153624793184) (lf 138003542139035) (lf 138003542139035)) (node (lf 8389615723) (lf 91263491948564) (lf 8389615723) (lf 8389615723))) (node (node (lf 1269903) (lf 1008908582051905594) (lf 115462009143366) (lf 1269903)) (node (lf 98531217821735768226848834) (lf 927837189072076846) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 876647) (lf 882810542673657912) (lf 876647) (lf 876647)) (node (lf 3318163) (lf 11140382756) (lf 3318163) (lf 3318163)))) (node (node (node (lf 11208351879) (lf 3293515) (lf 8707628905994274553894) (lf 11208351879)) (node (lf 11142112669538808283150) (lf 10939760760) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 12249124504285601103884) (lf 8265042165009354391606) (lf 12249124504285601103884) (lf 12249124504285601103884)) (node (lf 16040943787) (lf 97865662087176) (lf 16040943787) (lf 16040943787))) (node (node (lf 7600842263877932630150) (lf 3441023) (lf 8560118010396182773810) (lf 7600842263877932630150)) (node (lf 64325524299813) (lf 8265105194513416765456) (lf 64325524299813) (lf 64325524299813)) (node (lf 12544308438262308438036) (lf 1080969471739166784) (lf 12544308438262308438036) (lf 12544308438262308438036)) (node (lf 16846315731) (lf 765688906493804556) (lf 16846315731) (lf 16846315731))) (node (node (lf 10537361555) (lf 981891932828155950) (lf 13288128572) (lf 10537361555)) (node (lf 68723570860061) (lf 918820093944234012) (lf 68723570860061) (lf 68723570860061)) (node (lf 6241869853) (lf 1098983321566609416) (lf 6241869853) (lf 6241869853)) (node (lf 114852675792889672658419804) (lf 1044932977064558612) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 15100813469) (lf 981890282822516800) (lf 8707854105766852788298) (lf 15100813469)) (node (lf 8486466157489704943750) (lf 819754096549871668) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 1990819) (lf 1062972120760156228) (lf 1990819) (lf 1990819)) (node (lf 3440925) (lf 990889780730806308) (lf 3440925) (lf 3440925)))) (node (node (node (lf 1138699) (lf 3440987) (lf 909818389160493094) (lf 1138699)) (node (lf 16174817455) (lf 6641611572038928285712) (lf 16174817455) (lf 16174817455)) (node (lf 1695823) (lf 8855301948771138011194) (lf 1695823) (lf 1695823)) (node (lf 15906726093) (lf 1044909887320457224) (lf 15906726093) (lf 15906726093))) (node (node (lf 1543675923) (lf 918823943845543952) (lf 118759201898546) (lf 1543675923)) (node (lf 101717107957911) (lf 8264925057125391384604) (lf 101717107957911) (lf 101717107957911)) (node (lf 9076798002144061571222) (lf 963880279742267464) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 134706416615604) (lf 108861046964236) (lf 134706416615604) (lf 134706416615604))) (node (node (lf 51129237020685) (lf 1008905279020367907) (lf 1044956066809086012) (lf 51129237020685)) (node (lf 1564847) (lf 7084360467899201519662) (lf 1564847) (lf 1564847)) (node (lf 123709890863261) (lf 12818284564) (lf 123709890863261) (lf 123709890863261)) (node (lf 2105583) (lf 945863679390810132) (lf 2105583) (lf 2105583))) (node (node (lf 1368103) (lf 918844286085726280) (lf 134156257230956) (lf 1368103)) (node (lf 128106595147973) (lf 864790092555223092) (lf 128106595147973) (lf 128106595147973)) (node (lf 16443613413) (lf 15570108511) (lf 16443613413) (lf 16443613413)) (node (lf 3162411) (lf 120952453562404) (lf 3162411) (lf 3162411))))) (node (node (node (node (lf 1597575) (lf 3178813) (lf 1062960569982205988) (lf 1597575)) (node (lf 7046750217) (lf 981897981551394894) (lf 7046750217) (lf 7046750217)) (node (lf 99739700883462732043010058) (lf 927840487606960180) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 7584161895) (lf 9126969352) (lf 7584161895) (lf 7584161895))) (node (node (lf 9731940491) (lf 3244397) (lf 9002956955159259398182) (lf 9731940491)) (node (lf 133602945179827) (lf 819734305072136208) (lf 133602945179827) (lf 133602945179827)) (node (lf 133605092909203) (lf 8265042170506912530496) (lf 133605092909203) (lf 133605092909203)) (node (lf 16040911055) (lf 8560262102494514708488) (lf 16040911055) (lf 16040911055))) (node (node (lf 1237127) (lf 900809546141335580) (lf 8117450199120411656248) (lf 1237127)) (node (lf 8120639541) (lf 7379535384781250838556) (lf 8120639541) (lf 8120639541)) (node (lf 51133398278219) (lf 1008919574282502222) (lf 51133398278219) (lf 51133398278219)) (node (lf 66528306077785) (lf 91262015537172) (lf 66528306077785) (lf 66528306077785))) (node (node (lf 778273) (lf 1008906383028650038) (lf 9002956971651933814852) (lf 778273)) (node (lf 5167980613) (lf 8855301942174068244526) (lf 5167980613) (lf 5167980613)) (node (lf 12987084341976450662432) (lf 127556167467044) (lf 12987084341976450662432) (lf 12987084341976450662432)) (node (lf 8657969217) (lf 990910671452045332) (lf 8657969217) (lf 8657969217)))) (node (node (node (lf 4630814725) (lf 3162439) (lf 1062970465587003428) (lf 4630814725)) (node (lf 15772016811) (lf 119854821228611) (lf 15772016811) (lf 15772016811)) (node (lf 51132458688581) (lf 7527109351664846848054) (lf 51132458688581) (lf 51132458688581)) (node (lf 131957033566408) (lf 1098953083654012936) (lf 131957033566408) (lf 131957033566408))) (node (node (lf 5301739535) (lf 3506553) (lf 9002920928561263624234) (lf 5301739535)) (node (lf 33538661834773) (lf 7527172381168909221904) (lf 33538661834773) (lf 33538661834773)) (node (lf 7852417045) (lf 8043744292016778559552) (lf 7852417045) (lf 7852417045)) (node (lf 1153054011731837160) (lf 9395535884) (lf 1153054011731837160) (lf 1153054011731837160))) (node (node (lf 118757994446984) (lf 810743601377476654) (lf 9002983986652628320312) (lf 118757994446984)) (node (lf 138001260109979) (lf 7600959364060951412764) (lf 138001260109979) (lf 138001260109979)) (node (lf 9224371956933029675210) (lf 860280996443275272) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 8255135803) (lf 945847186716147732) (lf 8255135803) (lf 8255135803))) (node (node (lf 1564823) (lf 102265521143866) (lf 134153707094086) (lf 1564823)) (node (lf 118211393167559) (lf 1008901982096457774) (lf 118211393167559) (lf 118211393167559)) (node (lf 1925349) (lf 1564732) (lf 1925349) (lf 1925349)) (node (lf 3293453) (lf 1062940778772611108) (lf 3293453) (lf 3293453)))) (node (node (node (lf 13356032135) (lf 3408207) (lf 7453286337776762372134) (lf 13356032135)) (node (lf 11745452199) (lf 6715317483540607893520) (lf 11745452199) (lf 11745452199)) (node (lf 130306960629963) (lf 918834387595395126) (lf 130306960629963) (lf 130306960629963)) (node (lf 9224444023324234301610) (lf 9002812823478508863496) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 10035172900632860393480) (lf 102265520676922) (lf 1044932977064640562) (lf 10035172900632860393480)) (node (lf 93091568025198314593222676) (lf 8855446040869469945872) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 103367511432038939215151174) (lf 7896125307828606435400) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 2007157) (lf 8560117989505461846028) (lf 2007157) (lf 2007157))) (node (node (lf 12550627475) (lf 1080971124630487086) (lf 14093533244) (lf 12550627475)) (node (lf 68723570810909) (lf 927827293467426844) (lf 68723570810909) (lf 68723570810909)) (node (lf 8389402717) (lf 860285394758287372) (lf 8389402717) (lf 8389402717)) (node (lf 114852675792886373586534460) (lf 945857082320945172) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 15100813457) (lf 1008911876090257472) (lf 127557442535506) (lf 15100813457)) (node (lf 40136939708425) (lf 7896044232040197341236) (lf 40136939708425) (lf 40136939708425)) (node (lf 7852597349) (lf 13556768842) (lf 7852597349) (lf 7852597349)) (node (lf 3359007) (lf 882806686598234148) (lf 3359007) (lf 3359007)))) (node (node (node (lf 9597722763) (lf 3318163) (lf 1044926379994873894) (lf 9597722763)) (node (lf 1974417) (lf 8264925050528321617936) (lf 1974417) (lf 1974417)) (node (lf 12322920488879339913230) (lf 8265042167208377647162) (lf 12322920488879339913230) (lf 12322920488879339913230)) (node (lf 1080994218402152652) (lf 7748515291257270468616) (lf 1080994218402152652) (lf 1080994218402152652))) (node (node (lf 5570256915) (lf 981891930814890000) (lf 134152364916786) (lf 5570256915)) (node (lf 100617327796375) (lf 6715425576528734748700) (lf 100617327796375) (lf 100617327796375)) (node (lf 6510288983) (lf 1008916275747618888) (lf 6510288983) (lf 6510288983)) (node (lf 16443539636) (lf 8707773006888699510796) (lf 16443539636) (lf 16443539636))) (node (node (lf 85837127537679366701088780) (lf 1080962874132160564) (lf 108864805060676) (lf 85837127537679366701088780)) (node (lf 96718788228421268288241696) (lf 8855247898978539700270) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 1008927827197264028) (lf 778260) (lf 1008927827197264028) (lf 1008927827197264028)) (node (lf 2056415) (lf 1062957271447273492) (lf 2056415) (lf 2056415))) (node (node (lf 30239724199943) (lf 1008916280780783688) (lf 8560280157574954451026) (lf 30239724199943)) (node (lf 128106595147913) (lf 7896107282434980642868) (lf 128106595147913) (lf 128106595147913)) (node (lf 1892455) (lf 16376127604) (lf 1892455) (lf 1892455)) (node (lf 3326251) (lf 891820483057057828) (lf 3326251) (lf 3326251)))))) (node (node (node (node (node (lf 155655) (lf 3162419) (lf 990899676335603748) (lf 155655)) (node (lf 127005875298439) (lf 927853686511222860) (lf 9003002018643323879512) (lf 127005875298439)) (node (lf 1044953874296258756) (lf 7600977391653600460852) (lf 1044953874296258756) (lf 1044953874296258756)) (node (lf 16040927463) (lf 630578717038575624) (lf 16040927463) (lf 16040927463))) (node (node (lf 13624270987) (lf 3490145) (lf 8560172046994641551398) (lf 13624270987)) (node (lf 63225610018867) (lf 6862999522521609830416) (lf 63225610018867) (lf 63225610018867)) (node (lf 999912930287337614) (lf 918836586887086138) (lf 999912930287337614) (lf 999912930287337614)) (node (lf 7584210991) (lf 8707773004689676255240) (lf 7584210991) (lf 7584210991))) (node (node (lf 14161240211) (lf 89619862355984) (lf 9003001997752602951730) (lf 14161240211)) (node (lf 9076653869361651826838) (lf 7600869292068403839004) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 66526426882121) (lf 8265105227498765598796) (lf 66526426882121) (lf 66526426882121)) (node (lf 8121147447) (lf 129751768203276) (lf 8121147447) (lf 8121147447))) (node (node (lf 121506572230797) (lf 98964368547892) (lf 8707773037675025088580) (lf 121506572230797)) (node (lf 1153027620231119008) (lf 8855256906177794457646) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 778327) (lf 105015306240036) (lf 778327) (lf 778327)) (node (lf 1958079) (lf 1062960569982205972) (lf 1958079) (lf 1958079)))) (node (node (node (lf 1597587) (lf 3408193) (lf 15838576676) (lf 1597587)) (node (lf 1333122668064718884) (lf 113262784872526) (lf 1333122668064718884) (lf 1333122668064718884)) (node (lf 113813212455051) (lf 963869284625989684) (lf 113813212455051) (lf 113813212455051)) (node (lf 8121098345) (lf 747672307484622856) (lf 8121098345) (lf 8121098345))) (node (node (lf 10537279629) (lf 3441009) (lf 9003001991155533185062) (lf 10537279629)) (node (lf 133603213631667) (lf 837748703581650960) (lf 133603213631667) (lf 133603213631667)) (node (lf 1089990970752647314) (lf 7896125303430559924288) (lf 1089990970752647314) (lf 1089990970752647314)) (node (lf 13577380161132323242088) (lf 76968230027276) (lf 13577380161132323242088) (lf 13577380161132323242088))) (node (node (lf 12282159239) (lf 963859940924637212) (lf 111063023042616) (lf 12282159239)) (node (lf 12953526453) (lf 837755300919853084) (lf 12953526453) (lf 12953526453)) (node (lf 104576584825608357357895706) (lf 1080981566367072342) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 113643749955258445950943288) (lf 115454224138260) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 86441664369572614215221262) (lf 864793393975787578) (lf 8560280149878373056580) (lf 86441664369572614215221262)) (node (lf 918844288368394372) (lf 900815591039369262) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 1153045214564942040) (lf 12819185706) (lf 1153045214564942040) (lf 1153045214564942040)) (node (lf 141303352131776) (lf 1062977062656868372) (lf 141303352131776) (lf 141303352131776)))) (node (node (node (lf 1105927) (lf 3424585) (lf 6567806593440074252326) (lf 1105927)) (node (lf 1400973) (lf 1080987068958376032) (lf 1400973) (lf 1400973)) (node (lf 59928551710733) (lf 7896071254737473241142) (lf 59928551710733) (lf 59928551710733)) (node (lf 7449960523) (lf 8117315064743311228936) (lf 7449960523) (lf 7449960523))) (node (node (lf 11745239183) (lf 3416479) (lf 129753781469226) (lf 11745239183)) (node (lf 33538930286629) (lf 8855337954478412857360) (lf 33538930286629) (lf 33538930286629)) (node (lf 5973254165) (lf 8265123235300205346880) (lf 5973254165) (lf 5973254165)) (node (lf 7718199347) (lf 6789149493632830849036) (lf 7718199347) (lf 7718199347))) (node (node (lf 1269787) (lf 878307492130979886) (lf 13153894460) (lf 1269787)) (node (lf 1126004372998013082) (lf 900805695434719260) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 1810525) (lf 909832137216704520) (lf 1810525) (lf 1810525)) (node (lf 16846119099) (lf 1098969576328445972) (lf 16846119099) (lf 16846119099))) (node (node (lf 6509830173) (lf 918839888039215168) (lf 120959835799626) (lf 6509830173)) (node (lf 127008023109831) (lf 7084369478396991160372) (lf 127008023109831) (lf 127008023109831)) (node (lf 1990887) (lf 13154902084) (lf 1990887) (lf 1990887)) (node (lf 3457297) (lf 972870983906312228) (lf 3457297) (lf 3457297)))) (node (node (node (lf 4899086345) (lf 3424597) (lf 7231952430489609371686) (lf 4899086345)) (node (lf 16040452239) (lf 7600761199080276983824) (lf 16040452239) (lf 16040452239)) (node (lf 130306960629901) (lf 100063880609846) (lf 130306960629901) (lf 130306960629901)) (node (lf 68727060930637) (lf 8560117987306438590472) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 1224996691971768328) (lf 783715955024183312) (lf 8707746006181656166450) (lf 1224996691971768328)) (node (lf 134152768102578) (lf 79173159682064) (lf 134152768102578) (lf 134152768102578)) (node (lf 135804250415315) (lf 918844283468480584) (lf 135804250415315) (lf 135804250415315)) (node (lf 68727597867061) (lf 7453367388276404027404) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 8043618171440365453450) (lf 819754099167117364) (lf 16375513148) (lf 8043618171440365453450)) (node (lf 532543) (lf 981870488995971100) (lf 532543) (lf 532543)) (node (lf 8389369933) (lf 14966423564) (lf 8389369933) (lf 8389369933)) (node (lf 1007735) (lf 491540) (lf 1007735) (lf 1007735))) (node (node (lf 352291) (lf 1080971125838446656) (lf 129756868477016) (lf 352291)) (node (lf 48933166948361) (lf 7379562419573154644020) (lf 48933166948361) (lf 48933166948361)) (node (lf 7315693605) (lf 14093639762) (lf 7315693605) (lf 7315693605)) (node (lf 3309861) (lf 1044936275599491108) (lf 3309861) (lf 3309861))))) (node (node (node (node (lf 1138821) (lf 3375413) (lf 13288128548) (lf 1138821)) (node (lf 1035927981061849222) (lf 1080976071694614604) (lf 9003074078436385194076) (lf 1035927981061849222)) (node (lf 1044953874296258696) (lf 8855355988668131672116) (lf 1044953874296258696) (lf 1044953874296258696)) (node (lf 16040911047) (lf 8117197971152999383048) (lf 16040911047) (lf 16040911047))) (node (node (lf 7453250302387237781643) (lf 3195235) (lf 7748542329347709157414) (lf 7453250302387237781643)) (node (lf 63225878437907) (lf 8264952072126085890064) (lf 63225878437907) (lf 63225878437907)) (node (lf 1728595) (lf 1080966173204283450) (lf 1728595) (lf 1728595)) (node (lf 7449731119) (lf 127552476479496) (lf 7449731119) (lf 7449731119))) (node (node (lf 29139004465157) (lf 810737553593761820) (lf 990893079265771576) (lf 29139004465157)) (node (lf 3825655861) (lf 810733702887145500) (lf 3825655861) (lf 3825655861)) (node (lf 66526963769417) (lf 981896877275037772) (lf 66526963769417) (lf 66526963769417)) (node (lf 16577880247) (lf 8117540246923703418892) (lf 16577880247) (lf 16577880247))) (node (node (lf 120957017759898) (lf 878307492667850806) (lf 127556503011396) (lf 120957017759898)) (node (lf 614467) (lf 8264979110216524578862) (lf 614467) (lf 614467)) (node (lf 1827031) (lf 108864469516324) (lf 1827031) (lf 1827031)) (node (lf 8658067569) (lf 15570108436) (lf 8658067569) (lf 8658067569)))) (node (node (node (lf 2483101701) (lf 3522881) (lf 1044950569250865188) (lf 2483101701)) (node (lf 1400875) (lf 1008923975214694486) (lf 1400875) (lf 1400875)) (node (lf 120410416439435) (lf 981883683135504436) (lf 120410416439435) (lf 120410416439435)) (node (lf 132506789404873) (lf 882780298319003656) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 13758472325) (lf 3539313) (lf 909820588183748650) (lf 13758472325)) (node (lf 8929061900174174208146) (lf 7600923328666862616592) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 7852466259) (lf 918839885153534016) (lf 7852466259) (lf 7852466259)) (node (lf 1657395039200723048) (lf 9395404812) (lf 1657395039200723048) (lf 1657395039200723048))) (node (node (lf 14563860617) (lf 1008913529384468508) (lf 127555697705016) (lf 14563860617)) (node (lf 33539064422427) (lf 7896071240443822080028) (lf 33539064422427) (lf 33539064422427)) (node (lf 121510733439131) (lf 119855089909850) (lf 121510733439131) (lf 121510733439131)) (node (lf 113643749955257345633878072) (lf 129749620129812) (lf 113643749955257345633878072) (lf 113643749955257345633878072))) (node (node (lf 1564833) (lf 918836589504331834) (lf 9003056050843736145988) (lf 1564833)) (node (lf 1630279) (lf 918829989548884014) (lf 1630279) (lf 1630279)) (node (lf 1153045214564909216) (lf 882810542271004722) (lf 1153045214564909216) (lf 1153045214564909216)) (node (lf 3227907) (lf 91263491948580) (lf 3227907) (lf 3227907)))) (node (node (node (lf 10134560903) (lf 3162443) (lf 93469628776486) (lf 10134560903)) (node (lf 1433647) (lf 131954482544752) (lf 1433647) (lf 1433647)) (node (lf 59929625468941) (lf 864791192066850870) (lf 59929625468941) (lf 59929625468941)) (node (lf 15906726091) (lf 93467615510536) (lf 15906726091) (lf 15906726091))) (node (node (lf 11745222791) (lf 3359103) (lf 828760191998033970) (lf 11745222791)) (node (lf 64325255864357) (lf 918813496874467344) (lf 64325255864357) (lf 64325255864357)) (node (lf 7852498965) (lf 8855446067257749012544) (lf 7852498965) (lf 7852498965)) (node (lf 16443662515) (lf 91268860657676) (lf 16443662515) (lf 16443662515))) (node (node (lf 6107144219) (lf 927837191689322542) (lf 1044942872669356092) (lf 6107144219)) (node (lf 68723839311931) (lf 8043699236229295472668) (lf 68723839311931) (lf 68723839311931)) (node (lf 53332555816989) (lf 990896930509520904) (lf 53332555816989) (lf 53332555816989)) (node (lf 68727329366077) (lf 882803388063301652) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 1319069) (lf 927848738507571264) (lf 9002956974950468698186) (lf 1319069)) (node (lf 7896134315035445444742) (lf 8264961099116549947444) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 1925315) (lf 990899682979577924) (lf 1925315) (lf 1925315)) (node (lf 3326229) (lf 909824986230177828) (lf 3326229) (lf 3326229)))) (node (node (node (lf 13490004101) (lf 3490135) (lf 8707691956389057855526) (lf 13490004101)) (node (lf 1581231) (lf 8855139796094808195088) (lf 1581231) (lf 1581231)) (node (lf 1062970472097464460) (lf 7896071256936496496698) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 13429788191944845590604) (lf 9127297032) (lf 13429788191944845590604) (lf 13429788191944845590604))) (node (node (lf 10805715085) (lf 864780748316999696) (lf 7969903264829696196658) (lf 10805715085)) (node (lf 93696104730989123407855638) (lf 7379481341585722294300) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 135804116164807) (lf 8265105225299742343240) (lf 135804116164807) (lf 135804116164807)) (node (lf 68727329300533) (lf 8560172032700990390284) (lf 68727329300533) (lf 68727329300533))) (node (node (lf 33537319477269) (lf 918841538447507508) (lf 990910671452045372) (lf 33537319477269)) (node (lf 1581247) (lf 1080949680798302236) (lf 1581247) (lf 1581247)) (node (lf 123709890977997) (lf 1062972117002059788) (lf 123709890977997) (lf 123709890977997)) (node (lf 115457138689183988937637950) (lf 134148203708436) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 1466531) (lf 107215269593152) (lf 134155183489116) (lf 1466531)) (node (lf 12101532535098123534344) (lf 8043645206227906461748) (lf 12101532535098123534344) (lf 12101532535098123534344)) (node (lf 15906709733) (lf 14764728412) (lf 15906709733) (lf 15906709733)) (node (lf 3457321) (lf 111055640952868) (lf 3457321) (lf 3457321))))) (node (node (node (node (lf 1138823) (lf 3359035) (lf 13556596772) (lf 1138823)) (node (lf 7046750245) (lf 112161125793868) (lf 7046750245) (lf 7046750245)) (node (lf 58829174317131) (lf 8265069185507607035956) (lf 58829174317131) (lf 58829174317131)) (node (lf 15503777959) (lf 801715503818244104) (lf 15503777959) (lf 15503777959))) (node (node (lf 9887580933094851559428) (lf 3342691) (lf 127554489745446) (lf 9887580933094851559428)) (node (lf 92487031319405306755432466) (lf 7084369458605781860368) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 6107586579) (lf 7600959383852160712768) (lf 6107586579) (lf 6107586579)) (node (lf 16175194287) (lf 8560235080896750436360) (lf 16175194287) (lf 16175194287))) (node (node (lf 5838659603) (lf 837759151358033948) (lf 107764488110136) (lf 5838659603)) (node (lf 8120639543) (lf 7527091322972686172188) (lf 8120639543) (lf 8120639543)) (node (lf 15101272265) (lf 1080976069077368908) (lf 15101272265) (lf 15101272265)) (node (lf 1112522164304265398) (lf 8707854071681992327180) (lf 1112522164304265398) (lf 1112522164304265398))) (node (node (lf 270363) (lf 963877534855512118) (lf 8117513256112264724548) (lf 270363)) (node (lf 1663171) (lf 7896071250339426730030) (lf 1663171) (lf 1663171)) (node (lf 12986944728738600517664) (lf 778276) (lf 12986944728738600517664) (lf 12986944728738600517664)) (node (lf 8658034785) (lf 990907372917112852) (lf 8658034785) (lf 8658034785)))) (node (node (node (lf 4630618117) (lf 3227973) (lf 1062968266563715108) (lf 4630618117)) (node (lf 10994736881380117200906) (lf 117660831416406) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 8634058123378647646346) (lf 1080962874669400116) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 1080992019110461640) (lf 990866690986508296) (lf 1080992019110461640) (lf 1080992019110461640))) (node (node (lf 1140973579) (lf 3424633) (lf 7969876238833885413418) (lf 1140973579)) (node (lf 31339638579237) (lf 8855301925681393827856) (lf 31339638579237) (lf 31339638579237)) (node (lf 6241804309) (lf 8855365002464456196160) (lf 6241804309) (lf 6241804309)) (node (lf 16175177961) (lf 828739301008506892) (lf 16175177961) (lf 16175177961))) (node (node (lf 14564139169) (lf 107212853674012) (lf 8560235107285029503032) (lf 14564139169)) (node (lf 94905178124557991190806554) (lf 864776898415689756) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 138003407855819) (lf 131949717815408) (lf 138003407855819) (lf 138003407855819)) (node (lf 8389615707) (lf 882796790993436692) (lf 8389615707) (lf 8389615707))) (node (node (lf 1564827) (lf 1080966176089964602) (lf 118760544075846) (lf 1564827)) (node (lf 98530627489893313900199942) (lf 963865986091106350) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 942187) (lf 12819300408) (lf 942187) (lf 942187)) (node (lf 3326211) (lf 945847186716147748) (lf 3326211) (lf 3326211)))) (node (node (node (lf 13355835527) (lf 3342667) (lf 9002776811174164250662) (lf 13355835527)) (node (lf 11142328850567594852390) (lf 13087244408) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 121509793849541) (lf 8855337975369133785142) (lf 121509793849541) (lf 121509793849541)) (node (lf 16846250187) (lf 7748434226463977652232) (lf 16846250187) (lf 16846250187))) (node (node (lf 1187857) (lf 3473791) (lf 9002839868166017318962) (lf 1187857)) (node (lf 64325524299797) (lf 963849493148254224) (lf 64325524299797) (lf 64325524299797)) (node (lf 1761367) (lf 1080969472007602240) (lf 1761367) (lf 1761367)) (node (lf 16846315699) (lf 801717703512834060) (lf 16846315699) (lf 16846315699))) (node (node (lf 10537361547) (lf 1008901984982138926) (lf 972886377069330492) (lf 10537361547)) (node (lf 35738221977629) (lf 918820094212669468) (lf 35738221977629) (lf 35738221977629)) (node (lf 68725718605901) (lf 105012755857420) (lf 68725718605901) (lf 68725718605901)) (node (lf 114852675792889672658419772) (lf 1098976173398310932) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 1319057) (lf 981891934036115520) (lf 9003002010946742485066) (lf 1319057)) (node (lf 1646665) (lf 7084387492795500675124) (lf 1646665) (lf 1646665)) (node (lf 8929278100447367282850) (lf 1098986074036666436) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3473693) (lf 1044932977064558628) (lf 3473693) (lf 3473693)))) (node (node (node (lf 2885787659) (lf 3473755) (lf 11140562982) (lf 2885787659)) (node (lf 16174669969) (lf 7084333429808762830864) (lf 16174669969) (lf 16174669969)) (node (lf 61028197556295) (lf 864793391090106426) (lf 61028197556295) (lf 61028197556295)) (node (lf 16175177957) (lf 1098953083654209544) (lf 16175177957) (lf 16175177957))) (node (node (lf 3422724115) (lf 918841536031588368) (lf 120958225186866) (lf 3422724115)) (node (lf 135802102669491) (lf 8855220867485170778140) (lf 135802102669491) (lf 135802102669491)) (node (lf 9076798002144061472918) (lf 8265123239698251857992) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 16443654324) (lf 111060070252556) (lf 16443654324) (lf 16443654324))) (node (node (lf 51131384569877) (lf 1008905279020490804) (lf 1098999263142838332) (lf 51131384569877)) (node (lf 1581121) (lf 7379508373079091216430) (lf 1581121) (lf 1581121)) (node (lf 123160135155916) (lf 107764957872148) (lf 123160135155916) (lf 123160135155916)) (node (lf 2105535) (lf 972885277557686292) (lf 2105535) (lf 2105535))) (node (node (lf 3691372583) (lf 963880284506996808) (lf 8117540285406610391122) (lf 3691372583)) (node (lf 110514274869385) (lf 864790092823658548) (lf 110514274869385) (lf 110514274869385)) (node (lf 15906676933) (lf 15839256684) (lf 15906676933) (lf 15906676933)) (node (lf 3244331) (lf 127550328635428) (lf 3244331) (lf 3244331))))) (node (node (node (node (lf 1204363) (lf 3244349) (lf 14093533220) (lf 1204363)) (node (lf 3825508361) (lf 1008919579315667022) (lf 3825508361) (lf 3825508361)) (node (lf 99740291179273090748661770) (lf 8043744285419708792884) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 8121032807) (lf 945830694041583624) (lf 8121032807) (lf 8121032807))) (node (node (lf 112709673787531) (lf 3342701) (lf 8560262118987189125158) (lf 112709673787531)) (node (lf 102816485367955) (lf 819734305340571664) (lf 102816485367955) (lf 102816485367955)) (node (lf 133605361344659) (lf 8855337980866691924032) (lf 133605361344659) (lf 133605361344659)) (node (lf 16040911023) (lf 8560280116893024223240) (lf 16040911023) (lf 16040911023))) (node (node (lf 1499287) (lf 900827138327379996) (lf 8560172056890246201400) (lf 1499287)) (node (lf 8120705081) (lf 7527109337371195686940) (lf 8120705081) (lf 8120705081)) (node (lf 67626072694859) (lf 1080977168320561230) (lf 67626072694859) (lf 67626072694859)) (node (lf 66528306077753) (lf 97859890610196) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 221207) (lf 1008913531129298998) (lf 8117540277710028996676) (lf 221207)) (node (lf 97926681079912863791333380) (lf 864786794020339758) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 141302345474265) (lf 129755190755364) (lf 141302345474265) (lf 141302345474265)) (node (lf 8657838145) (lf 1044953867785797652) (lf 8657838145) (lf 8657838145)))) (node (node (node (lf 9463472261) (lf 3211591) (lf 1098999263142838308) (lf 9463472261)) (node (lf 12550758539) (lf 119859854639194) (lf 12550758539) (lf 12550758539)) (node (lf 59928551710789) (lf 837769594302578742) (lf 59928551710789) (lf 59928551710789)) (node (lf 1925227) (lf 6789149491433807593480) (lf 1925227) (lf 1925227))) (node (node (lf 5301723147) (lf 3539321) (lf 115460130095146) (lf 5301723147)) (node (lf 64325524299827) (lf 7600959357463881646096) (lf 64325524299827) (lf 64325524299827)) (node (lf 6241853509) (lf 8265105220901695832128) (lf 6241853509) (lf 6241853509)) (node (lf 1990771) (lf 972854491231846412) (lf 1990771) (lf 1990771))) (node (node (lf 118759605141654) (lf 878300895061114926) (lf 8560280143281303289912) (lf 118759605141654)) (node (lf 138001260044443) (lf 7896107269240841109532) (lf 138001260044443) (lf 138001260044443)) (node (lf 8191345281055680184474) (lf 860285394489851912) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 16846315739) (lf 972868784883023892) (lf 16846315739) (lf 16846315739))) (node (node (lf 1564815) (lf 107214866972730) (lf 9002956972751445442630) (lf 1564815)) (node (lf 127007486189767) (lf 1008901982364893230) (lf 127007486189767) (lf 127007486189767)) (node (lf 1990885) (lf 778300) (lf 1990885) (lf 1990885)) (node (lf 3326221) (lf 1098969576328445988) (lf 3326221) (lf 3326221)))) (node (node (node (lf 7305658333200028598407) (lf 3457359) (lf 97867675353126) (lf 7305658333200028598407)) (node (lf 11745452175) (lf 6862891436130552741904) (lf 11745452175) (lf 11745452175)) (node (lf 121509793849485) (lf 918834387863830582) (lf 121509793849485) (lf 121509793849485)) (node (lf 1941613) (lf 101164197019656) (lf 1941613) (lf 1941613))) (node (node (lf 10035172900632860393480) (lf 107215269134371) (lf 1098976173398392882) (lf 10035172900632860393480)) (node (lf 134702591025331) (lf 1008885489422041104) (lf 134702591025331) (lf 134702591025331)) (node (lf 103366625961301253300994070) (lf 8043699260418551283784) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 8121131123) (lf 9002839847275296391180) (lf 8121131123) (lf 8121131123))) (node (node (lf 14698111123) (lf 95668451344430) (lf 14496235580) (lf 14698111123)) (node (lf 11658630518499585720348) (lf 963856090218020892) (lf 11658630518499585720348) (lf 11658630518499585720348)) (node (lf 6510321693) (lf 882810539720867852) (lf 6510321693) (lf 6510321693)) (node (lf 1056891) (lf 972878680487821332) (lf 1056891) (lf 1056891))) (node (node (lf 15101075617) (lf 1008913531800387648) (lf 129756465823826) (lf 15101075617)) (node (lf 57730333745223) (lf 8264979113515059462196) (lf 57730333745223) (lf 57730333745223)) (node (lf 7047258181) (lf 14966931530) (lf 7047258181) (lf 7047258181)) (node (lf 3522847) (lf 12348489764) (lf 3522847) (lf 3522847)))) (node (node (node (lf 10403029131) (lf 3375457) (lf 1062940778772791334) (lf 10403029131)) (node (lf 16174817425) (lf 8855220860888101011472) (lf 16174817425) (lf 16174817425)) (node (lf 100949364644899552838074382) (lf 8855337977568157040698) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 1957999) (lf 8707745983091911983112) (lf 1957999) (lf 1957999))) (node (node (lf 5570453523) (lf 1008895936393117712) (lf 8117513246216660074546) (lf 5570453523)) (node (lf 135801968418983) (lf 6862999529118679597084) (lf 135801968418983) (lf 135801968418983)) (node (lf 5973401673) (lf 1008916276016054344) (lf 5973401673) (lf 5973401673)) (node (lf 2023543) (lf 115458116829196) (lf 2023543) (lf 2023543))) (node (node (lf 85837127663781805736280084) (lf 98966986227764) (lf 8707755023276515573828) (lf 85837127663781805736280084)) (node (lf 11806492703664705601568) (lf 810743598491795502) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 121510666272924) (lf 1826836) (lf 121510666272924) (lf 121510666272924)) (node (lf 2056383) (lf 1098986069003108372) (lf 2056383) (lf 2056383))) (node (node (lf 56628540203047) (lf 109964249989192) (lf 8707854110164899299410) (lf 56628540203047)) (node (lf 128107668906181) (lf 8265042163909842763828) (lf 128107668906181) (lf 128107668906181)) (node (lf 7047274567) (lf 16375513183) (lf 7047274567) (lf 7047274567)) (node (lf 3359023) (lf 909834881834975268) (lf 3359023) (lf 3359023)))))))
set_option maxRecDepth 524288 in
private def p38249 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x42129adc4bd09723cda997c55f265d4d660909336a6af07141a69355829a05fa9a9c4bd232d4d4626884bd23314d3e0b180c303814d363cb858726921244438887311a2231c43f886b25ee0664270534b8bde18e23edc8310fb54cbe0e6932ea693054c39e84910a494d1e0eb813aa6334c648018f23096e401a9a2c50b0a0232fa2cec5830b390eae02083aaa687183431c53418d261a442eb533f86e6047c1804e21910622de45c88b69c1f160c0e3855f0b31382e6608491199138167058e0f02ee05e47024e0f9c4205cc7074e198c1a18d2705ce191c1605d4739533d9efe4694258919ca6773e948d584bb2401129636c84a4a673055c050818aa66f163c38883c309ed4cd62c7922326461c4427b4f479e8e427425d908aa6673dbc8b684bb22a54cc60ed8517027d129608484a4a65f160c3cf8599252e0dfa291c14f0922148a996c3970cb6175a1d6c04307590d161b88344a65706a40d9813aa653145c0ed85aaa64f191403b85b9046a225c3fec8230ff94c960b08346a647014410753218b1a163c250531f8c2a18443c4531d84720d0a14ac1e905294c6e0e7813aa6334c6479384b31e554c6626684bb20594c5e1cc84a4a62b047c183531383d61834105524781760dac343879b25421abc3ffd2470ffd4c4605d825a868f0dc41a352f182b2064278bc78d0dce1d6277ec6450c92461a34dc69f0d36175a77dc1e700ee08da2d7c7a10b5d3bc661b8c2d25e230ea773cee71de23bb421f8f169de33b9c77d843d1de13bee2218ee79dfa3bec2248ee6a61f490c3dc530d8f1e1d62985c12109e948e61c7864924724c0a984c445088246a2983c1a9036604f2982c3710d961b3c1a1530383ce01ec11b483990fa20e2980c1a90366050a3e6c87d0f994bfe35d86b50f111f3e41187ce9d2b3a5426784b71d313a5674a84bd1d414bf62e285c70e91488e30b9222a5f704440bf52f98efe1dec102826ca5ef142c2cc44898b160324244438786de1e940ef8386a5eb1e942d652f38d0e0db405d8258a5e31e3c39b86670aae1d6c977c6ad25db231446388a4a5d71e4c1be52e98b061e6c2cd52e78bc600bc93d52e58bc61d3c33752e38bce19140f3807703e608d4970d2430fc14b6e3d292daa5bf09b404380d308694b7603d8234900f230440352db8b16077c2d752d983ae4b5e06480f0828b05148c885e923e905162f185e5232505060a081ab02894b5608484a885df0dac177529386ce4a4a969c031073d4b461ca805701a60f52106c1eb00ba099410652cf85e6488a966d18b089a3c02965c08308654b260ad815708654b1e46887fea58b06bc0df80f0a5872204960c8c70fa54afe0ec92bd8242050a948c70725214aee35792b9a48e216a95bc6530d454ad60f5820ca567020c21a522383d6488a952cf0723224a948c04f07a566110421f8f06a567472c2268ef6a563085481352af9cf63a4421f8e84a55b0dbc1c352ab8be218d2954c1a101c54a9e0a78526a54b111c21f8ee8a5471a1c35752a18d0e07dc12d52518b22034c928529f810610da94ed29d2322112c783529d8892113c774529b9e0647b4226918ca533160c0e692930b364a5e41688879112221a94ac36b06264a4e0e68380a5230dac0fb868704b6068c178528f823e07641928142a51b1cf40a98332a51716341b887470f11065636c81090559064e0c981a9032949fe2dc927f0cdd4a26302804b07754a1e0eb80f0a50b02242e585c90b8a09140ae8028a50722743f152818f5620ca93fc89b118222320f9c1e3006a07ca93ec6430cd549ee0f182d503e549e6322866aa4ef1d3c3365275839e04fa939c39f0cde49ae41b889d916222723fad26b0fe949c638a812b060949be314866aa4db078c0f9484f909e49ae4608832a4d3005c0078072a4cf008c00783aaa4cb174c2df83ad88c60eb2931c6d70e8e0aba930c5eb05b207ca92fc715025613d292ec84f11821ee292dc04307514966396881311a222ca92ac58b0b5d19c61cb92548cdb19c42d8866ca4af190c221866ea4ab196c0468434a4a71d141a152518d421222927c5910d4212321d3c393074d493608f83230275492e2c88488908721f44215231a4621fd2924c76f0d5e233c923c8d111454916460884e907b0e4c1d647ab8f5620f242ac39310a93f0e32286431f85490e46087f4a48320fc428523f82420702859c6450c8642ca44cc5ff0771202e23083ac8f5b1eb444c47b18f62202a41fc7ad107d48f61238fc4a4770e4c1d55239883e48de3da87faa46b19bc919c84f2463230444d48558bf20eb23dac7b510a9202640487f791621fda917c0e7245b22143e3c8ab0f8d48ae0928129005148a609381230051489e08e811b0051489605d80e4a447017410752218b1a1094244521f902e2344461437f86ce0dfa37ec08504be091237bc6fd0b7e1bda90ec319063a0c3c627521988923a32867c1ab036606427e4c15702b610da15cc1ad036a064215bcfc90572433a15ad219056e0ad41638fd0856f436415b8ff085730ae47fd82b721bd486e3bb8771047e0d1a7e4cfc905960ad41638fd8a1af1ddc3b8815906890ae615c82cf1f95433e8678fc9a1ae0afc16a8fc8a1af3fac15d90d6a19f3f6c86782c3222948668688fdf0576442a90bc05500b2070290ac04308b60eb2909c1cd06f9) (ReplayFast.packedGroup 6 0x2f434280e504461aba9e9c5e726ee4a0c33753d183b616b29e7c55d26f54f36213808ea79710949284763877a121a358c78109ed1aae35887630d554f260e293c78f3a0dfa9e2c75b0ed21ab29e1c7c910594f063cf837ea77f4b0c0c0537b8f3e4dea9dec1412777047c19453b9817a11ea9dbc5f10c714ed645486aea7670604961859aa7631a141d8847c915f20bc45753af83ba16b29d6d3a10b394eae9a68072a753053c39b93a7892214929d2c6850d5d4e8e2cd93a1910e22b29cfc06704de09ec5bf8c3701761e3c31492a3273b4cd4072539b90b61f029ccc62925454e5e347825aa72b183499153938fe622ba9c8c0e5266a1aba9c7c7370a494e362209000a71721b427053898eb64e1e4508880a70b4c0c9c1d22d01c94e0628b937f83b649529bec1d524a94dee1bf882d110e166a9bcc7fd0fbd4db6239846d084a15ea9a7c15b18594d36026804f03814d262f78634a45f48bc981533d81c61ab499ac7cb115d4c9e34a848aa63b17bc70c53158d2a1af2988c3bd09ed4c2639b88b0a5ef02f407252f591521ab2975c81b11154b7e08486d9055d4b763ac85e30eb509ae1ba826aa5a7079c9935273871649ca206c1eb08194a9e382934ca53b0dcc98a529b872e4b7a948c31725214a660f59334a52b4d7499e45238b0a148a93dc79725ed49861b39298a4734a7494d522586e24db2909c58d269d236e2c2934891b3111c98448d780f648e246ac36d262123461ba931c918f162c97a48c586ce4baa460c38b25a522e632492dc916316149534899871a2262455c03924c122262f5927a90fb1e7c94a429183d20a421c0c367070109661b682588467079c119423783ce08da11ac1e70469108e1c7842290f30724912459b8b06166a1dac38d07690eee1c683ba85e30dac178425b86da096a12ac36d04a9107e1c7841e84af0db412b423183ce08c214bc1e9052d0a4e0f4829290630d9c909437d86ce0df21bdc36706f50de61b38378873f0e2c1cf43b7871a0eda1dcc38d077112661c884988a4f1614293447b8b1211ea290c5850a41069e41881a6905f20c4417481b9062206a402c83110091fce41887f28f9720c43e547d991121f62430c88910c1212e44488788f9322243e448239112212a005c82300151fa641187e88f7f208c3df480d904620323d9c87d0f651ef643e87bc90cb21f443248a9915622a242fc8ab10bd21264558848900322ac40047ef91561fba433c8b910cd204645c881090db22e443648479172211a450c8c7118921ce463887290b3231c42c4819918e2062449c8d111251ede46887b690e32344438486991a221a242dc8d110b5205e468881690272344409482191422082429c8b110a5207e458881e8f7722c43dd488d918222323d4c8c10f511dbe46b876e91a7236c3b748cf91a61dba44bc8d90edd225646a876e9127233c3b745b9912616e2448c8910b71223e44785b8911b22342dc47df912e16e23eec8950b71069e3ef81a68f6f1f740d3400b8f6e002a3d9c7b300151ebe3d7800a8f531ea400547d3838e160c2cd8881118e1f4c0a6817f118a1ce43ac887f11a2205c1628332866f0da419b433386d20cca19ac369066914a62c285288a4b161429244dd8b0e1372270c58709c1137e2c384de89c7161c27144798b1211e223fc58908fd11f62c4847c883b0e3c20e4421871e108220dc38f083516662c185988b2b160c2ca45978b06165a405c39310154d860e6936087570e4c1d545af8b1616ba994c58b26514c8e0f59322875b0e4c1d6530b8b1e4c2a996c1ed26594b3e30b92cea607072c97452938f3e4a4a97cc6492605033e06792f8a5930e5c96452cb872e4b2a96ac6d925a94a7e1cb929ea6ef179c0f9526383de498a946c36925194ace1cb92b2a5130e3494452658086499292dc39324b5494e1b8925284db0dd4136448d8b22123290ac39724290ea61c983a88a7b163429e43a587260e9221cc397087110ce1cb843288630e5c21844878b22121a242c5910909122e2c8848a86070dcc181430786e60c1a184c373061112861cc84a086930dc41a4434386e20d0a1a0c3710681083e0f5820e841707ac105421183d6084237ec1ed0df90aa60f782a8855b07bc15644a9873212a2251c399094508260f5820887a70e541e944f98b1e13e227bc58f09ed13d62c784f486030dcc180430586e60c12158c1ef05610aae0f782aa855f07bc157424583da09121eac39507a90f461ca83d0879b0e541e643cf872a0f3a21ac397086910de1cb8436894f0e6425344f18b1e13c2279c58f09e516ae2c585aa8a8b16342a245418b1a150229fc58d0a7d150e2c685429f930e5c7e445a98b1616a22d3c58b0b4d16b62c585aca6cf0e549b353598a2a4d62990c3992641497e2c7925e832b07bc0ca527186e649c2206d223041e18342065375816a03c2106c61704194dce2f8863526e3171c37a47ed91721fb2437c88910dd205645c8814a6df00a402a81c0a6db08e41a0536b89f6145c9978c32a6b705640c54f47a6b63d1a9b4c18b02b615da405c5f7101509ae3c4826b03814d9e02e861707a94d9606780cb00514d8e2e4801d25694d862c1879f0b31486e0b0921aa6bb4d7425784c9098a3dd29afc34d265d4d769ae84bd09723dda9aecf9509a24652252c39909494d6e9ad8f3d09a2)) (q (ReplayFast.packedGroup 6 0x39cc83d82151fe92fd602083a697c70f042434b7fa0fe08547fc4b0f823e04fa3bec77d04fa30dc1388b7f0d0e09e45fa8b0f014e074461d8be3186630b460892f11de20d3ca3e52f182b615c40c84c2d97c630cc3be827917ea2c3c05392f097c71df413e8c3704e22dfc13c8bf5161e029c0e881cd28922f8a60dc1650689300e2de85cd0df12f8e343879f0efa166c930887f110a4b1c45492a303ae18a410d8c0304b601c49ba4b0f961e30ec5f18c1a984b08fca384c1b982230ec3be827904e209f45fa8b7f186e0d6c3c98667280d2f8e5f18b0f0efa306c6198565184a45825f1cb0f17c6151c0e381c518662fd42b7838725b64e2c6164be3961e2f8ca1e8c3318372c3c3be8c1b184b0d6c13c8bf498371df413c827d17ea30dc3c9936a97c7222c41793f117ea09e43be4bd39d1e38c410b8e42952717c437c498191521aaa3bec77d187525fe2cd922d28811df66128247273e02840568091152651bc5fa81c9130225fc3c98c1b186e09cc5bf80bb2882517c3e38be310560dc40ac8341068e0e043bc877d06160c4c5e9811f054a0c1c0e7936e983751bc5fa8793273e30940588c110496091c050809115260724333947922ca2dfc1a78be302b20d1c3a38745185a10dc9288c1b239550b6117824ca79f056ca31534f90e62202612ca9328de2fd49cf8c3b269e30dc1398b7f0176309460893cf03aa1e842d685470ae230b4a3e87370f2607241a7815328be0dfca16882d088e212c29353cf987630946088a93269e30dc1398b7f017651bc5fa879303924e7c619945d279e166c930834f10fe22145f192c70f8e056443c81cf0322086412a8577045e510a612d34f186e4e7c6128c33290f07542ba9434984b4d3c61b827316fe51bc5fa8a9303924e7c9e7834f17c605646129463839e0642612c43b152602eca378bf50f2607249cf85470ae6166c9308c2d10fe221418583130e6e4b1c43887c717a621e40e7811f00c2019c10c81431806235412a85150d1e235c61284910a414d3ea378bf5152607249cf86a528c630cc0ea92f118224d3ca3ed35b17c54bc60ea857503224bc40ad8be3185a0d3c2a99160a8c751bc5fa8793152607249cf9463279e0dd41a78be302b208e41a387790efa1d1c616854d24c20c2c1898bd3039e047c0e08263060d51be9cf827b04de30dc5bf947d012202c4608946f187552160e5879b28c151be54980bb06da1e3c333947928de072c5e98c3329070c941c3547d987609ec61b826f16fe2a4c05d836d273e074ca31878f18660e1c3d285ad0aea3044333946f28f94e7e9cf8c3aa9030dfca3fc1810fb220b29f7c0bd01c5306e20a8c1aa73f4e7c5fa8b0f28fe02449f7547f9526070c9f8882d0fb21f241ad944101c64aa45bf80bd0ada156460d8c11279630b29f7ca9303864fc44168887287a30cc41388a10fb2212c3c9835b1dc2025460893ef0ad645829cfd39f187551f61928bd2a73f2a4c1378b7f04f630dc58781c30f1e4e7ca1d8c03287a30cca3dc7a5270151e6333933ca8ef104c928547582aa062aa39c12109f151c61528028a86f0534a1b546f8d0e4a843ff86aca8db05540ab8028a86f0d54a1b546b82b60642a34c525095e1d52a33c87310b9519631480672721227e3df889ea8c730dc5498b7f05021e6c0e581d328925186a1d9302a8bf1e4c1a79408a69f1e743338739069e50b42a38557269d51762b08c3aa8b71c343c45459882a515e347847aa8ab1d041a286d38da61e22a29cfc90919514641688870b391ed63da87dca89f00dc04d544d8cb20912a25c745068d51262a3854d269f4d3c0c854478fc249b299ec0bb0d0e4cf2a22c14d069a06029f8c35b27e14e6e9cd80e28d1b0d5434654438e8e0d1aa20c0bb01c550fe3c0826ca87b15943c8859aa877221445487c710fe4b1c05d86872546235410e80e4a8330d6ca0c5439845e4bcaa1bc739066950d63d085aca8670e748c054318bf248ea91fc58f247d50be3c9942d86fe1d6ca15c8a1104d50a64248884a84f144c95e537b839a4dea9d6d3ad0d59509602183a6a8471fa441d5421a45a1672a0fd2c70f8150760dd813aa8371cf420a8526a83307142b2937aa82f1d1c2a254158cee175aa09c0a5013a00a2a08c5810a851c26385811909c51a3639c814d06d215943c881c70b0621fc44088172582228419a833302fe06043ad875925ba01dc32286c501ee0254335889b2486201c4468235052a1c243468892a81f047c18253b98d0a4ee2a06c0bd08fa0f8c357540b817650261bf93c301c5501e34393c9115e1ab2a02c6670f1e15b40a78737082a1d6c9eb8526a8071d6c3edc7db119950060a9873d06694ffe0a98526a7fb06b40dd813ca7f718349fcc05125694e269c4859aa5534aa40c053f78d2e1af29fac60d25694fce2fb83a4a7e31e4c1bf53ef8a8e15bc616814f0e6e14940bf84bd0eb14e2e27d81990a260c946128bd309224ea4385938b10e94fb63d09380a7d71a1423d53e980ce03929f3c4bd23114f9630b83d2a7c706d407853dd83b616a29b5cb0f17ea07149e4882d10961f6441388a127ba20ac45481dd0b524dac6018629254609c45bf53e1829e15649efc7370a4d4dae587936b17e94f762a3856f185a053c39b852502fe12f498653db84463a429ecc5170b514f5e42588caa7ab) (q (ReplayFast.packedGroup 6 0x1fd41cf4047aa7a011c14385e10bbe3632143cdd10bda3672023d53d1b462304143804729d654ec6ed8dd11aa20f74024803d06e60dd4104820b187a005c2e285fd1b660dc41ba82451b5649b46e087e1065a490c3d592f90772378423a8434911b171433e40479b4654f414388c11aaa226401e838b03c60dc41b983750446082410594eb187a363c00b85c51a7e09143628d3d24da1f843d5888d0c92011a44cd53d1132368a6aacda32a7a0a1c1b983750446082ca758d551ae316ec6acc5c70de5351e2fa86f30b9a19f2143c28706e60dd46ac8da10bea351a6accd7109a236326a3cd470de5354e2fa86f29a9f14ac2504d3b8e3e1df244cc2231131230669d82b31182361c6b882bd1b1534ee1598d3b05760b046ba4d4da9d6350269dc8c11b66088ca758d3e987b0dc41b983751a9a0822143c37106e60dd41438df3187a34ec6a6c0190562351e2e3820a9a770dcc1ba8208987b0dcc1ba8d87041201441118d3e91830dc41b9837505560aa42e3801904210a3e1b883731bae540c6d7428d87b60fa461e4287aa760dc41b9837503d20a3c6e88ddb1b3a380c1c594eb1aa20f741468d6b089a2304419883b0fd24ddc14382090416005c2e285fd048a22343228daa851b54ec6ed83dd009200f41b983751a763784105837106ea17142fe828d1b56351604082449a7754ec3c381bf06e60dd410585c509164aca447c07701310a3e1478d3b111e2266a758d42911f223ca758d52911f36146a29549111e19146ac488f9b0a351444786c711313516a758d46913300f4a9d837306ea082410594eb008e005c2e28d451a9a1eac21b83db106614ac1cf84491a9d223e6c2838b1b1e07a4447883f008f54ec1b983750412082ca758047002e17146a28d47086a0f6c23a88989b0b00f41c58d8f03d210fc3218d85050e1f744488839113a49bc1cf4d8faa760dcc1ba85fd0bfe08440288d449b0b10fc01e953b24da1f9c41c839f07b630f6a758d44850f0dc41b98289050e30f26acd4eb1a7934ee14794eb1a750a3e0f4953b06e20dcc1ba82230412082c6c68d8f1b3e011c00b85c50b8e17f41c5803107d209146c28645051a364421a847511321eac41f8833111e23043638d591b310a36322838b03d20dc41b9843f00f60e7c419888d0f520a3c1468c3c9ab30dcc1ba8449089a366c6ac852b0106129c21b80190b8a0842aa4c37106ea551e32d808d048954f66d1837306ea54f42dd820aaa8b54e46d143a9801a0ea2aa1c649083d5506017802d1ae154fe008883caa7b368c1b98375107a0034104553b86e60dd430b805d042154e61b98375262554de2f3926d2506495aa9ac017016554ce3f387bd01350ed62ff83b4aa6314ac94f552f80a60f4aa96c07b0c921082a95c079013554a61ff863aaa4f17e41d6552588ca20f2a91c3ff027954861ff83a4aa3f1b34379551d87fe17cc1d2551b86e20dcca8cc1090db20ac2a8bc64f0cf95456201951380820ea2a88c5f307fe496aa87c5f32a1b010c41e550b913a19a2a84d4fb0131541e23283a880070004001823710120a5aa82c80511a5540e36782aa97cb0d345f25501913e026aa7fc077013553f63228efaa9f71eec3f154f98d9a1bea57fcb0115fe0d3c58854f78e3a1df2a7ac5f708c20e92a79c5f9075553c62fc94ef88020eaaa76c4030be60eaaa75c37306ea53a60288208a9cf1a1c35654e586d21ce44495463835a06d4a314bd9a9ca2f9c1a78bd8a9cb0d4c1ac8c68a8130724a0454e3960630141aa8bd8a9c3127427c46d38dae1b4aa6fc7390eb553767ad913305b23f7a151c2a302161b3417354db8f424ebaa6cc1db024216ac3b984f6a9af1c142838724a8af0304a2b54d5824204f2a69c08700fa11b2a38c1cb017a51c42ce54d1815207440c854cf8c36102aa66c1650e8e15029c3c791270d532e06180c5005153260ab8155298f01b40348028a98b4f0c1c054c3829a1ce419948c783be231aa60c713061152fe3c8854d0b3552f62a58415238d52ee0ee9254a973072c9f754b783961672a5ac70b02320bc2a59c565030152c62b69374a95f1fa43ef537586aa4dd2a56c883110a22dc454872d0ed61a9a9dfc1c7029e153c9df8598a9571c1c17853a58c4e4e92a54c12b09f147563828728a30b3b9c46c9185089a4752a53c10702060702789d1d31e2611048d154a58c520fbaa51c5610ac6152c5b354a1864e04eaa4fc7370aa64c32a4ec37102b20702a4dc159068d526635080d309154f3606693cca92f0cd440c8826a78307349e054958e7a4ffaa3cc14f0aaa4bea31ec1c30f1e0254a3c463b8c7616ec31e54618f1e072c2ae9460a553070c3e487d9255150f604a943ca927070c3cd855f28c1524605e943d838650f4a47d22d01c5523611c8346a91717d437a5489838e50f2a3ec7370eb5498e3bc9263060951c623d946f90be2212a31c0b10315517609584f6a8ab048427b53878b324e1c3ac53898f224e22a24c399072e14faa21c159031d510621581630a85500e2129402a86b069c431540782be0702a01c7710eea150c0da924aa73f1ce439b8c88a7171f6c0c05375829a1ce4a0181808fa715943e9536f82424c429b5c14f0a493bc60fa822a906b1ecc3fd47ad8f5a20d261dc1d5286930de1b89454986745cc7b484d1229530b69c385989823) (ReplayFast.packedGroup 6 0x55fe8de83db23e52e865d082c105b243f25d0cba11f2555f6abe910905b23d52abec2c305823ea2abdc3e907ba46e2abcce8f07b63a0a6cfc047042e367aabbc1b9036e55d636982aeaae7164406481c0aab71414aad5571977a02ec56f556f86960d3458542db850a0b6aa06c685017a20b441587c910c222a4a0680e4aadb1a642eb54038ade1094a0185ad035206b42a1877b249555ae05d948f260549863cf9260aad302f4342847caacf077c3d285aaaacb1b3c3795407811614cc21b521383ae484ca63858d280d558e0e992acaac31a146e9555f89fa236c9a78596aabb071c0bf54bf839652faa22c1c52889556e3cb91d4aab3128c2df953eaaaf0b7c1565555864a04fa9dfc797277d22ae0f188ab25c222e2aa9c01f087155461798328aa9f35e4936554d807e03b40394b9185e60ab400c8b90aa970bcc15555078bee010ca835549808648eaaa2c65f08d148be0e5922eaa8303fc363880caa7b05e404d47ad8f5a0e7aa9dc2f3041154c63df888eaa4b0244126551b82d215eaa81c6cf291552a60e6879f07024a5c9b0548183964e22a1ad43508f5517e05e81cb2843508407253e5a7421ab20f9c5e103e54f8e39293b5916e2252990c0430bee549296ac7af10a6107a941ce210e5949ee2c5858d08c615da937c6430886147420d52358022128a78dc5c70559196e046865b0871380e36782ae9bcb16342c884330862003c2de883c9bc3071c6e8859a9bb71e7434281c91baf37141c04dd38f364c0c6e8d3a10d5d373e3dd87ae9b9b1e741bd4dc5a76a20aa6ddd42b0eb136e636693209b6b0e6496a4db38b1a16446d8c64f086136be02983ce9b5b1e443ae4dab8e8e05941a34da780ba4f926c6c5830aba1b9493d8e210e51361ea5393169b0706a49f14d778f021af26b9c64f086935b60f188aa9a73196c21b4aed808601042fc85f70be634e425e8aed1d2535a612e92b495db34e425e90291a7212f4111921120863c6c5768d689ad701e422380989ad34ddc3f387cd01f200ac8bd8d5f82e6044a69ccf8f1a7238726aec137026207026adc57702b616026abc15b0a8934e61118f2497430b0c7a8441f80f2190c20f4b9185e6083a20fc447083d2dce17982ac95db0b4c8bd4839824213ca40fc44d073d1fe638a94a88fbf0f341ea8053082116de03c8643088e48d420f45b3a4da0d8c40f87e288cb08fc0b08340846303fc15d8297046249b2147c039065a03dc11b87f924861ec43f082970b6649b2145c5ed007a49b2118c8070fc107fe21f8d6c83fb0714a4041e59b7a365414781af036e08c46af8d5d1aae062c01e85ed057603dc93687e10fce1f8c3f488070f9a20e444e87df05d207fc14b86bf03ca354c6b641e5900e03dc14b86bf0b6e0a44921838b008e07941b8837508ca356c6c6843f073e19ac37985bd0be209146b580750c4a1ea40fe8b9083ff03dc1c5837306ea0dbc1968d5b1b1a0a2c25d8d690d9a354c6b68afd069e2bb40ff8b1285170cb46ad80f707160dcc1ba836f06aa0d346288ba103ff0a2c0ff4afd887e190c33741ff808e07941b8837503fd1f7e07b838b15fa19445b9832d0fbe356a5b9c04706e2369a3efc04703ca0dc41ba836f05160d345ba81ff83fe07f43ef87a90c7e01d4122465181ee044a118cd95051e08c46bb80391b5e0aec1258dd30bce49b43f09243100e361c232c0f7008e0cb43228b73052108c62328db1007a17b4159926d0fc2201c92186510462091c6b94231865a34e411982310b6e360600482969a730cb41258d810c8a34e411b8009052134e60fb80468ca300f42f682b324da1f844039243008e03dc328832d05220a5c2db8b7383ee08ca232cdb105762dcc23284d11a7135e63f387cd022534e612386f71b5911962f6803d1ae655242328d391af2360431f85bd0b9a10fc93687e3113a4b9437d8d8296e70aec023837106e60dd45b94bc5905e22fa5b9c32d16e607dc5e24da786ea07dc5b94da588be54c2406c297101a1f7a6d1c7990701368629584329b3716f42e686f295fb0dc41b9836f178a2f1c1a68afc9a8702ec0e4945e851f365414180471a8617b42f5828e9a87350c6cd8d7a9b3f084c6dc4d9baa3612ec6f24d998b8e16fc31c4d8f8022007c0594d4d808e084c6db4d458d9e0b7c1554d438506011c6af8d771a9a351410a8d42851f0a3c6eb82df042636d26a1c0ed1a85353615982d9051d35161258dd31b7600e4a8d8dcd06e20dcc93687e10fce1f8c92187cd113a12f46eb86cf0562004400f8d4502d205dc0598dcf0876117c6e28d4d1b0f091c6d24d4d8c8a19bc1aa92f89a8b03e40894d3f89c60ebc2454d3986e20dd46a24651848e369a232c37106ea19446a24047808e363c6ca8da3044653ac61e8d3e851b4a0c3354047808e0a3469c84650f0e1ddcaa286bd06ea0dbc6c84d399b0e011c6d194eb258a0dd41b7867905010a366e38d951b1e088c69c8d951b1e17846d1828d24da0aec6a6428d9b2a363c2f080470876368ca9d87e710720a341cf4d399b4653ac69c8d949b2302ac1404d8faa8a37ca001c32d000536366ad95491ac5361e6d1954529d61e1c3bb837506de4b146c2c6bd050135561ba8d3d86de4b141404d398072550469c48c18d9a4c5a023cda32a72011a44cc5cd0489210e42187dc8feb19249bc92f8850f)))) (q (q (ReplayFast.packedGroup 6 0x2ce2b63c35906a631dab4fc7992d3d5b1601f80b2ad871e349ba4a5f869e0d6c52f56c1978a4752b5fc513027d5af61698f92ad7744bc38e9132ad7344ac8f4871f23c95ade325867cad6b07342ce56b386a631d2b58c8a10ea95abe06f859aa6df14549b756ad8212129ab55d193237a0f747495659853259641a2564d8dd65932b54c1cb2ba156e63cc95b8ad4f5a9c1ac835b14b55a9e539835715290f261e4805ead4b462c8f3843f23895a8e009802101655a861e0805eaa6b0034a9a569f8f1a334a616c56518595a7611f808ead370224b415429a8520fbab4ccb3318e60d546694b1f869e2c7a58ec34f16395a5ea5a8cf2ad2b183c1ea569388823df2b48c6cf05595a3e0648486acdf59bc5f98c7506a22cd2b46c7970f32333ab45c54f19950df63cc837cad13031402f56878cce32ba735d68707ca0fac7355687a29e0f9c73a568586ba3362738d17122960fa473856838caa09128dbce8b23160f748db56819d16462c1f491e4acff183c1e6567d99ae2cd41aa8c74acf73e0c7c8843f1ee51cbeb17872e964f0d2c1ab8359164d59e618d8c58acbf1e643ce8d00acbb5974280965eacef0d1412256758a1e141464c4bcd8e0a2f32b39c35706b22dc2b38cae906b62e02b37d66f161a0d345f0566f86ae0d2c591566d8ca610d2b35c07f00fa0702b34c00d001e0352b33c05707a157a638283b12bd2138ab32c40b082214541ea55c1ab565702b31d3a12bd9598628a9454acbf13fc650565d9986143464c565b93e6273c4e9891b13521e3437285892c831c14b20565983660c12b2bc12b2c5a0c2290fd21f29bd302e2b0854d18154b0e2b292c329655956ad8872aaca721bc4165651882a472aa3cc35728f11f7e3ef8406ac9f006c1e8429d86460a72b26c8b70e55592e0e2835b118a2f14b1a56498f1a1b94b2046a38b8e173435156478b12506c39e963a98370a8460d4303a9ca2092093c3050606049c95a47db8ad61f6ab0dc78d038e586aaa0c1e92a814bee0a6835125f5591614c8344ac873884395561b86ba1594373961b0b315906a72873906aa58fe4618758ac7b161c9d487372c7721cc46756398c0e18d2ab6c69d2ad958de1508344ac6b1e343728728ac6704ac3fc86d9061158c627a84f102520f42b17c399072a13c2b16c1ef07321b642eb429d853a503ab15c2d7207148ae39e81530a491cbe91584f68e571cbc3b0872aac5312f48ee561f8f22587ab13c34f0e7258963728758ac4703540e05621838e2982b0fc5610b2958760fb8f46ac37220c44088b711421ca43b38f16abef13dcafb84f0ac334c5c2a256179a0a1bac6024d199a321bac6095615a3ca462c1ed91b6ac27519ca2c56118e6e053c3edc75902ff1f6c0bf560f8de21df2616cc2d29bd58362b386f10eb94496897912507b6445ab05c62b07e1373e6e7809aac131e5c2ce5607803e006406a56058a2216bab01c29924e1580686283e9216957f60958308abd7046427052c3a5861662abed57d2bd657f48214ba1974240a479282c51fa157fe782871f1e1157f616282d91fad57ee3c8855d0b3157d6afa9024ab6f15941ad95b6abf31444a2e55f7824a129aabfd57f232557d6ac09000abe706cc18455f1914222d2af7c79b0b3957b63cd8594abd755f479655e9834611f2af3ce3120020fa481255e582ca057425355e382560c1aaf0c50d0dca1cbaa85d50b0fc5037e91680dea4b34964a5a55df90260bc2aeec1c506b62312aedd2091e2211348d0418590e6209a0c1c183032e06123e9c7910fa5576618b8c4cabaf016410755d588c60e9aae9d2df061157463cb901aa03b408480083e71c613ffe7ff901d201610f481e55cf80ba4ad2ae2c0592b890df61be95cd978a1cb2ae5c7071b1913b602d84ed07a557267bd95791f51571e3c686e70e51571617c820eab87111c23d55c1827204b427b55bf8a260f32adec51328a950a6a14859c9c5f00b471755bb909222eaadcc1cd203556de9b092971061406e28792830b39401e383872c9fff406c80384431ffd406e21f8449203556d6710859cab674ed439655b1916e229aad7c88511521a9aad6c1d1031556ae02983d0ab531b1407b8296ab4f002404d55a582aa042aaa0c3912a8108c636382309b0f36e46c3428f857a0a3a3fac38f0fe949ce2f29272ab2f1c34acb557baaf6463aaafc5492abd54f603b953c9b1b1e346c654b3838e52caa05c1c928154a9e28292a68fa70d4c3e9529b86ea4a6aabbc1052aed55ae0e5956a95fb179457e54a183b25282a2cc0c128b1506e0a9941aa75315549d445238aaa148a950c36d254156862f695a0a9c31c34a7054d98a265362a61c35529854fc60e293f0a5e30754978542783b6509a45cc1e7117120c63cf8830ab47032499355a1807a0e7aacfd59f2b4226f41a68938ab430d3c1ad8916ab3f269c4f883551231567603b959b8c8a08d2accc52b086d565e2ea85d3245600a41e284f6a8bb1c54a2e55958c0e18243c455938d9e0b7c37c4d698c1a35a2a8ac5f32a2936362858d8c85df1c1c1775591847236aaac7c571187556362cd946f08f9562e0ea85a8ab1317242e08632ab0f016c1e7558580ae0702ac1c0c10d1e11faabcc4cb09a23e8a73cce792af255ec1f1918eaaf355e473d4e79ab0655e473c5583aaf645f2ac0c3db201d) (q (ReplayFast.packedGroup 6 0x1b9460257b98c9e10e2bdbc3cd2cfe5ed63098788af432f64bd057b388de11acbd8c5f7247557a628395e8af5f189cabe57ad83d609b2bd5c6252caa5c02a1fd43f0611562e2ba958aaf53015c1e757a78d0e5c02bd2c1c906fd5e8ea7d94feaf43328c1a58c82af3f1a1c12d87ff2e015e76058979b8aea064ab80c7952e015e662a98491240154162c4836d0d1e541412d55e98d0a1e5431286af114e22b443695e8af2f53140715795823e04eabbed77d1f1d5e4e8d384b723310a8e2e982a2abd32184af442a38baa0a8c01457918d9a1282319c5c70c655e3e312872cae835d048d7564f8b96593abc6c6cf05615e2e039804d00a6122abc4c05300e55736ae68380af0f0c9cab157858ef61dc435e57038f2a5c0aae9c12b28ba497ca1a95d2a8a31e640e692930a1e5142bc1c11f061137863cd8de0af03068423d50e381f203dc87155ad9ab656b42c0577f8bee118433e577d9ee60f6c7c0577b965a31b41aa8cbaaef30d3c5b75699adce5a62bbbc79b0f22335abbaccff193a0d6c5a157738c521aaab4fd5b10e495a36090813ea54f15249535325847e4c92891c5ed224558ce3cb969eabc71e54b4655cf8e2a58ca60dc74718350a76387829ca9c31c54af154358c2e573a679c12529c120362c4943483d307a44064cef99de33f427e8cf298bb3174bb98cae98bb0c4c18f8c5cada30714b685773862e310abb8d771062e0c7c620577198b20c4c650576fa25e41a410b8fdeaedb44c476c844d222d5dae3cb8598aed3425c1099024aecf086c1108fbaa0db41b489f82171fc933be2858ceeaecb14bc0b3576383da0932bb0c22b0fda20a2bafc2171e09595eb2b925eaebb5324ad65751aea245f41ef918eaeb7462c2258f00aeb3085cba0575787b24552baad0212126085c8f25753825a0702ba8c3d907ca46e2ba7c3bd28b95d3694a935d098e12b47cd5079a2e241e410b8ff2ae9341dcba48ff0ae9701044055749842e458aba3c0511cf93bde21e8ef6ae8b022c29c8166ae873aec0b98f36ae83480c25d8fa8ae7b12e4268973d042e3e62b9fcf37042e4d448d74e75ae7a39d4798573d89721344793573ba2f6420410b8ffaae7341cc7f68217229d3cde7918f37042e3deab9bc03b007a3c92b9ad0011d97420c10b918e9d773b2c75d82171ddd429e906903f042e429ab96d1dd236a0f8c74453e583ba4b5a631d72d06260c7c63153478f364f94af64e379c6e4d1c111821521455cce31387070e4d1846308820aa6f319249bc88b8a7471e6c9d186acadf35be4b7d57318f3656bc2cd52b186460ac2751ce9d1c8a085c71a4e4ba1324ac47484e498c920a3a71dce3b2152410410a8ea29c77392471d82171c9539261118e48ae5f13940854e719b0656b2735ce6b1ce14f1eb7c93c6ae5b334418b8c4aadf322bcb7c554380f6550a7cbc4b109864802723c4c9098212bc7cb4e379c8e38dc10b8e9eae573b0410a8ed2ae4b087c10a90709c2308647df4e099c12085c70854239d82087475a5347a07608747dd502da05a3cac25e903ea273489c9a34e499f7a08748204e3f9eb23d8c25c8f5c9c730a2ca1195a09c570bac17982e89c4f5c9471f8e391c4e086c7154e3f9c7e08841098e489c7f38fc73351238bca177c8204e818bc2179c2f691ac9cfb184495a4e57a04e10fc80b4e3f842e38fa712ce2509a212ec89c4e25a24612f488c4e1f8d861b1472b4e1b9cfa386c70f84b91c4939f673e84d109763a6273ece81097a39f273ac4bb20613906b958e751c5a085c720572bae563fdc10e8faeae570854111907ca0d7400c79184bd201933be2808cee9cc7398c7f1821520d55ca6a398518ae170d34b854e8b9d16088c81057279d16408410a9092ae435c6cb905725ae4a089410c9096ae4b44bc10e9068ae375c8cb8d8e30ae47086410f8fb4ae4341a47ef82151cbd5c7e1048bd2ae3b1a6494f968e97a75c645e9571b8426390a68ac62b0c523452b8cd719043a088c7da5719a04a085484b5601ac02393ab8bce6f22c60fa48a34143a44e050ab8ac4ad098a3a62b56c6d92d595c4e01c8e1aaa6f00e4a9b571180f60a3a6e2c79d1b8a4f22b87c51525795c360eb96eb02755c2e0a681fcae1304ec0a081210a315c1e39e8526ada31e64b688380ae0b529c2515703abde18946e857018c4a1abab18c7810c1e58c4b3f56ff9f2e12e47bc56fd829e153caae56fb8f3a0e02b7cc79d0d595bdeaf693a1a7421aaab7ad45125254eb63cd93acade707343cf859d252e4f02233c46701e15bc63ce86a8addf1e7435496ed915e4f1ab75c1ab037603c2b74c70509b95b9eb73834f06b62c82b73cc8d069a2daab72c0ab08d94f5e2ab93d682ff1ce40a6817eadc71cdc0a785590a4905fe0bf875aadc30ac417452eba9124baca1b4c938696324ab6fc15f28215b76b6e834f06b62c92b6ecb71069a324ab6dc441224d5b663cb85052b6a556ab6bca5f15754ece0d981bb011e489a8c3c7870f0a1954122969b010a0702177c2ef033e0cca8c2c1cb27653b9e372850b0aba4e1a46ccee7230a2364227844b230d4f5e3c9834f28364f5ca6f56d586a631aab69c8271142537a9d9c0950ac64ecab68cbc50e555b3e55d835d15115ace1ac96b294bf297c530835515415b3633394dea43f487ca1b56cba66e175ab64c35106a6) (ReplayFast.packedGroup 6 0x458c8f9874f23e15a5634a969495db0e9c57683a4b15708e41365899829e6262c54cff1043e39bac53c317178d5296af78883108e5292b04c1cb2c114bb697686a8b14b047caeb55fd8e2a57f2c37d86f2019628e29596acaa430764bca4fcf889a3f3c87050f18cae14c421b50ef868a551a876d7e7094d3f3e7a8843b1f9e004441e85f331463f4411190f89f9f6294c518447089e43b47e798a3087654842fc90fd097a43ca7e7c43b21de3f3c87b8f572a3a43c2877d0ef1eae44027e7cfcf1eae088c7ea4fcf84463f3a876d8a5088e113c25890f321ee3d5c87658a5b14610ec223844f0b9a16fc41e800f314a12c487b90ed2b3243cac52c43b2a4354841118fd0aa4343e4a9090f4b14710ec72a9881008243d442a84c921f9437e3668f578a56129a7a6c2c305aa0b647a64d0b9a160b0416990de9a173dbc15d8f5684af095c5ab4c5fa2ee13448a642578f3e383c43f855f265e4d7ca548c870616629462f83571826580c685829910e24b1c99f940f03ea1de4c51834311a205941178bb11a1e095c248876926d56296445882f10f9628e1a68345190d6286280872cb13f157c93053c3a7860382bc7c7050a0e5e3a99ec1c3012a4cf23aec35d0dce1d72c4ec34d279148c6337923125f1626e0a68355030162660e3854f25d24d3c2924b1b831e549c0c54aff95fe2c9cb648b1aa8b702c40c8458f8b1e516ac4bc6d3056162562df867cb127098c95a40e181c2066c07357c98f2a20a441588b711525f243965891835e06f409e588f8dc6198c3aa588d8f26053c2ac81fca92f166c9a78526a8ef0d349e4814d292d114ea3b8452ac6f1d04b1b56cd8f1e5b329b8c5bb26e14e869d0930285b70d4c16d588b84960642c44c31f2525507e0fb80bb0d0e2354a0f80e48f0b1dec3c287752b2a4aaac43c6871ba31e6c6e897ce9c7f14b42504e259c4a38fac42c69d2a5d61dec3b8f089a33583c68c5883ad5a1fe2c40c40117e961fe4e589c7005161f62489136b0f7189c115587988760e4cc3092a4852b03fc14a538da71a405ac3bd193089a47d2c3ad18f089a47c2c39c7812e8e0c1ac38c64f086d5b6e76c96db222d5ee623597b908e561be7a790e905823dfa908c5e50bbe17a4908586d97ea20f41fb85bf2bed61ae2269026a9f700d493694fb012d44d62f798690cf93d7e88d913509763d7ac34c5c50b7a18d2c33c5c90b8218d2c32c5cb0b8618d2c31c5d10b8619f2c30c5cf0b8219f2bd6c1ed2f59617ea2e943529c16176a36818aabbf00cc0b9809aaaef0d54635519b8962466a80dc11f06e61e2494e830906460cf4abb50078a1e1e5c315831703ee401c80d88b30332577ac2dc6450cdd61661ff9342901f17dca8b42ef88b6010c05942db86220a1438387390f1a1b9c177880f1166230c16d95c709861d62177c813102e0bbac2bd43501a65fba9c3c565038e4e1a94bd7cf252e5beac2ac15b03aa15c40c758538aa6236a9b5c55526d51d863b0875f09221384292886b90e621aac28c3750d3e1e220e8c1d1014e0642c27c515261560960b19824b00300fcc00584d8d924c2ac25c1213093073c09e538ba7161d62c23c3f3306161164649843916e58d2c20c83d254960fe0b28747068960f6466882f06fd60ee305952eb023101cc08840eb0732f143935837913649e2c1ad2ad050160ce2e185d50de557c6af88724b06317e41d2582f8bf248ec00985d6b05b17c4379582b8d3a0f1c245582988ba5f1a988c7750ee64c42c13c3bd26de1e04242582582be00a2c11c1db0b5d5f1ebe385d6b0430efc34e848ab03f12142438781037613e2c0ec0a908d5505e0b294168e871cfc3a185d6b0371a5492558198192122ac0bc6090e1a175ac0ac4e50a5656642e684a0b0270974a1a5811808220f2c07c35b285d213e01b841d109e0e7a444c0351111108e2c4858500f61924211580d8b1216142c385831a460ef468d580b80820fdcbc458098b0a160c2b9857519ed601e44d9256afe705ccbf958058b6e1bc49bb58038a224b6a20ec5890b0a1072149c6c505860a4ac00c08300515ffe0408028affb006498b441b8b121614321841a876b16242c383b4883b01e420e56cb87260e84b6557fb8f42169abfcc049076d0a563638294afef14bc25384a30e1a5152bfac64308415fce3e687bd2b4e044abf8c74f0bc619a29bcc1e726f15056aa3924a9a7319cca0a408d811a34e2bf7c05d2fdd485e3d086950b5a06b42454fcda42e08427a7cfcd05b20b0c7a757ef8c2e0f42bf6c71109ed3f3679182c51f995fae2e285bd0c71585eb079616afd3583c52b86eb1311583e372960eafcf1b543688788afcb1c343c486d509f13c3626584d11e553bce78c8ef309663c32bf1c60d041d5f8636586c90f115b060e487992d820e02befc7370aa61d529f4c1c927d15f761a2810b0e8e1d04250539781824e5ab7ec35b2df95f6e34781f711a95f66960882706f15bd60e696f4afaf0ebca4c57d58d0a1ab2be8c1c92fa15f4ead89700a6230ef498881bb091549766b5925d083d5f46a6280e4af9f1e6ca5b57cd877a52623ffc6270f2a02ec95187ff25415f2e3ca94b71106221445b88a90e4a5f263b586aeaf8f008421b50d3a1a644f41618fe2af8b0d6c0fe57c3893e1512be0c68701765192bdfc0432f7b17cc91d57bb8dd6))) (q (ReplayFast.packedGroup 6 0x237c1ca8485139e0cbc07d81cb04fa23ca07ec1191236056c0c540fb81821a3c2b087910b060db41c483930732166cc6b887f1102216c44988a108f6180c3aa84170d821bb43ee886501f646242208efe81f7136c24c80fb01fa1eda197ce7f128e046448d83970732355c3bd8395090a273c060877f282e26a401185cf048a056c2c6881913be272c2b087910b065b341b6801d0122062405388f32cae072c08a859b271221fc44087b710b20cbc22a90bf09763d224c7c81913be046448d8393072e1a944e18547131e4d1c4e59861280b029c95253479032277c4e185471cfe251c34387910232246cb66857313ae1ab49d19347115a22940cb884b114251a24e1c6a51032277c08c891b31fa275c2a6898f07260e5c8f6981d30c1263e73f89470d0e23cc0e593a291a715d4058846a9033046448d990d13ae5e744e588193272273c20a93ed3269206608c891b2f3a272cc8689d7072a0e5c1cc89e730c2199cb2889cf303e274c24891de82335b3473f894706da0e4c1cb940513de64743c696491386277cb1e83553276224c4618119038623cc05596e508d6197c2a3875a823358f44f7878d2d9a5014b248e7f128e0db4c8e89c313be64ec467881929860a0c469814d2c260e5c1cc81a7022a64144e98119131e596c4eb856f0a7a1de49b18308acb739fc4a3836d13de64743c696cd280a59244e189df3276234cb1e814d2c26069cc9e9905065605a42ac965ab27b270c4ef990513a658f41aa89ef280a500c4eb963f8ab258fac9dc5850b12275ca0189ceac7b270c4ef963d13a627e609089f8ac7b27bc3c696491cfe251c1b6991d07320e5c4d494172c7a275ac82c11513f1235e46b92f2ad9b0e5c1cc87393209270eb2489ef0f1a647473f894706da0e5c1cc8583038e15944e1859910fe221c44b94e53209592673f8947072a0e5c33f868f090a273a4e1c5090a0a270ca6789d2ac2739fc4a38395072e02ec06096cd11e54d3e2b281c70f2213f49d4934f0b3150164f7940530c264e44e7961307320e5ca0b89a91cfe251c3478589139615b4c8e9648a80b272c73f8947072a0e5c1cc940506aa26a4a0b9613139e64e44f3863d2d1e23cab09c9d7139615b473f8947082a584c9845405939605a40118393002a0e5ca0289e7254a09f40595939872a0e5cc7c54059cfe251c1ca83970c7a23cca0296cdad1e273aa02ce7f128e1a1c3c7856d072e0e642c4940513ae505c4d496cd11865394c9bd91d13dd39fe1388e7eb26b272c1c983972866270a46cc393072e11b2238c393072e11c446c89cab2671e549c859318f8e22142cd5391817a1a143139390ae570bec10749f9872a0e6428984f2935b0e5c1cc89ad282e27e2a11d42304465caac97c99f0ff228c2c96c7f9132564ae1cb9878b25306a49565927b24e29243cd8a4eb24f1e543cb8a46b24b10fc8e34e7f84de39fac91c9150ff224a2c90d77300ce4e729d6c6852759647ea4487d30d19519e9f59467116164761ca83990e0e1c144c787f913a5646ec7e89d6b23315cc4eb86e52fbd39fe1398e7eb22f0e4c1cb99138cf211a23edc1110de21f6ac86c57131f9640e05e8441089a4fac95c97d4ae07143cb8154cf872a0e64743c1210a2a13ca73fd901139e279c34288f3017a0e4c1ca990d13e61e3cc89990313be39fc74380e528ca1f244e188ad299e1aba743c1c32f3a246a73fc9e713e61e3c1c9839730c2272c3338e7f1d0e5f5422088ad0f920382c89d90d322623cac8ac35529bd644e03389c307260e54c33840ab21b23cc00e801500e664344f95911812a48bac87c57331f9643603089e73202273cc8189df3213145cc84590b8cce1ab2c84c393072a641ec338406b2031a84c80590593521cdca0b89d6b20702f40e580e50f8e221498194bf2912151c4eb98fd123564061ca839701a612328fed1fd09763e8ac7fd1f7233e12e490358fd82b65122c7dc5670aa2290ac7cc6950909493e069924eb1ef073c0c758f585aa3f4ab1fc73727521e3437288712c7d63cea12818ca93b073ca4e4be586b62bfa593caff164e2f92c78c56b16a163be1a78ee69fb314346684f1f9e3e0b546854f1f9fb23cc415f8f1e9fb30af416b8fd8ab7756ec1f758ed9ec2447c25d9136b1d7144c2d758e9860e639e30987152a5d6396192933ea00f1c1c80358e3864a5382b4ec1612d3963868c591e909a23e2ac6fc51325b563768c998db9f2612ec8f058d9869e537ac37c50f0c5650a26f1c44d0882378a7a7cf4f30dd192e325864d0f11635e060868f2b19595eb35962287870f0c38a96569ea73e8479482c31ea5635616782c722e5634e33d86750bad63468f48f8b238a408445590c0aef345848a3844b1dc1487e3c88565243d59f6b3e8c91aef22c8c1ad8c90aef30d34bbc58cfabfa6336084925eb19710fc89358c9a00a40ac25d8f28a0171b342534e819d02448c80585db201130ce61998c91eca13147b758c9898e13248a958c786ea032c04581c0b18b13248f94c7986ba31e2c61cf7f09823de2bffc1ed00a60e5401f97feb18361d478258bf9ef613248d758bd80f20262c5dcf2d057a3f5ac5cc50b195562de6558505194d5596ab282e0b16b00ec1cf58b38192030c21a449d872a0f0c09284f5093a175ac58c43f23cd36061968d81046d62be22e9516b15b) (q (ReplayFast.packedGroup 6 0x1ab648286ad103229240548a150ab63be40e58597110a22a4519896114ae1e44a738a4f11be24143568819149202a450a855b1df2072c2cb8a570f2222044508397073263644dd941702b215dcc7b4a339032292473f879f3202289c48286ad015228542ad8ef90396165c44288a92faa4d1a356c9050d5a293c519827312c128ce32f8819149202a450a855b1df2072c2cb88850f8e0e4c1cb80bb01c6024495249ff872e0e642a28d5b0a791ab640c8a490f3611ec0548a150ab63be40e58597110a1f1c35689613202289ca38844729711ab63cd8ef9039650ec2cb40a9903229241c983970152293cc9392c3147e1524aa288851152374c4b086ad120a55ac4ff94e68d5b551444288a90152293c23d8819324e28cc3564dd3903255140549927149e11ec44288a90d5a206452480a9149e11ec9618a3f2a8a22143e3888b105e39fcc808a271ba62414519c65f1465374e0e685492df602f46e9822501c9551640c8a49258628fc2a480a9324e52fe77c8594a5874b0cc878936a58720645248a5707320e5ca0b89bb0152649c77c8393258502a640c8a491df20e4c1cb83990152505c4dd8a570f2252fc2b989372587071c1aa814d185a4b0c4ffc65f13fd52fe40c8a490152295c3c88399072e505c4dd8ef9072663f449b81c706aa551461640a987260e5c054991294670e4c1cb96e493ff024423640a9903228fc2e985c10de6295c2bd80a913fe28cc2489363a6d64d8a054c393072e02a29b5c3930732462426891e093ff1cdc40c8a490a922414a5f887f10e227fc292814702a626ec1b881cf28c648fa4ffc39313fe12f425d919293ff0e4c4efcf9309723dca40cc81913be2854c8b856f147e27e4519849113fd4d8e1cc8f8893ff2064c9c8a270f420e541cc938113fe27ce1d891b493bf206413e89df103264e451389050876008c1c98015072e460420a8a3f321a24dc05980951dd1277e40c839d27da27fa40cca571032285452785d30b820e4c1cc86670de661848fa91910972477a40cc9df01f609e440c49dfad9a10ec4f981c514ae0d6c40c856f147e1cdc2a38393072e5b9432f942e90335b3421d89f30ade28fc0a78a570e6e556c2a38ef907260e5c48281c326c611b432f88190b42167c4ef980f01f5277e956936b0fb6277a9b5c35d13bd4d8eb66843b13e624140e1856f147e053c52b955b0a8e3be404888190b42167cbe28e7f01f64d8c1ae89df25594d8eb668091087627cc2b78a3f029e295c39b955b0a8e0e4c0c0938b0fa221c49b198672e7212e49b556cd87260e5c8d4846923ff092c23551a98ba617043798a15149e0e4c1cc8a5730c2159c33391ff235212e4907427784ee2582b54c62b062e5aa20cbc39507321c140cb56b183964e0ab2dcdbb27e1594614c82e0ac931dcc94e42e58ba6009c73f80fb26c6076419392ad05ca1dcc94e82b0a7c709fc07d4959ac46256477c8a070c4a4f8ab1ec0fb2c5f1e8cab15623872a0e643828707325d584e430884b082a5e049ef555b8f1e1e345274a2d8b0e1614516486587260e5c43254bd8876008c00a839704f609e40599878a6ab0d549aa4995872a0e644ca87f9143552be13c80faa91f1e5c77c839507321ca4aad81978e0e065aa34c39507321c143839922a7130d041a181a90ee24ab29a3c273149d455e0588192a13f28b43fc899a9f435ac44404f138d0a4f1a77cc5d30b820e4c1cc86f301f903fe36380fe9dd7073c0c58be5836604fa593c67f0909288e3c997d092b30d9c1b68e7f12b1281e3428687143e64044ac4499817a02ec24c49f78ee649524f9c9370aea28524f7c327070d279e1c9839527da641a4efc3270ef9275e3438a2293a71cdc3c98758939f09fcb11480983721e2207fc0ff052f0cb414b880925f1272e0ac83409387490cc1b49ada2ae0f6c8b849a9858e0a2a4c7d01107b640d24a3d9390cf9246e0f185e70c8652bc93640df8396037c2cb48f385aa0b4c7d048df84f603ea46ccbe5164d1f7678987dd2306111c7754865815611aa40cc8190732476425d8f8a8fbb10fc3ee48198726462a3eec44d1df11ede321843f0cd51bb6376909f042a40d2376c223043a3ee2360c5c10b9218e2301c9f7092226b226dc6870d0a12664a69901140d11ee3438685144e64044b0447187260e649ae91a508ab3e8425d91fa832f26943fc8a3682330e541cb968e81f703ec4f940fd89f65d3207dc0fb1032277c08c891b0a8e1534c8d40fb81f6197c40c89df0f2239fc4a384551032277c3c88e7f128e065c47980bb0396166c44287c701fa024407140fd9032046448d84710aee073c07e447181f6197c46c419781f6197c013801d00460e4c00a8397032e09f44f3866708da61fa22ac4710122065c20b88f2832f0464053891a81f720644ef8119123603ecc7e89d70a9a59243c885832d9a39fc4a3836d326e225c44988871096230c2cd85950eaa065c257852481f703ec40c89df0f22046448d8455323227ba22ac5472c9220644ef87910b065b3473f894706da232c46188871126165437f84fb09fa58bc4e940a9815219e423640fb9032277c4e5898f13ce046448d80fb31fa275c1cb9939297a273a07dc81901f6146c2bb441781760cbe0e5948f0b3503ee08c891b13ae0e5c1cc8d570ef620644ef89cb131e279cb668e7f128e) (ReplayFast.packedGroup 6 0x24a448f8499121a0b94926827e85cb174c2e086f301520b9407d839307323be42388139063e389224cc395320224941d891bc85cb125405480150dca174c2e086f307260e543d29381123e1b04abf427f922a0844b0e4153892a02a400a86e50ba617043798393073224441a993328047008c00a80a9092a24bc3458e7f121a03ec13d8279126651844724023892a09fcc7e80231476154c0a9402384fe63f405484950ba61704379832b004e008c2e786e50aba1a2c24c8e7f0562091488390cd065a45da13fc397073209fc2bb8d570ee202a424a8a0d0d1603ec01382e50ec3047cbc3832524c50b961cb839904fe15dc6ab877101521254506868b01f6264c16d978712dd09fe2a3857305ca02a424a83950732054c13f86ff28e509fe2a3827f0b061b943c6873906d20e4c1cb889311861d5432f80b108d909fe3458e7f072a0e5c1cc8761303e09fc4eb89508ec3237c345c739039a63ba0a9c49501521b9417287390ba6170437983952c4628ec2c281530d164f7c3b08a473272287c4188477237920c63c6873906d23be444a8893116e230cb1a9627061658f23b0c6e50f1a2564a6789fc8d17588c3c6873906d221c442588c3112e589c50380fb04f6291a172c499092a02a477c82e51462588c51d899f0c8f11ec435985289330e541cc87f9145a02a424a878d0e72174c2e086f306d20e5c37284991462588c51d98530922212c8e791bf112e11dc5038a1f3272291a24cc39507321fe4172c499092a1ce42e985c10de602a41728ee703960734a5788fa85cb0cac1a7835305ca25c224cca2d092a174c2e086f3065602a49538499069e0d4c172897289334a9c38286e50f1a1ce477387590396073446188fd1cfe539408c89550d1e287224ac01501520e541cc893b092a1fe451b84991432136c52692a7321e290a26dc393072e234a24cc395073212543fc8a370b0e005449d84990152065c1b4839709b6191c52192a711b6293442588f714a61e543458897164e28aa323c0151276136c1ca8399092a1fe451b8587093202a40cb83691df264344188a4d14561e5c43244db8a8e63f4c7d4495802a24ec24a8a4d321a191c50c98fb002a24ec24a8a4d321a290c05483690932269426d8a2b0c8e286420a81d5032e3be41c98397283621d4436847b146e1a2c52996052866280a345c3690f2a2412323c01512761254bce8a4c89b716140cb8ef9072a0e5c1cc99013272259452987610f2a225c437847b303e28da24ac9a5002a24ec24c80a9032e0da41ca83970b061e5c4a68a4302a6152426d887f10e2224c9ff85250cfe12542428a2a892b1254323854909b621fc4388883116e23841c48393072a506c34786850d1611dc50c896514a639fc18a948f0cf21ba425c927f22fd253605487970b06005449d8499032e0da477c98fd1062151c51588658b2a21fc4458893105e1a3c4b298891cfd20c600a893b072e0e646ab877b072a121226dc797297d12661cb83990e621cf46ab8a42802b20c424c80a909b6005452681c71df21e5c2cc888125824bec4c485d30b821bcc19582e4906302a424c8015149a071c77c879709b61664445882f069a0c7c41847618d1e1a1c515993914a5005605480150932136c0a681690656009c011858b129a21943ca879914a639fc07d9939322e077c2b781671486289c1b78ef9003a008c3b08115139d25361cb83990e621cf4521856f0a7921960548369002a126426d8197072a0e5c1cc886514566404c9c940312ca294cc0f8a2d14861a1c50a8a3690cb02a400a849909b6065c4328a53322e15bc521894d04e625924a6c58906d21a3c44b884b146521962c480a906d2005424c84db032e1a1444b884b129a2424432856f148628ce46d8a2793f228da4a6c589015212640cb83690d0a225c43086a5017a27e451b93b13212280a26dc3970732151c2aa855f14862934a24853d03521dc42d644998ba6170437980a906aa1b941c983992665005624c8739002a286224cc4db093123de4fc8a3707260e54c9c93ed1456280c1ce83b122f9005626d80a9093200543af992b11be28fcb8544db8ad215ac50c449981520e541cc8a3314321e341aa86e50eb2230c46692c7105e4fc473f80fb129a09e413d88f71422126426d92a1325a289a519c0a9002a64ac46f87992e1628cc51fc09504fa2422519c16907260e5c1aa94bd01f60714a17865f254900560a681690046005404880b304f203ec3cc834d03f9289e0548a1914121e3437285872c810df6313837c92d312f49b5493f927e07dc4b44a15ac76236a4ddc9f9141125861ca83970cfe1a14242892492bb189c8b149378f2a0e541cc84db112e1c14383992d141124163429646903345748a384b922cd1ab6445882f311111ee24895ea84ff1a14347895c84ef0e541cc87050e0e427a054ca571df2206452480a9142a09dc527855b2bda2214454847b324e642a13bc6ad103229240548a150ab63be41cb839904ee28fca0b89bb14ae1e44b0f8881114209fcc6c93e284ff1ab448280a9142a0e4c1cb865f280909de40c8a49015228541ca86ad2b46289c2ad8ef904fe03ec9b0887f10b6516413b490590321ab4054858104fa46a2356c819149202a450a855b0ba617040118393002a0e6448286f30d5a24dc0598581012a3bb478584b91e31))))) (q (q (q (ReplayFast.packedGroup 6 0x5349ab817b0ada1564048894b12a65d8ca01865f2faa253a48ec8cd03de24741858933050a251418d895e923b24fc41388a112b6258c48f893d050a251449d8943069e1e7448e894b0cce583248ec93d2f3a255c48e8739050a25141a7855d261924fe4b18285128a24ec4a1834f1b9a256a48fc8cd03de0ba2466c285128a258c466835b069e242c49d8942919b256c49b89630dba0a144a2879d127e242c49d8943123e1ce43ab88cd105e37340f7830b05c124fe4b186dd050a25144a38953128224fa4a3c285128a256c4b186dd0f3a11c44a187390ad6596a4a0c8cd105e4fc249fc55913a52316142894506b207bc0f588c506160c3499f8940927707bc0f689ca926f17542e186f8925f158c9bd491f83da197c333824d0162252a142c1ef03d60a14c728940850b0a144af892f062e09ec4ad98650c4e4442142c327127a0a1413d895a850b247c4a1895f050a24bc0f786a50c4e619486e492f925e247c4a185d503de170c49b893b127a09ec4ad832512be61944a08627050a1be4884493b864e24de0f78937127a0b8ec1982e2926f247c4a1835312c524be0f786dd125e0adc499c2e3127924be4978327127924be375895e923f07bc0f6891f068206a41a18771064e4ab248fc1ef03da272c48585d50b8624f44b1835d123e1bec494c1ef1a163fea492d0811ff6085473b491f927a2476373895e88e30594238491586b615940e393552dfa55744a18953028e11c2488c3270ded24363cc97d092130104c3648f78c4e23da482c1c70aca5daa47ec7790ee664a41a248fb8d4259b247bc1cd11cb1a141c948e199fe2d0c2ac8cf691bf369cc73929c91a71a5cc39445585b235b401c8d7881fb4d7494a80fd08a922565ff926117cd219602080728b931e4c6dd837a8b8346dc2e485c107b23a0a418c6b725491d863cf97d08d8302cc01f94d48d170d645ab464791d6019c4d5460391c6019c48e45d39c3e39743638e988b9f241c0338a008b9339ec2e0c3e107ce45f22dbc03124e5147e26284af232d12ae26084bf0956467226dc5550ad6157c695449986aa2fda24acee122c205d47b3447bad32390223bc1c7038a070c55a447183de07b43a38348876707140e188ee8733085c77243978aca1d6a1cac5810a7d0e4e3ce8dd687135034b7d42e58c52621a13fc20f17a5065e1578ba082331e7cb7a41178e1611ea07dc1cf031502a69229542804f1e442cc401d8dd60c6cb604015804e0e641cb8015137e505c52180a9146e124407d8a4d02320e544f9801c8153009c07d89f91499009e05486e50ba61704379802681f70e6407d85d30b821bcc1c998dc81f702a43cb81190b12005477c8393072a0e5c1cc86e50dd61ba436f97e9137e065ca0b8a430a92054c441888710da03ec20c8117134a0dac13f84b90a3e45f423b889684ff174c2e086f326c5045e1cc8397137e505c5218ef907120e543fc8299146e12448da84e121e60ecc08b81e884ef1244108c4e1033e4e3a08cc5d30b821bcc1c9839931ba084400a80a9072a0e5c1cc86e50dd203ec4df8a2b149a505cc8081193272121452189651212294c33f85492ad6072c2db93a2842308441eb85d30b821bcc1c9839504ee64e4ac4957f12d25df213bc5d30b821bcc00a80a9072e0e6451589b10dca505c8f08a1d092227e450d421193f200762e985c10de6005405483990422280c301801c8423145c4f341538f2e165207dc393072e0e648c084b92385009e1c9839931b9008e37291ee803b1b948f0401581521254011856704fe005407d8e7f0656009c2e982b10b821bcc174801c81f71a2cb11878d1df21a2cb13899f11920c54c21401d84fe125405486e50ba61704379801c802b02a400a8495004609fc07d990d0ba61b942e086f304ee054c1728e7f003b00742e4821107260e649998f4706a624fa13bc6e507261c14383827685cb0cac01385d32dc1054e2b386e50f1a3be4b1388c9116e58d418a899b13f2054c4cb40fb8ace1e3477c9469122a52f407d8315308a589a13fc023092a159c05486e50ba61704379839307324cec24c82e5072a0e643fc8023092a159c054878d0e7200541b48471321a24a42c3827f112619fc1ca8397090a258449289330d1e09cc486447185ca0e541cc87f9004612542b380a90dca10ec3c68ef9004e16044ff847101f61a2cb138a31119222dc18f91d489330b941cc849501520054013839728d264346ab96230d1603ec238c7710ec109de13b9193072e473421d85c10b9e105421f8995128e47d2172c399004612542b380a90dca174c2e086f307260e5c17291d72356110421f8ef30496483a172c39507321fe424a80a90dca008c21d878d0ba617043798ef9072615fc2bb84712666167c1a7835301f6558c190897102a625ca13fc6e50f1a3be445988c323aa589c185838701f5054e2b3873907260e5c1cc849130a646748e78871087e230c3aa4023815212543c687390ba6170437983691df20e541cc802302a6643413f8a0b0dca16142a982e50ff2282438297990922614c8fd887510e2212c2cf88b7118624dc44b87250eaa284433f861b0cbe1af2172c27f092a008c0a980a91df2643450589930e0e191c4dd427f8046136c0a9c0230726125405480150dca174c2e086f307323be42388153003a17244fc81db0a2e) (q (ReplayFast.packedGroup 6 0x25b600a85d50b8617442e5982892d311c40f781eb03da3ef48319055214a257c848864900f60a3c7a2493386b60d74499496788e20cac2ea81ef004a07ac0f68fab208e414c82b85e72a4e412c01e8231094e41424afc0150baa170c2e885cb08be5f1a499c2e3122724cc4b646c78d8e000c118490f931a0d6c48945c985c6039c48781f70b91243e0f781ed068205641a1873112b611c44c68999121e244a2e4c1eb1f5e07bc82d85c905823cd2487c1c50ab26234474942e8b930b8c23881ef03da0d0c398834102b2257c48c890f12560c4c2a985c912cb1b74174495f802a07ac7d781ed209207bc1a081b506861dec398847106560b8c2ea85c30ba2172c4af907f0ad641ec4b189d512ca271cbe39075082a492c4e6496588ba118483a907325f24b841454963838a50ba4afc56b05c611c40f781ed0682197c1268091028e257c4ea87932f89257e0f5907b05c611c40f781ed0682056432f824d12be02440a3818107662586055857e92bf0244c4681ed03de0d040da83430ef6039c3e892c710e24e5c98489cd0826492a171c27905c5256e0f781eb03da0d0c1a087792be525660d592ac92af4bb4a3e49538162074ca3548e98cbe5492171c27b05c6255cc3285c30baa1bd40f788e912a62954bd78a5091d32564474495381ce07bc0f58f1f2e761b9c7a6895313412566073897b0efa1ffc4b3495783de07acc72495583d607b482482151f81254e0fb8fae923f15bc463401b8036004c48f49518b8617440f6867d2d4609324a7c30b06f12536189933f1339252e10c8fb89293189c35742e383de0c9c171494786460ae60f781eb267d039e07382730571250e767975f1d7924fe28595fa92071bfc18442b981ce09c415c48f983d6392a15cc2b930ca239e47381eb2ede07acbb448e783d6186cbb7821b04423ed215cc30b11ce039c15c85ab03d609bcc329719127e250c47f88f911ee240a4a1c79d0b560724be8891d016a2894bd686270cfe0e4a49fc2b901ce16ac47789cd13b61e6c0e5939113d524f60f781eb20be3f4410b90f8923b02f4be848e781ce09bc073893d11cd245e34296f89203151c0c948e78572039c2d581eb1202288452289e3136e294405e834f1fe241dc10a82130ec11bee8379141042e3fa215cc0e704e20ae21c4c1c90f3a0e221a4c1c92df50c0e4c088ba85730c0c15c80b103de1bec3b881ed03d6039c3ba826d036a0d243d288e6857307bc37d877103da07ac073877504da06d41a487a506060ae4473d59f11cd0ae62ba82b891cf07bc37d877103da07ac073877504da06d41a4891d0f4a1e2c13985ab306624fc4738923126224e448c8917126a244c2c4868506ce189c4a148e781ce09cc2d581c311ce294451489f114aa25163428941863e189c1c948e78b96170c073830304e618d42d5856b11ce25044e689eb131a269c2c486850c4e0dac4a1c7070e7249224a0c56b038607ac9e4882d104e1f244508941144a5c6497b494183d6589c37290a713a615bc4d9493f920223bc4718907120623ac9e4856b2856589a49ec1ef03da0d041a181b50ef65eb237dc0e727021bea473d59f01ce0c0c139843b13c624c452888e7136d1bee13985c30b9618dc37d486b8ade10e237dc1eb17a6006c009886a8607039c18182730b86174433e86fa9277508c7048e06926f129c07e486ba70201ca37dc26f04e221acb51893b0df624ce0f7983305d124760f781eb03da1dcc3ba8309037609b237dc1ef0df6247449b8f1e923b25b44c2834f12d51bee00d81eb0026619472080730a2e17542e18013107a1bec619486b8b56174401084350b8621aa48ac1c91e25242e1a797a490d7004cc20430381ce09c4073830310d523160338e8e90d709cc47a85ab140a27d405e8a0f0d0a285c137878f138e0724a32430381ce0c0cb51886b27da283a435c6a503da618c12643038b560c0c2b885d5004a129c00985c3107a60cc28b80fc86070c0c61d8a0e8b57034c35097ac860707bc0f581ed060616ac08f943e8b5707bc0f581bb06121dcc9944303940a1a142c481d511ea07bc0f581ed132221ac13681b50a2e16acab3878b0ee2285c50989c706921c1c0e4831507020c0c4d7486b8eea4ca2142c86b11b5039e073890b050a25144b1835b122a255c462801b03d6004c13e891d2ec61adc720891fa7da01ca48ec963050a2514073890b118a09f41ad891512ae1e8404896a3311a254c2b793d0922b258c14289450f3e039c48581c503de07b41ad8565122a250c238834312a61cc4c46942f0122197cbb14915850a2514073890b038a2454048970a91cf1ce40a68793038a4fc4b85942f104a209c40b88a1066a4b744e1959c81cf2314473895701ce151c61d48e781ce2314466894b0ac2258a466c0b10cf25d8a073c93b12862314142894504fa239c0e488cd12ae24540488285128a07243cf859b110a1f1c0f592612e46039a48ac285128a5d8c32f8963069e1ce4a1748cda90e252c14289450b86004c41e8963069e23349f68948919b0e748a342c3a2ee3fd416190da918b23344ad8285128a258c48e890b038a0d6c48f893d118a20b4412882b0fb2205c454893f12a611c44a194c312522454499895692530b14494493f850a25140e288c5104e22841ad85590e6e3c5c4af4933850a25141ad81c50f3a) (ReplayFast.packedGroup 6 0x7b40f890cf1d923b5476b81f704a60cc44d18903112507c63cf80e7014e502c4834149804200943c98183104e22840a481f1012207e4053855d0297039c0a589b483f707ac5bf41f180421e4c0c18827114205240f881f98aba24b20f8c7930306209c45089010291060e0f781eb06f64f04185894c82931e4c010802501ce07b40a4875b0cbe0934048937b136a24b4053814b9a8623fa0a4c73926f626d2087d4d10501008601282e301ce07840b4959f004211c41cb81a1029a052c0a489a711ba26d49f88565105220b4412882710221f6496388a103061da439a873304b609640fb81fb03f208dc4c587fb0fee0ae44a387b311220c2c4b581f10dde043c16e41838f2607bc0f689630eb2197c36e824d01221a240c1439785c600940b4959f004211c4347882d11964fc44ed839725822204a44439783da269c4ed87390f2252cc47483968d1f221c171802502d2567c01084710d1e52244ed468f8fb207bc0f693f1104e228429389b50aca52ccaae8091049a197c6d686dd0d130ba44b58f4d12523f2a293c56b022911c601082e3004a05a4acf84710a4e15ac2e181eb0b9641ec7fa82170c6a45d2293c47105c605a4acf85270e72151c0b482e301ce170c0f581ed0b6215bc2e4865f315e258c83a8fef215e278c4ea8253042e19a63c789568b93039c12781ed1b2209322d8c5c303d6172c0f6895130c6093407686351c81149e2a382e302d2567c07381eb134e26dc0e28687279220b44259309136615bc4d798630cce41fc7fc82172ddd11c617181692b3e11c44d393f1105a212c2b58527261226cc2b7827d03fb07ac0f6801b2d4607f2238c2e306fa16c42e4856b08e2149a2e4c2e303da0244126867912dd16c6171827d076514a6372973a8a4f07ac83d8ff529b6085400d8e7288e30534c4d87d110e24f7c4ea87d70f8e05a407381eb0ade09f447796a30176037476482151d710df63d081150a8e4f42118c1eb03da07f612686b71c8104569f8882711421e4c0a681ed31b223a40fe402185c600940b4959f137a045417189f100424dec5254021822a00840b4823104fa053417189f10b8617440f68a510f3a4f240fe882d0122212c126867d28065c1c520423181ce0b8c127828103d61e8400d8e4104624e042e7423183da39b473986b7049a117cb51418181ce0b8c4f881eb03da42c483b8ff104a6085410b82131cde0e4c528827d0035008601085d1024e292c8ac916110d610d2093c2e326f627c208ac14d05c627c40e285470302268c0938a4b0a9e158c5208a17046204545144231884a4562093c2e313e2071417189f103b6049a08ac0e701821a3c1b681ef03d6515c4068863022a20bc4a78300824f07bc0f595fd146a039c12785cb0b5a16a43b987a109f6049c52a8a5106161c141be418185c627c40e280e703d607dc189907506f2209496393971452155452084250ad2285a012c2e303de07b423883430682256c3988771028e06a40ac802513e2268c5208939062607140c082310a52149a118c87b105e0e043cc8a548303039c012895b134607dc17189f1062607bc0f6834102b224e42388a410352051c1a18771065607ac2098231049a02440c08357130a14a44b485b11f7625ec921889b15fa3ec4a9382e88b6325a40f7832b0b6225944b345b18bce039c12781eb25f2192492187e1113619a493686a5005e0a040768e428a53151c2a785ad149506060e281eb03da0de48248faf20fe20b497c85e70fb2490cc03818084630cac012895b134607bc0f6834102b224e420980e703ee0b8c0f5824b046241247d78ec925f24c3c2944231804a256c4d181ef03da0d040ac89390496104c07381f705c627c40f5835704623eac76181790a52414c3de89810fce0a2c8254231804a0b8c0f781ed0682056449c832b12b6268c125841301ce07dc0f592f90c9201ec3fd87bd046214a44b88ec48a53170c2e88035111e19f450b827d012a241a118c1eb1d6a05cc78e402583de07b41a081590352051c1a1877112b60b8c07385c9121e07dc4998919062608c4012824b03de07b41a1877b0682056417189190f26104c23881b5131214a407385b10702209496393972496248a2d8c1c912c2238a294c1ef03d607b483090531f7625a4322807b051e3d02012c35901ce11c449581f7049600944af8528804b11c419585d503de00940f581ed21223ecc826905d0bce191436384a7211d08c617181ef03da0d040ac85c912b6243c499891901ce11c449581f70352051c1a187710e620cac1268231082625b4294c5ad125a153443e818527bd08c60f781eb03da08c44b98eb4846324641ac80e7125607bc0f581ed124225ec01a898d209a417403b8efb0b621a2411894fb0a522354402887a931b00d40f581ed25f201e44c490531302412c14584412a6526262a9892a92f707ac0f68fab25f23eca490c92b03d61fec92187bd0fc225ec4c089210aa63eea490c5c30ba207ac01a81f3111e19f449086b70aae428a4bdd2430fc21fec3de85c30ba207ac4bd8035051607cc44790870d6e19f24bdc1eb03da3eac7d9897b1f612606009880a92f7110401b94fe926724cc2e449739d8a3b0c766864900f625c61478ea892df170c2e889c70cfa025413e88ee911f039c12781eb03da10ec33c828101ae223c04c80792099))) (q (ReplayFast.packedGroup 6 0x197c5208a4b039a039c34385492745004e00d8127004a0b8c009959f06621cd413e85c90cbe043c4d383531225043e1a789b3136a15341cb40138036049c055802108260094171827d0b92197c0a483310e6a004c4d389b3136a1cdc0e68733285d004e198827d0b92197c009861b021e151c0a587932da6060a0a5c0e713c627543438668821f074423594ed1b05004e39c833104fa172432f80130296043c0f8942f0a8e5eca087c0e713c6276c4ea89c10d0e1e3c087862912ad07c60738793039a060c52289fb10561a1c31488a92de1052e0f580711c810526171827d0b92197c0738919126214a4343892d039a4f1a093c01b0042104c01282e301ce093c0f68281119a19e4acf824d0122049c48c893911c61e4c05d81c906fe20b444387c901ba180c9f68935125a07e4bb594b90a0a248cc138926824f0094073824f05c60a0400d88cd03da19e412680912b3e1a9421d80210766052448380bb024e052c06e895503f654b4919866c82970b8c4f881ef0f8e20ac1bc830b06320b844c2412781ce052448380bb004a26f417189f10766093c140801b03da19e41268091024e03743e192c10aaa5112093c0250292039c12782e30502006c466959f0b9e4fb4525854f024d052617183b3004a039c1278281003623340f68679049a0244acf8021082605244d388ef0e7205340f88067029627049f689eb13b64efca488505139a609c4e841f181ce23bc05d89a70766093c0f682810cf2093404880dd0f864b042b5989a82971a9421d81eb00c225540fd80671c8254b44e086bb248a4e044f5889b13b61e3493c85650dc64e2a0a4c2e307660094073824f0502006c46681ed0cf20934048959f087600849f8988d105a1f240a488eb017603744aa864900f654b491b823682934fc44128817105a1f243ec988d05c60ecc1c780e703c204540a6837d298650dc2b2817b00f654b447f80f710a602ec06e806500c61eba00dc02503e2008420982e301ce093c1288281046205244f889d511de155c20a89cd0036567c48c96a303fa15f404a8ee28037039c127828103da006c4ed879104b50526012825101ce093c1718281046207c401084130572567c16e8a41082a28a400d81491496092c35b879f0295006e34a85c303d6172c3d0801b26fa12145e983f90c710b7607381ef0f260d641a7896b136623ac2ab80bb05c20c2cbe892610c8e4fb44da42b9804a0944073824f05c60a0411882b9004108c617180e7142e26bc4e3868911ea1e4c485940b105a02443e4823100c221e2128c02504fa09420f8c021004a0b8c2e185d103da07c44f889c705ba09f44f1867d0cce093407688f885bb0b8c4e389f101ce093c0f682810572567cac789db0f22043c12dc2dd04b6093215cc1eb20ee3fc410b821522c639bc35b951522ca10fc8a341f1804a07c4128c2e301ce093c14081ed0b86174433e824d014e567c2d841f1804200940f5827d03e2094412586b717a6052c00d879f1495094613e81ed04a107c6012827d03da07c4128c24d2d46563c0a441f18f260094010827d04961adc0a54181a0ee0e6475c414b81ce07ac0f6971911ce24f4185814b00f206047e28fb51fe2094419697d111d5060649e81eb03da060410b904f20ee392479d4181a2c643147248f8e829707ac4a1414983da09f412680912d46052c52581f10dde05220a5c09101ce1e4c0a581490dde1584a0588f4829311c49bd4021804a0b8c073824f004205240c089190e6a0a0400d88cd06f6092cac78015138e17542e185d10b965f1c3ad418183020054171959f0e6a039c12785d50b8617442e58281003623341bd82b904961a2400d875b8b8607ac009883d211a405c10a92ae86f707ac0f6824d0d6e2f4a0c0c37b12721cd448381c903011cd62e185d103da029c13e873486f70dec294c5c30ba207b413e8529014e1cd6126979d0cf914a620b81eb126a60cc294441784fa61921bdc79305c6039c127828100360dec47180bb03925e9441682310f92024406e93ed0c050dee00a801b0baa170c2e881eb0b962334ac797c720ea3fbc10a8e6c8573563cbe34149804a05241bd82b914960d3c4da42b986f60b8cacf80e7049e105c2a386ef050207440ad8733069e0ae2399c9bd0a9a26ca377c54705c6567c46686890a961584520868f82b663da344ca17069e26ba20bc37b03da105c13e8471049a1adc930830b11cd11c63cf81cd01ce0244238834f12fe23aa238c0e712fe241a20bc37b05c6039c127828105c6567c2e185d103da029c126865f0cfa0cc41cb834f069629044c2834f0e7a4ffc43d882f10fa251c4d14397839a039c4db868727450dee171959f01ce170c2e881ed13e2269c4ed87390f22043c12d824d0cbe0b7413e867d13c61a1c19889d527fe4bd443b433182b615cc0e842dd81ce093c0f588ef050202ec0e586b70b365c649c1414980420094171814913e224644d389db05ba043e073824f0a8e15342b089d5138e056c466810e85bb0b8c4f887910e72039c12781eb03da096c126865f29be232c42593ff13aa056c16e907b1fea074410b82810d6e45d216ec65f05c627c42b9986304fa5204477425b81ce0244053841711dd05260108025029226f449c8a4b26f64f04412854704b602440c942b98a92290212dc79f0b06039c1b681ef03d6) (q (ReplayFast.packedGroup 6 0x91250bc2cd05a240a250ac7530ea247d2509c035317928464a8877c938f1c1c4e349eb93d64082507c3390499283616c8f6694170b648b94a098da60ab2361d29d0c1218e20a5c6c30295281e32b84388a7714ec238498d938218e4304898c940b19149184a03a04e408c3a98ff094035d841c049ff82f22bfa4fec7430a850cfe19f824493f718e4bf5896d06e209124fcc07912a927d635b863a92a325442878507184127ce404842b011d27c607581c093d73d4c16c82c12205279e81181751d79278e7c59021058243d24edcecf04263b624ebc5650a9a2d024eac16113a3057401445038a062fb24e7c08b086d2736ba896148247048c08549c783ee0c5c92c47338e6603c24e1c1ad283927061b9811f038126fe6d596ac937b1e5c0e5806730dd031e0eb80c7038126eec0c978a93730c8c98d48fd853223f24dbcbf5027926d62b5895a93670c7caec49b183b60484b5f49af83f609b202cc05900aa07024d5c1b525923f2434c848a934f042436c8b72934b4cfca7084a4929f0dd41b9894f008d268e4d189a51f36132c7ba49a5896612d47bf49a3adfe3e924d0c0890381267e39c8355270d18ce05e868528c9122631986f2836306c4244484f8362213a487c1b1121d26760d898c6933706c4b2b464b8362192a4ccc1b121d9265e0d8949c932b06c46ae49938362625a4c8c1b130a126360d8901a931706c4b82498983625f924c2c1b12ae926060d8966a92ff06c4bf3497b83625f824b9c1b12f6d25c60d88fcc92df06c49d5496d836256524b5c1b125fd1b4e0d886d292d306c4a534967836230da4b0c1b1269909ae0d8826a92bf06c498f478983621e220e0c1b10381256e3c6962492b3053439c938a821f07141ab97d9021d253618f850b29510f460d8848907a1113e2e386d127f20c220d8c94d1b96113c6f8927b0361255e0b994fa815302a43f04955a6ee00d4a84495197fe14145fe494f98aa07dc5d2494d9afe12ec6f48db909a238024a3c50b0a02308231ac25d049916362df86348b170c7cb6e41b98c1610220d8c1b10372062c2278df10b1616342bd490584e63862346c68d120924f63a792729273182c1ea49358c1a18da363c32d0d8d24ce35b934889b3136494449318a1e141467a491392262d22227c44f0b16163426d89310a92154c5b549318b1a162c26d8b670aba2d8a227c44f0a8e06c40dc945a925b32a42a68cb0889f113c2c5858d125724ac68685531a2524ae2ae85491a1d24a62ab8c128b23157c2a48b4e889f113c6ef843d1b9616442278ddf088a4c846b3444f9b66113a2c8c44f1bf6110c6ef444f8b1a16449658de5125237542278d60925311242258d6e924f142c7074923860e0c2419182ae92430e9c1d2800d0b760f42378c6f10ad61d62293cd9f0a4d24660238dc1042e362a489cb1d16512326465884b119221b413b48fd864223f4b2c83050ee22562487c08902665d4a485d43528b9241e6d582b090fb21f409284f292070654a0b4557981630342ab8c2892031e3c33394e691ff1e6c35748f98cce5be20c2c559030923de334813c8913016cac240c9a7ca1224064968f0eea0feca5d40c981924f942449885090d23d604a92a891df05943a3964491d705943a394cd094a0d12474c56125d1239e0e7932b0315238e068802891bb0c8c5874185829e4e3c0c295dc91b350d492897ee919b053c0e39496911f072c9c2487d89e2517438682ac90d709ccaa3484390860ee204fc09f01e1218e9ce9700909f183cbda4285850a045a00ac01531a5204600a982e901f0054c004743802a1d0a406c015302d202600a9824900b0054c2e47f5802a51b23ebc0151a71050e00a81428fa30054bae47b5802a44e23d7c01527651e1600a8c248eb70054ab64757802a484a3aac015298d1cd600a94c88e670054a65469b802a1a6a377c01528251b8e00a93408d1300549144669802a489a014c0150051175e00a85d68c93076c9ec46478c4a535a2e8c5570ba1180e98893808ba31a14333878f0e6e584c46587548b9f1b5429684a88b9304e45e945b1842e47c2294c6272f91149e0238d9d0436362228fcec7042e3b72238c1b7101107c60e381f0882f07241c043b3863e23da1ccc4c10a3d0e5e38396a886fb0ddc46c437b8f0e1e121bcc7952f1d0cc6220884e85df073494b42e3817a4fa216ec79f2d690ae636a8e3e84b70c94a90425181060bba118c459101d057e0af97c283fb1e7cbbb41fb802a093c073936483f3072cb5741f18f2230b20f0c5592c210746b8e981883071e34af0417f8d9a361a0a5c1e70fe905262648f96824f0d2cb64411581a25a82087c1c528f10096064924a80431ffc3be401b83b663aa009c1270036008401282e3002605a4acf810f04fa039c2e4865f022a269c4f186870f1e05242ac92ef28f9052606b843b082627540a489db0aca071c90f817f26ea54b4019953110ad052605585c303d6077420b856f1c8211aca7785a8822b172432f843b022a149c4db4115a7e2209c4508825102e07143c980e703c21a1cb7786210c3a189c4dc81150ab20e3c39c94c3286e1d5c36286490f6a54b2087c2e3004a004c0b4959f024e006c07381eb13e2071413e85c914a2197c34396ef0c3618a472080711401004e093801b05c6004c4f8893904fa1724198873514a2) (ReplayFast.packedGroup 6 0x7bc3c247d7a4a250d2371c67700261f5c371861883e3304c5ed8c0d03e22c12876ccaf0dca32c286dc56716d5433693882032c59291e21d8a46a1634b348f34f5db19644c26e5c4bf1b952d067ae8b4131853dde0e7933914413d768cf91a5099e3dda7accf5d1eb212c488c4db59b5636d2857d519048258b2853d8b7195d243e042890ea14b0c8c94e4dcb898a372a84fd8b9195d3d7625684c71eb9285e50b94dca123459c8a3908f89a23d9a83bd1171eb6134489950158d9e405283ad07520ee0d641ad8b0aa11b0b5415f8fd4a0c341841ab835d2cea3362703ce0703d60c02840d1c71e0611048c6507fa0fe3ebc18e8caea0ff3ebc5f4507dad0a2cda83dcfaf16020c7459b4d43896e350c8ce507797e20d74599507596d6334c1ab8c3486231b64af292de861b0c441869678a0e744c488b84492259314e08281c085430a841a14b219f1a13448f74b13966e0c5c58943519642314c5f8835118e5314eab7835717bd2c86599956f16410b6e5fc8ce518f6339c16d8c52a0df0a7c1a050679d920ba2832d75b23c5418e3c686e70e4d30de61b8cfe98f314242858ca0893312645eb4127824e31e2830d0610a1e59cc59b5061967e14145a3505d8b9a19647078788a0b7551cb1b932c99070d3464149f9888e27e282bcb9303ee310282acba703ee3162829c0890489414638298a09a734cec69c9353134541362ad904ca09f2c0c5f3835b180926664b48998a09b15742af8b569f431e447d0859aa0973a348c683e923d5342e6858788a0930d540f850479fa2407c80b8fc501fe3fc280dd0771fe2085473750158d9a042a7fec6970c213fe604584329fdf016495a4fe98d9a0ba27eed65307013f061b98fc11fba061c6c14fdd83ae03b4034806d10093f360e283809f971e5c3759643124d3f0608f80ef01f53eeea1a840a9f5f0c6418f877c9d4736bcc409124889f5ab422784a68ddb1bb47514f0b9e163f6c7d7821b1fed3c2e7858221042641f27d9c45931653ec64b484a69f5705743aa4fa5842636527cdc9c101161d5277dc3711df53e5ea1a98e89f0f5ec47564f53aa1649b27a6c2132105391610f82131c893d060fa820b12bf011c4af4f15ab0e3c52514cf8b2042479c8f1953723891cd60eb80eb0e6a28a279ac84f1b213c56a1a94c10799246e1c7891a9217242cafe405b881e016c09e4f13a29e3db4268917a944f4ad400b8a269e17419410b91109df7275426f4ef9901214fa779cff51ce6088c8ba41638b8e058c29a802902ba4bf2773c2e91dc7129407e4ee1867a04141584a09868e057450483429dbb1d1cb0c416382c605843a44edb8bea3b2276bc809139d030606095049ccb0ba49ad82b08f5b399489f82231fc918b62ef87ad0c593b5614c8d5c9a1b1644686855516a116462ad85909d9b102c42796649d9325ec3794e5d9cba2e8a6f9c3e51be526264c497ed0bad3a9e01d8ea69d8f419c7ee8217223d3b1610d82211f613ade9c68ebc8a3f147c75b4ec38bee544a759c57b2f7138fe1b881c082470a6c09149d7a43a38fa470c8e113ae157c5a44ead8eee1e1c35e4e998a922d9a02dc05b02420f526bbc7731aed3a0e22d92b28873022c40484389cff46ec8c883db23e139b618f8cea9cbb07dc6294e498cd204fa721ce91043e409a1d4c20b041216ec1d44e3f8efa0c7cc534e1f99c2339c59d856519c24dec64a4e0f8c121c5a51dc97b0da60ba250bca3b142e0b3c7c94e07964e0c12700cb27281d37ee0dd81ad1386101409f4df1a3264f9c7b94de988e615bc32d4de5964e0c226e0c1d906de4a3c9808dc09bbf06bc0de813a893b565c24e8cf29baf22dc43a4dd58c1a01643444dd38f2a1cb2699c7970f1a34ca6e5cb411f49370630689709b7763349384db98c165fb26d9c783037a13da32ec7790cba2c9a6d6c6190bad367e4bd948a9b3b25fc98b4427884e492a61bcc7d18aa30dc5ff4d9183620f4a6c4c0590411361e6b787169aff2c9c3c44d7980aa083a6b7c5153095359e0d883ce9ac3047402f4d5d8646503a43ec19510f9355e26684d1207d2b0e9eb8ac29a8713344d14d399346134499d4d0f8c9a1d042eb4d0b8b1e1c442eb4cf78aca2c124c7c19f02a50f664c783d91ffa0f7c80443d987ca0f6480a4c3785b633f257ec5c515f930b678787231e293096295865a981725a498b4b7f9db61c7476e4b73ad263e1a5b8ceab1d6610fc7564b4f96e215745b44b41898e132426191aa964f1c4c38785d6963b1d0c587c8090a85195e32b878895fb173438b4a579dea3ba41ed8f0494ab401479484cd2065294e0da81bb03f65cbc968431198820c446504a51810a0352524ca4914a245ec390917094a31c7c3919172949f5d5c8a783df22892936737916307c64552525d5ff1db1292688a91110e3a4432523c6712549291630a972a948707d402386d305fe192c2eb4689841e1fd434481c0948306d45184205840a00a251fc189030e070251dca171e4928de14f8028946b073c91f4a33a446102a506ca0d22cd28c60d6818e945b04cc0968980945704cc514c12d0381137e0978135038113763fa81c081df03bc07481c0833f220c43f886d10e2137426f8767033e1492513c743140d28961b8829f130200a2510c66924e9287e4048540943b1d0c29e4a1b82ee1d4c5884a198b8a)))) (q (q (ReplayFast.packedGroup 6 0x72c01354578c8a0a321e4c0d10791512eb5396cf14c1413e9a0904ea893021c21b526ba4d60e7aa22c08703814c964598724946f4c9451b8342a87f06cc0da805ea86709cca1a542f91aa0864072542b930202ca146c5e7051a49b2a11c97f0941502e4bd982ca0c32844830907495ab502c56a850115bd5076b4c850b26c5506e12085d6a82700341e9540d993a0c7c67e540b8a1613f456b4947928e1df27aecf5d222d4d8eb6e9362a80b541c078511f8032447a9ffc95f1fdd4f06bf793c0a7ef0404156510d8f424fda165c2cb22194fa60ec87a325594f9e0ec8142a7c717e4a8f53d982425174bf6820ea7af182c6c8511b9f5e328418e8be69fc7182c2e04e639fc638e488d451d8a3a467a4a5c94b1cc54f262f98e18a78f2c9c18353c1a9c20f34ac38613060d4efe35093be852303dc14853bf81a609b29d9d44b0bad4ec63c4884f0e2d4eae00b80192eca06c288fc01702ce01620dcc1b926913d8e26284c71ec53d867b0911f09a2450a9d2c1b504d94e7608082b09dbf059c0d847d78fae4d9a5bfcb7f1dbd4e6e8978e5f04463f7a722d569017a4e6a4a5ce4512953faeb928feaa72f01649fa513da4be488c27884f30c2a575a71ad85f041250d410581292fd9252e4a58e34859763547f982cb207144367f1910d05aa44f29c8c101055d4e366d5929ea7174da42c05387ae92460c16982bd1fa14e16ba19738a7071d6c2425369a6d2064a7fbd67d1fee189c9b15379adf60e04af18d309d33136c2ae8e98a6d75b54658536597be0d3c61a4c8786960d646435363a5ea31dc1aa8cd8a6834d04651835d165137de6e381e5089a37da8cccdc71c723652842c4c70962400c84282172331372e6e58b40a6c30df4619508b897e1304845535788e611b42988a06a6ab5cd49a9c4c723054d366738c9506b62cea9a3cca10c4e327a5abcc8719620d345ab534186b20d5c5a44f719ee20f4a99ecc7306a6334a5eccbd92f4230128bcc9072d59456e2fa86b30d723b226f4cde908d93fdeb3e86272db93b968bc915b1dca27e47fb50d9a1b20b047b352f9a03e12ec7925149a63238e48a68f65096e45222d8c5b12131420616a96bc941b28347f84c85995632141a78d12a0d71af498a966c9da33b4473ace7520d53b467a392f9267911168408ed10889480e25784c91e4d3ea69a0920309623ea29a0c4af09923e6299ed73f1e8d36b634d826d047a2c9c6d6533ba31a38e4811532da3d6425410b9022a63f25a49645311898613047c9530f90123fe2984d87b0c4e1fbc45d8dd2850b312c6638cbf050a31ca97fd02b1e5212f481c52fba136085c8f952f9ae7a5d628c1cf3b1f1e085c79250f78d0e1a1457950e9a3b6430c8e380ff21ed4396b4a86bc8d171a2c5f48b0506b6304a844c217211142de15d90e8a117422c8d7821720191a2e3458cb106ba2caa345c3570d153de68729195230603fc85b4eed9eaa3fda755cf791dda05dc75552f5adba2cda7bcc17902e63de2977d23124d93dc697e884e9def02349284ed188963bda455d0231f1a471c86188ab23dd37060d98dc09a8749449b34699890e606434c94069a7302c44d54c539012151232ec7810cb904060808c52934734e44d184cf1a852dce2268ed096e32dc45b98447089a3dc232bc65708614bb65ff811917cd2666acc85cd1ead14ee29d8998a5c314e43fc4e3f820a040471f82aaa37b1df431586271801345668a91bca59b195c21b5297a00261ac75e51a7ab924a5c8d346a38d4625ea32bc6530cad4b2629584a2a58747342208f08888b3ba42229180a52b463c94a91c8a55336bca97869d004909ae4c895c504d526262438485293206b40dd9186911b16ec44646b18d622622918c03d24614a9e2b18b48a54318ac3148cd4a52f5724abc84cd241935fe1b98d7e9e07458478181731f194a562208f04a4f720242bc5263a62e03f292cd435080d49263ca933ca46f43c43c448998672226415852338e264fe28d0d1a11f3e13449054ea7806e3a9a918c03500723aaa914c15920a5487e90f9546a44f3e2c780817322bd487ec1f865a984b11b461284728b1b171c2c6521d896647ea634c35b18d13c3625282e09aaf452c71c8ff2847f2d0471c8f0d1aae3cc20f6c1ed0212546411f8028a42706bc0c551d58c5218ac5b651cfa31638e481051bf8eb6122a8decce50c4e338a29bc5370a5a11aa8d3d1af099e469a8ddcb530c4e2d528dbce391ce946d60e19932a353497cb56890aa1bb1734c4a4acf8c4e2b3a592c62716493d5686e82d305763d5286ed0dd05823db2371c2f30da61b8a8cfc8b9246e54b28cec2d51c7137060d5818a87b30e6c1ec4957a7f63702466c2d312ad153e2a788cc9247047c491401d8a020072378c35d0de123262a988c8900b004c40247d180261f428cbc6cf120d027e061809e8c8f1e5432342a18e820a827d9c64f1f653b8602195d49a671e5469949b98d9e555a063c375018d249e08f89b88c071e5c49345118a22180a36bc6d71dc11cfe1fe983a82bf1cfc0af517f8a56115c2de8437003e16fc253495f83ea257a8bec6150f11258e1ad8962a2ab1e54a5647db86ba1f6a8a7c15d2fb945163ca93a487870f0ca2e513f8f2a623a484d881121144e62b18de08ebb1e343ae5119871e4de2888c1072fed442638a95d28f0b) (q (ReplayFast.packedGroup 6 0x3436585856b1869317e12489a31a160f0c7b58ba10496064c11f865f18be41d4686966e9ed70d0c1a086d52bc9343627d96f70c4e1df2685c323220e0ba262fcc5f1ed530f631386aa96d7189c9514b639a1a15442b48b62960b5a646d584db12fb2dac2a98b6292f3189c8aa4929987a410a11fc327047d155e3bc87811a1508fe13791b5064a08fc1c1808f0492092c4d18195160a44d42ab42ad855a046c09e43c387865ab22abc88d041638dc72089790322056c49485570ab630d24bcd04d089e15a4585423f84de09e41c1836f011e0924125843b064a46d44bc922512fa18ec1eb823e92fb422c3764979864a1df41c2836f09f6064c4d18195160a1a3431391a70c7616344998515094214dc4b6468d98622a44586897d18722f844bc868ca36b0c9412491b4a44b4c1c6c4508ba11638da8dacba1220f26fc4d15085a86a4c7420543c39b564b7a161c3c30585410e1058d890dae257a7dfc1072e892c161a183410e8257944d141639c7a410c10e8fbe811f058c047813302721bdc16f89ef06460acc2fa82491a8e35c4379951f08764aac99186c926162c14a9785a9315e27348e79107210a3dca883ce39208d2c1603886490fbe0a04c5792508d53595435443c995222c3461c8be103860f2249bc09501c1113e6098b0506aa2f6a0b1c139049246d409c8133011e092c0b180fb28ea056cbce90dd126d058e0b1934d0272113c31d91bd220e1df2457c8af0d55441e61991a10a1a413a227c139011e4d342278ba126aa03f2227c139026604b4009828101d6495419487770eae03f44b4844e8ec35ab407e416382c604e412491b482c7058c099806f049601ac40280710272023c030934d05021d8461980fd0efa4c7c9aa90dd28964894b37837d220d4896af29224a6ab5ab4ac892dea63f0dd428880d324a24c7c9ee4761a69a058c099806f049601ac4028139011e2e8419482f30ec1440e79682d720851d861248ba10b52440cc678760a69b04e496d808e82c704e41248163236b0c8c8534163811e01c4a3d82810c921174928856f0cea19ec099806f049601ac402813900c20924506877d186603f4a2596ad02c652049b0910795fe46d4bbd502ba0563f1c80c80ff1fa5440e86e87d10afd423685a90e1230203fc8c44d0f979230045ff8a8b16ee46f4923416380260d0c1a081631a1d3cce10b8f328e6b40e471c91a48787423481f82bb220d0afe1e182bf31e90f0e88182bb2071023e047873502720c8c8ca83d70c760f0a39ac08f07ae04e439a863b139a4d346a381390e6a0924853534d87ae092433d90a71ae21bcca8f984d2a5d46669858f218ef21e043c18d0a9be7371c6f98dea939f193c4e74e3f9c7e0ab239ac73506512386a4c9223277d1cd604783d704de0c9c31d94e902723c841e1d1bd0efa14348f2408f811e0f0c192812d06460dcc0098eb301d61cd43ab96170dee413c470857b22ed3aceb0b86f7141a30045ff8a8b237a1df428597ca8787023c19183c29b733afc802844120310f0e0478013049636e4096806f026604e4038806b050220141e18eb305e6098c4e088090af2466437b8ba1047d4666222899d27293ace099806f049601ac4028071050204b4124830b1d66466450685f50df2564c3878308a333092c9aa8b0517d2627c60643c386e6004c21d867b0cea1bdc3d38b270786099413189c10a7603f21e1c3c3232a251c8e751958dee28326dcc325011d1f466d582ae8eab4efc911924e811f36e40478139026604b4124934d0eaa351c8534755849603ac159843b0cf61d54379951f0d924c2c8ca475588761f4403682b300260ba48cc81010eae07043aa857b01165eca9a6cdb9011e0c9c09c82b30492429c6a3828106ea04e421d867b0f4e3b246b887810d4257048caccef239d429e17489bf01f936e6194808f04f209bc31d94e91e4230045e4877d16ee1ffc5454a37896a46524dfc9bf2a311d867718ba0811f0184124830b270e0ca4096806f026604e4038806b05664d3414093bf290e473c51b85ef126658e46dc826d15aa02d404790a72fa224343b0879d1a61023e124824b1ae2023a51bc281146e521e1258805049210ec75993558b021112759c64f2536267447d4a3785664d548e7408f900a004c1748c33283a564451b829f1d661b5c0fd899d011d4e1e09c9387126616341938a9326b228344a398e0a70f04e413794e926aa5d52790ca0d0bea564c9c34eb99fea3c840ba8eb89fd35ab47f484a6a72b10ecc388579088928369ca8a0ca9032c3461c835517c14e56840902905ae3c929a6d3952446101a70fd34d1c3d2a9e553834d14e10a6614c8ed50ef20d0a935c189030e266a335d26b0cd551f610f8225207551e6ba09351a6a23e6425c8f7aa8e7190c14645458e86151276ec1b5037e3cd260dd46b2ee12c666d58c1b0ce20594c1f829f1db92c4e589831f06262c6276fcf71002e006476f5471957615945304d13a09a63c4689442d885a2c9aa0dc7972b6a4ece3cb872492cf259ca0d93b2a8b7516c473546daa321d1cb56546b964e4a72a34c60b276d518664a8abd19ca337400e8bf8a8b702b40508669263551662af94a8861b0c34a2c49a1810a2682a2cc77d17920c545f353b392ce4eca067c0cf079d0f2604a96c2825304a41e45159a28e456421f9164804f) (ReplayFast.packedGroup 6 0x14de10a909a858747cc8c983e91d2506e624580cd30e1042e70c8fba819f36d496f40a98202264a047c0cf011e0924125810b1a8e19d448885f50de64c146b893490dee0acc6a3843b2a3e06e4ac985a3058639ac31b85c1203a58047649631090211d4054908c858706e400982c3315e16949bf85368b4b355c8158e391ef1168e21d87a72b16168c73596810a1a4d8a2d1c7a7008a0acc0dc8013058662bc2d187af027914de8cc8cee841b18ec5e9410b819e1bdc193810a815346ac054828a821714dc06782491a8e19d4047824b0bea564c37b951f1ae2351c21d93490de64c142d286c90d960acc0098d5512f61c3c0858e79041a2d9cadf410b808a004c16185a102160a04529c26517a51c3e009921d2e51169600980450f4e1694085859f0eea0acc14082c31cf2294c136832324450b0e0c9914905863fdc8fe8eab1225042eb758d8302161cca29bc0cf0bea351c33a808f1ae24d24379853700261b2c9124537870a145c3d344ffaf060ca20eec39909fa2fb45ee834f184d064628684ff1a49033e04780cf03ba064429b85c10c76488c5e946379b8e37ac1f383e51aa114de0c8863725b609bc13c81dd019e320c38744679e4213d20c8c0cf190614dc09b81dd0c76064404784670b3e144c5e48e790c6e0dbc8d28bfd85723b7479a852f13152f2623385130322167c09b81dd0c7613ec0678c83011e18dc1b78bc91742410c5e94bc9a37a1df46008b7717924b445fe4d0f9ab61602233c1dd0c76320c04784671f821462427ca0d237a51e231bc0cf19060ca2233c1dd019e320c427813703ba18ec0678c830322023c124824b050256b42338d3d1b06518c6c486371da1213e13c870f941a343a31bcf6b07862e84a718e4083bb033c64181dd0a6f09bc194452dae2a12b4262852c82bf057c154452da13a085481841dda202145c0ee42019fae3eb410e8e2883bb033c641808f04960ca41b783830a2a077407d81b502b6262c73a8e1b04460854a3c93131e8d07760678c8306520e141c1836f07ae0644047824904964e2c2bd867b0cea11746d581dd26264d242c6896d05562e8429b41dd9b560114009840b286a080442781dd0bae0f040af8809240108062968ed083bb102c76693ab1da1033e04780cf03ba047c38741dd811e033c31b820103ba09bc641863b1cd65a0408f98490a1241d231bc0cf011e047c31b870f83b604f231bc1dd190609c41008eb283bb0c9431b80cf011e0a040ee811f027918de0678201011e1c3c73b85ef1fc618da73bc70f011e39e44f5d43517a51c3e100863b0492320c06791090402023c1858cef25da27acaa88bd2819f08041b98191011e092431d870f1ff6167c2898e771cf2369c9df83cd019e25ca73bcc830e1e09bc7fd851303221684100824b1cee15d42b890dd0942585c999935b17b139de641870f04de080431d808f1ced3fee100870f04e2146431d8c83011e3acc7e0ca0d1cf246f427294788e1f0804387851929060644100870f0a32168431d8c83011e004c125804505021ccc9f28fc100320f3c73c8e77ac2e413c8bd8ffb044639da387c513064a0804641808f049218ec27d830b0e1e50d42728c5e8e1f39e43fc83c307ab2e849764201811e06e46418191011e04dc09885170a2a08042f78e19236d08068428c830322023c124840b0e1e0994131820126ce492c22e83d48e1f1c3c7685085a10a4402884d1091ed6497a7bfc2d305aa3dfa842d0851906064404781370262145c28a91b798be1c3e1b980130492092c1e194c106121dcc3c0870f1b3a0054a3a8580a10b023c8424537887615ec29b91b7263f400484182151cf54b463ca89c69ab7356c07d5225881648761068bd2a4034f3401451b5991633441a68b68a35747241f48e849907320c12491ab05d218ec19189bf1da146ae641808f049218ec1748e2b137e441a8d2ce1b28f20fa46f84c839906440604781b983721042106d223041a35fa641d101011e092412582e90646073c4df94751cca386c2c68c82a20f320c70d51018322023c28b851505d21604252867b1c3639d48838e192201441e73a8e1b08164b3c880c2151e8d0f561b9888d07aa4b449df925105f2193ca0381c0a16f25b49a44c839cea088ca3c4c5f9c363d1c10a8e74985f070419e939096cf4f949df8280840b5a7410244c1844639ba0c8c2490322342c1e189a28323064417493dd1742130451bc5170c75130626091a68eab30142b58b028983145c8de44ab8ace15a42a88b668587244c2b582bf9906328a11fc7550501064688382c318be08fc1248191078612ac15f84cb146d0afe255921d23490646880824904960afc68689cb039e06440ad8399097f15242ae8c2e857f0afc25f84c1216e40328a6c26d05010e661cc8c8da67a0d641a58c8c915f22bcb7d51078492342a880d101097e13048a95101a2e6132c8a5508ba4be0ca2787c12109ea155e3b985568587092c0c982c287334d945f842c38492317c1cc8f6b211608fc1258f0f07862bfc1be82c309313c3e7b5969906160acc19189bf283a4d8c90386e51e1d432e285877c9e1f3c3c8659033240e52a48808889065a1f9441083609ed736acb568f6a873363fc1cc91ab095a4802845d16f22ee13148a64c5f8492092c0c989a31a160f0c5d08c5f1a1b34342af855d1621))) (q (ReplayFast.packedGroup 6 0x3daa479c1cb2c4122ae6168b7e837b145c96d91350a2e076c86e8015115601bc0de801505d522ae28b8140837b004c09f81bb037a047c33493f70e930adc232812714921df2353c1fb050119363ca86a68bfb0c7c18b8a968713047c99842a9a266134488b414b82020aa202dca0b11e658ac794401581520054bce864c802b1934047846108b2016c0548249049617dc18593d127ba48ec3b88513001a00540a58f6722ce133c8b0414b824e3dac1a381b5090e1d2200ac05b011e1934054846127ba144c31d84590492092c18582e90646129411f88ab05d21294009911f06560a8400a85fd02963eec1c48751210922ae8ae908d096e3d9a3a4d085211a583c7dd83888e275b5c52f8aa9069a29ca326c05b27e6023a30ccbc90ef9016e054808f00b61184324405b8152023c2fb805b107a01049dd90aa80b702a428b808f046202a4124832303b64f7411f8461111a44d4ba5805a8a7f34b42488d268a7b480c81884b11e6112560df87872495052e8f591ef238e430c811814b23b50cf611884612efe15f486e864d2dbe241a054c08f015209242fb83a507561164230867522ae0cf4140824f11550cf617480130c761e9c140824f23561464790832302622f4c4df922309f102a6047823104961e9c90084950cea064c054853f07e60ffc28a8749094a554419e877b0a7a186483a8e99211918663a4808f0a7e02a4aa8840120350cf604782310492004c2fb89910da6175c19e86190ef21c4c50449918496064c6a88d751b86362c16c916c8e930924054824b2402064c5d08d0d22da049c7b5908c8a7f02a40478495074619d490087a70462092412580130bee1ebc10283c308ce14fa34dc3bf0d3a121229fc193205628344a3433d8026175c15782ab020a2c9c29f828125fa2642102c24b03262e843be8d0d040a251c9ac9349229108161258193205502a6125808f092a0e8c33a87a7049217dc102840107fe0a046aa8a5305020ba40098a3b0bae02a414f89af03f6257c19e899481530a04054826317a5081612592010326023c3d382310492004c2fb82050ef61e1c85b8281049e1a6c1508b4e840b0ba412592010326023c24a83a30cea1e9c1188249002617dc191828106ea28ec2eb8749053e26bc0fd82048e930a041ba824f137e1e9c15881050a7e1d2485b8b4fb1a250748b09153169d125690087a70492092c04785f706165adc33e90dd0326494c912812723ee2e8490e84fb1c2a12548b08b0b0ac22c428fbd1f70555487612592010326494c12487a7011e17dcb5b867d244a22349a4921ca4a71e9c04785f70cfa0ba48fb824b2402064c86e8249246f48dc6d5829f2493129c2c8908ca46f54fc15852258c9a0dc492991f7141148760939207941a481a900d201011d481e8a9877ca40311841258d0ea3ef0dcc17b864aa12b142c2808d0699c3408c84a82151d19282e7b48a0b1fe522ae67088aaa36f63147c751abb1a24c4445551a58a96158c5844487a496121c34e83d2a333421426784b51f1145b6686916090cb01444325153a2be458c38e9166a29706d476b8486a29347bc38e91ea98d34944a1a8c68829717840a5511f857e4d8cb3e862523ba3e3c25b91ea87130e245a45109896213248b65101a43600a287bd0f7006600e475e50f79e4a00d475750d99f761252855c1db0a2e04f284ecf25203e12f4814508da10a476c25e8f8ca10b3e4c8f084b723dd3e767ce9207097a47da83ec2690411355e11191dc954f2a9c55c4a4f9aae0ca24d6ca4f135a452a1e4cb0d187215b41e45067a30e1232824c3230ded410e227848a9ecb3d9416c91529cef20242a24b419cee2d02213c029089e109a815d1e319c32834686460f8c1e54ba1d9cce119c6339464a83b319b540760098d8f101d359eab98d66979b1c1c5e64ffba23e4ad2729c3db1ca50e261c48a729fc73dcc7c783e91c393f5e2cf86a2971b0d345c6480d901a5152543ca8f152a296c8248a869207240c1554989aa8e26227e0c05701a93eee0bb81791d5d28c624589ab14613eb686c82d305763d427bcc769274525e64bc877c9e8f15949d040ff9ece3d247a88f8301fe3e225a7cb4f0abe15ac69a44419d5e11047c14edd894203f2759c77d16f62c2c6188c0d24922a3a755d6890ddd39de7ce84d1240d39ae1a082be9ccb167c91b4d439a86102a018c0310076384a714c785053e0ca270dcbd92c2e4cca054c323026e1e9c05490669c2b303c5468be905de30326dac0a1015a00a25b1c0a1015a073c47b45918b222d8a6abcb2709fd34f66028be717fe56dc5814c69890e12140688e7c985f049c7b589a296df06d40d6818a96bb56c46e943e7ad020f9c1f283eb1cf50f9e8c783e71d1d244e17a82f7185e11c40e0438996de2ce41c48b5c857f244c15f8d3d18d135461b78371024d0c0e3ca862706061c9a69ec32b06aa244a692cc9f1a060d6c5a24c838d0a1a1cbbd90f706b62ed25eec3af2ad12f26b39907c96cf3a9410a90aa95ff34141ae8b4693ff088c10b8e4c8933085c70a437d857a3c92093c49915fe0df4093470fa2c639bc1118ff08bdf17bc49a449986fa126457f46379c6e390431b870f0d15238e34388968e1f41d46d594a28c6f38dc72089ff12751706a3a8e648b4b34cc3c8879b1a6d113e06688e283e3113c0f845a39d26) (q (ReplayFast.packedGroup 6 0x3e3a582d2a1268d25e66ba8b0512f135d6315862719f518de31b917a9aa307141c94d0b8382040444c4c87974246f47724c2fa30658a48f94c2da3f2482c25e8f9e964f40ec10990a286fb3eb47e8837d1fe105860b08faa960b18a467e4afdad162cda543c1571f922bf49664a51990e4daa219c539086528eea19840a943b3e9c2268eb093a33d142268ea890fb517443e492d877a4e0a483c92d0ac2241a4aeca8929522a3a4abcb3716661414597493980d623da499c4ad1e4d241e496854b199906f60de8bf08a8b35c4a8f854481bb0724a6280dc88cb0d0423289d08f5f082c30892fd22f914ee09c82ea866f053419b44278ac215b4585426994863802118c231186a159c60642318ab61574609420584d229420d7c939081102a632f8249049608c405486790cf6023c2308459035e35c449989110c921bdc0c9951f002635c450e820506464c8c0c98a0b12fa4cb2102c2811aaa1bcc982951f002635c450e87a71d9209947208ff712ad06be05482310cf2023c1d1845908c219d433d824b0492004c00a8385118e14ec19387af032608141e18427141a251c54340a9835e09ec05446379eda12f48b541af8c6e092c4838d470d721adc8ad81b7035e0dc46f580fb24aa2466a0e8918920f18dc118824b0492005435c867704e619cc35986b7302250d49f6895d0652429c41e980b260e6244174801101f628ec68789072491257600998110646293c1e180fd30162f4a371d17322d212f47b44637846218dc13d808f080217dc1ff826f107a0034192971e8c6f08c412581390a2e18dc2fa86e304e61adc8ad8d0f1ae2547c1b981b70efe064c10585411297164471b46e39a8e18de28b8515046204e41258249002a1ae433b82730d661adc68781930c6e0fcc41e800d00221b8c1048e371c82413458246e383260054339867700260dcc1918b270dc636745d08d0d211918de20594350c6e342c194463783260c8c31b423192ba252c33d9565046127ce0d681bb027d2576175823092af59f4b4c8713185a4e824a5c231015219dc39ad56505d502a66a380a88c0f086c81243c9a7360f2474782211c610f26112821f20490b2eb6d8eb704424a52118c607070e09bc1e4867b0cea19e421d824b07ae004c37b853b046224cc4ab935928d6285c3be8947129653b41658735062e1b945ea42318c0e0f2433c86f703b2092c29d826f06de09240098141027e01bc03581b30376047c33481210f5e36244f9898b04623b42303c3c90cf2092c12482810dee14ec2338933263a181c6fd826c87931bdc05486b7079215f21dfc3bf237d0f2605480130d6e09ec125824927da285c1e4877d0b0234344ae8401185e45dc887871f22e9257605493ed0d6e004c12583c90b0225726a1c2a5220112fe25f8c350aa630a2695ce8d2046088c8f545518ab615442b38d2a9a4f54d480e47418e820d12616c5931d312266044889897c71e6c9cc4bdb81a22f8a5e4c05520f916962c985a496ff0f5c7514b4f8f3650ea5a0c1eb1ba91a260f58688893b16fc24e4843871a210a32ac65520b92aa60eb8f9a944f07ac5134a2583de2892521c1ef14851b1e15d86c694bf4334a70468d8a163f2a29dc0a90d1a11641d183ff0802118428b801304921ebc6aa8a5f026e00541c2915704b652841378a0d17a634347a082090c223624846877900aa14ea52fc68d080202a41ff84610a2e297c175895d942e34344ae912c92fb3a644be495da8fa3a32346c95d0492023c13782eb011e02a428b843b07ae1a345548a171a1a4cea554c08f14bd1a3604780a90cf6145c27d843b07ae297c2bd8dab1552101450b877d0d1a189c8489025231e46748f94aa982165c8252fc013079125760548281011e25748ab82eb011e092428b8a17185e45b24aec08f015219ec33a851700260f242bd959105d6145c27d812714be101450b877d12ba1a3252fc0a908ba14540098a5f28d6275c8854a879a1a3e72165c2cb1cc5119e175857c884f5b2c36c846687831a841e0842694bf4c746a143c18782410a529ce0d04463c12524c0b5111d282e86c8f02939f063c0aa815b09511eb67ef8e39222d1c8677b93be8c97273ca229870815302a444690dd0e42023c00a85f706de19f419287ad0f4a4ca4325974b1b0d1eb612587ac941301ac40249799a62046466a48ab98262fa41a78bda8f5b074c9b447218152004c12583c9839e516c99c9475067b01bc0f8c06b005106f60e58a8881530cf412480a9037a07c42fb90dd0cfa5adc1e48385244a47dc5d0826f0efa197c759830b0a161df4543868d12f258221e4c1f1226a223419e80a904de0f242beca170afa1df21e4c4011c4e096c10541f1a1ba2234047833d049202a4137836f037a076495687730ee20f240f8813f03764e4439043c983b20dbc9c48347036a4cac9fb93f9253907c627d833d015209bc0de865f141a1df47598a8703e234341e4862727411c865d0858114150cf60de82eb21ba02a4190808f0bee0ba4124833d246d15f6b5c87212d7502a60de80a9142e06f405482eb226a15f412582491a1a16043d69881185e42423d6c7ad20f651f4702457d8efa44d40548a490492092c093944b20ea1a2c6d5857d234a22ac04a907b1411282e6868dcb16811c8e2b199108e431c8439191f29413498458049918472) (ReplayFast.packedGroup 6 0x1e241268e0f05ee43ba19fc07103ae02ac07880c504f24b6413e87a71d99083606185170b0106fe13880c300e227ac20540c99c42374a061c0c307a20322094c579272a48e2064c271019203b406480c3014a027400987b481930d04289833f041a04bc036806903ae03ac00981c10eae262c0948ed7019226ec329914a8253144c0618279067e0834c40827d1ff206fc09483d51ae215fc9fc9649275d04a631d8129252a31720dfd8810c762dfcb6d81be868309e4061820d025e0d021eac63b28f237c468a92c309a2110219fc271067e030c1e8c0471f4a36da19fc2790186075c13e833f00d201b409780eb07a2144c0098efb0eae262c31d84331f4e0f541108ff7043642446b893f91f6910cea7894ef213a16ec9fc8c2f04425dba1eacf8f231e12ec8ee43d1867e04bc13c80ab01860d0627d827d0a3213e4790863b1d522c4c0948f051f1e05cc8b1433f81560836061970c837f33945d18d15192a338c59d8687063e3542094d771160a18ac314831318c903a6829824c81af36245e940c7811211c432c833e8187031c098813901ae03a47e581290a26030c0df98190d321dd49d741bf84fa18ec6d38bd2818704a4289813101ae031c00980c33062091c052827904e209f431d81390dee0c8c16f8d71079a082c73c968908ca0afc720412981ae004c09880c71f96030cc18809103ca0294074827104fa18ec09c81d70a3206fcc15812906463eec10588090af2252a094c01301d209e413883291e2a0404aa881290ddd06fe13e863b0186031cc18808f01ae3a040988fcb048e027413c827102720c2c27d8fb1037e0b7c4bc90c523e240947c790f90c8a0a3c363807b23ba10cc8e441bf84fa18ec4bc90251d1e3e3c10a82d3212e4bb4a1a957a81af09e413e80c3018e60c404786dd0c7604c409c830b09f6075c06b851327ca093433892a51a2a359c73c8ce5192a5b4459d40d784f209f406180c73062023c31d813903ae093407892d7148e3ac4c2b8bd2818f04e4055827125b2030c36e827d0c760c2c27d8279018e197c04785f71e260924ac986f3036a06fc37b8d7106820a74351820b0f1639047fb967d26c6320c35440c7827202ac13892d9018609f412680c71b0637a46aa86f71ae217e482d86f31fae11ba063c0ab018604e40eb827104f2004c12692d904fa14646c18d55018e0b7c90f96e508de17e42a2857a818f0ca49b88fef07a257f43fc95cf2b2630942de8810818704c41ea80c704fa18ec09c81d704f217ac28980c3011e3c4c125824929ea5ec40df8fb3275e00443b883470a86128c06b8637024e40941918e95042a362484b40d784fa23347fb8e0504463ae2061c9550bd60f540988fcb041a04e40eb81311f9603c4061827d0a264f9431d80d715523da48128f051f1e47cc6c389f9099e47246d091ea955355f42528d86841b09f413c813107aa031c09c8d55041a09f431d870e92ab2aa413e813901563554098843b04f20f54063863b01ae083450690251ed23c147c7895523e508360eb827d190e46f41918d890419321e6e19340955309f409c80ab0bd635540eb85130262359c96c83d5018e18ec526824d190e129431b88cd155246f41918d891c812aa615981112c2e3dba466d1d5168e189c5a245eb84f209f418584fb119a092c1248fb104fa18ec06b89791e0a3e3c8f990c5204a17ac77b48cd87aa04c455488cd1f970244a1281e501dd2aa605588cd84f20c2c27d8fcb04fa18ec06b89791e0a3e3c8f8902523e605cc2f18aa911993f2e13e830b1f6318ec4bc9162990f09f431d82e9243e321a7d5cff7234d0f5609c81b507aa3c4e0eb827d1f610f561388fab036a075c0db83d5020209f431d81391e260c8c44c824d137e50948834fbb825260ac1054f1387aa09e4aa8827d0b9318ec2e443d59f7609f431d8f1307aa3eac0db81b503ae09c413c82e917420ca48de8f150a32469c2cf869917fa51e278ad5fd286a31a497081d09e273eac0da813903ae509407843d584e209f431d8fab1f760f542899425027209f431d827905d22e8419491bd1e2a3c4c73c904e87ab509409c830b09f609f428c827905d20f527ddc1b502724a1a7d8d405011d3eae0da813903ae02ac078495582e62554554c00908a913e607594eb03d601a43ab8aa9041e488c2e386151f3613e2554d4eb03d601c40eb92711f02040455488d89f4f3d6c88b84bb22513e6e0eb87571f613e06c4192709edb07ac02e80289d2b3a547114f699d22409c11191f0898313048b143d587aa39e42728ba10efa361c3128bf328a230c27a2c08b086925c60fa80472f2a4cac4b84f21a9c21462643c27d01ae321a781c5f92b25385694e87732559177690885dd235e178c8d645dd8bb617748d84cf787ba3e02609c4bd1d11109e60984271c29304e6098cf718193b5ea9792a90b8a172c76b4ef780ee23326bac63b237a44ba69dcd7519f90b461688d3a9ddb084c8434ee59eaa62ec7764eb78a663fe2759cda704da4efcb3f4d679b064b146b34eb18c7639e41d94ea992f244ba593cb2720d93a8e00986ee9d33493c04693be9d1b265c0c781b702aa4ac49c84e638bc217742ed90449c2b2c442b18c349bab2fcc9308c309b97191436345038a062f9a4bcc97902322c126e1d2a106ae47526c5c6252f91361e8f991dd097a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2d52554c0bb15271e5c28780672841291e048942c8843108458f8b2a88430d6cabb409ba6ee1f9c3de87e1248a00d432180790842026c28d951a8f77179c01a82c70f761f8c9364557939a56ac1f341b9837236c2278c55709e129166738c9506b238e2518cac9158214145624a09b04606424fcc323264517de2fb94ee93e301a41fe978893d70ffc0a049df80a255324edc757024d26ee192828092db1ad4821407380d201ca4aac679011d1eee03b87f70f762274a7e809b06aa616a4a5c6450c8642f2499c0592fc5246e9e18348814f029c9354763889e1d8a48cc2e90ef9244e73185e723e123e6242924b07ee0fcc9fe48eb94624aca408c2472299202e1318b408ff3073c0378a088f6b01a4054478797e22f5c0de8bef2abe2fb23b3c1b724251d5e05880ad10791d263cc87268e6757dc76e471793be12f48c943019efe0c0237ec3a5074e16eca0946ef8be624d2368c0f103811b1e8369767164d1aa6342868717651a8e4898e3e8d3316fc2dd8b908cbb197426389328cbb400c2588f228ca708e44704637829e4e9a30fc725042322f4437884b0421184e1ce850d07e117ae6c583488ba710549dc45918c4e5f2a2bcc68511f1151674984d11c3913e69c9822a89d35be441687c910c2570c07141af835e1042244c30b0426276c226908288f7191411b4471a23a38e47f241ff9bc607fc6b1446f96e64282232d1912302110c8c6444188926492219c5f1091110b691680e087c71b94b2195fa82074c5c081813e832333bc2848190858b0b14ad443e18022006403940d5809a03521eacabf15462aac5658ac315790bee17d820a82fb070c04a817c87a3016452243b38c5234da1bdc6872f550c2632e830886830f841f591b2867f126c2bf43118ed65742186cf8f23e60b6481243019eca3fb2106c5f7011d075e3b3963483a3466484641bf87c63bd208ac70716b903c62748c0a81d710b432e409d89de184c368871680db132c7c64069813a03b404e806d00d201c40eb8804813b01c4053809c813f14343be409d9ce201c613e809d00e203c204ec09f013a37ac0eb877724aa0dc41b78918813f03c413e809f00e301c431d40e9823604fa04fc09f01e201c4074811501d602744e680e901e2027c038809d03ae04fc0d981211b2205866b882ea81d703c4038809f01d203ac08ad4f305d503ae04e80f100da01c404f80e904f2075c07580131c92007c09f88dd02425dc44608f591ebd03ae04f80eb01d103fe1809233281d03ae04e81d7027e048477182e681d309e4074809f01e201c4034809d03ae03ac09f812101fe4dc4a7983d3139903fe078809f013a075c036813f023e275c09081b300e203fc1d585bf0b8638fc3a48e4881ff09f44e68d910b8e38fc5d08d7481d309e404f809d03ae03c403680e90dee004c7248071013a075c09f811f024209f407f83ab0b7e38fc3a440ff861a3b8c7b091bd21a63d8c7a740e981d603c204fc0f100e2027c5fa80ab04e201b4bd883ab0b7a170c07f816101d1027e07880ed013d042e2bf93dc813f09f404780f1025a02740eb8271013e273407581c10026058408580712b5616ec0388daf2b56593c2e285c71f363c3a04fc09f04e209f404780f100e201b403480ff002620240b08115021709340da810a822b0274138832704fa023c08a93dd0afe37a4126411584fa023c08a82df049a487c52396e50765045613e8c3301fa3eac7df96e50af1027e13c809e82175a6ca0a409f81e2075c1388013025a027419480eb03821d5c04f898b209203f207fc0f103ae04b44f840f1813a075c09e811b023a3a8cb7540efacee0932062d4d9222220e2061c8cd022246f204fd25f0622242a04ec0c300e202746ef809d018601c496280a50156024402381f50f0e06dc1b9836f0a2a145c19481e507e620f4c0c85bd0bf23a0c085409d8186027c00980c5014a01c404e87b481af395c80040c58186075c03880f11386027e13c80130186027c1ff81310a2a145c03881d7018a02ac1d182711b0603c439980ef0646035a077c32917a63fbc17985c526e22e848a786fd049a202c68681271de5031600980c3013e0fcc1ff81310a2a145c03881d7018a029441e85bb0b7a16fc2fc80ef036a302c13881bf065203fc8a5869903a2045447582f3024e2e841188ef281ff030c12380a5107a17e42de932107e60ffc74180fe837f004c0eb832305d2082c0808eaa81ff030c03881310a2a145c19481bf05e62e843be90471ed203fc6c3861f044600e42e9891b1d0906fe009968924f60cfa085c2e9094a0e542bc859119c103160618071013e075c0788d8304e20ffc28a851717a63fbc2dd85c50b8e20f4c598011262e0e542bc85911a55027e13c80c3037e0fe413e98690b1a145c28a809f041a01c40eb80c5316603c460592b309160dec4d140c584fa030c0df858d0a2e145404f820d026201c40eb80c501de06d460582710682042c2f889a28683030c038824703ae145413e81bf0b1a06d460580a507f2145c04f820d002604c4b4488090dde1644080834105662a4c5d04341a1d23042062c27d018606fcc348013011e04c428a807103ae03c40628045049a1ccc37e8e29229d0cfe71b8591209a23ac23d409f84fa023c03881d70156027c96c846d26ae09c46c18279067e16343d3896d256e) (q (ReplayFast.packedGroup 6 0x75492a851328463b6c13e80a90cee19e41d286b7220d35366a4824b0cf2356a6a4c24b032535060238a2d2d8934ce05494f5011d0c46b818625062133860e181c5171b01a455644dd808e073c26e4af3823e49d2561c1db24990cfe19f84f48b9701042e549fbace22dd24aad54720cd253e05e80bb15e62e34bbd48e3884a123240ec0131eed1ea626284c71f251dfe3fa8b1a8b6703dc6af4363839e2012000c32d0576179c3a9864506c6207441092430fca08dc000926c88830b4c01c85b2887b11048e5843d23d90a1e2f2843f050e22e2055c4cb1f2502962f980a5015620f23bbc069015221923b3c56f0c91149e3158ac288970db447143738d420a020f2d38d049906de6dd8f6c808f0dcc670804703ca3e1c0db43739b2a06dc0208ea8808f36540238373042a35221bac38f00f24b521b9d4ed036d0dc6201952286df01a440841e583ca06dc6a48069080633840548eac83ff115c3d441b7836e07967518d94836f35246e3877f03fe149c6db808f04fa02a44aa824b008e0dc43bb81b706e60dd41b78139164a37cc07d81e51cba415c4a782bf08964dea293c77f0616149a0ffcdbd1b8e07941ba837101220934aa381ff08da1d9a3bfcd951d2a371c3bf83710eee0dcc1ba836f1d4634cc2f88d4d06520acc03482810d6e09346fb95471c7211b41eb876713f649a46a04ea99d463522699cd331b8d3a8e10a80469d2b02440f24e83aa724e5a3b3c36f0ece1082738c4e51181398e3ce8fcc819f21f40674e5786d61c1cad9489f888e227a71bc4e51c6d38fe295808c9c6f4b2400f9814913f190c03c92e5113e577a6c3c1d3031505266c38149099e12dc8fd4e2980d25e24888896e9c4307146d14acf8eea2c92566cacf15992c9609c813324a92c8e5928b2299ef33dc70e4d81a486201c6c04a05865a28126c0c6c51b0101b60368f728b97014c1fb807285f30be46c4402d8b963c940168e309c1b228c702d2c710264a426fecc5711fa31fa4a4c7951291372e2e3829d041d266617989b88f6f03dc7e747a9a2fe20f400780111331182e2f38dca889f021c227843488871edc03dd1c9087e463c2219025239210eca9391f31bfa4794770988124ca0f5c1f98f8f1d1e46e4024802f03c60e3c10f912f1ada1f8492187ab048e431403d847b0f520cac07980f70c1643e426b82b125120bcc84b4dfd8886549c8db4df189923e3a221d1c9088647aa14bc2d701ee1b1414b4deb82120bcc36c917880e304844c080709bd3490c19582369acf06240788a3e8f6f359c782449d8b9a127231bc5e50f6d15562aa86368f070fcc49043d18f060f42062c513018936ce08d95a49b5b0154c494b4f82ba41ba102c055040922660828898841b19dc10648f3839a01a44794a5183962d3a4b3d29326f11b060098dac8cd7179433546b18026259a2eacdb30d6112762ea849c80e301c436048ab94a222aa4a9c57312a5378e9e0945c9bbf06848c24dc3812207e2228c4ad08a11dbe1b5878d0e0e1dba6ced3b50e4d345e3ca878f1a092f2e8168bcb1e6212dc8184bcb896a133c7934709aa0e023a34ec0e5266a23fa305c0f301f24c5c8ee45cb805e00e470e43eb9c9e0fac86245af9dda402224ac495204a177c80044958bc217b48c743cb81de1e743c98d1681df32b43c78cb0819b0f2c34e924b037606b424283c70d360332012c3cb0d3a492c0dd81ad090a0f1c34d8025019b146409f40258d3a492c06681ad036a12141e3860b004a1a6c24a92510b8e17142dd896f007e0f84c05813901de023c8ad926281df0f84c058139254a11b42d7978524c61bd416f80ee8b5f602c68a8f8f23ca131c8c743cb8d3a12141e5869b0b760eac2d785cb0cfb553423645cb8b5e16ec34d83ab23fe16ec34e924b03761a6c1d585af12aa06b42e5859f027d172e34e85af0b76492c0d6869b004a0eac4aa867924a260d22d7c69d249606b401292510b8e17142dd8d9d049619f42e585af0de60baa33ec27b0cf9172e34e924b035a4dc42dd869b004a12141d581bb078e185c1d792510b9617142d793c7142e1c244eb96da8b5f04e42d747098efa2fe45e58a8d18122fa4283870903921e6418a8fdc9b3b16ec34d869d004a12141e583ab078e182c24a92510b8e36c46e18ddf254a0a043d283e11a2a367437c94789bbf1a7424283cb0d3655326e1c69d090a182c1e583c71b62009492889ef050136c63d090e48b5f16bc6d0d2db0501361e0a48f9c9af733c466e866719e935d633c8ec282bf16042bd8457032a240ca0b815e837f38340df8f049acf111c8e44d639ac615b42b08b429ac74a9c67f4d55836a3f242434d51a1c6044a699cd7b09a237f2521d27114865382695cda7277e5ea47594d0d863e0c4c6334cef869a2c4a670c37506de321e0348280990758cc13d8d3296c7004c5b14c2d9f5230b20f8c1cf002603eca3a833d260d05560e78013031e064c983807f02aa00fc0f84c338cba6322617cc3524c22fda612c0d305012ece0ac837112de00fc9ad48f988ae23e25c8d27d00f254025b9d1dd09763e3a5aecec51d8d2d5e88591630e3e459a351c6d30d452d0640484a6964f083c2e3939c92bf01a425384a107c2535217dc7790ee6257c17d4b1f882a4ee4562d2b9228910862108b5695871e6418f95cc958301a45324abf863e) (ReplayFast.packedGroup 6 0x3612243c1b3039e00ac28b80570b3e144c2b881591c0e014c09d979d001a0e9c6d380cd0e42061c0da8bfd3036023c9528c87122218ec68a9478819b3b5c1e6897302b24bf202bc02b0a2e144cbce81cf019a015c3c198f3074e0e940da815702b600342de8437090d033601585170a265e740e784ed025e014ca978daf0b8a35540e084830199015e01581cf0b5a1dd4289979d0a8206c402b815b131617449258fc91b36268a2e8c02b0a82015c28981cf026216b43b988c70a2e369c1e685c71ae23a3417484fe8a8300ac28b85132f3a0f3c1e985c51aaa63da276c1cf0b5a1dc401585170a265e7409d89c32656047427690cf2b0e17142e3848701e2150494f4455a472192c2224451a77a612220ac00d002e24e2184cea1044640fa11ec5672c1e483c8eb84471e3100ae01593ed039e08f4620933913de0554c2a806f03e2207418585d1082a0ff41844415839e4ce40158c4100de004c035802901e619a451f80b5012201849f688dd0566105448d8a23121a34da20ac0692f3a00ac9f680910a8e01840b48455195a1ccc66a8cd719923134372878d0e6e105438380e10f8a1f043e188b710e2216439484510a41115603480a901c24dfc3e188a10f8a22dc3c587dd1212189c66c8ccb0cce3e4481384552fbd24267c791f1204a1f7e2f387608fbb310c65790ed2e651cce6128cb6861353b42c6937d305a0c222e8c1cf267200ac0f88247047a615401581cf267207c4bce806900263104037866902aa28fc4f793ed01520a0406992cb04c6093c0358029169e03cc46e82b307ae05a439993370ba2429c95587dd01ae2b3481247dd9d021d8479b8e3905161f8492187dd1e72085c7c247dd887e22e47a547618072553a399d3ed00de1ccc1748ee72a3253b4616909d2306085c22a909a8e6735c442a92ab0fbd17ee0e49796847b01a401593ed047a4e043d28280847b00ac9f686f70ec202840568013039e23dcc2a823d07fa53b49be858d06131dcc399423d847a01a4bce802b015217ecc2a8761002602b4050866902aa28fc06992cb0fba098c13781cf11ee01ac014881d0652633c7718308847b61543b0979d002602b405086690056055451f80d327da098c0e781871636174493284a1141a1df411e97548fbb091c3b0c557005517462b8979d309624243b9937c8aaf03ec0ab81f0847b3ea4280871d182a308c6048c1f0ba2309a062c7a52f0d00ae76e8bf50aae31040e7806927ba3b7c126802b047a608c6d0402b80d2073c62093dd1dbe093476e935b025a2684139863b00d2073c62093dd1dbe03141268edd025a4d6c4d0825d04de09cc2b8979d011a00ac1f08bf502d23a043b082b31fd2255416f8c3325de1f9c3e687bd0fba34545b88d511e2254ac8e84d51898e12b47cc4b719aa23dea3eecb710fba131c6a8495598823b749ee806907c215c40e78bf51dbe4d6c126812d134209bc12e87611fd203f23b0c0130dee17ec3b08a4e818b3b745fa80c50aaf261404740c5a7ba310403481cf12de5e240628073009a38a476e8edf26b604b42b88bf52f3a0934046895501fa366c6b8897d134209cc95285571a2a339466e850123c9255692789549dbf00fc0c3896e9dbb310476e954d1dd53b76009800d002e288276dd54d00a220425facc412f3a2fd2620d307039e2d8c0c5470b9932328c64d8c41022e1c2c43488b32c6a328276bc1b1079d3b4e9858ecd8ee64dfa038c0710b5d3b2601f81409d8f048493a4a9383962a4a293c1c90a4d287e014849b143d3b163c794b09d731b9c8a14e479d7205247238f929d8305341994eb982923e747c984b51f2916be2d78ec696bb3b3c22690988b5f2d742d74eb582723acebb786078c0e084c11090968c0f181c7da451f9d6a084c11090a880e3147c0388eb3089a3ad6820821b1f793ace760821b1d69147e37d844d0a3d01c610982211da611348544047808e01c2714c0471c510be602382f89acf011c6b34a2b808e28aa758c04727392c9e0238b26945b011c51640a7808e029a278c04709e1202e023880a9267011c49946a3808e1a8a078c04701e1052e023814a9d5b011c7f74a87808e2a1a685c0471a15192e023864a8f5f011c3d74eab808e50aa754c0471ff52ff60238bfc9ccb011c7324ea3808e508a74ac0471dbd3976023940a947f011c51f4e1b808e4ffa703c0471ee137de02393b09be7011c9c84dc7808e4f5a6dec0472599040602381009817011c6054657808e195a32ac0470ca936ee0238ec89b6f011c79a4d91808e36426cfc0471b3d137e02384de9b13011c6c44a35808e28d202cc04700b11a2602386888363011c0d8490f808e243a4cdc0471335265602389949327011c4c9458f808e163a4c5c04713152606023898092ff011c4bf497b808e25ea4b9c04712e525be023896e9b2b011c91f496b808e25aa0bfc04702fd1b4e02386d292d3011c4b44961808e25823c4c0470f11070602381c09abf0994ba346d1808e1b426adc0532a9925f66cc982c89b7136c4be40ab899a02aa4d0c04713420912274c1c90d0a02f427483489a9b429462e4985808e1ae435986b7049609f405486770ce619e413d8d4d25e20e940ea92550a263b6ca118d5b24d20f84592812f30e22dbc9ad82eb3036261470d8e0713ae2dfa6adc0470496353497886b90d66))) (q (ReplayFast.packedGroup 6 0x379a0cec4cd1bdd043601a85f52a3d00ce25d800b806a002c1eb8dc9006637d4a7984ca806700d46e485f900160f5c08683a508ae00cc6be410d80160f5c08680351bf21adc219410d801635946ee8d97088e162420f92451136215c3df876d033a06943b285e71426519493e400b9aca37246be8575001600ce6f780350bf2547c25b8de6801735f401980350b1213b421d845708c237746fc838f00f2107442b87bf0fd21614a798d971a96078c9bb952b24ba0434031800a8b0b10ec22b8ddd083a215c3f484611bf235f42c485830bba16145ad811126ee365a2c2c457006a17e42c283bd090a607c00986cd0eb5161622b8bdb0d360e8c01a85f90b0a161c2c18d23145e39dc366875b11f1177601a856f0bba1444bc88de70962145c6f645dd8b1216145ac81731b7d13b601a85f91afa13b46f684b10b5b547c6f34575806a35f40c9857510aa13b400880411bda12c46f3984b118115d601a85f90b1216142c385833012115c2b98575074628e468d8d23301a1d8c679892c896b365c1118df48837214c20d445d8b12161cbfc40359bfe12d46ff80351aca117423183ad0be6365c6fa8d7d099216b222ec45d1bdd16b66f698810446352a22ec45d1bfd00d66ff80351bde11762678d7c806b37fc01a8df91b2e117425acdc909a235f222ec45d1bce07fc6ee8589083e215c3f48d6d1af9117625c8dc908ba377425a8def0b5a12bc6f645ad88ae13b222ec58908ba365a276d51d310237d4265cd4b0446365a22ec41f10ae1fa42f19804876f0edc27644238a5e1b421dbd281076900d61258d651b7e37fc034824b006a02a49f983b7098a37221dbcdff08ba02a49f98d9711121f841248dc9248a1eac25c8da91bda379c2118ddd0c9e501cacc8e37010e137c6ec83b71a9511760548dff27e637bc2658dc8806b10ec1248d651b52365c6df803511121f843f392450f7a1074a9e8ddd08ba37ba2bcc3db0769150601b84ed8bca207a1dbc5890b0e01241ee83b6886f10fc20d40a78312061c4b080a6832f216c438847d0ed214920c5c197086e062c94b821309432d74841418b83160c2c0348197086e073c056823f13e2101476f896f13563ffc21e8f4c886f062c18584372c5e18ec202806f103910de0e7830b20fe317417588dd0be2101436142db847e3baa0c5c30b031658bc16d907f1aee353216dc30b032e3ad4038823f815a20720d8c06f1441062e034828103a60c2c9568773253a062a0cbd5150c0d062e185860729d20f22066cf6722121b8a062d5590941015e22191f080576154015823f039e015c09c8517019a01a41c38edf0b5a29043ba8eda80af00ac11f81392f3a620402b85170a2601a416d80c503160e1c0d8418b839e5e74015823f025e620416d818b018a1bdc09c80570a2e144c0cb89ab0c96137cbb698772892585c38f960f05a217341ce8d2f1a5212842488f74832f073cbce802b047e04bcc4082db0316031437b80cd0a2e01a495290dd26b60f840cb91bc831763043259294818b0b6c015823f0a2e144c03483e109460314015823f02725e74c4080cd00ae073c0c589ab254a351c17540c5818a00ac11f81392f3a6204066851700d2345414094791a8e09341eac25d1d650b6e01580cd146d08fe066802b0a2e18ecc2a80cd00ae00ac28b85132f3a073c0b480130a821a441ea823f094a262c25184a12f2206d40dd80f3003e171c2e685bf0bba10dc6d68de505d21d045d084ed05b61d8406b43d5811e092c473423faf3a1a4c01587210a26145c02b86910a825e740158d9b253e1bdc0628ac30dba033428b851309f601a40098247015a0284a2d866906160b7c3858281047e36cc4e5965f03f628fc98c857907aa07241c0882d10561f24454865719c64f5466d4657887a46422bccd7b0cae5b040e48d0119ca34142bc8cea8e435e7401585130a2e1a448834693af3a015c34989ab01f51a4ebce802b0a26145c02b86910a8213ec9528cdd19ce337c67287370aa6124437287051192256c47391e1203e46244888a448d2360c41d38aed0022128c84e8d571d11195e5658abd0cce2b1a2a0ce790a8248d41d345419cf22bb4b9641b18dee518468c957e819b1e844c281b10d7a1a4c06685410ba336b45e94541819a073c4c287a103621af4348910d090e1a4c61d802b039e15040988a3f049915064b89720819b073c4c287a103621af413d979d2b1e00ac28b8057187603346bb86570a2601a409c812f3102234c76f935b254a31745bf8c7b221632541a78ce683635e74015851700ae30ecac787a1130a033413d81cf00d254744be97eb086206c42a08139025e3b7c4cb92a505d6346483f88ab2229150601585172fd6073c13984870a82061c1264541932a3a0cb904487848e48a40c541b184e606d4ac7979d0056145c02b87a1130a03340e780692cd23a0c4b7802b0a2e25f4bce951d2b1e1e8428986b51d46317a066c69531f24c5424597eb2891015e01585170a26073c2438dc70362015c4c28db080af00ac28b979d039e144c2438d910b760e9402b859f1ae2371c5fe80cd2f0e213a066d79d0056145c0e7851300ae15c42cf80cd1b4e1c8464344ed9f263f8cb0b44878056015c28985171b4e15c4bce81cf0b3e03343908069036606d40ac8e0700a6121ca038a870c9612042de825b131a) (q (ReplayFast.packedGroup 6 0xe5692097f486e7126c6d942f5a37a18ec8f242d1a19e4c6a0e9c7990f2634da062cf2b05a240fa059c04331022154059942503a6145406241d383a6074201ac2b3006a285a0d3c1a710f5074ea1280b30a2e15da059c1d301660eb42dd95110ba102ce0e980b3008621549328189048e36ac51f82f51be6359c1d685c31b6604746da42f585d60ba408082f505610a5e8b290fb218e3e448fa8297239502ce0e983ad0b864994021942500d254d405982511b1e202403e83730da2145c1ca43738b420e5428a931683a701a4009942500860e940e9868f2a6a363c77c8b0f0ef21b54b30931683a70e940418251135629040c781d3242a16f421a88eb264e0dca1d2c3f327e612041d291df07e62bb2240c3f309ca1bf21d2c3f3074a16ec1d3800d07a61394576984723c20fcc57683a50b760e9c00683d309ca45741f98aed074a16ec1d3800d07a613947c483f3284a2bb41d285bb074e00341e984e509d6003c4908eff113e470c24084cf23b63994687469b8b4a16722fec5fd0d35029605280432f7e0ffc20180130be654340518763064e4f9a3b1c013008617cca8680a32f7e100c1ff88f70be61d5cbdf83ad0c924854009840307fe0fd402181a9035a1d9431786b50d7609cc35889fd09b61d8c3d783230ede44ec819821f1d351dbea0e8e731fea087c88747638ec6507460847658be64f24b1c88108ec7478c26d89fd287e2c723add49913111d368b2874d22c11d066c4815b0f5d1a760e5869c8e171c2c1098733a0021c8681484d11e491c2e84186c39e76134484d469b95720c4c54e469388da4a9400d464fad22193a30bc1d32885149e37f81e287c7142c1f143979a66231a02ec61700ba1a22138c27104a10c568f6874f23dd09d608b8bee80370e5c18a8b2b00362d4413a8118862b09ec18a401b862a2d541cb801b169a1c1413e8a6527da2cec293876e872f0c5400d8b4d16aa141c2828692862b006c5a68b550a022d548dd8b5304ea006c5a687051ba622f445f8887105e0c54595839714ca1db45a8947b0eb50e5e5a9827516aa006c5a687052376374c45f882f062a09e4595431584ea0d24560427584ea2d4c55f8b2b00362d345aa806914ca46ec3b28b510a0a621c3904275957e1dba00dc6c30ec61c2c5aa87330e162cec5aa801b16a2072c188874116a5006e0ef801b162e1c54095870b16aa0c94ade875b0a264af413a8f9680371c2c59d8b5500d2299418a839700362d4218ac70b16aa1c1c59d8b530eb61894595869b062a56e45a8476f84f62caa385c6c30242145438581d902791db628297ce8ecb1e945aa86a527021d6a3b1c27914c91d6e3998b3b16a601a41378a6515e202ecbd3979f114e07d445b8379169a638c3ff8b168e672cec18583870e662d423a1c1cb06211cce0348a650e821ccc5a94741839609d45548af08e671e5c0348a650a1e52dc44288a90c4a4a8c390c26f15e11b0e5aa8b2b063e1b0a385c27b0a2a0484385858325311c2e5a98b5500c2638c58b870b062e2bc470281f70fd661ea385c1d90e422d4c0348a6500c2600c385888f16a11c860348a6500d601bc00980b5017a36545a58809077a3a62385cb5503b201a4532806b00de018428a80130a8e559c5a881cb04f62d4c8dd993316960ef4ba793d9162e491c57880d3249e4efc6ca880901191b0e3cc806914ca07241c0882d110e1a6c5a8850b296d1a6e2899823063e1b0ca13806116a601a4532869b0e162d2a361cb5300d2299418586c30e17144459d86e38a1a17aa361c06914ca2d4c1858349105622a48a28b4a8d3702f44868b548d272d449f68b3a8d2306a45f24657a12a342427e8d108c9f416410b90d48bbb072c9d645ad98d214c42998e1a8b13098c080458793021616054824c8b07076408f95548af325a42544575acc623fa216c42d2c1113b64c982e889973ca42689038896f1e243a18dbc896b58cc396418594e22b9c0c28ada88cb1124811402f805e5c4a022c0ad008910f621e846488c310144be42a5803e0a94122445d89d637da225cfe32bce0b4cb8b44378026516a219c0f90ec1002e005844a883f002c3b7441d8016395a20dc00b1b390ede00594e4834f002c0d343b58016233a198c00b112d078e0058892833b40f42668f2e80b30164107410d86165e544eb40358d462e82019c5f112f6175a005c19d1bda002c08683f928d200d2005c4b51a9606746f680331bb20fec029954d001506766be84c71b9235f400580352a4e130c6f7410d9bb200ce0868033001600d46e48de7033a16f42fa85f11bf237d46cb83db0af221043d58853106610dcad08ddd089236946f741a593be3ad20cec035006616b2086c10d006a17e4aa4800a821b002c02180350bf20f5c0ce84031bea04341da419d8016010c01a85f91a961174086d32110aa48544208df90876106c6ee4033833a37b40058033008600d4a789431021a352c1eb8851107e1172019c0331b9106762588d7c821b00d400595271bde17e42c49321242a37e49378ddc806712ec6be400b9afa002c0ce800b0066131c6f64033821a37e40d28df503c6376401a80331bce3594005844d0bca1b341cd85870b0639c427281071a9e0ae46ee846d0662341c1eb859f0b4236da0f1cd65001600dc1ed83b6834b00d40198de70be2547a086c033021a) (ReplayFast.packedGroup 6 0x29040a5824706fa46f48f89163218a409487c800123d5234e0c381cf04f618ec192826f1b122f4a467c27b00d2352469980690152004c01382a928b50c26184920c91932fcc1a78be0839b07340e58ab8913f31e47ec426b87a209aa3a2c79516d503b60768d4085f306cc17c41ab8b7606aa24ec70d093911ae3a2846a83a71e740e9402f807a00ba34bc5f929f106ee3da8d7481e306ec078444784fa1a5a04dc447013504a621d81288df7004c6a145ab86ee259a135c26b1c35147e28f86fa877f13ec50440ff823e03fa0d5c5c7077d03c60d580f0878316ac1e048939c4a51e41108e74909f3c941108f8e8fa3136c363421b9eb61f44110821b1e391f4679682131e8517de8de91f285531ed4154827b0c7617dc446826f27f23ad22fbc139055210ec13d87b51126285c31d824b04920bac42791bd21ee292c5ab902523e63e3c862888902e65e8a154c5f7112604e417588930272227c50b82a9025e232433b86730cf21ed4034926907c2004c88d89d70efa41fc9e38e010c5601444ef9343256a4a542e3987104921f42464c273113f224c09c8a17113e1ed4154813911260bac1d7813900d2446c4eb877d1f5e237c5448513137a2fc244fc7b50c76224c09c8a1705521ed4034806109f6092c14082eb293205e444f88ab18022f9c5458bfb17fe1e74a2f48ababea55fcbbe822109a2463a44fc02b223641ec3be977d02e6292a154c5f702723d6c154889388c204e44498eb2912f098c26f489380a217d424f41eb83d6171c449820e8967225c7d18f7b09663e6244bd793099a47f2449c5cd0d9e380224fc6f71b961bca22aca0b08aa006a081ceb105d100464d880692f22230424f852f1816040c00889c30a2e25ba42bc6dd05d5207e25e84e088f70764b844403879213acb90428f8326207a03fc6671d8901f607696c51a8201f403f926909be01ec201803f10aa119a03dc0ed2d8a49a405483d700fa01fc26f8d411a4e01ec23d828f1c72215c2638f9090af62c48e9466fa256131c7ad428f81da5b1403a807d00fe49a4054807b1b1e349c6a084df08f644848d1808121763bf43378f7d007200fc8a8828f21ce1b6442b8893056208848d689f128ba2302449cdab2015215e0a282eb24da0abc6f487e08cdf466c7be447b81da02a44298f5b05a6444a03dc0ed1a825b1403d8f5b0072179c93480a907ae020403a8d271eba006c33782d31c7211ec936466f81da3504885807b81da5b14934808100ea349c03d801b10a6179c1eb8e3908f649b401c8f7288f742cc3f087e32486227433790b508f60d548a3407b81da5b1493480a900fa01fc26f808100ea3504693807b10ae10fc7c184c7238901ee0768d27044201ea42bd0b30bce5a948ac8f73216a0b1c01c828f24da43843f0924308f608d4258832b049e4624a8c93fb1349214e1668851858e3d9a427ca1705d61df2325c24d0b0a4d2a046c64b011a09322b4c56921b521060e281c914b5111691c951708890f1e9e08da7078e290a241cbef17ee5b8c580446b84820d0a019c6b500650f4e9188ea7200103462bd846a804b0344241802507a520fe9fa8e7d0d79022ea69808b0381207e505801a8fd7523411c93a4836f53840db872e8217145c015810a8d2f1a5c34a96068f271e4cc1e89d28fbb1dac3264783ac3e199c8aa4779a86a1844245476f85d2293a2ccc2f30b31050ea76814302f11d9639a86f6874f118c7554143a9da5d241d3814305d235c44fc4143874e050c19194ed00261664ba4429f80d604cc09680690026275414f8a25145600a404285848b3301ac099820904c628ac3688b26874f050c20094ed0dee481a0bcd1631fe20884885414380d2050c020923b0b7e0e9cbd894f3025a04cc09c85cb00e625bc026817905d20c8c75895e509e616642318a0e8b3305940ac93dd0322136c8b74179828604e4a7994ed240d050e7f894ed221608848b1409d8f020274246402783b24fa400980271d92050c0bc954d004d05e6013859916c605e22ccc387257e0642013c1d927d2009c2cc814103b201a4348896e8b3305044f986910c7601046ca89cd1b4e3aca013ceeb004d050e00b81430c7601447594179828201a40ec93e90c76009c348896f007e489c8ea91e4804f4fa40138179225618ec8b882211fe505e60ec83870ec9009e0ec92ad0ee65a349f4876f0f160e1c0c8826f0c7601a489580270ef248241258f110fd61e0c3ee81791596298c53c8565038e1a1c2cc4179a742621c0bc8aee8fd734145648cfd168e3d1c6804027919a34ec0e3881f1a0a2b243f58565004d207e31387dc8fd72b24680943b174d1de60348779159233f46809887174d1de603487830fba1de45658a63062e0d5454c8ed515451f766818b4506aa1ebe18b8dfc8f072d0c67f831706aa315476a8c7c8ef3621cbe5874f17511dbe3b781d927d20e1c034878300d25a343bc4783951630145818bff18025224528826f16ed1de63bc86e706ba2d0c5318b3f119a2d1428297ca8ef333fc18e893122551dbe57f877c8ecb5a340c847638282004c775803f14411bf6009946309b91b5613782450b091b46035806f13a917463559335126d16663cd95af0b31170e47984771665168637b960f1f25065e0cb88a289d717ccc2c44819e3e2462018c03d00610fce01d80391c5d)))) (q (q (ReplayFast.packedGroup 6 0x1d5c31d83d70b1a1d04159874d13e201a40099515025a0c9c14091cf020607ec174810909e6195a081c133064628ac36881028eaf0bac34ec74113e201a4030861b0eae1d8ca4c8a0d181a303c5468b790d0e1a723b1cc070e9a27c4a8a87628eaf1d043a689f12a2a01a4030861b0eae1d8e5d0887d1dc51d5e6068c0f0eae2a3234ec0bb0d391d5e05e86850d391d36202863a8e8301bc31d473d88b6121237ec23905311a26289945c8c634b1c52382588c47144c76695bc8137185c52b4011aefa188cafa89cd1cf20f5c034977d026a185489282a91cfe0f8430b8221231e3c1445584cd097647ac8ee86cd00223d5c04d91c88c47185489282cd2be9185e4e68e7907ae069230ac9cd027239e2309c9df1d6517de91c8eb72549170627d890b12a10a9e2e682a70489169e2b785a68b0f03fca74408b811611b22b4c3c9126a5c8224ec3a3093a5b2a1e7cd7125550f361e683cf0b8e5ff228cc60d0502097432544b78a2a129225ac56d11e9121e030842c886764c449b425386ba094a178c225043a0bc21b6d0271c7246421a9d04d0ad2344a15ccb6702c501fe0e1809500fd0a1618f862712820e043b5983884a71e446ef943c831f04dc289859f0572302c0da826a83174c5c252914e82af08ec2c340ebb09e3a1c1fa8d7680bb00ac0ab80b1195633440488069156a017464e862b00ce03843e288470c2501760ab81cf00d2004c056828500d61fd40c7854700ba028433484dd0052111c0798273133601840158b9b06da091c12580b119a2024455a816901c21f143e187c9102a22840758d772f0a4c549b7949b0f16334c65f8c730e0a1ce4198818b0c460d4c5f88433090e3f1419682531fa23ed414d8208890f00ac5f88cd10c4605a411082170ec252d47ad8323189510ce7f887611ecd0d4e6468f168317458c1a9890881d71f0443887c50fda01841398b9b0c361aec318862f07fa4fec3588485031631cc20984b7045652540fb8cc701d6312a142c157049601740348013014202b4334802b016233440488ab5039e05a4c248d6f027613ec0598cbf06161c14142861b0d6a1aec25a8cd31cba22f43728a0d028a3e4c814843309c10a1651d8bd280bb00ac0348ab502ae02c405680a119563344667862704960a041238285193a004c33481cf090e098c02e81c12932056c65a8b1f198d121e034802b156a333c66886272bc6055c04893bf196a451445388ad116e1f2407080611ade5c6c8288cbe850b0f5c033863b00ae3a3c47d83e113be26ba0abc02b0bee2fc407d815b198e051c0c9854700d22ad40e78cd3050a1b740ab830b06460b7c6258cd11ae2366c30a87072c664edc64e8067113e18acb1a88bd116a22fc42588a10fe64f7cbef865f049a121c12e822d0136382409c8f1082af370498d87f90056334407d81570ec6370498d82a9050a1184a78815b039e51d48058c9d0a3218acc768c631e423e04c09824c850b00ac2fb8bf105d603ec0ad802b0bee2fc417496ad19a6055c0c98547039e4d6c19185c119a2171c2df86e5050a04e40f883ab01f90a160158cd102b601a455a930709f60a1428a8c9d0c72019c3158ea48c2b2dbc01585f717e203ec0ab815b0326151c0e7935b03e213ec28a82850646249c6ae933f00de01ac30a86888bef03ec0ad81930a8e073c9ad802b191a331c6398cd305661cf466886f71e2e230c40b928d05062e82270c86f0f9213840d1819901c5176605a8dc316dd0ece1d98d048b1f15b4aee835b28fd1056253925e875b1df4b63877d192633621b9d6b311910dc63a69166855702cc205420fafd64d0c60d41e59ae2083a0a5c0130829016e3a78364800309bc02d8001039e4ce40a581f1013e31040968155064a53a4056801300d600a407980b1064e233c13d802b0b1e24442ec8371075a49942bb85bd06e60aac481824703c90dce0158ba106e6251cbaa45d982d203f40ca8ba11ee61d84800458f8bb21d5c0a293731d01016e00081cf2672052c0f880ad002631040358029013e04b40aa8187064e233c1cd805b0bb2051480a86f880b7073c13d8001013e052c620933903e202b4009806b005203cc19294e9064e016c7c5918326e61ea202dc4c70b1e244402d458f82d21d84810445d9e6e0b4cb9c427f97aa2a545c087ff1871052e137809f064e073c13d8001064a04e40a59373141a1df427d861b061600ac6418515179a1cb445e888711661634707952930d24c4c62f931f070a121c4e78f6b057202ac3c485950cfe2f7c1db8c3482972f4c13783851b1205643a0409f8002073c99c802b00d2004c13792ad28b61d8c3ba840100d60fec0378405025e20143fa80290dfa266c0c78577090a14ac6d9809f05361bdc449409f8002004ca2d81cf26721d8c137840500bf53a4759400180260004a2d8027025e073c956877304de233c02f830713be4fe412685c5090d017e000801328b609bca74827b0c763aca000c0010272073c13d863b064a0c9c01586f700be185c520814b1742027c17a405f8dee01a40e78edf26b62dbc0a5805e813f1df404f850b186d017e5d091bd05ea37c42fb4001839e00045b7832526b6361c620813104f618ec4679339005609bc1c285190e8209348c3944d090e031c2c785c508ba017c13f4001839e09ec31d8325064e233c0b488d30c2e) (q (ReplayFast.packedGroup 6 0x2d1a019cd9b1ae2004c01983ce887b4acc21e4431a4323a42213c7950d5d0ff606598e11ee613248c943eb89da0ca21eed239051d0f6e96f84fe87b3134467b404783b6144c02343cd8ae6455a1d5c1f5031d0e5e10e88d48683158c19742f58ebe1da435742e5802a1ed42b442ab96161524584420d824e050a0dfc4e50799032e3d498e0811f27541a3401581961ed4106808f002a1bdc91d83ab0c76354c0068dcb17a5005606581bf00d20e5c00a40cb837e608c15487b5019506fe3da82f5055608ec034830b0e12023c124886507b20a0412794f50326282c01682e50e1e4fcc32f843b08b2236463481bf2eea2d145948b3d11e6245a0dfc1bf068254ac3dc924311720faa1a0c3411d090b96155808f00d20b9417a886504760e521ecc2e500d20bd4155808f10ca0e0c13782f902790b9603482ab0e1213ec699819314160f6400a8a0d04de0c9c5818ae9161a296c1728b0a87b30aac047820d05ea50c4006849e85eb0eec1ec8069055600541c282a9002602a4106808f064e172c761812d0cea28342ea8a1105e90f662fa83bb055601a405483ab011d0eee11d8bd28753405c11191c8872b3a2c8f242ab930a092c124827b0cf201a405480cb025a04cc76181390556282c147845520ca5de46d582bf2d32143c97a42ab8cf226142c0423b8d6e10c2019c6bb0065063e11c93be8253041417441038556103a078c1db0a265352065c6b70cf24fcc33c86b904e6032c191898504f603c4c1183e71c3e2f4c3878ffd05f6082412581032516005c09440f18cf203c435c827301960c8c4c2827b026e04c40c78bd30e1e1acc12582fb02064a2c22a418f84e615fc0c781031c823d0429a8d88831f36ac58c81650e8e19c4289941082070afc008943317a503c6065832304e603c2065c6b917a609ec4c2867904e6032c081830b2fde0bcc11d93d126fe1bdca7a857f002260fc5ec961726661acc4bf818e847701a41be877d084e22542e0895d03df18ac462410397a65fbc1d4870f0022413a065c273019603c602a8bd281972f4c34a8d9f0ce619dc0098d7f0cf2261413d830b18d250cc179848b037260fc5d093fd0a62049c27d93d1149a34f202cc26313820162040c1b528a5015610480550ef100eea1a92231b4e297c92f40098bda4ddc3b087e700121ef408140078f9e00ec3288007097643cc3f4803b0f9e194400384d121fa1b34040982d05160802040c7cf0076044c07984d10ca2001c87e87e9098e133425d80810d9a402c0f78e711182139cc1680cb01e214bc37b8d71047635746bc8a3484770e6c1dd856f08162d1c5a18b491aba528458a977111e6572a0f7c28b1fa5020672c90ff0d9a3f54111982d2209001e11d86cf305a1f3c01d811301e608ec003808103de0e5417983c88777144c2c043958f9e00ec08980f30476001c04081ef1182538411fc2df0ded07be80589b9232e07bc12e819d9ae2082a040c007047600ec3e7811301e612ec3f4808113720a2c367819c83df07bc7134081810207bc1458e331f6e087481741ef8be2564cb9040818d9e0bcc040819d9c663f84112982d205d02060408e61044260b474b40818446087cc16913680a70b7c4d34007847600ec3e7811301e6001c00484c70fd21efc3fe839b047e0674029828b14a9014e86f805307360a2c75f8db9289d014e86f88c103de00fc029805113be00a49ac8081256a093c145901911723f1a029c8c107b600fc86f900b0a361b3c0f7828b20323ee481a8601072a515402997ff0052465c51694e0872b135c2778d5320220f6481b83bb087e0e521edc03f0be227c4a2e9455137e1c44857419d8fd20a2c11d846107360aa4740803b0f9e044c079823f1ce2230426b8007099a0f74809903b033a17fc1ed83bb0f5620cc23298b487bb1f3c01d811301e608ec11f82a920160e6c86f852f096e04d44b0954d01f61a4a11fc4bb0fd20a2c80f423b8fd21344145902882071134a2740cb8196394c72d40cb87ba0fa4875401f803e032c081863b080a4b6c034802b270203b43ba8dfb1021040e01f80690c1a00ac0ed98a51d55032e31d8405003e4b6c0348281020608ec06593810eea14641364103820618ec202801f002601bc0ed8e48820718ec1fe8405003e4b6c034828129320f5c21880132a2a018430d830b164a00ac037806b27ba1e2c3b8877530d200a421a92a50d2633840818a0103ea113c3f58421047d113e31d8405003e4b6c59287710ee6004c27f810918a615fa11fc2b3254a33841858103070220a43f6822d1c72451a081ccaf194a32b4c998aac803f10c400f81032a2a01a411f800101f9099e0798760847f01a4140863b080a007c0349515020603f40508169007e091c009806b047e073c3fa8db51456202c0798267089e61a494d444f81ae5a94b3d9159098e0b4c3ef919081fb349c03d80d6803f040c034951508624a9491c844f01fa007cc34843529320a040008580889f0ff431d443180d202a431d40fd8c7654540819297080a48e4952844f0c1a4feca4c9869255610c429580fc889f040ca8a9239254a004cc3494070cae01bc2278a2a8caf545408184a100d2084c054976c89e70e0c3514103820617c43a0874d13e2004c2799869101a195a34ec8511eb513ce3a695152316040c2f88f8b0976547c8ec41038d3a) (ReplayFast.packedGroup 6 0x9340ce8463137e07420cec10324b504161798383070a24a2027c06917a61c3c00a824d009e0a04bc2834301da049c1748323033903b605880b31881013e00a824d00d20df45e9870f04f6096c193800104121df412895350dee09fc23182970e9e1d4c184404b80ea53b40258105035604e40fc91832eaa0834027801506fa050c02094ed0b9604cc0a580ed1aee09ecc11978509ee0d0c0ee943105d103b60348015028653b4140824d00020c9c07691bd08c647c450d91ea841b53b40208105035604e400981f92eaa460c00a837d0286172c034812d02660834140824d00024b6c193898101da00a42318947265a20e424d817705550836099812d002a050ca7685cb1aee09ecc11978509ee0d0c12681dd05d21184a0e41f9802a050ca7694e927f20b1419185bb04f65e141a189db049906ae2c38eb2820b0104a76810503f23acc0d58051080201ca0fcc139054e5d52082d4ed002613ec0d582a72306005427d804129da172c0fc8069025a04cc1068281065209346bb89810e5e0efc099812d13020b7c1598069002a0104a76806b005203cc08281011336111cc7c873d1a4e05a402d829f899240a2106c4fb0286172c96d832710fa1364169894683f30c8c26c814305a6172c27d945d064601a419282813046251a0d5c1ab02860104a768eb31eb63f7c85694e900a20b1401c82d305fa01cc352827d027e073c3da8585226201f421d94568357050c02094ed0b960184009830b0c0e213ca7493f900a20b1417f807304fa59849f693e9080227cc3da881d0b0a06ac41f80910f161bec9b187132d32162c4a781f9085a05dc4ab404b80ea0104a76804b0616181ca7493f900a216ec2e285c70b0e0a943c28735055d012e03a804129da172c0258fdf1e4a403c8128139204208347da8441053e1366a7690251e060f7e8148a0d29ed0a7e09c902107be0b7c1919029097a1c7480f9055053e5462220c04b1fbe04e48108f2506fa12c480f844109134f8c1744441a9da0ee68128139204212c480f83638efa1a5c38e9028841b005402094ed29d24fe402882c5107e0bcc1919285048e0d8cbc287a3068a0832025c14329da012c169837d1eb60d968c182a785e653a2025c143008253b40308013009609f415394e927f2014443285c5250a4d6412383630802160cc1182492f0a0d942c38f5b225627cc3c284ef03564d8c3898957129e24321b2d4e9121e0bccb3b42a780263acc8c18015121e35dc1238133128605cc02d80f301ee00a44b082a706bf43e410b905e854f283c44c82a71245016e3b085e11211012e0a1804129da172c162918300720d7c75990972372005409c804b0c0a47c4baa85e724da1f843f387e50f561f34410836507ae01a41dc84d925120a04487847523ba135c1238377070603544b488c11e0a47cc0b9805a86cb01a4039813305022584123832511323c142d990f886bf00e42f0821720d249b43f2882106be01a4140832723790d7e00a9099028601a4140890f048e0ddc767817306be0d94195874f0daa366c84d42c5808253a4028807300d210042c1828080eb400403a90b50526463c162822304425cd473d911704ba53a4c09813906460bcc2038fad23790b168008293231e0b141118e7a858b0b14149918f00ea42d480082212e6a445c12e93f9121e2862162c293231e01d485a9001048e09cc13d914704425cd488b981329d2014409c813306464f648c5840730464d6c830429385260b148c890010066464c03a90b5048e451c77488890fc6227422086a504e649dc9fd843b106248e42448e3f222e462409c84af2315110601982930c760d8620283fc852739ec16291910066464c03a90b52002451c97387e1100e087c98f911704ba35a498982fb002e0bb417990e105260cac122944d12d661a2162c075049242d203ac2c500ea46443da8015222e40041098221210617bc8c742c5a00201d48c88015222e1adc30040038d8a000c6c0944680eb400403a8e7b058a087c88b42c59ee60b148c780751cf6088c80042c5861617b432290010bce186c019919305b235b43f087e50fc6490c410889d0466451c3a797f108820d84343816f072501d67b98075058a00cc305c13907f90b162f690010072179c8a382d324da1f8492194fd1dd21914119824f058908de09c8236858b04e4b9a8237a4b2277a03ad0011ee600e42f686450bce445c166926d0fc2490ca7e82371dd201d43058013007e40047b98039222e0b3493687e1100e464c38b82c523124384084802900a23d322f6c32b0bda18c432b871723120bac96f46579ee618c48c985ed065612f48c492df06465462318c5ed065600cc367860b222e0b7caa597348c17400401986018442463a2f6d0e1065a451a2eac077106a56722e0d3b928de4c0a2b4c7a91e46132480641d783ae26d20fbcb7d03ee2f4229ace111fd514c64c58e4685ab14c429a8f9305aa384a29ac2d305ae38f2298cf67124a0b6471644f18df2300c36684f08a5f547c37986c909e914663338561274113fe85891ce882f02ec20b85fb0c622092277ced902e6442a276cc61062632e2273c7070e922f146d1449f8bce3d4a230c01300861dfa22cd0f5218247648f3915f0c16408222ac1c9038a29ba213c685084d113e34292bb27d50fce1f98f22879f33f46508c8126be))) (q (ReplayFast.packedGroup 6 0x4e4baa835f0ca2132497d9527128605cc0a140858b9601a400a8041049e039c12e826300a228ac9ec8133025a1fd4404808501323e447a492e3074e3aba04cc041049e039c02885cb00d2098c515880902664f6403b825d002a262c22c84c9096247848ef90bf2a4e4b8c77f4085a3c63e34258898b23b5016e0278069002a0104a76824f01ce016c8c18f8f1f220974131805100ee17847a48a2b026604b47a887f506fa4b8c7578eab04e210ec7c181430ea6281202dc04f00b6151c2e581390082093c073808504c6014451593d902662024298408580b653b426792fa80b7013c034813929da093c07380d9028605dc02d807709865d5203bc59910c9016e00a805b0082093c07380f301ee03e40fd835f21e628ac02886cd1681013e02094ed1d6601440398401009e0214a9380770132025a06cc2d30285026604c82210986479204cc4c32255025e4278f5a810b53b475987770c6901de8f582212259013e02094ed1d660144039840108cd010e001807500860f24b90804f04e61bba027c9eb0791010e0018075009e010c019902904e654a40fc9020809300cc50640439c6200b41278bd304ba3f1402180770092407c159837d259e1a640ce843b08c6116c811851d202d01de7e281e7002a409c7928ebd2b3a01dc3fd87bd0092407c1c880f90f66018c04b81731fe1012615989a706f9010e5e9825d1f8a079c8128e31002a409c792802d049e010c75e959d00ee1fec3e680850092407c06c809901ee37ac7e840998f7a1f3404c87b281b32f4c1c6838f201e405c96781ff1fa2279c32840999d7a018c0898d6b13ce07fc80b40499c620e4407c87b30092403c25883a50729021675e959d2486226c3fd87bd00ee079c2ed8d93087649e404c94ff0c3a036c03180d902d605d44f38457202e0e3c8cf91190f661cec07a80f9034e1492021cfc5002a409c81285db0086118c22d9023202e22e4921889b1406495a021c04301660e5442a81f92051013e016800300ea013c0758bd304ba093c04240eb9c3a088c7c74085801e005404486450bce2f4c04280eb1d26057493687e124861c3c119832d065639541798d4482bb0b4c73740eb802a022411191f301d60b4c8b140eb8bf2179c93692e30fc2294c92188b9242a0ea2044d3db23e102166b687e3113a0b6432292e314a61c3c972843b016613241ca404f800601d4019804f04e654a4b93800d010a0854264909a810b1324749404f8be62412025c3c90066029200bd37703e647c2007d0c50446393a006ce1d1e4a085479d4003802601d40258003009e003c0068bd3203600cc2f983ff07ea2834b93801725b609ecc34880d064e251a00bc3ff0be600cc1238c870d6a1aec3178017010a090c32c896b01120ba40f881268113005417b951901d61952042c5d70da61dba00bc2410d620ce43b7400d809e005c2fc80330e1e3c0c1be8085001a083442a808921de1b2c37940898876091c019801501121a94643400d809e005c0428015302600cc1238f0306fa1c3c0da8d8305021a94993921f1ae2022495a843b001a2152044c02d01123a4471894731d0902261d4808904463c948138ebd0bb605cc5c84089a04a51cc8f8408585f60e0c1c280851b123ab41909370802f013c17d801707060e14042825b1b110216063825b0c21005e00780850be60ffc0d59307262638ac6b480170c1a091c70c86b50d7607c43588126810b013cc09800f00261c3c207808505e622645e48994810b604c207815d010a02244ca415d85d201a414083293026103c1748515048e283417d801506165e140d4846b307e0d140ae81b502b200341d19327107e10d4345857f0f4212ac11e8c2e8353005413e840f0a2a13ec506830b2d061d6c09386bd040a1e844ca839902b604643c3415d88d660fc1a281a9036a05644ea815d040e07bc2eb898b0db507be2df83a1095215fc0e8400f809e00540078bd30e1e087c2dd85bd0bf24ad41058e2b002e0bcc12d824500d20a04bc2834502b21204a2581ef209d087e027800f17a61c3c933923b001a4ad4a9d82090b8a0df4122820d04b654ec1748e7d002a120403482810d7a1e8486b9075289627ec82788f3155108360068d592569003e106800f2f790836009804f041a17cc01986392fd618ec122827b0ede182419d896a841b17cc9a1404fae420f242f989eb2685000e0258075009e000c060c0330791000eb9083c9286a0304067800303bb62a488540cf9c8644c2060c5f30d6e0b92001c0a505d628342f180c11c3a393c7188645000639541e18c12818302941758a0d079200b406081f908064082060c74f0bc649b410f87e31eb642b444e8645000612f4c2d90d1225210eca8e80ce814b40a4749821f2265013e025801300ea005402780330182392c80d80a50e9e0772052c015009e00cc506820d014a0932106c01506162e041268091041a1df403489bb04fd083613e827b152a2fdc05d85fb0f321df20fcc4c91e4907762d19028818301d40198a0d0be600540fa860d27ea4c4ca1a82fb001a00641798e2b09d638643be896b12da1cc45138297035603040ee8f9281831d3c0608a29049a118c41e41dda05243f4864894b2e224732060c71b0e321d3c5c080c1183906ae8b38f670992457a027c01517a650d402782f32a76082c00c85bb1332) (q (ReplayFast.packedGroup 6 0x36641f094ed07a601d4019803b0d4a08cc0ba8f251f263e4414684b900da190c7c48f571f0505d60ba803b0d4a13448fa84d1099a0a3425d91ef0c8647847ab91cc8427005c01b94ed073a01d201bc233002e084c09c803729da01d4019803b09fe38e426298768467012400b4213806e005ca768075006600ec10991332eda46748854213806e005ca76807504e64fec01d8233059e38e41098b5c846700dc00b827327f600cc109909a806f005ca768075007600cc3528181204e40a494b8541106e227493b8ff0802f00dc09c8017041f3c9410f9020802f00ec01b8139002e3e4410f91e6802f005c0c08179889a000a0aec32326e1005e0ae8037027209cc00b8f8b02f2083c001417986ca0df200bc03b02ba013c01b90f7027209cc00b837d05a60a9cba440178302005c3f387bd02f2489c0b9814300ea083e1f28e3882f3569c3b0415d8076060481291f11f1e458c16981730012000a027c5e1009d00de001803704e60e6c0ae8010806f00ec0c0803700060e6cc35987504425db201bc2730302083c01d8d772f0a1a94001803722460e7c41d88370fd222740bc8233204e3f7c33586370b6a405c316886b1d661c7ca7493f9205259649b842339c723acc1598a1726e24fe20bcd025225e26a40bc420f80761a940c0820f006e000a107c00322460e7c41b889d041e49e48f89027044244c2107cfc5218a088485641d7ab3a3f120c0c20f1e123af4001818103ae3c02112c06907c1087e2638002841f000c2688eae83af131c757418180663c14529822102723b620a6c37702d2053467d8d25125d05361bb81691a4a597c0348ac7012a502405e8ce903b634041bb831f190e034c0c08147029a52644e08c7f2446063a0c0c069158e02540e2858f1a0505ee04a93ee82db01a4140816b82d605b40bd416b9a0633e40b5802b168905ae6808279158e05ac0c089ef180106060e187370f1a1f6a0b6c279158e025448f8ce2818f0be406381c082d7053c67c817b02da05ac7b3417b83be1e94107817b028e053463f87471b560e1c123826b0c7606020bdc279158e083c0e189ef180204440bd87d50fb222dc46592db1a0613ec680831d03ad083e1c38d0306ba0c9c600420d8e7226d2105c1bb063e34020b3c167061606ec0d041b98d064b4a0d0c63b0791059ebb8830b00c2087c4ef816703422bcc1548634834301a40dd81a119422aac64f8c97035a64ca0d0c06903765dc418581b92cbe07240d0965104160d341bf882d0f924bdc7364167aee20c2c06986a102ce26c4112416781a601a4bb8821f03760c2c1199603281a059c1068b0519422aac64f8c792f961b74715420da81a0c2c105820d1d8e06841a6855f26f5083627d84df02b608320b3d40d2ee20c2c10f806910ca08ccb0180d303763e040b38ec709f6139411e831f041d08f631d8b0519422aac64f93512f95059ebb8830b2c0601a41f09269053a059c26f841484671a8406997710616089646f848a843f06ec31d8606841f446cbb881cf11ba13ec015820b19fa5bcc1a78d04841b0c7c1e7420b863e32020d0c31f168d05f638281cb012a158c49b80e3044a06840d1941b103e05f20ddd771223600ec13e830b04e6082c6bb81bb253a3b541e4926914324fe2105c30b2236004c10785f105d506eebb8803b061635dc94e83c913be09320dcc31f159106b60e181c9165100ee35b820d007606ec34a848b035a5264c7c87b50cf209ec10581b90d7209244c285ad1b56485c15f8e1f1ac64582106c0151d65082e01d83d727e600420ddc01503761adc1e44207802651aa0ddc1bb0cf21ed401d827d002a1adc4c2824b04f600441549269304635cc1658e1e807700ec1549433077500eec1186b7130a1ed43398677002a00ec33c83530b021b1a102c01505690156a4c805484070e6c00141ff840609a20fdc707066107e629e92fe83e7134425c8f8883e346843d498be836b06d403a41ef8e9e127a0f4c3d92d55079e16184d11fc506d6399821520ee0ff409c8544835715a426590048353084c72641a780ea409c7f8902901ae3f0c49e419dacf656647c6417589a240a20a2c39b028a17942ef803323e10576a1a8eb2820f1b94a4f40f99ef23e8207bd6ed0d5503d6b438cd881cf38343a240db89f21aba06cc01505d5026621184a6810b25cc76b81070b9d01de8b1874f23e501ce8af874f23d1016e50a8314809f176c8134043a05247cc1118e92808344a411091dc8007000c12780e700ea010c027805b013209741318fc500a2172c020807308024f6481094ed1e4a3fc403b80851e1a40841b1902480ef01442e5804100e610049ec806929da409480785ff071a005403b81331456409c7e888090bb6191407b832d03d2550435f8579203d026603a80030086016ca76804f1e4a3acc09c9021013212c480f848929da0ee47594099809e04e481094ed1e4a026409c9021204a0f7c2fc86cf0de9026616f829e80b753b4027805b1d6604e4810805b1e4a0104a7685cb141a0df42fc86cf056602640fd86c12d21026608480858962407a02dcf25049e039c0348ff106fa0b2403b8fde809f53b412780e7009e01a402d808500ee0df2042c0d92305016ea76804f0272016c0429183265a53b409c97550132132478192fa813300e4a7680150b62179c93687e70f9a) (ReplayFast.packedGroup 6 0x9460348aaa848b01a4565424380d229e2120c06915ad08f60348ad4846f01a456e423380d22ada109c0691521082e0348a9a83e701a453541ef80d22b220eec069150106ee0348a5a835b01a454f41a980d22a5a0cec06914c106260348a6e82eb01a452e416d80d229c20b5c06914d905760348a62829b01a454e411380d22b8a087c06915c903f60348a7e81d701a455840d180d22ad2067c0691571032e0348a68818f01a453340ab80d22b82054c06915b1029e0348aba814b01a456d40a180d22aca04fce270066027c73481a91c79027eb9285348137050c4d6407780d202a403b409984920f0a04bc25d05f60a041908383070a2f2430880c6811f02d40d18d3e80f7072c0d6802b19390076680808f168a025c64f801d19f6142c692932e803b025c034801d180201ec0b3828080f7023c5a28097193e340403d89b119e21c14280964b1a0500760478b45012e327c0a68ce300d22b1c0ed8d01063600740878cf119f2144c2b785a8812f023c5a2816b1a02023c5a28cfb0a16025c04c8c011a061b944cf87ae8133340418e80979a06023c5a2816b1a021b940478b4519f6142c0e38d8d2c36267cae586ff180231fc76a8c56811f34040158cfb0a16025c0478cfb0232327a04bc08f0416327a047c09f00f701ec1858069064e2b1c64f8d010392368c4168827110e22840478b450c0633ec0b68d031a4a15ac372820d0f2631fcac88cf8811f01a456381c91b4620b4443802b19f624fc681407b80f62d14185806900562b1c67d81cb011e0c946808c572b96340a047c07b168a00ac67d830b193e4a4c41688871a0601a4563802b19f6072c49f8d0080f7300403d835d1a05020e3678279064a5a441f082ac80f730040888f6680ef00ec00a82810552009a036c06914e5016e009803f048e023a029c4ed062e0c7c62240438ade5102020c04100ea0b9c003863b142e46f400b40418086014c02d80330272025c03a92f9006612ec020405b80a6010c367806907c249a421d80071866016c7d3869113e601b415882db00ee009c1404077ab2208e4a4688e10ee21dec503937f04da277c068406da4be237c0198075002238e4166809680b708fc021405380861b3c03483e10026014c11f88c102425ab43678069000e04fc34881d905024f2c6f182b128da5232029d6ad026a0aa4029846908e6203c29c896080a70aa4029404380d20f8403a8061000e02ac0658139026a0aa483b802d0db2129431d89b109ca004402191ef00a70264c51804d0cf9010e003863b09a23e3c7c6871f1a7602646808a49159100b60f998da802f3e3c26891f2801b18ec003c05b000e005c021805300060e6c03d8a0d087638e41eb80cb13be04e43859076800f003402180030076001c7c884d123e9001e0018043141a091c02d828b0fc622743528637000e01b4847400784e6010c016800723de02948e685a305f6020c22f90f112d501b6001828b0fc622741cd803b0d4a1d3cbf884b90cda18fc32284d100da42fc6d2967a80b7010c0274053800e00cc01d800d014202c4001839b005a001c13e86a5141a013c14587e3113a014c8f791f5030e062431b91cd21e2016c1b08ede80b7001c05285a307a225aa029c00300b6014c847405b800600ec1094053800600ec0068a0d009e0a2c3f1889d07365cdc05080b1005a1a940f7874f0c7e12e433684d1033a3e22027c72100050036001800700660034390404b80060e6c1fe402d805a000a021c033000d00b600380330155001e003902522c600b41698f8e805b00b401d824d000e47c4862902500261a94001803d0516515c3f3843b088611243e6808323d641ac3d08f8f0b0205a40c381890086258440780f30225010e003803b23e2000c01690c50d4a409401e9457089247ac126843b0c8a127c03b8443010641ac3d085810312061c139804317a63ab40ae8d88805b001c81282470059010e0ee804b0e9e033a01cc05b06e1003e048832e800f09cc003802d001e186c01c80030736025c11b91828073003c003861b01d500de01f83d72f12185a007c003000e0e6c30d84d1001e088410b84c7006e3ad48494037a7f208dc2dd87652265003e001839b000e088c01c861b0076024402780370d4a003c5e9870f0c8a50d4169809b1c7207bc9578431008612ec7448d9b1b49013e1238007005b00340014007805a060430d80171c6200ec0278ff11e4a05cc001986b09a20fa4c5a821d205220ec7da83c90976001c80f805306f900b6016800307ae186c1cd95811ab6579a016cf25000600b4044c4c7204100b630d802d1c6200fc01b82471f8a191413d803b04e635dc13e86a5025e04e47ef817500ea5cdc390866b0876035c07e8465010606240c380a70dee25844b782a326de353c0444175880206ea016c0030c363c94030802d006e091c7e2864500761a941cd866b0876035c232808320d61e842bb852b011312ec80f40378076409c0018221007644c430d803b0b6200341cd861b006e09cc11b403780764f6a006c181002e09cc01d839b001a0f245e9808901d650d422686151c720b4c387400d801a05d4019803b030200dc109c4d11f2100de2268036801b05d400b827309a233dca1a800c82eb00cc1cd801704e600ec7499877006e5aaca1a8536806f283471c4017842609f400b803707ae))))) (q (q (q (ReplayFast.packedGroup 6 0x2fcc3148bf105562fcc1d7879b037a019c2849428837f2fc40df945f055506fe3cb877c836f023c07241b5800e30c2018c79d006106ce83c84c72e71069e0df80a082f7070c0bd41a186aa08320c9c551125501ee0e4807a831b001c64340478056011a0c5c27b0c75061e1dd807682b34b6c03b414780ee4db2092c35512b103b6092833e816716fc0f5409b8e2a06da017c033001a00bc1e782e918820ffc022c4b707a100be1e78007001a11441fc8c8729321634c3483ff09f60ca408f8d6f0066186c01b830b005601dc0178045048e02c49598075141a069c3be82311c7242440168dd5185e1e0c0c58398808b00341ff8045190e0fe40158077039e20145b786351ac102360da86c2806f0f5c003863b013602341018037188102361eb8007011a00ac059830b0326151c6ea862901da458a059c09b07ae0234003802b039e080c1eb830b07ce01d41128037040a4d6c1f2830d1c063b9204dc3d7000e18ec0ac813907ae001c04d814701da63dc8ab815b016505661eb808d0dee151c27d8007061600ac506815881db0f5c0468007061600ac0e780ed028d05663be81a10efa0f5c18580770c76375431298ac81670c2c27d8119120e02cc31d904a81db07f49ad819317b20eb42a394510a1e03b42ca8373110618941888575116e06f43b595c6828f023401581cf073205649ad8091039e017400381d3011a0c2c0158329138202d437b85fb141a0a7a04dc0070056026c0c38d310c52458a04dc08d000e0c2c0c3809b028e0ecc8b14147836607343be81cf25260464930882d104a13ec2a3854d0f92205c228818d279e01840a381591a5a029451e8879273e32243148393115e246c19983350d06198c14492d281370234003830b0366046427d84511ab6026a0d9cb0522c5061e315916281db335c3a180a6811b001c046843b064e0c8c31d82b3061600ac03b81cf22ae02c42b9947526b609343d38fe9190e09841f58dbb0bf201d45b9897907ca38e432e408d864e001c015863b06160234c7b8193148203b427d80b3067903b60159307040a356c4ef836f0f0251540c8408d864e001c0158c870c760c2c03b81cf01da06cc0ad8187011a18d42e48205040e34547838002840f087c7c7420592f24792076c327000e00ac31d82b3061601dc0e7816901f60d1405680ed18823a0427d899512f20e3c81282671f1d07ee1b581fa83d3104c290407780761ed403b8015079200540f3c03305d5074617388f306420dfa01dc7b500760eec03b801508f506866028c39055a17ac5fb403b810a07fc01d820703a252642898da6807700ec00a81a10f4e092464381e70cf61a84a4c83c711c1079e01d8c8703a309249df41bf892203aa060c0150056073c03b97088133005415483c8810b092c0ff82a903021ed401d865f010a007404c8a0d054a2fec1c183bb17ce1e7448a80c129ea01d4c818bf92f36413a060c19314162c0a04cc015018102160df80150182021404c81d0837f0214a8181ff0f6a53d403a802d037e079a042c2b70f6a07fc00a82050dee080c03a85130056021411d83c91b5e00443aa8b20810b07a415b81ff0b3e076c28987b504061bdc00a9077010a446a0f4c2b703fe167c0ed8015255906fe0df81e8810b01d40168085002207a61e781e887bf38e497c43bb802a0e1a15bc7b5002a01dc06082b70f6a01dc1dd42b780761ed400a97ef056e080c1c185ef00210e0e0ff84fb0076197c00e82a517fe17745fd41ff8f6a27d40ff42078076321a0ffc6f7070501de1548015004e068433d867500761e9c1ef82071abe07fc03b43df85520054013824900c20f7c895803b190e318c18a88e10b4a517c02943df83220aa40d083df0cf6048429743df802a0bac0d0801507be53b402043df85520e0e00a857c85275ac4be741a185260aa43da803b002a0682149c03b049609244468293002a0e0c06c857c852700ec6a3428f888a0a3a02ad22300a907a60f4829287b30feca4c43d1805a01d21e7c033079e53b41fe43cf800e1d321e1c63b23e50efe18e862712921dac83143b98d0a5c02166c3b9059a3f941648ff4859b0b4c166910e87731a7479543a984ca321a190c1c902d50826190826f041100c63438416805f00c401783f2867b01d44bc8f8f099a47aa04bc0070002321a034c069012d004e009833c83ff004c0ff403780d200da1d3c06908a90e9600984f0874301a47e041cd80d207321cac0691765055e03481568723004c24e438f80d21a9a1c6c06910810e0e034864a836f004c0db437f80d2170a1b8c0690da90d96034960686c7004c368418580d206121b0c0131b690d7e0098a1e868b01a476f41b1802606c21a1c01309b90cee0348a3081ab01a406a41bd80d206f219cc013161d0cc60348aa6865b01a4755432b8026410a18dc0692d890c5603485fc861301a4a3842ff80d2512a17ec01308710bee034871285f3004c98742f780d249a2173c06908ed0b960098808859f01a4a9a42cb80d255c2162c0130cd10b0e03488f0855f01a447642ad80d22a52155c06915110a960348a8a854701a4542429f80d22a3a014c01300510a760348aa4852f01a4550428d80d22962145c06914e90a060348a8284ff01a453d427d80d229da13cc06914f909ce0348ad284e301a4568426b80d22aba134c06915bd) (q (ReplayFast.packedGroup 6 0x62245d4826f194507aea4c818c800f001c0f540c3800e030a06dc00701b50ea600383a880d3001c034401d800e00721d3c007074d07de00381f6803f001c00f43b3800e0eca0e9c00703a50ffe003869a87f3001c591436f800e0dba1fac0070a7d0fce0038d3a87db001c4bc43eb800e23321f4c00716090f9e00385aa87cb001c8de43e1800e16321edc00723a90f2e0038c90878f001cb3e43c3800e26ca1ddc0071c150e8600387a6873b001c5864399800e323a1c7c00717390e0e0038b7c86ff001c60c4373800e32da1b2c0071a3d08de00382368467001c1194213800e084a0c4c00703110d860038b3486a7001c6114345800e313219fc00719a90cf60038cce866b001c63a4333800e32b2190c00719910c6e0038bc08227001c089410f800e043a07ec00701f90c360038c3885f3001c5dd42d1800e2bda15cc007170d0ade0038d308557001c63242a5800e2782147c00713c90a260038cc084f7001c5b64275800e2eb2138c007181d09b60038cd684cf001c6904241800e30aa05bc0bb016e566a0c2c57b0fa1058e0b189ff0571029612080cf014a12440c2425783e61244065401b803602b4a0c825680e701bc03582f914560d940394087886a3d1404384de80e701cc00942498ac610ca11dc31f1a2108363378002840f02e407241938a8e0d4c3478192840b017459941fd84de161a0f5d591190d06fe06382710e6e258a0ded7ef2cce09b20bec2f700560c6a0acc2a902b104f64d8807682770e1c003820303b2047c000813b255a0bdc18d826f0ee64a749fc85bb0b020a3a08ec39b002104562f1811c82071dc49bf40db831e321a056c0ad194e010c64a8caf0a0e1c1431580db18d6023c015801b196243b43c695f10341036e0218c95011e00ac00d80ad194e036c6548cb1195e18ac38285070f1a43b49d48dd70e4903bebfd863b2409036e0038cad00863254047802b003633845c683cb2f8256445ca4043811e32bc0568ca70a024fb46568627021632c4015801b0e0a43b41e58725116a22840d08c6b0e8e22cc9638042815b023c2899823015a040c38a808f03b6144cb468323001e3254657862b06161a241d7930b171a019c077801b19c227144e48cad0f2a64ccbe08ca5172a04540fa987b01b61fc43f787ed0ed61a0434188231176229c393906307da5dcc2f4811d8dc249fa08ac18f07b5040e056808f171a1444afc8ca5075e32bc9f68cad158a55a2077c08f0b260172056c0ad0242023c0ed84fb195e143464a810300c204f2056cc43195e02b404781210a26076c3838317020626dcc118c950c56023c015801b19c22e3465680ef0c765f04c999309172a32940fa818f1f3e10840d94103811e00ac00d8ce1171a4fb42888cad32663292056c08f171a01840339427192a0c2c9f68511195e32b465291450c4e0452047c007195e427c6568b8d1956189c87697ca810b093c0c64073810e28aa021c165171a56441a394391729003e3be80730556001c5f9808f075e55a442e8873010a2fc4007811d015a14045f680430906037e9c0848f0ee6613a021c0ad160201cc155800717e6023c1d7956910ba22840428bf117ee06845eb800f03b614045f6874702ca3654ac880730556001c5f9808f075e55a442d88a3010a2fc423a8b75074224040218be8811f02145f8800f0efa14043118bec810b432c007c0df00e60aac0038bf3015a2c040478bf10abe1704209879b017a11d404280030736003c23640df815a2c040478bf10abe001c5f980730d0a0aac0e180bd0f3656341d785c1023a2fa404a80df03020184081861b2a1e5cc421f8074811f04745fb86f72c1e145c8f4407397d601cc047830b17ce05f400381bd17da52644d881ea837b2f9c3be84d7061605f40038bf30c4a0aac31d89d700ce526446f8e8e82fb1df40038bf305562dd405d86872f4e229c45b80ad1602070c431970300c22fc4a138bed0c8e583c5fb408f80e62fac0478bed0a2a5d3c4eb408f815a2c04185877d031a034c04781db0a2e275c34889c0811f034c350870507ae001c5f982ab17e21db4282888310fe22144368871115230f44a4868102fa2fa49109251011e000c5f7841305264f842db417d800e2fcc1558bf10eda22143e388812582220c436850502f9055631380c880e72fac08e877d00e605542858bf082ab14442808bec80e70aac0568b01038604743be800717e605540648bf10a2e07fc8f391e517ee00cc03940c99ba257bc3b580c882ab001c3138bf2823b1df45f3800717e618945fb86f72c1e0f0a056c02b015904361ce8002815b06fc5f3810d02aa04740df8be7039e04340a58bf10556001c5f9879b0a8e0d840568b6302360d0c03085d8823b04340df855717cd04365f881bf17ce06f427d85150efa2fb43cb87050b3a220c45b810d061658d45fb410d97e206fc5f3877d0f2e13ec0de859d110622dc436851517da1c140e78077023a07f41028bf7021a58d2102cbe90efa001c00f988117e60604313987483fb14545f684fb0556001c5f981fd00c201bc035812f068602d414941fd839e5e541688bc70ae609d208ec0910efa13ec5f882ab090e073c09d811d02360d820dfcbf1055607f403381be83fb00dc1eb81cf09f65a3428141bf800e0aac5f881bd037e2fac5f9829301762dd4beb94a483d7) (ReplayFast.packedGroup 6 0x82091c24f031a008c09180010375048e01694850041008e011877c80c7018c10340238042071c016855f25d222144548023129a1d14091800e804700840e3802d0abe4ba4011843b0042142c44288a9005a189c61e89492f961a0c34086e50dbe1ba44c3898324fd008e010850b028a056c011800e82b75164010414580463ebc007402382d200842af8581038e00b49748885115209bc01187451701008e37b8022816f1c1c18b80b681f7190439b873b24fd02de3138dd280631454ba7402d805a0c32017c095068100b6010877d042600b4007826f070602ec000839d0f2e072c03b856529120cbc43f888501224b1c3e380e5049a084c1c180bb045e09540fb8219042a0c947ef402d8efa0084356877d0a160b72010c02d001e3ebc010402d836a0a7c01680210efa09bc5bd868701761d1445688a30f924b1ca17402d853e070c0008b0a804306d414f816502b601dc010800f039200b44578e910446409a016c29f036a056c010800f069220a445b879d031a03ec01684e9182e5f343be8c210c4e4142016c29f036a05940018077028a056c010800f01f60f5c0ea80650f3a38e41cf8833248600b42fd8181016e48f2016c1b5000603ec1eb8e391fe201dc14f815b0042003c018839b02ca0244016863504722f4c017835083ab246c7188185889a38e20b2c15b0042056c03080fb07ae06d44ba8977053e01dc007818d0f3a0d2448d891d2fa204b4037806b049e209460b80b501720d0c40b8a2b16160d8c172809501262f7c1a88c29181a5004a4c83c107ee03cc2ea836c81f7056c0da829f17fe05943148021001e063401b879d0392246c48e8393161628040488c170ed207d407d818f045e51dc5ef4021836a0a7c137832500422dea0b2cbff00ce0a7a0adc1b5053e056c72f816516f61a1c0c2800f03920d241c98825258e0e5a0c2c16516f6056c0da829f04b600860108bce82ff5f4c1bc416584de056c0a084fb036a0a7c00783490a521df20adc05b17fe06d43be8625079e44ba09ac05b1cbd048e137828a81ff0ef474340fb802a093207ac84309c503160888188811f0cfc03f8cd10f3633640478b372912159443f8881102e22840628c7726c61f4c39c8ec10efa1d641418964818b564419f8b9f019e01fc668808f29262cda047c15b01f60cfc03f83cd011e336466881cd11d222144548901173e031465c888110b2158407a809108a5031619f807f079a023c66c8cd1039a23a444288a901ea1e6cbea407f818a31dc19f80cf01ae32bc07f8b3700fe336207fc33f01ae03d466c8caf0ace056c2b881d5311647b206bc33f280632e434280cf00562cdc0e18cd90f1e02f42b7864928ca3282062c0d702ca1d1c2b7854308263364062834681af0cfc66c8caf02ca1d1c0679591173e1a1c05d890111464b1c12c822f068d0316067833f045e08e45cf92f310064b1c43088a32772240465c9403015902260448f2481673e3c26391e4811735447cf40878c4e3ae202dc01b041900f60e1941e805b01d41b68e3903ad006e1548139003610ec200840507ae04bc09a808b002600b404380d700ea03fc759402d807a006c0588517026a01ac097806f027210ec1fd8401080a0f5c1ec818d255a1dc43ba805b090a117c212818509b63aa402a82cd1ae200b423891a70442031201ec5170036100401e83d9031a00040a3403d88020aa400d847308da04bc09a808b002601ac0378515027210140438eb3016600f2045c0a3011503fe1ef82b3056a4dc46d6810081af101409c8eb3010e04d428a88c1096e25a41318586810f14541548139003610ec20083d7010e11b4239840307a1021e50b80751c72013a01ecd4f1ae24c8c37b8d9b05fa048a016c0ff30e60a6c195401b82720aa40168181080201d420283d7007a0634127801b226215044199243010d006e1fd803d031a5264154802d0802101427d806f025e01ac28b801b0bee225c75a401b815a08ec00d8b6f0685021eace83d5215900f61548401005a145c000858107b900b609c840100ea013c01e80d70f6a0fec1eb818d049e526401691311eb6091c856910b050e0b4c89387ad259641cc2958fa6805b0fec06b818d2932013c03e87b50802101403a83d703fe05fc69c92cb010e63dc2958d9b005907fe71c8319015905fe110805681af00fc097813500020cb204cc7b501ae17d404c81ff002a1cd206cc3471d61035e04c80d903fd02660068098809f083c02883fb009d01466ad804f879e3c94812824b0406186c008821f2042125402781391fbe184c75980510a2a02cc06b8833100e00fc028812f026a2604014804f1ae236b49918ff102fe040417682c9203e0a547e840d7a04e01d4c5a80d708ca353c97c44038a56353c96485cd2aa50ece928818c857f091431583b2848b103c6518245063e3412122c421081e328c122801d069220a445b82bf0f3a100c67f89b119ea414468242bf848a103c651801d061610846ed8ced001a10545d4840319fe00ac211832322c6194c15f4423881e100c67f802b209e458a210cd05082f189c00e4415810a103e00e840f082a0c2c1928c5b1a0a345c38386272c2e1c9c13788b31c0a2ea220ac40f180a341400e831d0c4e5eec00686f72285103e20189ef19fd100e682850b048a00746829609111620bc3cd81cb2876))) (q (ReplayFast.packedGroup 6 0x646658cbd1662189c37287050a021c9445a88a1034231c40148ed50dee47a2014c0551892063c4e38b98803319242a3802b0016144402b878f00322cbc59b87050a02124431386e50c3d006602b8737004202b40058511280600ac9c087750032145c32481db0f1e070c0a787db001e00a4661855510e2230c0c680d324a2262c22b88dd26ba194c9b1949e8053015c39b878f004202b40058511280600ac9c087750032070c0a787db001e1dcc31386e5005200e402c88c3034231bc76a8653031901660e184750f1e4b1c43896e327c212c420981e124a20d5446b8b968073008405680570f1e002c9c087750c4e1b9401487370a22500c01580190386053c3ed800f0ee21dcc01c887127c2104c1d940398dca189c45988c30e5602dc0d0830b188e596463740298e0a1404014932480331e3c07580a1019e067438285010052189c37293248017145c001839b0016015c00c8409079e101a00cc021015a000c1cd87b526ce01640d78411003200cc01c856f094614b4b934059a6ce000c39f8053a6a65d52005c7b5004202b4ac580570f1e0f5c00580d71996033c65c8b370e6e070c05e8559029e000ca33839b082611b404887db1c8a38e41d7804f0811002e01080ad001601642d387710ade1ed4029945d02560f14039842b08520d7c1c880af08e501660508059196501ce3da856f0b4e11a43b883a30671014e0058021015a014c02c81a900ae1b94313878f004202b418b87070e4e22f443086490c4615bc1d795690141014e3b38cb280170084056958b00ae002c596807300a6037cb714053988a1c1c029862700ae1e3c43a88b70dca1c9a039c00b00ae0084056958b165a15640a7925f091e4e3c43888c30a3646a40d0899118d9002e34280570e6e146c31387b5004202b4ac5878f00b20b0c0ce82af00e61934331866101da21d443b887b10e2212c439886710be206c46181fb0352517492f83af00161c0438185b911221ec43fb81030136104c32d847f2b0602fc11a94371ed60a5a04dc46d015e028c04d810706460bfa081c48f0ab21cdc28d839b27c65ab437281a10de2135414890fc80171a141da800b06d209f44c8829681db0084056958b033a015c39b86270f1e5b8c247925f03520c541b58707083a12bc20d40738e6e22b4454884b083e5b8c09381a880b3189c21388ad10c255a41d7862280af008405680a7005619249c085171672151c2b7877319b233340a78057198a144498596611976123c1d780bd032e451202bc021015a336431386490ade3334053802b1672070c28b87b527021e2c1eb850100ae32ec05e9933089e000c8f38065083249ca02bc021015a336428087050c4e19242b78ccd27021dd43c5802b167200a445980b70e5a3144185838880531244280886910e25ba429183af08261212010c0210876042a010c021024242ac28b8021011e016421d8057008e00ac00f80290886189c1198361012a060202cc1db2e1e01bc03582e513e6365202bc02126b2076c21d87b500ae5c3c00f806f00d6147c17280590319015e010851700ae01cc29593dc80e73b34c2740298242040c0ed851101e2052c039806f133a00a41af89f701d9015e010808f0876048401587b52156007c02b862704660d8413681c3012a15b43c686e526ea47d419a86f705be60fa010c07f024a076c28b802b0f6a00849c093dd0eea063400180d324a20e6cc10842f0a6601640e0836f0942046c94b81810026085422681de80431e54313818d040e07fc333856d0d56229445099152b220a5c0108c6c840f1e543138b39165e2cb438291450a021b94b4f41ff814e008465d412584da00ac1b0856d046602540e1808f0f1a1b940928007066907de28981db024213dca6c88390e1a15bc4af41df81323a420ebc3bd03d5075631a818c83a70e1427941bd822216820ddd3bf037906e617082b5001d06d6174800e82f739d4840881882cb05140198010828b285c175800e82471c14280827681cf12d445688cb278900b61ae88f50cce232c3ae402182f64cd48a2400f804200b400792db0dee039c186960f0a2e00341f291f281cf0084016800f0dee1df431380e72c1e47cca3d800c81cf000c1cd8021005a003c96d88c70dee077c3d2851731be0914006947917fa0042016c77d005a048c07381c9004205140b2830d06a60e74288960f0ad60d6c9f8837f0f2620b412087c902f61d9c1384165828a048c07381c9004205946138511128a30720b2c79901ce07243728284828b1c140168145061a0e742808faf2c95056e38285012c6905160738faf069214042944127891e497a091cfaf01ce07241bb80210efa00341f28da3005620a441687ed0f92048c03382e3045607d40c68127183a2c1c1ad9162824f063c09391628247074c3be80e703920074b0b828481cf039c09194830041039e3be821305460514073828a828b09bc091c00f0efa0ab4016838d2c1e003c10982ad0f1e0a12016c02b0041008e39c80233136645497592dd0e061c049694023902e1e6cc4d8739298664541db835525d644fc98686c503710086010877d0046003c016894c8047048c011800104de2ba2016c023004215740ad81450042008c016800f02ca06ec7d782ee82cb08c41e684be8247021401081230aba008c0adc2311622254c25f4145a196) (q (ReplayFast.packedGroup 6 0x558417a8cb901a601cc627807f1986024e27e811680ff4dbc07f809d091e07a2039c08f1996047c0188cc311b6155463b8997166d001602a8627000a142c03f815300e6220c44288b71152029c28586e50cce1f749d9407f8aba029a039c055015a01cc13586850a16189c2ba40738a1600240f581d7031a0ebc07593cb0142069c2a4898e800b015400480730c4e0f5c28597cf1ba25f2c44286810d061b9437486df115230f403f927f000a49cc001407f8716000a039c55b00aa189c9d0817900aa189c0e580730a160322039c055245e0184185807309f6050203dc30b086d01ce31397cb06161b740a2405d8396092202ac007067e58cc19e8233001201541b0805d04da15746b7812100c201bc03585d90685017619f82890e0a01541b08007067a08cc0e5800904da36340e7830b07865e5408f801b027d0156003833f2c660a3c152833d0466002402a800f00ba0a2403983c304da647c9a7833511de0c82039c2890466142cb048883116e056c136405d8012001c19e833f2c660154007855f0466142cb04887f10e2216c40b851500ba0c2c1e194e12c0638d4938803128ba497c19a824f05060dcc1d7848f245602f423c847d0ed20cdc017919e80bb002428a833f000e0cf4119850b039644ac19183452b9609b202ac55f0466142cb048883116e219c0e5831d02221bacb6c84d30e520a2424786ff309d006628592830c0500261f4800d000e002400c800f00e658cc18e8055067a27644ee8205193a017417380670c6632d403f81f530f61fc43f787ed0f9222ec453893700f61aaa03fc00701b60d448b1405580e600240e58019001e0c741f48055063a143cb04964d1105015602a801c80f70c7435783bf0ed61a0434181150e4d01ce00483e9001a001c03b8cd1067e023c6508ccb00ce01cc056854b000647c4226922e80e732841f480090032001c66881cb067e1e6c319806700e6073c00680b126b60eb48b14073811e332c19f879b13d22cdc57e807a803300241f48007003207440398cd1067e023c4f48ca1166e1e6c3198ccb15fa019c03dc88f245e37849d080b901261da4c4c854f092e0dd2039c0070032074400483e900e6327463c801d0192621c0b38b9280e7001cb19801903a200241f4806700e60cf459997c1173601ec1d7807f06461bf4639850d067a019c1f78845109a2124423881710d21fcc3e588bb114e24dc07280e12e021aac17a81a30ed6374c2718cbf24e2538414181f51d820cdc3dd822880ff0ebc003833d07d2312c28695bb016d01ee0038073003207440049633067a18cc65a97c129322e6a039c00900ce00344de850f075e58244418847023a582a02bc0bb15250066004805d03960fa400c8047061600dc00e8ca100ab31e40644047839e10dc16d8225072a14ec016d78d037100660e7800700ee0c8c493802511b90026003807704a2033c0048019006e073c21b82db044a0e5429d81b90d9e0ac4012cf210047277c0ea40198466001c06882510a1e0744af7888310fe220444288b72582228445480b717c606a413e86fd052e0674119879b0586029c18482fb004500260678251000e034411983e9001a003c18e8009019e003c18e8251001700dc897400983a20c42003c01900120184015800b00ce029c0ce856b019e1b9407880eb0c8e22f445a886f1096228409181a10142001c14b400b801609140158b290ad6094400480610032328401280ad0cce18f401680f1187a2e4c0078c99114e059c45b815a804b002c1f4800d048a00ac594856b00321e3c128807b0876009464d8737029e1f6c0018e39204900962b791ea8013002c0048ca1004a04340564025801200940158b36804b002c0048ca100fe332c66c83e9001a15640018e8f23d60e6c01280b28013002c1f4800d00321e5402a8225000600ac1cd800904a2091403d80471652015c02c80ad2806326c39b814f03e21f6c8058e391865016633385d080af002c0158b29048a00643ca83e9001a13ec154851319321b942b587050e4a22f4437884b0246326ca01805880130154001839b00160fa400680090552015c02cc0ad02fa630202bc00b00aa00242898003073608941f4800d00ae009628981db0056167c2b780111d2a36bc3078da7004a00e202bd1a7118212ca004c00b00aa000c02b802913620fa4006850d002a40d47cf8f112412134490586f70566458c0b9800880af002c11283e9001a59747cf84d12416230425d91f880ab002c1f4800d1d1d011e128807b194264cc64b4039b1560632014c0471ab607da010d2e321710066005801d00320434199401980320c84a0183730ade08cc005801d00ce09b40158361001a0fa4010851305120ec42b591c11b5e3a7a010c00b00320c842b783e9067e00ac1b0801d04da15ac28680ee803309b42a9851b0466002c00e8067067e0fa43c686e50a1a006414483bb29ae1c141084019801a144c74e920b044a402c769400b801608cc136801906421cdc015938106c21e2c3b98771067e070c0a787db001e00a4010828880530d8413687370a021554b1f8875078e21b476a81170689008601583610a2e09b419082330a224c2c1b9848f2d5a5b8c6ae887710e20d1440088c32fb606841c788d10669006601087670159002e01080ad00ae1e3c0058511280600ac9c085170ee6) (ReplayFast.packedGroup 6 0x9bc0078039063a2ed4c6f8bb70a0e1c141bc817f117a19fc43787c9036d0046005862b001209bc008828100be637c054405f8f2a141c4e3948303590046005800913de003c31583d7001a004201cc011001d009637b91f280230d748b1400b804a0f5c0068009001618ac8b18005063e0634008879906ce18ac015803906b2003c02f82fb0dfa56440ba81f30e0e1cdc03181990dca1c9c20d88b30d0a204c06383ab2955018e3838005063e1e641b38a012df6139c0fa88250ea21d3c0c781e30d0a06fa02fc31f0f320724142874f115d00e6002831f00561b8c036402587ae0034004818d0016004400287990c5600ac0e2803906b60c7c5008e6303ea20ac45483b9004a0bec0c78272804b0c7c3714011800a1e64315802b074e0c7c1c08a01105220b40fa88b70f92004417180250306099a012c005031e0f2c8b14011863e060c087400b800a1e6431580090056002c1d38067063e0e040878829116e060a005c18d00120f5c006800b00ce143400885130c564792008c005061600ac1eb8d8b1b9a388417d80cb047257a46959499018d002e030800907ae00340339427000a0634315802b063e002c6e68e2105fe0bec11c9591169e0a842538257226d002ea138829116e0de40c180a8801300440128005063e51440088025001607440c68005063e368c1eb800d00be002411b850d0a51002611c800503a20c7c6d1882d0f9201dca92800880bf001431596e722c500e63158062804b0094008862b07ae003401c912f00af458c0ec8139064e003c7728083008f420488140398072003c012800b002218ac023868d04de017c16880570311017e188819b03960a3434390072f3e05fc0ba81f531c6032a023c3d7002218ac0058039001e00348b188c502d60d740554039804a002c008862b00ee0f5c0068327190645047338067007213ec137916300be011c11b827901561a1c3a58355083a0a7447e820a80bf01b414681890e9e0dea023c1c706220f8c0874039864e009a012c02506160f5c00683c880633624713402587ae08941858011001a0c7400780250072160c018403987ae0034008830b063a003c0128225025e00c40a294f104de3e5c0b24031861600b60168144804b23f4137805e80170004008862b07ae0034012800a80230044023803109f60f5c01b8ec7032100c600880310c5200e2018c0470062004427d83d703220484031806504723dac27a8839227a1e0438881ba80cb14248da406387ae01560069162808f09bc018c011031a000401880398a120ada018c50905962ef41348b690d0e070ca32878f1a6900461eb800d0072011c314805500c601940238629002237840e385970ed219fc34386a910fe22140ee88710f8e019c018893705260ebc5d780b5091a238c20988b117710046023862907ae0034165826900ce070c07287c5108e0fc41f7839b075e0042032d163008e018c0b8855f059609a4c9087531a69018e0b68af9310e2da202ac039012d011e15b831b022602ec03381cb01ca1f1c44283fe807300e415b826f000a04647d783132de60094155827b0dfa0d341cc403987ae0154127800d0072011c185826f1d6600141898faf06320094314807703ea018c631826916d20a640338c8b236a627407b8dc5105220b43b487ed0f9251dc11492e30011018e0fa80050c520f5c00695ef2de6220c44287ed0f8e22a4011977300c6053414c833080c7019c004822925c6394201cc3d700aa003412e8607007101561378005039a07241344039801a09bc12e826104be18a400280390f3a0e0408c8393115e322c8b18829105a09a4340834f0696211c3f687c900ce0fc41168009089a4f4a023c629008e09bc00240478f3a0e0408c88e5105209a468e87ed00ce3bc49df402586160b6c0028319001e010c185802b018201ec012804680870c2c0e7807b00364ce40d8403180ce5292004c06701c1001e3c786670ada039a002c007000a034400481c3040900260038005040a001c0028cd12c66015431380d1001200c427d9345008632d48a288a7115a22dc4309569075e5174b308c630dfe01943934043800e0014668803100fe4d12018c005000e0154668862713b2034400483d7006232fc382808f08ea01e44a48c3d0e8a0bd43408683173601cc45e886f0f92212c0318555198e4f2c0218665012a13840718493034603d2039c007000a01546688031197e1c14b19862700e501e638296330c4e01e2047c7052c66189c65a914500f3229c45b80738e4a01963728cd2806300140038cd101a2015400485150062229c45688b710c202dc625974f28ba2f7465a4031801200140038cd100aa45140eb8cb4800b01543cd8009000a023c4f489ed019e07346658549260621fca1d885b10e22e7c03986210c3a024c08f80311986236c24884fd18ee067c1d780651972034c92789970826148c59b40658922152498188850f8e018c454887f10e2216c3cd92f7297217042e997d500ca01e407d85550a4a05446e74031819e1454018945d17ba32e2049c055001200140e6879b019e023c6658549260650ec5cf80730c3a188444288a910fe216c441886d13da27a4627836b0126330c090851500fe32e434295690ba60ebc27b97d501f6149a03fc1d7001101ce067808f199615249818885115221fc438888310da)))) (q (q (ReplayFast.packedGroup 6 0x16ba029c32703cd01360388e38807f38e4017821713a2131c237402f9c72287426395da805b3ccc7aa402382865ce200fc01f006600b4030802f026a006c01f806b025a008c03e80010686063413180530005008e01783d70876008c018ce390005008e058802f005a018409a8a2d002604cc00f8033003602441598057000a06340268263004625a44f1908b006219240e883e7105a1f24070823c80af00bc137802d00c204d419294e9009b007c0198043ae920b4c8c1401f941a007c058802f005a018409a8a2d002604cc123801b0122003c1938129169e0ba40028a2b0046042405a83cf008603743c587990f3a1e7c9c082b68087010c76884630291010e17d8f66803f00bc0168061026a28b400980f3025a01ac00a803f00fa007c0b480010686244c0c68a0d04c61d848c1403ba11246b2018c06308be1f5a017c061005e002400e8031064a00ec01ec62703de3164000826f07d600f4003403b801a015a018c02f001a00c2017d54d009a277c016818d06de1e043ba869f0d420034004861313be0244ae08139003a00340028061164a246c19d9754805b0884016802f22c60b1c007803b008306340048166807700b4017830b00630694013402f805a0884185802f000a010c18f8faf0626091c03e91630372028c0098b4f053633bc61f402f805e000403e402f83b2006c185803f01460b1409f402d861600b2012c26f004900b60168033002e00141758fae805b007c10180330081008e2c482a6803309bc00340178036160c0164007831a006400b8023000e158418d81dd0cce072c07c86dd00022be4129800f064e0baa003c023002e00640c6831b03ba2ef40158af9000e0d7400840239786006600b802f0046189c018851900761e54030818d00022bec89c876b04b62e2c18b80188063005c0c6800100d9008e01180310012090a018c02304f251ec0c64023807606340338031004600bc3138017007601840c6802b15f62bbc33385170d564a3c4538aeb116e1c1c18b89ef20c6003a018c017005e00ec033818d00621e9402c800713de003c0c687a50076019c1ae8059a7022ea2018c017005e016402e800f02d22efc018800680bb063401d8061002e096c5c28707005e0c9c5df866710ae0c0a02cc169005e005c0c6830b063a0c5c0078387177e2e1400388fd00bd00be01d818d01fa019c00e802f28f60be2017c01701fa063400082d1007601843cb81cb0ac600bc2cd81a31106205412d82b90e0e0c5c17880188077063401d801700b203f417c879700ba000416840598076189c00b818d0002019413c8af500b22efa032c18d0002005c032806d851a071c2b192e9110a22a435586670501019600b818d00021c8c28c8afa80770194007806d005600ec0de82d08077019400b803b001e01b437386670dee47d2036c18d0f4a00249c0824480cb27bc0c6406388c6101a02fcb8f06aa2bd202dcf2d1e8608547114031977e0d7457a4017831a005c4888030807306cc7b34031831a005c193800f064a00c401c8195174100e6066908103f100c601c818d002e0c9c0078009064a000409c80310e1e2e840239081032a016c5e5947b02bd00c600b818d064e0c94018405b882e2e9a01cc18d002e0c9c1928203006600c60078ba1032a05ea00bc03103ce005a018c0170066285c0074017831a076400b80390062016ca7493011b11016e007803100be0634013805b1c4d017e18e830f171100c6018800f00122e0c5d3801d17520c3c37b8086806306340ec801b265600c201cc017031a00044f780090072018c785802d00be1b7429d402d83b24ab407480270026486c016405f89f6006c02f8b83174e2e94121801d043605bc18b815480c700e4713405f85a20a3457a859115f100e60c681d9002e53a49958d88802f06340ec8187002e047c01288fd255a1dcc182830705360f24014d3f90b8a268412680a30026277a012c25b004a4fe49b88144804b076470a402380022bd200bc01717562ebc13a862704fe142cbe586e51761005e0c687a500124e045d1401193de003a005d7c919f90026008800901e2002400880230016637c00b400b8022002c004802b31be1862011c00907ae0044014800b005627bc0c68005002e5b7411c824d002a04f200bc00907ae004428989b1002a00e2008c011000a0634005800900560f5c00b801500be5b7430c8239169e09340128023007e2b3c4d740258022005c004802b0016017c30c8015031a0014b6e8239049a02441eb8b4f05425644254802506160034052806712360fd474b405f87ae00343878011002e00541eb8139007300347b38143004606ca00bc011000a0634005800900560f5c00680172dba186437e959104723dac012803906b634a46338d2f062661f201ccb5f162661f45b2402587ae0afc1ad83da802f0044002818d0016002401583d7001a458c00b8da71e15005e1eb8629057e0f6c08993f1105a1f24171949906c90046004802b07ae004415f89ef01861682008c00913de1bdc1eb800d002e000a005c00900560f5c006862b001600444f7800f063a1bac28686f72416450c09c8ea51f26019c06240118012002c008826f31be00ac1eb89ef001e0c74315800d00721b9c012403995f62d84343817e80231e54005862b00120f5c006801100ce070cc9997c113de) (q (ReplayFast.packedGroup 5 0x3c0108039005200b40078069049a008c01080350062272c174800f04060c2c0008323026200ac002818d0752488c1318995147e00ec6cd8081087900ee27d8c85032652a2018c02d001e01a41268023059e00c419181e48053080c016800f004200ec01c80031d961bb426380288077000c620803b005a003c01182cf041200f419197e2807b080c016800f007600d401182cf0012091c010800306464c1c2068e6a8077080c016800f049a01a4004803b000638ec49d81851d9500c6018800e805b00847d64023804206e40168023007700cc018402d887600b41eb8023056638e41018ecb00060c8c519403980660ba2018c02105d1008e00780210072008c007402d805a10ec1598009006100e60198ba0805f00840dc402d801e0034011c0211eaa088c01080031cde0b4c15d8e168043080c01080230092003a010c02300660ff4016830b004600cc010800d07c2145c1938323026e1454707802f04ca24cc36b83a10f1100be0468074805b079c011c02f004600841379551005900d600184c0805b00bc0164029800600a2017c0210006008c16f802f220e04247f495912a3100be001802305e62f4a011c00307910086010818d020a008c0078003005e00cc84083011ece1344492402f804206340828023005b010c007402980b6088c24c402380420c9c0c640218042000c0a2818d0dba4cac0ec8d89013d0086001825b0319007e01494e880070f3c0118021041a0aa4001818d003e18d475a4021800600840028319004b010400740218006063401180050406007c03083d7003604d43da822106320f3c017824f004216ba011c015003e093401280090566000c0c6801f04060f4c09c801504ba00b417480331d0200fc97793851e6e008c75d803b0fce1d843db97f2805b009410182df0c1500968ca800e800701840ec8003056600b40128139064a062c004801d006a020c01e8ee4806b0094101860a804b00b41128003056600d430d821704423d6c16c82c1004a00e432790708073000c1598025005a08940fe8f1b264500d60168003006a3d6c1698054806b214c001402d800600b40308853026900b600d81d900060c941c28035005a0c9400182b30406182c0198f5522c611740ca82d3011500b610181d900060c941c2803500d6006c0378159003e186c10b845d049a00e416982bb1e7e00b425681ed1e7900d61598d5f29d24c8c13193710069000e0268002804309748d680211ddd00a619381d9255a1dcca07829b0ee2596408f81590052015a026c00f064e00240268e390876014c02bc0170275014e0b09322809b003c19381590406007c0048053009a) (ReplayFast.packedGroup 4 0x8400e800f000a00a4b288b1306b63432014c58b0009008e001800b1fbd007618c80048017002400e80010026002c00280290041007600e83251222000c011813900160acc5d0819503f1008e00582b300460df40168bd2805f000c5014023804600dc009800b061600ac159800508a213ec1f6916300530d6412240238016080c225801d8026002c159904f0041004e009801d003600a42ab40138006007402780231222000c00e8013003606aa009c023049a007448785cb00160acc00d812d002600bc2fc83a51806564c8a7837080470074014801d025a04cc0c681570026002c126825f04720404772800500460082017ca0d00150076005802f003a08fc0018e41008e0b540b1821d05ae3c7200ec0031c823b9410082bd003900be00582b3005e0acc19482f30dee2e82017c02d12222e82016c10504c609940e9402386960d5c1fc400b801e008c09c832700150076709821d1e39002e5e98003005e003c0048023064613ec18581f5001600ac1f6902480170074002802d03a204641f6800b07cd00b600e80f1048a00b4010835b10520d240ae402f97a6003c19192230406102a016c003003a20543f682270c4e5a5c62c40298006013a011c2030006022403a40219fe2000e04c802f005a008c00780210072000c5e94023805a))) (q (ReplayFast.packedGroup 3 0x1b3c03b824d0006076495687712656270c12d80d8800b004c004800b028a00cc0038005004a00847ad801d07e60fb427d926105b605dc1f540078016004c008802b010a00140a280330012001c1228021003a0d6c1f5400b802a002c0068013802e01240094017802e004c0198203003d005e00980330095004e0098023002e006a011c01b0032004c0ec932b2f2a008c71340138f6a004a00fc0450369006e3da801a801f093c00f800e80630acc37b400380060142003c00702ce003a016c24f01a900a61278d0a8047093c6c4402180063f9a00ec0031fb5006e00580210036008c21b801c8043002c16d8023003b) (q (ReplayFast.packedGroup 1 0x1400c802700020764956840f0ee6000c123800d05ee53c4097800f060e00a40168011028e1602008c077005d00360ec80132e11000e00981450372) (ReplayFast.packedGroup 0 0x5800100620512000c00b0372051400380130012)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok38249 : (runProg 6 (evenMask 217) (s38249,get4 s38249 0) p38249).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H1_R1_H4_R1_H1_R1_H1_R1_H3_R1.H3 := by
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
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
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
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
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
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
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
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z512 := (m.sepC 10 (by decide))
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
  have Z565 := (m.sepC 11 (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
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
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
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
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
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
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
  have Z739 := (m.upC 14 0 [6, 46] (by decide))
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
  have Z754 := (m.upC 14 1 [6, 30] (by decide))
  have Z757 := (m.lowC 14 1 [15, 12, 10, 6, 30, 46] (by decide))
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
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
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z923 := (m.upC 18 0 [19, 22, 2] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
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
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z993 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1045 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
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
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1257 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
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
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1318 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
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
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1492 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1522 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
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
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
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
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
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
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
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
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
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
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1958 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2090 := (m.upC 40 0 [41, 44, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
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
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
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
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2317 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2331 := (m.upC 44 1 [45, 60, 12] (by decide))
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
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2389 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2399 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2400 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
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
  have Z2496 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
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
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2546 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2549 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2550 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2569 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2572 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2608 := (m.upC 50 0 [48, 58, 34] (by decide))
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
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2705 := (m.upC 52 0 [53, 48, 60] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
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
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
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
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58, 48] (by decide))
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
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2976 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2979 := (m.upC 57 0 [59, 49, 41] (by decide))
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2982 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2983 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2984 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3014 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3023 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3036 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3037 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3061 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3062 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3063 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3068 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3074 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3083 := (m.upC 59 0 [57, 63, 43] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3126 := (m.upC 60 0 [61, 62, 52] (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3136 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3140 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3162 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3163 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3164 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3165 := (m.upC 60 1 [62, 52, 28] (by decide))
  have Z3166 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3175 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3186 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3244 := (m.upC 62 0 [54, 46] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [63, 60] (by decide))
  have Z3249 := (m.upC 62 1 [63, 58] (by decide))
  have Z3250 := (m.upC 62 1 [63, 54] (by decide))
  have Z3252 := (m.upC 62 1 [63, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
  have Z3255 := (m.upC 62 1 [60, 46] (by decide))
  have Z3256 := (m.upC 62 1 [60, 30] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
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
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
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
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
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
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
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
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3927 := (m.poolC true [28] [16, 32] 1 0 (by decide))
  have Z3930 := (m.poolC true [31] [16, 32] 0 1 (by decide))
  have Z3970 := (m.poolC true [61] [16, 32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3994 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4005 := (m.poolC true [7, 31] [16] 0 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4042 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4048 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4150 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4174 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4330 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4334 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4340 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [22, 44] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [22, 44] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4360 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4368 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4370 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4372 := (m.poolC true [25, 26] [32] 0 1 (by decide))
  have Z4374 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4388 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [25, 44] [32] 0 1 (by decide))
  have Z4405 := (m.poolC true [25, 47] [16] 0 0 (by decide))
  have Z4407 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4409 := (m.poolC true [25, 55] [16] 0 0 (by decide))
  have Z4410 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4411 := (m.poolC true [25, 55] [32] 0 0 (by decide))
  have Z4414 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4416 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4417 := (m.poolC true [25, 61] [16] 0 0 (by decide))
  have Z4418 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4419 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4420 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4428 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4434 := (m.poolC true [26, 37] [16] 1 0 (by decide))
  have Z4436 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [26, 44] [16] 1 0 (by decide))
  have Z4452 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4462 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4466 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4474 := (m.poolC true [28, 35] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4478 := (m.poolC true [28, 37] [16] 1 0 (by decide))
  have Z4484 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [28, 44] [16] 1 0 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4508 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4517 := (m.poolC true [31, 37] [16] 0 0 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 44] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [31, 44] [32] 0 1 (by decide))
  have Z4537 := (m.poolC true [31, 47] [16] 0 0 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4539 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4540 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4541 := (m.poolC true [31, 55] [16] 0 0 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4543 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4545 := (m.poolC true [31, 59] [16] 0 0 (by decide))
  have Z4546 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4547 := (m.poolC true [31, 59] [32] 0 0 (by decide))
  have Z4548 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4552 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4554 := (m.poolC true [35, 37] [16] 1 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 44] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4576 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4588 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4590 := (m.poolC true [37, 38] [16] 1 0 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [37, 44] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4610 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4612 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4614 := (m.poolC true [37, 59] [16] 1 0 (by decide))
  have Z4616 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4620 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4638 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4642 := (m.poolC true [38, 59] [16] 1 0 (by decide))
  have Z4644 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4646 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4690 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [44, 47] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4703 := (m.poolC true [44, 59] [32] 0 0 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [44, 61] [16] 1 0 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4728 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4753 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 44] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 44, 59] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [22, 31, 44] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [22, 44, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 44] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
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
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [30] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 29] [30] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 36] [30] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 39] [30] 1 0 (by decide))
  have Z6003 := (m.poolC false [3, 39] [46] 0 0 (by decide))
  have Z6006 := (m.poolC false [3, 40] [30] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 45] [30] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 36] [30] 1 0 (by decide))
  have Z6075 := (m.poolC false [5, 39] [46] 0 0 (by decide))
  have Z6076 := (m.poolC false [5, 39] [46] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 40] [30] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 53] [30] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 29] [30] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 36] [30] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 39] [30] 1 0 (by decide))
  have Z6143 := (m.poolC false [9, 39] [46] 0 0 (by decide))
  have Z6144 := (m.poolC false [9, 39] [46] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 53] [30] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6190 := (m.poolC false [17, 29] [30] 1 0 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6198 := (m.poolC false [17, 34] [30] 1 0 (by decide))
  have Z6202 := (m.poolC false [17, 36] [30] 1 0 (by decide))
  have Z6205 := (m.poolC false [17, 39] [30] 0 0 (by decide))
  have Z6206 := (m.poolC false [17, 39] [30] 1 0 (by decide))
  have Z6207 := (m.poolC false [17, 39] [46] 0 0 (by decide))
  have Z6210 := (m.poolC false [17, 40] [30] 1 0 (by decide))
  have Z6218 := (m.poolC false [17, 45] [30] 1 0 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6266 := (m.poolC false [18, 39] [30] 1 0 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6322 := (m.poolC false [20, 39] [30] 1 0 (by decide))
  have Z6323 := (m.poolC false [20, 39] [46] 0 0 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6346 := (m.poolC false [20, 57] [30] 1 0 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6422 := (m.poolC false [24, 39] [30] 1 0 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6466 := (m.poolC false [27, 39] [30] 1 0 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6506 := (m.poolC false [29, 39] [30] 1 0 (by decide))
  have Z6507 := (m.poolC false [29, 39] [46] 0 0 (by decide))
  have Z6522 := (m.poolC false [29, 51] [30] 1 0 (by decide))
  have Z6530 := (m.poolC false [29, 57] [30] 1 0 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6542 := (m.poolC false [33, 39] [30] 1 0 (by decide))
  have Z6543 := (m.poolC false [33, 39] [46] 0 0 (by decide))
  have Z6544 := (m.poolC false [33, 39] [46] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 40] [30] 1 0 (by decide))
  have Z6554 := (m.poolC false [33, 45] [30] 1 0 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6575 := (m.poolC false [34, 39] [46] 0 0 (by decide))
  have Z6590 := (m.poolC false [34, 51] [30] 1 0 (by decide))
  have Z6603 := (m.poolC false [36, 39] [46] 0 0 (by decide))
  have Z6604 := (m.poolC false [36, 39] [46] 0 1 (by decide))
  have Z6618 := (m.poolC false [36, 51] [30] 1 0 (by decide))
  have Z6622 := (m.poolC false [36, 53] [30] 1 0 (by decide))
  have Z6630 := (m.poolC false [39, 40] [30] 1 0 (by decide))
  have Z6631 := (m.poolC false [39, 40] [46] 0 0 (by decide))
  have Z6632 := (m.poolC false [39, 40] [46] 0 1 (by decide))
  have Z6634 := (m.poolC false [39, 43] [30] 1 0 (by decide))
  have Z6635 := (m.poolC false [39, 43] [46] 0 0 (by decide))
  have Z6639 := (m.poolC false [39, 45] [46] 0 0 (by decide))
  have Z6640 := (m.poolC false [39, 45] [46] 0 1 (by decide))
  have Z6642 := (m.poolC false [39, 51] [30] 1 0 (by decide))
  have Z6643 := (m.poolC false [39, 51] [46] 0 0 (by decide))
  have Z6646 := (m.poolC false [39, 53] [30] 1 0 (by decide))
  have Z6647 := (m.poolC false [39, 53] [46] 0 0 (by decide))
  have Z6648 := (m.poolC false [39, 53] [46] 0 1 (by decide))
  have Z6650 := (m.poolC false [39, 57] [30] 1 0 (by decide))
  have Z6651 := (m.poolC false [39, 57] [46] 0 0 (by decide))
  have Z6652 := (m.poolC false [39, 57] [46] 0 1 (by decide))
  have Z6702 := (m.poolC false [51, 53] [30] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 18, 45] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 24, 45] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 27, 40] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 29, 36] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 39, 40] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 40, 45] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 43, 45] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 39, 40] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 40, 45] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 45, 57] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 18, 45] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 24, 43] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 39, 40] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 40, 43] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [17, 18, 45] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [17, 24, 43] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [17, 24, 45] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [17, 27, 40] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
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
  have Z7250 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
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
  have Z7280 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [18, 20, 24] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [18, 20, 39] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [18, 20, 40] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [18, 20, 45] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [18, 20, 57] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [18, 24, 27] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [18, 24, 36] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [18, 24, 39] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [18, 24, 45] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [18, 29, 36] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [18, 29, 43] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [18, 36, 40] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [18, 36, 53] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [18, 39, 45] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [18, 45, 51] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [18, 45, 53] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [18, 45, 57] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [20, 29, 36] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [20, 36, 57] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [20, 39, 40] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [20, 39, 43] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [20, 39, 45] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [20, 39, 57] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [20, 43, 45] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [20, 45, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [24, 27, 43] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [24, 27, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [24, 29, 45] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [24, 33, 39] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [24, 33, 43] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [24, 34, 51] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [24, 36, 39] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [24, 36, 43] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [24, 36, 51] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [24, 39, 40] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [24, 39, 43] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [24, 39, 45] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [24, 39, 51] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [24, 39, 53] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [24, 40, 45] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [24, 43, 45] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [24, 43, 57] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [24, 45, 51] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [27, 39, 40] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [27, 40, 43] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [27, 40, 51] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 40] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [29, 36, 39] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 36, 51] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [29, 39, 40] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [29, 40, 43] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 40, 51] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [29, 40, 57] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 39, 40] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 40, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 39, 40] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [36, 39, 40] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 39, 45] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 39, 53] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 39, 57] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [36, 43, 53] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 45, 53] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 45, 57] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [39, 40, 43] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [39, 40, 45] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [39, 40, 51] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [39, 40, 53] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [39, 40, 57] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [39, 45, 57] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [40, 43, 45] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [40, 43, 51] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [40, 43, 57] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [40, 45, 51] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [40, 45, 53] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 57] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 53, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h20 h40 h42 h74 h76 h82 h84 h86 h88 h94 h104 h106 h124 h126
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u40 := negOk (f:=f) (i:=40) (fun eq => h40 ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mp eq))
  have u42 := posOk (f:=f) (i:=42) ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mpr h42)
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u15 := Z724
  have u79 := Z725
  have u22 := (R u86 Z1076 86)
  have u24 := (R u88 Z1182 88)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s38249 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3540,(R (R (R Z7250 u40 40) u82 82) u104 104),(R u1 Z4 1)⟩,⟨Z960,(R Z4586 u126 126),Z7839,Z960⟩,⟨Z1859,Z5548,Z1859,Z1859⟩,⟨(R u49 Z2598 49),(R (R Z6652 u40 40) u104 104),(R u49 Z2598 49),(R u49 Z2598 49)⟩⟩,⟨⟨(R u65 Z226 65),Z3759,(R Z7352 u94 94),(R u65 Z226 65)⟩,⟨(R u88 (R Z1233 u84 84) 88),(R Z4811 u124 124),(R u88 (R Z1233 u84 84) 88),(R u88 (R Z1233 u84 84) 88)⟩,⟨Z2015,(R Z5670 u124 124),Z2015,Z2015⟩,⟨(R u63 Z2808 63),Z6847,(R u63 Z2808 63),(R u63 Z2808 63)⟩⟩,⟨⟨(R u65 Z446 65),Z4038,Z7623,(R u65 Z446 65)⟩,⟨Z1388,Z5104,Z1388,Z1388⟩,⟨(R u42 Z2245 42),(R Z5786 u124 124),(R u42 Z2245 42),(R u42 Z2245 42)⟩,⟨(R u63 Z3019 63),(R (R Z7017 u40 40) u104 104),(R u63 Z3019 63),(R u63 Z3019 63)⟩⟩,⟨⟨Z695,(R Z4416 u124 124),(R (R Z7741 u40 40) u104 104),Z695⟩,⟨(R Z1631 u24 24),(R Z5430 u126 126),(R Z1631 u24 24),(R Z1631 u24 24)⟩,⟨(R (R Z2400 u106 106) u126 126),(R Z6162 u74 74),(R (R Z2400 u106 106) u126 126),(R (R Z2400 u106 106) u126 126)⟩,⟨(R u127 Z3257 127),(R (R (R Z7138 u40 40) u74 74) u104 104),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3602,(R (R (R Z7273 u40 40) u82 82) u104 104),(R u65 Z29 65)⟩,⟨(R u20 Z985 20),Z4638,(R u20 Z985 20),(R u20 Z985 20)⟩,⟨Z1896,Z5573,Z1896,Z1896⟩,⟨(R u20 Z2660 20),(R Z6744 u74 74),(R u20 Z2660 20),(R u20 Z2660 20)⟩⟩,⟨⟨(R u86 Z281 86),Z3823,Z7390,(R u86 Z281 86)⟩,⟨Z1268,Z4838,Z1268,Z1268⟩,⟨(R Z2130 u106 106),(R Z5715 u124 124),(R Z2130 u106 106),(R Z2130 u106 106)⟩,⟨(R u127 Z2852 127),Z6880,(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨(R u79 (R u76 Z545 76) 79),Z4154,Z7650,(R u79 (R u76 Z545 76) 79)⟩,⟨Z1421,Z5134,Z1421,Z1421⟩,⟨Z2316,(R Z5836 u126 126),Z2316,Z2316⟩,⟨Z3087,(R (R (R Z7042 u74 74) u82 82) u94 94),Z3087,Z3087⟩⟩,⟨⟨(R u15 Z732 15),(R Z4462 u124 124),Z7760,(R u15 Z732 15)⟩,⟨Z1750,(R Z5463 u126 126),Z1750,Z1750⟩,⟨Z2493,(R Z6230 u82 82),Z2493,Z2493⟩,⟨(R u127 Z3298 127),(R Z7166 u74 74),(R u127 Z3298 127),(R u127 Z3298 127)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3645,(R Z7290 u82 82),(R u65 Z65 65)⟩,⟨(R u86 Z1058 86),(R Z4706 u126 126),(R u86 Z1058 86),(R u86 Z1058 86)⟩,⟨Z1931,Z5598,Z1931,Z1931⟩,⟨(R u49 Z2705 49),(R Z6768 u94 94),(R u49 Z2705 49),(R u49 Z2705 49)⟩⟩,⟨⟨(R u15 Z320 15),Z3866,(R (R Z7469 u40 40) u104 104),(R u15 Z320 15)⟩,⟨Z1296,Z4862,Z1296,Z1296⟩,⟨(R u42 Z2148 42),Z5740,(R u42 Z2148 42),(R u42 Z2148 42)⟩,⟨(R u49 Z2914 49),(R Z6914 u82 82),(R u49 Z2914 49),(R u49 Z2914 49)⟩⟩,⟨⟨(R u76 (R Z615 u74 74) 76),Z4318,Z7685,(R u76 (R Z615 u74 74) 76)⟩,⟨(R Z1494 u94 94),Z5152,(R Z1494 u94 94),(R Z1494 u94 94)⟩,⟨Z2344,(R Z5986 u94 94),Z2344,Z2344⟩,⟨(R u127 Z3163 127),(R Z7064 u74 74),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R u79 Z757 79),Z4514,Z7791,(R u79 Z757 79)⟩,⟨Z1798,(R Z5506 u124 124),Z1798,Z1798⟩,⟨(R u113 Z2528 113),(R Z6522 u94 94),(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨Z3392,(R (R Z7191 u82 82) u94 94),Z3392,Z3392⟩⟩⟩,⟨⟨⟨Z141,Z3686,Z7328,Z141⟩,⟨(R u88 Z1159 88),Z4757,(R u88 Z1159 88),(R u88 Z1159 88)⟩,⟨Z1967,(R Z5630 u124 124),Z1967,Z1967⟩,⟨Z2755,Z6823,Z2755,Z2755⟩⟩,⟨⟨(R (R Z376 u24 24) u40 40),(R Z3970 u126 126),(R (R Z7590 u40 40) u104 104),(R (R Z376 u24 24) u40 40)⟩,⟨(R (R (R Z1335 u74 74) u82 82) u94 94),(R Z4900 u126 126),(R (R (R Z1335 u74 74) u82 82) u94 94),(R (R (R Z1335 u74 74) u82 82) u94 94)⟩,⟨Z2212,Z5757,Z2212,Z2212⟩,⟨Z2969,(R (R (R Z6985 u40 40) u94 94) u104 104),Z2969,Z2969⟩⟩,⟨⟨(R u79 Z658 79),(R Z4364 u124 124),(R (R (R Z7714 u40 40) u94 94) u104 104),(R u79 Z658 79)⟩,⟨(R Z1522 u22 22),(R Z5182 u126 126),(R Z1522 u22 22),(R Z1522 u22 22)⟩,⟨Z2362,Z6064,Z2362,Z2362⟩,⟨(R u63 Z3233 63),(R Z7115 u74 74),(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨Z811,Z4541,(R (R Z7822 u40 40) u104 104),Z811⟩,⟨Z1827,Z5529,Z1827,Z1827⟩,⟨(R u49 Z2545 49),Z6618,(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨Z3488,(R Z7232 u82 82),Z3488,Z3488⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3557,(R Z7254 u82 82),(R u1 Z12 1)⟩,⟨(R Z964 u84 84),Z4600,Z7846,(R Z964 u84 84)⟩,⟨(R Z1866 u104 104),Z5553,(R Z1866 u104 104),(R Z1866 u104 104)⟩,⟨(R u113 Z2622 113),Z6715,(R u113 Z2622 113),(R u113 Z2622 113)⟩⟩,⟨⟨(R u65 Z237 65),Z3763,Z7360,(R u65 Z237 65)⟩,⟨Z1242,Z4815,Z1242,Z1242⟩,⟨(R Z2027 u104 104),(R Z5700 u124 124),(R Z2027 u104 104),(R Z2027 u104 104)⟩,⟨(R u63 Z2821 63),(R (R Z6863 u40 40) u104 104),(R u63 Z2821 63),(R u63 Z2821 63)⟩⟩,⟨⟨(R u65 Z452 65),(R Z4048 u126 126),Z7631,(R u65 Z452 65)⟩,⟨Z1393,Z5110,Z1393,Z1393⟩,⟨(R u42 Z2253 42),(R Z5805 u124 124),(R u42 Z2253 42),(R u42 Z2253 42)⟩,⟨(R u63 Z3036 63),(R (R Z7021 u40 40) u104 104),(R u63 Z3036 63),(R u63 Z3036 63)⟩⟩,⟨⟨Z712,(R Z4420 u126 126),(R (R Z7748 u40 40) u104 104),Z712⟩,⟨Z1659,(R Z5441 u124 124),Z1659,Z1659⟩,⟨(R u63 (R u15 Z2421 15) 63),(R Z6186 u82 82),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨(R u127 Z3263 127),(R (R (R Z7152 u40 40) u74 74) u104 104),(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3616,(R (R (R Z7277 u40 40) u82 82) u104 104),(R u65 Z34 65)⟩,⟨(R (R u20 Z993 20) u24 24),(R Z4646 u126 126),(R (R u20 Z993 20) u24 24),(R (R u20 Z993 20) u24 24)⟩,⟨Z1905,Z5577,Z1905,Z1905⟩,⟨(R u20 Z2666 20),(R Z6751 u82 82),(R u20 Z2666 20),(R u20 Z2666 20)⟩⟩,⟨⟨Z288,Z3829,Z7395,Z288⟩,⟨Z1282,(R Z4848 u126 126),Z1282,Z1282⟩,⟨Z2135,Z5720,Z2135,Z2135⟩,⟨(R Z2881 u24 24),(R Z6885 u74 74),(R Z2881 u24 24),(R Z2881 u24 24)⟩⟩,⟨⟨(R u79 Z556 79),Z4168,(R (R Z7667 u40 40) u104 104),(R u79 Z556 79)⟩,⟨(R (R Z1442 u84 84) u124 124),Z5138,(R (R Z1442 u84 84) u124 124),(R (R Z1442 u84 84) u124 124)⟩,⟨Z2321,(R (R Z5862 u124 124) u126 126),Z2321,Z2321⟩,⟨Z3094,(R (R Z7048 u74 74) u82 82),Z3094,Z3094⟩⟩,⟨⟨(R u79 Z742 79),Z4472,Z7764,(R u79 Z742 79)⟩,⟨Z1761,(R Z5472 u126 126),Z1761,Z1761⟩,⟨(R Z2502 u104 104),(R (R Z6323 u40 40) u104 104),(R Z2502 u104 104),(R Z2502 u104 104)⟩,⟨Z3317,(R Z7171 u74 74),Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3656,(R Z7296 u94 94),(R u1 Z92 1)⟩,⟨(R u88 (R u86 Z1106 86) 88),(R Z4716 u124 124),(R u88 (R u86 Z1106 86) 88),(R u88 (R u86 Z1106 86) 88)⟩,⟨Z1941,Z5603,Z1941,Z1941⟩,⟨(R u49 Z2719 49),Z6776,(R u49 Z2719 49),(R u49 Z2719 49)⟩⟩,⟨⟨(R u79 Z335 79),Z3876,(R (R Z7473 u40 40) u104 104),(R u79 Z335 79)⟩,⟨Z1300,(R Z4866 u124 124),Z1300,Z1300⟩,⟨(R u42 Z2152 42),Z5744,(R u42 Z2152 42),(R u42 Z2152 42)⟩,⟨(R u113 Z2940 113),(R Z6921 u94 94),(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨(R u15 Z619 15),Z4330,(R Z7691 u94 94),(R u15 Z619 15)⟩,⟨Z1499,(R Z5156 u126 126),Z1499,Z1499⟩,⟨(R u42 Z2349 42),(R (R Z6002 u40 40) u104 104),(R u42 Z2349 42),(R u42 Z2349 42)⟩,⟨(R Z3175 u126 126),(R (R (R Z7075 u40 40) u74 74) u104 104),(R Z3175 u126 126),(R Z3175 u126 126)⟩⟩,⟨⟨(R u15 Z766 15),Z4519,(R (R Z7800 u40 40) u104 104),(R u15 Z766 15)⟩,⟨Z1809,Z5511,Z1809,Z1809⟩,⟨(R u113 Z2532 113),(R (R Z6543 u40 40) u104 104),(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨Z3397,(R Z7215 u82 82),Z3397,Z3397⟩⟩⟩,⟨⟨⟨(R u76 Z172 76),Z3716,(R (R Z7336 u40 40) u104 104),(R u76 Z172 76)⟩,⟨Z1167,Z4762,Z1167,Z1167⟩,⟨(R Z1971 u104 104),Z5653,(R Z1971 u104 104),(R Z1971 u104 104)⟩,⟨(R Z2775 u22 22),Z6828,(R Z2775 u22 22),(R Z2775 u22 22)⟩⟩,⟨⟨(R u88 Z382 88),Z3994,Z7596,(R u88 Z382 88)⟩,⟨(R (R (R Z1339 u74 74) u82 82) u94 94),Z5088,(R (R (R Z1339 u74 74) u82 82) u94 94),(R (R (R Z1339 u74 74) u82 82) u94 94)⟩,⟨Z2219,Z5765,Z2219,Z2219⟩,⟨(R u42 Z2979 42),(R (R Z6994 u40 40) u104 104),(R u42 Z2979 42),(R u42 Z2979 42)⟩⟩,⟨⟨Z671,Z4372,(R Z7718 u94 94),Z671⟩,⟨(R u63 (R u15 Z1569 15) 63),(R Z5188 u124 124),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u42 Z2366 42),Z6078,(R u42 Z2366 42),(R u42 Z2366 42)⟩,⟨(R u63 Z3238 63),(R (R Z7123 u74 74) u94 94),(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨(R u49 (R u1 Z831 1) 49),(R Z4545 u124 124),(R (R Z7826 u40 40) u104 104),(R u49 (R u1 Z831 1) 49)⟩,⟨Z1834,Z5533,Z1834,Z1834⟩,⟨(R u49 Z2549 49),(R (R Z6632 u40 40) u104 104),(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3496,(R Z7236 u82 82),Z3496,Z3496⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3566,(R Z7260 u82 82),(R u65 Z21 65)⟩,⟨Z969,Z4612,Z7852,Z969⟩,⟨(R Z1870 u104 104),(R Z5557 u124 124),(R Z1870 u104 104),(R Z1870 u104 104)⟩,⟨(R u113 Z2633 113),Z6728,(R u113 Z2633 113),(R u113 Z2633 113)⟩⟩,⟨⟨Z247,Z3769,Z7375,Z247⟩,⟨Z1256,Z4823,Z1256,Z1256⟩,⟨(R u42 Z2084 42),(R Z5706 u126 126),(R u42 Z2084 42),(R u42 Z2084 42)⟩,⟨(R u127 Z2834 127),(R (R Z6867 u40 40) u104 104),(R u127 Z2834 127),(R u127 Z2834 127)⟩⟩,⟨⟨(R u42 Z478 42),Z4136,(R Z7640 u94 94),(R u42 Z478 42)⟩,⟨Z1398,(R Z5114 u126 126),Z1398,Z1398⟩,⟨Z2273,(R Z5812 u124 124),Z2273,Z2273⟩,⟨(R u127 Z3061 127),Z7028,(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R Z721 u94 94),Z4434,(R (R Z7752 u40 40) u104 104),(R Z721 u94 94)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z5452 u124 124),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u127 (R u79 Z2447 79) 127),(R Z6202 u82 82),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨(R u63 Z3267 63),(R (R (R Z7156 u40 40) u74 74) u104 104),(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3620,(R Z7282 u82 82),(R u1 Z39 1)⟩,⟨(R Z1044 u22 22),Z4680,(R Z1044 u22 22),(R Z1044 u22 22)⟩,⟨Z1918,Z5581,Z1918,Z1918⟩,⟨Z2685,(R (R (R Z6757 u40 40) u82 82) u104 104),Z2685,Z2685⟩⟩,⟨⟨(R u86 Z293 86),Z3854,(R (R (R Z7437 u40 40) u94 94) u104 104),(R u86 Z293 86)⟩,⟨Z1287,Z4853,Z1287,Z1287⟩,⟨(R u42 Z2140 42),(R Z5724 u126 126),(R u42 Z2140 42),(R u42 Z2140 42)⟩,⟨(R (R Z2885 u24 24) u40 40),(R Z6898 u74 74),(R (R Z2885 u24 24) u40 40),(R (R Z2885 u24 24) u40 40)⟩⟩,⟨⟨(R u76 Z601 76),Z4178,(R (R Z7671 u40 40) u104 104),(R u76 Z601 76)⟩,⟨Z1465,Z5143,Z1465,Z1465⟩,⟨Z2329,(R Z5869 u124 124),Z2329,Z2329⟩,⟨Z3124,(R (R Z7052 u74 74) u82 82),Z3124,Z3124⟩⟩,⟨⟨(R u79 Z746 79),Z4484,Z7768,(R u79 Z746 79)⟩,⟨Z1770,(R Z5480 u126 126),Z1770,Z1770⟩,⟨(R u49 Z2510 49),(R (R Z6422 u40 40) u104 104),(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨Z3324,(R Z7178 u82 82),Z3324,Z3324⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3663,Z7301,(R u65 Z117 65)⟩,⟨Z1141,(R Z4726 u126 126),Z1141,Z1141⟩,⟨(R Z1946 u40 40),(R Z5607 u126 126),(R Z1946 u40 40),(R Z1946 u40 40)⟩,⟨(R u113 Z2733 113),Z6790,(R u113 Z2733 113),(R u113 Z2733 113)⟩⟩,⟨⟨(R u79 Z344 79),Z3881,(R (R Z7571 u40 40) u104 104),(R u79 Z344 79)⟩,⟨Z1304,Z4878,Z1304,Z1304⟩,⟨(R u42 Z2156 42),(R Z5748 u124 124),(R u42 Z2156 42),(R u42 Z2156 42)⟩,⟨(R u113 Z2952 113),Z6927,(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R u15 Z631 15),Z4340,(R Z7695 u94 94),(R u15 Z631 15)⟩,⟨Z1506,Z5161,Z1506,Z1506⟩,⟨(R u42 Z2353 42),Z6018,(R u42 Z2353 42),(R u42 Z2353 42)⟩,⟨Z3196,(R (R (R Z7100 u40 40) u74 74) u104 104),Z3196,Z3196⟩⟩,⟨⟨(R u79 Z786 79),Z4530,Z7809,(R u79 Z786 79)⟩,⟨Z1814,Z5518,Z1814,Z1814⟩,⟨(R u113 Z2536 113),Z6558,(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨Z3451,(R (R (R Z7220 u40 40) u82 82) u104 104),Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u76 Z185 76),Z3733,Z7342,(R u76 Z185 76)⟩,⟨(R u88 (R u86 Z1211 86) 88),(R Z4766 u124 124),(R u88 (R u86 Z1211 86) 88),(R u88 (R u86 Z1211 86) 88)⟩,⟨Z1975,Z5658,Z1975,Z1975⟩,⟨(R Z2779 u22 22),(R Z6834 u94 94),(R Z2779 u22 22),(R Z2779 u22 22)⟩⟩,⟨⟨(R Z401 u104 104),Z4007,Z7609,(R Z401 u104 104)⟩,⟨Z1366,Z5093,Z1366,Z1366⟩,⟨Z2236,Z5776,Z2236,Z2236⟩,⟨(R u42 Z2984 42),Z6999,(R u42 Z2984 42),(R u42 Z2984 42)⟩⟩,⟨⟨Z687,Z4400,(R Z7724 u94 94),Z687⟩,⟨(R u127 (R u79 Z1595 79) 127),(R (R Z5192 u124 124) u126 126),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨Z2378,(R (R Z6102 u74 74) u82 82),Z2378,Z2378⟩,⟨(R u127 Z3248 127),(R Z7129 u74 74),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨(R u20 Z878 20),(R Z4550 u126 126),(R (R Z7830 u40 40) u104 104),(R u20 Z878 20)⟩,⟨(R Z1844 u40 40),Z5538,(R Z1844 u40 40),(R Z1844 u40 40)⟩,⟨(R u113 Z2569 113),(R (R Z6640 u40 40) u104 104),(R u113 Z2569 113),(R u113 Z2569 113)⟩,⟨Z3514,(R (R (R (R Z7241 u40 40) u82 82) u94 94) u104 104),Z3514,Z3514⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3591,(R Z7267 u82 82),(R u65 Z25 65)⟩,⟨(R u20 Z978 20),(R Z4620 u126 126),(R u20 Z978 20),(R u20 Z978 20)⟩,⟨Z1885,Z5563,Z1885,Z1885⟩,⟨Z2645,(R (R Z6737 u74 74) u94 94),Z2645,Z2645⟩⟩,⟨⟨(R Z270 u22 22),Z3794,(R (R Z7381 u40 40) u104 104),(R Z270 u22 22)⟩,⟨Z1262,Z4828,Z1262,Z1262⟩,⟨Z2109,Z5711,Z2109,Z2109⟩,⟨(R u127 Z2846 127),Z6873,(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨(R u15 Z531 15),Z4146,Z7646,(R u15 Z531 15)⟩,⟨(R u20 Z1405 20),(R Z5125 u124 124),(R u20 Z1405 20),(R u20 Z1405 20)⟩,⟨(R (R Z2289 u106 106) u124 124),(R (R Z5816 u124 124) u126 126),(R (R Z2289 u106 106) u124 124),(R (R Z2289 u106 106) u124 124)⟩,⟨Z3074,Z7033,Z3074,Z3074⟩⟩,⟨⟨(R u15 Z727 15),Z4450,Z7756,(R u15 Z727 15)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5459,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨Z2477,(R Z6210 u82 82),Z2477,Z2477⟩,⟨(R u63 Z3271 63),(R Z7160 u74 74),(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3639,(R Z7286 u82 82),(R u1 Z43 1)⟩,⟨(R u86 Z1051 86),Z4694,(R u86 Z1051 86),(R u86 Z1051 86)⟩,⟨Z1923,(R Z5585 u126 126),Z1923,Z1923⟩,⟨(R (R Z2697 u84 84) u124 124),(R Z6761 u82 82),(R (R Z2697 u84 84) u124 124),(R (R Z2697 u84 84) u124 124)⟩⟩,⟨⟨(R u15 Z305 15),Z3861,Z7450,(R u15 Z305 15)⟩,⟨Z1292,(R Z4857 u124 124),Z1292,Z1292⟩,⟨(R u42 Z2144 42),(R Z5730 u124 124),(R u42 Z2144 42),(R u42 Z2144 42)⟩,⟨(R u88 Z2900 88),(R (R Z6906 u82 82) u94 94),(R u88 Z2900 88),(R u88 Z2900 88)⟩⟩,⟨⟨(R u76 Z611 76),(R Z4186 u126 126),Z7677,(R u76 Z611 76)⟩,⟨Z1490,(R Z5147 u126 126),Z1490,Z1490⟩,⟨Z2339,(R Z5958 u74 74),Z2339,Z2339⟩,⟨(R u63 Z3128 63),(R Z7060 u74 74),(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R u79 Z750 79),(R Z4506 u124 124),(R (R Z7779 u40 40) u104 104),(R u79 Z750 79)⟩,⟨Z1788,(R Z5501 u124 124),Z1788,Z1788⟩,⟨(R u49 Z2524 49),Z6482,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3372,(R Z7183 u82 82),Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3672,Z7320,(R u65 Z128 65)⟩,⟨(R Z1153 u24 24),Z4753,(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨Z1956,(R Z5615 u124 124),Z1956,Z1956⟩,⟨(R u113 Z2744 113),Z6814,(R u113 Z2744 113),(R u113 Z2744 113)⟩⟩,⟨⟨Z354,Z3885,(R (R (R Z7581 u40 40) u94 94) u104 104),Z354⟩,⟨Z1308,(R Z4893 u126 126),Z1308,Z1308⟩,⟨Z2191,(R (R Z5752 u124 124) u126 126),Z2191,Z2191⟩,⟨(R u113 Z2958 113),(R (R Z6975 u40 40) u104 104),(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R u79 Z647 79),Z4356,(R (R (R Z7705 u40 40) u94 94) u104 104),(R u79 Z647 79)⟩,⟨Z1513,Z5167,Z1513,Z1513⟩,⟨Z2358,(R Z6034 u82 82),Z2358,Z2358⟩,⟨Z3200,(R Z7108 u74 74),Z3200,Z3200⟩⟩,⟨⟨(R u79 (R u76 Z790 76) 79),Z4537,(R (R Z7818 u40 40) u104 104),(R u79 (R u76 Z790 76) 79)⟩,⟨Z1820,Z5522,Z1820,Z1820⟩,⟨Z2541,(R (R Z6575 u40 40) u104 104),Z2541,Z2541⟩,⟨Z3456,(R Z7226 u82 82),Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u1 Z201 1),Z3739,(R Z7348 u94 94),(R u1 Z201 1)⟩,⟨(R u88 (R u86 Z1222 86) 88),Z4803,(R u88 (R u86 Z1222 86) 88),(R u88 (R u86 Z1222 86) 88)⟩,⟨(R Z1999 u40 40),(R Z5662 u126 126),(R Z1999 u40 40),(R Z1999 u40 40)⟩,⟨(R u86 Z2795 86),Z6839,(R u86 Z2795 86),(R u86 Z2795 86)⟩⟩,⟨⟨(R u1 Z415 1),Z4018,(R (R Z7615 u40 40) u104 104),(R u1 Z415 1)⟩,⟨Z1375,(R Z5100 u124 124),Z1375,Z1375⟩,⟨Z2241,Z5780,Z2241,Z2241⟩,⟨(R (R Z3015 u106 106) u124 124),Z7011,(R (R Z3015 u106 106) u124 124),(R (R Z3015 u106 106) u124 124)⟩⟩,⟨⟨Z691,Z4409,(R Z7730 u94 94),Z691⟩,⟨(R Z1627 u24 24),Z5422,(R Z1627 u24 24),(R Z1627 u24 24)⟩,⟨(R Z2396 u106 106),(R Z6138 u74 74),(R Z2396 u106 106),(R Z2396 u106 106)⟩,⟨(R u127 Z3253 127),(R Z7133 u74 74),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R u20 Z923 20),Z4572,Z7834,(R u20 Z923 20)⟩,⟨Z1852,Z5542,Z1852,Z1852⟩,⟨(R u113 Z2575 113),(R (R Z6647 u40 40) u104 104),(R u113 Z2575 113),(R u113 Z2575 113)⟩,⟨Z3522,(R (R Z7246 u82 82) u94 94),Z3522,Z3522⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3542,(R Z7251 u82 82),(R u1 Z5 1)⟩,⟨Z961,(R Z4588 u126 126),Z7841,Z961⟩,⟨Z1860,(R Z5549 u124 124),Z1860,Z1860⟩,⟨(R u49 Z2608 49),Z6702,(R u49 Z2608 49),(R u49 Z2608 49)⟩⟩,⟨⟨(R u65 Z227 65),Z3760,(R (R Z7355 u40 40) u104 104),(R u65 Z227 65)⟩,⟨Z1235,(R Z4812 u126 126),Z1235,Z1235⟩,⟨Z2016,(R Z5671 u126 126),Z2016,Z2016⟩,⟨(R u63 Z2811 63),(R (R Z6849 u40 40) u104 104),(R u63 Z2811 63),(R u63 Z2811 63)⟩⟩,⟨⟨(R u65 Z447 65),(R Z4042 u124 124),Z7626,(R u65 Z447 65)⟩,⟨Z1389,Z5105,Z1389,Z1389⟩,⟨Z2247,(R Z5787 u126 126),Z2247,Z2247⟩,⟨(R u63 Z3023 63),(R (R Z7018 u40 40) u104 104),(R u63 Z3023 63),(R u63 Z3023 63)⟩⟩,⟨⟨Z696,(R Z4417 u126 126),Z7743,Z696⟩,⟨(R u88 Z1649 88),Z5433,(R u88 Z1649 88),(R u88 Z1649 88)⟩,⟨(R u63 (R u15 Z2411 15) 63),(R Z6166 u74 74),(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨(R u127 Z3259 127),(R (R (R Z7145 u40 40) u74 74) u104 104),(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3613,(R (R (R Z7274 u40 40) u82 82) u104 104),(R u65 Z30 65)⟩,⟨(R u20 Z986 20),Z4640,(R u20 Z986 20),(R u20 Z986 20)⟩,⟨Z1897,Z5574,Z1897,Z1897⟩,⟨(R u20 Z2662 20),(R Z6745 u74 74),(R u20 Z2662 20),(R u20 Z2662 20)⟩⟩,⟨⟨(R u86 Z283 86),Z3826,Z7392,(R u86 Z283 86)⟩,⟨Z1271,Z4839,Z1271,Z1271⟩,⟨(R Z2131 u106 106),(R Z5716 u126 126),(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨Z2855,Z6881,Z2855,Z2855⟩⟩,⟨⟨(R u79 Z550 79),Z4158,Z7651,(R u79 Z550 79)⟩,⟨(R u76 Z1423 76),Z5135,(R u76 Z1423 76),(R u76 Z1423 76)⟩,⟨Z2317,Z5853,Z2317,Z2317⟩,⟨Z3091,(R (R Z7043 u74 74) u82 82),Z3091,Z3091⟩⟩,⟨⟨(R u15 Z735 15),(R Z4466 u126 126),Z7761,(R u15 Z735 15)⟩,⟨Z1751,Z5464,Z1751,Z1751⟩,⟨Z2496,(R (R Z6266 u40 40) u104 104),Z2496,Z2496⟩,⟨(R u127 Z3299 127),(R Z7167 u74 74),(R u127 Z3299 127),(R u127 Z3299 127)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3649,(R Z7291 u82 82),(R u65 Z68 65)⟩,⟨(R u86 Z1059 86),(R Z4708 u126 126),(R u86 Z1059 86),(R u86 Z1059 86)⟩,⟨Z1932,Z5599,Z1932,Z1932⟩,⟨(R u49 Z2706 49),(R (R Z6772 u40 40) u104 104),(R u49 Z2706 49),(R u49 Z2706 49)⟩⟩,⟨⟨(R u79 Z328 79),Z3873,(R (R Z7470 u40 40) u104 104),(R u79 Z328 79)⟩,⟨Z1297,Z4863,Z1297,Z1297⟩,⟨(R u42 Z2149 42),(R Z5741 u124 124),(R u42 Z2149 42),(R u42 Z2149 42)⟩,⟨(R u49 Z2920 49),Z6917,(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨(R u76 Z616 76),Z4322,Z7686,(R u76 Z616 76)⟩,⟨(R Z1495 u94 94),Z5153,(R Z1495 u94 94),(R Z1495 u94 94)⟩,⟨Z2345,Z5990,Z2345,Z2345⟩,⟨(R u127 Z3164 127),(R Z7065 u74 74),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R u15 Z760 15),Z4516,(R (R Z7797 u40 40) u104 104),(R u15 Z760 15)⟩,⟨Z1799,(R (R Z5508 u124 124) u126 126),Z1799,Z1799⟩,⟨(R u113 Z2529 113),(R Z6530 u94 94),(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨Z3393,(R Z7194 u82 82),Z3393,Z3393⟩⟩⟩,⟨⟨⟨(R u20 Z147 20),Z3688,Z7330,(R u20 Z147 20)⟩,⟨(R u88 Z1161 88),Z4758,(R u88 Z1161 88),(R u88 Z1161 88)⟩,⟨Z1968,(R Z5648 u124 124),Z1968,Z1968⟩,⟨Z2764,Z6824,Z2764,Z2764⟩⟩,⟨⟨(R (R Z377 u24 24) u40 40),Z3978,Z7591,(R (R Z377 u24 24) u40 40)⟩,⟨(R (R Z1336 u82 82) u94 94),(R Z4901 u124 124),(R (R Z1336 u82 82) u94 94),(R (R Z1336 u82 82) u94 94)⟩,⟨Z2214,Z5758,Z2214,Z2214⟩,⟨Z2976,(R Z6988 u94 94),Z2976,Z2976⟩⟩,⟨⟨(R u79 Z659 79),(R Z4366 u126 126),(R (R (R Z7715 u40 40) u94 94) u104 104),(R u79 Z659 79)⟩,⟨(R Z1525 u22 22),Z5183,(R Z1525 u22 22),(R Z1525 u22 22)⟩,⟨Z2363,Z6070,Z2363,Z2363⟩,⟨(R u63 Z3234 63),(R Z7117 u74 74),(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨(R u49 (R u1 Z821 1) 49),Z4542,(R (R Z7823 u40 40) u104 104),(R u49 (R u1 Z821 1) 49)⟩,⟨Z1828,(R Z5530 u124 124),Z1828,Z1828⟩,⟨(R u49 Z2546 49),Z6622,(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨Z3491,(R Z7233 u82 82),Z3491,Z3491⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3559,(R Z7255 u82 82),(R u1 Z18 1)⟩,⟨(R Z965 u84 84),Z4604,Z7847,(R Z965 u84 84)⟩,⟨(R Z1867 u104 104),Z5554,(R Z1867 u104 104),(R Z1867 u104 104)⟩,⟨(R u113 Z2623 113),(R Z6720 u94 94),(R u113 Z2623 113),(R u113 Z2623 113)⟩⟩,⟨⟨(R u65 Z238 65),Z3764,Z7361,(R u65 Z238 65)⟩,⟨Z1248,Z4816,Z1248,Z1248⟩,⟨(R Z2028 u104 104),(R Z5703 u124 124),(R Z2028 u104 104),(R Z2028 u104 104)⟩,⟨(R u63 Z2823 63),(R (R Z6864 u40 40) u104 104),(R u63 Z2823 63),(R u63 Z2823 63)⟩⟩,⟨⟨(R Z455 u74 74),Z4130,(R (R (R Z7636 u40 40) u94 94) u104 104),(R Z455 u74 74)⟩,⟨Z1394,Z5111,Z1394,Z1394⟩,⟨(R u42 Z2254 42),(R Z5806 u126 126),(R u42 Z2254 42),(R u42 Z2254 42)⟩,⟨(R u63 Z3037 63),Z7023,(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R (R Z718 u74 74) u94 94),Z4422,(R (R Z7749 u40 40) u104 104),(R (R Z718 u74 74) u94 94)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z5442 u126 126),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u127 (R u79 Z2437 79) 127),(R (R Z6190 u82 82) u94 94),(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨Z3264,(R (R (R Z7153 u40 40) u74 74) u104 104),Z3264,Z3264⟩⟩⟩,⟨⟨⟨Z35,Z3617,(R Z7278 u82 82),Z35⟩,⟨(R (R u20 Z995 20) u24 24),(R Z4648 u126 126),(R (R u20 Z995 20) u24 24),(R (R u20 Z995 20) u24 24)⟩,⟨Z1906,Z5578,Z1906,Z1906⟩,⟨(R u20 Z2667 20),(R Z6752 u82 82),(R u20 Z2667 20),(R u20 Z2667 20)⟩⟩,⟨⟨(R u86 Z289 86),Z3830,Z7396,(R u86 Z289 86)⟩,⟨Z1283,Z4849,Z1283,Z1283⟩,⟨(R u42 Z2137 42),Z5721,(R u42 Z2137 42),(R u42 Z2137 42)⟩,⟨(R (R Z2882 u24 24) u40 40),(R Z6891 u74 74),(R (R Z2882 u24 24) u40 40),(R (R Z2882 u24 24) u40 40)⟩⟩,⟨⟨(R u79 Z557 79),Z4170,(R (R Z7668 u40 40) u104 104),(R u79 Z557 79)⟩,⟨Z1447,Z5139,Z1447,Z1447⟩,⟨Z2326,(R Z5865 u126 126),Z2326,Z2326⟩,⟨Z3095,(R (R Z7049 u74 74) u82 82),Z3095,Z3095⟩⟩,⟨⟨(R u79 Z743 79),Z4474,Z7765,(R u79 Z743 79)⟩,⟨(R Z1762 u106 106),Z5477,(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨Z2503,Z6338,Z2503,Z2503⟩,⟨Z3318,(R Z7173 u82 82),Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3658,Z7297,(R u1 Z104 1)⟩,⟨(R u88 (R u86 Z1118 86) 88),(R Z4718 u126 126),(R u88 (R u86 Z1118 86) 88),(R u88 (R u86 Z1118 86) 88)⟩,⟨Z1942,Z5604,Z1942,Z1942⟩,⟨(R u113 Z2727 113),Z6777,(R u113 Z2727 113),(R u113 Z2727 113)⟩⟩,⟨⟨(R u79 Z340 79),Z3878,Z7479,(R u79 Z340 79)⟩,⟨Z1301,(R Z4867 u126 126),Z1301,Z1301⟩,⟨(R u42 Z2153 42),(R Z5745 u124 124),(R u42 Z2153 42),(R u42 Z2153 42)⟩,⟨(R u113 Z2943 113),Z6922,(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨(R u15 Z620 15),Z4334,(R Z7692 u94 94),(R u15 Z620 15)⟩,⟨Z1501,Z5157,Z1501,Z1501⟩,⟨Z2350,(R (R Z6003 u40 40) u104 104),Z2350,Z2350⟩,⟨Z3186,(R Z7080 u74 74),Z3186,Z3186⟩⟩,⟨⟨(R u15 Z767 15),Z4520,(R (R Z7801 u40 40) u104 104),(R u15 Z767 15)⟩,⟨Z1810,Z5512,Z1810,Z1810⟩,⟨(R u113 Z2533 113),(R (R Z6544 u40 40) u104 104),(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨Z3399,(R (R Z7216 u82 82) u94 94),Z3399,Z3399⟩⟩⟩,⟨⟨⟨(R u76 Z176 76),Z3718,Z7338,(R u76 Z176 76)⟩,⟨Z1174,Z4763,Z1174,Z1174⟩,⟨(R Z1972 u104 104),Z5654,(R Z1972 u104 104),(R Z1972 u104 104)⟩,⟨(R Z2776 u22 22),(R Z6829 u94 94),(R Z2776 u22 22),(R Z2776 u22 22)⟩⟩,⟨⟨(R u88 Z385 88),Z4002,Z7602,(R u88 Z385 88)⟩,⟨(R (R (R Z1340 u74 74) u82 82) u94 94),Z5089,(R (R (R Z1340 u74 74) u82 82) u94 94),(R (R (R Z1340 u74 74) u82 82) u94 94)⟩,⟨Z2223,(R Z5766 u124 124),Z2223,Z2223⟩,⟨(R u42 Z2981 42),Z6996,(R u42 Z2981 42),(R u42 Z2981 42)⟩⟩,⟨⟨Z676,Z4374,(R Z7720 u94 94),Z676⟩,⟨(R u63 (R u15 Z1572 15) 63),(R Z5189 u126 126),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u42 Z2367 42),Z6090,(R u42 Z2367 42),(R u42 Z2367 42)⟩,⟨(R u63 Z3241 63),(R (R Z7124 u74 74) u94 94),(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨(R u113 (R u65 Z853 65) 113),(R Z4546 u124 124),(R (R Z7827 u40 40) u104 104),(R u113 (R u65 Z853 65) 113)⟩,⟨Z1838,Z5534,Z1838,Z1838⟩,⟨(R u49 Z2550 49),(R (R Z6634 u40 40) u104 104),(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨Z3508,(R Z7237 u82 82),Z3508,Z3508⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3572,(R Z7261 u82 82),(R u65 Z22 65)⟩,⟨(R u20 Z972 20),(R Z4614 u124 124),(R u20 Z972 20),(R u20 Z972 20)⟩,⟨Z1871,(R Z5558 u126 126),Z1871,Z1871⟩,⟨(R u113 Z2634 113),(R (R Z6731 u74 74) u82 82),(R u113 Z2634 113),(R u113 Z2634 113)⟩⟩,⟨⟨Z258,Z3771,(R (R Z7378 u40 40) u104 104),Z258⟩,⟨Z1257,(R Z4824 u124 124),Z1257,Z1257⟩,⟨(R u42 Z2086 42),(R (R Z5707 u124 124) u126 126),(R u42 Z2086 42),(R u42 Z2086 42)⟩,⟨(R u127 Z2837 127),(R (R Z6868 u40 40) u104 104),(R u127 Z2837 127),(R u127 Z2837 127)⟩⟩,⟨⟨(R Z480 u12 12),Z4138,(R Z7641 u94 94),(R Z480 u12 12)⟩,⟨(R u20 Z1399 20),Z5116,(R u20 Z1399 20),(R u20 Z1399 20)⟩,⟨(R u76 Z2275 76),(R Z5813 u126 126),(R u76 Z2275 76),(R u76 Z2275 76)⟩,⟨(R u127 Z3062 127),Z7029,(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R (R Z722 u74 74) u94 94),Z4436,(R (R Z7753 u40 40) u104 104),(R (R Z722 u74 74) u94 94)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5454,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨Z2454,(R (R (R Z6205 u40 40) u82 82) u104 104),Z2454,Z2454⟩,⟨(R u63 Z3268 63),(R (R (R Z7157 u40 40) u74 74) u104 104),(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3632,(R Z7283 u82 82),(R u1 Z40 1)⟩,⟨(R Z1045 u22 22),(R Z4688 u124 124),(R Z1045 u22 22),(R Z1045 u22 22)⟩,⟨Z1919,(R Z5582 u124 124),Z1919,Z1919⟩,⟨(R Z2694 u124 124),(R Z6758 u82 82),(R Z2694 u124 124),(R Z2694 u124 124)⟩⟩,⟨⟨Z295,Z3858,Z7445,Z295⟩,⟨Z1288,Z4854,Z1288,Z1288⟩,⟨(R u42 Z2141 42),Z5727,(R u42 Z2141 42),(R u42 Z2141 42)⟩,⟨(R u88 Z2889 88),(R Z6899 u74 74),(R u88 Z2889 88),(R u88 Z2889 88)⟩⟩,⟨⟨(R u76 Z608 76),Z4180,(R (R Z7672 u40 40) u104 104),(R u76 Z608 76)⟩,⟨Z1470,Z5144,Z1470,Z1470⟩,⟨Z2330,(R Z5870 u126 126),Z2330,Z2330⟩,⟨(R u63 Z3125 63),(R Z7055 u74 74),(R u63 Z3125 63),(R u63 Z3125 63)⟩⟩,⟨⟨(R u79 Z747 79),Z4494,Z7773,(R u79 Z747 79)⟩,⟨Z1782,(R Z5486 u124 124),Z1782,Z1782⟩,⟨(R u49 Z2511 49),Z6438,(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨Z3325,(R Z7180 u82 82),Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3665,Z7303,(R u65 Z118 65)⟩,⟨Z1142,(R Z4728 u126 126),Z1142,Z1142⟩,⟨(R Z1948 u40 40),Z5608,(R Z1948 u40 40),(R Z1948 u40 40)⟩,⟨(R u113 Z2738 113),Z6809,(R u113 Z2738 113),(R u113 Z2738 113)⟩⟩,⟨⟨(R u79 Z346 79),Z3882,Z7573,(R u79 Z346 79)⟩,⟨Z1305,(R Z4882 u126 126),Z1305,Z1305⟩,⟨(R u42 Z2159 42),(R Z5749 u126 126),(R u42 Z2159 42),(R u42 Z2159 42)⟩,⟨(R u113 Z2953 113),Z6929,(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R u15 Z634 15),Z4350,(R Z7696 u94 94),(R u15 Z634 15)⟩,⟨Z1507,Z5162,Z1507,Z1507⟩,⟨(R u42 Z2354 42),Z6022,(R u42 Z2354 42),(R u42 Z2354 42)⟩,⟨Z3197,(R Z7102 u74 74),Z3197,Z3197⟩⟩,⟨⟨(R u79 Z787 79),Z4532,Z7810,(R u79 Z787 79)⟩,⟨Z1815,(R Z5519 u124 124),Z1815,Z1815⟩,⟨(R u113 Z2537 113),Z6562,(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3452,(R Z7222 u82 82),Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R Z190 u84 84),Z3735,(R Z7343 u94 94),(R Z190 u84 84)⟩,⟨(R u88 (R u86 Z1212 86) 88),(R Z4767 u126 126),(R u88 (R u86 Z1212 86) 88),(R u88 (R u86 Z1212 86) 88)⟩,⟨(R Z1976 u104 104),Z5659,(R Z1976 u104 104),(R Z1976 u104 104)⟩,⟨(R u86 Z2783 86),(R Z6835 u94 94),(R u86 Z2783 86),(R u86 Z2783 86)⟩⟩,⟨⟨Z406,Z4008,(R (R Z7612 u40 40) u104 104),Z406⟩,⟨Z1369,Z5094,Z1369,Z1369⟩,⟨Z2237,(R Z5777 u124 124),Z2237,Z2237⟩,⟨(R (R (R Z3012 u106 106) u124 124) u126 126),Z7000,(R (R (R Z3012 u106 106) u124 124) u126 126),(R (R (R Z3012 u106 106) u124 124) u126 126)⟩⟩,⟨⟨Z688,Z4404,(R Z7726 u94 94),Z688⟩,⟨(R u127 (R u79 Z1598 79) 127),Z5419,(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨Z2383,(R Z6110 u74 74),Z2383,Z2383⟩,⟨(R u127 Z3249 127),(R (R (R Z7130 u40 40) u74 74) u104 104),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨(R Z889 u22 22),(R Z4552 u126 126),(R (R Z7831 u40 40) u104 104),(R Z889 u22 22)⟩,⟨Z1846,Z5539,Z1846,Z1846⟩,⟨(R u113 Z2570 113),(R (R Z6642 u40 40) u104 104),(R u113 Z2570 113),(R u113 Z2570 113)⟩,⟨Z3515,(R (R Z7243 u82 82) u94 94),Z3515,Z3515⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3596,(R Z7268 u82 82),(R u65 Z26 65)⟩,⟨(R u20 Z979 20),Z4628,(R u20 Z979 20),(R u20 Z979 20)⟩,⟨Z1892,(R Z5564 u124 124),Z1892,Z1892⟩,⟨Z2647,(R Z6738 u74 74),Z2647,Z2647⟩⟩,⟨⟨(R Z272 u22 22),Z3810,(R (R Z7382 u40 40) u104 104),(R Z272 u22 22)⟩,⟨Z1264,Z4834,Z1264,Z1264⟩,⟨Z2122,Z5712,Z2122,Z2122⟩,⟨(R u127 Z2847 127),Z6874,(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨(R u79 (R u76 Z539 76) 79),Z4148,Z7647,(R u79 (R u76 Z539 76) 79)⟩,⟨Z1407,Z5127,Z1407,Z1407⟩,⟨Z2295,Z5828,Z2295,Z2295⟩,⟨Z3083,Z7035,Z3083,Z3083⟩⟩,⟨⟨(R u15 Z728 15),Z4452,Z7757,(R u15 Z728 15)⟩,⟨Z1712,Z5460,Z1712,Z1712⟩,⟨(R Z2478 u40 40),(R Z6218 u82 82),(R Z2478 u40 40),(R Z2478 u40 40)⟩,⟨(R u63 Z3272 63),(R Z7162 u74 74),(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3641,(R Z7287 u82 82),(R u1 Z44 1)⟩,⟨(R u86 Z1052 86),Z4696,(R u86 Z1052 86),(R u86 Z1052 86)⟩,⟨Z1924,(R (R Z5586 u124 124) u126 126),Z1924,Z1924⟩,⟨(R (R Z2698 u84 84) u124 124),(R Z6762 u82 82),(R (R Z2698 u84 84) u124 124),(R (R Z2698 u84 84) u124 124)⟩⟩,⟨⟨(R u15 Z308 15),Z3862,Z7451,(R u15 Z308 15)⟩,⟨Z1293,(R Z4858 u126 126),Z1293,Z1293⟩,⟨(R u42 Z2145 42),(R Z5731 u126 126),(R u42 Z2145 42),(R u42 Z2145 42)⟩,⟨(R u88 Z2903 88),(R Z6907 u82 82),(R u88 Z2903 88),(R u88 Z2903 88)⟩⟩,⟨⟨(R u76 (R Z612 u74 74) 76),(R Z4188 u126 126),Z7678,(R u76 (R Z612 u74 74) 76)⟩,⟨Z1491,Z5148,Z1491,Z1491⟩,⟨Z2340,(R Z5962 u82 82),Z2340,Z2340⟩,⟨(R u63 Z3136 63),(R (R (R Z7061 u40 40) u74 74) u104 104),(R u63 Z3136 63),(R u63 Z3136 63)⟩⟩,⟨⟨(R u79 Z751 79),(R Z4508 u124 124),(R (R Z7780 u40 40) u104 104),(R u79 Z751 79)⟩,⟨Z1789,Z5503,Z1789,Z1789⟩,⟨(R u113 Z2525 113),(R Z6494 u94 94),(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨Z3375,(R Z7184 u82 82),Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3680,(R Z7321 u94 94),(R u65 Z129 65)⟩,⟨(R Z1154 u24 24),Z4754,(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨Z1957,(R Z5616 u126 126),Z1957,Z1957⟩,⟨(R u113 Z2745 113),Z6815,(R u113 Z2745 113),(R u113 Z2745 113)⟩⟩,⟨⟨Z364,Z3886,(R Z7584 u94 94),Z364⟩,⟨Z1311,(R Z4896 u124 124),Z1311,Z1311⟩,⟨Z2203,Z5753,Z2203,Z2203⟩,⟨Z2961,Z6977,Z2961,Z2961⟩⟩,⟨⟨(R u79 Z648 79),Z4358,(R Z7709 u94 94),(R u79 Z648 79)⟩,⟨Z1516,Z5168,Z1516,Z1516⟩,⟨(R u42 Z2359 42),Z6042,(R u42 Z2359 42),(R u42 Z2359 42)⟩,⟨Z3201,(R (R (R Z7111 u40 40) u74 74) u104 104),Z3201,Z3201⟩⟩,⟨⟨(R u79 (R u76 Z791 76) 79),Z4538,(R (R Z7819 u40 40) u104 104),(R u79 (R u76 Z791 76) 79)⟩,⟨Z1821,Z5523,Z1821,Z1821⟩,⟨(R u49 Z2542 49),Z6590,(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨Z3458,(R (R Z7227 u82 82) u94 94),Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u1 Z213 1),Z3741,(R Z7349 u94 94),(R u1 Z213 1)⟩,⟨(R u88 (R u86 Z1223 86) 88),Z4804,(R u88 (R u86 Z1223 86) 88),(R u88 (R u86 Z1223 86) 88)⟩,⟨(R Z2001 u40 40),Z5663,(R Z2001 u40 40),(R Z2001 u40 40)⟩,⟨(R u86 Z2798 86),(R (R Z6841 u40 40) u104 104),(R u86 Z2798 86),(R u86 Z2798 86)⟩⟩,⟨⟨(R u1 Z421 1),Z4028,(R (R Z7616 u40 40) u104 104),(R u1 Z421 1)⟩,⟨Z1376,(R Z5101 u126 126),Z1376,Z1376⟩,⟨Z2242,Z5783,Z2242,Z2242⟩,⟨(R (R Z3016 u106 106) u126 126),Z7012,(R (R Z3016 u106 106) u126 126),(R (R Z3016 u106 106) u126 126)⟩⟩,⟨⟨Z692,Z4410,(R Z7731 u94 94),Z692⟩,⟨(R Z1628 u24 24),Z5427,(R Z1628 u24 24),(R Z1628 u24 24)⟩,⟨(R (R Z2397 u106 106) u126 126),(R (R (R Z6142 u40 40) u74 74) u104 104),(R (R Z2397 u106 106) u126 126),(R (R Z2397 u106 106) u126 126)⟩,⟨(R u127 Z3254 127),(R Z7134 u74 74),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R u20 Z924 20),Z4574,Z7836,(R u20 Z924 20)⟩,⟨Z1853,Z5543,Z1853,Z1853⟩,⟨(R Z2593 u82 82),(R (R Z6648 u40 40) u104 104),(R Z2593 u82 82),(R Z2593 u82 82)⟩,⟨Z3524,(R (R Z7247 u82 82) u94 94),Z3524,Z3524⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3543,(R Z7252 u82 82),(R u1 Z6 1)⟩,⟨Z962,Z4590,Z7843,Z962⟩,⟨Z1864,(R Z5550 u126 126),Z1864,Z1864⟩,⟨(R u49 Z2610 49),(R Z6713 u74 74),(R u49 Z2610 49),(R u49 Z2610 49)⟩⟩,⟨⟨(R u65 Z232 65),Z3761,Z7356,(R u65 Z232 65)⟩,⟨Z1236,Z4813,Z1236,Z1236⟩,⟨(R Z2024 u104 104),Z5676,(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨(R u63 Z2814 63),(R (R Z6856 u40 40) u104 104),(R u63 Z2814 63),(R u63 Z2814 63)⟩⟩,⟨⟨(R u65 Z449 65),(R Z4044 u124 124),Z7627,(R u65 Z449 65)⟩,⟨Z1390,Z5106,Z1390,Z1390⟩,⟨Z2248,(R (R Z5788 u124 124) u126 126),Z2248,Z2248⟩,⟨(R u63 Z3024 63),(R (R Z7019 u40 40) u104 104),(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨Z697,(R Z4418 u126 126),Z7744,Z697⟩,⟨(R u88 Z1650 88),Z5439,(R u88 Z1650 88),(R u88 Z1650 88)⟩,⟨(R u63 (R u15 Z2417 15) 63),(R Z6174 u82 82),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨(R u127 Z3260 127),(R Z7149 u74 74),(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3614,(R (R (R Z7275 u40 40) u82 82) u104 104),(R u65 Z31 65)⟩,⟨(R u20 Z990 20),(R Z4642 u124 124),(R u20 Z990 20),(R u20 Z990 20)⟩,⟨Z1899,(R Z5575 u124 124),Z1899,Z1899⟩,⟨Z2664,(R Z6747 u74 74),Z2664,Z2664⟩⟩,⟨⟨(R u86 Z285 86),Z3827,Z7393,(R u86 Z285 86)⟩,⟨Z1273,Z4845,Z1273,Z1273⟩,⟨(R Z2133 u106 106),Z5717,(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨Z2859,Z6882,Z2859,Z2859⟩⟩,⟨⟨(R u79 Z551 79),Z4160,(R (R Z7653 u40 40) u104 104),(R u79 Z551 79)⟩,⟨(R u76 Z1426 76),(R Z5136 u124 124),(R u76 Z1426 76),(R u76 Z1426 76)⟩,⟨Z2318,(R Z5858 u124 124),Z2318,Z2318⟩,⟨Z3092,(R (R (R (R Z7046 u40 40) u74 74) u82 82) u104 104),Z3092,Z3092⟩⟩,⟨⟨(R u15 Z739 15),(R Z4468 u126 126),Z7762,(R u15 Z739 15)⟩,⟨(R Z1759 u106 106),Z5469,(R Z1759 u106 106),(R Z1759 u106 106)⟩,⟨Z2499,Z6310,Z2499,Z2499⟩,⟨(R u127 Z3300 127),(R Z7169 u74 74),(R u127 Z3300 127),(R u127 Z3300 127)⟩⟩⟩,⟨⟨⟨(R (R Z87 u74 74) u82 82),Z3652,(R Z7292 u82 82),(R (R Z87 u74 74) u82 82)⟩,⟨Z1075,Z4710,Z1075,Z1075⟩,⟨Z1933,Z5600,Z1933,Z1933⟩,⟨(R u49 Z2707 49),Z6774,(R u49 Z2707 49),(R u49 Z2707 49)⟩⟩,⟨⟨(R u79 Z331 79),Z3874,(R (R Z7471 u40 40) u104 104),(R u79 Z331 79)⟩,⟨Z1298,Z4864,Z1298,Z1298⟩,⟨(R u42 Z2150 42),(R Z5742 u126 126),(R u42 Z2150 42),(R u42 Z2150 42)⟩,⟨(R u49 Z2921 49),Z6919,(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨(R u76 (R Z617 u74 74) 76),Z4326,(R Z7688 u94 94),(R u76 (R Z617 u74 74) 76)⟩,⟨(R Z1496 u94 94),Z5154,(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨Z2347,Z5994,Z2347,Z2347⟩,⟨(R u127 Z3165 127),(R Z7066 u74 74),(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R u15 Z761 15),Z4517,(R (R Z7798 u40 40) u104 104),(R u15 Z761 15)⟩,⟨Z1800,Z5509,Z1800,Z1800⟩,⟨(R u113 Z2530 113),Z6538,(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3394,(R (R (R Z7195 u40 40) u82 82) u104 104),Z3394,Z3394⟩⟩⟩,⟨⟨⟨(R u20 Z153 20),Z3704,(R Z7332 u94 94),(R u20 Z153 20)⟩,⟨(R u88 Z1162 88),Z4759,(R u88 Z1162 88),(R u88 Z1162 88)⟩,⟨Z1969,(R Z5650 u124 124),Z1969,Z1969⟩,⟨Z2765,Z6825,Z2765,Z2765⟩⟩,⟨⟨(R (R Z378 u24 24) u40 40),Z3980,Z7592,(R (R Z378 u24 24) u40 40)⟩,⟨(R (R Z1337 u74 74) u94 94),(R Z4902 u126 126),(R (R Z1337 u74 74) u94 94),(R (R Z1337 u74 74) u94 94)⟩,⟨Z2217,(R Z5759 u124 124),Z2217,Z2217⟩,⟨(R u42 Z2977 42),(R Z6989 u94 94),(R u42 Z2977 42),(R u42 Z2977 42)⟩⟩,⟨⟨(R u79 Z660 79),(R Z4368 u126 126),(R (R (R Z7716 u40 40) u94 94) u104 104),(R u79 Z660 79)⟩,⟨(R Z1526 u22 22),(R Z5185 u124 124),(R Z1526 u22 22),(R Z1526 u22 22)⟩,⟨Z2364,(R (R Z6075 u40 40) u104 104),Z2364,Z2364⟩,⟨(R u63 Z3235 63),(R (R Z7118 u74 74) u94 94),(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨(R u49 (R u1 Z827 1) 49),Z4543,(R (R Z7824 u40 40) u104 104),(R u49 (R u1 Z827 1) 49)⟩,⟨Z1832,(R Z5531 u126 126),Z1832,Z1832⟩,⟨(R u49 Z2547 49),(R (R Z6630 u40 40) u104 104),(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3493,(R Z7234 u82 82),Z3493,Z3493⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3561,(R Z7256 u82 82),(R u65 Z19 65)⟩,⟨(R Z966 u84 84),Z4608,Z7850,(R Z966 u84 84)⟩,⟨Z1868,Z5555,Z1868,Z1868⟩,⟨(R u113 Z2624 113),(R (R Z6724 u40 40) u104 104),(R u113 Z2624 113),(R u113 Z2624 113)⟩⟩,⟨⟨(R u65 Z239 65),Z3765,(R (R Z7370 u40 40) u104 104),(R u65 Z239 65)⟩,⟨Z1251,Z4817,Z1251,Z1251⟩,⟨Z2029,(R Z5704 u126 126),Z2029,Z2029⟩,⟨(R u63 Z2824 63),(R (R Z6865 u40 40) u104 104),(R u63 Z2824 63),(R u63 Z2824 63)⟩⟩,⟨⟨Z465,Z4132,(R Z7638 u94 94),Z465⟩,⟨Z1395,Z5112,Z1395,Z1395⟩,⟨(R u42 Z2256 42),Z5807,(R u42 Z2256 42),(R u42 Z2256 42)⟩,⟨(R u127 Z3056 127),Z7026,(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R Z719 u74 74),Z4426,(R (R Z7750 u40 40) u104 104),(R Z719 u74 74)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5446,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u127 (R u79 Z2443 79) 127),(R Z6194 u82 82),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨(R u63 Z3265 63),(R (R (R Z7154 u40 40) u74 74) u104 104),(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3618,(R Z7279 u82 82),(R u1 Z37 1)⟩,⟨(R (R u20 Z996 20) u24 24),Z4676,(R (R u20 Z996 20) u24 24),(R (R u20 Z996 20) u24 24)⟩,⟨Z1911,(R Z5579 u124 124),Z1911,Z1911⟩,⟨Z2668,(R (R Z6753 u82 82) u94 94),Z2668,Z2668⟩⟩,⟨⟨(R u86 Z290 86),Z3831,(R (R Z7427 u40 40) u104 104),(R u86 Z290 86)⟩,⟨Z1285,Z4850,Z1285,Z1285⟩,⟨(R u42 Z2138 42),Z5722,(R u42 Z2138 42),(R u42 Z2138 42)⟩,⟨(R (R Z2883 u24 24) u40 40),(R Z6893 u74 74),(R (R Z2883 u24 24) u40 40),(R (R Z2883 u24 24) u40 40)⟩⟩,⟨⟨(R u76 Z599 76),Z4174,(R (R Z7669 u40 40) u104 104),(R u76 Z599 76)⟩,⟨Z1452,Z5140,Z1452,Z1452⟩,⟨Z2327,(R Z5866 u124 124),Z2327,Z2327⟩,⟨Z3096,(R (R Z7050 u74 74) u82 82),Z3096,Z3096⟩⟩,⟨⟨(R u79 Z744 79),Z4476,Z7766,(R u79 Z744 79)⟩,⟨(R Z1763 u106 106),Z5478,(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨(R Z2504 u104 104),Z6346,(R Z2504 u104 104),(R Z2504 u104 104)⟩,⟨Z3320,(R Z7175 u82 82),Z3320,Z3320⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3660,Z7299,(R u65 Z115 65)⟩,⟨(R (R u86 (R Z1127 u82 82) 86) u94 94),(R Z4720 u126 126),(R (R u86 (R Z1127 u82 82) 86) u94 94),(R (R u86 (R Z1127 u82 82) 86) u94 94)⟩,⟨Z1943,Z5605,Z1943,Z1943⟩,⟨(R u113 Z2731 113),Z6778,(R u113 Z2731 113),(R u113 Z2731 113)⟩⟩,⟨⟨(R u79 Z341 79),Z3879,Z7485,(R u79 Z341 79)⟩,⟨Z1302,Z4873,Z1302,Z1302⟩,⟨(R u42 Z2154 42),(R Z5746 u126 126),(R u42 Z2154 42),(R u42 Z2154 42)⟩,⟨(R u113 Z2946 113),Z6924,(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨(R u15 Z621 15),Z4336,(R Z7693 u94 94),(R u15 Z621 15)⟩,⟨Z1503,Z5159,Z1503,Z1503⟩,⟨Z2351,Z6006,Z2351,Z2351⟩,⟨Z3194,(R (R Z7096 u74 74) u94 94),Z3194,Z3194⟩⟩,⟨⟨(R u15 Z768 15),Z4522,(R (R Z7802 u40 40) u104 104),(R u15 Z768 15)⟩,⟨Z1812,Z5515,Z1812,Z1812⟩,⟨(R u113 Z2534 113),Z6546,(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3418,(R Z7217 u82 82),Z3418,Z3418⟩⟩⟩,⟨⟨⟨(R u76 Z178 76),Z3719,Z7339,(R u76 Z178 76)⟩,⟨Z1181,Z4764,Z1181,Z1181⟩,⟨(R Z1973 u104 104),Z5655,(R Z1973 u104 104),(R Z1973 u104 104)⟩,⟨(R Z2777 u22 22),(R Z6831 u94 94),(R Z2777 u22 22),(R Z2777 u22 22)⟩⟩,⟨⟨(R u88 Z391 88),Z4005,(R (R Z7605 u40 40) u104 104),(R u88 Z391 88)⟩,⟨Z1341,Z5091,Z1341,Z1341⟩,⟨Z2224,(R Z5767 u126 126),Z2224,Z2224⟩,⟨(R u42 Z2982 42),Z6997,(R u42 Z2982 42),(R u42 Z2982 42)⟩⟩,⟨⟨Z679,Z4378,(R Z7722 u94 94),Z679⟩,⟨(R u63 (R u15 Z1573 15) 63),(R Z5190 u124 124),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨Z2368,Z6094,Z2368,Z2368⟩,⟨(R u63 Z3244 63),(R (R Z7125 u74 74) u94 94),(R u63 Z3244 63),(R u63 Z3244 63)⟩⟩,⟨⟨(R u113 (R u65 Z856 65) 113),(R Z4547 u124 124),(R (R Z7828 u40 40) u104 104),(R u113 (R u65 Z856 65) 113)⟩,⟨(R Z1841 u40 40),Z5536,(R Z1841 u40 40),(R Z1841 u40 40)⟩,⟨(R u49 Z2551 49),(R (R Z6635 u40 40) u104 104),(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨Z3510,(R (R Z7238 u82 82) u94 94),Z3510,Z3510⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3575,(R Z7262 u82 82),(R u65 Z23 65)⟩,⟨(R u20 Z973 20),(R Z4616 u124 124),(R u20 Z973 20),(R u20 Z973 20)⟩,⟨Z1873,Z5560,Z1873,Z1873⟩,⟨(R u113 Z2635 113),(R Z6732 u74 74),(R u113 Z2635 113),(R u113 Z2635 113)⟩⟩,⟨⟨Z262,Z3773,(R (R Z7379 u40 40) u104 104),Z262⟩,⟨Z1259,(R Z4825 u126 126),Z1259,Z1259⟩,⟨(R u42 Z2089 42),Z5708,(R u42 Z2089 42),(R u42 Z2089 42)⟩,⟨(R u127 Z2840 127),Z6870,(R u127 Z2840 127),(R u127 Z2840 127)⟩⟩,⟨⟨Z512,Z4140,(R Z7642 u94 94),Z512⟩,⟨Z1401,Z5117,Z1401,Z1401⟩,⟨(R u76 Z2277 76),(R Z5814 u124 124),(R u76 Z2277 76),(R u76 Z2277 76)⟩,⟨(R u127 Z3063 127),Z7031,(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R (R Z723 u74 74) u94 94),Z4440,Z7754,(R (R Z723 u74 74) u94 94)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5455,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R Z2475 u40 40),(R (R (R Z6206 u40 40) u82 82) u104 104),(R Z2475 u40 40),(R Z2475 u40 40)⟩,⟨(R u63 Z3269 63),(R Z7158 u74 74),(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3633,(R Z7284 u82 82),(R u1 Z41 1)⟩,⟨(R Z1046 u22 22),(R Z4690 u126 126),(R Z1046 u22 22),(R Z1046 u22 22)⟩,⟨Z1920,(R Z5583 u126 126),Z1920,Z1920⟩,⟨(R (R Z2695 u84 84) u124 124),(R Z6759 u82 82),(R (R Z2695 u84 84) u124 124),(R (R Z2695 u84 84) u124 124)⟩⟩,⟨⟨Z300,Z3859,(R (R Z7446 u40 40) u104 104),Z300⟩,⟨Z1289,Z4855,Z1289,Z1289⟩,⟨(R u42 Z2142 42),Z5728,(R u42 Z2142 42),(R u42 Z2142 42)⟩,⟨(R u88 Z2892 88),(R Z6901 u82 82),(R u88 Z2892 88),(R u88 Z2892 88)⟩⟩,⟨⟨(R u76 Z609 76),(R Z4182 u124 124),Z7673,(R u76 Z609 76)⟩,⟨Z1471,Z5145,Z1471,Z1471⟩,⟨Z2331,(R (R Z5871 u124 124) u126 126),Z2331,Z2331⟩,⟨(R u63 Z3126 63),(R (R Z7057 u74 74) u94 94),(R u63 Z3126 63),(R u63 Z3126 63)⟩⟩,⟨⟨(R u79 Z748 79),Z4498,(R (R Z7776 u40 40) u104 104),(R u79 Z748 79)⟩,⟨Z1786,(R Z5487 u126 126),Z1786,Z1786⟩,⟨(R u49 Z2514 49),Z6454,(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨Z3326,(R (R (R Z7181 u40 40) u82 82) u104 104),Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3668,Z7305,(R u65 Z126 65)⟩,⟨(R Z1150 u24 24),(R (R Z4730 u124 124) u126 126),(R Z1150 u24 24),(R Z1150 u24 24)⟩,⟨(R Z1950 u40 40),Z5613,(R Z1950 u40 40),(R Z1950 u40 40)⟩,⟨(R u113 Z2739 113),(R (R Z6811 u40 40) u104 104),(R u113 Z2739 113),(R u113 Z2739 113)⟩⟩,⟨⟨Z349,Z3883,Z7575,Z349⟩,⟨Z1306,Z4890,Z1306,Z1306⟩,⟨(R u42 Z2161 42),(R Z5750 u124 124),(R u42 Z2161 42),(R u42 Z2161 42)⟩,⟨(R u113 Z2955 113),(R Z6935 u94 94),(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R u79 Z645 79),Z4352,(R (R (R Z7698 u40 40) u94 94) u104 104),(R u79 Z645 79)⟩,⟨Z1510,(R Z5163 u124 124),Z1510,Z1510⟩,⟨(R u42 Z2355 42),Z6026,(R u42 Z2355 42),(R u42 Z2355 42)⟩,⟨Z3198,(R Z7104 u74 74),Z3198,Z3198⟩⟩,⟨⟨(R u79 Z788 79),Z4534,Z7813,(R u79 Z788 79)⟩,⟨Z1817,(R Z5520 u126 126),Z1817,Z1817⟩,⟨(R u113 Z2538 113),Z6564,(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨Z3454,(R Z7223 u82 82),Z3454,Z3454⟩⟩⟩,⟨⟨⟨Z194,Z3737,(R Z7345 u94 94),Z194⟩,⟨(R u88 Z1217 88),Z4799,(R u88 Z1217 88),(R u88 Z1217 88)⟩,⟨Z1977,Z5660,Z1977,Z1977⟩,⟨(R u86 Z2789 86),(R Z6836 u94 94),(R u86 Z2789 86),(R u86 Z2789 86)⟩⟩,⟨⟨(R u1 Z408 1),Z4014,(R (R Z7613 u40 40) u104 104),(R u1 Z408 1)⟩,⟨Z1370,Z5098,Z1370,Z1370⟩,⟨Z2238,(R Z5778 u126 126),Z2238,Z2238⟩,⟨(R (R Z3013 u124 124) u126 126),(R (R Z7002 u40 40) u104 104),(R (R Z3013 u124 124) u126 126),(R (R Z3013 u124 124) u126 126)⟩⟩,⟨⟨Z689,Z4405,(R Z7727 u94 94),Z689⟩,⟨(R u127 (R u79 Z1599 79) 127),Z5420,(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨Z2389,(R (R Z6126 u74 74) u94 94),Z2389,Z2389⟩,⟨(R u127 Z3250 127),(R Z7131 u74 74),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨Z917,Z4554,(R (R Z7832 u40 40) u104 104),Z917⟩,⟨Z1847,(R Z5540 u124 124),Z1847,Z1847⟩,⟨(R u113 Z2572 113),(R (R Z6643 u40 40) u104 104),(R u113 Z2572 113),(R u113 Z2572 113)⟩,⟨Z3517,(R (R Z7244 u82 82) u94 94),Z3517,Z3517⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3598,(R Z7270 u82 82),(R u65 Z27 65)⟩,⟨(R u20 Z980 20),Z4632,(R u20 Z980 20),(R u20 Z980 20)⟩,⟨Z1893,(R Z5565 u126 126),Z1893,Z1893⟩,⟨(R u20 Z2654 20),(R (R (R Z6741 u40 40) u74 74) u104 104),(R u20 Z2654 20),(R u20 Z2654 20)⟩⟩,⟨⟨(R u86 Z276 86),Z3813,Z7387,(R u86 Z276 86)⟩,⟨Z1265,(R Z4836 u124 124),Z1265,Z1265⟩,⟨Z2125,Z5713,Z2125,Z2125⟩,⟨(R u127 Z2849 127),Z6875,(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨(R u79 (R u76 Z543 76) 79),Z4150,Z7648,(R u79 (R u76 Z543 76) 79)⟩,⟨(R u20 Z1409 20),Z5128,(R u20 Z1409 20),(R u20 Z1409 20)⟩,⟨Z2300,(R Z5833 u124 124),Z2300,Z2300⟩,⟨Z3085,(R (R Z7037 u74 74) u82 82),Z3085,Z3085⟩⟩,⟨⟨(R u15 Z730 15),Z4454,Z7758,(R u15 Z730 15)⟩,⟨(R u42 Z1723 42),Z5461,(R u42 Z1723 42),(R u42 Z1723 42)⟩,⟨(R Z2479 u40 40),(R Z6222 u82 82),(R Z2479 u40 40),(R Z2479 u40 40)⟩,⟨(R u63 Z3273 63),(R Z7163 u74 74),(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3642,(R Z7288 u82 82),(R u1 Z45 1)⟩,⟨(R u86 Z1053 86),(R Z4703 u124 124),(R u86 Z1053 86),(R u86 Z1053 86)⟩,⟨Z1929,Z5589,Z1929,Z1929⟩,⟨(R (R Z2699 u84 84) u124 124),(R Z6763 u82 82),(R (R Z2699 u84 84) u124 124),(R (R Z2699 u84 84) u124 124)⟩⟩,⟨⟨(R u15 Z309 15),Z3863,Z7467,(R u15 Z309 15)⟩,⟨Z1294,Z4859,Z1294,Z1294⟩,⟨(R u42 Z2146 42),Z5738,(R u42 Z2146 42),(R u42 Z2146 42)⟩,⟨(R Z2906 u104 104),(R (R (R Z6910 u40 40) u82 82) u104 104),(R Z2906 u104 104),(R Z2906 u104 104)⟩⟩,⟨⟨(R u76 (R Z613 u74 74) 76),Z4314,Z7681,(R u76 (R Z613 u74 74) 76)⟩,⟨Z1492,Z5149,Z1492,Z1492⟩,⟨Z2342,Z5970,Z2342,Z2342⟩,⟨(R u63 Z3140 63),(R Z7062 u74 74),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R u79 Z752 79),(R Z4510 u126 126),(R (R Z7781 u40 40) u104 104),(R u79 Z752 79)⟩,⟨Z1796,(R Z5504 u124 124),Z1796,Z1796⟩,⟨(R u113 Z2526 113),(R (R (R Z6506 u40 40) u94 94) u104 104),(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨Z3378,(R Z7186 u82 82),Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3682,Z7324,(R u65 Z130 65)⟩,⟨(R u88 Z1156 88),Z4755,(R u88 Z1156 88),(R u88 Z1156 88)⟩,⟨Z1958,(R Z5623 u124 124),Z1958,Z1958⟩,⟨Z2750,Z6817,Z2750,Z2750⟩⟩,⟨⟨(R Z374 u24 24),Z3927,(R Z7585 u94 94),(R Z374 u24 24)⟩,⟨Z1314,Z4898,Z1314,Z1314⟩,⟨Z2210,Z5755,Z2210,Z2210⟩,⟨Z2965,Z6979,Z2965,Z2965⟩⟩,⟨⟨(R u79 Z656 79),Z4360,(R (R (R Z7712 u40 40) u94 94) u104 104),(R u79 Z656 79)⟩,⟨Z1519,(R Z5171 u126 126),Z1519,Z1519⟩,⟨(R u42 Z2360 42),Z6050,(R u42 Z2360 42),(R u42 Z2360 42)⟩,⟨Z3203,(R Z7112 u74 74),Z3203,Z3203⟩⟩,⟨⟨(R u79 Z793 79),Z4539,(R (R Z7820 u40 40) u104 104),(R u79 Z793 79)⟩,⟨Z1822,Z5526,Z1822,Z1822⟩,⟨(R u49 Z2543 49),(R (R Z6603 u40 40) u104 104),(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨Z3460,(R Z7228 u82 82),Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R u65 Z221 65),Z3756,(R Z7350 u94 94),(R u65 Z221 65)⟩,⟨(R u88 (R u86 Z1224 86) 88),Z4809,(R u88 (R u86 Z1224 86) 88),(R u88 (R u86 Z1224 86) 88)⟩,⟨(R Z2002 u40 40),Z5668,(R Z2002 u40 40),(R Z2002 u40 40)⟩,⟨(R Z2800 u126 126),Z6842,(R Z2800 u126 126),(R Z2800 u126 126)⟩⟩,⟨⟨(R u1 Z424 1),Z4032,(R (R Z7617 u40 40) u104 104),(R u1 Z424 1)⟩,⟨Z1381,Z5102,Z1381,Z1381⟩,⟨(R u42 Z2243 42),(R Z5784 u124 124),(R u42 Z2243 42),(R u42 Z2243 42)⟩,⟨(R (R (R Z3017 u106 106) u124 124) u126 126),Z7014,(R (R (R Z3017 u106 106) u124 124) u126 126),(R (R (R Z3017 u106 106) u124 124) u126 126)⟩⟩,⟨⟨Z693,Z4411,(R (R Z7734 u40 40) u104 104),Z693⟩,⟨Z1629,Z5428,Z1629,Z1629⟩,⟨(R Z2398 u126 126),(R (R (R Z6143 u40 40) u74 74) u104 104),(R Z2398 u126 126),(R Z2398 u126 126)⟩,⟨(R u127 Z3255 127),(R Z7135 u74 74),(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨Z934,Z4576,Z7837,Z934⟩,⟨Z1854,Z5545,Z1854,Z1854⟩,⟨Z2594,(R (R Z6650 u40 40) u104 104),Z2594,Z2594⟩,⟨Z3525,(R Z7248 u82 82),Z3525,Z3525⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3553,(R Z7253 u82 82),(R u1 Z9 1)⟩,⟨Z963,Z4592,Z7845,Z963⟩,⟨(R Z1865 u104 104),Z5551,(R Z1865 u104 104),(R Z1865 u104 104)⟩,⟨(R u113 Z2621 113),(R Z6714 u82 82),(R u113 Z2621 113),(R u113 Z2621 113)⟩⟩,⟨⟨(R u65 Z233 65),Z3762,Z7359,(R u65 Z233 65)⟩,⟨Z1239,Z4814,Z1239,Z1239⟩,⟨(R Z2025 u104 104),(R Z5679 u126 126),(R Z2025 u104 104),(R Z2025 u104 104)⟩,⟨(R u63 Z2815 63),Z6861,(R u63 Z2815 63),(R u63 Z2815 63)⟩⟩,⟨⟨(R u65 Z450 65),(R Z4046 u126 126),Z7629,(R u65 Z450 65)⟩,⟨Z1392,Z5107,Z1392,Z1392⟩,⟨Z2250,Z5803,Z2250,Z2250⟩,⟨(R u63 Z3025 63),(R (R Z7020 u40 40) u104 104),(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨Z706,(R Z4419 u126 126),Z7746,Z706⟩,⟨(R Z1655 u94 94),Z5440,(R Z1655 u94 94),(R Z1655 u94 94)⟩,⟨(R u63 (R u15 Z2420 15) 63),(R Z6182 u82 82),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨(R u127 Z3261 127),(R Z7150 u74 74),(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3615,(R (R (R Z7276 u40 40) u82 82) u104 104),(R u65 Z32 65)⟩,⟨(R (R u20 Z992 20) u24 24),(R Z4644 u124 124),(R (R u20 Z992 20) u24 24),(R (R u20 Z992 20) u24 24)⟩,⟨Z1901,(R Z5576 u126 126),Z1901,Z1901⟩,⟨(R u20 Z2665 20),(R Z6748 u82 82),(R u20 Z2665 20),(R u20 Z2665 20)⟩⟩,⟨⟨(R u86 Z287 86),Z3828,Z7394,(R u86 Z287 86)⟩,⟨Z1274,(R Z4847 u124 124),Z1274,Z1274⟩,⟨(R Z2134 u106 106),Z5719,(R Z2134 u106 106),(R Z2134 u106 106)⟩,⟨(R Z2880 u40 40),(R (R Z6884 u74 74) u82 82),(R Z2880 u40 40),(R Z2880 u40 40)⟩⟩,⟨⟨(R u79 Z555 79),Z4166,(R (R Z7660 u40 40) u104 104),(R u79 Z555 79)⟩,⟨(R u76 Z1432 76),(R Z5137 u126 126),(R u76 Z1432 76),(R u76 Z1432 76)⟩,⟨Z2319,(R Z5860 u124 124),Z2319,Z2319⟩,⟨Z3093,(R (R Z7047 u74 74) u82 82),Z3093,Z3093⟩⟩,⟨⟨(R u15 Z741 15),Z4470,Z7763,(R u15 Z741 15)⟩,⟨(R Z1760 u106 106),(R Z5471 u124 124),(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨(R Z2501 u104 104),(R (R Z6322 u40 40) u104 104),(R Z2501 u104 104),(R Z2501 u104 104)⟩,⟨(R (R Z3316 u124 124) u126 126),(R Z7170 u74 74),(R (R Z3316 u124 124) u126 126),(R (R Z3316 u124 124) u126 126)⟩⟩⟩,⟨⟨⟨Z88,Z3654,Z7294,Z88⟩,⟨(R u88 (R u86 Z1105 86) 88),Z4712,(R u88 (R u86 Z1105 86) 88),(R u88 (R u86 Z1105 86) 88)⟩,⟨Z1934,Z5602,Z1934,Z1934⟩,⟨(R u49 Z2712 49),Z6775,(R u49 Z2712 49),(R u49 Z2712 49)⟩⟩,⟨⟨(R u79 Z334 79),Z3875,(R (R Z7472 u40 40) u104 104),(R u79 Z334 79)⟩,⟨Z1299,Z4865,Z1299,Z1299⟩,⟨(R u42 Z2151 42),Z5743,(R u42 Z2151 42),(R u42 Z2151 42)⟩,⟨(R u49 Z2932 49),Z6920,(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨Z618,Z4328,(R (R (R Z7690 u40 40) u94 94) u104 104),Z618⟩,⟨(R Z1497 u94 94),(R Z5155 u124 124),(R Z1497 u94 94),(R Z1497 u94 94)⟩,⟨Z2348,Z5998,Z2348,Z2348⟩,⟨(R u127 Z3166 127),(R Z7067 u74 74),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R u15 Z762 15),Z4518,(R (R Z7799 u40 40) u104 104),(R u15 Z762 15)⟩,⟨Z1808,Z5510,Z1808,Z1808⟩,⟨(R u113 Z2531 113),(R (R Z6542 u40 40) u104 104),(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3395,(R Z7197 u82 82),Z3395,Z3395⟩⟩⟩,⟨⟨⟨(R u20 Z160 20),Z3710,Z7333,(R u20 Z160 20)⟩,⟨(R u88 Z1165 88),Z4760,(R u88 Z1165 88),(R u88 Z1165 88)⟩,⟨Z1970,(R (R Z5652 u124 124) u126 126),Z1970,Z1970⟩,⟨Z2767,Z6826,Z2767,Z2767⟩⟩,⟨⟨(R (R Z379 u24 24) u40 40),Z3990,Z7595,(R (R Z379 u24 24) u40 40)⟩,⟨(R (R Z1338 u74 74) u82 82),(R (R Z4903 u124 124) u126 126),(R (R Z1338 u74 74) u82 82),(R (R Z1338 u74 74) u82 82)⟩,⟨Z2218,(R Z5760 u126 126),Z2218,Z2218⟩,⟨Z2978,Z6993,Z2978,Z2978⟩⟩,⟨⟨Z669,Z4370,(R (R (R Z7717 u40 40) u94 94) u104 104),Z669⟩,⟨(R u63 (R u15 Z1563 15) 63),(R Z5186 u126 126),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u42 Z2365 42),(R (R Z6076 u40 40) u104 104),(R u42 Z2365 42),(R u42 Z2365 42)⟩,⟨(R u63 Z3237 63),(R (R (R (R Z7121 u40 40) u74 74) u94 94) u104 104),(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨(R u49 (R u1 Z830 1) 49),Z4544,(R (R Z7825 u40 40) u104 104),(R u49 (R u1 Z830 1) 49)⟩,⟨Z1833,Z5532,Z1833,Z1833⟩,⟨(R u49 Z2548 49),(R (R Z6631 u40 40) u104 104),(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨Z3495,(R Z7235 u82 82),Z3495,Z3495⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3563,(R (R (R Z7258 u40 40) u82 82) u104 104),(R u65 Z20 65)⟩,⟨(R Z967 u84 84),Z4610,Z7851,(R Z967 u84 84)⟩,⟨(R Z1869 u104 104),Z5556,(R Z1869 u104 104),(R Z1869 u104 104)⟩,⟨(R u113 Z2632 113),Z6727,(R u113 Z2632 113),(R u113 Z2632 113)⟩⟩,⟨⟨Z244,Z3767,Z7371,Z244⟩,⟨Z1254,Z4822,Z1254,Z1254⟩,⟨Z2083,(R Z5705 u124 124),Z2083,Z2083⟩,⟨(R u63 Z2826 63),(R (R Z6866 u40 40) u104 104),(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨Z476,Z4134,(R Z7639 u94 94),Z476⟩,⟨(R u20 Z1396 20),(R Z5113 u124 124),(R u20 Z1396 20),(R u20 Z1396 20)⟩,⟨Z2259,(R Z5810 u126 126),Z2259,Z2259⟩,⟨(R u127 Z3057 127),Z7027,(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R (R Z720 u74 74) u94 94),Z4428,(R (R Z7751 u40 40) u104 104),(R (R Z720 u74 74) u94 94)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5450,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u127 (R u79 Z2446 79) 127),(R Z6198 u82 82),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨(R u63 Z3266 63),(R (R (R Z7155 u40 40) u74 74) u104 104),(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3619,(R Z7280 u82 82),(R u1 Z38 1)⟩,⟨Z1023,Z4678,Z1023,Z1023⟩,⟨Z1912,(R Z5580 u126 126),Z1912,Z1912⟩,⟨Z2679,(R Z6754 u82 82),Z2679,Z2679⟩⟩,⟨⟨(R u86 Z292 86),Z3832,(R Z7436 u94 94),(R u86 Z292 86)⟩,⟨Z1286,Z4851,Z1286,Z1286⟩,⟨(R u42 Z2139 42),(R Z5723 u124 124),(R u42 Z2139 42),(R u42 Z2139 42)⟩,⟨(R (R Z2884 u24 24) u40 40),(R (R (R Z6894 u40 40) u74 74) u104 104),(R (R Z2884 u24 24) u40 40),(R (R Z2884 u24 24) u40 40)⟩⟩,⟨⟨(R u76 Z600 76),Z4176,(R (R Z7670 u40 40) u104 104),(R u76 Z600 76)⟩,⟨Z1455,Z5142,Z1455,Z1455⟩,⟨Z2328,(R (R Z5868 u124 124) u126 126),Z2328,Z2328⟩,⟨Z3097,(R (R Z7051 u74 74) u82 82),Z3097,Z3097⟩⟩,⟨⟨(R u79 Z745 79),Z4478,Z7767,(R u79 Z745 79)⟩,⟨Z1765,(R Z5479 u124 124),Z1765,Z1765⟩,⟨(R Z2505 u104 104),Z6410,(R Z2505 u104 104),(R Z2505 u104 104)⟩,⟨Z3321,(R (R Z7177 u82 82) u94 94),Z3321,Z3321⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3661,(R (R Z7300 u40 40) u104 104),(R u65 Z116 65)⟩,⟨Z1129,(R Z4724 u124 124),Z1129,Z1129⟩,⟨Z1944,(R Z5606 u124 124),Z1944,Z1944⟩,⟨(R u113 Z2732 113),(R (R Z6786 u40 40) u104 104),(R u113 Z2732 113),(R u113 Z2732 113)⟩⟩,⟨⟨(R u79 Z343 79),Z3880,(R Z7567 u94 94),(R u79 Z343 79)⟩,⟨Z1303,(R Z4874 u124 124),Z1303,Z1303⟩,⟨(R u42 Z2155 42),Z5747,(R u42 Z2155 42),(R u42 Z2155 42)⟩,⟨(R u113 Z2947 113),(R (R Z6925 u40 40) u104 104),(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨(R u15 Z622 15),Z4338,(R Z7694 u94 94),(R u15 Z622 15)⟩,⟨Z1504,Z5160,Z1504,Z1504⟩,⟨Z2352,Z6014,Z2352,Z2352⟩,⟨Z3195,(R Z7097 u74 74),Z3195,Z3195⟩⟩,⟨⟨(R u79 (R u76 Z785 76) 79),Z4524,Z7807,(R u79 (R u76 Z785 76) 79)⟩,⟨Z1813,Z5517,Z1813,Z1813⟩,⟨(R u113 Z2535 113),Z6554,(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨Z3420,(R Z7219 u82 82),Z3420,Z3420⟩⟩⟩,⟨⟨⟨(R u76 Z182 76),Z3722,Z7341,(R u76 Z182 76)⟩,⟨(R u88 (R u86 Z1210 86) 88),Z4765,(R u88 (R u86 Z1210 86) 88),(R u88 (R u86 Z1210 86) 88)⟩,⟨(R Z1974 u104 104),Z5657,(R Z1974 u104 104),(R Z1974 u104 104)⟩,⟨(R Z2778 u22 22),(R (R (R Z6832 u40 40) u94 94) u104 104),(R Z2778 u22 22),(R Z2778 u22 22)⟩⟩,⟨⟨(R u88 Z393 88),Z4006,Z7607,(R u88 Z393 88)⟩,⟨Z1364,Z5092,Z1364,Z1364⟩,⟨Z2229,Z5775,Z2229,Z2229⟩,⟨Z2983,Z6998,Z2983,Z2983⟩⟩,⟨⟨Z683,Z4388,(R Z7723 u94 94),Z683⟩,⟨(R u127 (R u79 Z1589 79) 127),(R Z5191 u126 126),(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨Z2376,Z6096,Z2376,Z2376⟩,⟨(R u63 Z3247 63),(R (R Z7127 u74 74) u94 94),(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨(R u113 (R u65 Z857 65) 113),(R Z4548 u124 124),(R (R Z7829 u40 40) u104 104),(R u113 (R u65 Z857 65) 113)⟩,⟨(R Z1843 u40 40),Z5537,(R Z1843 u40 40),(R Z1843 u40 40)⟩,⟨(R u113 Z2568 113),(R (R Z6639 u40 40) u104 104),(R u113 Z2568 113),(R u113 Z2568 113)⟩,⟨Z3512,(R (R Z7240 u82 82) u94 94),Z3512,Z3512⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3589,(R (R (R Z7265 u40 40) u82 82) u104 104),(R u65 Z24 65)⟩,⟨(R u20 Z974 20),(R Z4618 u126 126),(R u20 Z974 20),(R u20 Z974 20)⟩,⟨Z1874,Z5562,Z1874,Z1874⟩,⟨(R u113 Z2636 113),(R Z6735 u74 74),(R u113 Z2636 113),(R u113 Z2636 113)⟩⟩,⟨⟨(R Z268 u22 22),Z3774,(R (R Z7380 u40 40) u104 104),(R Z268 u22 22)⟩,⟨Z1260,Z4827,Z1260,Z1260⟩,⟨(R u42 Z2090 42),Z5709,(R u42 Z2090 42),(R u42 Z2090 42)⟩,⟨(R u127 Z2841 127),Z6871,(R u127 Z2841 127),(R u127 Z2841 127)⟩⟩,⟨⟨(R u15 Z525 15),Z4142,(R (R Z7645 u40 40) u104 104),(R u15 Z525 15)⟩,⟨(R u20 Z1403 20),Z5118,(R u20 Z1403 20),(R u20 Z1403 20)⟩,⟨(R u76 Z2286 76),(R Z5815 u126 126),(R u76 Z2286 76),(R u76 Z2286 76)⟩,⟨(R Z3068 u124 124),Z7032,(R Z3068 u124 124),(R Z3068 u124 124)⟩⟩,⟨⟨(R u15 Z726 15),Z4448,Z7755,(R u15 Z726 15)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5458,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R Z2476 u40 40),(R (R (R Z6207 u40 40) u82 82) u104 104),(R Z2476 u40 40),(R Z2476 u40 40)⟩,⟨(R u63 Z3270 63),(R Z7159 u74 74),(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3635,(R Z7285 u82 82),(R u1 Z42 1)⟩,⟨(R Z1048 u22 22),(R Z4692 u126 126),(R Z1048 u22 22),(R Z1048 u22 22)⟩,⟨Z1922,(R Z5584 u124 124),Z1922,Z1922⟩,⟨(R Z2696 u84 84),(R Z6760 u82 82),(R Z2696 u84 84),(R Z2696 u84 84)⟩⟩,⟨⟨(R u15 Z302 15),Z3860,Z7448,(R u15 Z302 15)⟩,⟨Z1290,Z4856,Z1290,Z1290⟩,⟨(R u42 Z2143 42),Z5729,(R u42 Z2143 42),(R u42 Z2143 42)⟩,⟨(R u88 Z2898 88),(R Z6905 u82 82),(R u88 Z2898 88),(R u88 Z2898 88)⟩⟩,⟨⟨(R u76 Z610 76),(R Z4184 u124 124),Z7675,(R u76 Z610 76)⟩,⟨Z1473,(R Z5146 u124 124),Z1473,Z1473⟩,⟨Z2338,(R (R Z5872 u124 124) u126 126),Z2338,Z2338⟩,⟨(R u63 Z3127 63),(R Z7058 u74 74),(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R u79 Z749 79),Z4502,(R (R Z7777 u40 40) u104 104),(R u79 Z749 79)⟩,⟨Z1787,(R Z5498 u126 126),Z1787,Z1787⟩,⟨(R u49 Z2518 49),(R (R Z6466 u40 40) u104 104),(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨Z3327,(R Z7182 u82 82),Z3327,Z3327⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3670,Z7306,(R u65 Z127 65)⟩,⟨(R Z1151 u24 24),(R (R Z4732 u124 124) u126 126),(R Z1151 u24 24),(R Z1151 u24 24)⟩,⟨Z1955,Z5614,Z1955,Z1955⟩,⟨(R u113 Z2743 113),Z6812,(R u113 Z2743 113),(R u113 Z2743 113)⟩⟩,⟨⟨Z353,Z3884,Z7577,Z353⟩,⟨Z1307,(R Z4892 u124 124),Z1307,Z1307⟩,⟨Z2189,(R Z5751 u126 126),Z2189,Z2189⟩,⟨(R u113 Z2956 113),(R Z6960 u94 94),(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R u79 Z646 79),Z4354,(R Z7700 u94 94),(R u79 Z646 79)⟩,⟨Z1512,(R Z5164 u126 126),Z1512,Z1512⟩,⟨Z2356,(R Z6030 u74 74),Z2356,Z2356⟩,⟨Z3199,(R Z7106 u74 74),Z3199,Z3199⟩⟩,⟨⟨(R u79 (R u76 Z789 76) 79),Z4536,Z7814,(R u79 (R u76 Z789 76) 79)⟩,⟨Z1818,Z5521,Z1818,Z1818⟩,⟨(R u113 Z2540 113),Z6566,(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨Z3455,(R Z7224 u82 82),Z3455,Z3455⟩⟩⟩,⟨⟨⟨(R u1 Z200 1),Z3738,(R (R (R Z7346 u40 40) u94 94) u104 104),(R u1 Z200 1)⟩,⟨(R u88 Z1218 88),Z4802,(R u88 Z1218 88),(R u88 Z1218 88)⟩,⟨Z1989,(R Z5661 u124 124),Z1989,Z1989⟩,⟨(R u86 Z2792 86),(R Z6838 u94 94),(R u86 Z2792 86),(R u86 Z2792 86)⟩⟩,⟨⟨(R u1 Z414 1),Z4016,(R (R Z7614 u40 40) u104 104),(R u1 Z414 1)⟩,⟨Z1371,Z5099,Z1371,Z1371⟩,⟨Z2240,Z5779,Z2240,Z2240⟩,⟨(R (R (R Z3014 u106 106) u124 124) u126 126),(R (R Z7009 u40 40) u104 104),(R (R (R Z3014 u106 106) u124 124) u126 126),(R (R (R Z3014 u106 106) u124 124) u126 126)⟩⟩,⟨⟨Z690,Z4407,(R Z7729 u94 94),Z690⟩,⟨Z1606,Z5421,Z1606,Z1606⟩,⟨(R (R Z2395 u106 106) u126 126),(R Z6130 u74 74),(R (R Z2395 u106 106) u126 126),(R (R Z2395 u106 106) u126 126)⟩,⟨(R u127 Z3252 127),(R Z7132 u74 74),(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨(R u20 Z922 20),Z4568,Z7833,(R u20 Z922 20)⟩,⟨Z1848,(R Z5541 u126 126),Z1848,Z1848⟩,⟨(R u113 Z2573 113),(R (R Z6646 u40 40) u104 104),(R u113 Z2573 113),(R u113 Z2573 113)⟩,⟨Z3521,(R (R Z7245 u82 82) u94 94),Z3521,Z3521⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3601,(R (R (R Z7272 u40 40) u82 82) u104 104),(R u65 Z28 65)⟩,⟨(R u20 Z984 20),Z4636,(R u20 Z984 20),(R u20 Z984 20)⟩,⟨Z1894,Z5572,Z1894,Z1894⟩,⟨(R u20 Z2656 20),(R Z6742 u74 74),(R u20 Z2656 20),(R u20 Z2656 20)⟩⟩,⟨⟨Z277,Z3817,Z7389,Z277⟩,⟨Z1267,(R Z4837 u126 126),Z1267,Z1267⟩,⟨Z2128,Z5714,Z2128,Z2128⟩,⟨(R u127 Z2850 127),Z6878,(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨(R u79 (R u76 Z544 76) 79),Z4152,Z7649,(R u79 (R u76 Z544 76) 79)⟩,⟨(R u20 Z1412 20),Z5129,(R u20 Z1412 20),(R u20 Z1412 20)⟩,⟨Z2312,(R Z5835 u124 124),Z2312,Z2312⟩,⟨Z3086,(R (R Z7040 u74 74) u82 82),Z3086,Z3086⟩⟩,⟨⟨(R u15 Z731 15),Z4456,Z7759,(R u15 Z731 15)⟩,⟨Z1735,(R Z5462 u124 124),Z1735,Z1735⟩,⟨Z2492,(R Z6226 u82 82),Z2492,Z2492⟩,⟨(R u63 Z3274 63),(R Z7164 u74 74),(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3644,(R Z7289 u82 82),(R u65 Z62 65)⟩,⟨(R u86 Z1057 86),(R Z4704 u124 124),(R u86 Z1057 86),(R u86 Z1057 86)⟩,⟨Z1930,(R Z5596 u124 124),Z1930,Z1930⟩,⟨Z2700,Z6767,Z2700,Z2700⟩⟩,⟨⟨(R u15 Z315 15),Z3864,(R (R Z7468 u40 40) u104 104),(R u15 Z315 15)⟩,⟨Z1295,Z4860,Z1295,Z1295⟩,⟨(R u42 Z2147 42),Z5739,(R u42 Z2147 42),(R u42 Z2147 42)⟩,⟨Z2912,(R Z6912 u82 82),Z2912,Z2912⟩⟩,⟨⟨(R u76 (R Z614 u74 74) 76),Z4316,Z7682,(R u76 (R Z614 u74 74) 76)⟩,⟨Z1493,Z5151,Z1493,Z1493⟩,⟨Z2343,Z5978,Z2343,Z2343⟩,⟨(R u127 Z3162 127),(R Z7063 u74 74),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R u79 Z754 79),(R Z4512 u126 126),Z7786,(R u79 Z754 79)⟩,⟨Z1797,(R Z5505 u126 126),Z1797,Z1797⟩,⟨(R u113 Z2527 113),(R (R (R Z6507 u40 40) u94 94) u104 104),(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨Z3380,(R Z7187 u82 82),Z3380,Z3380⟩⟩⟩,⟨⟨⟨Z139,Z3684,(R (R Z7325 u40 40) u104 104),Z139⟩,⟨(R u88 Z1158 88),Z4756,(R u88 Z1158 88),(R u88 Z1158 88)⟩,⟨Z1959,(R Z5624 u126 126),Z1959,Z1959⟩,⟨Z2753,(R (R Z6822 u40 40) u104 104),Z2753,Z2753⟩⟩,⟨⟨(R Z375 u40 40),Z3930,(R Z7587 u94 94),(R Z375 u40 40)⟩,⟨Z1318,(R Z4899 u124 124),Z1318,Z1318⟩,⟨Z2211,Z5756,Z2211,Z2211⟩,⟨(R u42 Z2968 42),Z6981,(R u42 Z2968 42),(R u42 Z2968 42)⟩⟩,⟨⟨(R u79 Z657 79),(R Z4362 u124 124),(R (R (R Z7713 u40 40) u94 94) u104 104),(R u79 Z657 79)⟩,⟨(R Z1521 u22 22),(R Z5181 u124 124),(R Z1521 u22 22),(R Z1521 u22 22)⟩,⟨(R u42 Z2361 42),Z6062,(R u42 Z2361 42),(R u42 Z2361 42)⟩,⟨(R u63 Z3232 63),(R Z7113 u74 74),(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨(R u79 Z794 79),Z4540,(R (R Z7821 u40 40) u104 104),(R u79 Z794 79)⟩,⟨Z1826,Z5528,Z1826,Z1826⟩,⟨(R u49 Z2544 49),(R (R Z6604 u40 40) u104 104),(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨Z3467,(R (R (R Z7231 u40 40) u82 82) u104 104),Z3467,Z3467⟩⟩⟩,⟨⟨⟨(R u65 Z225 65),Z3758,(R Z7351 u94 94),(R u65 Z225 65)⟩,⟨(R u88 Z1228 88),Z4810,(R u88 Z1228 88),(R u88 Z1228 88)⟩,⟨Z2003,Z5669,Z2003,Z2003⟩,⟨Z2806,Z6846,Z2806,Z2806⟩⟩,⟨⟨(R u1 Z426 1),Z4034,Z7619,(R u1 Z426 1)⟩,⟨Z1382,Z5103,Z1382,Z1382⟩,⟨(R u42 Z2244 42),(R Z5785 u126 126),(R u42 Z2244 42),(R u42 Z2244 42)⟩,⟨Z3018,(R (R Z7016 u40 40) u104 104),Z3018,Z3018⟩⟩,⟨⟨Z694,(R Z4414 u124 124),Z7739,Z694⟩,⟨(R Z1630 u24 24),(R Z5429 u124 124),(R Z1630 u24 24),(R Z1630 u24 24)⟩,⟨(R (R Z2399 u106 106) u126 126),(R (R (R Z6144 u40 40) u74 74) u104 104),(R (R Z2399 u106 106) u126 126),(R (R Z2399 u106 106) u126 126)⟩,⟨(R u127 Z3256 127),(R Z7136 u74 74),(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨Z935,(R Z4584 u124 124),Z7838,Z935⟩,⟨Z1858,Z5547,Z1858,Z1858⟩,⟨(R u49 Z2597 49),(R (R Z6651 u40 40) u104 104),(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3536,(R Z7249 u82 82),Z3536,Z3536⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p38249 ok38249)
