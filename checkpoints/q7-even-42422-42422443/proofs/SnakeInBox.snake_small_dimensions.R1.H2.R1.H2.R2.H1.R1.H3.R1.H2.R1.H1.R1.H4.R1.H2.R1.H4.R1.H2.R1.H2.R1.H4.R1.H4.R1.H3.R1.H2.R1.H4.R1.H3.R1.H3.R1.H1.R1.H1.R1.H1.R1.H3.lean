import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1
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
private def s19555 : Store4 := (node (node (node (node (node (node (lf 155655) (lf 138550545711156) (lf 155655) (lf 155655)) (node (lf 61026049810471) (lf 9002812823478508863496) (lf 61026049810471) (lf 61026049810471)) (node (lf 8389369947) (lf 909835982554611782) (lf 8389369947) (lf 8389369947)) (lf 3187075)) (node (node (lf 13624500363) (lf 7600923351756606799930) (lf 13624500363) (lf 13624500363)) (node (lf 1098977826827436180) (lf 1044936275599491084) (lf 1098977826827436180) (lf 1098977826827436180)) (lf 1908841) (lf 3293509)) (node (node (lf 7896026202252887867526) (lf 891817739512496148) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 8389091357) (lf 909808494763917332) (lf 8389091357) (lf 8389091357)) (lf 16309182643) (lf 3539327)) (node (node (lf 2214830105) (lf 1098987173548294214) (lf 2214830105) (lf 2214830105)) (node (lf 6241738765) (lf 936849889508655154) (lf 6241738765) (lf 6241738765)) (lf 16980599027) (lf 8855301930079440338968))) (node (node (node (lf 1409392645) (lf 113262583201856) (lf 1409392645) (lf 1409392645)) (node (lf 92484965266054652776169490) (lf 891787499184635912) (lf 92484965266054652776169490) (lf 92484965266054652776169490)) (node (lf 1585337444088922204) (lf 1044946171472969802) (lf 1585337444088922204) (lf 1585337444088922204)) (lf 3178773)) (node (node (lf 1187857) (lf 1117015860944044104) (lf 1187857) (lf 1187857)) (node (lf 9076653869361651925142) (lf 1044946171204288524) (lf 9076653869361651925142) (lf 9076653869361651925142)) (lf 16040943819) (lf 3359063)) (node (node (lf 12416393365) (lf 122606553104420) (lf 12416393365) (lf 12416393365)) (node (lf 4362543137) (lf 936846590034198564) (lf 4362543137) (lf 4362543137)) (lf 16712114357) (lf 7084252365015470014480)) (node (node (lf 15100813465) (lf 1098993765584724050) (lf 15100813465) (lf 15100813465)) (node (lf 8781650092016033906830) (lf 1098976173398655026) (lf 8781650092016033906830) (lf 8781650092016033906830)) (lf 8389501021) (lf 131951865233436))) (node (node (node (lf 9597689991) (lf 138552290541646) (lf 9597689991) (lf 9597689991)) (node (lf 31339638579237) (lf 1098953083654602760) (lf 31339638579237) (lf 31339638579237)) (node (lf 8929278100447367282850) (lf 134148204101724) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3309861)) (node (node (lf 3422773267) (lf 105012488011784) (lf 3422773267) (lf 3422773267)) (node (lf 101717107974297) (lf 134148204101644) (lf 101717107974297) (lf 101717107974297)) (lf 16175194343) (lf 3342691)) (node (node (lf 14698373275) (lf 860288695306485802) (lf 14698373275) (lf 14698373275)) (node (lf 125357547602052) (lf 9002893903664964468772) (lf 125357547602052) (lf 125357547602052)) (lf 16577880247) (lf 783705504831881232)) (node (node (lf 10773348927598900822020) (lf 909801896485683208) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 1728709) (lf 909828287046959160) (lf 1728709) (lf 1728709)) (lf 2105583) (lf 8265006121918684200988))) (node (node (node (lf 84122371432581) (lf 9297969756748374245422) (lf 84122371432581) (lf 84122371432581)) (node (lf 7852171301) (lf 90166127788044) (lf 7852171301) (lf 7852171301)) (lf 16443547813) (lf 3309875)) (node (node (lf 10268876933) (lf 13960208396) (lf 10268876933) (lf 10268876933)) (node (lf 3959840811) (lf 8560090972305744085012) (lf 3959840811) (lf 3959840811)) (lf 16175194321) (lf 3309941)) (node (node (lf 270351) (lf 105015709368376) (lf 270351) (lf 270351)) (node (lf 1663051) (lf 882796793678037030) (lf 1663051) (lf 1663051)) (lf 16712130805) (lf 8264843990133075312664)) (node (node (lf 1035927981061849222) (lf 7231862342004387381256) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 2040033) (lf 891820485607211076) (lf 2040033) (lf 2040033)) (lf 8658034753) (lf 11677532206)))) (node (node (node (node (lf 1138821) (lf 123157516910646) (lf 1138821) (lf 1138821)) (node (lf 8781505959233624260750) (lf 828737104401334280) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 6510321693) (lf 945864780647383110) (lf 6510321693) (lf 6510321693)) (lf 3293443)) (node (node (lf 1140973575) (lf 1135009369000837178) (lf 1140973575) (lf 1140973575)) (node (lf 31339772698647) (lf 909834881834975244) (lf 31339772698647) (lf 31339772698647)) (lf 13282160193960349040712) (lf 3260743)) (node (node (lf 31337759285257) (lf 105013293318164) (lf 31337759285257) (lf 31337759285257)) (node (lf 8389042205) (lf 1044949472692207636) (lf 8389042205) (lf 8389042205)) (lf 13724936103172250681396) (lf 12080144436)) (node (node (lf 2214797329) (lf 1098989372571549770) (lf 2214797329) (lf 2214797329)) (node (lf 7315431437) (lf 882803389674061874) (lf 7315431437) (lf 7315431437)) (lf 16846315739) (lf 8855446045267516456984))) (node (node (node (lf 4630814725) (lf 131954281152576) (lf 4630814725) (lf 4630814725)) (node (lf 102816619602099) (lf 8560199052099731406856) (lf 102816619602099) (lf 102816619602099)) (node (lf 1585337444088922144) (lf 115462680445010) (lf 1585337444088922144) (lf 1585337444088922144)) (lf 3375385)) (node (node (lf 1224996691971784712) (lf 9298167939321234718810) (lf 1224996691971784712) (lf 1224996691971784712)) (node (lf 35737953558581) (lf 13959397388) (lf 35737953558581) (lf 35737953558581)) (lf 15772246187) (lf 3490139)) (node (node (lf 12416393353) (lf 1098968476817285156) (lf 12416393353) (lf 12416393353)) (node (lf 17248559289) (lf 7231952429390097743908) (lf 17248559289) (lf 17248559289)) (lf 16443547829) (lf 95667175669776)) (node (node (lf 303139) (lf 14966161500) (lf 303139) (lf 303139)) (node (lf 123159329751184) (lf 7305793459875714990136) (lf 123159329751184) (lf 123159329751184)) (lf 140754468946164) (lf 6862999529118679597084))) (node (node (node (lf 11208351879) (lf 136353804124246) (lf 11208351879) (lf 11208351879)) (node (lf 3557187605) (lf 828743699054886924) (lf 3557187605) (lf 3557187605)) (lf 7047258181) (lf 3309863)) (node (node (lf 12013756563) (lf 105013292728332) (lf 12013756563) (lf 12013756563)) (node (lf 136901614297241) (lf 936838892378947604) (lf 136901614297241) (lf 136901614297241)) (lf 16040911055) (lf 3342697)) (node (node (lf 1946329101) (lf 891817741525762098) (lf 1946329101) (lf 1946329101)) (node (lf 98531217821732469624815622) (lf 909817291930681380) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (lf 66528440393833) (lf 9297978747454954586128)) (node (node (lf 1026919682161262724) (lf 74774038544392) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 2007189) (lf 114361558204472) (lf 2007189) (lf 2007189)) (lf 2056383) (lf 981870486714122268))) (node (node (node (lf 83572078723204) (lf 6863008549512073887796) (lf 83572078723204) (lf 83572078723204)) (node (lf 101716973740181) (lf 882798990016725004) (lf 101716973740181) (lf 101716973740181)) (lf 7047274535) (lf 3522871)) (node (node (lf 12147990677) (lf 6376095756) (lf 12147990677) (lf 12147990677)) (node (lf 138001260109995) (lf 828743701471100948) (lf 138001260109995) (lf 138001260109995)) (lf 1153054011731804368) (lf 3424633)) (node (node (lf 1319067) (lf 114362364190788) (lf 1319067) (lf 1319067)) (node (lf 58829174300683) (lf 91266713616422) (lf 58829174300683) (lf 58829174300683)) (lf 16712114409) (lf 102264782405656)) (node (node (lf 10994736881380318601250) (lf 8560027915313891016712) (lf 10994736881380318601250) (lf 10994736881380318601250)) (node (lf 136354475983000) (lf 909834884116725828) (lf 136354475983000) (lf 136354475983000)) (lf 17249050873) (lf 131953073193006)))) (node (node (node (node (lf 1204359) (lf 105565599039546) (lf 1204359) (lf 1204359)) (node (lf 1581201) (lf 7305793433487435923464) (lf 1581201) (lf 1581201)) (node (lf 778331) (lf 9003056051943247773766) (lf 778331) (lf 778331)) (lf 3211529)) (node (node (lf 9731956875) (lf 1116998268757803072) (lf 9731956875) (lf 9731956875)) (node (lf 93696104730989123407757334) (lf 107759387836428) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (lf 1117024664621465828) (lf 3440975)) (node (node (lf 10330428900450345598984) (lf 81371108990996) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 516155) (lf 81371108966420) (lf 516155) (lf 516155)) (lf 139104933028083) (lf 16643981379)) (node (node (lf 6509830161) (lf 134154378797172) (lf 6509830161) (lf 6509830161)) (node (lf 12322920488879339913230) (lf 8560181060790966075442) (lf 12322920488879339913230) (lf 12322920488879339913230)) (lf 16846119099) (lf 100066027552796))) (node (node (node (lf 11074183301) (lf 14362001480) (lf 11074183301) (lf 11074183301)) (node (lf 133603213615283) (lf 1044949471886901256) (lf 133603213615283) (lf 133603213615283)) (node (lf 942187) (lf 134154378182748) (lf 942187) (lf 942187)) (lf 3359007)) (node (node (lf 10805715081) (lf 107764958093380) (lf 10805715081) (lf 10805715081)) (node (lf 66524816023607) (lf 115454895603724) (lf 66524816023607) (lf 66524816023607)) (lf 13429788193594314408036) (lf 3440993)) (node (node (lf 3959644179) (lf 882810541465698342) (lf 3959644179) (lf 3959644179)) (node (lf 614467) (lf 828752497564123172) (lf 614467) (lf 614467)) (lf 8121147479) (lf 105562780467216)) (node (node (lf 1351843) (lf 1099005860212703327) (lf 1351843) (lf 1351843)) (node (lf 63227757748243) (lf 8560172056890246201400) (lf 63227757748243) (lf 63227757748243)) (lf 1056887) (lf 9297969746852769595420))) (node (node (node (lf 13356032135) (lf 138553095848026) (lf 13356032135) (lf 13356032135)) (node (lf 64324987412501) (lf 81370034634764) (lf 64324987412501) (lf 64324987412501)) (lf 7315693605) (lf 3309867)) (node (node (lf 29139004497941) (lf 105014500835340) (lf 29139004497941) (lf 29139004497941)) (node (lf 136902151184537) (lf 9002749779680795328532) (lf 136902151184537) (lf 136902151184537)) (lf 1974385) (lf 3375473)) (node (node (lf 85837127537679366701088780) (lf 122607492628530) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 963883583311200390) (lf 114360216027172) (lf 963883583311200390) (lf 963883583311200390)) (lf 70926621122617) (lf 963849490866438160)) (node (node (lf 88859811120685952352403462) (lf 7231790284410349322248) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 12618104422856248573974) (lf 1044936275599786040) (lf 12618104422856248573974) (lf 12618104422856248573974)) (lf 1958079) (lf 8265123215508996046876))) (node (node (node (lf 5033271307) (lf 9297996781644673400884) (lf 5033271307) (lf 5033271307)) (node (lf 134702322573461) (lf 1044932977064558604) (lf 134702322573461) (lf 134702322573461)) (lf 15638257863) (lf 3375425)) (node (node (lf 5838675991) (lf 7248535564) (lf 5838675991) (lf 5838675991)) (node (lf 1126004372998078634) (lf 7453367392674450538516) (lf 1126004372998078634) (lf 1126004372998078634)) (lf 7986896947) (lf 3187075)) (node (node (lf 1269911) (lf 122608700588100) (lf 1269911) (lf 1269911)) (node (lf 981897982089117834) (lf 8560172049193664806954) (lf 981897982089117834) (lf 981897982089117834)) (lf 16712016057) (lf 119856968712216)) (node (node (lf 15772016811) (lf 7231889363602151653384) (lf 15772016811) (lf 15772016811)) (node (lf 104576584825608357357895706) (lf 114362363510852) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (lf 17249018097) (lf 102266661453876)))) (node (node (node (node (lf 872488965) (lf 131953878499386) (lf 872488965) (lf 872488965)) (node (lf 1466419) (lf 8560172030501967134728) (lf 1466419) (lf 1466419)) (node (lf 1827035) (lf 945866979670638666) (lf 1827035) (lf 1827035)) (lf 3440913)) (node (node (lf 13892706443) (lf 9298239982621621616704) (lf 13892706443) (lf 13892706443)) (node (lf 101717107859607) (lf 1098987168514752524) (lf 101717107859607) (lf 101717107859607)) (lf 136355549880548) (lf 3162451)) (node (node (lf 12416393367) (lf 882810541331480612) (lf 12416393367) (lf 12416393367)) (node (lf 1564859) (lf 1098959680724369428) (lf 1564859) (lf 1564859)) (lf 139104933028069) (lf 684626313029550096)) (node (node (lf 12953329821) (lf 122609640112210) (lf 12953329821) (lf 12953329821)) (node (lf 131405666967751) (lf 1098992670234017842) (lf 131405666967751) (lf 131405666967751)) (lf 8389615725) (lf 113260167282716))) (node (node (node (lf 1105927) (lf 16643981384) (lf 1105927) (lf 1105927)) (node (lf 8929061900174174208146) (lf 74774039199752) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 1990885) (lf 115455969427538) (lf 1990885) (lf 1990885)) (lf 3178789)) (node (node (lf 1204243) (lf 860285394489851912) (lf 1204243) (lf 1204243)) (node (lf 66524279119897) (lf 7248510988) (lf 66524279119897) (lf 66524279119897)) (lf 7584210991) (lf 3539297)) (node (node (lf 12550643867) (lf 105014501408806) (lf 12550643867) (lf 12550643867)) (node (lf 1663171) (lf 7305793448880598712356) (lf 1663171) (lf 1663171)) (lf 16712130803) (lf 123154966773776)) (node (node (lf 1351717) (lf 738665108095467528) (lf 1351717) (lf 1351717)) (node (lf 12470512453668770955282) (lf 891813887463702584) (lf 12470512453668770955282) (lf 12470512453668770955282)) (lf 974959) (lf 8855274910680699322396))) (node (node (node (lf 9739988966106397196292) (lf 136355548954736) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 31339638464533) (lf 828752495148040204) (lf 31339638464533) (lf 31339638464533)) (lf 16443580645) (lf 3522863)) (node (node (lf 10268876947) (lf 122608700391436) (lf 10268876947) (lf 10268876947)) (node (lf 1116994424628740248) (lf 6789203541226405904404) (lf 1116994424628740248) (lf 1116994424628740248)) (lf 1657395039200723052) (lf 3506545)) (node (node (lf 10738704538) (lf 891817741928415288) (lf 10738704538) (lf 10738704538)) (node (lf 57729259987013) (lf 1098968476817260580) (lf 57729259987013) (lf 57729259987013)) (lf 13872528070710259515448) (lf 1134986279256653840)) (node (node (lf 127005875298439) (lf 666607518889443336) (lf 127005875298439) (lf 127005875298439)) (node (lf 2040023) (lf 9003056044246666379320) (lf 2040023) (lf 2040023)) (lf 8658067553) (lf 98967723868206))) (node (node (node (lf 11476787339) (lf 9298167918430513791028) (lf 11476787339) (lf 11476787339)) (node (lf 134702322458773) (lf 909828284765110284) (lf 134702322458773) (lf 134702322458773)) (lf 16577781959) (lf 3522881)) (node (node (lf 12282159251) (lf 860278798225293332) (lf 12282159251) (lf 12282159251)) (node (lf 4362559517) (lf 882786898073387028) (lf 4362559517) (lf 4362559517)) (lf 16846332147) (lf 3359103)) (node (node (lf 1237135) (lf 122608700719172) (lf 1237135) (lf 1237135)) (node (lf 6241738821) (lf 93465736871978) (lf 6241738821) (lf 6241738821)) (lf 8389615723) (lf 138548666662936)) (node (node (lf 1400997) (lf 7231925392399170682888) (lf 1400997) (lf 1400997)) (node (lf 1126021967331803290) (lf 1098986069003305028) (lf 1126021967331803290) (lf 1126021967331803290)) (lf 17248952513) (lf 119858847760436))))) (node (node (node (node (node (lf 155659) (lf 102266795671606) (lf 155659) (lf 155659)) (node (lf 11142328850567594852366) (lf 7231952413996934955016) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 6241869853) (lf 114362497597510) (lf 6241869853) (lf 6241869853)) (lf 3219847)) (node (node (lf 1946263563) (lf 8265006138411358617658) (lf 1946263563) (lf 1946263563)) (node (lf 1098979476296204436) (lf 101162317971468) (lf 1098979476296204436) (lf 1098979476296204436)) (lf 66527500755017) (lf 3342661)) (node (node (lf 1253401) (lf 909832138022010900) (lf 1253401) (lf 1253401)) (node (lf 4362510365) (lf 909808495837659156) (lf 4362510365) (lf 4362510365)) (lf 2007157) (lf 10200834072)) (node (node (lf 2214830097) (lf 1098987168514957382) (lf 2214830097) (lf 2214830097)) (node (lf 7315480589) (lf 8560118010396182773810) (lf 7315480589) (lf 7315480589)) (lf 16980599019) (lf 9298023787849274884120))) (node (node (node (lf 2483134469) (lf 117660629778496) (lf 2483134469) (lf 2483134469)) (node (lf 92487031319406406334308386) (lf 891787500258377736) (lf 92487031319406406334308386) (lf 92487031319406406334308386)) (node (lf 1585320401457348640) (lf 1098989367538319434) (lf 1585320401457348640) (lf 1585320401457348640)) (lf 3277077)) (node (node (lf 10035172900632860393480) (lf 1135030259721961544) (lf 10035172900632860393480) (lf 10035172900632860393480)) (node (lf 9076653869361651826838) (lf 111057922768908) (lf 9076653869361651826838) (lf 9076653869361651826838)) (lf 16040943787) (lf 3424599)) (node (node (lf 101715631349897) (lf 1044940127917113380) (lf 101715631349897) (lf 101715631349897)) (node (lf 8657575993) (lf 801730899799851044) (lf 8657575993) (lf 8657575993)) (lf 16980549861) (lf 702640711539064848)) (node (node (lf 12953329809) (lf 127556167467100) (lf 12953329809) (lf 12953329809)) (node (lf 132506252353743) (lf 1044932977333436466) (lf 132506252353743) (lf 132506252353743)) (lf 114852675792889672658419804) (lf 136349911810076))) (node (node (node (lf 10134560903) (lf 119861129461846) (lf 10134560903) (lf 10134560903)) (node (lf 31339638579221) (lf 738671705165299724) (lf 31339638579221) (lf 31339638579221)) (node (lf 1876069) (lf 1099005860212736104) (lf 1876069) (lf 1876069)) (lf 3326245)) (node (node (lf 12013707411) (lf 105012488142856) (lf 12013707411) (lf 12013707411)) (node (lf 136901614297269) (lf 6567779561946705330196) (lf 136901614297269) (lf 136901614297269)) (lf 16175194319) (lf 3178857)) (node (node (lf 8043618171440365453450) (lf 882810541734133802) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 1630279) (lf 8560181053094384680996) (lf 1630279) (lf 1630279)) (lf 16577781943) (lf 7084360451406527102992)) (node (node (lf 10773348927598900822020) (lf 114358336192520) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 1728661) (lf 945870283305795640) (lf 1728661) (lf 1728661)) (lf 2105535) (lf 8855301932278463594524))) (node (node (node (lf 684626317392527492) (lf 9297978763947629002798) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 7852171285) (lf 1044925280483049484) (lf 7852171285) (lf 7852171285)) (lf 15369543845) (lf 3359031)) (node (node (lf 12147957909) (lf 115461539381260) (lf 12147957909) (lf 12147957909)) (node (lf 3959775259) (lf 801722104780570644) (lf 3959775259) (lf 3959775259)) (lf 17248952553) (lf 3342709)) (node (node (lf 221199) (lf 1098983324787834936) (lf 221199) (lf 221199)) (node (lf 6107553867) (lf 936857585284857894) (lf 6107553867) (lf 6107553867)) (lf 16712130793) (lf 95667712540696)) (node (node (lf 8486322024707295297670) (lf 7305649318299359805448) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 1843353) (lf 9002902928456405270596) (lf 1843353) (lf 1843353)) (lf 8657969249) (lf 113261375242286)))) (node (node (node (node (lf 1204357) (lf 131953610063926) (lf 1204357) (lf 1204357)) (node (lf 1581231) (lf 8560117987306438590472) (lf 1581231) (lf 1581231)) (node (lf 68725987057693) (lf 1044943972181180486) (lf 68725987057693) (lf 68725987057693)) (lf 3482023)) (node (node (lf 3154255887) (lf 9298167921729048674362) (lf 3154255887) (lf 3154255887)) (node (lf 65424767508519) (lf 114362363183116) (lf 65424767508519) (lf 65424767508519)) (lf 13282196222757368004680) (lf 3293511)) (node (node (lf 10330320810210796666888) (lf 81370236551188) (lf 10330320810210796666888) (lf 10330320810210796666888)) (node (lf 1423205655862738972) (lf 114359142285332) (lf 1423205655862738972) (lf 1423205655862738972)) (lf 13724918087124272316468) (lf 589859)) (node (node (lf 4362346521) (lf 1098989367538212938) (lf 4362346521) (lf 4362346521)) (node (lf 7315628045) (lf 8560172053591711318066) (lf 7315628045) (lf 7315628045)) (lf 16846315707) (lf 9298239960631389061144))) (node (node (node (lf 10000343173) (lf 136352327729216) (lf 10000343173) (lf 10000343173)) (node (lf 100617462112403) (lf 909801898767892488) (lf 100617462112403) (lf 100617462112403)) (node (lf 17248821457) (lf 1098993771758911570) (lf 17248821457) (lf 17248821457)) (lf 3424537)) (node (node (lf 1224996691971768328) (lf 9298240000213807661152) (lf 1224996691971768328) (lf 1224996691971768328)) (node (lf 31339772813337) (lf 127557308317708) (lf 31339772813337) (lf 31339772813337)) (lf 1126030764498567338) (lf 3318163)) (node (node (lf 6789122479188201341064) (lf 860280998456541222) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 1153027620231119008) (lf 7305739405685070168100) (lf 1153027620231119008) (lf 1153027620231119008)) (lf 9298276040563618513076) (lf 98965710602256)) (node (node (lf 319523) (lf 134155384815708) (lf 319523) (lf 319523)) (node (lf 131955422773392) (lf 7453367412465659838520) (lf 131955422773392) (lf 131955422773392)) (lf 17181942010) (lf 7084360458003596869660))) (node (node (node (lf 13355835527) (lf 138552827412566) (lf 13355835527) (lf 13355835527)) (node (lf 7852171315) (lf 882786895388639244) (lf 7852171315) (lf 7852171315)) (lf 7047258149) (lf 3162411)) (node (node (lf 14161240211) (lf 81370235961356) (lf 14161240211) (lf 14161240211)) (node (lf 106115288703129) (lf 738671708923527188) (lf 106115288703129) (lf 106115288703129)) (lf 16040911023) (lf 3178861)) (node (node (lf 51129237020685) (lf 909832140035276850) (lf 51129237020685) (lf 51129237020685)) (node (lf 98531217821735768159698950) (lf 945870281963618340) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (lf 66528440393785) (lf 8265006115321614434320)) (node (node (lf 1368103) (lf 1098953083653816328) (lf 1368103) (lf 1368103)) (node (lf 134154513055892) (lf 1098992670636671032) (lf 134154513055892) (lf 134154513055892)) (lf 2023663) (lf 1008892084880998428))) (node (node (node (lf 83572548509830) (lf 7084369478396991160372) (lf 83572548509830) (lf 83572548509830)) (node (lf 134702591025331) (lf 1044928579017981964) (lf 134702591025331) (lf 134702591025331)) (lf 6912794663) (lf 3178809)) (node (node (lf 6641530511650192507012) (lf 14966030348) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 138001260109979) (lf 828743702544842772) (lf 138001260109979) (lf 138001260109979)) (lf 1990771) (lf 3449251)) (node (node (lf 1319063) (lf 945863686705791044) (lf 1319063) (lf 1319063)) (node (lf 129207314800843) (lf 1098969576329019430) (lf 129207314800843) (lf 129207314800843)) (lf 16712114361) (lf 105563317338136)) (node (node (lf 10994736881380117200906) (lf 738665112927502344) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 1794139) (lf 9002920942854914785348) (lf 1794139) (lf 1794139)) (lf 17249050865) (lf 136351119769646)))) (node (node (node (node (lf 1335431) (lf 12482838586) (lf 1335431) (lf 1335431)) (node (lf 1974465) (lf 7453367386077380771848) (lf 1974465) (lf 1974465)) (node (lf 778327) (lf 1098987168515063878) (lf 778327) (lf 778327)) (lf 3293449)) (node (node (lf 9731956871) (lf 1135012667535720512) (lf 9731956871) (lf 9731956871)) (node (lf 101717107957927) (lf 1098986069003108364) (lf 101717107957927) (lf 101717107957927)) (lf 131957033582820) (lf 3457359)) (node (node (lf 10330428900450345582600) (lf 1098983322371915796) (lf 10330428900450345582600) (lf 10330428900450345582600)) (node (lf 516151) (lf 1098959680724238356) (lf 516151) (lf 516151)) (lf 136905641320629) (lf 5756068777307456864272)) (node (node (lf 6510092321) (lf 134154378182751) (lf 6510092321) (lf 6510092321)) (node (lf 114912858300615) (lf 9002902918560800620594) (lf 114912858300615) (lf 114912858300615)) (lf 9298289549712696230074) (lf 102265050841116))) (node (node (node (lf 13221666949) (lf 14630469704) (lf 13221666949) (lf 13221666949)) (node (lf 6863008549520194945170) (lf 114358336978952) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 106994141370981130044981282) (lf 127557308350568) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3440927)) (node (node (lf 14026940553) (lf 105012487356424) (lf 14026940553) (lf 14026940553)) (node (lf 66524279136281) (lf 1044950569250865164) (lf 66524279136281) (lf 66524279136281)) (lf 1957999) (lf 3473761)) (node (node (lf 6107389979) (lf 945860936248999974) (lf 6107389979) (lf 6107389979)) (node (lf 680003) (lf 8560118002699601379364) (lf 680003) (lf 680003)) (lf 8121147447) (lf 9664266256)) (node (node (lf 1368227) (lf 134153237332076) (lf 1368227) (lf 1368227)) (node (lf 12470512453668972421186) (lf 882806689282687032) (lf 12470512453668972421186) (lf 12470512453668972421186)) (lf 1056879) (lf 7084387479601361141788))) (node (node (node (lf 7305658333200028598407) (lf 131956428636256) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 3825639461) (lf 1044916484389896204) (lf 3825639461) (lf 3825639461)) (lf 7852564549) (lf 3326251)) (node (node (lf 83417800140907063963435012) (lf 105015708942348) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 864792845495992472) (lf 7231871355800711905300) (lf 864792845495992472) (lf 864792845495992472)) (lf 62129856946281) (lf 3441009)) (node (node (lf 87971467575444) (lf 105015306715186) (lf 87971467575444) (lf 87971467575444)) (node (lf 1035941177349128326) (lf 1098992669294493732) (lf 1035941177349128326) (lf 1035941177349128326)) (lf 66528306077753) (lf 981863889644355600)) (node (node (lf 100617059360903) (lf 7305577260705321746440) (lf 100617059360903) (lf 100617059360903)) (node (lf 14430134471) (lf 101162318266424) (lf 14430134471) (lf 14430134471)) (lf 9445859000902036996286) (lf 9298140883638609985564))) (node (node (node (lf 5033287691) (lf 864790089333997620) (lf 5033287691) (lf 5033287691)) (node (lf 101716973625493) (lf 97863783038988) (lf 101716973625493) (lf 101716973625493)) (lf 15638257831) (lf 3440961)) (node (node (lf 3691175955) (lf 14966161420) (lf 3691175955) (lf 3691175955)) (node (lf 1126004372998078618) (lf 936856484565254164) (lf 1126004372998078618) (lf 1126004372998078618)) (lf 8255332403) (lf 3219847)) (node (node (lf 1269903) (lf 1044942878508122180) (lf 1269903) (lf 1269903)) (node (lf 1053955576127045770) (lf 882798992701292586) (lf 1053955576127045770) (lf 1053955576127045770)) (lf 9445854497302812360888) (lf 123155503644696)) (node (node (lf 12550758539) (lf 7305676339897124077576) (lf 12550758539) (lf 12550758539)) (node (lf 120410684874907) (lf 1098992671441977412) (lf 120410684874907) (lf 120410684874907)) (lf 17249018081) (lf 105565196386356)))) (node (node (node (node (lf 1409359877) (lf 136351925076026) (lf 1409359877) (lf 1409359877)) (node (lf 32439284441139) (lf 882780301003620360) (lf 32439284441139) (lf 32439284441139)) (node (lf 1827031) (lf 1044946171204436042) (lf 1827031) (lf 1827031)) (lf 3457297)) (node (node (lf 11745222791) (lf 1008919572671742024) (lf 11745222791) (lf 11745222791)) (node (lf 100617327796375) (lf 114362765885452) (lf 100617327796375) (lf 100617327796375)) (lf 7315742795) (lf 3277139)) (node (node (lf 10805780629) (lf 891817740586237988) (lf 10805780629) (lf 10805780629)) (node (lf 1564855) (lf 6789203550022498926628) (lf 1564855) (lf 1564855)) (lf 16980582645) (lf 8264825971336519286800)) (node (node (lf 15100813469) (lf 115461539594322) (lf 15100813469) (lf 15100813469)) (node (lf 8191291231262545068174) (lf 945853784457363506) (lf 8191291231262545068174) (lf 8191291231262545068174)) (lf 68727329366109) (lf 117658213859356))) (node (node (node (lf 2617319431) (lf 16912449608) (lf 2617319431) (lf 2617319431)) (node (lf 8929061901273685835922) (lf 1098953083654471688) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 1925351) (lf 1044950569519480914) (lf 1925351) (lf 1925351)) (lf 3195173)) (node (node (lf 3422724115) (lf 860288693024784392) (lf 3422724115) (lf 3422724115)) (node (lf 66524816023577) (lf 134148203970572) (lf 66524816023577) (lf 66524816023577)) (lf 7449960527) (lf 3162467)) (node (node (lf 14698127515) (lf 1098983323579875366) (lf 14698127515) (lf 14698127515)) (node (lf 1728707) (lf 7453367401470543560740) (lf 1728707) (lf 1728707)) (lf 16712130791) (lf 131951059927056)) (node (node (lf 1315079680977813508) (lf 828737101985054728) (lf 1315079680977813508) (lf 1315079680977813508)) (node (lf 14698602707) (lf 8560181064089500958776) (lf 14698602707) (lf 14698602707)) (lf 115457138689183988937637950) (lf 9297996768450533867548))) (node (node (node (lf 9740205138888510980100) (lf 138554572243056) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 64325255864357) (lf 882795691481792524) (lf 64325255864357) (lf 64325255864357)) (lf 15638241477) (lf 3162419)) (node (node (lf 99516339626131) (lf 108864469516300) (lf 99516339626131) (lf 99516339626131)) (node (lf 1116998273120780440) (lf 7305712375291212873748) (lf 1116998273120780440) (lf 1116998273120780440)) (lf 1657395039200723048) (lf 3539313)) (node (node (lf 10537353364) (lf 909832140437930040) (lf 10537353364) (lf 10537353364)) (node (lf 40136939708425) (lf 1044925280752042020) (lf 40136939708425) (lf 40136939708425)) (lf 13872496543863466164280) (lf 85772107743256)) (node (node (lf 819750800901554310) (lf 9002677715489687502856) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 1761433) (lf 1098979471933669432) (lf 1761433) (lf 1761433)) (lf 8658067521) (lf 100067235512366))) (node (node (node (lf 13624270987) (lf 7084387493895012302902) (lf 13624270987) (lf 13624270987)) (node (lf 828761849185206420) (lf 114361557778444) (lf 828761849185206420) (lf 828761849185206420)) (lf 16577781927) (lf 3547567)) (node (node (lf 12282159239) (lf 860280997248581652) (lf 12282159239) (lf 12282159239)) (node (lf 8389140539) (lf 9002893894868871446548) (lf 8389140539) (lf 8389140539)) (lf 16443662515) (lf 3383707)) (node (node (lf 1564823) (lf 1098986074036666436) (lf 1564823) (lf 1564823)) (node (lf 7315480645) (lf 1044928579286925354) (lf 7315480645) (lf 7315480645)) (lf 8389615707) (lf 8855256894083166552088)) (node (node (lf 1392804) (lf 7305712368694143107080) (lf 1392804) (lf 1392804)) (node (lf 6510321755) (lf 1044942872938086468) (lf 6510321755) (lf 6510321755)) (lf 17248821441) (lf 123157382692916))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 105565330604086) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 11142328850567594819598) (lf 7305739390291907379208) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 68725718605853) (lf 1044949476047650886) (lf 68725718605853) (lf 68725718605853)) (lf 3260675)) (node (node (lf 1946296333) (lf 8855301948771138011194) (lf 1946296333) (lf 1946296333)) (node (lf 1499191) (lf 1098979471933243404) (lf 1499191) (lf 1499191)) (lf 66528037642313) (lf 3162439)) (node (node (lf 31337759301641) (lf 114362028294164) (lf 31337759301641) (lf 31337759301641)) (node (lf 8389140533) (lf 945870280889876500) (lf 8389140533) (lf 8389140533)) (lf 68727597867123) (lf 10201096216)) (node (node (lf 4362346525) (lf 111063493083210) (lf 4362346525) (lf 4362346525)) (node (lf 7315628101) (lf 9002839868166017318962) (lf 7315628101) (lf 7315628101)) (lf 16980599003) (lf 1116976278525247512))) (node (node (node (lf 2483200005) (lf 119859653066816) (lf 2483200005) (lf 2483200005)) (node (lf 92487031301390908245950482) (lf 9002902895471056437256) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 12987084341976450695200) (lf 115462680313938) (lf 12987084341976450695200) (lf 12987084341976450695200)) (lf 3293461)) (node (node (lf 1224988445433233416) (lf 1117024657037197384) (lf 1224988445433233416) (lf 1224988445433233416)) (node (lf 9076653868811560468630) (lf 1098989367538040844) (lf 9076653868811560468630) (lf 9076653868811560468630)) (lf 16846250187) (lf 3490135)) (node (node (lf 10805780617) (lf 105014367191076) (lf 10805780617) (lf 10805780617)) (node (lf 11806492703664705568800) (lf 8560090981101837107236) (lf 11806492703664705568800) (lf 11806492703664705568800)) (lf 139104664461493) (lf 8264843985735028801552)) (node (node (lf 15100813457) (lf 12818677852) (lf 15100813457) (lf 15100813457)) (node (lf 123709085573265) (lf 9003056040948131495986) (lf 123709085573265) (lf 123709085573265)) (lf 140754468946164) (lf 138548935098396))) (node (node (node (lf 11208302727) (lf 123159664394326) (lf 11208302727) (lf 11208302727)) (node (lf 64325255864371) (lf 765693303332175884) (lf 64325255864371) (lf 64325255864371)) (lf 7315726437) (lf 3162407)) (node (node (lf 12013723795) (lf 1098983321566609416) (lf 12013723795) (lf 12013723795)) (node (lf 106115288719513) (lf 6789140490831622602772) (lf 106115288719513) (lf 106115288719513)) (lf 16040943823) (lf 3211625)) (node (node (lf 1286173) (lf 1098983323848310826) (lf 1286173) (lf 1286173)) (node (lf 47834058006599) (lf 9002902910864219226148) (lf 47834058006599) (lf 47834058006599)) (lf 16577650871) (lf 810727102596153360)) (node (node (lf 12148056197) (lf 74772964802568) (lf 12148056197) (lf 12148056197)) (node (lf 2007237) (lf 114361558073400) (lf 2007237) (lf 2007237)) (lf 2056439) (lf 9298023790048298139676))) (node (node (node (lf 684626317392527492) (lf 1008901980485648430) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 64324987297813) (lf 90167201529868) (lf 64324987297813) (lf 64324987297813)) (lf 1892455) (lf 3424567)) (node (node (lf 99516339626117) (lf 115455096930316) (lf 99516339626117) (lf 99516339626117)) (node (lf 8254873643) (lf 9002812830075578630164) (lf 8254873643) (lf 8254873643)) (lf 16175145169) (lf 3252619)) (node (node (lf 188431) (lf 891820491177246788) (lf 188431) (lf 188431)) (node (lf 7181393995) (lf 909818390368567334) (lf 7181393995) (lf 7181393995)) (lf 16712130745) (lf 98966247473176)) (node (node (lf 1400875) (lf 7453223270889304653832) (lf 1400875) (lf 1400875)) (node (lf 2039961) (lf 936859786321412164) (lf 2039961) (lf 2039961)) (lf 8657969217) (lf 119858445107246)))) (node (node (node (node (lf 1335429) (lf 136351656640566) (lf 1335429) (lf 1335429)) (node (lf 1433745) (lf 828737105475076104) (lf 1433745) (lf 1433745)) (node (lf 8389369885) (lf 108858899660870) (lf 8389369885) (lf 8389369885)) (lf 3383707)) (node (node (lf 5301739535) (lf 9298239979323086733370) (lf 5301739535) (lf 5301739535)) (node (lf 65424767508503) (lf 107758314094604) (lf 65424767508503) (lf 65424767508503)) (lf 136905372803303) (lf 3342663)) (node (node (lf 10330428900450345598996) (lf 122605479362580) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 1564735) (lf 1098992668220751892) (lf 1564735) (lf 1564735)) (lf 13724936101522781798452) (lf 589891)) (node (node (lf 6509830169) (lf 13960208476) (lf 6509830169) (lf 6509830169)) (node (lf 1695823) (lf 882803390747803698) (lf 1695823) (lf 1695823)) (lf 16846250203) (lf 95667980976156))) (node (node (node (lf 11074084997) (lf 138551351017536) (lf 11074084997) (lf 11074084997)) (node (lf 133602945179827) (lf 9002920909869565952008) (lf 133602945179827) (lf 133602945179827)) (node (lf 1153045214564843680) (lf 127557308317788) (lf 1153045214564843680) (lf 1153045214564843680)) (lf 3490073)) (node (node (lf 9731956873) (lf 9298276037806919712880) (lf 9731956873) (lf 9731956873)) (node (lf 66524279136309) (lf 13959528460) (lf 66524279136309) (lf 66524279136309)) (lf 8389501035) (lf 3375457)) (node (node (lf 1269787) (lf 860285396503117862) (lf 1269787) (lf 1269787)) (node (lf 565315) (lf 7453313358275015016484) (lf 565315) (lf 565315)) (lf 2023543) (lf 100065222246416)) (node (node (lf 352291) (lf 127556167499880) (lf 352291) (lf 352291)) (node (lf 131956429430928) (lf 936856486981173304) (lf 131956429430928) (lf 131956429430928)) (lf 16980590836) (lf 810733699665920028))) (node (node (node (lf 11208417415) (lf 123159932829786) (lf 11208417415) (lf 11208417415)) (node (lf 29140480991253) (lf 909808493555515404) (lf 29140480991253) (lf 29140480991253)) (lf 7852630117) (lf 3244331)) (node (node (lf 14161436819) (lf 105014366601228) (lf 14161436819) (lf 14161436819)) (node (lf 136902151184565) (lf 8560027921910960783380) (lf 136902151184565) (lf 136902151184565)) (lf 16040714415) (lf 3244397)) (node (node (lf 6241361941) (lf 114362028539954) (lf 6241361941) (lf 6241361941)) (node (lf 118211393151111) (lf 114360215896100) (lf 118211393151111) (lf 118211393151111)) (lf 66528440295481) (lf 9298023783451228373008)) (node (node (lf 10847144907794593103878) (lf 6051198663690790535176) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 1761367) (lf 945857082992246840) (lf 1761367) (lf 1761367)) (lf 2023615) (lf 1116978477548503068))) (node (node (node (lf 83572548509828) (lf 9297978767246163886132) (lf 83572548509828) (lf 83572548509828)) (node (lf 99517816152213) (lf 882803388063301644) (lf 99517816152213) (lf 99517816152213)) (lf 16040927463) (lf 3277117)) (node (node (lf 1677910023) (lf 127556167467020) (lf 1677910023) (lf 1677910023)) (node (lf 138001260044443) (lf 9002839851673342902292) (lf 138001260044443) (lf 138001260044443)) (lf 7852679251) (lf 3506553)) (node (node (lf 1319055) (lf 107764958068804) (lf 1319055) (lf 1319055)) (node (lf 129206509461643) (lf 801734198334734378) (lf 129206509461643) (lf 129206509461643)) (lf 17249018089) (lf 10201137176)) (node (node (lf 12550791339) (lf 9002749773083725561864) (lf 12550791339) (lf 12550791339)) (node (lf 51133398278171) (lf 114362363379780) (lf 51133398278171) (lf 51133398278171)) (lf 17249050849) (lf 138550143057966)))) (node (node (node (node (lf 1204363) (lf 113262180548666) (lf 1204363) (lf 1204363)) (node (lf 1974417) (lf 936856483759947784) (lf 1974417) (lf 1974417)) (node (lf 778319) (lf 114362766164042) (lf 778319) (lf 778319)) (lf 3326217)) (node (node (lf 13892722831) (lf 9298086860234290741312) (lf 13892722831) (lf 13892722831)) (node (lf 101717107957911) (lf 108857825738764) (lf 101717107957911) (lf 101717107957911)) (lf 136355080093924) (lf 3490127)) (node (node (lf 10268893333) (lf 860278799299035172) (lf 10268893333) (lf 10268893333)) (node (lf 516143) (lf 1044916484659019796) (lf 516143) (lf 516143)) (lf 139104664576181) (lf 83572547584016)) (node (node (lf 10805813401) (lf 115461539463250) (lf 10805813401) (lf 10805813401)) (node (lf 131405666967755) (lf 909824987438334002) (lf 131405666967755) (lf 131405666967755)) (lf 2072701) (lf 105563585773596))) (node (node (node (lf 13221798021) (lf 15033172040) (lf 13221798021) (lf 13221798021)) (node (lf 8929061901273753084066) (lf 945830695786921992) (lf 8929061901273753084066) (lf 8929061901273753084066)) (node (lf 1892581) (lf 1099005866386817128) (lf 1892581) (lf 1892581)) (lf 3490079)) (node (node (lf 14027071633) (lf 860268901815189512) (lf 14027071633) (lf 14027071633)) (node (lf 35737953542169) (lf 115455969345548) (lf 35737953542169) (lf 35737953542169)) (lf 7584211051) (lf 3490145)) (node (node (lf 10537361555) (lf 105014501277734) (lf 10537361555) (lf 10537361555)) (node (lf 1614019) (lf 828752498637864996) (lf 1614019) (lf 1614019)) (lf 7986896951) (lf 117657408552976)) (node (node (lf 1400995) (lf 134148204101727) (lf 1400995) (lf 1400995)) (node (lf 12470404365078690807826) (lf 9002893914660080746552) (lf 12470404365078690807826) (lf 12470404365078690807826)) (lf 1007735) (lf 837755297430192156))) (node (node (node (lf 1122313) (lf 136354475212896) (lf 1122313) (lf 1122313)) (node (lf 3825639445) (lf 81371108376588) (lf 3825639445) (lf 3825639445)) (lf 7852564517) (lf 3359023)) (node (node (lf 10182836929063844724740) (lf 107764957872140) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 1116998273120780468) (lf 747678908178284564) (lf 1116998273120780468) (lf 1116998273120780468)) (lf 13577380161132323242088) (lf 3457393)) (node (node (lf 87971467575444) (lf 1098983324385181746) (lf 87971467575444) (lf 87971467575444)) (node (lf 1035945575395639430) (lf 1044925280483508260) (lf 1035945575395639430) (lf 1035945575395639430)) (lf 13872528070710259515496) (lf 1008885487811231760)) (node (node (lf 127005875364007) (lf 666607517815701512) (lf 127005875364007) (lf 127005875364007)) (node (lf 9076798001593970114710) (lf 1098979471933538360) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 8658067577) (lf 9298167905236374257692))) (node (node (node (lf 2885902347) (lf 8265006135112823734324) (lf 2885902347) (lf 2885902347)) (node (lf 134702591025317) (lf 1098976173398310924) (lf 134702591025317) (lf 134702591025317)) (lf 16040911047) (lf 3473729)) (node (node (lf 5838921751) (lf 134153237331980) (lf 5838921751) (lf 5838921751)) (node (lf 1126004372998013082) (lf 882786896999645204) (lf 1126004372998013082) (lf 1126004372998013082)) (lf 7718199347) (lf 3391869)) (node (node (lf 1564827) (lf 107764958199876) (lf 1564827) (lf 1564827)) (node (lf 1053962173196812426) (lf 8560181056392919564330) (lf 1053962173196812426) (lf 1053962173196812426)) (lf 2056315) (lf 131951596797976)) (node (node (lf 15772115115) (lf 8560054936911655288840) (lf 15772115115) (lf 15772115115)) (node (lf 138003407790235) (lf 1044942872669552708) (lf 138003407790235) (lf 138003407790235)) (lf 17249018049) (lf 12080185396)))) (node (node (node (node (lf 2483101701) (lf 138550948364346) (lf 2483101701) (lf 2483101701)) (node (lf 32439284424723) (lf 9002893888271801679880) (lf 32439284424723) (lf 32439284424723)) (node (lf 1827023) (lf 111057922916426) (lf 1827023) (lf 1827023)) (lf 3490065)) (node (node (lf 13892706439) (lf 1008926169741606984) (lf 13892706439) (lf 13892706439)) (node (lf 7010591510958326464662) (lf 945866977925742604) (lf 7010591510958326464662) (lf 7010591510958326464662)) (lf 7315742763) (lf 3293523)) (node (node (lf 101715094446217) (lf 105014367060004) (lf 101715094446217) (lf 101715094446217)) (node (lf 1564847) (lf 7231925407792333471780) (lf 1564847) (lf 1564847)) (lf 139104933028021) (lf 85771570872336)) (node (node (lf 10805780625) (lf 115455969452114) (lf 10805780625) (lf 10805780625)) (node (lf 8781650092566125297806) (lf 1044932977064902706) (lf 8781650092566125297806) (lf 8781650092566125297806)) (lf 8389566573) (lf 119857237147676))) (node (node (node (lf 4764803079) (lf 119860592590926) (lf 4764803079) (lf 4764803079)) (node (lf 1482805) (lf 1044909887589253128) (lf 1482805) (lf 1482805)) (node (lf 1990887) (lf 1098993765584830546) (lf 1990887) (lf 1990887)) (lf 3227941)) (node (node (lf 5570207763) (lf 882810539452432392) (lf 5570207763) (lf 5570207763)) (node (lf 11511308765289750364184) (lf 127550597431308) (lf 11511308765289750364184) (lf 11511308765289750364184)) (lf 7449731119) (lf 3195235)) (node (node (lf 12550627475) (lf 1098969576328912934) (lf 12550627475) (lf 12550627475)) (node (lf 1613893) (lf 8560172045895129923620) (lf 1613893) (lf 1613893)) (lf 16712130775) (lf 136349106503696)) (node (node (lf 1315106070263537698) (lf 882780298318807048) (lf 1315106070263537698) (lf 1315106070263537698)) (node (lf 14430134419) (lf 9002902921859335503928) (lf 14430134419) (lf 14430134419)) (lf 2105595) (lf 864776895194464284))) (node (node (node (lf 9740205143286557491204) (lf 138555109113976) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 64325255864341) (lf 909817289648668684) (lf 64325255864341) (lf 64325255864341)) (lf 15638241445) (lf 3227955)) (node (node (lf 99516339658901) (lf 111063492804620) (lf 99516339658901) (lf 99516339658901)) (node (lf 1116998273120764056) (lf 936846588960456724) (lf 1116998273120764056) (lf 1116998273120764056)) (lf 1657395039200706664) (lf 3178869)) (node (node (lf 10738704532) (lf 945860937456959544) (lf 10738704532) (lf 10738704532)) (node (lf 57729259986953) (lf 9003056033251550101540) (lf 57729259986953) (lf 57729259986953)) (lf 13872528070710259417144) (lf 6862891440528599253016)) (node (node (lf 1035927981531652258) (lf 6567779555349635563528) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 15101255833) (lf 936857587298123844) (lf 15101255833) (lf 15101255833)) (lf 8658034801) (lf 102266258800686))) (node (node (node (lf 11476885643) (lf 9298239977124063477814) (lf 11476885643) (lf 11476885643)) (node (lf 1098979476296319140) (lf 945857082320945164) (lf 1098979476296319140) (lf 1098979476296319140)) (lf 15503777959) (lf 3178821)) (node (node (lf 14429642887) (lf 860285395295158292) (lf 14429642887) (lf 14429642887)) (node (lf 3959857181) (lf 8560181044298291658772) (lf 3959857181) (lf 3959857181)) (lf 16577880243) (lf 3441023)) (node (node (lf 1564815) (lf 1098986069003329604) (lf 1564815) (lf 1564815)) (node (lf 5033730061) (lf 7231952437086679138354) (lf 5033730061) (lf 5033730061)) (lf 8389615675) (lf 7084387477402337886232)) (node (node (lf 1433647) (lf 801715506637062152) (lf 1433647) (lf 1433647)) (node (lf 68725987057755) (lf 9003056050843736145988) (lf 68725987057755) (lf 68725987057755)) (lf 9482761497348356702400) (lf 131953475846196))))) (node (node (node (node (node (lf 1106053) (lf 12214403126) (lf 1106053) (lf 1106053)) (node (lf 11745452199) (lf 936849886690082824) (lf 11745452199) (lf 11745452199)) (node (lf 8389402717) (lf 114362497728582) (lf 8389402717) (lf 8389402717)) (lf 3285391)) (node (node (lf 1140973579) (lf 1008908577555415098) (lf 1140973579) (lf 1140973579)) (node (lf 31339772796967) (lf 891820483057057804) (lf 31339772796967) (lf 31339772796967)) (lf 13282196226605860044900) (lf 3211591)) (node (node (lf 18143619751945) (lf 945860935041040404) (lf 18143619751945) (lf 18143619751945)) (node (lf 8389140509) (lf 114359142154260) (lf 8389140509) (lf 8389140509)) (lf 68727597867061) (lf 12080021539)) (node (node (lf 6509830173) (lf 122609103372362) (lf 6509830173) (lf 6509830173)) (node (lf 6241689613) (lf 7305793456577180106802) (lf 6241689613) (lf 6241689613)) (lf 16980598971) (lf 8855401009271242670104))) (node (node (node (lf 4630683653) (lf 123158187999296) (lf 4630683653) (lf 4630683653)) (node (lf 92487031319405306755432466) (lf 909801897694150664) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 12987084341976450695200) (lf 1044950576230367314) (lf 12987084341976450695200) (lf 12987084341976450695200)) (lf 3326229)) (node (node (lf 1224996691971784716) (lf 1135043453861691464) (lf 1224996691971784716) (lf 1224996691971784716)) (node (lf 1515577) (lf 115462680231948) (lf 1515577) (lf 1515577)) (lf 16846250155) (lf 3359067)) (node (node (lf 12416458905) (lf 90167202013220) (lf 12416458905) (lf 12416458905)) (node (lf 12953526433) (lf 9002812838871671652388) (lf 12953526433) (lf 12953526433)) (lf 16980549813) (lf 9297861653864642740240)) (node (node (lf 15101075617) (lf 7248535644) (lf 15101075617) (lf 15101075617)) (node (lf 131956429430990) (lf 1098976173398786098) (lf 131956429430990) (lf 131956429430990)) (lf 140754468946164) (lf 6641611578635998052380))) (node (node (node (lf 13355786375) (lf 131955757547606) (lf 13355786375) (lf 13355786375)) (node (lf 3557187621) (lf 801722100888010764) (lf 3557187621) (lf 3557187621)) (lf 7852597349) (lf 3227943)) (node (node (lf 14161207443) (lf 1098953083654496264) (lf 14161207443) (lf 14161207443)) (node (lf 136902151184567) (lf 7305649324896429572116) (lf 136902151184567) (lf 136902151184567)) (lf 16040943791) (lf 3309929)) (node (node (lf 6241361947) (lf 882810542271004722) (lf 6241361947) (lf 6241361947)) (node (lf 98531217785703672605851654) (lf 909817290856939556) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (lf 2039929) (lf 9297969740255699828752)) (node (node (lf 15369412773) (lf 1044909887320064008) (lf 15369412773) (lf 15369412773)) (node (lf 1613973) (lf 1044949475108126776) (lf 1613973) (lf 1613973)) (lf 2056431) (lf 963856087936204828))) (node (node (node (lf 79174032212100) (lf 1116988373153153070) (lf 79174032212100) (lf 79174032212100)) (node (lf 101716973740197) (lf 91265639432204) (lf 101716973740197) (lf 101716973740197)) (lf 7047274567) (lf 3506487)) (node (node (lf 10537312389) (lf 12818546700) (lf 10537312389) (lf 10537312389)) (node (lf 102816351084699) (lf 936849887495389204) (lf 102816351084699) (lf 102816351084699)) (lf 17248952529) (lf 3375481)) (node (node (lf 86441664369572614215221262) (lf 909834889686761540) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 6107521035) (lf 114360350113830) (lf 6107521035) (lf 6107521035)) (lf 17249018101) (lf 100065759117336)) (node (node (lf 32438747488267) (lf 936838891573641224) (lf 32438747488267) (lf 32438747488267)) (node (lf 16711950489) (lf 909834883042984004) (lf 16711950489) (lf 16711950489)) (lf 8657838145) (lf 123156980039726)))) (node (node (node (node (lf 1138823) (lf 138550679928886) (lf 1138823) (lf 1138823)) (node (lf 1974447) (lf 9002839845076273135624) (lf 1974447) (lf 1974447)) (node (lf 794719) (lf 1044943972449714246) (lf 794719) (lf 794719)) (lf 3178761)) (node (node (lf 5301985295) (lf 1008911876090298432) (lf 5301985295) (lf 5301985295)) (node (lf 93696104730989123407855638) (lf 1044942872669356044) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (lf 136905372803301) (lf 3359055)) (node (node (lf 10330428896601853558792) (lf 105013293449236) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 532543) (lf 1044916484390486036) (lf 532543) (lf 532543)) (lf 13724936103172250566708) (lf 16643981347)) (node (node (lf 4362346513) (lf 13960208492) (lf 4362346513) (lf 4362346513)) (node (lf 12322920488879339945998) (lf 891810588928819250) (lf 12322920488879339945998) (lf 12322920488879339945998)) (lf 16846250171) (lf 98966515908636))) (node (node (node (lf 13221568645) (lf 13825065032) (lf 13221568645) (lf 13221568645)) (node (lf 102816485367955) (lf 114358336847880) (lf 102816485367955) (lf 102816485367955)) (node (lf 942181) (lf 13959528540) (lf 942181) (lf 942181)) (lf 3391773)) (node (node (lf 14026940559) (lf 12818571276) (lf 14026940559) (lf 14026940559)) (node (lf 35737953558553) (lf 134154378182668) (lf 35737953558553) (lf 35737953558553)) (lf 8389533805) (lf 3408225)) (node (node (lf 6107144219) (lf 860288695038050342) (lf 6107144219) (lf 6107144219)) (node (lf 581699) (lf 936849888569131044) (lf 581699) (lf 581699)) (lf 8121147495) (lf 102264245534736)) (node (node (lf 417827) (lf 1099005865245966440) (lf 417827) (lf 417827)) (node (lf 1728595) (lf 882806688208945208) (lf 1728595) (lf 1728595)) (lf 17181942004) (lf 8264952078723155656732))) (node (node (node (lf 13355901063) (lf 131956025983066) (lf 13355901063) (lf 13355901063)) (node (lf 64324987412517) (lf 114359141564428) (lf 64324987412517) (lf 64324987412517)) (lf 7315693637) (lf 3260715)) (node (node (lf 1220629) (lf 90166329114636) (lf 1220629) (lf 1220629)) (node (lf 136901614280857) (lf 738671709997269012) (lf 136901614280857) (lf 136901614280857)) (lf 8855513644349823500462) (lf 3285391)) (node (node (lf 6241361933) (lf 945860937054306354) (lf 6241361933) (lf 6241361933)) (node (lf 1035945575865442498) (lf 1044949473765949476) (lf 1035945575865442498) (lf 1035945575865442498)) (lf 70926621122665) (lf 927820693310603280)) (node (node (lf 10847144912192639614982) (lf 6567707497755597504520) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 12618104422856248672278) (lf 945857084065988664) (lf 12618104422856248672278) (lf 12618104422856248672278)) (lf 1958111) (lf 1134992876326420508))) (node (node (node (lf 2885787659) (lf 837768491569725492) (lf 2885787659) (lf 2885787659)) (node (lf 134702322573477) (lf 97862709297164) (lf 134702322573477) (lf 134702322573477)) (lf 16577798375) (lf 3350935)) (node (node (lf 3691192343) (lf 12818677772) (lf 3691192343) (lf 3691192343)) (node (lf 855786745484361882) (lf 7305793440084505690132) (lf 855786745484361882) (lf 855786745484361882)) (lf 7852679219) (lf 3539321)) (node (node (lf 1564833) (lf 107758515617860) (lf 1564833) (lf 1564833)) (node (lf 1053962173398212802) (lf 7305793452179133595690) (lf 1053962173398212802) (lf 1053962173398212802)) (lf 17249018041) (lf 117657945423896)) (node (node (lf 11745452171) (lf 8560036922513145774088) (lf 11745452171) (lf 11745452171)) (node (lf 104576584825608357357961242) (lf 1044949475913433156) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (lf 17249050817) (lf 100067638165556)))) (node (node (node (node (lf 7158066364012550996100) (lf 123157785346106) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 131954281660560) (lf 882780299929878536) (lf 131954281660560) (lf 131954281660560)) (node (lf 1843423) (lf 945866978596896842) (lf 1843423) (lf 1843423)) (lf 3375377)) (node (node (lf 11745222795) (lf 9298167925027583557696) (lf 11745222795) (lf 11745222795)) (node (lf 135802102669491) (lf 1044943972181000204) (lf 135802102669491) (lf 135802102669491)) (lf 136355549880550) (lf 3539279)) (node (node (lf 10268893321) (lf 860285396368900132) (lf 10268893321) (lf 10268893321)) (node (lf 1581247) (lf 9003056024455457079316) (lf 1581247) (lf 1581247)) (lf 16443662517) (lf 7084234350616960499728)) (node (node (lf 10805813393) (lf 115455097012306) (lf 10805813393) (lf 10805813393)) (node (lf 114912858300559) (lf 114361155420210) (lf 114912858300559) (lf 114912858300559)) (lf 8389615733) (lf 10469572636))) (node (node (node (lf 882795696851320965) (lf 16107044936) (lf 882795696851320965) (lf 882795696851320965)) (node (lf 8929043885775664726162) (lf 1044909887320719368) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 1925349) (lf 134154378182764) (lf 1925349) (lf 1925349)) (lf 3522847)) (node (node (lf 936836693155233928) (lf 860278797419986952) (lf 936836693155233928) (lf 936836693155233928)) (node (lf 66524816023605) (lf 127550328897548) (lf 66524816023605) (lf 66524816023605)) (lf 7584211023) (lf 3514795)) (node (node (lf 10537361547) (lf 1044940128051331110) (lf 10537361547) (lf 10537361547)) (node (lf 1630403) (lf 9002839860469435924516) (lf 1630403) (lf 1630403)) (lf 7986667575) (lf 119856431841296)) (node (node (lf 1466531) (lf 666607512983797768) (lf 1466531) (lf 1466531)) (node (lf 12470512451469747699730) (lf 936857586492817464) (lf 12470512451469747699730) (lf 12470512451469747699730)) (lf 1007727) (lf 8264979100320919928860))) (node (node (node (lf 40133852274697) (lf 138553498501216) (lf 40133852274697) (lf 40133852274697)) (node (lf 7852204085) (lf 1098959680723648524) (lf 7852204085) (lf 7852204085)) (lf 6778560549) (lf 3506479)) (node (node (lf 10182836931262867980292) (lf 107758515421196) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 9150449853405433594008) (lf 765693307761541140) (lf 9150449853405433594008) (lf 9150449853405433594008)) (lf 1657386792662171752) (lf 3482023)) (node (node (lf 87971467575444) (lf 882810542673657912) (lf 87971467575444) (lf 87971467575444)) (node (lf 8486466157489704943750) (lf 90167201988644) (lf 8486466157489704943750) (lf 8486466157489704943750)) (lf 113643749955258445950943288) (lf 1116971880478736400)) (node (node (lf 127005338427527) (lf 8559955857719852957704) (lf 127005338427527) (lf 127005338427527)) (node (lf 1843415) (lf 1044936275868319800) (lf 1843415) (lf 1843415)) (lf 8658067569) (lf 9298239962830412316700))) (node (node (node (lf 5033517067) (lf 1135006070465953844) (lf 5033517067) (lf 5033517067)) (node (lf 134702591025301) (lf 882806686598234124) (lf 134702591025301) (lf 134702591025301)) (lf 16040911015) (lf 3506497)) (node (node (lf 12282175639) (lf 134148203995148) (lf 12282175639) (lf 12282175639)) (node (lf 4362559541) (lf 8560172037099036901396) (lf 4362559541) (lf 4362559541)) (lf 16577896691) (lf 3416479)) (node (node (lf 1826971) (lf 107759388057668) (lf 1826971) (lf 1826971)) (node (lf 8634058124478159274122) (lf 114360618549290) (lf 8634058124478159274122) (lf 8634058124478159274122)) (lf 8389615731) (lf 136349643374616)) (node (node (lf 8633913991695749628042) (lf 6789203534629336137736) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 1126021967331868826) (lf 107759388033092) (lf 1126021967331868826) (lf 1126021967331868826)) (lf 17248952545) (lf 117659824472116)))) (node (node (node (node (lf 4630585349) (lf 12885491776) (lf 4630585349) (lf 4630585349)) (node (lf 63225878470707) (lf 936857583271591944) (lf 63225878470707) (lf 63225878470707)) (node (lf 1843297) (lf 1098989367538188362) (lf 1843297) (lf 1843297)) (lf 3522833)) (node (node (lf 13892968591) (lf 1135026961187029064) (lf 13892968591) (lf 13892968591)) (node (lf 9076653869361651925158) (lf 111056849027084) (lf 9076653869361651925158) (lf 9076653869361651925158)) (lf 7181262891) (lf 3342675)) (node (node (lf 10268876937) (lf 90166329573412) (lf 10268876937) (lf 10268876937)) (node (lf 1581121) (lf 7305712384087305895972) (lf 1581121) (lf 1581121)) (lf 136905641205941) (lf 6641530507245635469328)) (node (node (lf 12953329817) (lf 1098993770618060882) (lf 12953329817) (lf 12953329817)) (node (lf 8781650092566125265038) (lf 97863783383090) (lf 8781650092566125265038) (lf 8781650092566125265038)) (lf 8389566557) (lf 123155772080156))) (node (node (node (lf 4765048839) (lf 123159127523406) (lf 4765048839) (lf 4765048839)) (node (lf 3825639475) (lf 9003056017858387312648) (lf 3825639475) (lf 3825639475)) (node (lf 1990891) (lf 127550597431388) (lf 1990891) (lf 1990891)) (lf 3260709)) (node (node (lf 3422740499) (lf 891817738707189768) (lf 3422740499) (lf 3422740499)) (node (lf 106115288719541) (lf 1099005860212703244) (lf 106115288719541) (lf 106115288719541)) (lf 16175194347) (lf 3228003)) (node (node (lf 12550627467) (lf 860285396771553322) (lf 12550627467) (lf 12550627467)) (node (lf 11953940559313576148996) (lf 882795694166409252) (lf 11953940559313576148996) (lf 11953940559313576148996)) (lf 16712130743) (lf 138548129792016)) (node (node (lf 1315106069256880132) (lf 891787497707765768) (lf 1315106069256880132) (lf 1315106069256880132)) (node (lf 8929206034056095482002) (lf 909828285973217336) (lf 8929206034056095482002) (lf 8929206034056095482002)) (lf 2105591) (lf 7600923335263932383260))) (node (node (node (lf 84122371432583) (lf 7084360467899201519662) (lf 84122371432583) (lf 84122371432583)) (node (lf 3557072917) (lf 114360215437324) (lf 3557072917) (lf 3557072917)) (lf 16443547845) (lf 3277107)) (node (node (lf 10537345173) (lf 122609103093772) (lf 10537345173) (lf 10537345173)) (node (lf 1531963) (lf 801722103706828820) (lf 1531963) (lf 1531963)) (lf 16175194345) (lf 3277173)) (node (node (lf 270359) (lf 1044940129259290680) (lf 270359) (lf 270359)) (node (lf 57729259970569) (lf 1098968476817391652) (lf 57729259970569) (lf 57729259970569)) (lf 13872528070710125199416) (lf 7084252369413516525592)) (node (node (lf 1035923583015338118) (lf 6789140484234552836104) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 16711868569) (lf 891820484533469252) (lf 16711868569) (lf 16711868569)) (lf 8658034785) (lf 105564793733166))) (node (node (node (lf 13624369291) (lf 864793387868880954) (lf 13624369291) (lf 13624369291)) (node (lf 1098979476296319124) (lf 101161244229644) (lf 1098979476296319124) (lf 1098979476296319124)) (lf 9076870068535266164902) (lf 3260741)) (node (node (lf 14429905047) (lf 882810540257738772) (lf 14429905047) (lf 14429905047)) (node (lf 8389091381) (lf 9002902902068126203924) (lf 8389091381) (lf 8389091381)) (lf 16846315699) (lf 3506559)) (node (node (lf 8191210140627507527822) (lf 108864469827654) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 7315628107) (lf 7305739413381651562546) (lf 7315628107) (lf 7315628107)) (lf 8255135803) (lf 8265006119719660945432)) (node (node (lf 25841409253391) (lf 8560090965708674318344) (lf 25841409253391) (lf 25841409253391)) (node (lf 53332555816989) (lf 1098986069003436100) (lf 53332555816989) (lf 53332555816989)) (lf 3162371) (lf 136351522422836))))))
set_option maxRecDepth 524288 in
private def p19555 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x16ea219c6bd086518de35d84328c6b1b0421941678c6a059a319c63702cd18c631981668c1318c40b340058c120012302c605000917fe2ff800498e706a42268c7287df10441f743cf88260f3a1e8c41307a10e4620a839087730ccc1dc4425881e1092210c40f0841108e2078422998b064c6664caf86323312036c41900d90cae18b832a99030c646574c75859632a2372c191193d075e24f86e48137026c0eb4aad8a022ab2635c45118e931260db8c6a885b0cbc6404033866a00ca1dfc3191891082618e8208839306c40e443a1883a0e821a0c33506810dde19c837686e30ce41b8436f86720dba1cdc41d07350e7e20e839e853f0c6c14f42a386360a8a152c31b05490bc618c82f085df0c6417741dd836607720f1c1b303c508ce0db8232846f06dc11b435586760efa0edc1b303b50cde19b835487ab106c1ea429d86360a72150c31b054108ee0db823a846b06dc11a4239836e08e20fbc1b503ed0d5e19b835686a70cdc1a9434f866e0d3a1a8c33706a10dce19c837286eb0ce41ba43f788320fda1fcc41907f1105e20b842c992b118464a46bf83621afa0aec1b702b931b618d8c6c99bf02ec1128c9d01ad3376358862b8dd618aa323c0d70c8e0cfa295c43d0a55336e33386a58d6e1a92332c6eb0cc933660f682ee99af04e40a94cd583b6077400384350391334e285833f0d021b82668c0bb1969333e31286e088f711ec2398572812f026c04b8016867f0cb419f4ccd881e179c2124ccb903e1db41578806999316142d44cc7833a04aa662c58705e110a62078428998711cc24a4cc1898212fc2204cbf863603dc14e4cbd8d621ba637586e8997732ec3b582b10ecd32ee15d82b3100927564ea814d029e26da4eac9d50292271265cc37b07122a9265bc5bf0b8a169265ac32d004e0354323833e901b20343bb42f386320bca659c16902e204aa329c66f0ca5203641582af101911de23d84770ba508960d78224996306540954caf8b0e0bca645c5eb19150cae2f7832a8d8f119c01e848b00ba1b1c309c6ab0c2532b615180f701f601a2655c1b308e60772654c317033e0caa653c08b04090bd618c82f4994b0c642c382f4954704e40ac44cb8892122a16fc2df0ee5131e26584c708812a260d6806f03d50de65448379151a0dec55c437995122a8c1bc8a9099470d7c224833e95470dfc544caa3153e0e145444ca1806203aa5fbc38106fa2fda372c1ad00ee07aa340c6ab0d011afe231803503911a6e230852a8cab02f4012826518ce194662f80d48c4b1aac312464d89c6137c2e941c183521a6c367863f0381191e34186278cde189a30dc43b087a164a0f0c47d03c1075e2e485c703ae0822213c3170bf6069c19542df84161d8c108871504261dd418b87050e06103c2f1819101e6109c16f813902821d6c1ff877085bf103c10887150322084c3ba85e30e061c1418b820b0ec603cc21382df0a6a1de4205875b0332056229ac5ef0b550b7e2c385910ef20ff43b840f38322178c20784b9062a022c16f86ad0d661bec36b86310caa1be430d86d50406081405380a909b2136c0f28469007601bc00c849d088a07ac328864d0d561b9430486bf0c8e001421981cf01e614d40b385bb025a15d417a420389720c540458202993f103c2f18426992b06c413c8c9483d306b427782e1044619740f44c9d8c42196e378865a993706c41398c958062072260ac095016d2f965f2845508a22ffa5f2cb3f089a2d02556c0cd077d0a3e189828e8c5f1bec32a4151881e109c0a886af0dee18ba2c0c5830b0211020efc1b303bd07860d981e095372a6c5f88c9517c92a6e54d837d06f62ab254dcc1507122a6a64cc3170655325e2c285aa992b0e0c1bd8a8a992712e426d4c9199222fc41c38aac99230e141c58a8a97db2aa4617838917d9323e33b86b58d6e1ad2646c3190b1e322e25f85d29913106418c85910ba500ce0198340990f146c2d4415d8a02033411b415b82b605a40ae4c8584a202ec06b4c8388960702640c46b007e0d2263fc1bf18fb016c379c63b0c231bcc3084c7b8b0e174a63cc5eb0b4918a635086fb0c5131de2cd850c837b06a40de4c758352008c0e14c7384c2070a366c6e50d9931c61308c6f8b3a1432303c6070dbe1432636c54501fe0a82635c4ff0b2208e2634c0bd01ad319e22a8265038531960c38167084a18c437d86ac98c70ccc27680bd0771318606b8c5f8c7e188e367862298bb03c4298811118b7157462cc62d0d6e1bb2036c58507ed01ae036800700d5158e2b1856d0ba5315e19c84a901020dca624c58f05e116be20e84cd074116b62d685bd0b5d1b460db827118910e7620e839c8d171aac34546858b76136c37c86fb0da1180630086848c971bc432546c588ce0d1a301c6030d89197e303865e8d0f180c3434c5589ca124a322c6f10c8919ae32286f10cd5197632e86e50c99314e0558c518d66313e36b861a989b03ec07c80168c1b022c05441e180a20782305c4b90bc610440458191084e1ab4359860d0c161a9c30d86d507e2029c1c184d89897312c15b82a91019312e41582ad1009312606184fb046d311e0b5817102b12eae6238bc107122eaa623c38306fa2eca622cbd504c22cc20dfc1a9037d290e6228c47003200745214c47988a273401189b6988b006c01080251371) (ReplayFast.packedGroup 6 0xb84544c49d15111ec617082268f571eac3d482fb0f61336e2a382d6925f00946ba486d878a15ca435c471066d21a628586cf0c7d0a4649789151ad20a4418d831710d60c6443485c90b860bec2d5886c925f0a4418c831b1afa24b44978d6b10d207e4170892a925f35f449686bf126235dc148831b062e24ec6b888f919b6009c6b1886b09de0894330865b0c4a1b7406a850b02060aec169892e9afb0c6418d8235046610e400581c89ac7358c128892c9ae324ec18c831b062e34f40188d71125a0724122845d125e35b66b682d49aef35f449d845508a635da6becd7d0d7e24c422789389afb245422b83c5126135de48a86bf126135d606a86230c7e070a6b7c4ef0a15336e18c831b017202ec119892c926f142c45bc6e30c86070a148c31b062e35f41698103054e35dc48a8d750a8e35bc090857102520f7c47c8937116e009422586c70fee14dc07a829119b60f426bfc4e5042d35f66b78317125e35e41f28d749af31d9415787f29aef35d46b7817b02de35e464a846111f2072401688b70ad635dc4974d799aea0c6c18b8d791af70f941694d799ade35c447c8d7502f6170c0b785cd125e15cc22e81c9005a22dc6bbc12b02121d926bacd6f06360c5c3ff82d5125e35ce15887f29ae324ec18d83170062072422e89371ada1ffc16a8553125d35b62e1831b0b9a0c5c6b685729ad3358c496831b062e0904127892f1ad224ea6b7cd63125a35bc12389149adf358c496831b062e35ac49d8251048a23e44978d6d82420b4a6b5cd63125a0c6c18b8c9511f2090c4978d698ad60b526b3c02d1acb11840e44d6386320c6c11a82331a7a10e427d800b11f2072449d826512291aee18d831d008a076a188c3110afa1aea331c6630ce135863d68877060221ba686cd0d037d348627f8d209abf2b9c5e58265165d06ee01281ba9abb14c42aa4d5b832e0562379c6f3038535660a0859107ed182e0c680570c1533ce67983249aaf150c1524d558bce354e0c88428852314dc07a82909aa303c429883ce9a9f086428182808cd319a435c422b989a005c11582a09a9b12144294d4b890a21726a4c0ff07a92f9e298855881970de437b8be707123072063c0cb018e05fa3e9c40708120fec3e94d4781d2054a687c18d1a1d351609c82f49a5b015c6964d3b899a027c1cf4d2f81ea34ea24cc1830bae02146974497892e10d424c4d4398a2029a333c0f50a6e059c333828e81b30364070801699cf06446734d418076073a69fc057022131960c38c648d2712dc1c786930d65086e07a821a9a7b030c119421b88260c4429b821b051e19a42dd4d3b8a6e0a3a68bc01101d51a4668b86908d2f18cc34b4d398c5619cc19241a7834e17ec20b4d37834a17b420b4ccd999a0e3a68cc19b1a3134d604680a69a67134410b4d319a1a0cfa697c4af18ed32960f68ca4826b04d409b80169a5b03bc0884cf582760562305c42919ba044a2bfccf5064904ce099857f0c1534ae2df85c50b5534a60ad8aa302b216ac2d681370b063254693c1f703f534962f685870b55348e1f1806a86c70d8c25e838e9a4313f42e94d1f83322a8a68ec6030c75346e25381f698ef022c25c8c76999b33340534d198bee105a68bc6a307a1345602b80a89a27339426c4d118322015c687c42919ba0442686c6430d0533a602b8ce89a1731341514d09811e0e42683c53701ea0f42682c0f70541340e07b82a29a0301140ef4cff88e6077a67ec0f1022133ee25b838e99f311f419b4cf782e602da67ac6770d6a10a22d9c19501be055226ec1410b220fe226bc4dd0b66135a679c61d0ced33c601681c899cf339c0544cef989e02a222cc459092933b636a84da8db719e436d4ceb805a3212674c0ab19cf313c359842899cb1b642144ce39906019a670c4250db31ad436c4cd99926187e30f80a8999b1a3c30b4cad842201aa653c0b300d5328e25e820487df15ec1f74c918dca322e62880a88ca7194c31a4c878062321622e81c899070104021817e98a7314c3724c7f82ce1b0263bc0a709b2187e30f86da98e3003c0314c67898613a2632c5d917ef102c21240f3863203ca5f6c40f18c9182e1fd860a901b0c6c65646c786ba1b1a0a8c18702a107a612581e88e03007463f46ff889a31da37ec45518e11bee6488bec8df30c6466c46f787062fda37ac01f19451bc62c18c8a8dd70c5465346d79976203232ac1a90ca91b1619786c48d6f009463346ab8352320a354c027190919ee2f48c86844306bc11041bb835206ea192c30f064907ae0d681ea8c1b063c3064349865e0d22148c3130521073e0d581ce839b06ac0e641d183560742102c3150409070e0d481c2844f06bc1134223835e088a1dbc333076d0d1e197834686970cbc1a543b386660eca1dac33307690fc620883f0871f10541c746338cf618ca33cc67b0cf119a633d86688cb319ec32c461f8cf6187a0b3c6b702cd1a5635b86948cdf1adc354461d8d6e1872316c6b70c59190e33786428c2b19bc30a40058d56001234ec6ab0d391b5636b86d48d271b5c34946a38dd61a8a36fc6f70de91aee37d86ba8c131bec30446a78df61a9a350c6fb0d411a3e37d868e8cc71bec33146cf8d9e1b7a336c6cf0cd918de37886368bff1bc42ff46998de21a622ddc7010b751b0637f85ba8d7b1bf42dd46bb8df2)) (q (ReplayFast.packedGroup 6 0xc6c18e823d04ca08cc11a801509d610fc27d81f7128a06fc196801f035618e431b849d1365087632181bc83cf0c7418b821683c7119c24441d785c2250a00fc291122a007a0bdc43f03ed01de05e83190636140411d84fb133d00e612d81c2803f24cc14883ab03ce343449186bb03c606cc18d831d03b6077466a89170072003c21a843b08ca08f400f88bd117622e445f8c9b1b1e22d4462802701760ec40818cb4803f0c6418e831b03ba10ec0ed800f03ee06cc66a823d08ca10d401c891703ce343449181e3003e25944ab894712860cbc1ae8c9b1b1e06bc47f897b017613bc17081d7044e259c48d8660803f0c7418d81dd0876076c0078465087a004401c8917036633540f38d0d12461aec0f188bf003e01dc0bd82790762127c27a821f12b208744ae421f863a0c6c0ee843b03b6003c232843d002200e40f18d8f1302267c10ec21f0b9205d41a38349071a0f341b9821c893f06bc1968319063a0c6c0ee843b03b6003c0fb81b319aa08f4232803903c60cfc33e86010cb618dc24f8d8f1226251405d87b0893f0c6418e81f712b225041a3849f071a0dcc4ad43b184f208f418d831709de0ec416d854719a50ec6281827e84f306bc1968319063a07dc1398c9512b225044b184ef05c2075c4ad8373071a1b1410fc6010cfa0cfa0bdc1af03c61aec45f832d06320c7418d81dd0876076c00781f708ca00e40bd816f043e25644a0812b192a258c27782e103ae256c1b9838d0d8a1a1c219849d12c1087e08181e30d7622fc0d9831d0636335411e81dd086a076c00780391936363c10f8cd11201087e0d7832d063210ec18e81f708ca360447d891305c213bc0eb890306e60e3448486c50b3e181c34441d7893e194c0eb4077803e078c35d8d0d117e0cb418c831d0636077421d81db001e07dc232843d002200e448b89230b9205d44a4893f035a0cfc33e8601068e0d241c683cd06e6252c24f80770c6e17fc1d8894f043b0fe41aa41e79a1a248c35d81e30366170c18d85cd063a0c5c1538d9103b6077466a89170072003c21d846503ce252445c801f043a1b1c08181090dae25cc47e421d854e05ec0b7831b062e154c65d8d9312a9079e18c831d03ee22fc153817b02de0c6c18b81af1b2a007c6cb81e700ba183c30a86c90996154c65d82b10256204464a821f130235dc4a241e7803e06bc19682a70632170c18d85cd063a0c5c081810905660abc36b84cb0fbe20442b986c3043a09e42ff81e711f5365e15383190b860c6c2e68317100620146cb86d70ae6147417d880e9b2f05ec0b780e30255020e04185fe9b2b22cc1c488c29b23343435d88bd03c625941ae803d08ce248c0d9831906360c740ed81dd19aa245c007843b128e07dc0d789431b22365424586c70d86006c47f8c9512f613bc6bb4d95854e05ec0b7831b062e154c65d897b1b2709e40954d91854e170c18d85cd062e040c08486d711fe25ce64a8572917f0d641af88be9247248c4b9844f1359363e0d9831b063a09d466a4923888a11244ba43ab92660eac491844b08922462491c97308ae248a318c6650c610eae14889330755363618c831b018608ea6c5c0f117ce362662c810c9b0f14842b94d799af21fba6c0c10319a1336e0818cda9adb0c6c18b8d6c9a3b3474243491b8d16246c1b94969895a18da48bc31906360c746c081da87570c6418d831d0756343448b89691b03004411d843d03b925a618d831d03b5245e0f1831b063a251c4a4891712a6076c0148045117225a40df4d6986320c6c4bd8d69128d0eae1d58d0d92e626b41c488ec92370e341a343ab8756246c35d88bc9237246c35d88c292371aec1c288c08757078c1d5896512360d7c666c0291a6206fa1d5c3ab123224941c2891c92d3007c1c4837b19990eae233835d007a0cbc0f185d102fa0c3400e8d0d116225d40df8d810c8218ec4a186130c06361402d84890742028426883ab12d1343600e832f1a1a1bd2666c46706ba00f431c86410c76180430986030d8a017402d8489031202342698ccc9b0b0c6418e8d83895202040fb4d8188ce00f40d7849d037e18e4320863b0c0218dc30986030d8a0d2427a84f309e20174244848b096e35442ee86a50d8135de233832f1aed24ce1488933063a0c6c21a81dc9aef180431b86c5093e12741c68373130935d624e8636927710ec1b94933852224cc1a04939817a13b41db493580ba1846308863b037d24ce18d831d000e076a498c455135d1a761dc869d0c8100160028640925b17240ba83c107ed078e18d831d08fa01440f1491586360c7465548f988b600ca148c29111f224541e38930922b24d41c2893891a30e4c62b4337808e0cda148c93511a224540d48d7512761adc4688915125a0094148823d126619026bac8d1122a0094148823d078a24c422b8d74926718944994d7583861904312892d1267053406b492d817a02ec4998501125935c608182da8a030c6418d80cd819a140411d4d6b805e0d02366c6cd096124ae06a8ccf0a1523466b588f911a205bc0ba81f902a624ac0a48d7112720a442e483190b860c5c3d982e1125a09bc49d85a70b3a1f126b8c2910b920c642e1879305c20bec49687a504de169a6b5c2910b920c642e1827904da24ec49681f91272169c495859d05c220726b4c4fb046921c617c88709ac7) (q (ReplayFast.packedGroup 6 0x1082563c9cf1599287e50f8ac69673121459d46f386be0d7459c40598de6016259dc5e3167610a266ac0c902fd316662c811097572eac5418a7706f629e2607c5a10b3a2f52514ca3d14520e0c4e349db803a25241ae803d18f91b3607f82a2817302e431c466f947a2fec1ad8c0e8c7b1b3431e43b18ae2125a0afc1b90cde276c1268a008227171c2e083b0821f044c0af810e968b2f5c506835f17652b1e5a28ac704a22c7a669cb3f14ca0df45a44cd18bbe236a62dc05103bd2f762998c5b17b9333e33789ec944b289451f835914393316004800f00d1010e022804305492cae2ef868b831a10a2324cb291656277a216c6490d1610b2638c00918e132f64f6835b16892cae1ad8b2a99770f041d54cb5868a0f42650c35d06be2f8264ec0e30505236e46d8428993714cc2ae4c7b997a10a263ac13905e51af635e855c89ab13542ae8c6f8dd21b4a59dc6b30daa135252dcc6f16760e0c52d4c6f87120dec52e41bd837a035a635cbff18460df45604c61832e054a113c4ef0176089a62ac4870a0a18da112c0bb0449184600e86108ca7008c329446580461192333c4130ccd314e0c48ce8980b12841ba421f888e087a13cc44d04f12f760c48d2c92bf06444af4ba5804606fa4aac02512a91b1e18c86c686c7023c1b14b93836233524b9c27312e51ade0d486b6962f17bc63a4aff88ce11a45b14adb88da11bc2e94aad88b635aa544c533051d28560f686ee9423013c1a849cd82e205ac0aa404b809605fa4cfca11133e27341ae8bee933f267c50a4a119512267c5084a89939a2f7250fca1f049e093457f4a1f95b609945c949cf939e2e941328ae0939f093c1268b16939b0d7c1ad8c04933f28c41ac8a1e92e7325464d845d1ad91846308805892db348411c4965883a02540bf4713830a063c0c5871292c72c1c5a6826518612586262844092bf022c6a186e492bb17042e385a492b7066464c49598bbe2f9a112c4ef044915ee012857a92ab09640e1494f88c209d40e4494b8d16190246ec26311b9252600e891292830a4c16a45cd804a173249fc2751acd23f6094802f11f923760a6859f11b924ce230826f19e11a3601d89348c2b185434649238322314a48dc1ad088a35d248cc0c304da08e421c81c8922b13b428540eb802a03aa489c44b037d1a5e0c985e7064a323c662438f8d2e0e3a484c08d19cd0476015811d11fb011403448fb818608e2471c6d909b11af637486bc91bb13b445f8c6891b732f42ae467f8a8e0fa2303c6070cfd106e27d82388677106c20c833a91a7035445fcccf0a1922f629385a8917722bc21248b98bce22d60c9857e8d071a0c19248af8db2136a341cced0ce9189e0618ca0869313bc05d833f0cfa1a0c33f865b0c4e0d2219dc33b15591ec610882dc8efb011c1a846f58a6203c42f082bb064a19cc31586a30dd204441e8835d0ab91bbe2c8814105e91b4618383010ef91b260288cf88d8f17ac63d46bb817613bc12880d50d133274113468782d233da340c57109291976113865d151119be337824f04a22732337c9cf04ca2772329cc6118d5194634c86208c1f172c27445cd84be05242bdcc61038513d62548374824f049c08c817e868f119c1ae803d068d09e6131827902921b843128c6889d7161c2d344cb88d2350224fc3a506a511963288c6a87e317142df83b18a4a169a1d5c5451a910d9621b843507260d4c0f9c00f06e504fe0f9813f05dd0d2636782270d520c04286432d88ae00a40e140038006089a148c6790ddd07362f085590dde19e419240738bc20c92032c06500e623320dec5ff0c4101ce6be81bd11de01dc039850111aa232411e88e3004e09e4370862518d2053447341bd91ea06ee18c831b09f609bc11a40b98c8a073203bc319063609b469e407380e6114c46a407380ca01cc47a844f06320c6c27d823504de2492039c219123235a4137897a80cb0864032845708aa35a44bd823d04e223fc012807703761904312829101ad01960de88c900e60cb4032834880ef02e403b4349805209640e186410c7e1b3c312850106360c5c47688e3017a0354081834911ea13b465d850a8693040c18d83170ad21b5a039c32d005206f40328501115e238c46488d300e60d2447a407384ca01ca1a4c319063613ec1358234865b06f410c88ff06920cb2039c1c309da02f4199801f03560c3431c86410c7e1a6431286cf076e0ee463480d50a16143429880f10af6101409781810baa157462e86ed007619bc0b385ff00e60fc21a4c23d04ca35a2196c0250a0225ac0e186410c4a31a4148c14d12d909e62768c6e837b019418c831b0da2363469e84eb047a09e40de863f0d9e25ec37e897484f30c6c18c8d3d047a00a445b831b063234f411e8d8d087213ac21e86d104f2142c4d78c55132109e618d83191a7a09a46c68439087a151c24a895f06360c5c0718cba80cb0c6418d88d5005201943688d8d1a7a13ac11e82690d5618fc36788f511a6087e2a9850a80cb232446a8029065a007c2348501043e1aac31c86410d02019437a833f06b21a6400f81ab11c622cc47088db017a13b40238637076e0ee41e6836506a20e4c46e406580521aac32086810c4a0cb428083190636238c47a80bd09f61bd406a823b1166040c005801100ca02cc470421f91aa00a400f84690632) (ReplayFast.packedGroup 6 0x3360668065128e01de0fc81d680cb019403b8974819b0c6418e87dc80ef0c6418d80cd037601dc4b5897b04f223fa486c46909111c6e18c831b04d208ca22cc56908b11a460c5818f0e3512f625e869091d706b403785fe86770cec4a8897086770cec49085cd88c600d601a8340867725444b8833b08aa0f144d5433b91d625444b8833b078e243219dc33b0b9925464758389135122de22a88b71b4d0cee05e80bb12a20cec4cc40b9817206fa647cddd191e344a6f8c13b0336055a6f7c2bf084d32a60a0859105e52f761688ca88b1b0acc5ee45898b1216342204ded812a0e7a6f5c0471bcd23961e088e492170f1c4854de98be213a26d1c2651b45379e01680688ca3194463443b389da104420983b28d3f04c41dac69f0c861ada098c411082602f41da40758c9601d40f581310bfd12c62ce844d09612dbe67884351a0113d618d853f0ba511f604084f480a3014423e49e1891e123422046f396de2dc41ae89f08dcf278437986e693c71cac02b876488fb11f41a949e193d227841ac89e29bcb10ec21b8494926f348411a44f988aa24da27bc4f909ee174a6cdc18f0bc2366c1924ca381b6039404b408f811e328a45ac5e5116914e629d85390881378e19281650ce618ac69f4de18bea0b344ad4ce5831e33926efc2cf092d33ce1648d0299cb33cc05443d181e20f42649cce5192534fe0c48d3e9bbb178c6a94ddb8bd216926ecc5dd1aa61ac435986e90daa15546ebc5b909b5375622986a909de22fa5c2c34f170a11e42e94bbd886a07223a3c7471779374e24287fc9adb12146b68d8e9b97372c41d4dd18972363a6e7c0dd02b5363e2ee8d8e98bf03dc09540d3804a070c62f80d29b9b12142ae4dcb8fea0c1440f4dc9808e019a6e3c4a506dd371628d85ac9b4317746d04dc3833e0caa6e0c5270b5936fe28e85ac8aff179c2bf4dbd8bc222d26ddc457017a24ba44ac2fb0f252206409879705f2207a3dfc7bf11020c0444a48838f2a20b418088108faf0bec3eb474d8e9a220a44cc5e30bb2226213cc02104f12d6e22b8b5a9aeb06246ba44fb84de13ea313c26d0c4d2a261598a889a1312f46844da3803a1aaa5a1c541168531d62c58c748d9b15143664c5b88fa316a1c7c415071d2eb66d18cec94f72f2453d8389175936e60d28416821706340854db7801600440344d819b0207ea236c46d08b6124a35dc2e10d75004e006801300d133860d283a51829238e2f188e3167513662f18ce109b136d640f88390562201a6d9c81f10720aec3b646db8db6344a6d8c229195d36be4dd835f14ed34c64138809056221524e3c193030e1e524dfc9bf06b2271a608c35f06b6304237ac18b0de91b6e36d8c58865b068c1954029865a115c0148d309b5b0a0c14982809b57112c6214b5b889e11245ad4da98896114422b8bfa9b4f13b42864611807618426d2c8270f3e0be440b48bb8bc622ea503cbad140e0d7c5e34c7d803a31f40e14b63889e2f923bfc03d00762d8a3b0c7610efd368e2f188ae9b13062c15d8d128eff36243bf455b8bc2156c1924da199da12144574d8f890a136a689c5e5064931662f284d897cf2cec36cc6d909ad2a5e1ad8a969117178c68947b78a3a15ca3b0cd89031606143b0474d8e9a0bec18387b68e9b222c17c87d4877b0ef41f446f783da35122e7c4390471128e2ef8c7b12b10de62e885cf094607dc6c7807902fd032e1bc80cb0dee0e2c1c38be88ab70a442ad47438e9a0c243a141cf807e073a1b3c0f118b22f9a002c3670009367e074815a97ef17545fb4d9d85fa0bfc3e24d9b85222f9a6bec25f161935d60c581810e411b7e0c984288b471b7c2d141138b8e35f40898cc091b7177c29888da8e8f283c1ad8bb48e4f08a46ba82f28e3f1c9c18283070e3d1c9e39383030e8d36661a680529b2f0bfc3da4d9586b2078a2afc0230abd21fe17e887e9b2708a409f45158a2a08b413e4d9197ae2a041c48bb09b1f01f46c04b39895e2ce2441c7c111060c0444b4b999732091c5a9435788ea0d5a6c6c37d15f136260c98187031a1d7a6c0c4a303ed2e1623a834e899f10d4267488584922e123e1c8990f860c044424d7d8a2a31e2452c2f706060c143dd477f8efe06043e048618b8e17042d547a78bc2179445244cf886e133a34dc7a7060e218227dc4fb0d3535de36c8b3a990308a46408d7582e20a82097c3ff025e2fb26b6cc6f0ab51a9635286769ad314c40788d890ab931d61188c749a9311b42494b4385822d0a6a0c2b50ffd34b6150829f01f6077a67bc22905e533760d981b7053d2586264896096bb06245ae410b99ba042a2d8c5b119ed2d0e1168d048dcf2d0c1ad8b3c8b6314c435086e70ab9157e22881be8ab7157c2d8855a9a1b14c42ae4ccf8bb2101c2104691811e03d41a285370d210eee1dd83e88af702f42bd43bb87760eaa5aec0570c51287e2ef84288c2b03fc152415f8c2a287c1ae815e879f03d41e74b259b161cd2563c2c70ae52a2e0c681890e71273e2ef88588c2b273c5638b2516b9016e30a805a82bf057c66749c393862aac1af8a8a8737011c1cd4b2584a209945924cf984520a02348c691072118a60788cf70c52044264dc0ef0566316464d44d58bba135267bc0f119ed2a260778a8899ef0d141e8c53107a133b62f1842899d303bc0864b3b8bc6)))) (q (q (ReplayFast.packedGroup 6 0x125a346c01d0d19106620c81c897bb001c68b4419800e077a19dc41906752c8e00e88b6930f085403549798eda0ad440f48f3804613e246cc2511ba91d7624287a2883b35ec16a4419883a10643ae836f11b1237e42b850710a91d763ae88d991b223cc1c0898691b30e2c1bf88de8ebb10dc20c841d06e21d7400483408ebb1d744bc838b11b11d761c2838711e51b4615182a5058208e2051c189014514de2ec8d108a3f1b443ae82fb0ebd0f3e29b83ce85e70afc1798727054216f459145138a3e144c2204bbb89de11342ce849d0a1a1b74325865b00052ea612e810901552e6e25c896a809f252400e86390c8218ec32286130c06132c142804e89b7178c26d448b81162e6a027c48b19b60172025c04f009516460a0859119ed2e860ca8b9d9966054a2d9c1f507e2110209dc13b0b652e6e0c88c90843f17ac2d5421d88aa096c10e821e8b83083c6c143b9817a0ee21c8c5cb0b8215ca051c08d01e2015c1c880a292d7101c4b5461f8312015c30f8d8e885b10b40e7451188e6124a190c3210a2116261908588817f0c8405f4135864204d229cc3210a712e5e1908ca2972b0c8468541138642044a4b0c32112c108ae190822a81b30c8406c44c78642131a5c7c32119811606190858097130c8462640178642005a220c32108812dd62428d5c87e70fcc1e5417782ea05da5b6c18f06491b8e18f86e28fbb17743ee41938326323a01cc44b00711b7e2f386de92370b1448d469183261a4244cc5e711311c6e061871a812f0c8411080968ccf0c4c3334a6d86ca29b21cec09507392d6e2f68c96967f161429a4a8981be056a4bdc13b1ab5238e0cc8cf484872c84597824315911a860c78d12836f12dc62c41b5836e06d465742f38b8a16fc4bd82f287230d1434786a1072216e465a456791c63552086c53301de18ac33286e9021a2a242ac80cf1a9d15862b085670ba5227645187cb080a2272402c8051a0514ee29d847e93c300bc033458f8642162c2c789e08e97061c0c281830e951a0e2f28682967b114c19f4a0b86ba2ea2502ca0506b2282a593c35b06be2eea591c16b1931068e2fa81a319311ede2f487b695cb0d7c5ba4adf8bea256a471cc510c1915e625788e28aef14fc15144338af215dc2194aab8bbe108252dcc6b19722fac1c18a928673177419c4a1f8316344a50bc5030b5927f61e485ac8bf308a413d458d8bf2256a051c61701450ce6242858c86430ce419046af819e056a2d1c5a30d5d26ae1d383ad10e302541d046638596109a147c663051d05de0bb85d2853f14fc14f40d3817a034a371c6e310e104be2ec812e8cbf08a414f829d0b8a197a235c38319f5073e23581ce935306446a184249333064426c497b82d232624bac19906550b36166842684fb08a413e4923810a248a4b8cbf5142e0d745ef45af813e16ba23dc53f053e11ec696496b895e1362334c18d17ee19a454448a594b6334a371c3070dc521c637188a510e1259e5e5825316a522be4b38261115d259e4b38ad104962b0a4b3c24904c62c9a4abc3070f2d201623c8545066d0aae15a82ab1009223615c87f28faf115c66647c39056206c17d885c8f731f0c3eb87b9060e22323ebc2f90fad14666d48b5b167e111459e45118a221464220453d90b20ae43fe42d98a7a151416c49518bde13aa111c2231555251e016806292871cc4158872c9277209c158880880070b8400181ea86af130c1ab492b8bc6324a490c191143d18562a286149237067c62f48ff801e002403348d5872622c61d48215074d0d961c4836507162e22248c43d0872124234ec4e5092d0d9634e838b078e2b7a1a9c36507260d04003800912760d4a34ec38b07061a7400488b1068223545cb48b1871622c41e28ba091630e2c34e8383172a02045b6832f11622484231845b16462e7435b84670c72246c27688fe91630e2c01e85cd164622c447f469d8782250c34e838b17351a76495869d007a17341c583c5174222c4591469d87162e3c34e84370682001c1c5838308760d4c1c98b9492870e2c5cb492b8d3a10dc1c589219ad627f234ec38b0d3a23fe1e08b9a8d3b0ebc05e83c50b9a1a7246acb9506ca2e3a458c0bd066600840d482650d6e194c04186388d3b0e0c1c58b9516462e845cd837509da1adc1f5869c88cb099423248af84be091c572487b8a7e33ca3eec5311b9918c6077863115111ece0c1808518ed1eae2fa8bdc8dc71eac4528d9d0f65087610e86e282c3348411d40ab89da02f449540a5814a058405547a98bba19cc33a86e90daa375c2ae465f82e20bca32ec5870a6913ce36c86e489e30afc366444f8972178c4578ddc866b10ec21f82391a5909e613c8aae8647043c0c58d3886430cd4065427997e60e2461b422397de0e246194221836a06c40fd41d7889e11242298c4283770c6c07c8cd5019b14fc15040c18b8e0bca05fc13502a501de1d18d1880cb0c6418e807703ca01940fd40779286360c4b3897507062352032c065128e0334458801f06320c3418d83170376255c14388d503f201dc4ba894310f608fc6b18321064608040ff864f0cbe088411180c1017e13cc2788c7e837701944a3897311fe02ec0dd823d04ea25ec2778065128e07e403b89751286197446a41bb92e623fc0328947063205bc0ba807702a6235412481490f51) (ReplayFast.packedGroup 6 0x33140098d9f03f6258440e86150b2207d41ba844115ca0e746ab847f02e203024b0c06b03f60b742948517041a02b40098c5b12c232d208ec01705ba0b6c03580b1015a33140098d5d005609a408e87af0c2a16fc6dc83e89abb005c16e82db19f201ac1068cc51aba07ec0fb84371ad5357600b82db05ba01ac67c820d03f6360c54d4d4d9a9a215254bc83b103e23f617d8812802f15ac00b48dd860a0c0c3e7401780d62374169853f041a02c40568db7198a004c37d802f11fa005c3d78c59191e360427448dd85860f6446e8a8d878e1bea46ec06b016202b46db88dd00d62a3410686fb005e0d0421b887703f52a36647828089d315bc6ae89f4898f09846be41f1898e08240f88ae5152d044e08984e8826b04d40ac435786ae13a2525caf5151a05345254af5829e052457a4d4782e205ac6a349a5831a2e6a2e7c53f054a0b0c2e78cf08477351411d44ab8b9612aa295c4350a5510fe21f88768c8f009c32340c5818a26926a0c4c108fd2bde21b81f685531d9c154876a95e31fd415c876c95df2bbc57b838307122bc22d3c4a106dd08d63f988b90ff5032606480c50b4e08d2649c7ff1ba61fd2590c4a106e9288e2f4857289431284511410f81a2043a252c4a1094a27d2264c24b04c22c821cec77d066e13241ce488d9926223415d8d40911b22344154919923220a26c6caa902922c1a441c88310590b9e18c881c82f70b9c0bd823a845714fc1154b758eea2dd44144d73887610dc2494d5f88fa32a46c14d4f85f6205a3c1c76905f61de228fc51f0f051d763ae87a099bb205c3cf830110ad25864b0839e9777379c1f4854500852dd615d885892331214415461b8c3611da2c7c5f10b1d1b4607b86d09157092c5dd40bf844202fa43ac5dd16e9162e01889188463162c11846318bba22aa27fc4ff1a9d11de0e58476835b0c4c3184075835a01d2115ccdd0455208612f826115d9096612c8d5e8f5f010c6a143bd877a21d418283070f5d0d164118345104125e615d8794912f209c42a82bb0ee521e64bc87f490eb21d418487c0877b1f5444b830310f10eae1f483bd07552e5666e8b94843b13b410e49a5819205fa118c23105e1239e4738385070e23ba473c9a50712239a666c83b060e207a515c5f10ae522561c18bbe903b207444a4883999a1de240ec883060e0be440e48958f4a22543ca422f845e0bba4e0c7fb10ae0c243cf437b945627041bd89c894570e241be8a2a90ef01f40fb47c58f5a21cc18388768dc71b8c44145a39172101c20487c4884b17642d184249ac72b1c11d40e58a7e361a06dc0db01ca005a6aec2eb12d92f56542838b17a9144e31e81c2897f12fc2608513072111de00f8476913f284462d8d57069d22762de85c709d11f2644e87c90f9e0ffc44f425d83be003c12e4d5b907620d420587968cff0f3433f4d5587f610243ce4cfb880e33ea6a7c2eb019208ea6a1c31b1712005c0bf80c9054934e63cb883b06121fd2690c68718c1345e68e86aa9a171dcc41382af1011237662c88dc99ab08a466a4d05909a100c3cf4cfb881a1e7a2d3c31902fd0c8611083210b4d016600e805899ef1e8c3c882b10f2933d62e185d109d1183e2df860e9753006c5d44cf3863611045728c6b1a59338e40f88b91069324e3b2876b056e1dda626c8010ef20ae442e4b0d901e20b4158885c84b3324c12c825b16192d8e159872c95fb1c7402b87969157177c2ea88aa88af114c22b8b6316bd2b1e18c85d3189a2bf2255c5c50955031e0638354895712ac5724a9788fe11022fac5f5158d2a1e02481da937f2a1c4df835f152d012e025835099b7207c4abc9571075334e669871499ab0b046824cd3855e1cb2666c2af101d32860c381830e712a1e5438a8f06ba26f257ec58b088129e65418a7906fe29fa4dbca53136e0d7c5254af79b1a2c0a577ca4b14aa0dec52649d393a62bdc4eb835b15f9274e577835f06b2274a577c9d106ba2bba572c5430a821102511c4a50ba5042e085868a93eb15942b785d293e71b341f448bf917e035a337c66f1942286c1ac8a228de71bcc4fa8ae513e527d61ac835b13e9046e08a811b02fd33066d78a80997311fc2c04cb598ae2a6a3dbc51d0b8a1eda28ec51d1bb5328e2e285bd0ae5324e12c8ac891bb04040bf439b8036237208bc117024a05fa1bbc041073509762c4837684b3096412e8b52992335646c1486989da21a2647c2e703f521ee635823688df340c43d846f09290dde252837685ab084c16a4b81878a0a0a2d0cb510b422d32573c3e500d50bb617681f68b1f0c642c785d2849b093412c824115b90936573824d17011f2620583fd0f91323609e80168b6b0c6c07b817e85e708a417940978baa16d42cb8556809b025c1044049809a01240bf4c838042052c634422584a20892625c07d02fd2b1e29f8ac68677312c3f78d730ffd012e19d804a8ac30cec2b04937867624da2b1c33b0ac5049e19d812682c30cec0b041bb867606ea4b6c33b12d913de19d84f6970b0cec5c24c778676338a27ac33b09e92b6e19d8ada8c9b0cec32646c786761b1a635c33b1a41031e19d80c698b30cec64146f186761bc223bc33b08ed313619d8c8c8ba70cec2e9417f867605fa619c2bb11712fde0228cfe97e710f421c849297df18ec30181e297d7081c0fd4bdf8426)) (q (ReplayFast.packedGroup 6 0x94c5ac405d8fe2200417d87f2809f112c02740018c26000402e45b38442292a254c409115105ee03e817a84570b0c115408189520202190c41f0c61097627283b0821b0acc08641b3836609720dac1b50b6505662f4832081d700240754137826e0562572ca771b192b7640482b30ee52b462f68cc8887b10f42a08d2c958b2084129825704aa2b42410c821166e098c562496795ba095c4b349238812248a56ec96704c22cba56cc1ed11f522a620688a8950f0d7460149e1808a27820ecc231036207642204a83950600840128a5e95072b240118a4e84670c64119404b92ca012a4fdc35913f5227e30a889e927f0ba449f49b7936e280a454c403115129de0a6814f149d292e5cb8a24848f097c1238adc8b6f16dc26c487390ba215420587a290df00240e447ad8f46021439e419b83362a8a3c9c857105a217461987788c3721bc43982f90f590bde17b87928093012430d4a2582e605b40a948898dde04fc1ba40c1852a0a5c060817702fd1f3e6b088891b2e1f3a444c30905fa222250fc31706321b8a508c20b0fe50f5645383090f990f0e1f08496869b0fa41e1834d07a9282e45782348d8312e436048ad8ef21dc41fe87728c6318c42ec85e31159222e44584b90fbd1ed617b87b4940f03140b049c39aaa34123f1c9c30e3912de25c84b70fc5281607282610dcd0bae12f826115f502e623480b8818305fc17580c094072754525835f161e052455b4a018f52287a30dc61b03bd27ce0268216936f05340a789b68d4b1a941e849ed9a96216a4eec8571a9e209a48bc91703ba2a1c27f847693871cfc180872e933f0214052497382521f6a46ec1490eb91f6e6568012899313245cc40c9819208da263c4c716a6098c564408181020ba40fb465f81be32c2292c37d071230821d4c22919aa171417840f98fe21e3c17c87f281cb28946088be306ba2ff2028c05107ca0392028c0e500a2037c0728ba100a303941f1872101f21f6c072821300a217ac10a82210752130c2c985ab1a5616b4681833b0196149432f40518bd6281c4cf8c670226014419d47db81f203942c982131b6a34ac681465f872632e21eec795010a1cc207cc72101ca25cc07c83dd0bee1f6c1d188dc81f325cc4ee8213042a1c843c180cb0cbe02144df80f91385197e40e8cf70f4a1e5432f83050f1d277639080e5042a25cc503853b07c60ea41c98baa93871c844e149738426336a1b5c36b15c925c62ef8c7b12c3177c2aa41a18342317a4a1c1951285037606e8ba080f301e4625494381be2e7249fc0c312d922662a984471751039607283e11131237606586930e992266390859301ca17dc44c82130dae1b343ed83a30f5d22661098db28fb722746338cf5170a267a3d7c0510e9b19bc4df838b071225c2349c34f06a207ce21d81f28a771d345938a0486af149c63c40f987260ea2072c6930e421ebc29f829f0be215cc072857701f2106c0b58c9901f61b342c9822106ae138427a82e903f61184563853b00a21ede1c980ca86af0d5c4cf88788f5f164c0728213055113a6413830510ad039639086930be203943498721042608543db87af041e220c66588991a16237415780fd09d21f6a46ec883060e367c3ad48998ed603f402b81890fbe022c0548c4f0d66333c68547bf80ae0644645868a8f5f1c8434987bf04261edc6718b4519820e243d786669127303c5ed859f17a51f1639f873105f61cba217c2e9085d1efe29086928f7317c4110858f12d903f66698730813b03f404e474380ae1daa390c4e50df5027604e8d988e3f1c7c3a1872083eb07d43e247af8b3a2ed23c1c7310e3a0c1c39f474d9762282c501407b80f60dd2349c2130b2627cc36b4113844217ac08944f798d613dc13f466790ae22e441645938b26199c1c3838917a5199e541838514fd18f663c8cc91b8d1746125826315b10576141815c8b9f083c62d45a385621f6a2c9cbb3175e0e2c53b45298f061daa28fcb1d048a2d0228ec51d04b609144ee451d940209044f6451796fa2ca41278bb48a1f207c3fa82b710711426045866689d3015c2b342a9855235e2249c855104e0adc3fd44798c7a06fa217c4a70b250146028842e855b20e440382ad0fe9118e4a1873c873f0e7c04e8cfe885f1b341a78a1108f20a8a1f9c5031bb10e76266809f04110126007814300910aae287842f0a110aa615582a886ef03e42bb433599fe004419a43618972222a0becaf11071031e23884928183031411c40b19ab205746544043818e0f2a009c01300860c6c16982db0b9214740b7897302ea054c1538deb07c205f42e8806b01660e7c10a83190b9a2a6c1b080c10b461d32021c06b0162004c16e826705b602cc6f38bbb008616fc6dc41b19b26323417740c18f721d3406086971676059434987be818301543a688990d2e0302058c013016204762318d6a81631594009806b041a02cc05880ad042a07e401681b1023a0b4c6788b6f198a36dc6f38b890f5e31642e784e90dde133c602837683eb237444983090f790476009806b016602c41398de718b22a6c6628013127e12941f983748183343c28f401380d607ec0098319063a03040598d85153503060178cc515ee0d02009cca70025005e62b81fa8027005c16e811d0a5235ac00b82dd023a149c294851704d60b6c0358215092e) (q (ReplayFast.packedGroup 6 0x20b440083030f4921de43b85df0bc2223a43bc8a10bce2242095c195025520fe22e85109043295c58c838b1625205e10980128f63012c3d847f7808a019a3e9c3ab15cd0906120866c8f7b33fc028429d81f60a723dac9790f4514361fd840110ad10f6507824f13ed0a5e229850c8487090c57c40c198d60302119c22d087904d62df82970465039e110819901ce04d23afc02f00cd1b9e00d8265116d12f62728ca7097a125a368c44b12920d745f7422788960d7401e822680d30d740f1406780ce012c034468188ba11c4340466d974e0d9453a464f8c9e0c2418387f28c9f1e3c18287948617193c336830a8d7729cc46c8a548d0f0eb45e3461f86ea2efa2e8c5d1110a2bb230dcdc112ea16b428d888c8c2f311c2bb4615902222e440b4609878a16b2303c1f913e5155e2f0855688f3114423c45b593fa056a29bc45b0a21032624284228183030406444cf805a372225ec04b07ce0eb2255c4bd0d41115e2ec84570a6d129e359816519dd127e27780bb117d115e0b28ce6887f0e8c63340f181e234fa217c18b0a620aec0e6442b811612e430f4423857628021fac18900ae178415d8de319c90fb60c4805719b10f7e1ef85e3139d0f7e42985dd10a90eee5de81de875702cc1d3caad0df507ae24e81ea8677149c664406d80d61fec39581910fde015419d87d9011602a40368c4f0fee1acc49083df0ffd0cee035820b046a0f9419d425198a20292036c0f5081e0c4c0c880a90c32185c62786a30c121acc1e7812d084622a41d783ed100201b43fc4227803a24d20ebc251044d004e09480128023002c0088066813b0b2c035405387c20f8c16d404990521a5c429403782b6084410682210096085416d8037038a099c0fc80b5013a10bc30a8c5b075616b402983bb0bfa012204ec20d006e099c0fc81c500960b6c1108ce107ea014c03ec5ad103900de02582db074e083411082811b5a33e40fd8037052a0a5c05780b506f205fc0eb807d1a8610ac04e43a7809608542e68281041a07ec05780b504220b6c67c8295052e360c1bc817f03ae21dc21d84370682001c1d3849f0b5a17f21d3c21510e210ac1d3442f80960fa220dc9c5156e0d7454a43f598b6227a1bdc4b91ad90dae2dc8cd085db116c1a0409d809608541d3809d07d10936635842f0ba5090e0a48a9084630dac255419d833a338a048c61b01220c0c3da417786f61d7a05fc39500ff01fc05f8176816f15bc2b283a113ea01fc05b41d780fa05dc25382ec836316ac253858710ed06760d8891882f31d743cb411b88ae2f9206cc4cf1a9103162b48496817f0fd41ba40b787ea2c82025ca89009502b668185bf1931024e0eb809317fa11345fd4093888a111c5ff409190fe1ef202fc3bf0461012e025822100be05e4048809301b202b4663405f816e02cc02f86fa816f08440ce80b707ca0f8c025805f042a03142da84970236038c05f8cf7136e36d208dc04b033a03142da80b707ca0f8c02f833b0486046c1e485ad143d090e10a80bf874e125c5d58d91072602fa062c19d016e0f941f1804b00be085465980e30792125c2c9850f074e032c1c980e5137e031412b8c9283b3093412141718a761b9c12d80e4809704a4090804a8233296c13088a480c3114c303404b842a012c6ef806104ce09d416583e507c60a9c02f810303f204643e98171071229ac55f88ab14e105c65bd8abd162a310c5d180210d75046610a8119107e338a08cc21503f232bc6718da511722462025c211042a0f9424b819d00be04641f183db054e012c05f80c5151e2af41c28ab6818b03145fd8387187d03161c5838917e902fe24b8ce3137e23744e9404b883a0c6c10a804b0d0e1edc1d3406180be0184160819d02320f8c06281fb017e01964738064818b08340b9817503f605c40ec40618422107418d819d041a017c08c83e303f602fc0b9806103b20314647841a83b3357c06540bf842a25941d38cb480c30674106841d03f60c6c1f283e302e601840628941052e323c21f86d080c30a9c505405f9042037c0ec819d0256017c03080be8257037c4e6812a904317340ec83c5078e0a0c1e281d910420f941e380b3155a085412c8c930f1e29dc616412b878e04aa410c3c70b9a06740ec83c518be0f8c1f2821105060cec410823495e32f44504835d1771076654481d88e03115438042e78896111c2228b5e83b3048417386bf042a0ec457883c107ca0f1408184c719260762578c2e707c60a9c1e2819d015e084420e82350d7e16d445785ad191e1b8a25ec4850f510b9e17382c1059604a41f183db033a12f241fc9ed12320c1c3ae44bd841a0a9c60a8ce3097a22e4572879485cf0b041658119078a0674057820d0b9a0b9a25ec7e7108a202425e883e85cf0a040fd85ad05ce05c2118c2310881076661a8c27169e195458441b1917235320bdc837095e20ea0b8c17f018a05ea029c2ef02e605c41df81c7036207640294a4b8ef60f3c3c34a3b90a612bc42b4a138e7612bc39f49bd84260b72454c5d9085121ee5b9806f15211f56520838514751f4e5fe8b8b16e222ac5fd475f9436284c1c189bc846708cc43d47138e261d7a3e8cbb5049e2df2274c4e90ff518c667d86310f4912a625487d30faa10043e8413f85de04fc64645898ba611fc2c446318812215a309cc4504ae) (ReplayFast.packedGroup 6 0x3684242836a82ab0864281809c8037008400d40d587261a4a063c02f114902e634d885e813b0a04001827e80eb000c6784065898634ec1cf405988b6031a027c253047e0954561401f862a1b0200ec5531041004e0098065078a0f1c00e828300ca0f1c1e285c90b8605bc0ba81570b52287a00ec0650b92170c35f8d9f117a0352009c06500c2075c0f3804f062e007400988c4803b0c6418e89b3003a127424d89451b06262200ec319063a23d41c18989003a360c4a2401d803e07840c289af003a00ec05c820103fe26444a486390c8a132c3008065061a26241a98981065e089c4ed834700ea03bc0c4838e809f061402789ad030a268c1c588ec809f0c5c009804f1166230c1c588c0809f079c0f08065003a013c1ae8059013a06ac12781bd035e2404487835302a906f6482871b129906ae03281c30c7e1b3c48a83c1078e241a0aac1bd1191027600f846903c201941328da30c7e18ec3678603122a121c04e83c11335027613284af05550166027831b062e151c242854f044606ac16d81e704ca007c01d81e100b202741f180cf00ca17240b781750caa0f04496815518f212a44ca409d854e195404e831b062e1e046de8b6d0f1219cc35183d7149506ae111854f009e12142a3835d03ce007400f803b03c20a9c18d83170356099c6de824305ae1dec3c4823d00b22db433986a31a0e0f5c3c3424384860192133c48500ca0c5c3c0824382422324480890506a606f448741ab83ce01941e380651192240448281ab06a606f2111c54706360c5c6b8404f83ce007400f803b03c20c7418b804f038631f431d80a10c0634cc486404f803e00ec2348317047a013a0f3c8cd124a0e2c48e41e1830a112c49841ab89a20614032801f035623bc4d688c3121e26cc173803b0d6e18e431d8603121a0d744bf8353130a0cc403885ff017602f44a98501133506160c281d7878a01920c2c5c30b9216940ba8185035e318406a400188aa09940004185863a0c5c0c2821709ca23841c5898c837b0e0c48141af878e01920c2c31d062e35fc4c7414f830a35d438940d586320c5c40e409d8096079a030c0030d7d009e46988a714a9006e19980bd0379000e01380350036027400182730485006e04e8003004e006c2e680d48037009c01a8061007a0cbc04e8003029e006c13380bb035e08f40de81f910f503563408be0813b009c24f814f00c2006c1338275047a114c04e83b1042a035444480570b5a1cfa06ac027047a053c13380610036127c04e83b1042a02ec0eb86610c4a1aa406a830700ae084c39841d7893e009c22e8003047a053c1338061003602741ad84530176075c18080d70c4a1b846b78547092a11c412e8c06813b114c1a44003804e000c26883b081270c4c29986bc8007127c133823d0126127400184b0812708f40a7826700c2127c226859d004e13bc00d85cd01260a5c44486dd0206196c11282850ae22f7c16d409383f208f40a78267093e11342cf8a68804f099c24f84ef029e018400d80bb035e027413a823d0b9a024c013833f0292088c5fd82e101ae2dcc310860103c22f84197803d08ce0d1c0de8637071a0da462b8be883c32fc40a78149093e018400d8267017606bc11e82e10c96035c5b982850c4623440f08be916c20cc4038803b0c09088e19f81490176191c170866f06be088c29288d116f50cfe277801b01762af4548835f0c8e0cfc35d867d06022372013c49f0b3a09d42e6809304ce02740a78273047a1b2c1b2859d09de2a3c013838514062362365c49f0b3a09d42e6809304ce13bc030814f047a07e42cf86bb115629a235dc35f004d167e2ce836489631b2c258449f829e018413380bb04ea08f424f86bb0b9a310c56081490b3e2ffa35dc275093e097461b459f812622fa24fc5cd04ea127c1c2838b1525127e5fc83891575018603085cd013a09d4139859f13aa127a2cfc7d5143901862e68267013a053c13a8a411436018446c859f147101860a489c8804f009c030449f8b3a1134133809d029e08f43dd43658042052424f426784ce09d433683650b3e16745cf436584ce053c13a866d04e617341b28b9f171a05341c386ba86cb17341b2838514d90d961b28a6e91bb196c0eb48d3829a052455c48bf86be191a3ddc8d9093e006c50d88ab03f227c2344c9ed1075192e2778cde813b004c108809c85c3052401080bb09de0b8434480d680c3018459e43bf8b3e2c420a7c2730c96099c13a81f915c62b5c1708a5510422c442d6815b0b3e053c1c087bb077e2c0a453c14f162100d622e80348c97192c1c48273114d192e139864b114f09d44108267148e22ac0fc8a448c9717341398275104216740ad85ad15ea1e92001c64b0cb613bc00148a5808e019a44fcbab02ee0424577420589720812019c033050516062c085aa8dfb1b3c37e488f910a0e2c43f8c2d06a6302a442c8850b9a298a0e0c4510381221644283c714a522161e28abf0d6e22141e08ab2910b18fc367826509da1bfc55b4001804a1adc49780010c8121fe442887e911302ec27788d2910b0dfc1c18ab690ff2a841c58c1a8c370ed463144498892365209ac5cb026908be153861a827b04f4117463d875601aa0f8c22103e10cd619a8caa8bd717ac31e43bf877e222238bc5dd0bae229a0c2c1810306061438b464f8c9e))))) (q (q (q (ReplayFast.packedGroup 6 0x18e434c88eb0bfe318c5bc807107d611f460e4001818e0f04000800506fe0e2c54e8353154d00165588c2507060d4c60b4001878a17341a182ed111e0b9c1e38a43066604c400083d70d9200141c1834b0352157c31c86410c8618940e0846904ca0d4c4b18a2f160e31a401d80bd010509960d483331602289c60f86e709da12b431a41c196ce0d4c5b240058666290c55489c514a22aec5308a6706a6368c05e81a90c3600ec0028a9e82630dfc1c5813103820da452e835314bd07065578353154904c65278353149900061e285cd06860bb444782e7078e290c0e08383073e0d2c1328001145e0d4c513400189da23cc2a381a907060ccc1e383c1129218e434c8131079a1b2445b84ad0c6e0fa423484830206000456a42658696258c132835316010d2e5a68353168d04c609883b706a602f458341c185ce290c5288abb14c202f42768265125e070427c810306950cde6b58435066d10fe2fb843e85db116c23882ed092a001c1ec886a86430f1461b8c2f07820f1c61483691615096e19084288483096c120444d88aa11345ab42ab889a0aac285859b09da30921dfc59d077d10861e08c3c87731de425787748757293c5798389161503ee1d5845d005a03ea19ac3b9066a173452c4335878203341dc8a7f14fa0da41e2833487730f0405980cd0b9a35ac22f833507722cd41c58b30877317341dc8377179d0ee66b5843707162f3427680bd04ca1adc23286530c72040c0a5869918e20ee41c183eb0c3d105659a8b2d070629621bbcbd306d22cd21a5c67f076d0cd65ea8bda83bf02cc016845d09ca03ee31e85111a92125c00887ab0c0d03365758a4907162ba2031c0630b16056a031c2a70b1a077c03180fb1b3e03320efc2a7006207144e680cc80c7173410a8063054e31b40ef85c504fb311c15041df841e01441a585f10bee0fa20b7c779057620b2095c2a709c613940b7895b0dae077c366863d025601420efc16f09c60a9c19a895b0dae083c23981df001e12546f2845908ba09f4693433582de084c446416f89be138c11082a7091a123c20a858f1b3e083c210833509be08842c784e304e60ddc0b74421854e084c1078d2d0551105629f82131b3e0aa2019c5cd00650c8e2f0832288271da41578802882335dc26d40d981b20e5410a846d0195036610a820d01b109461288920881f101c426433583ba0cd4679440588ce28821fdc221171e358a0f3c4e103cd0ece02083a0873f307c46a8c308257346409583e887330f146204369804a0da21c7ca6514aa2b04521836915690dae5a48b0306d31adc32086250c721a6413288b718c61014634434f878a1c8217bc7fb069e1fe41b28801080e0bda1b2c5e90a3633221a7c7fb0ffa178c1fd84210d661b543ec84b905ee20042f4851b09b6120465b84eb14461fc41538133046a084439542f78ffa1f6425c857881f303e417b879505fa204217bc30305ed0d2e23b81de86930e641a7403f84422e3a00fc03f003d024e01f8092868f00fc63f41ad807e06b219fc03f0d09059e01f8166866300fc319431d807e16ea11dc573194614fc11d4131983e305c49c8b00807f04c401f8387007e04c41c489a6807f00fc1e2897712de0e2c098420184021252098c131063a235a098c3c5007f04c419888e502620cfc465803f068e1a7c46743478b9a0cc219fc3c7066304c446b8131063b23c41c288e8826304c41c4831d07820c74098803f082217341c58997123e186c485431d82620e2c4b74131826225dc1e389110042269c0a583c7122200fc2e683c1124e26741328651076504c61c389a6807f26d447b803f12520e242e6897c807f00fc18e897c807f23dc01f89b111f220842af86390d3204c41e089a0807f00fc4c98415129218e430083470706260c1a9898a807f264c46380b3007d0c761c488f6807f231c47b803f071225f201fc8f7004611444c98aad13620c744c58353130600fc4f0893c807f119c20a8413007e06fc4a5834a863b0e0c47b431b84162e4a066c2a9019a223213ac89d0c1e28ac25f8274863332f45a040398aa6347401c405b868e00f402d40379a5611fc2c04013802600da03cc01300f1030600980c0816f004c05b424d8026093218bc0130b110c460098a06861b004c27b40438026010a170c01309490b5e00984a0852f004c2d341178026045a140c01313e909d6009856084e7004c49b42698026158a093c013024d0586009816084cf004c4b6424380262e12113c01318ed088e00989648403004c56d41ff80261bc20f3c0130ba505fe009817e83af321435f80070f7906f641a883b106e06f40eb8733032207fc10088130446079c64f420183fe20d40eb8733032206f441d8321115220e441a86ad0c5e1ad42be8733032220dc20782010446109417f84d30fea0c4429885331062201c27881cb04161bac3f0422387fa238c41942018afa20dc2a4801f04161f820ffc1d70e6606f441b883b106a05e40fbcc6503ce0c0440941e78e1a1c2c10580f30fc1078610c8503019e02720ebc211037b207c41d8835060e05e447e881f107230cc3b68195154506be009807903ed06ae0c48d14830b224c40041759232207a09ac18119d1030e2b88269018604d40ba84970026137c49f864c82eb09a43d884e30652124456c821682df004c26f87b882af) (ReplayFast.packedGroup 6 0x15fa0c0c18102761de20c0c857105a1cfc0c982b51b3e20020a3c147064225ec05141478422012c10a83e1014e051c42d8779105a1a24211414781460f8405382150802051c4bd84531065051e1f080a70422012c10a897b109e1dc42118824819303a46f840a3819218c40518215009608440a3840d0f421d6c3ca879707c21d7421180a6828f032431880a30422012c10a87a510b61de441685e5030207fc1f080a702de1a240a68d68814703240a387a50802028c3ce41478192103420188510147032431880a30e3a107c0a381a707c61e5c1f0875b00ae0fca0a3c79507c61d6c1f0841f014e1bd43cb40a3819218c4206873f030602140a3880101460c0c41640a383fe069c1f1883b07c21de402b80a3014e313467e88410c5a0e8c37681ad8fba216a0a3c0c9081a1cfc318814707c60b341098427057e20ec3bc80a710b60ce440741478192103431883e30e7e07fc0c1881d028e285465485910fda086440788830a11032610f832d0486270c2c280c90e72328412e882706761dcc6d28147060619ec50a8ca90ff6029c3f382190452022c0d688088677090c10f825d104e270c06487390b0a19ec0538dc10b5a124c28183db1b36211212ec243167e270a064c21106ca012c053821510a6209c3b980c91069090e1968403081217b46dc80b304220e9423282431066207c19d83030fe9090e1f080a707ae012c23485dd090a090c3b8883d104a210c15d85b0848708541f0849707ae012c2f6858504ba0cec121888d0a7511a610a8497009617b44278b750b0a0974121853a88cb084402583e108b3370416e4453890a213a204c32d08062d6c4198737010a10240d384531049102639b883307c61dc420483a3109e114c41283e1014e10ac10587e488a70f8c3b883f5087b0f8405344098e6e20cc1f18771107a028c1eb8842865b087c3cf83e30eb610240538797087a085469b83d7065a1e840bc83a50f3617742d88798887b1e5c1f1875b0e3a2bf421e83d7034e1e6c1f9c3f3054e109a1f9c189014e0fcc31487a107461e6221ec0a70f2e1c741f1875b07ea1e52204c21f07c21e7a1f9c5dd09a2062402b875d18b9087e2048d550b0a0fcc10f875a865b0a9c15d832d0f29087e0c6821f0f4233b435c86790cf6029c6c485350f290fce6aa8585043e10243cb84090f42012c38e83e5014e1d741f985ac883f0f5c3cd41ff87ae212a0acc1ff0b0e1b1c26081588767324423e4349869220841258ae086930924131866c85470ecc1514275844209d216bc55316a502fe05f85d080ff0b5c03f413788ea0d2205bc173016d03ae09b80ea87db09043e8405f8442017a09fc221027d06ae10a8ae68337012c16d417b906e05ec39987970e2e1ecc3f040a7833606ac3f580a7083d06ae105819a814f066c2388839011610f43bb80a710ba066c1da885509a2175c0d583ec887b0ed41f18854814f0ed442a819b0b6a08443d184270e7a1eb410582a703061fac04580a70c3218ac1da885507ae0f8c41c884901e21dda0cdc3b510aa066c2da87a30bda20ac18182f90ffe206c2c388bc833710f43e183b5033621521dac46508b221743d183b50602206a20fc2110e790ed6232845910ba1e8c22984690fd6119420f845910e61c4438782110e7a0ed4238c21310b111a622c8465041610f222cc4691056119422c87a288d3197423441b5990236c42a18541036911a640d84650f46370417e87fe88cb16d442e846910b21194108820b0e7a1fac0c88b9a88d3084c232c82b0b6a21746cf83050ffd116e0cc85ef041634a222cc3031b821ffa229c307105510f642e882b060e1e8a0d5c413090a109c15381ab0c3218ac07883d7109106ae0d5808b04161faa21ac1ab0116082c3f444138eea1ddc242876c881f1dd439d8057106d0fae4f187f487ab04e411486f8879b14546408db10a8606d21dfc53f0a4228aa1dbc7ff11220c0c3e643b581e61b921d9ccbf0a8223ea1cfc41310210e6e371838f83da07ea010c021004a008c528402194c20084565437f90d21ada1bbc04707650dae1ea87fe868300b43fb429f853e092412a825f170613ec599429f819a094c11f8acd09f62b82134c9c70e961f0212ec3c515a108060798ddc81b316fc2e285cb1a8a099a05fc25704aa2082019c43d13bd002e272800a801b09a4100400b892e0f8422d825d092e01642888341001a35cc29c800911620eb406c887106ea012c00580070ad20f042b683d91ab202fc080829f0066099a05fc0b5015e0f840bf88b1017e26aa1a9c7ff01a21e121a5c20f0e810d0e53f8a7d150a0da452c40bd817a2f3a0c2c283158a22340c24337945e2a1c61643218a1a103c42842ed90fe30fa132cb07178a30945178c2d113230c20e0c3290bf904c66048c3b06ba28d205ecaeb06ee2f6a041c08304c2098c567408381062b3c4ec83bf1645020e2bd8b57073627aa038c3c1185100ee12f8261104100161e3815a80030f04000800500762ad461483530702306201dc3c7000a0f0400085cd078a031c1c783c50b9a000400283c7018e290c01d838106d6308a01dc001000a173401d8353064100ee532838116920d4c5a84005878200042e683c515722d5c6208c3909da0f1c58880bd000a0f341da83b6800b02f419985cd16ae008c0d486c9066e2da451c803b0d6e)) (q (ReplayFast.packedGroup 6 0x7e40e4881d027e017c178809b03c5087e2228b50840b0a4c1938329122d07fe10a8048821b152c2a88553067d01be037810c83d71cc43a1881e83c7227410b41e183fe1de20e9cb4716ae0e0c53040d383062c22010c001042a134455683c51ad60f1c08e89e1088601dc01081d3178a30c45a680d31859074e10a806b078200bc0338041023a0f8c107800109c222c41d081cf876607ea0a1c011044e23fc0a1411982320faa0d1c571039e139421381a30759073e37d85cd0426082c2b8800b034e0f1c10880c505062b1424080490fb21cac22787fa82cf059c32b8204838312bc20384f2809b07bc02641ad8ec6113c38a41998aae0a44039418588a2144a062c34f0189051e1ed8354807b051c67e803d0309065e0c8868b094e042a0c6c18d175906162ed830f1a1a0f442178531088e078c23385050d86180c300863708661b1425d831c83072d3c61a8c2706d230b20c0c56f0381057638e873908161cfa0aacc2d066e078c601414b85b604be1f48001197504b62a9835d1395043e0f6839c821b12bc18581ea807f330c65585f1046600fc27a40f58d2e1e7a051c0a313f627fa051c35b06be2e42024c10f10b6012405183090ff9028e0aa82a702ba028c3ba819f021a214c087885b0092319435886a3081617640a5873b06020f6c40c884705e6202c64c831301ea0f3c2de83af04161fa40458bed025e04b41fb884e82ab05740518775021a214c087885b0092319435886e90cca060405383090ffa0c04071881907b60bcc423880b12b2055469740a3821a214c087885b0092319435886e90c5605740c080a70bb20c243fe830110320bcc40585330cd20acc05181e10ab10576024810f10b60c1c414413b83da0ea2024c7a100922a243ba40498f4205744148181014e0434429810f10b617640a5873b057604ec024880b01de344441b413b9052043c09d885a80930604053815d10520aec0868853021e216c17d88190b22213c1fe804882bb05746cf87fc82bb06640ae810f05fe216a0c0c10f10b6060441481830f42378468f87fd05fe20620c1c10f10b604344298c650d66313c0c0882902961cec0c8820b0f561fa4045840f01510606087885b03021e846cf813a8303065c087cdc5021e1dd45448dc10ffa1e8418188290cba0bf440c410f821a214c08183df02961cec41b840f1aa61ac43158dc10ffa14f4087860b0d5e1e82086c07702960f8c20783e3029601ac0a5810d10521cec1f183e10eea029c1fa8836821b052c39d810d07c61e841f083d70eea16d405388470312216c2ea8427054e0d9c2ce8a38821b0f840c087fd021a370442d410d83021ff433187751bde202c2138003014e052c39d81830baa20dc0868619086906061f182fd103208f43ba8d250ffa034442d814b0e76060c053853d0baa141c6c583d7108d052e0a581810f4206140cbc30710b506160c087a1060637043fe41818b6a216c0cb82fb02bb2a8c40c414b842220a20a3c18b0d4a01ca08dc3e5014d001e003800f03a62e52069caff0071011e62d8064808b060402380450236310c08f8821158205241f2815b02f1011e0148b5f0236310c0948bdb023e20840168067008e304c35f8bff06b209543fa404580522d7c0168067008e304c08d834101a601142708c3681a713445b58c43050a073c2e6864517fe1b0c224404580522d7c560811f104200b40a48129042609fc0338041024a011466b831109ce30da022c12917b60f9467b4029805201143af402997fe2b040c08103023e04a44108bdb04a636ec61e80290236310c1ac8c3718260f4c3be839301a500a60148bfe823712f461b40d386fa308a022c185104201145b5804718262b040d6810302522f6c129811b07322ab40a5814701a6108208dcbdb04a620840dc811b17fe25546dd8639187a19140e78285050e057433641ad9582061441081ad17fe0e640a587db17b6094c1e08c3d0af618f40a341ad867a329c13c418598820f1c5ff8387158106066538c36828f11446d54135842a0f8424b83c7078a17341088001009604d469b8184826b08440258ca7074a005c03b80a70096085405082ed082605d415d8bb9082a276c50440c9910a2af2051c2b3026901de05185b5028e028c03b8401019206046cf821f07c60f5c1f080a71be2175439b87710ff220cc42182b90359087e1eb83e101d2029c2ea83e311c6109c39b87710ff220cc42182a7035b0624283805706cd060605180c911c60c82078c2b9014d03260518d9f0191033e1fa87728193032403b840709d1032603b8401028e028c1f183e10302033c41283d70192029c3b588230e6206242ea87f30a0e0d9c02b8dca819f06041f080a70baa0f8c07881ff031606b4067821f0e560f5c2838b24843f0f8405383f51b9507fe1828764835b0f840538df10e6e0fd4419413b860a1ff2078c0e901e237c439b40f181d204ec1f080a707ea03c209dc3e3027506061f083e3111a03a405381811be220920c0c3e3057604ee6f8877081e303244194077828e028c39f813b00ee20b41f080a707c61de41fa883a80ef0f8405383e30ef21cfc1eb883b1096060415380f116ba18b442086ed00ee06b20c0c5fb12b504ee0518321028e238c39f8857105a060442d813b03fe1de441682a7057604ac15a8883014e0efc40041ff8322) (q (ReplayFast.packedGroup 6 0x444c3811f007e340c65f8cb701b2193a01fc2150022006411b80bf00d9008601081c7130e047c13f8215099e00440fc8341007e011c6a0800d09ce138418683fa808f085400889870b7e172c27e81610dde051c08f83ca807f071c4c3811f042a07e40928341005a006468183a9007e010e0ad8142807f088411880239162003200cc2151a45003607f800d007e00640238043018a01dc2688b4d185e01646184019804600644f34047801a07ec02180c500be259a021c0b301fe01c41c58043090200340238ba50c76180c03186fa808700340214071801a2d445468b0b0df60f146178c3706d201c2031c4d1007e00040aa403f874e00fa02fc4c70186132201fc817007d011e225821e807f00345468a83042a1bec4f084d1007e011c5e38b2f17922edc57f81a90896244c19783c50c7218fc31d8bcb04b21b3c301805f18aa11e202fc3c5179610c437f8bc4808f085430786fb13c2011c107802f1a46183c02a82150426029c40684631a62177c0c884290d66313c054808b0b461f7a023c5f110d900fe06386fa801b003401ac11d0df5003601a800d020e01dc5e2400d842600340e28113038e07e408382750c1e227410a803f103a017c17a872704da32cc36b403f81ba351403186d6806b1afc37d400d88ba0034107810703ae00d4028804708e600fc0d98a9a820f018437d40758f6a1d6a006c20f08ba01d467582130fa6047410a8bf7001a09b40838947053a1b5c53d4107801a038c675400d89c6137c5fb8ceb08ba01d401680c5042a09fc31e8107024a003427f822680b331cc02c863f08621bf2083c45d08de18f207fc077155102e60428d34813f1d641838722809736cc0258db501ee0a9c32f809f1b6636d402580f7054e197c0fc83a91101027e40f8797060e20ec1e688808097012c1a08bea809736d46d98b43009602f424b82a71a06201405c887701fe027c0f883f11b9e336a07fc0550e6620bc4848834817b0854399850f1b6602e405e805501c603fc41a8251010a1e5c0ca8cd71b822a5a07fc0b9114202f410a8055103e1ccc36f86b3189e18341078866817b36d46d980f7054e197c2878dc119b502e61f18db2816b022c18e83470cb20a2437540af8896345a027c04f019a097c1248b1a814311541bf4083863e0ef438f85670171013600a8009009901662ce8184804f02840098027042202bc24080c5042a125c024808300b214dc2368ded041a12dc3bf8a8d00ee17345a68c0318622d9c58383d908aa1c043088109020e1a0c1a240af80261bec01380550026084405782a7151a02d46908215017a03fc0248795116a1e7a07fc013151a2b9205ec013004e01545468d21042a069420b85f315ca05e205ac013016701dc61640af8026009c5468055078a0f0403b82648107004c37d40299102329466d402780261bec01383c100261bec6b5845f08862ab42e68a8d0002010c0418029161630a41b48c2e8107004c54686fb0b9a2a0c02181bf0c7206a403b8c25185a258c6188c03066622dc276846712d1010e52f8b5107162d32013c01300ee28ba009c1e3008615940cd8215002606041538211017a04d411a8667004e322417f8614804f08540f180430ae20a9c0cd8211004e004c05983d919c604dc33780770105010e01380cb017a08440258131002622c40f1802701660e4c021856d035d010e00988b1072a0e4c0f180bd0422012c09882a90a7e009c059807f035e012c05e821102620aa405a80af02fe03fc0f184f5037608340138215018a2fcc23d826705d231240fd8c870085078e10880bd004e012c3d8888d0b25073e2db8424826b08340cd82110026012c10a8049064204d434b876b0fbe269441641af8e9a21e20cdc0bd033637143d8419b817a08440258dc5111a04c20afc36f06e210dc4374135842202f400984e88263009c2c940bd9b82367c09a80bd1b3e057c09881ff09020834025875b0f1a063625c818c82bf066c240815e833704d46cf80bc82bf08440af8d9f0096004c3b081ff0262083449587ec82bf0c1c0ff84af041a0844098804b1b3e004c3b0888b03fd04d609881ff1b3e004c02583b5026a057c1088761103e2ce425c820d0fbd057e108882c826b004c025831f0f2604c41da8d9f00960c1c619875a8263084400988270026215c0098d9f060e1e7a060c88305f60e7a05ecdbf0422009c05983d919b61d3406a80ca812b093404e405b848606f2013c05b0422004c0258027025e066a013c01300b602546df80b3078a0a9c10883c702b618c466d82150002173400583c1010631042268026810701242578a3b0d2e20b2013c1311882009c041409580b615bc1e283c700021734005804b042202cc1698215054e004c4588095016a083417b8ce302be0a540608223098a323c0d781fa80b7004c45885cd001600041e2805b072221c410683c1039d016e2e680b3078e290c00988b104220f14000800b071a012c050812f07821b5c05e8bd117722bc402d8a08817b03341a1838b0179004e10a83c3002604d411981e3002608441d280b300960f843d786d6848712140534233802604d42c941e383c60f840098211009636cc2c941e3802604d20cbcd09085a023a009c3e10422012c16e800300260e940fd8c570195004e1e383c5042202cc025801305b9026e02b819680bf) (ReplayFast.packedGroup 6 0x1400a85cf000a00242728064800b00840028017004217341e383c5050616b4109864e8043005c00c80510b9e1d3410980170b2600f40238cca802f005c107800909860a0403c8021000607ea010c009017e130c00b8de9072617c400c820f004213d401e807903f617343a64021802e084c6bd40178012005c0068397004207ec2e0847d0282049a010c009017e084c010843f029500860068009017e10fc1c9821300321d340164017801a02fc004801907261734001874d01050056028800b0019003e03b8021029e021407a4009802e00ac0018015041e01041b98009001e0eea020c43b086e106200ac2130056000c00a800906e601c417082dc802b00ac001807102be315c4a781c9086e10e41b9801504261bbc2f582dd05a608e429f82a502d603ac4e686e28057173405f801900a2173c107806303ba07cc0ed4021818e1a5c05c401980aa25cc0cd8213003206ac010802b104e01540a7812f018d00ae02a802112e600640d5808900220104015806d0bce023c21486b3189e083c08b814701b20be406185f901ed045e2b3899f0f1902264b981ab00320084020802b002234c403687fb0bf23692033c089015101060338019004606bc0208035036606a408b41b3802207ea0d4c1a90b8106be2618376835b26e41c189e48353050423e41a580d629e41c08bc083432fac089419b8b2600760c1819b07820f1c1e28aad0039066e0c183c70669060e50689bb07162822097c251014d016e21381a10df6109c02d82131b86371424b812e80b7016c005800d0349016e21381a1078a003402485cd084e06a42fa80a70336016c1e08182825f0f142fa812e8353084c2138013151902b60cf80ac834b068c24b41a18426004a064c87f01920bb41c08c2081ab1d3406580d50df506062dc868282ff0ad434b4045808a290201cc447007100ce28e803282cf0aec191415180ae115a072c0590de619bc45580e48257139c0f34101862a0a2c1468166811f04ac04740d3832a1dca047c9c7011e0602055c48517cd02860a881631351024646f87fa803b004405080d3012205fc00e40a1802209640d080a1169a2d4c5a58b4f088e24543708625190603fa050c0110342096401280a1184e30d422a8035020602aa050c44b0022068412c8101004a1aac31f86cf01420aac61441a1819a20845848b05043a2b220cdc01d161102460488b4e82ff004412c80d3089604042a98bc306d22f12080cc2b186205342bd401d803a0332048c2d7165d01fe18a808b066101ee2028a36806f16b42918b5b0bda16ac2c1819b06ea349400a800f10c234ac03f829700f616d404885ed0b5a21842138327034e03141eb817f024e0e4c0808299006d066e2d683c50195023e0c7808e810700f416a4027804e020a0cbc02703d504660138118832b009c0d64185804e0faa0aec02702b905ee013817a8303009c1344037844200da06dc22101b50586013868682b3009c5094155804e1f8a0a7c02707b9051e013846281fb009c07e4143804e1e0a09bc0270f8904d60138ca08263009c5b1412b804e1d2a094c0270d2104960138226823b009c5454113804e085a083c0270e6903ee013872881ef009c39540dd804e1cb206cc0270e39031e01387308187009c39740bd8442110205cc0270e7102ce01387148147009c39f409f804e1d22047c0270e490206013872280d729e41c588948023004401ac02700d50046040812900220f8c0098034810303ec0ef800c80f302046af406d856e029a031c74d007901660518b8b170e0d744fc404787ca02f201ec213103e011c41a831f004e018c02c814f007a0a9c00683a300da01e40478c4f0cea01cc0fa82c3014d023e05c879680f30c7c031803d00f214fc1618159012101e601e8059063e1162036c00d07460c7c013806300b2053c01e82a70e461d3c04f806d0eae01cc33b869516b61d4c1b1834a80db0b0c181874480c7018c02cc03d05920162031c047106a00f418f83e11b3e0b7202fc0270e6500f60238285004e02cc02f8063106a1ccc2da883b001a0e8c18f8547017a063c03986710c5e19dc34a86730dd21a8c315867909a2083c385876d105e1f8401e819680bf0c7c0598547017a01b4023800d004e030c68180790396063c03986710c5e031c3e580d91136023c02f40d989860c1c45186c705f2221a063c3a300e1030e023883501660c7c2a380bd004e053c039800d074619dc30e80270f2e1ccc05cc0b9105d02ce0538047016502fe272800c81670f8441a40798eaa00640d083c70b2501b6023800d00da0e8c41a406381ee018a036c06d00e30f8c011406d804e01b429f831f017a1514053883b0a5a01e438c875100e210ba03cc18f039a01c6281889280db0c7c29f80bd0b8a14b42da814f196e0d5c28183c9039a03341a987cc808f22e4023831f1b8a02f2023c957008e03dc45c82a700c7008432f4047863e011c4ab831f0be214fc45c82a710f204ac6c3405f841e219202cc3e3063e00b2023c0bd117100f601e83331aa1004e00983ac808701e468d8379050100fe17a82ef04de328a010ca89130d00464c380111266359c0fc811f024a003427384e10042084c2e282f10a4e373c40e402d817a338a010c461042a133c1a0802d044235045638317008500460fc8213068200846788439042a)))) (q (q (ReplayFast.packedGroup 6 0x28542548099060e1674055879e813300e442b8b0d1b79025650b8043002e019c09d881c8123012400280b50121010e021809900ce029c03c8019012a0ca416282cb015202dc05f8503015e027205fc005069225744a88272816f048404a40af809201e40ab8dd9026a0362054c0af1381025600c80a700f2012404c80671b86025405480e3079200144e08bd9016b055c28381350f4902a60538079013200645eb804300ce246c05788570b3a027204ac0950133026415380a91236370c021804900ce029c0578857013a202410583130fce12e42cb810c815f012403c80b502ba113c6ec8d53015e166c36c40b5809201e4555841101561ac42dc84b90dd225842ce80af84161fb2054c049054e019c05380791b86038c00289c104ae3764105815d009210446ec84b901f5029607180048133047c00882a70132370c0218049033e019c05380790032326402e85bf0a060a7c0028cd5013a376406c80dd030e14cc4b8409d809201e4404820b0a661f9c2aa8c6f1ba102660248011054e019c05380791b8601740aa85031bb23372033ca890132029c03c809d0416019c02480d300ae02e40c680fa80cf00d400c822f11c6367c03388ad146d027601a8099014e01e400c809d0142060c1f48a311162056c6cf80e705b2311c1a640a180ae012408e81570171027604c820b014e01e406980488133029c00c807900d22a2401a800903060b7451e80390252156c2ce8dc10ccd025602a819a80d300e40368d9f000900e602480c7012a207c034882d006e209c0c88157013202542a3803910460f6c446409980d23704416403980d220b40138049012a151c01c881f00d220b401b8827018e248435886e910ea064412b88da80d301a41f180950a8e00e400c8197006a01dc51b4069904e012404a85470072031c0c8859500d21acc36a8dd90b3a135a04ac0490236025441684af087a065c01a8013146502566e280a680f3151c03c40878a2e0fb428f40838a42001203fc8b10df501be1f08012809f09ec027800480cf03c4002405d958a0a0c002403f82120282013cdc10009006e09c803f03f50016024800507c6006c3f9800507c2017403384af004d019e00280371001017600d87f3034e001200dc005012a03dc3fa83f50eca0f8c002c0f7000a005c024805d00361eac3ff84b90ff606446d087f48037019c00d880080cf01746e285ef0ffe01243fd87090e0e1d9459580f30fe204cc64b87f880bb00143ec401b800a1f643fd819117360122002c20b0036371400287fb00ba1fe41fe880080bb285402e401b8ff600143f987ff00361e3c1ff87f9142a03e200dc7fb18662a243b2400580921fec37286b90cf201bc10587f30d42006c002888c8037082c037805d142a01243fd86e50fe61acc62786ad0d4e06442f183e5030a02a4052806702c60594043870710021d943fc83070216006c1f7406f80de1fec02486e50d7219e403f820b0fe61a846e2888d151203e40f68ca503f605a40088c5f01c2002a03fc7fb00921b9435c8679054e1a84508406f8fde1fec10587f30d2e0ac43ff83e50551007e64f86ad0c5e1ad435c84b909b222ec2f1895f0916080c375806f05c60b9403f801f010604142a682bd0cd6132a04ac3e10ffd009e65681850d3a009c51e40898346006201bc5ad0a4e00dc213851b0c12022201bc5ad078a0f8c3ed85ad018a149c1eb80d5006d02261f1888d05ba164a041c4b901160c5408080b480f71d1c1278b7e80f3090c024407190261e5c17e87f4800300040d0404980020122035c00102f501a6000825a80cb00041dc4063800206f2028c0010f4d011e000883e808b00040b0404380020f7a020c001033900f60008178807300040ba402d800228ea015c00102b1009e0008c92804700045f9402180020ec200cc001092d005e000811280270004009401580021e2a007c00110f9003600081a30225002e2d68dc11ac9002605381971172033c05c40059512193a000c005019600040058973001202fc1538005001a13841e3801700460e8451280150106084c03b800e802b084c00680170002001427080230742002c1e383c5144a05cc4b98061001202fc153801518f20fe4254802d001f003c20d4017802e002c1e3815b078a027410985ad00120f8c16d82291039005e005800907c626f2004c3e50016002400280610195002600483e10426002c2b2800d025615ac0028017019600562708023000a0f1c00a8001013a0e840fd809905d2346a00bc00b0aca003409584e1004615ac00282d3030a04641e38015000222bc1d0829503f605b4174804280130f8401180050be20034270801902ee00041d0809902da002c05b8213002a018400483c70aca04ac2b58dc503f6054c68d803b09ba025401387f28017001400581a500d62f4a00ac005000216bc011400b800a032c006800b000a03242e6800500ee074c00a8077078a17341738019078e290c00084d104a61aac31d8603002e01a4606401780020f1400c85cd078e290c00a82e700ee094c00b800509a20e0c3688c00802f006400b84671529005e355863b0c06134401c80af091204b454c40158032003400284d102ee002c51485cd001201dc1e283c71486005401c89cb008a0e0c5164015800a00640bb8001001a002c03d4009835a27aa002c019002e) (q (ReplayFast.packedGroup 6 0x62c016805705760a9c15780a700ee01640a28049003e00cc02d8031193e1ab434780650046001c0334023809212bc458884101fe023423540078a7e001c2d984cd004615dc10380628047273414d802301b501960008039031600b40a280770012015c15d80470092016400f8033000a0a9c15780a700b600c429f80070b66327c35986d5133206dc25980651082019c031820703de15dc06d89cc80cf000401c818b005a051403b800900ae0aec023804900b2007c0198005054e0abc053805b006214fc6a382a080cb01dc02489990966062c64f86b30daa06dc29f85b305f62054032806304f90196103861680c708b429f800703f6082400881c70b9a07142c581d50456227c1b680bc80b701dc0248c7502720f540f686f70df2203c09e85750b7a12bc0e084250902140c11d4059800200e4004818b005a015c0238005026e03f41ea801680af012403b8c9f0d7219e46898038805b011c00280010072062c0048049005a215c05c8307002e1e7c4ee813907aa07b41778d0b1012086436d86a101de16e414740478002002411e807709d205fc01c40458116006a004cdc1001201146e282dc808b0024000800500720ad401b85b5008e1e7c0688044808f0004002800900720ad42da8049008e03440c980d8808f0024000800500720ad402240098cba116c01b8dc5001201c200dc20b006500060008049016601643b987050e06015c6e2877900361d6c63283010ed2082c07980328037000402b8dc50ef2012402c87730bc6378456f820b000a0a9c16382df00661d9c3b484b90afa086c1ec876e800301643b980b3009200e43b68001014e12ac0348098800300e402c877301661c1438180491b8a1de4183875b03260a9c29481e1040200cc0f686f70b8e16cc1048001008e006a02cc3e100af000c3b6404d80261bea022c00b019900d66e1800b123600440568d010f5614ac02e403380661f9c1f08034806700cc01ac0030fc100ce00b80fb0092178c3f080330f1a1eac3b18c530292026a019cdc50fda1f8407d8a8915be1d8c15381508063030401c4023809a005a00ac83b0092018c279859d1bb1002e00580131519002e546800b006e0f8400280030089002e00583c707c60f5c5ee87b706a1003e001805e80170f242d6800b001e005401083c7079200d40188005140a34e200ac00b001e0f1c1e48035006200540028089084e05c40194015802e003c1e480310b5a0e6a007c3c7001600d401880050792003c0108a050b5a0112007c3c9001600d40188005002a00640118adf002e015c007838f11f5015e2da883b00ae224a00ac00b006a0f24018800502e2005402bc17d15be21e2018cc950b5a1afc0028031008a1bec0378002808b20ec18282ff1026347c01c40318016004464386bf192a16b40fc803117ba189c09f80e50f9d00562d688930a7620ea005c3c701be048400a802507920f8c1f280e1001600ce00286130b5a356a005c00b1076224c287805b063500961f28002802b047c0908005002a009401980c5190e003a019c53b047e0162012c0150242045401280330006005c1f3810f00fd00ce3d58002804b0a8c69e40158242037c00280150f2e005c6e1830910750056105803901be00141818796801f00cc043835b001e090403d400f863219241228b1e800700241f18009008a000c0248243014e003c01c80150012011400180190092090c053800f004a00e401b83f50ef2015c034806680af00dc0328bd6804b00e40538049054e12ac00ac0b30dea0f5c083400f8092177401b820b084e37bc153800f0146037407d85330972024c2cc84d4801f01242ee80570ef21d8c3b383151ba212e429986d3067e1ba404b4003814e011401a8009003201e40128a3f00ea060c0018a3d13d2003c00b803905b607f4039859d007202cc01b84ab002901ce14285e10306059c0c586b700e618e433986450cb618ac3748225022215744ff80ed0a5e0a4c0e889ee801f01e400c803500ea060c51e8025147e01140048037057e16741058779001e0624051400f80f2003c64d85dd0091003e007809f0856218a03ac009054e00dc03a4025801200dc01282a700eb109c01c806902de019e1838074804b01e4022823d006a00640c1800304ee09ac51e89e913ae27fc22880250176070c3208625004a035c0a68a36808b00d400c8005008a019c0c182dd014e01e404a8091147d02561308263049627a44eb89ff0c4e347c2c54091947a0f1450c8385146d019e0228005001200dc0248243014e019c01c809101661de40c785070129024602b83050145019e0538049008a001400480370416024402b80fb00ce028a048c0a7009200dc3bc876300cf141c1bd404580120a9c213888c8013019c0048091006a029c03c80190026016c0228a3115ba0124105819500ae04c2033c091006a029c03c8019054e02740048091014e01e405080490416034a004c09100ce029c03c8099112e002400c8035013b004c5184099807230cc6de82a7111a1b5c03a830705f21e4c0da87688123010c01c801700ce023c05380790092024404a82b7000a02742dc8bad0131027601c8079011e012404a82b7000a25c404cc93b0276369204ac18103310246021803900ce029c50b8095000a01b40484095942e01240218039002e019c0538095103a) (ReplayFast.packedGroup 5 0x104004400b8042002a003c23d03fa00d2002c0070009008e11e864e802f08f4156400980122cca007c06d0071002e0058017004a000a005c00f0046002c03080370099002e00b800b004b0b44000400b8002002c1f182a7003f20ec1ed801e8047003c0008023002e002c11e865d00e1008e00b82d1058a002c015883b001208f43e78309016200f43e48b54803f08f41b583090a0e02043e587c70322128a00bc0170001004e00480130b41005e5448001001608f4153803907ca0f8c0018051011e012419280410f520eda005c0050086009400240098002007c11e8017001206e400583e30061007e002802d002e00240dc804e802f00040908001003e00141678003002d007e000800907c6004c12340178002001416582c1004500360cf832b003d002600483c5001a001400483c70075003600b80430019005e00b81b9001a07ec0f6800104d62a2403e400d80120f1c00481b917010026006820b0052002420e80010012003410582a70592000c1f18ce280530024006820b004b000416082cf0006008e153805319c50026004800b004500260198271001a00240008cb3128600741058028803b0094000400d808a002c0228005003a031400682eb00061f5a00ec02f002e0814022800503721464023825f0fae0024569801d13a1011e0228005005e00ec2b58002808b00bc00b804385960002017c02f0012250c000403383723274000402f802e109c00087ab1b86010c00ac0a7106a356c00a805e80470014129825f01990076346810300010026019802f0002008c00281b9003a0f940918003024a07ec544879700e20c0c18481ed0072002441d401d8066008c002805504a60072019c0330046002a019c00107c6008c002825f006500fe1f280008067004c1d5403180260762016c0e30001008e4b9802300570f8c0004023809a000402a801d07ca000c0038b171512007a004c5ef0361001e00b8003009500060038009001e00041f08003041601aa000c00f000e0024000801f809220d402f883b03ee1e5a000c0090092007c42b85e30001007e00780490bae00043cf801f000e082c24c80328003007c0038001008a1efa00fc0070002047400480490172082c019802b06c1003e0ad80e90015001e00383e1001e007c053800100720fd40048d9f1b95007e053800100720fd43cb8001014e00e41fa80091999001e0168047000a000401c818b009217940048077193e1ab43178057055e001c40e8143003e005c0fe802300621e943c884af12d6073c11484b503d22e7a018c085007e248a011c07700262dda00fc1e503da080c0194007808e001400480010072))) (q (ReplayFast.packedGroup 2 0x2ec2002c0090022002c0008943000a004c001800f0036001c00b40139b8a1eac01140058012004400580011286007401f8005001b370c2138014801300041f2801900060f8c005801300122a240064009801e0022009c0a500160174041800b07c6000c0108dc3002620ea010c00b00ba03141f180050013) (q (ReplayFast.packedGroup 1 0x6401c8303007a001a006c03f00060024008800b0002250c006800e800f2f5c0038a80801f009c01f80030012004400580011286336a003c3890b9a) (ReplayFast.packedGroup 0 0xb001200440028001128600fc001800d000e370c213801e800f))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok19555 : (runProg 6 (evenMask 217) (s19555,get4 s19555 0) p19555).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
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
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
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
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z727 := (m.upC 14 0 [15, 10] (by decide))
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
  have Z741 := (m.lowC 14 0 [15, 12, 10, 6, 30, 46] (by decide))
  have Z742 := (m.upC 14 1 [15, 12] (by decide))
  have Z743 := (m.upC 14 1 [15, 10] (by decide))
  have Z744 := (m.upC 14 1 [15, 6] (by decide))
  have Z745 := (m.upC 14 1 [15, 30] (by decide))
  have Z747 := (m.upC 14 1 [12, 10] (by decide))
  have Z748 := (m.upC 14 1 [12, 6] (by decide))
  have Z749 := (m.upC 14 1 [12, 30] (by decide))
  have Z750 := (m.upC 14 1 [12, 46] (by decide))
  have Z751 := (m.upC 14 1 [10, 6] (by decide))
  have Z752 := (m.upC 14 1 [10, 30] (by decide))
  have Z754 := (m.upC 14 1 [6, 30] (by decide))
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
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1045 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1257 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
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
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1318 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1324 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1350 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1351 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1492 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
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
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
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
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1619 := (m.upC 31 0 [29, 27, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1887 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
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
  have Z1932 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1941 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1944 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2341 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2357 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2363 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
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
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
  have Z2518 := (m.upC 48 0 [52, 56] (by decide))
  have Z2524 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [49, 50] (by decide))
  have Z2526 := (m.upC 48 1 [49, 52] (by decide))
  have Z2527 := (m.upC 48 1 [49, 56] (by decide))
  have Z2530 := (m.upC 48 1 [50, 52] (by decide))
  have Z2531 := (m.upC 48 1 [50, 56] (by decide))
  have Z2534 := (m.upC 48 1 [52, 56] (by decide))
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
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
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
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2927 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2930 := (m.upC 56 0 [60, 48, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2940 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2943 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2953 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2956 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2988 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3002 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3006 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3008 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z3009 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3011 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3023 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3037 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3049 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3050 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3051 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3062 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3063 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3073 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3075 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3080 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3082 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3084 := (m.upC 59 0 [57, 63, 27] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3100 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3109 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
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
  have Z3164 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3165 := (m.upC 60 1 [62, 52, 28] (by decide))
  have Z3166 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3175 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3184 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3186 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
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
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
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
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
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
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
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
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4053 := (m.poolC true [11, 19] [16] 0 0 (by decide))
  have Z4055 := (m.poolC true [11, 19] [32] 0 0 (by decide))
  have Z4197 := (m.poolC true [19, 25] [16] 0 0 (by decide))
  have Z4199 := (m.poolC true [19, 25] [32] 0 0 (by decide))
  have Z4213 := (m.poolC true [19, 35] [16] 0 0 (by decide))
  have Z4215 := (m.poolC true [19, 35] [32] 0 0 (by decide))
  have Z4245 := (m.poolC true [19, 59] [16] 0 0 (by decide))
  have Z4247 := (m.poolC true [19, 59] [32] 0 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 19, 44] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [19, 22, 44] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [19, 28, 38] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [19, 38, 44] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [19, 44, 61] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 44, 61] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5879 := (m.poolC false [5] [30, 46] 1 0 (by decide))
  have Z5915 := (m.poolC false [33] [30, 46] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [30] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 18] [30] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 45] [30] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6027 := (m.poolC false [3, 57] [46] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6035 := (m.poolC false [5, 17] [46] 0 0 (by decide))
  have Z6038 := (m.poolC false [5, 18] [30] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [30] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 36] [30] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 36] [46] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 39] [30] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 40] [30] 1 0 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6086 := (m.poolC false [5, 45] [30] 1 0 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 53] [30] 1 0 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6099 := (m.poolC false [5, 57] [46] 0 0 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 34] [30] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 36] [30] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 39] [30] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 40] [30] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [30] 1 0 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 53] [30] 1 0 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6170 := (m.poolC false [17, 18] [30] 1 0 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6198 := (m.poolC false [17, 34] [30] 1 0 (by decide))
  have Z6218 := (m.poolC false [17, 45] [30] 1 0 (by decide))
  have Z6219 := (m.poolC false [17, 45] [46] 0 0 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6227 := (m.poolC false [17, 53] [46] 0 0 (by decide))
  have Z6231 := (m.poolC false [17, 57] [46] 0 0 (by decide))
  have Z6234 := (m.poolC false [18, 20] [30] 1 0 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6254 := (m.poolC false [18, 33] [30] 1 0 (by decide))
  have Z6270 := (m.poolC false [18, 40] [30] 1 0 (by decide))
  have Z6278 := (m.poolC false [18, 45] [30] 1 0 (by decide))
  have Z6282 := (m.poolC false [18, 51] [30] 1 0 (by decide))
  have Z6286 := (m.poolC false [18, 53] [30] 1 0 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6291 := (m.poolC false [18, 57] [46] 0 0 (by decide))
  have Z6298 := (m.poolC false [20, 24] [30] 1 0 (by decide))
  have Z6302 := (m.poolC false [20, 27] [30] 1 0 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6346 := (m.poolC false [20, 57] [30] 1 0 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6414 := (m.poolC false [24, 34] [30] 1 0 (by decide))
  have Z6418 := (m.poolC false [24, 36] [30] 1 0 (by decide))
  have Z6422 := (m.poolC false [24, 39] [30] 1 0 (by decide))
  have Z6426 := (m.poolC false [24, 40] [30] 1 0 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6442 := (m.poolC false [24, 53] [30] 1 0 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6458 := (m.poolC false [27, 34] [30] 1 0 (by decide))
  have Z6462 := (m.poolC false [27, 36] [30] 1 0 (by decide))
  have Z6470 := (m.poolC false [27, 40] [30] 1 0 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6486 := (m.poolC false [27, 53] [30] 1 0 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6542 := (m.poolC false [33, 39] [30] 1 0 (by decide))
  have Z6546 := (m.poolC false [33, 40] [30] 1 0 (by decide))
  have Z6554 := (m.poolC false [33, 45] [30] 1 0 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6567 := (m.poolC false [33, 57] [46] 0 0 (by decide))
  have Z6594 := (m.poolC false [34, 53] [30] 1 0 (by decide))
  have Z6598 := (m.poolC false [34, 57] [30] 1 0 (by decide))
  have Z6599 := (m.poolC false [34, 57] [46] 0 0 (by decide))
  have Z6622 := (m.poolC false [36, 53] [30] 1 0 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6626 := (m.poolC false [36, 57] [30] 1 0 (by decide))
  have Z6627 := (m.poolC false [36, 57] [46] 0 0 (by decide))
  have Z6638 := (m.poolC false [39, 45] [30] 1 0 (by decide))
  have Z6646 := (m.poolC false [39, 53] [30] 1 0 (by decide))
  have Z6650 := (m.poolC false [39, 57] [30] 1 0 (by decide))
  have Z6651 := (m.poolC false [39, 57] [46] 0 0 (by decide))
  have Z6658 := (m.poolC false [40, 45] [30] 1 0 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6666 := (m.poolC false [40, 53] [30] 1 0 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6671 := (m.poolC false [40, 57] [46] 0 0 (by decide))
  have Z6690 := (m.poolC false [45, 51] [30] 1 0 (by decide))
  have Z6694 := (m.poolC false [45, 53] [30] 1 0 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6702 := (m.poolC false [51, 53] [30] 1 0 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6707 := (m.poolC false [51, 57] [46] 0 0 (by decide))
  have Z6710 := (m.poolC false [53, 57] [30] 1 0 (by decide))
  have Z6711 := (m.poolC false [53, 57] [46] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 24, 27] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 24, 45] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 36, 45] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 40, 53] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 18, 45] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 24, 45] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 27, 40] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 39, 40] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 40, 45] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 45, 57] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 18, 45] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 24, 45] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 36, 45] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 39, 40] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [17, 24, 45] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [17, 36, 45] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [17, 39, 40] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [18, 36, 45] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [18, 39, 45] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [18, 45, 53] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [20, 24, 45] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [20, 39, 45] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [20, 45, 53] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [24, 27, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [24, 27, 34] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [24, 27, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [24, 33, 45] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [24, 34, 45] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [24, 34, 51] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [24, 36, 45] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [24, 39, 45] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [24, 40, 45] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [24, 45, 51] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [24, 45, 53] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [27, 34, 45] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [27, 36, 45] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [27, 39, 40] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [27, 40, 45] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [27, 40, 53] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 36, 45] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 40, 53] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 39, 53] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [36, 40, 45] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [36, 40, 53] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 45, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 45, 53] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 45, 57] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [39, 40, 45] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [39, 40, 51] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [39, 40, 53] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [39, 40, 57] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [39, 45, 57] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [40, 45, 53] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [40, 51, 53] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 53, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h20 h30 h38 h40 h70 h84 h86 h88 h94 h100 h106 h108 h110 h118
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u38 := posOk (f:=f) (i:=38) ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mpr h38)
  have u40 := negOk (f:=f) (i:=40) (fun eq => h40 ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mp eq))
  have u70 := negOk (f:=f) (i:=70) (fun eq => h70 ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u22 := (R u86 Z1076 86)
  have u24 := (R u88 Z1182 88)
  have u102 := (R u38 Z1924 38)
  have u42 := (R u106 Z2136 106)
  have u44 := (R u108 Z2242 108)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s19555 := ⟨⟨⟨⟨⟨⟨(R u1 Z9 1),(R (R Z5234 u20 20) u84 84),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z1142,Z6817,Z1142,Z1142⟩,⟨(R u38 Z2356 38),(R Z7772 u110 110),(R u38 Z2356 38),(R u38 Z2356 38)⟩,Z3318⟩,⟨⟨(R u65 Z239 65),Z5655,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R Z1339 u94 94),(R Z6979 u70 70),(R Z1339 u94 94),(R Z1339 u94 94)⟩,Z2647,Z3639⟩,⟨⟨Z562,Z6134,Z562,Z562⟩,⟨(R u30 Z1510 30),(R Z7148 u110 110),(R u30 Z1510 30),(R u30 Z1510 30)⟩,(R u113 Z2958 113),Z3886⟩,⟨⟨(R u15 Z759 15),Z6598,(R u15 Z759 15),(R u15 Z759 15)⟩,⟨(R u38 Z1933 38),(R Z7571 u40 40),(R u38 Z1933 38),(R u38 Z1933 38)⟩,(R u127 Z3151 127),Z5009⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R Z5260 u20 20) u84 84),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1256,(R Z6852 u110 110),Z1256,Z1256⟩,⟨(R (R Z2475 u40 40) u44 44),(R Z7815 u118 118),(R (R Z2475 u40 40) u44 44),(R (R Z2475 u40 40) u44 44)⟩,Z3412⟩,⟨⟨Z353,(R Z5784 u100 100),Z353,Z353⟩,⟨Z1390,(R Z7013 u70 70),Z1390,Z1390⟩,(R u113 Z2738 113),Z3716⟩,⟨⟨(R u108 Z607 108),(R Z6220 u110 110),(R u108 Z607 108),(R u108 Z607 108)⟩,⟨(R u30 Z1618 30),(R Z7220 u40 40),(R u30 Z1618 30),(R u30 Z1618 30)⟩,(R u106 Z3007 106),Z4757⟩,⟨⟨(R u79 Z791 79),Z6671,(R u79 Z791 79),(R u79 Z791 79)⟩,⟨Z2029,(R Z7629 u110 110),Z2029,Z2029⟩,(R u30 Z3197 30),(R (R Z5070 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u65 Z115 65),(R (R Z5291 u20 20) u84 84),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1290,(R Z6883 u118 118),Z1290,Z1290⟩,⟨(R u113 Z2540 113),(R (R Z7851 u110 110) u118 118),(R u113 Z2540 113),(R u113 Z2540 113)⟩,Z3495⟩,⟨⟨(R u1 Z423 1),(R Z6014 u110 110),(R u1 Z423 1),(R u1 Z423 1)⟩,⟨Z1423,(R (R Z7036 u70 70) u118 118),Z1423,Z1423⟩,(R u127 Z2837 127),Z3774⟩,⟨⟨(R u79 Z660 79),Z6302,(R u79 Z660 79),(R u79 Z660 79)⟩,⟨(R (R Z1761 u100 100) u102 102),Z7256,(R (R Z1761 u100 100) u102 102),(R (R Z1761 u100 100) u102 102)⟩,(R u127 Z3057 127),(R Z4803 u100 100)⟩,⟨⟨(R Z888 u20 20),(R Z6723 u70 70),(R Z888 u20 20),(R Z888 u20 20)⟩,⟨(R u108 (R u106 Z2164 106) 108),(R Z7665 u118 118),(R u108 (R u106 Z2164 106) 108),(R u108 (R u106 Z2164 106) 108)⟩,(R u127 Z3250 127),Z5144⟩⟩,⟨⟨⟨Z178,Z5430,Z178,Z178⟩,⟨(R u30 Z1306 30),(R (R Z6913 u70 70) u110 110),(R u30 Z1306 30),(R u30 Z1306 30)⟩,(R u113 Z2576 113),Z3560⟩,⟨⟨(R u106 Z500 106),(R (R Z6074 u40 40) u70 70),(R u106 Z500 106),(R u106 Z500 106)⟩,⟨(R u30 Z1452 30),Z7104,(R u30 Z1452 30),(R u30 Z1452 30)⟩,(R u88 Z2895 88),Z3848⟩,⟨⟨(R u15 Z728 15),(R Z6486 u118 118),(R u15 Z728 15),(R u15 Z728 15)⟩,⟨Z1871,(R Z7360 u118 118),Z1871,Z1871⟩,(R u108 Z3100 108),Z4917⟩,⟨⟨(R Z967 u84 84),Z6754,(R Z967 u84 84),(R Z967 u84 84)⟩,⟨(R u108 (R u106 Z2280 106) 108),(R Z7739 u118 118),(R u108 (R u106 Z2280 106) 108),(R u108 (R u106 Z2280 106) 108)⟩,(R u63 Z3271 63),(R (R (R Z5212 u20 20) u84 84) u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R Z5243 u20 20) u84 84),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1181,(R Z6825 u110 110),Z1181,Z1181⟩,⟨(R u38 Z2363 38),(R Z7785 u118 118),(R u38 Z2363 38),(R u38 Z2363 38)⟩,Z3325⟩,⟨⟨(R u15 Z305 15),(R Z5671 u100 100),(R u15 Z305 15),(R u15 Z305 15)⟩,⟨Z1349,(R Z6993 u70 70),Z1349,Z1349⟩,(R Z2670 u20 20),Z3647⟩,⟨⟨Z579,(R Z6154 u110 110),Z579,Z579⟩,⟨(R u30 Z1519 30),(R Z7155 u40 40),(R u30 Z1519 30),(R u30 Z1519 30)⟩,(R Z2988 u42 42),(R (R Z4199 u20 20) u84 84)⟩,⟨⟨(R u15 Z763 15),Z6626,(R u15 Z763 15),(R u15 Z763 15)⟩,⟨(R u38 Z1943 38),(R Z7593 u110 110),(R u38 Z1943 38),(R u38 Z1943 38)⟩,(R u127 Z3162 127),Z5051⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z5265 u20 20) u84 84),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1262,Z6860,Z1262,Z1262⟩,⟨(R (R Z2479 u40 40) u44 44),(R (R Z7821 u40 40) u118 118),(R (R Z2479 u40 40) u44 44),(R (R Z2479 u40 40) u44 44)⟩,Z3432⟩,⟨⟨(R (R Z378 u24 24) u40 40),Z5865,(R (R Z378 u24 24) u40 40),(R (R Z378 u24 24) u40 40)⟩,⟨Z1395,(R (R (R Z7018 u40 40) u70 70) u110 110),Z1395,Z1395⟩,(R u113 Z2745 113),Z3739⟩,⟨⟨(R u108 Z611 108),Z6231,(R u108 Z611 108),(R u108 Z611 108)⟩,⟨(R u88 Z1650 88),Z7228,(R u88 Z1650 88),(R u88 Z1650 88)⟩,(R u106 Z3011 106),(R (R Z4769 u20 20) u84 84)⟩,⟨⟨(R u49 (R u1 Z821 1) 49),(R (R Z6696 u110 110) u118 118),(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨(R (R Z2078 u100 100) u102 102),Z7643,(R (R Z2078 u100 100) u102 102),(R (R Z2078 u100 100) u102 102)⟩,(R (R Z3226 u94 94) u110 110),Z5103⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R Z5301 u20 20) u84 84),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u30 Z1294 30),(R Z6889 u70 70),(R u30 Z1294 30),(R u30 Z1294 30)⟩,(R u49 Z2544 49),Z3505⟩,⟨⟨(R u65 Z449 65),(R Z6030 u70 70),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1430,(R Z7046 u40 40),Z1430,Z1430⟩,(R u127 Z2849 127),Z3800⟩,⟨⟨(R u30 Z688 30),Z6414,(R u30 Z688 30),(R u30 Z688 30)⟩,⟨Z1789,(R Z7270 u118 118),Z1789,Z1789⟩,Z3073,Z4837⟩,⟨⟨(R Z914 u84 84),(R (R Z6729 u70 70) u118 118),(R Z914 u84 84),(R Z914 u84 84)⟩,⟨(R u108 (R u106 Z2178 106) 108),(R (R Z7671 u40 40) u118 118),(R u108 (R u106 Z2178 106) 108),(R u108 (R u106 Z2178 106) 108)⟩,(R u127 Z3256 127),(R Z5152 u100 100)⟩⟩,⟨⟨⟨(R (R Z191 u84 84) u100 100),Z5509,(R (R Z191 u84 84) u100 100),(R (R Z191 u84 84) u100 100)⟩,⟨Z1317,(R Z6936 u70 70),Z1317,Z1317⟩,(R u49 Z2598 49),Z3579⟩,⟨⟨(R u106 Z504 106),(R (R Z6087 u70 70) u110 110),(R u106 Z504 106),(R u106 Z504 106)⟩,⟨Z1491,(R Z7114 u110 110),Z1491,Z1491⟩,(R Z2906 u118 118),Z3860⟩,⟨⟨(R u79 Z742 79),(R Z6542 u40 40),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨Z1887,(R (R Z7393 u110 110) u118 118),Z1887,Z1887⟩,(R u108 Z3111 108),(R (R Z4925 u20 20) u84 84)⟩,⟨⟨(R Z1045 u22 22),Z6761,(R Z1045 u22 22),(R Z1045 u22 22)⟩,⟨(R u108 (R Z2293 u100 100) 108),(R Z7746 u118 118),(R u108 (R Z2293 u100 100) 108),(R u108 (R Z2293 u100 100) 108)⟩,(R u127 Z3291 127),(R (R Z5219 u20 20) u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z5247 u20 20) u84 84),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u88 (R u86 Z1222 86) 88),Z6839,(R u88 (R u86 Z1222 86) 88),(R u88 (R u86 Z1222 86) 88)⟩,⟨(R u63 (R u15 Z2417 15) 63),Z7795,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,Z3352⟩,⟨⟨(R u79 Z328 79),(R Z5715 u100 100),(R u79 Z328 79),(R u79 Z328 79)⟩,⟨Z1366,(R (R Z6999 u70 70) u118 118),Z1366,Z1366⟩,(R Z2694 u100 100),Z3683⟩,⟨⟨(R Z590 u44 44),(R Z6163 u118 118),(R Z590 u44 44),(R Z590 u44 44)⟩,⟨(R u63 (R u15 Z1569 15) 63),(R (R Z7168 u110 110) u118 118),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,Z2992,(R (R Z4247 u20 20) u84 84)⟩,⟨⟨(R u15 Z767 15),(R Z6650 u40 40),(R u15 Z767 15),(R u15 Z767 15)⟩,⟨(R Z2002 u40 40),Z7602,(R Z2002 u40 40),(R Z2002 u40 40)⟩,(R u127 Z3166 127),(R (R Z5060 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R (R Z5271 u20 20) u84 84) u100 100),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1268,(R Z6866 u40 40),Z1268,Z1268⟩,⟨(R u49 Z2518 49),(R (R Z7829 u40 40) u110 110),(R u49 Z2518 49),(R u49 Z2518 49)⟩,Z3460⟩,⟨⟨(R u88 Z396 88),Z5915,(R u88 Z396 88),(R u88 Z396 88)⟩,⟨Z1401,(R (R Z7023 u70 70) u110 110),Z1401,Z1401⟩,(R Z2775 u22 22),Z3760⟩,⟨⟨(R u15 Z630 15),Z6254,(R u15 Z630 15),(R u15 Z630 15)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z7234 u110 110),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,(R u63 Z3024 63),(R (R Z4773 u20 20) u84 84)⟩,⟨⟨(R u113 (R u65 Z847 65) 113),Z6707,(R u113 (R u65 Z847 65) 113),(R u113 (R u65 Z847 65) 113)⟩,⟨Z2099,Z7649,Z2099,Z2099⟩,(R u63 Z3233 63),Z5114⟩⟩,⟨⟨⟨(R u65 Z130 65),(R (R Z5306 u20 20) u84 84),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1298,(R (R Z6897 u70 70) u110 110),Z1298,Z1298⟩,(R u49 Z2548 49),Z3524⟩,⟨⟨Z471,(R Z6038 u70 70),Z471,Z471⟩,⟨Z1439,Z7052,Z1439,Z1439⟩,Z2859,Z3826⟩,⟨⟨Z693,(R Z6436 u110 110),Z693,Z693⟩,⟨(R Z1813 u100 100),(R (R Z7276 u40 40) u118 118),(R Z1813 u100 100),(R Z1813 u100 100)⟩,Z3084,(R Z4862 u100 100)⟩,⟨⟨Z943,Z6738,Z943,Z943⟩,⟨(R Z2214 u44 44),(R Z7682 u110 110),(R Z2214 u44 44),(R Z2214 u44 44)⟩,(R u127 Z3261 127),Z5183⟩⟩,⟨⟨⟨(R u1 Z201 1),Z5531,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨Z1324,(R Z6968 u70 70),Z1324,Z1324⟩,(R u113 Z2623 113),Z3614⟩,⟨⟨(R u15 Z519 15),(R (R Z6095 u70 70) u118 118),(R u15 Z519 15),(R u15 Z519 15)⟩,⟨(R Z1495 u94 94),Z7129,(R Z1495 u94 94),(R Z1495 u94 94)⟩,(R u49 Z2927 49),Z3866⟩,⟨⟨(R u79 Z747 79),(R Z6556 u110 110),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R Z1919 u102 102),Z7450,(R Z1919 u102 102),(R Z1919 u102 102)⟩,(R u108 Z3117 108),(R (R Z4932 u20 20) u84 84)⟩,⟨⟨(R u86 Z1053 86),Z6783,(R u86 Z1053 86),(R u86 Z1053 86)⟩,⟨Z2319,(R (R Z7752 u40 40) u118 118),Z2319,Z2319⟩,(R u127 Z3295 127),(R (R Z5223 u20 20) u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),(R (R Z5255 u20 20) u84 84),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1235,Z6845,Z1235,Z1235⟩,⟨(R u127 (R u79 Z2443 79) 127),(R Z7806 u118 118),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,Z3394⟩,⟨⟨(R u79 Z341 79),Z5751,(R u79 Z341 79),(R u79 Z341 79)⟩,⟨Z1375,(R Z7008 u70 70),Z1375,Z1375⟩,(R (R Z2699 u84 84) u100 100),Z3697⟩,⟨⟨(R u108 Z601 108),Z6194,(R u108 Z601 108),(R u108 Z601 108)⟩,⟨(R u127 (R u79 Z1595 79) 127),(R Z7172 u118 118),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,Z3002,(R Z4741 u100 100)⟩,⟨⟨(R u79 Z787 79),(R Z6660 u110 110),(R u79 Z787 79),(R u79 Z787 79)⟩,⟨Z2009,(R Z7617 u40 40),Z2009,Z2009⟩,(R u30 Z3186 30),(R (R Z5065 u20 20) u84 84)⟩⟩,⟨⟨⟨Z88,(R (R (R Z5275 u20 20) u84 84) u100 100),Z88,Z88⟩,⟨Z1286,(R (R Z6879 u110 110) u118 118),Z1286,Z1286⟩,⟨(R u113 Z2527 113),(R (R Z7838 u110 110) u118 118),(R u113 Z2527 113),(R u113 Z2527 113)⟩,Z3488⟩,⟨⟨Z406,Z5978,Z406,Z406⟩,⟨Z1410,(R (R (R Z7032 u70 70) u110 110) u118 118),Z1410,Z1410⟩,(R u63 Z2815 63),Z3764⟩,⟨⟨(R u79 Z647 79),(R Z6286 u118 118),(R u79 Z647 79),(R u79 Z647 79)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z7248,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,(R u127 Z3045 127),(R (R Z4780 u20 20) u84 84)⟩,⟨⟨Z864,(R Z6714 u70 70),Z864,Z864⟩,⟨(R Z2108 u42 42),(R Z7656 u110 110),(R Z2108 u42 42),(R Z2108 u42 42)⟩,(R u63 Z3241 63),Z5135⟩⟩,⟨⟨⟨(R Z162 u20 20),(R (R Z5310 u20 20) u84 84),(R Z162 u20 20),(R Z162 u20 20)⟩,⟨Z1302,(R Z6905 u70 70),Z1302,Z1302⟩,(R u113 Z2569 113),Z3543⟩,⟨⟨(R u106 Z489 106),(R Z6064 u70 70),(R u106 Z489 106),(R u106 Z489 106)⟩,⟨(R Z1444 u84 84),Z7095,(R Z1444 u84 84),(R Z1444 u84 84)⟩,(R (R Z2883 u24 24) u40 40),Z3831⟩,⟨⟨(R (R (R Z721 u70 70) u94 94) u110 110),Z6458,(R (R (R Z721 u70 70) u94 94) u110 110),(R (R (R Z721 u70 70) u94 94) u110 110)⟩,⟨Z1821,(R Z7289 u110 110),Z1821,Z1821⟩,(R Z3094 u44 44),(R Z4867 u100 100)⟩,⟨⟨Z963,(R Z6746 u118 118),Z963,Z963⟩,⟨(R u108 (R u106 Z2271 106) 108),Z7686,(R u108 (R u106 Z2271 106) 108),(R u108 (R u106 Z2271 106) 108)⟩,(R u63 Z3267 63),(R (R Z5208 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u65 Z232 65),Z5583,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1334,(R Z6974 u70 70),Z1334,Z1334⟩,(R u113 Z2634 113),Z3619⟩,⟨⟨(R u79 Z550 79),Z6106,(R u79 Z550 79),(R u79 Z550 79)⟩,⟨(R u30 Z1503 30),(R Z7135 u118 118),(R u30 Z1503 30),(R u30 Z1503 30)⟩,(R u113 Z2943 113),Z3880⟩,⟨⟨(R u79 Z751 79),(R Z6564 u118 118),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R u38 Z1929 38),(R (R Z7484 u110 110) u118 118),(R u38 Z1929 38),(R u38 Z1929 38)⟩,(R u63 Z3126 63),(R (R Z4936 u20 20) u84 84)⟩,⟨⟨(R u88 (R u86 Z1103 86) 88),Z6808,(R u88 (R u86 Z1103 86) 88),(R u88 (R u86 Z1103 86) 88)⟩,⟨(R Z2345 u110 110),(R Z7765 u110 110),(R Z2345 u110 110),(R Z2345 u110 110)⟩,(R u127 Z3299 127),(R (R Z5230 u20 20) u84 84)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),(R (R Z5235 u20 20) u84 84),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R Z1153 u24 24),Z6819,(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨(R u38 Z2357 38),(R (R Z7778 u40 40) u110 110),(R u38 Z2357 38),(R u38 Z2357 38)⟩,Z3320⟩,⟨⟨(R u38 Z256 38),Z5659,(R u38 Z256 38),(R u38 Z256 38)⟩,⟨(R Z1340 u94 94),(R (R Z6980 u70 70) u118 118),(R Z1340 u94 94),(R Z1340 u94 94)⟩,Z2655,Z3641⟩,⟨⟨Z565,Z6138,Z565,Z565⟩,⟨(R u30 Z1512 30),(R Z7150 u118 118),(R u30 Z1512 30),(R u30 Z1512 30)⟩,Z2965,(R (R Z4053 u20 20) u84 84)⟩,⟨⟨(R u15 Z760 15),Z6599,(R u15 Z760 15),(R u15 Z760 15)⟩,⟨(R u38 Z1934 38),Z7575,(R u38 Z1934 38),(R u38 Z1934 38)⟩,(R u127 Z3152 127),Z5011⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z5262 u20 20) u84 84),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1257,(R Z6854 u118 118),Z1257,Z1257⟩,⟨(R (R Z2476 u40 40) u44 44),(R Z7817 u118 118),(R (R Z2476 u40 40) u44 44),(R (R Z2476 u40 40) u44 44)⟩,Z3417⟩,⟨⟨(R Z375 u40 40),(R Z5785 u100 100),(R Z375 u40 40),(R Z375 u40 40)⟩,⟨Z1392,(R (R Z7014 u70 70) u118 118),Z1392,Z1392⟩,(R u113 Z2739 113),Z3719⟩,⟨⟨Z608,Z6222,Z608,Z608⟩,⟨(R u30 Z1619 30),(R Z7223 u110 110),(R u30 Z1619 30),(R u30 Z1619 30)⟩,(R u106 Z3008 106),(R Z4758 u100 100)⟩,⟨⟨(R u79 Z792 79),(R Z6690 u110 110),(R u79 Z792 79),(R u79 Z792 79)⟩,⟨Z2064,(R Z7630 u118 118),Z2064,Z2064⟩,Z3198,(R (R Z5071 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u65 Z116 65),(R (R Z5298 u20 20) u84 84),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1291,(R Z6884 u70 70),Z1291,Z1291⟩,⟨Z2541,(R Z7852 u118 118),Z2541,Z2541⟩,Z3496⟩,⟨⟨(R u65 Z440 65),(R Z6022 u118 118),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1424,Z7040,Z1424,Z1424⟩,(R u127 Z2840 127),Z3793⟩,⟨⟨Z669,Z6310,Z669,Z669⟩,⟨Z1765,Z7262,Z1765,Z1765⟩,(R u127 Z3062 127),Z4815⟩,⟨⟨(R Z889 u22 22),(R (R Z6724 u40 40) u70 70),(R Z889 u22 22),(R Z889 u22 22)⟩,⟨(R u108 (R u106 Z2166 106) 108),(R Z7667 u40 40),(R u108 (R u106 Z2166 106) 108),(R u108 (R u106 Z2166 106) 108)⟩,(R u127 Z3252 127),Z5145⟩⟩,⟨⟨⟨(R Z188 u84 84),Z5442,(R Z188 u84 84),(R Z188 u84 84)⟩,⟨(R u30 Z1307 30),(R Z6914 u70 70),(R u30 Z1307 30),(R u30 Z1307 30)⟩,(R u113 Z2577 113),Z3572⟩,⟨⟨(R u106 Z501 106),(R Z6078 u70 70),(R u106 Z501 106),(R u106 Z501 106)⟩,⟨(R u30 Z1455 30),(R Z7105 u118 118),(R u30 Z1455 30),(R u30 Z1455 30)⟩,(R u88 Z2903 88),Z3849⟩,⟨⟨(R u15 Z732 15),Z6490,(R u15 Z732 15),(R u15 Z732 15)⟩,⟨(R u38 Z1873 38),(R Z7363 u40 40),(R u38 Z1873 38),(R u38 Z1873 38)⟩,(R u108 Z3105 108),(R (R Z4922 u20 20) u84 84)⟩,⟨⟨Z969,Z6755,Z969,Z969⟩,⟨(R u108 (R u106 Z2281 106) 108),Z7740,(R u108 (R u106 Z2281 106) 108),(R u108 (R u106 Z2281 106) 108)⟩,(R u63 Z3272 63),(R (R Z5214 u20 20) u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z5244 u20 20) u84 84),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u88 (R u86 Z1210 86) 88),Z6826,(R u88 (R u86 Z1210 86) 88),(R u88 (R u86 Z1210 86) 88)⟩,⟨Z2364,(R Z7791 u110 110),Z2364,Z2364⟩,Z3335⟩,⟨⟨(R u15 Z308 15),Z5704,(R u15 Z308 15),(R u15 Z308 15)⟩,⟨Z1350,(R (R Z6994 u40 40) u70 70),Z1350,Z1350⟩,(R Z2671 u20 20),Z3649⟩,⟨⟨(R Z587 u44 44),(R Z6155 u110 110),(R Z587 u44 44),(R Z587 u44 44)⟩,⟨(R u30 (R Z1525 u22 22) 30),(R (R Z7156 u40 40) u118 118),(R u30 (R Z1525 u22 22) 30),(R u30 (R Z1525 u22 22) 30)⟩,(R Z2989 u42 42),(R (R (R Z4213 u20 20) u84 84) u100 100)⟩,⟨⟨(R u15 Z764 15),Z6627,(R u15 Z764 15),(R u15 Z764 15)⟩,⟨(R u38 Z1944 38),Z7594,(R u38 Z1944 38),(R u38 Z1944 38)⟩,(R u127 Z3163 127),Z5055⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z5266 u20 20) u84 84),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1264,(R Z6861 u118 118),Z1264,Z1264⟩,⟨(R u108 Z2497 108),(R Z7822 u40 40),(R u108 Z2497 108),(R u108 Z2497 108)⟩,Z3434⟩,⟨⟨(R (R Z379 u24 24) u40 40),Z5870,(R (R Z379 u24 24) u40 40),(R (R Z379 u24 24) u40 40)⟩,⟨Z1397,(R (R Z7019 u40 40) u70 70),Z1397,Z1397⟩,(R Z2750 u118 118),Z3756⟩,⟨⟨Z612,Z6234,Z612,Z612⟩,⟨(R Z1655 u94 94),Z7229,(R Z1655 u94 94),(R Z1655 u94 94)⟩,Z3013,(R (R Z4770 u20 20) u84 84)⟩,⟨⟨(R u49 (R u1 Z827 1) 49),(R Z6700 u110 110),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨(R (R Z2079 u100 100) u102 102),Z7644,(R (R Z2079 u100 100) u102 102),(R (R Z2079 u100 100) u102 102)⟩,(R (R (R Z3227 u94 94) u110 110) u118 118),Z5104⟩⟩,⟨⟨⟨(R u65 Z127 65),(R (R Z5302 u20 20) u84 84),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u30 Z1295 30),(R Z6891 u70 70),(R u30 Z1295 30),(R u30 Z1295 30)⟩,(R u49 Z2545 49),Z3517⟩,⟨⟨(R u65 Z450 65),(R Z6031 u70 70),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1432,(R Z7049 u110 110),Z1432,Z1432⟩,(R u127 Z2850 127),Z3810⟩,⟨⟨Z689,Z6418,Z689,Z689⟩,⟨Z1791,(R Z7272 u40 40),Z1791,Z1791⟩,Z3075,Z4855⟩,⟨⟨Z917,(R Z6730 u70 70),Z917,Z917⟩,⟨(R (R u106 Z2187 106) u110 110),(R Z7672 u40 40),(R (R u106 Z2187 106) u110 110),(R (R u106 Z2187 106) u110 110)⟩,(R u127 Z3257 127),(R Z5153 u100 100)⟩⟩,⟨⟨⟨(R (R Z192 u84 84) u100 100),Z5510,(R (R Z192 u84 84) u100 100),(R (R Z192 u84 84) u100 100)⟩,⟨Z1318,(R Z6943 u70 70),Z1318,Z1318⟩,(R u49 Z2610 49),Z3581⟩,⟨⟨Z506,(R (R Z6088 u70 70) u110 110),Z506,Z506⟩,⟨Z1492,(R Z7116 u118 118),Z1492,Z1492⟩,Z2912,Z3861⟩,⟨⟨(R u79 Z743 79),Z6546,(R u79 Z743 79),(R u79 Z743 79)⟩,⟨Z1911,(R Z7397 u118 118),Z1911,Z1911⟩,(R u108 Z3113 108),(R (R Z4926 u20 20) u84 84)⟩,⟨⟨(R Z1048 u22 22),(R Z6762 u118 118),(R Z1048 u22 22),(R Z1048 u22 22)⟩,⟨Z2295,Z7747,Z2295,Z2295⟩,(R u127 Z3292 127),(R (R Z5220 u20 20) u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R (R Z5248 u20 20) u84 84) u100 100),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u88 (R u86 Z1223 86) 88),Z6840,(R u88 (R u86 Z1223 86) 88),(R u88 (R u86 Z1223 86) 88)⟩,⟨(R u63 (R u15 Z2420 15) 63),(R Z7796 u118 118),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,Z3357⟩,⟨⟨(R u79 Z331 79),(R Z5716 u100 100),(R u79 Z331 79),(R u79 Z331 79)⟩,⟨Z1369,(R Z7000 u70 70),Z1369,Z1369⟩,(R (R Z2696 u84 84) u100 100),Z3684⟩,⟨⟨(R Z591 u44 44),Z6166,(R Z591 u44 44),(R Z591 u44 44)⟩,⟨(R u63 (R u15 Z1572 15) 63),(R Z7169 u110 110),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,Z2995,Z4733⟩,⟨⟨(R u15 Z768 15),(R Z6651 u40 40),(R u15 Z768 15),(R u15 Z768 15)⟩,⟨Z2004,Z7604,Z2004,Z2004⟩,Z3175,(R (R Z5061 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R (R Z5272 u20 20) u84 84) u100 100),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1282,(R (R Z6867 u40 40) u118 118),Z1282,Z1282⟩,⟨(R u49 Z2524 49),(R (R Z7830 u40 40) u118 118),(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3463⟩,⟨⟨(R u88 Z398 88),(R Z5954 u70 70),(R u88 Z398 88),(R u88 Z398 88)⟩,⟨Z1404,(R Z7024 u70 70),Z1404,Z1404⟩,Z2806,Z3761⟩,⟨⟨(R u15 Z634 15),Z6270,(R u15 Z634 15),(R u15 Z634 15)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z7235,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,(R u63 Z3025 63),(R (R (R Z4774 u20 20) u84 84) u100 100)⟩,⟨⟨(R u113 (R u65 Z853 65) 113),(R Z6710 u118 118),(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨(R Z2104 u42 42),(R Z7650 u118 118),(R Z2104 u42 42),(R Z2104 u42 42)⟩,(R u63 Z3234 63),Z5127⟩⟩,⟨⟨⟨Z139,(R (R Z5307 u20 20) u84 84),Z139,Z139⟩,⟨(R u30 Z1299 30),(R Z6898 u70 70),(R u30 Z1299 30),(R u30 Z1299 30)⟩,(R u49 Z2549 49),Z3525⟩,⟨⟨Z480,(R Z6054 u70 70),Z480,Z480⟩,⟨(R Z1441 u84 84),Z7058,(R Z1441 u84 84),(R Z1441 u84 84)⟩,Z2860,Z3828⟩,⟨⟨(R (R Z718 u70 70) u94 94),(R Z6442 u118 118),(R (R Z718 u70 70) u94 94),(R (R Z718 u70 70) u94 94)⟩,⟨(R Z1814 u100 100),(R Z7277 u40 40),(R Z1814 u100 100),(R Z1814 u100 100)⟩,Z3086,(R Z4863 u100 100)⟩,⟨⟨Z960,Z6739,Z960,Z960⟩,⟨(R u108 Z2217 108),(R (R Z7683 u110 110) u118 118),(R u108 Z2217 108),(R u108 Z2217 108)⟩,(R u127 Z3263 127),Z5186⟩⟩,⟨⟨⟨(R u1 Z207 1),(R Z5532 u100 100),(R u1 Z207 1),(R u1 Z207 1)⟩,⟨Z1328,(R (R Z6969 u70 70) u118 118),Z1328,Z1328⟩,(R u113 Z2624 113),Z3616⟩,⟨⟨(R u15 Z524 15),(R (R Z6096 u70 70) u118 118),(R u15 Z524 15),(R u15 Z524 15)⟩,⟨(R Z1496 u94 94),(R Z7130 u40 40),(R Z1496 u94 94),(R Z1496 u94 94)⟩,(R u49 Z2930 49),Z3868⟩,⟨⟨(R u79 Z748 79),Z6558,(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R Z1920 u102 102),(R Z7451 u118 118),(R Z1920 u102 102),(R Z1920 u102 102)⟩,Z3119,(R (R Z4933 u20 20) u84 84)⟩,⟨⟨(R u86 Z1057 86),Z6784,(R u86 Z1057 86),(R u86 Z1057 86)⟩,⟨Z2339,(R Z7753 u40 40),Z2339,Z2339⟩,(R u127 Z3296 127),(R (R Z5224 u20 20) u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),(R (R Z5256 u20 20) u84 84),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1236,(R Z6846 u118 118),Z1236,Z1236⟩,⟨(R u127 (R u79 Z2446 79) 127),(R Z7812 u110 110),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,Z3395⟩,⟨⟨(R u79 Z343 79),(R Z5764 u100 100),(R u79 Z343 79),(R u79 Z343 79)⟩,⟨Z1381,(R (R Z7009 u40 40) u70 70),Z1381,Z1381⟩,(R u49 Z2706 49),Z3703⟩,⟨⟨(R u108 Z604 108),Z6198,(R u108 Z604 108),(R u108 Z604 108)⟩,⟨(R u127 (R u79 Z1598 79) 127),Z7215,(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,(R u106 Z3003 106),Z4747⟩,⟨⟨(R u79 Z788 79),(R Z6666 u118 118),(R u79 Z788 79),(R u79 Z788 79)⟩,⟨Z2025,(R Z7619 u110 110),Z2025,Z2025⟩,Z3194,(R (R Z5067 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u1 Z91 1),(R (R (R Z5276 u20 20) u84 84) u100 100),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1287,(R Z6880 u110 110),Z1287,Z1287⟩,⟨(R u113 Z2530 113),(R Z7840 u118 118),(R u113 Z2530 113),(R u113 Z2530 113)⟩,Z3489⟩,⟨⟨(R u1 Z414 1),Z5982,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1413,(R (R Z7033 u70 70) u110 110),Z1413,Z1413⟩,(R u63 Z2820 63),Z3765⟩,⟨⟨(R u79 Z648 79),Z6290,(R u79 Z648 79),(R u79 Z648 79)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z7249,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,(R u127 Z3049 127),(R (R Z4781 u20 20) u84 84)⟩,⟨⟨(R (R Z885 u20 20) u22 22),(R Z6719 u70 70),(R (R Z885 u20 20) u22 22),(R (R Z885 u20 20) u22 22)⟩,⟨(R u106 Z2110 106),Z7657,(R u106 Z2110 106),(R u106 Z2110 106)⟩,(R u63 Z3247 63),Z5137⟩⟩,⟨⟨⟨(R Z164 u20 20),(R (R Z5311 u20 20) u84 84),(R Z164 u20 20),(R Z164 u20 20)⟩,⟨Z1303,(R Z6907 u70 70),Z1303,Z1303⟩,(R u113 Z2570 113),Z3553⟩,⟨⟨Z491,(R Z6066 u70 70),Z491,Z491⟩,⟨(R Z1445 u84 84),Z7098,(R Z1445 u84 84),(R Z1445 u84 84)⟩,(R (R Z2884 u24 24) u40 40),Z3832⟩,⟨⟨(R (R (R Z722 u70 70) u94 94) u110 110),Z6462,(R (R (R Z722 u70 70) u94 94) u110 110),(R (R (R Z722 u70 70) u94 94) u110 110)⟩,⟨Z1822,(R Z7290 u118 118),Z1822,Z1822⟩,(R Z3095 u44 44),(R (R Z4904 u20 20) u84 84)⟩,⟨⟨(R Z964 u84 84),Z6747,(R Z964 u84 84),(R Z964 u84 84)⟩,⟨(R u108 (R u106 Z2272 106) 108),(R Z7687 u118 118),(R u108 (R u106 Z2272 106) 108),(R u108 (R u106 Z2272 106) 108)⟩,(R u63 Z3268 63),(R (R Z5209 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u65 Z233 65),Z5587,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R Z1335 u94 94),(R (R Z6975 u40 40) u70 70),(R Z1335 u94 94),(R Z1335 u94 94)⟩,(R u113 Z2635 113),Z3620⟩,⟨⟨(R u79 Z555 79),Z6110,(R u79 Z555 79),(R u79 Z555 79)⟩,⟨(R u30 Z1504 30),Z7136,(R u30 Z1504 30),(R u30 Z1504 30)⟩,(R u113 Z2947 113),Z3881⟩,⟨⟨(R u79 Z752 79),Z6566,(R u79 Z752 79),(R u79 Z752 79)⟩,⟨(R u38 Z1930 38),(R Z7486 u118 118),(R u38 Z1930 38),(R u38 Z1930 38)⟩,(R u63 Z3127 63),Z4988⟩,⟨⟨(R (R (R u86 (R Z1127 u70 70) 86) u94 94) u118 118),Z6809,(R (R (R u86 (R Z1127 u70 70) 86) u94 94) u118 118),(R (R (R u86 (R Z1127 u70 70) 86) u94 94) u118 118)⟩,⟨(R u38 Z2350 38),(R Z7766 u118 118),(R u38 Z2350 38),(R u38 Z2350 38)⟩,(R u127 Z3300 127),(R (R Z5231 u20 20) u84 84)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),(R (R Z5236 u20 20) u84 84),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R Z1154 u24 24),Z6820,(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨Z2358,(R Z7779 u40 40),Z2358,Z2358⟩,Z3323⟩,⟨⟨(R u38 Z262 38),Z5660,(R u38 Z262 38),(R u38 Z262 38)⟩,⟨Z1341,(R Z6981 u70 70),Z1341,Z1341⟩,Z2664,Z3642⟩,⟨⟨Z573,(R Z6142 u40 40),Z573,Z573⟩,⟨(R u30 Z1513 30),(R Z7152 u40 40),(R u30 Z1513 30),(R u30 Z1513 30)⟩,Z2966,(R (R Z4055 u20 20) u84 84)⟩,⟨⟨(R u15 Z761 15),(R Z6622 u118 118),(R u15 Z761 15),(R u15 Z761 15)⟩,⟨(R u38 Z1941 38),Z7577,(R u38 Z1941 38),(R u38 Z1941 38)⟩,(R u127 Z3153 127),(R Z5019 u100 100)⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R Z5263 u20 20) u84 84),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1259,Z6855,Z1259,Z1259⟩,⟨(R Z2477 u44 44),(R (R Z7819 u40 40) u110 110),(R Z2477 u44 44),(R Z2477 u44 44)⟩,Z3418⟩,⟨⟨(R (R Z376 u24 24) u40 40),(R Z5786 u100 100),(R (R Z376 u24 24) u40 40),(R (R Z376 u24 24) u40 40)⟩,⟨Z1393,(R Z7015 u70 70),Z1393,Z1393⟩,(R u113 Z2743 113),Z3722⟩,⟨⟨(R u108 Z609 108),(R Z6226 u118 118),(R u108 Z609 108),(R u108 Z609 108)⟩,⟨(R Z1631 u24 24),Z7224,(R Z1631 u24 24),(R Z1631 u24 24)⟩,Z3009,Z4764⟩,⟨⟨(R u79 Z793 79),(R (R Z6694 u110 110) u118 118),(R u79 Z793 79),(R u79 Z793 79)⟩,⟨Z2065,Z7631,Z2065,Z2065⟩,(R (R Z3224 u110 110) u118 118),(R (R Z5072 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u65 Z117 65),(R (R Z5299 u20 20) u84 84),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1292,(R Z6886 u70 70),Z1292,Z1292⟩,(R u49 Z2542 49),Z3498⟩,⟨⟨(R u65 Z446 65),Z6026,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1426,Z7041,Z1426,Z1426⟩,(R u127 Z2846 127),Z3794⟩,⟨⟨Z671,Z6346,Z671,Z671⟩,⟨Z1770,Z7264,Z1770,Z1770⟩,(R u127 Z3063 127),(R Z4816 u100 100)⟩,⟨⟨(R u86 Z907 86),(R (R Z6727 u70 70) u110 110),(R u86 Z907 86),(R u86 Z907 86)⟩,⟨(R u108 (R u106 Z2176 106) 108),(R (R Z7669 u40 40) u110 110),(R u108 (R u106 Z2176 106) 108),(R u108 (R u106 Z2176 106) 108)⟩,(R u127 Z3253 127),Z5147⟩⟩,⟨⟨⟨(R Z189 u100 100),(R Z5469 u100 100),(R Z189 u100 100),(R Z189 u100 100)⟩,⟨Z1308,(R (R Z6915 u70 70) u118 118),Z1308,Z1308⟩,Z2594,Z3575⟩,⟨⟨Z502,(R Z6079 u70 70),Z502,Z502⟩,⟨(R u30 Z1456 30),Z7106,(R u30 Z1456 30),(R u30 Z1456 30)⟩,(R u88 Z2904 88),Z3854⟩,⟨⟨(R u15 Z735 15),Z6534,(R u15 Z735 15),(R u15 Z735 15)⟩,⟨(R u38 Z1879 38),(R Z7373 u110 110),(R u38 Z1879 38),(R u38 Z1879 38)⟩,(R u108 Z3107 108),(R (R Z4923 u20 20) u84 84)⟩,⟨⟨Z1023,Z6756,Z1023,Z1023⟩,⟨(R u108 (R u106 Z2284 106) 108),(R Z7741 u40 40),(R u108 (R u106 Z2284 106) 108),(R u108 (R u106 Z2284 106) 108)⟩,(R u63 Z3273 63),(R (R Z5217 u20 20) u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z5245 u20 20) u84 84),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u88 (R u86 Z1211 86) 88),(R Z6827 u118 118),(R u88 (R u86 Z1211 86) 88),(R u88 (R u86 Z1211 86) 88)⟩,⟨(R u38 Z2368 38),(R (R Z7792 u110 110) u118 118),(R u38 Z2368 38),(R u38 Z2368 38)⟩,Z3341⟩,⟨⟨(R u15 Z309 15),Z5706,(R u15 Z309 15),(R u15 Z309 15)⟩,⟨Z1351,(R (R Z6997 u70 70) u110 110),Z1351,Z1351⟩,Z2678,Z3651⟩,⟨⟨(R Z588 u44 44),(R Z6156 u110 110),(R Z588 u44 44),(R Z588 u44 44)⟩,⟨Z1553,(R Z7157 u40 40),Z1553,Z1553⟩,(R Z2990 u42 42),(R (R (R Z4215 u20 20) u84 84) u100 100)⟩,⟨⟨(R u15 Z765 15),(R (R Z6638 u40 40) u110 110),(R u15 Z765 15),(R u15 Z765 15)⟩,⟨Z1977,(R Z7595 u118 118),Z1977,Z1977⟩,(R u127 Z3164 127),(R (R Z5058 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R Z5267 u20 20) u84 84),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1265,Z6862,Z1265,Z1265⟩,⟨(R Z2504 u110 110),(R (R Z7827 u40 40) u110 110),(R Z2504 u110 110),(R Z2504 u110 110)⟩,Z3437⟩,⟨⟨(R u88 Z385 88),Z5872,(R u88 Z385 88),(R u88 Z385 88)⟩,⟨Z1398,(R (R (R Z7020 u40 40) u70 70) u118 118),Z1398,Z1398⟩,(R u38 Z2761 38),Z3758⟩,⟨⟨Z618,Z6242,Z618,Z618⟩,⟨(R u49 (R u1 Z1669 1) 49),Z7230,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,Z3018,(R (R Z4771 u20 20) u84 84)⟩,⟨⟨(R u49 (R u1 Z830 1) 49),(R Z6702 u118 118),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨(R (R Z2082 u100 100) u102 102),(R Z7645 u40 40),(R (R Z2082 u100 100) u102 102),(R (R Z2082 u100 100) u102 102)⟩,(R (R (R Z3228 u94 94) u110 110) u118 118),(R Z5105 u100 100)⟩⟩,⟨⟨⟨(R u65 Z128 65),(R (R Z5303 u20 20) u84 84),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1296,(R Z6893 u70 70),Z1296,Z1296⟩,(R u49 Z2546 49),Z3521⟩,⟨⟨(R u65 Z452 65),(R Z6034 u70 70),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1433,Z7050,Z1433,Z1433⟩,(R u127 Z2852 127),Z3813⟩,⟨⟨(R u30 Z690 30),(R Z6422 u40 40),(R u30 Z690 30),(R u30 Z690 30)⟩,⟨Z1809,(R (R Z7274 u40 40) u110 110),Z1809,Z1809⟩,Z3080,Z4858⟩,⟨⟨(R Z940 u20 20),Z6731,(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z2189,(R Z7674 u110 110),Z2189,Z2189⟩,(R u127 Z3259 127),(R Z5155 u100 100)⟩⟩,⟨⟨⟨(R (R Z193 u84 84) u100 100),Z5520,(R (R Z193 u84 84) u100 100),(R (R Z193 u84 84) u100 100)⟩,⟨Z1322,(R Z6961 u70 70),Z1322,Z1322⟩,(R u113 Z2621 113),Z3602⟩,⟨⟨(R u15 Z517 15),(R Z6090 u70 70),(R u15 Z517 15),(R u15 Z517 15)⟩,⟨Z1493,Z7117,Z1493,Z1493⟩,(R u49 Z2920 49),Z3863⟩,⟨⟨(R u79 Z744 79),(R Z6554 u110 110),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨Z1913,(R Z7419 u110 110),Z1913,Z1913⟩,(R u108 Z3114 108),(R (R (R Z4927 u20 20) u84 84) u100 100)⟩,⟨⟨(R u86 Z1051 86),Z6763,(R u86 Z1051 86),(R u86 Z1051 86)⟩,⟨Z2302,(R (R Z7750 u40 40) u110 110),Z2302,Z2302⟩,(R u127 Z3293 127),(R (R Z5221 u20 20) u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R Z5250 u20 20) u84 84),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u88 (R u86 Z1224 86) 88),(R Z6841 u40 40),(R u88 (R u86 Z1224 86) 88),(R u88 (R u86 Z1224 86) 88)⟩,⟨(R u63 (R u15 Z2421 15) 63),(R (R Z7801 u40 40) u118 118),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,Z3359⟩,⟨⟨(R u79 Z335 79),Z5731,(R u79 Z335 79),(R u79 Z335 79)⟩,⟨Z1370,(R (R Z7005 u70 70) u110 110),Z1370,Z1370⟩,(R (R Z2697 u84 84) u100 100),Z3686⟩,⟨⟨(R u108 Z595 108),Z6170,(R u108 Z595 108),(R u108 Z595 108)⟩,⟨(R u63 (R u15 Z1573 15) 63),(R Z7170 u118 118),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,Z2998,(R (R Z4734 u20 20) u84 84)⟩,⟨⟨(R u79 Z785 79),(R Z6658 u110 110),(R u79 Z785 79),(R u79 Z785 79)⟩,⟨Z2006,(R Z7608 u110 110),Z2006,Z2006⟩,Z3177,(R (R Z5062 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R (R Z5273 u20 20) u84 84) u100 100),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1283,(R Z6872 u118 118),Z1283,Z1283⟩,⟨(R u113 Z2525 113),(R Z7831 u40 40),(R u113 Z2525 113),(R u113 Z2525 113)⟩,Z3465⟩,⟨⟨(R u88 Z399 88),Z5958,(R u88 Z399 88),(R u88 Z399 88)⟩,⟨Z1406,(R (R Z7025 u70 70) u118 118),Z1406,Z1406⟩,(R u63 Z2808 63),Z3762⟩,⟨⟨(R u79 Z645 79),(R Z6278 u110 110),(R u79 Z645 79),(R u79 Z645 79)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z7236 u118 118),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,(R u63 Z3031 63),(R (R Z4778 u20 20) u84 84)⟩,⟨⟨(R u113 (R u65 Z856 65) 113),(R Z6711 u118 118),(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨(R Z2105 u42 42),Z7651,(R Z2105 u42 42),(R Z2105 u42 42)⟩,(R u63 Z3237 63),(R Z5128 u100 100)⟩⟩,⟨⟨⟨Z141,(R (R Z5308 u20 20) u84 84),Z141,Z141⟩,⟨(R u30 Z1300 30),(R (R Z6899 u70 70) u118 118),(R u30 Z1300 30),(R u30 Z1300 30)⟩,(R u49 Z2550 49),Z3536⟩,⟨⟨(R Z483 u42 42),(R Z6062 u70 70),(R Z483 u42 42),(R Z483 u42 42)⟩,⟨(R Z1442 u84 84),(R Z7064 u110 110),(R Z1442 u84 84),(R Z1442 u84 84)⟩,(R Z2880 u40 40),Z3829⟩,⟨⟨(R (R Z719 u70 70) u110 110),Z6446,(R (R Z719 u70 70) u110 110),(R (R Z719 u70 70) u110 110)⟩,⟨(R Z1815 u100 100),(R Z7287 u110 110),(R Z1815 u100 100),(R Z1815 u100 100)⟩,(R Z3092 u44 44),(R Z4864 u100 100)⟩,⟨⟨Z961,(R Z6744 u110 110),Z961,Z961⟩,⟨Z2241,(R Z7684 u110 110),Z2241,Z2241⟩,(R u63 Z3265 63),Z5189⟩⟩,⟨⟨⟨(R u1 Z211 1),Z5538,(R u1 Z211 1),(R u1 Z211 1)⟩,⟨Z1329,(R Z6970 u70 70),Z1329,Z1329⟩,(R u113 Z2632 113),Z3617⟩,⟨⟨(R u15 Z531 15),(R Z6098 u70 70),(R u15 Z531 15),(R u15 Z531 15)⟩,⟨(R Z1497 u94 94),(R Z7133 u110 110),(R Z1497 u94 94),(R Z1497 u94 94)⟩,(R u49 Z2932 49),Z3874⟩,⟨⟨(R u79 Z749 79),(R Z6562 u118 118),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨(R Z1922 u102 102),Z7458,(R Z1922 u102 102),(R Z1922 u102 102)⟩,Z3124,(R (R Z4934 u20 20) u84 84)⟩,⟨⟨(R u86 Z1058 86),Z6790,(R u86 Z1058 86),(R u86 Z1058 86)⟩,⟨Z2341,(R Z7763 u110 110),Z2341,Z2341⟩,(R u127 Z3297 127),(R (R (R Z5225 u20 20) u84 84) u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),(R (R Z5257 u20 20) u84 84),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1247,Z6847,Z1247,Z1247⟩,⟨(R u127 (R u79 Z2447 79) 127),(R (R Z7813 u110 110) u118 118),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,Z3397⟩,⟨⟨(R u79 Z344 79),(R Z5779 u100 100),(R u79 Z344 79),(R u79 Z344 79)⟩,⟨Z1388,(R Z7010 u70 70),Z1388,Z1388⟩,(R u49 Z2707 49),Z3704⟩,⟨⟨Z605,(R Z6218 u110 110),Z605,Z605⟩,⟨(R u127 (R u79 Z1599 79) 127),Z7217,(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,Z3004,(R (R Z4751 u20 20) u84 84)⟩,⟨⟨(R u79 Z789 79),(R Z6667 u118 118),(R u79 Z789 79),(R u79 Z789 79)⟩,⟨Z2027,(R Z7627 u110 110),Z2027,Z2027⟩,(R u30 Z3195 30),(R (R Z5068 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u1 Z92 1),(R (R Z5287 u20 20) u84 84),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1288,(R Z6881 u118 118),Z1288,Z1288⟩,⟨(R u113 Z2531 113),(R Z7842 u118 118),(R u113 Z2531 113),(R u113 Z2531 113)⟩,Z3491⟩,⟨⟨(R u1 Z415 1),Z5990,(R u1 Z415 1),(R u1 Z415 1)⟩,⟨(R Z1418 u20 20),(R (R Z7034 u70 70) u118 118),(R Z1418 u20 20),(R Z1418 u20 20)⟩,(R u63 Z2826 63),Z3767⟩,⟨⟨(R u79 Z656 79),Z6291,(R u79 Z656 79),(R u79 Z656 79)⟩,⟨Z1712,Z7254,Z1712,Z1712⟩,(R u127 Z3050 127),(R (R Z4782 u20 20) u84 84)⟩,⟨⟨(R (R Z886 u20 20) u22 22),(R Z6721 u70 70),(R (R Z886 u20 20) u22 22),(R (R Z886 u20 20) u22 22)⟩,⟨(R u106 Z2113 106),Z7659,(R u106 Z2113 106),(R u106 Z2113 106)⟩,(R u127 Z3248 127),(R Z5138 u100 100)⟩⟩,⟨⟨⟨(R Z165 u20 20),(R (R Z5312 u20 20) u84 84),(R Z165 u20 20),(R Z165 u20 20)⟩,⟨Z1304,(R Z6909 u70 70),Z1304,Z1304⟩,(R u113 Z2571 113),Z3557⟩,⟨⟨Z497,(R Z6070 u70 70),Z497,Z497⟩,⟨(R Z1446 u84 84),(R Z7100 u40 40),(R Z1446 u84 84),(R Z1446 u84 84)⟩,(R (R Z2885 u24 24) u40 40),Z3842⟩,⟨⟨(R (R (R Z723 u70 70) u94 94) u110 110),Z6470,(R (R (R Z723 u70 70) u94 94) u110 110),(R (R (R Z723 u70 70) u94 94) u110 110)⟩,⟨Z1828,Z7291,Z1828,Z1828⟩,(R Z3096 u44 44),Z4909⟩,⟨⟨(R Z965 u84 84),Z6751,(R Z965 u84 84),(R Z965 u84 84)⟩,⟨(R u108 Z2275 108),(R Z7734 u40 40),(R u108 Z2275 108),(R u108 Z2275 108)⟩,(R u63 Z3269 63),(R (R Z5210 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u65 Z237 65),Z5651,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R Z1336 u94 94),(R Z6976 u70 70),(R Z1336 u94 94),(R Z1336 u94 94)⟩,(R u113 Z2636 113),Z3632⟩,⟨⟨(R u79 Z556 79),Z6118,(R u79 Z556 79),(R u79 Z556 79)⟩,⟨(R u30 Z1506 30),Z7142,(R u30 Z1506 30),(R u30 Z1506 30)⟩,(R u113 Z2953 113),Z3883⟩,⟨⟨(R u79 Z754 79),Z6567,(R u79 Z754 79),(R u79 Z754 79)⟩,⟨(R u38 Z1931 38),Z7568,(R u38 Z1931 38),(R u38 Z1931 38)⟩,(R u63 Z3128 63),Z4991⟩,⟨⟨Z1129,(R Z6814 u110 110),Z1129,Z1129⟩,⟨Z2351,Z7767,Z2351,Z2351⟩,Z3316,(R (R Z5232 u20 20) u84 84)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),(R (R (R Z5237 u20 20) u84 84) u100 100),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u88 Z1156 88),(R Z6822 u40 40),(R u88 Z1156 88),(R u88 Z1156 88)⟩,⟨(R u38 Z2362 38),(R (R Z7780 u40 40) u118 118),(R u38 Z2362 38),(R u38 Z2362 38)⟩,Z3324⟩,⟨⟨(R u15 Z302 15),(R Z5668 u100 100),(R u15 Z302 15),(R u15 Z302 15)⟩,⟨Z1343,(R Z6992 u70 70),Z1343,Z1343⟩,(R Z2669 u20 20),Z3644⟩,⟨⟨Z576,Z6146,Z576,Z576⟩,⟨(R u30 Z1516 30),(R (R Z7154 u40 40) u110 110),(R u30 Z1516 30),(R u30 Z1516 30)⟩,Z2978,(R (R Z4197 u20 20) u84 84)⟩,⟨⟨(R u15 Z762 15),(R Z6624 u118 118),(R u15 Z762 15),(R u15 Z762 15)⟩,⟨(R u38 Z1942 38),Z7588,(R u38 Z1942 38),(R u38 Z1942 38)⟩,(R u127 Z3154 127),Z5044⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z5264 u20 20) u84 84),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1260,(R Z6859 u110 110),Z1260,Z1260⟩,⟨(R Z2478 u40 40),(R Z7820 u40 40),(R Z2478 u40 40),(R Z2478 u40 40)⟩,Z3420⟩,⟨⟨(R (R Z377 u24 24) u40 40),(R Z5788 u100 100),(R (R Z377 u24 24) u40 40),(R (R Z377 u24 24) u40 40)⟩,⟨Z1394,(R (R Z7016 u40 40) u70 70),Z1394,Z1394⟩,(R u113 Z2744 113),Z3733⟩,⟨⟨(R u108 Z610 108),(R Z6227 u118 118),(R u108 Z610 108),(R u108 Z610 108)⟩,⟨(R u88 Z1649 88),Z7226,(R u88 Z1649 88),(R u88 Z1649 88)⟩,(R u106 Z3010 106),Z4767⟩,⟨⟨(R u79 Z794 79),(R (R Z6695 u110 110) u118 118),(R u79 Z794 79),(R u79 Z794 79)⟩,⟨(R (R Z2077 u100 100) u102 102),(R Z7632 u118 118),(R (R Z2077 u100 100) u102 102),(R (R Z2077 u100 100) u102 102)⟩,(R (R Z3225 u94 94) u118 118),Z5088⟩⟩,⟨⟨⟨(R u65 Z118 65),(R (R Z5300 u20 20) u84 84),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u30 Z1293 30),(R Z6888 u70 70),(R u30 Z1293 30),(R u30 Z1293 30)⟩,(R u49 Z2543 49),Z3501⟩,⟨⟨(R u65 Z447 65),Z6027,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1427,Z7044,Z1427,Z1427⟩,(R u127 Z2847 127),Z3799⟩,⟨⟨(R u30 Z681 30),Z6410,(R u30 Z681 30),(R u30 Z681 30)⟩,⟨Z1788,(R Z7268 u110 110),Z1788,Z1788⟩,Z3071,Z4825⟩,⟨⟨(R u86 Z908 86),(R Z6728 u70 70),(R u86 Z908 86),(R u86 Z908 86)⟩,⟨(R u108 (R u106 Z2177 106) 108),(R Z7670 u40 40),(R u108 (R u106 Z2177 106) 108),(R u108 (R u106 Z2177 106) 108)⟩,(R u127 Z3254 127),(R Z5151 u100 100)⟩⟩,⟨⟨⟨(R (R Z190 u84 84) u100 100),(R Z5471 u100 100),(R (R Z190 u84 84) u100 100),(R (R Z190 u84 84) u100 100)⟩,⟨Z1316,(R (R Z6928 u70 70) u110 110),Z1316,Z1316⟩,(R u49 Z2597 49),Z3578⟩,⟨⟨(R u106 Z503 106),(R (R Z6086 u70 70) u110 110),(R u106 Z503 106),(R u106 Z503 106)⟩,⟨Z1490,(R Z7111 u40 40),Z1490,Z1490⟩,(R u88 Z2905 88),Z3858⟩,⟨⟨(R u15 Z741 15),Z6538,(R u15 Z741 15),(R u15 Z741 15)⟩,⟨(R u38 Z1880 38),(R (R Z7379 u40 40) u110 110),(R u38 Z1880 38),(R u38 Z1880 38)⟩,(R u108 Z3109 108),(R (R Z4924 u20 20) u84 84)⟩,⟨⟨Z1037,(R Z6757 u40 40),Z1037,Z1037⟩,⟨(R u108 Z2287 108),(R Z7744 u110 110),(R u108 Z2287 108),(R u108 Z2287 108)⟩,(R u63 Z3274 63),(R (R Z5218 u20 20) u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R Z5246 u20 20) u84 84),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u88 (R u86 Z1212 86) 88),Z6828,(R u88 (R u86 Z1212 86) 88),(R u88 (R u86 Z1212 86) 88)⟩,⟨(R u63 (R u15 Z2411 15) 63),(R Z7794 u118 118),(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,Z3351⟩,⟨⟨(R u15 Z320 15),(R Z5713 u100 100),(R u15 Z320 15),(R u15 Z320 15)⟩,⟨Z1364,(R Z6998 u70 70),Z1364,Z1364⟩,Z2684,Z3680⟩,⟨⟨(R Z589 u44 44),(R Z6162 u118 118),(R Z589 u44 44),(R Z589 u44 44)⟩,⟨(R u63 (R u15 Z1563 15) 63),(R Z7167 u110 110),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,(R Z2991 u42 42),(R (R Z4245 u20 20) u84 84)⟩,⟨⟨(R u15 Z766 15),(R (R Z6646 u40 40) u118 118),(R u15 Z766 15),(R u15 Z766 15)⟩,⟨(R Z2001 u40 40),(R Z7601 u110 110),(R Z2001 u40 40),(R Z2001 u40 40)⟩,(R u127 Z3165 127),(R (R Z5059 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R (R Z5269 u20 20) u84 84) u100 100),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1267,(R (R Z6865 u40 40) u110 110),Z1267,Z1267⟩,⟨(R u49 Z2511 49),(R (R (R Z7828 u40 40) u110 110) u118 118),(R u49 Z2511 49),(R u49 Z2511 49)⟩,Z3452⟩,⟨⟨(R u88 Z389 88),(R Z5879 u70 70),(R u88 Z389 88),(R u88 Z389 88)⟩,⟨Z1400,(R (R Z7021 u40 40) u70 70),Z1400,Z1400⟩,(R u38 Z2767 38),Z3759⟩,⟨⟨(R u15 Z622 15),Z6246,(R u15 Z622 15),(R u15 Z622 15)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z7231 u40 40),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,(R u63 Z3023 63),(R (R Z4772 u20 20) u84 84)⟩,⟨⟨(R u49 (R u1 Z831 1) 49),Z6706,(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨Z2083,(R Z7648 u110 110),Z2083,Z2083⟩,(R (R (R Z3229 u94 94) u110 110) u118 118),Z5111⟩⟩,⟨⟨⟨(R u65 Z129 65),(R (R Z5304 u20 20) u84 84),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1297,(R (R Z6894 u40 40) u70 70),Z1297,Z1297⟩,(R u49 Z2547 49),Z3522⟩,⟨⟨Z459,(R Z6035 u70 70),Z459,Z459⟩,⟨Z1436,(R Z7051 u118 118),Z1436,Z1436⟩,Z2855,Z3823⟩,⟨⟨(R u30 Z691 30),Z6426,(R u30 Z691 30),(R u30 Z691 30)⟩,⟨(R Z1812 u100 100),(R Z7275 u40 40),(R Z1812 u100 100),(R Z1812 u100 100)⟩,Z3082,(R Z4860 u100 100)⟩,⟨⟨(R Z941 u20 20),Z6735,(R Z941 u20 20),(R Z941 u20 20)⟩,⟨(R Z2212 u44 44),(R Z7676 u118 118),(R Z2212 u44 44),(R Z2212 u44 44)⟩,(R u127 Z3260 127),(R Z5156 u100 100)⟩⟩,⟨⟨⟨(R u1 Z200 1),(R Z5522 u100 100),(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1323,(R (R Z6967 u70 70) u110 110),Z1323,Z1323⟩,(R u113 Z2622 113),Z3613⟩,⟨⟨(R u15 Z518 15),(R (R Z6094 u70 70) u118 118),(R u15 Z518 15),(R u15 Z518 15)⟩,⟨(R Z1494 u94 94),Z7128,(R Z1494 u94 94),(R Z1494 u94 94)⟩,(R u49 Z2921 49),Z3864⟩,⟨⟨(R u79 Z745 79),(R Z6555 u110 110),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨(R Z1918 u102 102),Z7444,(R Z1918 u102 102),(R Z1918 u102 102)⟩,(R u108 Z3116 108),(R (R Z4931 u20 20) u84 84)⟩,⟨⟨(R u86 Z1052 86),Z6776,(R u86 Z1052 86),(R u86 Z1052 86)⟩,⟨Z2318,(R Z7751 u40 40),Z2318,Z2318⟩,(R u127 Z3294 127),(R (R Z5222 u20 20) u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z34 65),(R (R Z5254 u20 20) u84 84),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u88 (R Z1233 u84 84) 88),(R Z6844 u110 110),(R u88 (R Z1233 u84 84) 88),(R u88 (R Z1233 u84 84) 88)⟩,⟨(R u127 (R u79 Z2437 79) 127),(R Z7804 u110 110),(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,Z3392⟩,⟨⟨(R u79 Z340 79),Z5749,(R u79 Z340 79),(R u79 Z340 79)⟩,⟨Z1371,(R Z7006 u70 70),Z1371,Z1371⟩,(R (R Z2698 u84 84) u100 100),Z3688⟩,⟨⟨(R u108 Z600 108),Z6182,(R u108 Z600 108),(R u108 Z600 108)⟩,⟨(R u127 (R u79 Z1589 79) 127),Z7171,(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,(R u106 Z3001 106),Z4740⟩,⟨⟨(R u79 Z786 79),(R Z6659 u110 110),(R u79 Z786 79),(R u79 Z786 79)⟩,⟨Z2007,(R (R Z7614 u40 40) u110 110),Z2007,Z2007⟩,(R u30 Z3184 30),(R (R (R Z5063 u20 20) u84 84) u100 100)⟩⟩,⟨⟨⟨(R Z87 u70 70),(R (R (R Z5274 u20 20) u84 84) u100 100),(R Z87 u70 70),(R Z87 u70 70)⟩,⟨Z1285,(R Z6878 u110 110),Z1285,Z1285⟩,⟨(R u113 Z2526 113),(R (R Z7832 u40 40) u118 118),(R u113 Z2526 113),(R u113 Z2526 113)⟩,Z3467⟩,⟨⟨(R Z401 u70 70),Z5966,(R Z401 u70 70),(R Z401 u70 70)⟩,⟨Z1407,(R (R Z7031 u70 70) u110 110),Z1407,Z1407⟩,(R u63 Z2814 63),Z3763⟩,⟨⟨(R u79 Z646 79),Z6282,(R u79 Z646 79),(R u79 Z646 79)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z7237,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,(R u63 Z3037 63),(R (R Z4779 u20 20) u84 84)⟩,⟨⟨(R u113 (R u65 Z857 65) 113),(R Z6713 u70 70),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨(R Z2107 u42 42),(R Z7653 u40 40),(R Z2107 u42 42),(R Z2107 u42 42)⟩,(R u63 Z3238 63),Z5134⟩⟩,⟨⟨⟨Z159,(R (R Z5309 u20 20) u84 84),Z159,Z159⟩,⟨(R u30 Z1301 30),(R Z6900 u70 70),(R u30 Z1301 30),(R u30 Z1301 30)⟩,(R u49 Z2551 49),Z3542⟩,⟨⟨(R Z484 u42 42),(R Z6063 u70 70),(R Z484 u42 42),(R Z484 u42 42)⟩,⟨Z1443,(R Z7080 u118 118),Z1443,Z1443⟩,(R (R Z2882 u24 24) u40 40),Z3830⟩,⟨⟨(R (R Z720 u94 94) u110 110),Z6454,(R (R Z720 u94 94) u110 110),(R (R Z720 u94 94) u110 110)⟩,⟨Z1817,(R (R Z7288 u110 110) u118 118),Z1817,Z1817⟩,Z3093,(R Z4866 u100 100)⟩,⟨⟨Z962,Z6745,Z962,Z962⟩,⟨(R u108 (R u106 Z2269 106) 108),(R Z7685 u118 118),(R u108 (R u106 Z2269 106) 108),(R u108 (R u106 Z2269 106) 108)⟩,(R u63 Z3266 63),Z5191⟩⟩,⟨⟨⟨(R u1 Z213 1),(R Z5550 u100 100),(R u1 Z213 1),(R u1 Z213 1)⟩,⟨Z1330,(R Z6972 u70 70),Z1330,Z1330⟩,(R u113 Z2633 113),Z3618⟩,⟨⟨(R u79 Z544 79),(R Z6099 u70 70),(R u79 Z544 79),(R u79 Z544 79)⟩,⟨(R u30 Z1501 30),Z7134,(R u30 Z1501 30),(R u30 Z1501 30)⟩,(R u113 Z2940 113),Z3875⟩,⟨⟨(R u79 Z750 79),(R Z6563 u118 118),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨Z1923,(R (R Z7470 u40 40) u110 110),Z1923,Z1923⟩,(R u63 Z3125 63),(R (R Z4935 u20 20) u84 84)⟩,⟨⟨Z1075,Z6806,Z1075,Z1075⟩,⟨(R Z2344 u110 110),(R (R Z7764 u110 110) u118 118),(R Z2344 u110 110),(R Z2344 u110 110)⟩,(R u127 Z3298 127),(R (R Z5229 u20 20) u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),(R (R (R Z5258 u20 20) u84 84) u100 100),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1248,(R Z6849 u40 40),Z1248,Z1248⟩,⟨Z2454,(R Z7814 u110 110),Z2454,Z2454⟩,Z3399⟩,⟨⟨(R u79 Z346 79),(R Z5782 u100 100),(R u79 Z346 79),(R u79 Z346 79)⟩,⟨Z1389,(R (R Z7012 u70 70) u110 110),Z1389,Z1389⟩,(R u49 Z2719 49),Z3706⟩,⟨⟨(R u108 Z606 108),(R Z6219 u110 110),(R u108 Z606 108),(R u108 Z606 108)⟩,⟨Z1606,Z7218,Z1606,Z1606⟩,Z3006,Z4754⟩,⟨⟨(R u79 Z790 79),Z6670,(R u79 Z790 79),(R u79 Z790 79)⟩,⟨Z2028,(R (R Z7628 u110 110) u118 118),Z2028,Z2028⟩,(R u30 Z3196 30),(R (R Z5069 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u1 Z104 1),(R (R Z5288 u20 20) u84 84),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R u30 Z1289 30),Z6882,(R u30 Z1289 30),(R u30 Z1289 30)⟩,⟨(R u113 Z2534 113),(R (R Z7849 u110 110) u118 118),(R u113 Z2534 113),(R u113 Z2534 113)⟩,Z3493⟩,⟨⟨(R u1 Z420 1),Z5994,(R u1 Z420 1),(R u1 Z420 1)⟩,⟨Z1421,(R Z7035 u70 70),Z1421,Z1421⟩,(R u127 Z2834 127),Z3769⟩,⟨⟨(R u79 Z658 79),Z6298,(R u79 Z658 79),(R u79 Z658 79)⟩,⟨(R Z1736 u42 42),(R Z7255 u118 118),(R Z1736 u42 42),(R Z1736 u42 42)⟩,(R u127 Z3051 127),(R (R Z4783 u20 20) u84 84)⟩,⟨⟨(R (R Z887 u20 20) u22 22),(R Z6722 u70 70),(R (R Z887 u20 20) u22 22),(R (R Z887 u20 20) u22 22)⟩,⟨Z2135,(R Z7663 u110 110),Z2135,Z2135⟩,(R u127 Z3249 127),Z5140⟩⟩,⟨⟨⟨Z172,Z5420,Z172,Z172⟩,⟨(R u30 Z1305 30),(R (R Z6910 u40 40) u70 70),(R u30 Z1305 30),(R u30 Z1305 30)⟩,(R u113 Z2575 113),Z3559⟩,⟨⟨(R u106 Z498 106),(R Z6072 u70 70),(R u106 Z498 106),(R u106 Z498 106)⟩,⟨Z1447,(R Z7103 u110 110),Z1447,Z1447⟩,(R u88 Z2892 88),Z3847⟩,⟨⟨(R u15 Z727 15),Z6482,(R u15 Z727 15),(R u15 Z727 15)⟩,⟨Z1834,(R Z7292 u118 118),Z1834,Z1834⟩,(R Z3097 u44 44),Z4910⟩,⟨⟨(R Z966 u84 84),Z6752,(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R u108 Z2278 108),(R Z7737 u110 110),(R u108 Z2278 108),(R u108 Z2278 108)⟩,(R u63 Z3270 63),(R (R Z5211 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u65 Z238 65),(R Z5653 u100 100),(R u65 Z238 65),(R u65 Z238 65)⟩,⟨(R Z1337 u94 94),(R (R Z6978 u70 70) u110 110),(R Z1337 u94 94),(R Z1337 u94 94)⟩,Z2645,Z3637⟩,⟨⟨(R u79 Z557 79),Z6130,(R u79 Z557 79),(R u79 Z557 79)⟩,⟨(R u30 Z1507 30),Z7144,(R u30 Z1507 30),(R u30 Z1507 30)⟩,(R u113 Z2956 113),Z3885⟩,⟨⟨(R u79 Z757 79),(R Z6594 u118 118),(R u79 Z757 79),(R u79 Z757 79)⟩,⟨(R u38 Z1932 38),Z7569,(R u38 Z1932 38),(R u38 Z1932 38)⟩,(R u63 Z3140 63),Z5008⟩,⟨⟨Z1141,Z6815,Z1141,Z1141⟩,⟨Z2352,(R Z7768 u118 118),Z2352,Z2352⟩,Z3317,(R (R Z5233 u20 20) u84 84)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p19555 ok19555)
