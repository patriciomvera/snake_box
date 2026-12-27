import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H1_R1_H3_R1_H1_R1_H3_R1_H4_R1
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
private def s38329 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3391803) (lf 909817290051633188) (lf 57349)) (node (lf 162731479318564) (lf 1008908580776525840) (lf 9003074065242245660740) (lf 162731479318564)) (node (lf 129206375243915) (lf 1080976073238118458) (lf 129206375243915) (lf 129206375243915)) (node (lf 68727060930667) (lf 1004413779926663224) (lf 68727060930667) (lf 68727060930667))) (node (node (lf 11476787339) (lf 3178845) (lf 9002893904764476096550) (lf 11476787339)) (node (lf 102816619585683) (lf 112163608395800) (lf 102816619585683) (lf 102816619585683)) (node (lf 1089990970752647314) (lf 123159665279062) (lf 1089990970752647314) (lf 1089990970752647314)) (node (lf 16443662547) (lf 108858631249990) (lf 16443662547) (lf 16443662547))) (node (node (lf 1946361875) (lf 15033983000) (lf 990889780730888242) (lf 1946361875)) (node (lf 4362543129) (lf 900805693018800156) (lf 4362543129) (lf 4362543129)) (node (lf 121510733373595) (lf 1004418175020449804) (lf 121510733373595) (lf 121510733373595)) (node (lf 9298289549712696230074) (lf 1099000919389798492) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 221207) (lf 123158390112320) (lf 909834881834975292) (lf 221207)) (node (lf 1613893) (lf 9297996781644673400884) (lf 1613893) (lf 1613893)) (node (lf 1876131) (lf 1004410480183771174) (lf 1876131) (lf 1876131)) (node (lf 3187075) (lf 972854492306014220) (lf 3187075) (lf 3187075)))) (node (node (node (lf 1335431) (lf 3227973) (lf 990882084955062308) (lf 1335431)) (node (lf 1400973) (lf 1008926172962832400) (lf 1062964968028782672) (lf 1400973)) (node (lf 130305886822541) (lf 981896881838440512) (lf 130305886822541) (lf 130305886822541)) (node (lf 16175177933) (lf 111057050353724) (lf 16175177933) (lf 16175177933))) (node (node (lf 112709673787525) (lf 3195245) (lf 8707836071577133973542) (lf 112709673787525)) (node (lf 7852171315) (lf 15033073688) (lf 7852171315) (lf 7852171315)) (node (lf 5973385285) (lf 8855419053356566134862) (lf 5973385285) (lf 5973385285)) (node (lf 16980549875) (lf 122609103339594) (lf 16980549875) (lf 16980549875))) (node (node (lf 5838659591) (lf 123156242333724) (lf 9003074055346641010738) (lf 5838659591)) (node (lf 138001260044443) (lf 123155771981852) (lf 138001260044443) (lf 138001260044443)) (node (lf 1567320846287716436) (lf 1004393987374891044) (lf 1567320846287716436) (lf 1567320846287716436)) (node (lf 141304224719085) (lf 6272640659568023879692) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 1564823) (lf 15034056899) (lf 115454224498748) (lf 1564823)) (node (lf 56630687948871) (lf 123158993993780) (lf 56630687948871) (lf 56630687948871)) (node (lf 7047258149) (lf 1062972118746890278) (lf 7047258149) (lf 7047258149)) (node (lf 3490065) (lf 765702100633337892) (lf 3490065) (lf 3490065)))) (node (node (node (lf 1613957) (lf 3359055) (lf 7231925408891845099558) (lf 1613957)) (node (lf 11745452199) (lf 123156979630104) (lf 1098993765584797778) (lf 11745452199)) (node (lf 1071978770998051014) (lf 927853686846767176) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 16175194343) (lf 134155384815676) (lf 16175194343) (lf 16175194343))) (node (node (lf 5301985295) (lf 3342709) (lf 8117396148228301717546) (lf 5301985295)) (node (lf 1098979476296319140) (lf 7379508363183486566428) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 119311441649815) (lf 1135030266030424154) (lf 119311441649815) (lf 119311441649815)) (node (lf 16577880247) (lf 134148203995216) (lf 16577880247) (lf 16577880247))) (node (node (lf 6107144219) (lf 1135002774548742190) (lf 882806689014251576) (lf 6107144219)) (node (lf 11658630518499585720348) (lf 7084387489496965791790) (lf 11658630518499585720348) (lf 11658630518499585720348)) (node (lf 1135030266232520860) (lf 909832139095752740) (lf 1135030266232520860) (lf 1135030266232520860)) (node (lf 909407) (lf 9002812825677532119052) (lf 909407) (lf 909407))) (node (node (lf 15101075617) (lf 123159933378650) (lf 1062970465587003452) (lf 15101075617)) (node (lf 8486430125394151096454) (lf 918836590779252790) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 7986815079) (lf 93465468461098) (lf 7986815079) (lf 7986815079)) (node (lf 3359007) (lf 7231952429390097743908) (lf 3359007) (lf 3359007)))) (node (node (node (lf 9664774276) (lf 3408215) (lf 882796790993616934) (lf 9664774276)) (node (lf 131954281660560) (lf 100061195714584) (lf 131954281660560) (lf 131954281660560)) (node (lf 63227623530515) (lf 8043744296414825070664) (lf 63227623530515) (lf 63227623530515)) (node (lf 13577312605488510992464) (lf 122608700686404) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 1225023081257508876) (lf 837759150552727568) (lf 8707773023381373927466) (lf 1225023081257508876)) (node (lf 100617327796375) (lf 918836589034422300) (lf 100617327796375) (lf 100617327796375)) (node (lf 123709622509769) (lf 1004400582834143244) (lf 123709622509769) (lf 123709622509769)) (node (lf 140753864687800) (lf 990910671653404760) (lf 140753864687800) (lf 140753864687800))) (node (node (lf 1946378253) (lf 1135007172595253302) (lf 990893079265935416) (lf 1946378253)) (node (lf 11806492703664705601592) (lf 123156979941422) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 9445746397716005191840) (lf 122606553202724) (lf 9445746397716005191840) (lf 9445746397716005191840)) (node (lf 9445859000902036996286) (lf 7748515293456293724172) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 1368103) (lf 79170474541072) (lf 107759119499332) (lf 1368103)) (node (lf 14564270279) (lf 1080963973643927606) (lf 14564270279) (lf 14564270279)) (node (lf 7315742795) (lf 972875382422962226) (lf 7315742795) (lf 7315742795)) (node (lf 3359023) (lf 90166933291044) (lf 3359023) (lf 3359023))))) (node (node (node (node (lf 90119) (lf 3244349) (lf 990882084149657636) (lf 90119)) (node (lf 10994520702000933650442) (lf 1008916277358034960) (lf 1098987168514834502) (lf 10994520702000933650442)) (node (lf 8043708269824413548682) (lf 1080966172667183162) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 1639378441600868458) (lf 972882535221231672) (lf 1639378441600868458) (lf 1639378441600868458))) (node (node (lf 7453250302387237781643) (lf 3342685) (lf 909818391173873702) (lf 7453250302387237781643)) (node (lf 8929043885775664726162) (lf 1135017065582231576) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 64327403610195) (lf 1135026966556016730) (lf 64327403610195) (lf 64327403610195)) (node (lf 16846315731) (lf 1098987168514957382) (lf 16846315731) (lf 16846315731))) (node (node (lf 5704491033) (lf 837759151358033948) (lf 882803388868755506) (lf 5704491033)) (node (lf 12953526453) (lf 927853683893977116) (lf 12953526453) (lf 12953526453)) (node (lf 138003407855771) (lf 990868890211549196) (lf 138003407855771) (lf 138003407855771)) (node (lf 70926889492541) (lf 134153237332072) (lf 70926889492541) (lf 70926889492541))) (node (node (lf 778255) (lf 109964249694280) (lf 990899676335603772) (lf 778255)) (node (lf 11953940565910645915652) (lf 1008911881727377460) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 1892515) (lf 1004413778718703654) (lf 1892515) (lf 1892515)) (node (lf 3285391) (lf 9003074034455920082956) (lf 3285391) (lf 3285391)))) (node (node (node (lf 1335443) (lf 3162439) (lf 9003074047650059616292) (lf 1335443)) (node (lf 15906201741) (lf 819740897712504856) (lf 1062968266563715152) (lf 15906201741)) (node (lf 1062962225558880396) (lf 927847081992372288) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 16980484301) (lf 115455096930364) (lf 16980484301) (lf 16980484301))) (node (node (lf 10537246853) (lf 3342701) (lf 9003001991155533185062) (lf 10537246853)) (node (lf 64325255864357) (lf 123159932780568) (lf 64325255864357) (lf 64325255864357)) (node (lf 7852499029) (lf 123159664312404) (lf 7852499029) (lf 7852499029)) (node (lf 16980549813) (lf 1099000918181838922) (lf 16980549813) (lf 16980549813))) (node (node (lf 12282159239) (lf 810743601377476654) (lf 101160438956088) (lf 12282159239)) (node (lf 1126004372998013082) (lf 1008923974744850460) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 123709890977997) (lf 1004400584444756004) (lf 123709890977997) (lf 123709890977997)) (node (lf 9445872513900345131228) (lf 7231871351402665394188) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 1318945) (lf 1080977167783411747) (lf 129749620490300) (lf 1318945)) (node (lf 98531217785703672605851654) (lf 1008919578308886580) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 7852564549) (lf 1004403883382341674) (lf 7852564549) (lf 7852564549)) (node (lf 3293461) (lf 7748398213060121411620) (lf 3293461) (lf 3293461)))) (node (node (node (lf 4765048839) (lf 3178833) (lf 9002812839971183280166) (lf 4765048839)) (node (lf 16040452263) (lf 112162266054680) (lf 1098997064119681112) (lf 16040452263)) (node (lf 8781650092016033906830) (lf 123158994157640) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 16040943791) (lf 909834883244310596) (lf 16040943791) (lf 16040943791))) (node (node (lf 11745222795) (lf 3219847) (lf 909820588183748650) (lf 11745222795)) (node (lf 1499191) (lf 7896017197248293535772) (lf 1499191) (lf 1499191)) (node (lf 135804116066455) (lf 107764958093380) (lf 135804116066455) (lf 135804116066455)) (node (lf 16577896665) (lf 1004421478253002834) (lf 16577896665) (lf 16577896665))) (node (node (lf 6107389979) (lf 107214463991860) (lf 891813886658396216) (lf 6107389979)) (node (lf 532543) (lf 918839888777314350) (lf 532543) (lf 532543)) (node (lf 1826911) (lf 90166329475108) (lf 1826911) (lf 1826911)) (node (lf 2105583) (lf 828739302619283468) (lf 2105583) (lf 2105583))) (node (node (lf 319523) (lf 131956429316208) (lf 1099008059235991612) (lf 319523)) (node (lf 44535120453701) (lf 864791189650931766) (lf 44535120453701) (lf 44535120453701)) (node (lf 16040911047) (lf 1004403883919212594) (lf 16040911047) (lf 16040911047)) (node (lf 3195173) (lf 7748461263454904713252) (lf 3195173) (lf 3195173)))) (node (node (node (lf 13422952582) (lf 3539287) (lf 990883183661121574) (lf 13422952582)) (node (lf 63225878454323) (lf 112162668757016) (lf 63225878454323) (lf 63225878454323)) (node (lf 63228026183699) (lf 1080987069293920328) (lf 63228026183699) (lf 63228026183699)) (node (lf 16175194349) (lf 1098986074036666436) (lf 16175194349) (lf 16175194349))) (node (node (lf 1204243) (lf 123158389719056) (lf 1098971775352045610) (lf 1204243)) (node (lf 9076653869361651826838) (lf 9297996768450533867548) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 123159866687688) (lf 122604942229516) (lf 123159866687688) (lf 123159866687688)) (node (lf 8389615675) (lf 122610042863704) (lf 8389615675) (lf 8389615675))) (node (node (lf 51131384569869) (lf 981886984287633466) (lf 7969939296925250109496) (lf 51131384569869)) (node (lf 12953526433) (lf 1135030263077634094) (lf 12953526433) (lf 12953526433)) (node (lf 876645) (lf 1098983323445657636) (lf 876645) (lf 876645)) (node (lf 8657969217) (lf 891789697402585100) (lf 8657969217) (lf 8657969217))) (node (node (lf 100617059360903) (lf 1080943082922508304) (lf 8117513256112264724548) (lf 100617059360903)) (node (lf 58829979639883) (lf 1135030263614505014) (lf 58829979639883) (lf 58829979639883)) (node (lf 7181262891) (lf 122607492726834) (lf 7181262891) (lf 7181262891)) (node (lf 3522863) (lf 7453367401470543560740) (lf 3522863) (lf 3522863))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3408193) (lf 7969939285930133831716) (lf 77978150488493595035746308)) (node (lf 12550791339) (lf 1080976070419546128) (lf 972888576092667978) (lf 12550791339)) (node (lf 121509793849541) (lf 9298239979323086733370) (lf 121509793849541) (lf 121509793849541)) (node (lf 16175177963) (lf 1062954527768805432) (lf 16175177963) (lf 16175177963))) (node (node (lf 9887580933094851559428) (lf 3260771) (lf 91266445082662) (lf 9887580933094851559428)) (node (lf 33538930286643) (lf 119860458373144) (lf 33538930286643) (lf 33538930286643)) (node (lf 6241820755) (lf 963883575726997582) (lf 6241820755) (lf 6241820755)) (node (lf 2007157) (lf 945866978798223434) (lf 2007157) (lf 2007157))) (node (node (lf 10182981046451145162756) (lf 900809546141335580) (lf 9002893911361545863218) (lf 10182981046451145162756)) (node (lf 67624059232307) (lf 123158993797148) (lf 67624059232307) (lf 67624059232307)) (node (lf 9224371956933029675162) (lf 122604942589964) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 68726792364093) (lf 1099008066416705644) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 1319055) (lf 1135017068199903304) (lf 108857020432444) (lf 1319055)) (node (lf 125907840311429) (lf 900818887158333492) (lf 125907840311429) (lf 125907840311429)) (node (lf 1990851) (lf 1004418176765280294) (lf 1990851) (lf 1990851)) (node (lf 3178765) (lf 7231871364596804927524) (lf 3178765) (lf 3178765)))) (node (node (node (lf 106501) (lf 3293511) (lf 7231889380094826070054) (lf 106501)) (node (lf 129753781928076) (lf 112160655245336) (lf 134148204068944) (lf 129753781928076)) (node (lf 1695823) (lf 123158187900992) (lf 1695823) (lf 1695823)) (node (lf 7584211047) (lf 122610311200828) (lf 7584211047) (lf 7584211047))) (node (node (lf 1171471) (lf 3457393) (lf 6789203553321033809962) (lf 1171471)) (node (lf 7852236853) (lf 6862972507520915324956) (lf 7852236853) (lf 7852236853)) (node (lf 65426781003799) (lf 131956428636244) (lf 65426781003799) (lf 65426781003799)) (node (lf 2023543) (lf 118753631862864) (lf 2023543) (lf 2023543))) (node (node (lf 3825410071) (lf 112161864310830) (lf 1062950674377441336) (lf 3825410071)) (node (lf 68723839311931) (lf 9298239962830412316700) (lf 68723839311931) (lf 68723839311931)) (node (lf 121510733389981) (lf 105014366797860) (lf 121510733389981) (lf 121510733389981)) (node (lf 1139548161054703836) (lf 8117315066942334484492) (lf 1139548161054703836) (lf 1139548161054703836))) (node (node (lf 2214797329) (lf 15033073699) (lf 115455700910140) (lf 2214797329)) (node (lf 113812943986823) (lf 123157382594612) (lf 113812943986823) (lf 113812943986823)) (node (lf 15906676933) (lf 1004410480452206634) (lf 15906676933) (lf 15906676933)) (node (lf 3473689) (lf 801730897652367396) (lf 3473689) (lf 3473689)))) (node (node (node (lf 1630343) (lf 3293521) (lf 7453313359374526644262) (lf 1630343)) (node (lf 8781505959233624260750) (lf 981883680853491736) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 62127843385361) (lf 7896134315027861192776) (lf 62127843385361) (lf 62127843385361)) (node (lf 8855513644349823500462) (lf 945863686705791044) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 13892968591) (lf 3539325) (lf 1062942977796046890) (lf 13892968591)) (node (lf 93694038668630720082395158) (lf 9297969746852769595420) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 9076798002144061472918) (lf 12818645087) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 17248985273) (lf 115455701016658) (lf 17248985273) (lf 17248985273))) (node (node (lf 14698127515) (lf 123157383241780) (lf 909828285167910968) (lf 14698127515)) (node (lf 1581247) (lf 918844286823890990) (lf 1581247) (lf 1581247)) (node (lf 1843423) (lf 1004418176631062564) (lf 1843423) (lf 1843423)) (node (lf 2056431) (lf 9002839847275296391180) (lf 2056431) (lf 2056431))) (node (node (lf 1368227) (lf 702640708586242064) (lf 9002902928456405270596) (lf 1368227)) (node (lf 57729796874311) (lf 918844287360761910) (lf 57729796874311) (lf 57729796874311)) (node (lf 15503777959) (lf 882803389875388466) (lf 15503777959) (lf 15503777959)) (node (lf 3326245) (lf 8707691955289546227748) (lf 3326245) (lf 3326245)))) (node (node (node (lf 1812045835) (lf 3277145) (lf 7305793449980110340134) (lf 1812045835)) (node (lf 92487031319406406334308386) (lf 900825483422728216) (lf 92487031319406406334308386) (lf 92487031319406406334308386)) (node (lf 102158438020455122562727954) (lf 123159128408142) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 8255348851) (lf 1004413780866187334) (lf 8255348851) (lf 8255348851))) (node (node (lf 3422773267) (lf 105564055535640) (lf 7231952437086679138354) (lf 3422773267)) (node (lf 3825655861) (lf 864776895999770652) (lf 3825655861) (lf 3825655861)) (node (lf 104575551798932480008470554) (lf 891789698409218060) (lf 104575551798932480008470554) (lf 104575551798932480008470554)) (node (lf 16980599019) (lf 1098997069152944216) (lf 16980599019) (lf 16980599019))) (node (node (lf 87971467575436) (lf 900825489529700416) (lf 9002956965054864048184) (lf 87971467575436)) (node (lf 565315) (lf 819754093865517108) (lf 565315) (lf 565315)) (node (lf 843843) (lf 860285396503117862) (lf 843843) (lf 843843)) (node (lf 17249050817) (lf 972854491232206860) (lf 17249050817) (lf 17249050817))) (node (node (lf 1035927981531652258) (lf 918820095554453520) (lf 8117540277710028996676) (lf 1035927981531652258)) (node (lf 12175328513094792527882) (lf 1008911882130030650) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 15906726059) (lf 105015708975160) (lf 15906726059) (lf 15906726059)) (node (lf 3309875) (lf 8117450188125295378468) (lf 3309875) (lf 3309875))))) (node (node (node (node (lf 1335429) (lf 3522881) (lf 8117540260117842952228) (lf 1335429)) (node (lf 15772115115) (lf 123154966675472) (lf 8117540281008563880010) (lf 15772115115)) (node (lf 121509793849485) (lf 9298059838636526469184) (lf 121509793849485) (lf 121509793849485)) (node (lf 132507057823949) (lf 107758515421244) (lf 132507057823949) (lf 132507057823949))) (node (node (lf 1206980094371930116) (lf 3228009) (lf 945847188192903206) (lf 1206980094371930116)) (node (lf 4094074931) (lf 113255335444504) (lf 4094074931) (lf 4094074931)) (node (lf 51133264076869) (lf 1008923978100293710) (lf 51133264076869) (lf 51133264076869)) (node (lf 13724936101522781667380) (lf 1004421477716131914) (lf 13724936101522781667380) (lf 13724936101522781667380))) (node (node (lf 10182981059645553180676) (lf 112163273539612) (lf 1098976173398556722) (lf 10182981059645553180676)) (node (lf 94905178124557991190806554) (lf 7896134290838605381660) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 68725718605909) (lf 1098983321835044876) (lf 68725718605909) (lf 68725718605909)) (node (lf 114852675792889672121417788) (lf 7231862344203410636812) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 1269903) (lf 13690896451) (lf 1062958370958917692) (lf 1269903)) (node (lf 1026930679425286276) (lf 9298059832039456702516) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 1876069) (lf 1004423674323501094) (lf 1876069) (lf 1876069)) (node (lf 3326221) (lf 8117315080136474017828) (lf 3326221) (lf 3326221)))) (node (node (node (lf 565253) (lf 3244363) (lf 8707628905994274553894) (lf 565253)) (node (lf 11142112669538808283150) (lf 1080949679992307736) (lf 8707836095766389784658) (lf 11142112669538808283150)) (node (lf 100949364644899552838074382) (lf 1008926176184057920) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 7449960495) (lf 129755190755388) (lf 7449960495) (lf 7449960495))) (node (node (lf 5301739535) (lf 3195253) (lf 7305739408983605051434) (lf 5301739535)) (node (lf 134702591025331) (lf 9297942725255005323292) (lf 134702591025331) (lf 134702591025331)) (node (lf 119311441748167) (lf 8855419057754612645974) (lf 119311441748167) (lf 119311441748167)) (node (lf 2023655) (lf 12818645072) (lf 2023655) (lf 2023655))) (node (node (lf 5973155865) (lf 981880387217866798) (lf 882806687403638840) (lf 5973155865)) (node (lf 35738221977629) (lf 9297969756748374245422) (lf 35738221977629) (lf 35738221977629)) (node (lf 139103322218653) (lf 1004410480049553444) (lf 139103322218653) (lf 139103322218653)) (node (lf 1056863) (lf 765688907835981836) (lf 1056863) (lf 1056863))) (node (node (lf 12953329821) (lf 131952334995540) (lf 118754235842620) (lf 12953329821)) (node (lf 118211393151111) (lf 1008926175378751540) (lf 118211393151111) (lf 118211393151111)) (node (lf 15369543845) (lf 972882534281707562) (lf 15369543845) (lf 15369543845)) (node (lf 3391773) (lf 7969795170742057713700) (lf 3391773) (lf 3391773)))) (node (node (node (lf 13355901063) (lf 3277139) (lf 8117396146029278461990) (lf 13355901063)) (node (lf 12953444497) (lf 837769590141796376) (lf 12953444497) (lf 12953444497)) (node (lf 1513271052884099088) (lf 981894675970031688) (lf 1513271052884099088) (lf 1513271052884099088)) (node (lf 62129856913489) (lf 1004421477313478724) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 1224996691971784716) (lf 3539327) (lf 9002893906963499352106) (lf 1224996691971784716)) (node (lf 101717107957911) (lf 819740899725983772) (lf 101717107957911) (lf 101717107957911)) (node (lf 48934106603545) (lf 1004392886252634124) (lf 48934106603545) (lf 48934106603545)) (node (lf 140753999134904) (lf 1098993770618060882) (lf 140753999134904) (lf 140753999134904))) (node (node (lf 14698111115) (lf 864791194952532022) (lf 8707773031077955321912) (lf 14698111115)) (node (lf 1581121) (lf 123158993944622) (lf 1581121) (lf 1581121)) (node (lf 141302345474265) (lf 990882084351082532) (lf 141302345474265) (lf 141302345474265)) (node (lf 2023647) (lf 76972793757708) (lf 2023647) (lf 2023647))) (node (node (lf 10773348927598900822020) (lf 864770297587499024) (lf 9002920942854914785348) (lf 10773348927598900822020)) (node (lf 57730333745221) (lf 123158994010166) (lf 57730333745221) (lf 57730333745221)) (node (lf 7584161893) (lf 97862910869554) (lf 7584161893) (lf 7584161893)) (node (lf 3162411) (lf 909817289648865316) (lf 3162411) (lf 3162411)))) (node (node (node (lf 9597722763) (lf 3440987) (lf 7969876236634862157862) (lf 9597722763)) (node (lf 100617462112403) (lf 963875879145439256) (lf 100617462112403) (lf 100617462112403)) (node (lf 133605092909203) (lf 15034056788) (lf 133605092909203) (lf 133605092909203)) (node (lf 8255332403) (lf 972886377539240006) (lf 8255332403) (lf 8255332403))) (node (node (lf 12013756563) (lf 13086916632) (lf 9002839868166017318962) (lf 12013756563)) (node (lf 3825655833) (lf 8855301932278463594524) (lf 3825655833) (lf 3825655833)) (node (lf 121510733439179) (lf 76972189941772) (lf 121510733439179) (lf 121510733439179)) (node (lf 16846315707) (lf 122610311299164) (lf 16846315707) (lf 16846315707))) (node (node (lf 120956816408716) (lf 105564055699520) (lf 1062950674377801784) (lf 120956816408716)) (node (lf 1614019) (lf 7379535397975390371892) (lf 1614019) (lf 1614019)) (node (lf 1892581) (lf 105014501015590) (lf 1892581) (lf 1892581)) (node (lf 17248952545) (lf 1098955282677628940) (lf 17248952545) (lf 17248952545))) (node (node (lf 3825524773) (lf 918833289694183440) (lf 990899677141106756) (lf 3825524773)) (node (lf 129206509478091) (lf 1008916280176607290) (lf 129206509478091) (lf 129206509478091)) (node (lf 16846250155) (lf 1004410481391730744) (lf 16846250155) (lf 16846250155)) (node (lf 3424567) (lf 891802891542118436) (lf 3424567) (lf 3424567)))))) (node (node (node (node (node (lf 90117) (lf 3440955) (lf 7969903257133114802212) (lf 90117)) (node (lf 162734700691494) (lf 864770298930003984) (lf 972886377069412422) (lf 162734700691494)) (node (lf 129207314800843) (lf 1135019268766662714) (lf 129207314800843) (lf 129207314800843)) (node (lf 68727060930661) (lf 105015709139000) (lf 68727060930661) (lf 68727060930661))) (node (node (lf 11476885643) (lf 3244381) (lf 891803992664358950) (lf 11476885643)) (node (lf 133603213631667) (lf 109956800512024) (lf 133603213631667) (lf 133603213631667)) (node (lf 8929206034056095482002) (lf 1080981572004216918) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 16443662515) (lf 122608834904134) (lf 16443662515) (lf 16443662515))) (node (node (lf 3557007379) (lf 783715955829489692) (lf 97863514685490) (lf 3557007379)) (node (lf 106115288719541) (lf 8043681221830785957916) (lf 106115288719541) (lf 106115288719541)) (node (lf 138003542139035) (lf 972882532268441612) (lf 138003542139035) (lf 138003542139035)) (node (lf 2072701) (lf 129755190755432) (lf 2072701) (lf 2072701))) (node (node (lf 221199) (lf 1080969474624847936) (lf 107757508788284) (lf 221199)) (node (lf 11953868501719538221060) (lf 7379562419573154644020) (lf 11953868501719538221060) (lf 11953868501719538221060)) (node (lf 1925351) (lf 891817740720455718) (lf 1925351) (lf 1925351)) (node (lf 3219847) (lf 8707836057283482812428) (lf 3219847) (lf 3219847)))) (node (node (node (lf 1597575) (lf 3260741) (lf 9003001990056021557284) (lf 1597575)) (node (lf 1941675) (lf 1080987065535823888) (lf 1098993765584617552) (lf 1941675)) (node (lf 130306960629901) (lf 123158994092096) (lf 130306960629901) (lf 130306960629901)) (node (lf 139104127590605) (lf 122609103093820) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 10537279629) (lf 3244397) (lf 9002983976757023670310) (lf 10537279629)) (node (lf 33538930286629) (lf 131948912214040) (lf 33538930286629) (lf 33538930286629)) (node (lf 7852466261) (lf 1080987069696573518) (lf 7852466261) (lf 7852466261)) (node (lf 16443662517) (lf 1062960569982378058) (lf 16443662517) (lf 16443662517))) (node (node (lf 5838921751) (lf 123158389817372) (lf 882806686598266936) (lf 5838921751)) (node (lf 855786745484361882) (lf 1080949679992766492) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 1567303803656110108) (lf 860280998322323492) (lf 1567303803656110108) (lf 1567303803656110108)) (node (lf 141304224719069) (lf 6567788564747913576460) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 1826967) (lf 131955086876784) (lf 118753162035260) (lf 1826967)) (node (lf 47834057990151) (lf 1080976072835465268) (lf 47834057990151) (lf 47834057990151)) (node (lf 7852630117) (lf 1098983323579875366) (lf 7852630117) (lf 7852630117)) (node (lf 3522833) (lf 7231889378995314442276) (lf 3522833) (lf 3522833)))) (node (node (node (lf 13221601413) (lf 3457359) (lf 7453286337776762372134) (lf 13221601413)) (node (lf 11745452175) (lf 819754091852234776) (lf 990910672257384536) (lf 11745452175)) (node (lf 999912930287337614) (lf 112163608494152) (lf 999912930287337614) (lf 999912930287337614)) (node (lf 16175194319) (lf 891820484734795844) (lf 16175194319) (lf 16175194319))) (node (node (lf 9731956875) (lf 3252619) (lf 828755796904312874) (lf 9731956875)) (node (lf 134152768102578) (lf 918833290499489820) (lf 134152768102578) (lf 134152768102578)) (node (lf 135804116164807) (lf 1135039062526099568) (lf 135804116164807) (lf 135804116164807)) (node (lf 16577781975) (lf 134155384815696) (lf 16577781975) (lf 16577781975))) (node (node (lf 3959644179) (lf 878304193998700596) (lf 8707746009480191049784) (lf 3959644179)) (node (lf 11658900734477227950108) (lf 837765193840148526) (lf 11658900734477227950108) (lf 11658900734477227950108)) (node (lf 9298167940976811278492) (lf 909817291058266148) (lf 9298167940976811278492) (lf 9298167940976811278492)) (node (lf 115457138689183988937637950) (lf 7231952416195958210572) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 1008911880453062800) (lf 123159933640794) (lf 1098999263142838332) (lf 1008911880453062800)) (node (lf 8486466154191170060422) (lf 1008908583326662710) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 7047274567) (lf 1098983323848310826) (lf 7047274567) (lf 7047274567)) (node (lf 3490079) (lf 7305739405685070168100) (lf 3490079) (lf 3490079)))) (node (node (node (lf 109960827551876) (lf 3424599) (lf 909818389160493094) (lf 109960827551876)) (node (lf 1466419) (lf 123157516566552) (lf 1466419) (lf 1466419)) (node (lf 63228026216531) (lf 1008923977697640520) (lf 63228026216531) (lf 63228026216531)) (node (lf 13577380161132323242064) (lf 1062957277017636932) (lf 13577380161132323242064) (lf 13577380161132323242064))) (node (node (lf 1187983) (lf 864780748316999696) (lf 945849385739747370) (lf 1187983)) (node (lf 7010591510958326464662) (lf 837755298235498524) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 15101272279) (lf 860288693293219852) (lf 15101272279) (lf 15101272279)) (node (lf 2056315) (lf 1004423677678944344) (lf 2056315) (lf 2056315))) (node (node (lf 4093878285) (lf 864793393975787578) (lf 101162049732664) (lf 4093878285)) (node (lf 96718788228421268288241696) (lf 1080959575597416494) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 1153045214564941984) (lf 1062954526426628132) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 2105473) (lf 7969876222341210996748) (lf 2105473) (lf 2105473))) (node (node (lf 3691372583) (lf 963849490866044944) (lf 1062957271447371844) (lf 3691372583)) (node (lf 14564270277) (lf 1008923976489680950) (lf 14564270277) (lf 14564270277)) (node (lf 7315742763) (lf 1004423675128807474) (lf 7315742763) (lf 7315742763)) (node (lf 3440943) (lf 1062939679261163556) (lf 3440943) (lf 3440943))))) (node (node (node (node (lf 155655) (lf 3277117) (lf 90166933454884) (lf 155655)) (node (lf 10994736881380318601250) (lf 927853683088670736) (lf 8117540278809540624454) (lf 10994736881380318601250)) (node (lf 8634004080183119200394) (lf 1135009369000935482) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 1639378441399517284) (lf 1004421476508172344) (lf 1639378441399517284) (lf 1639378441399517284))) (node (node (lf 1155085) (lf 3318163) (lf 8707773021182350671910) (lf 1155085)) (node (lf 8929061900174174208146) (lf 113263388508184) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 5973385299) (lf 131956429389936) (lf 5973385299) (lf 5973385299)) (node (lf 16846315699) (lf 1099000917913403462) (lf 16846315699) (lf 16846315699))) (node (node (lf 5704687641) (lf 864780749122306076) (lf 7748515314347014651954) (lf 5704687641)) (node (lf 105565532897460) (lf 112160655704092) (lf 105565532897460) (lf 105565532897460)) (node (lf 138003407790235) (lf 1004423672578670604) (lf 138003407790235) (lf 138003407790235)) (node (lf 68727329366109) (lf 134148204068959) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 86441664369572614215221262) (lf 963880284506996808) (lf 107759119401020) (lf 86441664369572614215221262)) (node (lf 125907840344261) (lf 9298023803242437673012) (lf 125907840344261) (lf 125907840344261)) (node (lf 1990891) (lf 105014501179430) (lf 1990891) (lf 1990891)) (node (lf 3293443) (lf 6272640672762163413028) (lf 3293443) (lf 3293443)))) (node (node (node (lf 1597587) (lf 3211591) (lf 6567806593440074252326) (lf 1597587)) (node (lf 1351821) (lf 837755296490422296) (lf 1098997064119550032) (lf 1351821)) (node (lf 1062970472097464460) (lf 1008919579114192960) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 9298240007368016167116) (lf 122609640030268) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 13758472325) (lf 3285391) (lf 1062940778773151782) (lf 13758472325)) (node (lf 7852204085) (lf 131956428636184) (lf 7852204085) (lf 7852204085)) (node (lf 7852433477) (lf 1080981565829988436) (lf 7852433477) (lf 7852433477)) (node (lf 16443547829) (lf 115455096930384) (lf 16443547829) (lf 16443547829))) (node (node (lf 14429642887) (lf 819750800632234030) (lf 972878680487854136) (lf 14429642887)) (node (lf 9224227823600260169882) (lf 1008926173768138780) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 139103322218715) (lf 828752495617966116) (lf 139103322218715) (lf 139103322218715)) (node (lf 1153060609606975724) (lf 7453232280287582666764) (lf 1153060609606975724) (lf 1153060609606975724))) (node (node (lf 2214830105) (lf 1135020366734786638) (lf 134148203872316) (lf 2214830105)) (node (lf 98531217821732469624815622) (lf 9298086853637220974644) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 7852564517) (lf 122606955495466) (lf 7852564517) (lf 7852564517)) (node (lf 3326229) (lf 7969759141945038684196) (lf 3326229) (lf 3326229)))) (node (node (node (lf 1171591) (lf 3211601) (lf 828753594928267302) (lf 1171591)) (node (lf 16040452239) (lf 927840484519739416) (lf 9003074076237361938520) (lf 16040452239)) (node (lf 62127843434569) (lf 1080976074177642568) (lf 62127843434569) (lf 62127843434569)) (node (lf 16040911055) (lf 1004413780731969604) (lf 16040911055) (lf 16040911055))) (node (node (lf 13892706443) (lf 3375485) (lf 972870983906459690) (lf 13892706443)) (node (lf 31339772796967) (lf 8043591149838238384156) (lf 31339772796967) (lf 31339772796967)) (node (lf 9076798002144061571270) (lf 122608834625599) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 16577896633) (lf 990907373118521426) (lf 16577896633) (lf 16577896633))) (node (node (lf 10537361555) (lf 963877534721294388) (lf 8117459206319666413624) (lf 10537361555)) (node (lf 516155) (lf 864786791604420654) (lf 516155) (lf 516155)) (node (lf 778331) (lf 122606553006116) (lf 778331) (lf 778331)) (node (lf 2105567) (lf 7969822179145682452492) (lf 2105567) (lf 2105567))) (node (node (lf 352291) (lf 138553498820732) (lf 891820483728162884) (lf 352291)) (node (lf 48933166964805) (lf 1008911881861595190) (lf 48933166964805) (lf 48933166964805)) (node (lf 16040911015) (lf 97860763222066) (lf 16040911015) (lf 16040911015)) (node (lf 3227941) (lf 7969822192339821985828) (lf 3227941) (lf 3227941)))) (node (node (node (lf 13422952580) (lf 3178841) (lf 91266444918822) (lf 13422952580)) (node (lf 63225878470707) (lf 102260219002904) (lf 63225878470707) (lf 63225878470707)) (node (lf 102158438020456222141603906) (lf 1135030264822464584) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 17248952557) (lf 1098986069003329604) (lf 17248952557) (lf 17248952557))) (node (node (lf 417811) (lf 1134996725959720976) (lf 8117540263416377835562) (lf 417811)) (node (lf 9076653868811560468630) (lf 7379562406379015110684) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1794139) (lf 882810539720867852) (lf 1794139) (lf 1794139)) (node (lf 8255332411) (lf 1062968272133914712) (lf 8255332411) (lf 8255332411))) (node (node (lf 85837127663781805736280076) (lf 123157785894970) (lf 8117513249515194957880) (lf 85837127663781805736280076)) (node (lf 17248559289) (lf 6863008549512073887796) (lf 17248559289) (lf 17248559289)) (node (lf 942181) (lf 1099000915631702052) (lf 942181) (lf 942181)) (node (lf 2105597) (lf 891789699013197836) (lf 2105597) (lf 2105597))) (node (node (lf 127005875364007) (lf 1134986279256260624) (lf 945863680867319876) (lf 127005875364007)) (node (lf 50033081278475) (lf 7379562422871689527354) (lf 50033081278475) (lf 50033081278475)) (node (lf 16040960235) (lf 1062972119552196658) (lf 16040960235) (lf 16040960235)) (node (lf 3162419) (lf 882795692287361060) (lf 3162419) (lf 3162419))))) (node (node (node (node (lf 1106053) (lf 3440961) (lf 8117513238520078680100) (lf 1106053)) (node (lf 11745452171) (lf 7896134284241535614992) (lf 990902974870585418) (lf 11745452171)) (node (lf 130305886871749) (lf 918844288031850560) (lf 130305886871749) (lf 130305886871749)) (node (lf 139104127639757) (lf 1062972119954849848) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 1206973497100812292) (lf 3309923) (lf 1062940778772955174) (lf 1206973497100812292)) (node (lf 31339638579237) (lf 15034056728) (lf 31339638579237) (lf 31339638579237)) (node (lf 64327135158341) (lf 981897974504915022) (lf 64327135158341) (lf 64327135158341)) (node (lf 68727329169461) (lf 1004418179181199434) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 10182981059645553180690) (lf 112160655302684) (lf 9002902918560800620594) (lf 10182981059645553180690)) (node (lf 94905178124558541550665770) (lf 1080976071224852508) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 9224371956933029609626) (lf 1062954524816015372) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 114852675792889672658419804) (lf 6125057699778824273932) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 1564833) (lf 113263389466702) (lf 972886377069330492) (lf 1564833)) (node (lf 1026932878649893058) (lf 7896107282434980642868) (lf 1026932878649893058) (lf 1026932878649893058)) (node (lf 1990819) (lf 972882534013272102) (lf 1990819) (lf 1990819)) (node (lf 3244301) (lf 7453232293481722200100) (lf 3244301) (lf 3244301)))) (node (node (node (lf 2483134469) (lf 3342663) (lf 7453250308979743342630) (lf 2483134469)) (node (lf 1433647) (lf 927827290380009496) (lf 1099008059235991632) (lf 1433647)) (node (lf 44535523139655) (lf 1080969471202066496) (lf 44535523139655) (lf 44535523139655)) (node (lf 7584211023) (lf 12818645052) (lf 7584211023) (lf 7584211023))) (node (node (lf 1140973579) (lf 3482023) (lf 9002812842170206535722) (lf 1140973579)) (node (lf 7852171301) (lf 7084333436405832597532) (lf 7852171301) (lf 7852171301)) (node (lf 103366625961301253300994070) (lf 138553498501204) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 7986798679) (lf 122610042732624) (lf 7986798679) (lf 7986798679))) (node (node (lf 5972893719) (lf 95663149137955) (lf 1098979471933276216) (lf 5972893719)) (node (lf 33539064504349) (lf 6862999539014284247086) (lf 33539064504349) (lf 33539064504349)) (node (lf 139103053766813) (lf 122606552842276) (lf 139103053766813) (lf 139103053766813)) (node (lf 1153060609204256988) (lf 747674510937079820) (lf 1153060609204256988) (lf 1153060609204256988))) (node (node (lf 4362346521) (lf 15033720916) (lf 1062964968028782652) (lf 4362346521)) (node (lf 127008023060679) (lf 1080962874132299828) (lf 127008023060679) (lf 127008023060679)) (node (lf 15906676901) (lf 1004411579963850794) (lf 15906676901) (lf 15906676901)) (node (lf 3490073) (lf 7231925407792333471780) (lf 3490073) (lf 3490073)))) (node (node (node (lf 11208351879) (lf 3162451) (lf 828753596270444582) (lf 11208351879)) (node (lf 1581231) (lf 123157382332440) (lf 1581231) (lf 1581231)) (node (lf 1513271052884099144) (lf 1008919579651063880) (lf 1513271052884099144) (lf 1513271052884099144)) (node (lf 1974385) (lf 945863680263340100) (lf 1974385) (lf 1974385))) (node (node (lf 7600842263877932630150) (lf 3359103) (lf 882798990822244394) (lf 7600842263877932630150)) (node (lf 93696104730989123407855638) (lf 6863008536317934354460) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 9076798001593970114710) (lf 134153237332063) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 16443449529) (lf 122609640210514) (lf 16443449529) (lf 16443449529))) (node (node (lf 12550627475) (lf 123157382455348) (lf 7969903268128231079992) (lf 12550627475)) (node (lf 1564859) (lf 900815588623450158) (lf 1564859) (lf 1564859)) (node (lf 1827035) (lf 972882533879054372) (lf 1827035) (lf 1827035)) (node (lf 2056415) (lf 76971183144972) (lf 2056415) (lf 2056415))) (node (node (lf 1400995) (lf 783705503086870544) (lf 909834882237677636) (lf 1400995)) (node (lf 57730333745223) (lf 900819986669961270) (lf 57730333745223) (lf 57730333745223)) (node (lf 1108016365720617126) (lf 1004410480989077554) (lf 1108016365720617126) (lf 1108016365720617126)) (node (lf 3375401) (lf 9002839860469435924516) (lf 3375401) (lf 3375401)))) (node (node (node (lf 2885787659) (lf 3293529) (lf 7453367402570055188518) (lf 2885787659)) (node (lf 92487031301390908245950482) (lf 112163071459352) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 102158438020456222074355730) (lf 1080977173957705806) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 7852679251) (lf 108858027147334) (lf 7852679251) (lf 7852679251))) (node (node (lf 5570453523) (lf 107215269134360) (lf 828760193340211250) (lf 5570453523)) (node (lf 31339772813337) (lf 7896071240443822080028) (lf 31339772813337) (lf 31339772813337)) (node (lf 104576584825608357357961242) (lf 1004411577950584844) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 16980599003) (lf 1098997064119607384) (lf 16980599003) (lf 16980599003))) (node (node (lf 990879889489084556) (lf 112163072270400) (lf 972878681561825336) (lf 990879889489084556)) (node (lf 581699) (lf 1008906384169156660) (lf 581699) (lf 581699)) (node (lf 843811) (lf 1004400584578973734) (lf 843811) (lf 843811)) (node (lf 2105585) (lf 990868890010124300) (lf 2105585) (lf 2105585))) (node (node (lf 1035923583015338118) (lf 702640712344371216) (lf 972885278631592004) (lf 1035923583015338118)) (node (lf 12175328519691862294538) (lf 8855301948771138011194) (lf 12175328519691862294538) (lf 12175328519691862294538)) (node (lf 16040943819) (lf 122607895019576) (lf 16040943819) (lf 16040943819)) (node (lf 3326259) (lf 882795693897973796) (lf 3326259) (lf 3326259))))) (node (node (node (node (lf 1597573) (lf 3547567) (lf 972867686445547556) (lf 1597573)) (node (lf 15771984011) (lf 1080943082922999824) (lf 9002983996548232970314) (lf 15771984011)) (node (lf 130305886871693) (lf 927853686309896256) (lf 130305886871693) (lf 130305886871693)) (node (lf 16175177957) (lf 122608700391484) (lf 16175177957) (lf 16175177957))) (node (node (lf 112709673787531) (lf 3309929) (lf 9002956955159259398182) (lf 112709673787531)) (node (lf 64325524299827) (lf 963883575726948376) (lf 64325524299827) (lf 64325524299827)) (node (lf 64327672078421) (lf 8855401038958056620110) (lf 64327672078421) (lf 64327672078421)) (node (lf 13724904574675183108148) (lf 990902975072010314) (lf 13724904574675183108148) (lf 13724904574675183108148))) (node (node (lf 1237015) (lf 927831143905607708) (lf 9002956961756329164850) (lf 1237015)) (node (lf 102816351084699) (lf 8043708243428550230044) (lf 102816351084699) (lf 102816351084699)) (node (lf 51133398294557) (lf 1098955282677751820) (lf 51133398294557) (lf 51133398294557)) (node (lf 139105067245805) (lf 738667310071709708) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 1564827) (lf 13691805780) (lf 111056043720764) (lf 1564827)) (node (lf 1026932878448541828) (lf 112162266316852) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 7315726437) (lf 105014501376038) (lf 7315726437) (lf 7315726437)) (node (lf 3375377) (lf 8707610890496253411364) (lf 3375377) (lf 3375377)))) (node (node (node (lf 4630814725) (lf 3260747) (lf 9002776811174164250662) (lf 4630814725)) (node (lf 11142328850567594852390) (lf 1134992876326060056) (lf 9002984000946279481426) (lf 11142328850567594852390)) (node (lf 131405532717255) (lf 1080987068757049408) (lf 131405532717255) (lf 131405532717255)) (node (lf 7449927759) (lf 129757338239036) (lf 7449927759) (lf 7449927759))) (node (node (lf 3154239499) (lf 3228021) (lf 7453313361573549899818) (lf 3154239499)) (node (lf 134702322573477) (lf 6715425576528734748700) (lf 134702322573477) (lf 134702322573477)) (node (lf 135804250415315) (lf 1080987070233444438) (lf 135804250415315) (lf 135804250415315)) (node (lf 2023639) (lf 6980100176) (lf 2023639) (lf 2023639))) (node (node (lf 10330573028833030774806) (lf 123156980588590) (lf 7748515317645549535288) (lf 10330573028833030774806)) (node (lf 68723839311925) (lf 6863008546213539004462) (lf 68723839311925) (lf 68723839311925)) (node (lf 139103053652125) (lf 891817740586237988) (lf 139103053652125) (lf 139103053652125)) (node (lf 1007727) (lf 801717703512834060) (lf 1007727) (lf 1007727))) (node (node (lf 15100813469) (lf 123159664943190) (lf 1062968266563715132) (lf 15100813469)) (node (lf 127008023044231) (lf 1080987067951743028) (lf 127008023044231) (lf 127008023044231)) (node (lf 1099008066820014244) (lf 972870984376451114) (lf 1099008066820014244) (lf 1099008066820014244)) (node (lf 3473693) (lf 801730900605157412) (lf 3473693) (lf 3473693)))) (node (node (node (lf 13356032135) (lf 3293523) (lf 828753597881057318) (lf 13356032135)) (node (lf 1581201) (lf 864791188308672536) (lf 1581201) (lf 1581201)) (node (lf 1513271052884049936) (lf 123158724771912) (lf 1513271052884049936) (lf 1513271052884049936)) (node (lf 62129722695761) (lf 990899676537126980) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 1225023080250851340) (lf 79167186206736) (lf 7453376411968333201450) (lf 1225023080250851340)) (node (lf 135802102669491) (lf 9297978754052024352796) (lf 135802102669491) (lf 135802102669491)) (node (lf 48934106505241) (lf 860278797688422412) (lf 48934106505241) (lf 48934106505241)) (node (lf 1153056760913395896) (lf 1098993765584724050) (lf 1153056760913395896) (lf 1153056760913395896))) (node (node (lf 14698373275) (lf 981884785264377910) (lf 9002920936257845018680) (lf 14698373275)) (node (lf 35738222010401) (lf 927837186387722286) (lf 35738222010401) (lf 35738222010401)) (node (lf 123709890961569) (lf 1004423674189283364) (lf 123709890961569) (lf 123709890961569)) (node (lf 2023615) (lf 1062926485121630220) (lf 2023615) (lf 2023615))) (node (node (lf 12148056197) (lf 900799095143333904) (lf 945863679390908484) (lf 12148056197)) (node (lf 57730333810761) (lf 927841584434233398) (lf 57730333810761) (lf 57730333810761)) (node (lf 7584161865) (lf 122607492530226) (lf 7584161865) (lf 7584161865)) (node (lf 3244331) (lf 90165322678308) (lf 3244331) (lf 3244331)))) (node (node (node (lf 10403029131) (lf 3473755) (lf 8117450189224807006246) (lf 10403029131)) (node (lf 133602945179827) (lf 123158187737112) (lf 133602945179827) (lf 133602945179827)) (node (lf 1089990970954113218) (lf 131955086458964) (lf 1089990970954113218) (lf 1089990970954113218)) (node (lf 7718199347) (lf 1004421477447696454) (lf 7718199347) (lf 7718199347))) (node (node (lf 14161240211) (lf 117658683621400) (lf 882803388063383602) (lf 14161240211)) (node (lf 4362543157) (lf 9298023790048298139676) (lf 4362543157) (lf 4362543157)) (node (lf 138003542139091) (lf 122604942393356) (lf 138003542139091) (lf 138003542139091)) (node (lf 16846250203) (lf 1062970465587028060) (lf 16846250203) (lf 16846250203))) (node (node (lf 120957017759884) (lf 107215269298240) (lf 1098979471933636664) (lf 120957017759884)) (node (lf 1630403) (lf 918836590645035060) (lf 1630403) (lf 1630403)) (node (lf 1925349) (lf 122606687060006) (lf 1925349) (lf 1925349)) (node (lf 17248952513) (lf 7969939272735994298380) (lf 17248952513) (lf 17248952513))) (node (node (lf 7046750245) (lf 810727103401459728) (lf 9003002007648207601732) (lf 7046750245)) (node (lf 113813212455051) (lf 9298059835337991585850) (lf 113813212455051) (lf 113813212455051)) (node (lf 15772246187) (lf 891813887665029176) (lf 15772246187) (lf 15772246187)) (node (lf 3506487) (lf 7969885242734605287460) (lf 3506487) (lf 3506487)))))) (node (node (node (node (node (lf 155653) (lf 3506491) (lf 945846087204864036) (lf 155653)) (node (lf 162734700691492) (lf 1008911879311458320) (lf 108858631127110) (lf 162734700691492)) (node (lf 120410416439435) (lf 1008919578711539770) (lf 120410416439435) (lf 120410416439435)) (node (lf 13429788193594314408036) (lf 122607895183416) (lf 13429788193594314408036) (lf 13429788193594314408036))) (node (node (lf 13624369291) (lf 3277149) (lf 7748542329347709157414) (lf 13624369291)) (node (lf 6863008549520194945170) (lf 981894675969933336) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 51133264076883) (lf 1135024767532761174) (lf 51133264076883) (lf 51133264076883)) (node (lf 16577880275) (lf 1062958370959122502) (lf 16577880275) (lf 16577880275))) (node (node (lf 1946361861) (lf 878300893853155356) (lf 1062947375842558002) (lf 1946361861)) (node (lf 12416639157) (lf 1008916278163341340) (lf 12416639157) (lf 12416639157)) (node (lf 138003407855819) (lf 972854491702034444) (lf 138003407855819) (lf 138003407855819)) (node (lf 68727732084845) (lf 129749620686943) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 778267) (lf 1135012670153392192) (lf 945863679390810172) (lf 778267)) (node (lf 11953940559313576148996) (lf 918839889179967540) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 1990887) (lf 1004411579695415334) (lf 1990887) (lf 1990887)) (node (lf 3227907) (lf 9002983962463372509196) (lf 3227907) (lf 3227907)))) (node (node (node (lf 1204363) (lf 3293509) (lf 1062939679261524004) (lf 1204363)) (node (lf 11476967565) (lf 1135030261064368144) (lf 990910671452045392) (lf 11476967565)) (node (lf 1062970472097464516) (lf 1080976073640771648) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 16980484325) (lf 12818448444) (lf 16980484325) (lf 16980484325))) (node (node (lf 112710479126669) (lf 3260781) (lf 990883184466690086) (lf 112710479126669)) (node (lf 4094107701) (lf 981902372551442456) (lf 4094107701) (lf 4094107701)) (node (lf 64327672045637) (lf 1135030265225117774) (lf 64327672045637) (lf 64327672045637)) (node (lf 139104664576181) (lf 1062972121162809418) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 12282159251) (lf 1080953531236483100) (lf 891813885987225656) (lf 12282159251)) (node (lf 1126004372998078634) (lf 1134992876326518812) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 1567320846287716380) (lf 1004396186398179364) (lf 1567320846287716380) (lf 1567320846287716380)) (node (lf 141304224653533) (lf 6789149493632830849036) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 1564815) (lf 138552156643452) (lf 120952453726268) (lf 1564815)) (node (lf 98531217821735768226848834) (lf 1135019268364009524) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 7315693637) (lf 1099000915765919782) (lf 7315693637) (lf 7315693637)) (node (lf 3178773) (lf 7453250307880231714852) (lf 3178773) (lf 3178773)))) (node (node (node (lf 13221798021) (lf 3490127) (lf 8117369124431514189862) (lf 13221798021)) (node (lf 16040452267) (lf 864790088797028376) (lf 8707854113463434182744) (lf 16040452267)) (node (lf 1071978770998050958) (lf 963882483865796680) (lf 1071978770998050958) (lf 1071978770998050958)) (node (lf 16175194287) (lf 1004411581708681284) (lf 16175194287) (lf 16175194287))) (node (node (lf 9731956871) (lf 3449251) (lf 8707691958588081111082) (lf 9731956871)) (node (lf 134152566751396) (lf 7600869292068403839004) (lf 134152566751396) (lf 134152566751396)) (node (lf 118211661586583) (lf 105014501302310) (lf 118211661586583) (lf 118211661586583)) (node (lf 16577781943) (lf 972892981051457618) (lf 16577781943) (lf 16577781943))) (node (node (lf 6107127827) (lf 900827139937992756) (lf 9002893914660080746552) (lf 6107127827)) (node (lf 11658900736126696718364) (lf 1008908582789791790) (lf 11658900736126696718364) (lf 11658900736126696718364)) (node (lf 1135028616763637916) (lf 1004413778584485924) (lf 1135028616763637916) (lf 1135028616763637916)) (node (lf 2105595) (lf 7305739392490930634764) (lf 2105595) (lf 2105595))) (node (node (lf 1335331) (lf 1135026963804553306) (lf 129749620686908) (lf 1335331)) (node (lf 8486466157489704943750) (lf 7379562420672666271798) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 7047274535) (lf 1099000916034355242) (lf 7047274535) (lf 7047274535)) (node (lf 3522847) (lf 7453313358275015016484) (lf 3522847) (lf 3522847)))) (node (node (node (lf 109960827551876) (lf 3473751) (lf 91264834306086) (lf 109960827551876)) (node (lf 32439284441139) (lf 1135007169977434136) (lf 32439284441139) (lf 32439284441139)) (node (lf 50033618214931) (lf 1008926176720928840) (lf 50033618214931) (lf 50033618214931)) (node (lf 13577380161132323209296) (lf 1062957271447494724) (lf 13577380161132323209296) (lf 13577380161132323209296))) (node (node (lf 1187981) (lf 112161125957648) (lf 972870983906623530) (lf 1187981)) (node (lf 9076653869361651925158) (lf 1008908581581832220) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 14564384969) (lf 1004403881369075724) (lf 14564384969) (lf 14564384969)) (node (lf 8389615731) (lf 118760074444888) (lf 8389615731) (lf 8389615731))) (node (node (lf 6241361933) (lf 900822190994817082) (lf 1062950674377605176) (lf 6241361933)) (node (lf 11806492703664705601568) (lf 1135002771931168814) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 1153045214564909216) (lf 1062939679261450276) (lf 1153045214564909216) (lf 1153045214564909216)) (node (lf 8658067569) (lf 882782499758440460) (lf 8658067569) (lf 8658067569))) (node (node (lf 56628003266567) (lf 981863889643962384) (lf 1098986069003206724) (lf 56628003266567)) (node (lf 118760746303684) (lf 1008926175512969270) (lf 118760746303684) (lf 118760746303684)) (node (lf 7449960491) (lf 105015306682418) (lf 7449960491) (lf 7449960491)) (node (lf 3457327) (lf 1098968476816998436) (lf 3457327) (lf 3457327))))) (node (node (node (node (lf 155659) (lf 3350935) (lf 1062939679261327396) (lf 155659)) (node (lf 10994736874783047434250) (lf 112159850397712) (lf 972886378143219782) (lf 10994736874783047434250)) (node (lf 8634058123378647646346) (lf 1008923976758116410) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 1639378441600868452) (lf 105015709335608) (lf 1639378441600868452) (lf 1639378441600868452))) (node (node (lf 15944059559947) (lf 3514795) (lf 972868784883367974) (lf 15944059559947)) (node (lf 8929061901273685835922) (lf 13690896408) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 51132995625029) (lf 138553499156604) (lf 51132995625029) (lf 51132995625029)) (node (lf 16309182643) (lf 111057050402890) (lf 16309182643) (lf 16309182643))) (node (node (lf 5704687645) (lf 864776894858919964) (lf 7969876243231931924530) (lf 5704687645)) (node (lf 1531963) (lf 963882480913006620) (lf 1531963) (lf 1531963)) (node (lf 9224371956933029675210) (lf 105012756545548) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 68727329366077) (lf 134155384815720) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 1319067) (lf 123158725419080) (lf 1062957271447273532) (lf 1319067)) (node (lf 112713432342661) (lf 918844287226544180) (lf 112713432342661) (lf 112713432342661)) (node (lf 1925315) (lf 122606687223846) (lf 1925315) (lf 1925315)) (node (lf 3318163) (lf 6789149506826970382372) (lf 3318163) (lf 3318163)))) (node (node (node (lf 7158066364012550996100) (lf 3227975) (lf 6789167522324991524902) (lf 7158066364012550996100)) (node (lf 1941669) (lf 864776894657298456) (lf 120953259130960) (lf 1941669)) (node (lf 8707854107422429315212) (lf 963875879145603136) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 1957999) (lf 118760074313788) (lf 1957999) (lf 1957999))) (node (node (lf 13758603405) (lf 3375473) (lf 1098969576328986662) (lf 13758603405)) (node (lf 4094074917) (lf 138553498501144) (lf 4094074917) (lf 4094074917)) (node (lf 1761367) (lf 123159932780628) (lf 1761367) (lf 1761367)) (node (lf 139104664461493) (lf 122609640030288) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 14429905047) (lf 837765199141748782) (lf 990893079265771576) (lf 14429905047)) (node (lf 35738222026805) (lf 1080987066341130268) (lf 35738222026805) (lf 35738222026805)) (node (lf 123709890977949) (lf 860288694903832612) (lf 123709890977949) (lf 123709890977949)) (node (lf 1153060609606975708) (lf 747674509326467084) (lf 1153060609606975708) (lf 1153060609606975708))) (node (node (lf 2214830097) (lf 117660831105108) (lf 972892974139195452) (lf 2214830097)) (node (lf 118211393167559) (lf 963869282075836468) (lf 118211393167559) (lf 118211393167559)) (node (lf 6778560549) (lf 882810541734133802) (lf 6778560549) (lf 6778560549)) (node (lf 3375385) (lf 9002776810074652622884) (lf 3375385) (lf 3375385)))) (node (node (node (lf 1237127) (lf 3244369) (lf 7231952430489609371686) (lf 1237127)) (node (lf 96218744414351) (lf 98961684070424) (lf 1098999263142936668) (lf 96218744414351)) (node (lf 44535523123217) (lf 1135019269706186824) (lf 44535523123217) (lf 44535523123217)) (node (lf 16040911023) (lf 107758515519556) (lf 16040911023) (lf 16040911023))) (node (node (lf 11745222791) (lf 3391869) (lf 990885382684377130) (lf 11745222791)) (node (lf 30239992635415) (lf 1008905283046899740) (lf 30239992635415) (lf 30239992635415)) (node (lf 8191327264458147414166) (lf 118760074371160) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 16577667257) (lf 1004423677276291154) (lf 16577667257) (lf 16577667257))) (node (node (lf 10537361547) (lf 981891933230809140) (lf 891813888269008952) (lf 10537361547)) (node (lf 516151) (lf 1008911881324724270) (lf 516151) (lf 516151)) (node (lf 778327) (lf 945860936114782244) (lf 778327) (lf 778327)) (node (lf 2105535) (lf 828739304229896204) (lf 2105535) (lf 2105535))) (node (node (lf 417827) (lf 138553499082876) (lf 7969885260326791331908) (lf 417827)) (node (lf 57729259987013) (lf 8855301946572114755638) (lf 57729259987013) (lf 57729259987013)) (node (lf 16577781959) (lf 122607492366386) (lf 16577781959) (lf 16577781959)) (node (lf 3260709) (lf 8117396144929766834212) (lf 3260709) (lf 3260709)))) (node (node (node (lf 1138699) (lf 3211609) (lf 1062940778772791334) (lf 1138699)) (node (lf 63225878437907) (lf 123157785034776) (lf 63225878437907) (lf 63225878437907)) (node (lf 102157552558725185994768402) (lf 113263388557390) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 140753663541484) (lf 1099000917779185732) (lf 140753663541484) (lf 140753663541484))) (node (node (lf 679955) (lf 95668450738200) (lf 9003074050948594499626) (lf 679955)) (node (lf 1515577) (lf 918839887569354780) (lf 1515577) (lf 1515577)) (node (lf 51133398278219) (lf 882782499154460684) (lf 51133398278219) (lf 51133398278219)) (node (lf 8255135803) (lf 1062968266563772504) (lf 8255135803) (lf 8255135803))) (node (node (lf 121506572230797) (lf 1080966176089964602) (lf 945857083797553208) (lf 121506572230797)) (node (lf 1153027620231119008) (lf 7084369478396991160372) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 876647) (lf 860280998456541222) (lf 876647) (lf 876647)) (node (lf 17249050865) (lf 909804095912099852) (lf 17249050865) (lf 17249050865))) (node (node (lf 127005338427527) (lf 6641530507245635469328) (lf 8707809066472044118084) (lf 127005338427527)) (node (lf 12175328519692063694914) (lf 918839889582620730) (lf 12175328519692063694914) (lf 12175328519692063694914)) (node (lf 16846266603) (lf 1098983324385181746) (lf 16846266603) (lf 16846266603)) (node (lf 3227955) (lf 7748515306650433257508) (lf 3227955) (lf 3227955))))) (node (node (node (node (lf 1138821) (lf 3473729) (lf 945846088681275428) (lf 1138821)) (node (lf 15772016811) (lf 1008919575892967440) (lf 111057654382666) (lf 15772016811)) (node (lf 112713566560397) (lf 900825484228100160) (lf 112713566560397) (lf 112713566560397)) (node (lf 16980484331) (lf 1099000916973879352) (lf 16980484331) (lf 16980484331))) (node (node (lf 1206980094371930122) (lf 3178857) (lf 1098969576328790054) (lf 1206980094371930122)) (node (lf 3825639475) (lf 131955086458904) (lf 3825639475) (lf 3825639475)) (node (lf 5704933445) (lf 123159127425102) (lf 5704933445) (lf 5704933445)) (node (lf 13724936101522781798484) (lf 972888583004946506) (lf 13724936101522781798484) (lf 13724936101522781798484))) (node (node (lf 10182981059645284696068) (lf 112161126055964) (lf 7969903264829696196658) (lf 10182981059645284696068)) (node (lf 94905178124558541550665754) (lf 1135019266753396764) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 9224371956382669815962) (lf 1062926485121916940) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 114852675792889672658419772) (lf 6789140486433576091660) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 1826977) (lf 13690896419) (lf 990900775847247932) (lf 1826977)) (node (lf 918844288368394372) (lf 8043681235024925491252) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 1597603) (lf 1004421475300212774) (lf 1597603) (lf 1597603)) (node (lf 3260685) (lf 747687703466000420) (lf 3260685) (lf 3260685)))) (node (node (node (lf 4630618117) (lf 3162443) (lf 7748398214159633039398) (lf 4630618117)) (node (lf 25841409253391) (lf 85767544340504) (lf 8117540285406610391122) (lf 25841409253391)) (node (lf 100949364644900102929465358) (lf 1135012667535818816) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 7584210991) (lf 6980100156) (lf 7584210991) (lf 7584210991))) (node (node (lf 1140973575) (lf 3539313) (lf 828755793951522858) (lf 1140973575)) (node (lf 93091568025198314593337380) (lf 918829991964557340) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 103367511432038939215151126) (lf 1135039055815114836) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 7986667575) (lf 120952655151184) (lf 7986667575) (lf 7986667575))) (node (node (lf 3825475609) (lf 95668451049518) (lf 7305793459875714990136) (lf 3825475609)) (node (lf 68723570860085) (lf 810743596075876398) (lf 68723570860085) (lf 68723570860085)) (node (lf 139103322218701) (lf 882810541331480612) (lf 139103322218701) (lf 139103322218701)) (node (lf 1056887) (lf 6789167508031340363788) (lf 1056887) (lf 1056887))) (node (node (lf 4362346513) (lf 15033073731) (lf 1098993765584617532) (lf 4362346513)) (node (lf 118210990497927) (lf 1135006070466052148) (lf 118210990497927) (lf 118210990497927)) (node (lf 16443547845) (lf 93464864358442) (lf 16443547845) (lf 16443547845)) (node (lf 3522841) (lf 7305712384087305895972) (lf 3522841) (lf 3522841)))) (node (node (node (lf 13355835527) (lf 3195219) (lf 7748461264554416341030) (lf 13355835527)) (node (lf 1433745) (lf 1080962874132037656) (lf 1433745) (lf 1433745)) (node (lf 1513254010252492816) (lf 8855365006862502707272) (lf 1513254010252492816) (lf 1513254010252492816)) (node (lf 62129856946281) (lf 1004418178778546244) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 1187857) (lf 3383707) (lf 7969876238833885413418) (lf 1187857)) (node (lf 93696104730989123407757334) (lf 7084369465202851627036) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 1777753) (lf 860277698176778252) (lf 1777753) (lf 1777753)) (node (lf 17248755897) (lf 1062964968028889170) (lf 17248755897) (lf 17248755897))) (node (node (lf 14698111123) (lf 1135006073083625524) (lf 8117477220718175928376) (lf 14698111123)) (node (lf 1564855) (lf 1008916279371300910) (lf 1564855) (lf 1564855)) (node (lf 1827031) (lf 972867685841567780) (lf 1827031) (lf 1827031)) (node (lf 2056383) (lf 972854491232043020) (lf 2056383) (lf 2056383))) (node (node (lf 1466531) (lf 810727101253746704) (lf 7969903274725300846660) (lf 1466531)) (node (lf 48933703852101) (lf 1008916279908171830) (lf 48933703852101) (lf 48933703852101)) (node (lf 7584161895) (lf 1004411580500721714) (lf 7584161895) (lf 7584161895)) (node (lf 3424553) (lf 882795691481989156) (lf 3424553) (lf 3424553)))) (node (node (node (lf 5033271307) (lf 3359067) (lf 882796791798988838) (lf 5033271307)) (node (lf 92487031319405306755432466) (lf 927847081589604376) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 133605361377491) (lf 117661435084884) (lf 133605361377491) (lf 133605361377491)) (node (lf 7852679219) (lf 122608834707526) (lf 7852679219) (lf 7852679219))) (node (node (lf 12013723795) (lf 109964249595928) (lf 828760194950823986) (lf 12013723795)) (node (lf 4362543159) (lf 8043645193033766928412) (lf 4362543159) (lf 4362543159)) (node (lf 104576584825608357357895706) (lf 909804096918732812) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 16980598971) (lf 1099000919121363032) (lf 16980598971) (lf 16980598971))) (node (node (lf 120957017759898) (lf 112163273834560) (lf 8707836081472738623544) (lf 120957017759898)) (node (lf 614467) (lf 9297978767246163886132) (lf 614467) (lf 614467)) (node (lf 942187) (lf 860288695038050342) (lf 942187) (lf 942187)) (node (lf 2105569) (lf 76972793921548) (lf 2105569) (lf 2105569))) (node (node (lf 1035927981061849222) (lf 1008892088101863440) (lf 8707836088069808390212) (lf 1035927981061849222)) (node (lf 99740291233317385788735498) (lf 9298023806540972556346) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 16040943787) (lf 882810542673657912) (lf 16040943787) (lf 16040943787)) (node (lf 3375413) (lf 8707745998485074772004) (lf 3375413) (lf 3375413))))) (node (node (node (node (lf 1138823) (lf 3178821) (lf 8707836070477622345764) (lf 1138823)) (node (lf 8633913991695749628042) (lf 8043744265628499492880) (lf 972892974139195472) (lf 8633913991695749628042)) (node (lf 130306960629957) (lf 112163071623232) (lf 130306960629957) (lf 130306960629957)) (node (lf 139104396091597) (lf 108858027065404) (lf 139104396091597) (lf 139104396091597))) (node (node (lf 10537246859) (lf 3342697) (lf 8117540261217354580006) (lf 10537246859)) (node (lf 3557187621) (lf 981897974504865816) (lf 3557187621) (lf 3557187621)) (node (lf 6241853525) (lf 9298122896727891165262) (lf 6241853525) (lf 6241853525)) (node (lf 112434676543674628493180980) (lf 1004423676739420234) (lf 112434676543674628493180980) (lf 112434676543674628493180980))) (node (node (lf 3691192343) (lf 89620667334684) (lf 9002983983354093436978) (lf 3691192343)) (node (lf 138001260109995) (lf 1008919576698273820) (lf 138001260109995) (lf 138001260109995)) (node (lf 68725718605853) (lf 1099000914021089292) (lf 68725718605853) (lf 68725718605853)) (node (lf 139105067245789) (lf 7969732107153134878732) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 1826971) (lf 119860459233370) (lf 972888576092618812) (lf 1826971)) (node (lf 1630279) (lf 963882482523619380) (lf 1630279) (lf 1630279)) (node (lf 7852597349) (lf 91266445205542) (lf 7852597349) (lf 7852597349)) (node (lf 3408145) (lf 9002758795676143108132) (lf 3408145) (lf 3408145)))) (node (node (node (lf 1155205) (lf 3293515) (lf 6789203551122010554406) (lf 1155205)) (node (lf 11142328850567594852366) (lf 112161863352344) (lf 990907373722501202) (lf 11142328850567594852366)) (node (lf 113813078204559) (lf 1135030264285593664) (lf 113813078204559) (lf 113813078204559)) (node (lf 7449731119) (lf 134148203733052) (lf 7449731119) (lf 7449731119))) (node (node (lf 5301723147) (lf 3277173) (lf 828755795293700138) (lf 5301723147)) (node (lf 134702591025317) (lf 6862999529118679597084) (lf 134702591025317) (lf 134702591025317)) (node (lf 119311441748119) (lf 1135030265761988694) (lf 119311441748119) (lf 119311441748119)) (node (lf 2023607) (lf 14966128720) (lf 2023607) (lf 2023607))) (node (node (lf 1269787) (lf 123158389964846) (lf 7969876246530466807864) (lf 1269787)) (node (lf 68723839311901) (lf 7379517380278345973806) (lf 68723839311901) (lf 68723839311901)) (node (lf 1135030266232520908) (lf 891802892548751396) (lf 1135030266232520908) (lf 1135030266232520908)) (node (lf 1007711) (lf 7231925394598193938444) (lf 1007711) (lf 1007711))) (node (node (lf 12953329809) (lf 123159665205334) (lf 1098997064119550012) (lf 12953329809)) (node (lf 8486466157489772093634) (lf 1135030263480287284) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 1892455) (lf 1004423674591936554) (lf 1892455) (lf 1892455)) (node (lf 3490077) (lf 9002812838871671652388) (lf 3490077) (lf 3490077)))) (node (node (node (lf 13490069639) (lf 3342675) (lf 8707691956389057855526) (lf 13490069639)) (node (lf 1974465) (lf 900819985864507416) (lf 1974465) (lf 1974465)) (node (lf 1728595) (lf 1080973869248577608) (lf 1728595) (lf 1728595)) (node (lf 70926084186193) (lf 107764958167108) (lf 70926084186193) (lf 70926084186193))) (node (node (lf 10035389081661512728588) (lf 79169333690384) (lf 909820588586516522) (lf 10035389081661512728588)) (node (lf 101717107859607) (lf 7084387479601361141788) (lf 101717107859607) (lf 101717107859607)) (node (lf 48933972287513) (lf 1004393985764278284) (lf 48933972287513) (lf 48933972287513)) (node (lf 135256306548920) (lf 1099000918718709842) (lf 135256306548920) (lf 135256306548920))) (node (node (lf 8043618171440365453450) (lf 123157517459510) (lf 945857082321141816) (lf 8043618171440365453450)) (node (lf 70922862567481) (lf 963865983540953134) (lf 70922862567481) (lf 70922862567481)) (node (lf 1153045214564942040) (lf 105014367158308) (lf 1153045214564942040) (lf 1153045214564942040)) (node (lf 1958111) (lf 1098955282677465100) (lf 1958111) (lf 1958111))) (node (node (lf 15369412773) (lf 112159849906192) (lf 972885277557784644) (lf 15369412773)) (node (lf 119310502125765) (lf 1008919578443104310) (lf 119310502125765) (lf 119310502125765)) (node (lf 13282160193960349040712) (lf 1004418177570586674) (lf 13282160193960349040712) (lf 13282160193960349040712)) (node (lf 3260715) (lf 972867685371576356) (lf 3260715) (lf 3260715)))) (node (node (node (lf 11476770955) (lf 3490139) (lf 882796793409601574) (lf 11476770955)) (node (lf 102816485367955) (lf 1080969471201902616) (lf 102816485367955) (lf 102816485367955)) (node (lf 981902380672499858) (lf 138552156323924) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 16577896691) (lf 990900776048754758) (lf 16577896691) (lf 16577896691))) (node (node (lf 14161436819) (lf 117660831105048) (lf 97861904072754) (lf 14161436819)) (node (lf 35737953542169) (lf 918844285615931420) (lf 35737953542169) (lf 35737953542169)) (node (lf 121510733439131) (lf 945860934504169484) (lf 121510733439131) (lf 121510733439131)) (node (lf 16846250171) (lf 1062972122370768988) (lf 16846250171) (lf 16846250171))) (node (node (lf 270351) (lf 981890282822516800) (lf 9003074058645175894072) (lf 270351)) (node (lf 1663171) (lf 837768492375031860) (lf 1663171) (lf 1663171)) (node (lf 1990885) (lf 882810541465698342) (lf 1990885) (lf 1990885)) (node (lf 17248821441) (lf 9002956940865608237068) (lf 17248821441) (lf 17248821441))) (node (node (lf 7046897703) (lf 1008905282241593360) (lf 1062957271447568452) (lf 7046897703)) (node (lf 129207314784459) (lf 112162668970042) (lf 129207314784459) (lf 129207314784459)) (node (lf 9224444023324234301610) (lf 1004411580903374904) (lf 9224444023324234301610) (lf 9224444023324234301610)) (node (lf 3522871) (lf 891802893152731172) (lf 3522871) (lf 3522871)))))) (node (node (node (node (node (lf 548869) (lf 3178813) (lf 972867685371740196) (lf 548869)) (node (lf 1400875) (lf 918844284810625040) (lf 1062958370958999622) (lf 1400875)) (node (lf 8634058124478226456770) (lf 123157785247802) (lf 8634058124478226456770) (lf 8634058124478226456770)) (node (lf 1639371844329750628) (lf 1004418177973239864) (lf 1639371844329750628) (lf 1639371844329750628))) (node (node (lf 13624500363) (lf 3293533) (lf 7969903258232626429990) (lf 13624500363)) (node (lf 8929061901273753084066) (lf 123158724673560) (lf 8929061901273753084066) (lf 8929061901273753084066)) (node (lf 48933972369477) (lf 123159933714522) (lf 48933972369477) (lf 48933972369477)) (node (lf 16577880243) (lf 1062972120894373958) (lf 16577880243) (lf 16577880243))) (node (node (lf 3557007385) (lf 819744752848519196) (lf 1098976173398392882) (lf 3557007385)) (node (lf 12953526455) (lf 9298059818845317169180) (lf 12953526455) (lf 12953526455)) (node (lf 120410684874907) (lf 1004421473555382284) (lf 120410684874907) (lf 120410684874907)) (node (lf 70926889558077) (lf 129757338239080) (lf 70926889558077) (lf 70926889558077))) (node (node (lf 188431) (lf 112163609141320) (lf 972885277557686332) (lf 188431)) (node (lf 97926681115941660810297348) (lf 864790090139303988) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1892547) (lf 909832139229970470) (lf 1892547) (lf 1892547)) (node (lf 3260675) (lf 990868890815528972) (lf 3260675) (lf 3260675)))) (node (node (node (lf 1335435) (lf 3342661) (lf 1098968476817358884) (lf 1335435)) (node (lf 15906201765) (lf 810733698323546136) (lf 118754235842640) (lf 15906201765)) (node (lf 990904631520952460) (lf 1135019269169315904) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 15906676941) (lf 6375997500) (lf 15906676941) (lf 15906676941))) (node (node (lf 13758505101) (lf 3309933) (lf 8707854085975643488294) (lf 13758505101)) (node (lf 3825639461) (lf 123159664312344) (lf 3825639461) (lf 3825639461)) (node (lf 6241820741) (lf 981902372551442516) (lf 6241820741) (lf 6241820741)) (node (lf 16980549861) (lf 1098989367538212938) (lf 16980549861) (lf 16980549861))) (node (node (lf 14429642899) (lf 1134996726765027356) (lf 909828284765143096) (lf 14429642899)) (node (lf 1126004372998078618) (lf 8043744272225569259548) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 1567320846287667228) (lf 860285396368900132) (lf 1567320846287667228) (lf 1567320846287667228)) (node (lf 139104664527069) (lf 747674507984289804) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 8191210140627507527822) (lf 123159128334414) (lf 6979977276) (lf 8191210140627507527822)) (node (lf 98530627489893313900199942) (lf 927840484922605620) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 7315693605) (lf 860288695306485802) (lf 7315693605) (lf 7315693605)) (node (lf 3277077) (lf 765702101975515172) (lf 3277077) (lf 3277077)))) (node (node (node (lf 1105927) (lf 3539279) (lf 8707664934791293583398) (lf 1105927)) (node (lf 11745419407) (lf 900818886352863256) (lf 1062968266563846232) (lf 11745419407)) (node (lf 1071978770998018190) (lf 981896882375311432) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 16040943823) (lf 909834889686761540) (lf 16040943823) (lf 16040943823))) (node (node (lf 13892722831) (lf 3187075) (lf 882798990016872490) (lf 13892722831)) (node (lf 134152768102564) (lf 810733700471226396) (lf 134152768102564) (lf 134152768102564)) (node (lf 135804116164759) (lf 105015709261880) (lf 135804116164759) (lf 135804116164759)) (node (lf 16577650871) (lf 972892974609006674) (lf 16577650871) (lf 16577650871))) (node (node (lf 6107127819) (lf 112163273736244) (lf 7453376419664914595896) (lf 6107127819)) (node (lf 1564735) (lf 7379562416274619760686) (lf 1564735) (lf 1564735)) (node (lf 1135030266232406172) (lf 105014366961700) (lf 1135030266232406172) (lf 1135030266232406172)) (node (lf 2105591) (lf 7453313345080875483148) (lf 2105591) (lf 2105591))) (node (node (lf 303139) (lf 131956429054064) (lf 134148204068924) (lf 303139)) (node (lf 1646665) (lf 918839889314185270) (lf 1646665) (lf 1646665)) (node (lf 6912794663) (lf 860288695843356722) (lf 6912794663) (lf 6912794663)) (node (lf 3178789) (lf 828752496758816804) (lf 3178789) (lf 3178789)))) (node (node (node (lf 13422870660) (lf 3490135) (lf 972868784883204134) (lf 13422870660)) (node (lf 32439150206995) (lf 864793387331960856) (lf 32439150206995) (lf 32439150206995)) (node (lf 63227757748243) (lf 8855419050058031251528) (lf 63227757748243) (lf 63227757748243)) (node (lf 13577380161132188991568) (lf 1062972120760156228) (lf 13577380161132188991568) (lf 13577380161132188991568))) (node (node (lf 1319057) (lf 123156242235408) (lf 93465468338218) (lf 1319057)) (node (lf 9076653869361651925142) (lf 8855274910680699322396) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 15101272265) (lf 105012756185100) (lf 15101272265) (lf 15101272265)) (node (lf 8389615707) (lf 118754235899992) (lf 8389615707) (lf 8389615707))) (node (node (lf 6241624093) (lf 112162669617210) (lf 1098979471933440056) (lf 6241624093)) (node (lf 11806492703664705568800) (lf 1008926174976098350) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 843877) (lf 1062972118612672548) (lf 843877) (lf 843877)) (node (lf 8658067521) (lf 9002893890470824935436) (lf 8658067521) (lf 8658067521))) (node (node (lf 56628540137479) (lf 123154966183952) (lf 7969939303522319876164) (lf 56628540137479)) (node (lf 1663051) (lf 1080987068085960758) (lf 1663051) (lf 1663051)) (node (lf 8255266859) (lf 97863514972210) (lf 8255266859) (lf 8255266859)) (node (lf 3506479) (lf 7305793448880598712356) (lf 3506479) (lf 3506479))))) (node (node (node (node (lf 286739) (lf 3375425) (lf 1098968476817162276) (lf 286739)) (node (lf 10994736881380117200906) (lf 123158993698832) (lf 1098987168515031110) (lf 10994736881380117200906)) (node (lf 8634058124478159274122) (lf 1135030263882940474) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 132507057873101) (lf 101162049855544) (lf 132507057873101) (lf 132507057873101))) (node (node (lf 15944059559941) (lf 3162467) (lf 990883183661285414) (lf 15944059559941)) (node (lf 1482805) (lf 117661435084824) (lf 1482805) (lf 1482805)) (node (lf 64327672045651) (lf 1135039061183922288) (lf 64327672045651) (lf 64327672045651)) (node (lf 9224480056519836713138) (lf 122609103142986) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 10182836931263069306884) (lf 878307490923020316) (lf 882803390479368242) (lf 10182836931263069306884)) (node (lf 33539064487979) (lf 981896879422521372) (lf 33539064487979) (lf 33539064487979)) (node (lf 8191345281055680184474) (lf 76972794044428) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 68727329235005) (lf 1099008059235991647) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 1319063) (lf 123158725681224) (lf 1098986069003108412) (lf 1319063)) (node (lf 125907571875973) (lf 7600959377255090946100) (lf 125907571875973) (lf 125907571875973)) (node (lf 1925283) (lf 945860936248999974) (lf 1925283) (lf 1925283)) (node (lf 3326211) (lf 747687702123823140) (lf 3326211) (lf 3326211)))) (node (node (node (lf 1089541) (lf 3260743) (lf 765703200144965670) (lf 1089541)) (node (lf 1941645) (lf 900805692213133336) (lf 129749620686928) (lf 1941645)) (node (lf 1062970472097415308) (lf 981890277923520576) (lf 1062970472097415308) (lf 1062970472097415308)) (node (lf 7584211051) (lf 118753631862844) (lf 7584211051) (lf 7584211051))) (node (node (lf 7526974222789667537028) (lf 3408241) (lf 9003074048749571244070) (lf 7526974222789667537028)) (node (lf 64325524299813) (lf 6641611578635998052380) (lf 64325524299813) (lf 64325524299813)) (node (lf 48934106587207) (lf 1080983764853276756) (lf 48934106587207) (lf 48934106587207)) (node (lf 1135041812513980596) (lf 118760074313808) (lf 1135041812513980596) (lf 1135041812513980596))) (node (node (lf 963870385950048390) (lf 864786796906020910) (lf 101162049568824) (lf 963870385950048390)) (node (lf 35738222026781) (lf 1135030261869674524) (lf 35738222026781) (lf 35738222026781)) (node (lf 139103053766861) (lf 1004403882979688484) (lf 139103053766861) (lf 139103053766861)) (node (lf 1153060609606910172) (lf 7969741114352389636108) (lf 1153060609606910172) (lf 1153060609606910172))) (node (node (lf 4362346525) (lf 119857706909780) (lf 990907372917112892) (lf 4362346525)) (node (lf 127007486189767) (lf 981883680853753908) (lf 127007486189767) (lf 127007486189767)) (node (lf 16443613413) (lf 882798991828877354) (lf 16443613413) (lf 16443613413)) (node (lf 3424537) (lf 6789203550022498926628) (lf 3424537) (lf 3424537)))) (node (node (node (lf 1368199) (lf 3260753) (lf 7305739406784581795878) (lf 1368199)) (node (lf 131403384971431) (lf 963869282075574296) (lf 1099008059235991656) (lf 131403384971431)) (node (lf 62127843434513) (lf 927851480038883400) (lf 62127843434513) (lf 62127843434513)) (node (lf 16040714415) (lf 122608700489796) (lf 16040714415) (lf 16040714415))) (node (node (lf 13892706439) (lf 3416479) (lf 93465468174378) (lf 13892706439)) (node (lf 65424633258023) (lf 8855247889082935050268) (lf 65424633258023) (lf 65424633258023)) (node (lf 9076798002144061571222) (lf 14966128703) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 17248985305) (lf 115461539561554) (lf 17248985305) (lf 17248985305))) (node (node (lf 12550643867) (lf 123157382332451) (lf 8707755016679445807160) (lf 12550643867)) (node (lf 516143) (lf 8855301942174068244526) (lf 516143) (lf 516143)) (node (lf 778319) (lf 945846088077295652) (lf 778319) (lf 778319)) (node (lf 2056439) (lf 8707691942095406694412) (lf 2056439) (lf 2056439))) (node (node (lf 1351843) (lf 1135039058432458864) (lf 891820485338775620) (lf 1351843)) (node (lf 48933703852103) (lf 9298023804341949300790) (lf 48933703852103) (lf 48933703852103)) (node (lf 16577781927) (lf 882810542271004722) (lf 16577781927) (lf 16577781927)) (node (lf 3309861) (lf 828752498369429540) (lf 3309861) (lf 3309861)))) (node (node (node (lf 1006739467) (lf 3227993) (lf 1098969576328626214) (lf 1006739467)) (node (lf 92484965266054652776169490) (lf 1135009369000722456) (lf 92484965266054652776169490) (lf 92484965266054652776169490)) (node (lf 102158438002440724053245970) (lf 981897982155374670) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 1990771) (lf 909835982755938374) (lf 1990771) (lf 1990771))) (node (node (lf 3422740499) (lf 100066497314840) (lf 828760191998033970) (lf 3422740499)) (node (lf 35737953558581) (lf 7600923335263932383260) (lf 35737953558581) (lf 35737953558581)) (node (lf 104576584825608357357961290) (lf 1004410478438940684) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 16980599027) (lf 1062972122102333528) (lf 16980599027) (lf 16980599027))) (node (node (lf 121506840682637) (lf 1135009371618508858) (lf 8707809059874974351416) (lf 121506840682637)) (node (lf 1597507) (lf 918834391621746740) (lf 1597507) (lf 1597507)) (node (lf 942183) (lf 1004396186532397094) (lf 942183) (lf 942183)) (node (lf 17249050849) (lf 945832893065330700) (lf 17249050849) (lf 17249050849))) (node (node (lf 819750800901554310) (lf 7084252365015470014480) (lf 9002956971651933814852) (lf 819750800901554310)) (node (lf 12175256455500754599946) (lf 864793388674187322) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 15906726091) (lf 1099000916571226162) (lf 15906726091) (lf 15906726091)) (node (lf 3277107) (lf 7969876235535350530084) (lf 3277107) (lf 3277107))))) (node (node (node (node (lf 1204357) (lf 3506497) (lf 9002956954059747770404) (lf 1204357)) (node (lf 12550758539) (lf 981863889644453904) (lf 7969939306820854759498) (lf 12550758539)) (node (lf 130306960629963) (lf 1008916280579260480) (lf 130306960629963) (lf 130306960629963)) (node (lf 15906726093) (lf 107764957872188) (lf 15906726093) (lf 15906726093))) (node (node (lf 1206980094170578948) (lf 3211625) (lf 7969939287029645459494) (lf 1206980094170578948)) (node (lf 33538661834789) (lf 138552156323864) (lf 33538661834789) (lf 33538661834789)) (node (lf 7852433491) (lf 1080977167783460942) (lf 7852433491) (lf 7852433491)) (node (lf 13724936101522781798452) (lf 972888576562495562) (lf 13724936101522781798452) (lf 13724936101522781798452))) (node (node (lf 10182981059645553131524) (lf 112160655564828) (lf 972875381953134642) (lf 10182981059645553131524)) (node (lf 94905178124558541550600218) (lf 927827290783072284) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 1810525) (lf 1062972117002059788) (lf 1810525) (lf 1810525)) (node (lf 114852675792889672658288700) (lf 738667308729532428) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 1269911) (lf 13691543636) (lf 108858631045180) (lf 1269911)) (node (lf 8412634141899923931268) (lf 1008916279773954100) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 8929278100447367282850) (lf 990896932522786854) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3293453) (lf 7969741127546529169444) (lf 3293453) (lf 3293453)))) (node (node (node (lf 303109) (lf 3195211) (lf 8117333095634495160358) (lf 303109)) (node (lf 61026049810471) (lf 123155771523096) (lf 972892975212986450) (lf 61026049810471)) (node (lf 100949364644900102929432590) (lf 1008923977160769600) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 7449960527) (lf 14966128700) (lf 7449960527) (lf 7449960527))) (node (node (lf 3154255887) (lf 3178869) (lf 7231952432688632627242) (lf 3154255887)) (node (lf 101716973740197) (lf 783712102706954268) (lf 101716973740197) (lf 101716973740197)) (node (lf 103367511432038939215052822) (lf 1008926177660452950) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 2023667) (lf 122610311200848) (lf 2023667) (lf 2023667))) (node (node (lf 5972959257) (lf 95663149309998) (lf 7453367412465659838520) (lf 5972959257)) (node (lf 68723570860061) (lf 1008905284254859310) (lf 68723570860061) (lf 68723570860061)) (node (lf 123709890863261) (lf 882795693293994020) (lf 123709890863261) (lf 123709890863261)) (node (lf 1056879) (lf 7453250294686092181516) (lf 1056879) (lf 1056879))) (node (node (lf 10805813393) (lf 15033983060) (lf 990910671452045372) (lf 10805813393)) (node (lf 127008023109831) (lf 1008923976355463220) (lf 127008023109831) (lf 127008023109831)) (node (lf 16443547813) (lf 1004418177033715754) (lf 16443547813) (lf 16443547813)) (node (lf 3375389) (lf 801730898994544676) (lf 3375389) (lf 3375389)))) (node (node (node (lf 11208417415) (lf 3227987) (lf 7969822193439333613606) (lf 11208417415)) (node (lf 1974447) (lf 1135006070465789976) (lf 1974447) (lf 1974447)) (node (lf 12396716465226540187664) (lf 963880277192114248) (lf 12396716465226540187664) (lf 12396716465226540187664)) (node (lf 62129856946257) (lf 972885278027612228) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 44531361898509) (lf 3506559) (lf 882798992432857130) (lf 44531361898509)) (node (lf 101717107957927) (lf 918834390011133980) (lf 101717107957927) (lf 101717107957927)) (node (lf 48934106603593) (lf 738667311078342668) (lf 48934106603593) (lf 48934106603593)) (node (lf 140753999134936) (lf 1062972121699680338) (lf 140753999134936) (lf 140753999134936))) (node (node (lf 12550627467) (lf 1135014320561684532) (lf 909828286778523704) (lf 12550627467)) (node (lf 1564847) (lf 112161863663662) (lf 1564847) (lf 1564847)) (node (lf 1827023) (lf 1004421475165995044) (lf 1827023) (lf 1827023)) (node (lf 2023663) (lf 990868890009960460) (lf 2023663) (lf 2023663))) (node (node (lf 1351717) (lf 837748699420622864) (lf 909834883848290372) (lf 1351717)) (node (lf 57729796874309) (lf 112162400534582) (lf 57729796874309) (lf 57729796874309)) (node (lf 7047274569) (lf 1004413779524010034) (lf 7047274569) (lf 7047274569)) (node (lf 3506473) (lf 891802890870947876) (lf 3506473) (lf 3506473)))) (node (node (node (lf 5033517067) (lf 3391835) (lf 7748515307749944885286) (lf 5033517067)) (node (lf 102816619602099) (lf 105558753935384) (lf 102816619602099) (lf 102816619602099)) (node (lf 120410953375891) (lf 119860458373204) (lf 120410953375891) (lf 120410953375891)) (node (lf 7986896947) (lf 1004418178912763974) (lf 7986896947) (lf 7986896947))) (node (node (lf 14161207443) (lf 13691543576) (lf 8707691962986127622194) (lf 14161207443)) (node (lf 35737953558553) (lf 1008911880116764700) (lf 35737953558553) (lf 35737953558553)) (node (lf 104576584825607806998102042) (lf 1004413776973873164) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 16846315739) (lf 120953259155548) (lf 16846315739) (lf 16846315739))) (node (node (lf 990879889489084556) (lf 927847087293972544) (lf 990893080071340088) (lf 990879889489084556)) (node (lf 680003) (lf 7084387492795500675124) (lf 680003) (lf 680003)) (node (lf 106994141370981130044981282) (lf 1004403883113906214) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 2105537) (lf 1062926485121794060) (lf 2105537) (lf 2105537))) (node (node (lf 8486322024707295297670) (lf 783705505637187600) (lf 9002983993249698086980) (lf 8486322024707295297670)) (node (lf 120410416455883) (lf 900822185693216826) (lf 120410416455883) (lf 120410416455883)) (node (lf 16846250187) (lf 882806688410271800) (lf 16846250187) (lf 16846250187)) (node (lf 3424565) (lf 9002893903664964468772) (lf 3424565) (lf 3424565))))) (node (node (node (node (lf 1204359) (lf 3195205) (lf 9002983975657512042532) (lf 1204359)) (node (lf 1400997) (lf 1008923973939544080) (lf 115455700910160) (lf 1400997)) (node (lf 121509793800333) (lf 963882483328925760) (lf 121509793800333) (lf 121509793800333)) (node (lf 16980517101) (lf 122608834625596) (lf 16980517101) (lf 16980517101))) (node (node (lf 86321394720901) (lf 3178861) (lf 972868785957175334) (lf 86321394720901)) (node (lf 64324987412517) (lf 123159127375896) (lf 64324987412517) (lf 64324987412517)) (node (lf 64327403610181) (lf 1008926177123582030) (lf 64327403610181) (lf 64327403610181)) (node (lf 13724936101521842143284) (lf 111057654505546) (lf 13724936101521842143284) (lf 13724936101521842143284))) (node (node (lf 5838675991) (lf 981874339434151964) (lf 1098976173398753330) (lf 5838675991)) (node (lf 138001260109979) (lf 981870486714220572) (lf 138001260109979) (lf 138001260109979)) (node (lf 68725718556701) (lf 860278799299035172) (lf 68725718556701) (lf 68725718556701)) (node (lf 139105067180253) (lf 738667311682322444) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 1237135) (lf 15034056867) (lf 111057654333500) (lf 1237135)) (node (lf 47834058006599) (lf 981896881033134132) (lf 47834058006599) (lf 47834058006599)) (node (lf 7047258181) (lf 1062954526560845862) (lf 7047258181) (lf 7047258181)) (node (lf 3457297) (lf 6789167521225479897124) (lf 3457297) (lf 3457297)))) (node (node (node (lf 1351813) (lf 3342667) (lf 801731997163995174) (lf 1351813)) (node (lf 11142328850567594819598) (lf 95663149137944) (lf 9003002015344788996178) (lf 11142328850567594819598)) (node (lf 131405532684431) (lf 9298239982621621616704) (lf 131405532684431) (lf 131405532684431)) (node (lf 16175194347) (lf 134148203995196) (lf 16175194347) (lf 16175194347))) (node (node (lf 5301723143) (lf 3309941) (lf 7969822195638356869162) (lf 5301723143)) (node (lf 101167217918116) (lf 7084360458003596869660) (lf 101167217918116) (lf 101167217918116)) (node (lf 135804250415303) (lf 1080987070501879898) (lf 135804250415303) (lf 135804250415303)) (node (lf 16577880279) (lf 129749620613200) (lf 16577880279) (lf 16577880279))) (node (node (lf 3959660571) (lf 1080959579020197934) (lf 8117450199120411656248) (lf 3959660571)) (node (lf 68723570810909) (lf 1008906383766503470) (lf 68723570810909) (lf 68723570810909)) (node (lf 1008927827197264028) (lf 1004411579561197604) (lf 1008927827197264028) (lf 1008927827197264028)) (node (lf 974959) (lf 801717704855011340) (lf 974959) (lf 974959))) (node (node (lf 15100813457) (lf 1135024764781297750) (lf 120953259130940) (lf 15100813457)) (node (lf 7896134315035445444742) (lf 7084387493895012302902) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 7449944167) (lf 105014769811498) (lf 7449944167) (lf 7449944167)) (node (lf 3522845) (lf 828752495416639524) (lf 3522845) (lf 3522845)))) (node (node (node (lf 13490069637) (lf 3359063) (lf 9002839861568947552294) (lf 13490069637)) (node (lf 1974417) (lf 112162400288792) (lf 1974417) (lf 1974417)) (node (lf 50033618231379) (lf 1135017065582329928) (lf 50033618231379) (lf 50033618231379)) (node (lf 13577380161132323242088) (lf 107759119622212) (lf 13577380161132323242088) (lf 13577380161132323242088))) (node (node (lf 1225023081257508878) (lf 734172510832263184) (lf 909820590197129258) (lf 1225023081257508878)) (node (lf 135802102669479) (lf 7379535384781250838556) (lf 135802102669479) (lf 135802102669479)) (node (lf 1549287205854937160) (lf 765688908842614796) (lf 1549287205854937160) (lf 1549287205854937160)) (node (lf 140753998905528) (lf 990910678095855704) (lf 140753998905528) (lf 140753998905528))) (node (node (lf 1286173) (lf 123158390030390) (lf 972878680488017976) (lf 1286173)) (node (lf 11806208975238779568160) (lf 981880382318870574) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 1013431976714764448) (lf 90166933577764) (lf 1013431976714764448) (lf 1013431976714764448)) (node (lf 1958079) (lf 882782498147827724) (lf 1958079) (lf 1958079))) (node (node (lf 1026919682161262724) (lf 927820693310210064) (lf 990899676335702084) (lf 1026919682161262724)) (node (lf 13490512069) (lf 123157516812342) (lf 13490512069) (lf 13490512069)) (node (lf 1925227) (lf 972882534818578482) (lf 1925227) (lf 1925227)) (node (lf 3309867) (lf 990882084149493796) (lf 3309867) (lf 3309867)))) (node (node (node (lf 13624254603) (lf 3539291) (lf 8707745999584586399782) (lf 13624254603)) (node (lf 133603213615283) (lf 1135012667535654936) (lf 133603213615283) (lf 133603213615283)) (node (lf 1089988771729391762) (lf 981902380201885782) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 16846332147) (lf 1004423676470984774) (lf 16846332147) (lf 16846332147))) (node (node (lf 945853788618670227) (lf 15033720856) (lf 972875381952970802) (lf 945853788618670227)) (node (lf 3825639449) (lf 7600959364060951412764) (lf 3825639449) (lf 3825639449)) (node (lf 138003542139083) (lf 945832893937762316) (lf 138003542139083) (lf 138003542139083)) (node (lf 16846119099) (lf 1098999263142862940) (lf 16846119099) (lf 16846119099))) (node (node (lf 778273) (lf 123158188548160) (lf 891820483057057852) (lf 778273)) (node (lf 1728707) (lf 1008908583192444980) (lf 1728707) (lf 1728707)) (node (lf 1876163) (lf 882796792805621798) (lf 1876163) (lf 1876163)) (node (lf 3162371) (lf 8117540246923703418892) (lf 3162371) (lf 3162371))) (node (node (lf 7046897701) (lf 1008906381753237520) (lf 1098986069003403332) (lf 7046897701)) (node (lf 120410282221707) (lf 123158994042938) (lf 120410282221707) (lf 120410282221707)) (node (lf 1941613) (lf 909832140437930040) (lf 1941613) (lf 1941613)) (node (lf 3359035) (lf 9002902910864219226148) (lf 3359035) (lf 3359035)))))))
set_option maxRecDepth 524288 in
private def p38329 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x102a206c37d081912061bf84808997155426544cd8aaa13322b0c5510ac114562a985148a23154c288450f8aa6143a289c5530a2549861be92608abf15442af455d8aa215722b1c5510ac54d761bd938ea6930dfc9a445958b2a4d72993c1cf264d4a762aa929c82f707540bd52b386aa4aca3d7c8c50f5d4e9e7e084ab1fa54e9632d8fc6a7474e0485184a121014e8601c8386a73f045c9ced323070d1f5646287d490cf1fec44688668ff323143fc528fa51e09ca9cdc21106454e660a78170a72f1a6c1c3909b904a22fa83bd07721354e563f087d2a7271ea445f53918b9e1b6244bc5b1112d4e3e02d85d107894e360ea86f50dde0a32066c0cd019200b21c3c371070d4e2e2c3802303e549760ab925ca7134dcc33653838946125c25591e694bb4e0c1808a5ca70f0c0417a8a28a70b1bcc299872ca70729c417c8bc488ff0dfc23f5381894612ac83c5077892e12ac83b537f892e47a29bec4ab092e47aa9bdc1590186069a3dfc81b0f7d4de60a486ed08be13ca9bbc6f506494d169a28fed09223fc21ccc04107314dd68f984a724854dce320863f0b2d4dc60518178a6df47dc24591eea6db47ec24a923ea6d70dc401c811526460e1a23fc68d08fd4da60a6809d02e14d9e3b6861f0e554d962aa86c30766134284dd09b092a42029b1cedd092a39b28dad1b5092a463a23fc0fd08fd4d861be85fb0b2d4d7e798816320d14d762c3802303e94a8e02192a2864f0d4c193535b807e4d660278060873710441cd5357808a0e6a9aac01b004601829a9d34726994d4600f8060a69f122c24a8d5707c634e29a6c04f03e94d262a9855508f54d1e2e785cb0ec109ce0e68272a35f4d1c2538495235d4d1e9a39348a6971bd41935349a31246bc1f1848b236d4d1e24e849102ce46141f191aca68b129c24a9012a5bf1db496f436d8ee20db29a1c37f08fd297652e82f514e14d0605b823e86530d4c194533f86a61bd4194533da66a4cda99dc1cb00e6082299cc64d0c92165a1c1c37107054cde0e58073041d15963bc8564a66b4a1c3c853338e9e1d1436f53318eca1c5a93ec3750bd249f4995532f806a4ca2996c3530cfe1a0c192532b839601dc10753298b4a0e223ecc5a50bc60dc40e58073006a083c3ec8388904b222c41253278b7201140ef532581da00dc1598497253e4a6408a47a991161ea2991c8270f5720343d553218ea21d142d9866ca63f160c2c28700a63b15ec2be8700a4cf174493344458aa2031c222531b86a21df40e0836ca6331df42b153178ee21cba98ac635069e02dc11e48af919a233c45753138ece0d8a988c3710b4a0e12987c5a30e1a182a986d2870f8d4c2e978876b0ec14c261bd85570aaa0f12982c77d26094c1e03b820c8fd7231c3f553058aa207042b25233a60a478c2d49232a60b168c2d291e4a607165c350862aa60303f424142d3869a0b4a97fc37b00aa03441e252fd85ae499a97dc07f08114be60a8814d08114bde23b8c92a5eb1554936802d0296069a979c80f0fc323543f047b9919e1ee2978c6f10dde165a0f9c1d103e5499e0e89266a5df0d441b652ed83060372975c6f30a661cba974c14109e94b9e31a8664a5cb18d40f1823ea507155c0689282a5c701fc20652e18dda052418a52df8c7e1d8296ec55306a61bfc3b0417b8d1a03f4144417982f206340bd52cb8aee4b2c30552db854212ac96cc0eb022d4b5e18082f9178d0eae2e3804907554b5604185890b0e160c10e815300591b8637a87608dbb1b843a386dca5a7228c3e552d18e16182a967c78110394b362bb92cb913e231c44752c98e1612a434e41d9838e00cc0ec52c78cb64b162f086068f1b4a9c412878d0f9e00ec0e3929ea587071c960c2af03b14afe2f18606a57b1c3430452bb870a182c95cc8211147230c45152b783f6415a95ac2af25571c3434e47d9a5561f62957d2af22794ace363812d05cd4ac60e381d8a55f457c956c3d722e520d641a92ab918e2072954c01d002a0192953c3710b5200e42558388a54b16442be92a3883e0e6a950c49701da045a94fc5ab0566076294ec6c7025a133a94dc11725331f343d3c8ab0f4d4a5e41a88c70f2101ae021839680d301ac0098068a52715442b2460d86fa4a4a304c60d0ad2182294ac5e10c154a4e2fd808708151bf637e8324a523165c328867f0ec14a3e3f588c7116d4a0e32784448e67155c3278448872b0de41ca47318e621d143994007800e000c941528d8aae1112418c88b106149d693a87d8a517231c41a482986f20e6a3c0c781105149c61bc9270a513178c2f08fa4a50f231c3ec4859905620da3c4c78910b100060038001250b170c1d44897883a0e6a3c1c783112d1fbe3c487ee90571e0c41552838bc20fc2940c8391186215a93fc379073149f61f8927b907a1f7a93cc60b24ef20d493ac8c7113d49ce1168f5aa4e316d41cd526f84563d6241ec78d10791fb63f687db91861f6a3cfc8b30f3d49b6093812b005949ae0948125005949a605b80dea4cf016c0fa52658aa60fdc222436586920d92931c18f032e05da930c14d02a2103292fc3db2315495692a925f05220a8c7db525fa1fa0a4c7ed525d8e9a1d1410b8328a4b713b44ce5259a25e196c8985257889631c292ad0f31f8e0a5c894525180864942929c37109420e0a928c4150735) (ReplayFast.packedGroup 6 0x24ca2ec799104d504e0dd9412a8b74fec1b354598086225aa2bd1bd0956461aa2ad32900c1514e0208394a8a31ebc4098366a89f187c33653d38de64f4aa26c501034d512e1d88442a89305442968176a88f0eb41f254458a6a158aa21c1bb0a6e504aa20c45f09dd50fe0d880dea87b0d940b5943b8f7a205aa1cd3ff070d4ec63b793b0a86f0f9c941543584224cfaa0ac13f2829052e0a5814d0059505619b9414a867047409d543182a205da3d1c5db0f4550be0a7933ea85b1d1c3a7872ea8571e644545429815a05e2a13c6bf0ec1509631e8434a8471a1c3b054218c7a08f2a0fc83d0f85507601a8096a83701440315419827e0cbc0b553db867a4f6aa0bc207262950563748316a8271de42b154118b6a49faa07c767281b0d94a05c719281322ac408540782a24f4aa02c7831141500e0218394a8031dbc29a93b4a7ff1f4441353fd8fc21e6a9fdc7b302754fe693582e8a7ef1bfc28a53f58c36165a9f9c5470a254fc645b80b50efd4ef631993bca7df0f9c21553ed86ca4f0406e53eb8c6a4f1c45a86628f7f1efc46853e982921bb418b47bb82d61eec06e53e7829213d29f2c04f03e54bb6976816aa7c7191433653e18b620e4a9efd3c106c94f7608f813aa7b71d9c1b253d98ba20f0a9ebc1410a3a4f5637384f4a7a70fdc28953d187f602229e7c3f725054f360dd85370ac54f2e0ad86ff0a254f261d684428ccf0eb4223875709a1198633387370cc14f1e0d793c58ed20d929e1c52d0ac54f063d08816a76314e49d853bf807e077a9dec0b908694eee4588664a77318a4053842ea76f18cc1cf8436916b206445a53b5837e158a9d9c30106bd4ec60dd85628f671ecc40b53af88be13ca9d6c8410f354eae12d8068a75318f411f47a381be1e8c33247bb8f3e1eea9cdc78910451e1e4498786a6f71b9c279537983764a4a9b7c8250f854d4e217934188520fdc2a05329809601340d3478b8f161f0a448c18b11211e8e3d188b4a64b190c22353198b524e5a989c8930aed4c1e321866ca6070eb426848c38dce230a974c0b901bd4b7e1038316a5b703f4346828aa5a31c5c2d18718a59316bc98152bb86e24aea961c1d126a54ad69c1936ea53f168c96452858b564ad293ec5a325a149a61a9939aa4a7154c9bd48d98a964de246bc6f125bd235603b927c87370df41cd48d3869e4d02467c551263123361a493129193071c99248c786e24ca2462c5e9260d230e2a592e8917b0dcc94248b3806e4a7a446c5ab2585222e01c92da84df0734137436786920d9a11ec34f0479082e0e5820a841f072c107420d839608321fac37507e921f60da9268874b0dcc1d242d5869a0b5211fc34f047d08e61a7823887e30dd41f842d1869a0b42189c34b062508ee1a7823a8413072c1044275839a09d2138c1cd04e10d8e1a4836286c30d241b0435f86920d7a1c2c3710709206e01c925287130dc41c4446f86ee11ba1d3c373074d0ea61b983a888d70ddc235447386ee11ca236c37708d913c62a584f089eb152c27a44358a9e10d2277c54b09dd1f0640d87c09033206c40c47fd90361ff23f4c81b0fd11ed640d87b48f47206c3d1418b911a062a3dec88d0f7921164468844901b223443e47a1911a1e823d9c88d0f65004640680108fa320343e84799901a1e623f9c80d0fe51e2e445878a910f222c4434873911621ca428c88b10a11e5e445879690b7222c42d48b1916622c2421c8b310851f9645987e48fef23143fb4863918a218a455c8cf119921de46788769003233c400488f91aa223a3c7c8d50f1d21d646a887490bf235442f484191aa21023ffc8d50ffd224e45588bc910b22ac4424871915621c2405c8ab1015220e4618882909b230c4264839918620e2404c8c310111e4e461879290db2324436484b9192212a3e2c8c70f891dfe463877e90a7231c429474391b21d0a448c8d70e85223e46987428aef22442bb47c5911e15da3e1c8930aed062e3e1818a8f831f140c5478f8f82062a008c78f00211e2e3c580108f0f1e1c00847858f0a00423bfc77f00214b060e385a325810c661a58318862b0d2c18a431786960c5a27bc54b09ed13ce2a584f2896b153425a44b38a9a12ca25bc54d096d10e62a78438886f153c21b43ef86ea0fba1f9c37507e50fb61ba83ec88e30ddc238489786f2225a9bbc35326ed0e661bc83988acb15442b2436d86a20db29a6c1d126994a8e1bc92a2a6af0de49ab536183a64d829a5c35326954bf62e892fca65717a499552f986fa4be297dc37d25f54c063469300a5c70df4971538f8b4e0762970c34b25c10eae1b983aaa54b010c952406b86f201aa37ec3530df909461ab825083bf073c0ef44498aae1122928c37d24a10e5e1bc83968a1b154c286439386f20e4a207c37d081d10261be8408880f0df420344438aae110a220c5570881111e2ab844685cb0d5417242e986aa0ba2175c35505d511ee1bf847a86570d4c195432586a60c92191c353064507d60e881f483e307440f841f783a207da142c1d505090a260ea828889070dfc241447d86fe11f20f7c1d103dd0f0e1bd83c289a7155426944d18aaa1342267c555099d0b8e1aa82e285cf0d54173428d83aa0a32143c1d5050d0a2e0ea828a843b074c10e43c586f60f121e0c37b07810ef61bd83bc877f0dec1df440b86fa)) (q (ReplayFast.packedGroup 6 0x16741508d8e9b3711bc6cbc789105d364e2a780c10315363e33a826a90b7216c3e74d8b8bde4b8a6c1c3df073135f60318d71803a02ba68fc389299a209a569c05100cd1c263e387cf0f964a2c3cb88a307e2024c22786068b7f1f3c3cb80968527170c1d2423b9b1608ec1498da3095635f438485b11b3e53942df8d9b0f96228c5698d1f0b56336e32d8606921b13e4971470984760a4c6d184ab1afa128c4648d92852708eca7f8ad31a3e00dc149828f0eaa1d340c9819b121a1c246cb84a71afa16d42df87cf0f52043c0b2851b19b64944289856315511c266b88d830da61c226c1cd71047615e42da85af1b3635f46cf84951b1e360c2df87cf104a2b4c68f80372621360e1e383cd1b06361e25c8d7580a20f0a384c23b15a60a4c6ba87089af301dc2f483f29aeb23246b8d4ff05260a3c4868ad31a3e00dc2df87cf0f52043c11d8d93094235f4a859500921b08ec5698d1f006e04244868d93093a12846cb8d7d0b7e542c2da80410f9e336c1cd87971b0e35b603a8096921b1b4c11d8ad3052635d409c8d93297e1c266be84951b1e53f415f423ba9fe16fc3e6889305260a3c5698d1f006e1f3c3d481170e1235b46d1890d1b3e53943e588a3047635e419e860a9adb08ec149828f29ea1a7419e8d78921b2b4c68f803729fe0a4c147890d1b2e16fc3e787a9022e08ec1a987271af23316197833d18151c2656987091a3d2436a7f8ad31a3e00dc149828f0b7e1f3c3d49503022d16fe5698d1f006e16fc384c5a11b3516fe5698d1f05260a3c9584311904a0e22135c4a30d3508ee6bc83530326066c1a895091ae2543c66d817102c62b741878d6d044654246b883510326066ca87817106a6336c0b18add061e0c441aa8ad504d62b4c68f8d9b0b420a4c147803725621f344058345121a0d5c55987c7038e33141a38d9f29ca1c243e285bf0b8208eaa87d5091ae25444187950eaa232b4c1498d1f1b361684147803725621f34405835306a20d045f7810914cd543e1108d6caa1716d49515509aa16368c5698d1f1b360a4c15c9508aa1b1064057550b95a6347c6cd85a105260a3c01b92b10f9a224c3e787a90d2253d416294fd1b1e4a8424b8163250a336c1178d9eaa1307fc6ba55078e9a1d6c36c5505884220a2a81c1671af1540666d81631af153d633a94f51ae153fe07680eb1b1e35c4a7ec35306aa53ee07e868d051953e62f7862aa9ef010c41454f586a60d543378673051a03f46c754e58bc653946b654f388420e5aa78c003000a083c3f68274a9df1f3c3cb80928e8713e42a2423b84761fa43a14ad384562b4a9c9c11527261a6a569ccdb05261d541a9874d0326066c116821f1b3e35e40b88d6d02c653bc5698d75057a0adc6d1872b1ae21c341878ae8a9df35e46cf82930eaa0d4c3a6835115ba0c3c6b882bb1b461cac3868afa95a70bd46bc82930eaa0d4c3a6835515a60c3c1988d7115b60aec39554ed8d060a1aa75c32f170153a6a158096a9cf01cc04b54e586a60d5c2ef85e1043a021c6c354e3861e53862f19336a9bf1e4c3e5486790ce526aa6ec6810e4e1abaa6dcabf157a0cc456854c98b6210741c954c58b6a0e62a61c67b01e611baa5fc5b511930f8c1cc429386a60d541a894c9298a347c1498d71050e05eca5f86831b1e2db46d188c90602530aa6cc69b16eb224c3e64293a98a347c1aa8351052653246bc835506a22db41a98b6b0eaa1d341878331065e35b45ba8abb04461cbc29d8b6ea98b53241a9835529ae35c4a628b6b043e35e41878d6ca9af0d4c1aa8287050a15f4a6ac01703bd53261aa835106165322a69c6750d35534634d94cf918253363e892b0a99353141a894c91ae9532e17a8b86a9930bd417c8a44a98f0d541a8830a85270a4ca6154c5a97e35c41aa8351052a530e1858d74a98300fc2db81dea97f0d4c1aa8287050a15f4341801703be368c1598d1ea97b0d541ab94bb809e07baa5cc34b0dd2223aa3fc191033251fa5bcd4b917060cc45bc54b9866a0cec5f553ed8ed206d49f654b798d2314c2278a08a96b2b045cc833716f111e623c84d2a8471a2ca1154b38dd21c62a58c779276952be0df8564a95b065c28a542581825092a55c0a5036e05daa54c15b0dfe1442062c7750db5030e06180c50059527e3ba949ea88b1dbca2254a7a7820d9aa52c13f29471ba418a54a18a6a5282467c1c1119d52863b786290e5d527e0dd8560a93b06fc949549b8d6a048c16a48038ff2200aa4cc5ad070d09e6935802d04f20b9aa4bc27d064d525628e851b1965524e09684d2a92303ec07b81a6a91f06cc19d876705fa0d8aa46c353029e069aa45c14f0651522632780d1088d4f4606593d0a8e7048ca394317862e20064008810847b4bcc11e53e78dda4f9aa43c14f26954bb60d687a10f7a4bb2a1ac14f28691fee108832885a7048c35a818b0ff60b4aa41d48302aa0a12a41c17b29060a1aa42c6e70e31520e3458510a903078413182eaa8ff02b40b8547d84ca4b82a3dc265062951de0919476a8f304b426854778a9a0d2c35a826505a61ff63fe8742a8eb0dfc1be850ea8e71ad4169547187ee51b2a37c1230d6a2242a36c7450e9251ae289946983324a323dfc7bf02d5519e0a084f2a8cb06642894435886e10d42e1941f07e5050e0a18314a8c700d4a30c38528bf) (q (ReplayFast.packedGroup 6 0x1cbc71b8ef9032a06740ba81670c5228c2ae2c7530e961aa439655c3946e2aa428e8aacab83146455055bf895e3a0aadec0c1284156ee310866cab730f84ac755b78aa2155455355b5807608ac6b055b38aa2155464055b18956125478695afab3e3b4aad6c7690c6606d422795aba7760d9aad4c76906c14eee9dd8814ab4f502438b55a5889e3262ad1c74b2b231d6436b488b9a22222c68384a1007256442cf8387104e1f44674822d19b2539615694e49117222c68855a18956125468e8d012b3f1a049a4559982e214fa445d5910b3e5664672959f19d2222c66c803b2b420ae468e84ab070e209c3e8888cab4333a444586d30589222e14782bd056e34746708039095619d40758387103a209c41187eb0f56222aacfd59b19b200ecacd8cd92b32339467495910b3e15542a982ad0da6347425593970ce619d46808ce12b3b0dfc980559b8b664efaaccc1ff045a3362acbccf326ba3372acac5530aae564e2f78406ab2315542ab83c7079a33ccac7c051077d563637f815b0651562e19e833714cd50363b386e72819562619682a125c14f6602d93d8ab0f1dcc36f46e18eda1b82ac2c7752769560e2ce826aaa5f01d4a97558184ea1fb4a70557f8aea11c2384c0750bc21c223cac1170f4e1e52abec11708e2214c3d254d98566071ca6c557b8ee655e636b95778eae19b2abad2cd19b555ce2738564aae30ac40b192a0aadf1bcc286556d8e1e2c9294dc2ad02c64a6c958556b8bde102aab4c6bb0995559e0e388b2aacb1dcc336556380ea024aab0c53d02a2151aaafc1510a29556e03a955aaabb057c2a2555b8bc20fc2aacc2b12556058c45f87a92541555e16b81f4aaab0b5c14455538d5a1caaaa8c085010e0ca2a49c6c72925553e02883c4aa9b01d42f0927907e1551e9588343101320243e55543842e055c19154dd81e60a5c13a94dd256154ee01b830f01d6083c3ee92870fde1f1c13a856b256154de01d85ad0711222e449827511160cdc34e55318b5a539601d92b0a9bb1fac3e3543da7b61e3c4074dc3835e50f2188c31111652aee3f98abb1b853c263938ecf8b5e1aba6e1c23b03f638ca55dc7f304762aec5b5c1fb1a192aee3f98b81157600dc6e78297045e398c2d392b10f8e4a1c3f5953b01d608ec18785e31b8609ba55dc03b0b5a2aec14782bf058a4ac43e7882516d60e2425086d31bbd2dae5b58d4c9bdb003413a4b6b807616b414792b10f8e1fac943823b01d62dac187826f04ea15d46e1c1e304152dae11084a116d535361478d1f8b5a33f601d8d1e95772aec1a98351055a2df45c3832f158e02b45cd4abb957612ac2508ded1bbe550c3698dc69667178c3054abb84760d5414b8b330956128467e82cb157602b45b74d198b5e537267ec2211b86369c5b5c6d31b712cce14b823b06a60d541ab8b328fe72e046938d3519aa33f469687f316d612ac2508d191ad12dae69882991a6a08ec1a9835506ae35346918b33861e2ccc0f18b6a9a9b34c414c80eb1d9d1fce69387f30589243620c890c900f1fac40347f39a5a1fcc2508d198da6354a3f9c0eb051e1fcc2ba856b1a32551c69847f39a620a3c0758ecf1a460c3c01c82750fe63532767d5312a6e358c2ef85a52a8d353641388c71a3133f666a8d2705da34c415f829104760b2c1a9835516d60c3c1108d2295770d4c1aa835116d62db41978aba97832b5c5e3832f17812e06a7e8ecf1e1233f469a8cd51a9a2e0414794e51db212541178d310442348c6b185e32a8f00e41a983510712209c41087ab1146045c305833d2a130cdc5f754e59d9e33f466a8d191d9e53f467e8d4d1e1233545c0828f1a6a552c9558d30a9af1dfc3d24b81a9fa0d4c1aa8285050e03a43418b809a27551c453860a970335a46a68d351a62344c5c08d19845e358a689c7550e9a08bc3954cfd99fa535a5c0c4ab00720d4c1a882b10e1a4aac5c08b8b117e0cbca724cfd9a32344c78494fd2a120a3c67e822b19ce4aacaa5d547117d33f61158cfc9a333464a9fc35306aa1a0c15d82869a2708b41158d12aa6b0adca6b4f099d9e3c242d48d352a1308ac6754f099d9e3c24a848d691a3308ac68c55098b3e0d4c1aa8683050e0aec6ae4f0984c634d4a8482bb1cd13b3e0eb8e5d2a6a53f411d81c91d9e54fc11d8f092a7a55260fc8e0caa8f20949534d7d807a35f2aa2c017004a02baaa1c1f904753b660748ed8aa8319cc34d553f85665366a6c88b2aa7b0d4c1aa868305720a1aa6cc673092e5362a9dc2211b594aae24b8673255554e60fc8df4aa6f0d4c1ab807caa6b07ec11d431186221f3a6c5c41b1b1554ce01e80e500c554c61a983570be201f2a97c4ed07e554b69698606822b04e408a552b814e0982a78c30f29e1216642c83f0aa5319b41305527a9c654963ef879729cd548e40f95218f061772a8fc681268554761878dacaa371a042cb55198b16087276cc0ed06a60d54a7e828d0d063b62723c07300ea36b4a808e46906320c43e14a5994ce0bd452c4e5d9cba16842cf8d349cbb39742d68d5caa2f160c315423ba97a08eaa8ac70f0d39544e27c847aaa231e44048550f904a0e12a84c35306aa39a4a768dce80fb01f410e550380e6024aa80c35306ae53fe2fd8087043953d62f187c4a9cb1ea408b52e38bd20fc26d1c0171051367e2c2828c9b1f) (ReplayFast.packedGroup 6 0x3a0e01c84ab070d332e01b829d0b4208cc6c28ccb2b2e09046d9807325621f1c94387eb041a15d46674ccb807a36142e0c04f2c1501ae2de930900d515c69848cca80d717142e1806b051e16f46c285c11e0e4efca60857d1c6e0aac150960f0ae204c22e0c29d054e04c42e0960e8ae3361409ac2d70512007caab41318aaa155c098406b8b8617142de81351cfe01ac74185711b0a3af61f180411cc139de24b869a9bd30c140fa45718aaa155c1ee83bc8acf0af4993406b8b86171403584ab092a15c471b406b80d6170c2e281351cfe159c3698e36999f0b2416b8dd501d609ca2b3c0390ace15bc2eb9396826b1d6426a874b026a1b5a665cd850b83013caab41358b86171409a8571ab3e02f209ac1350aa22ec42b8813500d6170c2e28567057a3c1c07680372bae01046c28e1f009e4a6c03080e52b2d15ce3ae874b0cd915c674183d9026a159c2b88de90ace15bc2a880ed00720e1c40e882710a61eac238811717621aa4a4a45718aa2154c0768039070e209c3d5811702be333c5d841358b8617142518e370b861714acf848b017904c66ea935d1ae501ae03587590e961b7a05ec5550aae36449ae8e7680d71d2c3ac86d92c26170c2e2960f2c2e3a0cae485c31d1639dcb0a806b01da332c26a85c10ace15bc2b885730a923af41e3838726d6207441381350262214c3d5847108de045c25b814110d21f0405e961b05765842b0dc557174d58662db82bb277d585e3a58759297e1b62b0ac5c30b8a125424b8e83297e38da035c06b006e3c1a035c02f0b8a170c7458d85009e00c401c95971d0616e41f1806b014e0192b09c5c50b863a2c6c281a30eb20b9c2de934cac2307fc783560f8aaa155c6fe935d1aed565e2aa85572b2d3c1e2aa85571e0d58362aa85572b1d582e07280609117222c677560985ae0a1aa79c5b1008653cab03c5530aae01fc20756058cb632fab01c5530aae105497d4895912a1772b00c3d3079a3962affc781075553d60e5859b29e957f675284ed1dad57ee0b48096abf3196c65855f78a3a32b2afac59b006a0e1441088a319b63ab234ac70b0d2957ce41387992a0557c60458230a5a71824969938eabdf0abc68855ed8b722322af5c433074557a61c495e7a8ba025aaf2c59b1d8638dcaf1d2c72bc310cc44f95dfa516556aaeed5d71a7d573632d85dca8b3057ca2c55bf861e5602adcc21f065156662cf9598ab631d2c3ac86d8ab330e141e683d907ae39d47458eb2ab2b0f1c2744f078b8a170c690935d1a7d3be61ec83849dd351741c244698efe11a43e24ed38cb6322a75ec5510aaa13a2750c7ad02753a2e2aa85572b713a0e2aa85570b8a170c6c0935d1c8939fe2aa85571b2a4d7473d4e61809e019a71bc5550aae36949ae8e8a9bd315542ab85c50b8636649ae8e7e9ac3575c73b4d118b42076231bc4172b2910e6a73945d118d0e862a8855308461c9c2a140bf9d7a02fc21c8ef8817f0e847748de9017e3984acf8ed32b5e3a8431b95d71d0518de25784330c6d333e35485409467542c423c551032a06742a995988c6f15442aa8557193110e66f480bf1cc2567c76985510aaa12441d08ee92bae3a0c1f5c4af19510e8605f8e61297e37a205fd5b1074238dc05f43a18b4a16b4783822d1ac102fe05f95cd2bb60e1c1d0881c87d3106497d43a38092171c1d443a19bd215442aa959f1da60ddc2a98557195a32a464a89b108ca118c51985530aae0e8c1d0877f0f8a01b41f585df081e3a8205fd5cd070e209c3cc881d1bd2567c7698377017e333c2a885550a92154c2ab8ee9195a32a464a89b1023e119423184af017a04dcadf85830b7a1f141f486371d4210e4207884700da01fc3e08d110282025aaedc55118b557362a88555078e57342748ee8aa0b010c2d895049bd337a4730874b0eb21b5c786c5510aaa3c323c2c7852b6b20e4aad4f0d87c613a26f4cf0d095637a471bc0352b6a34426f4cf0d0b520e2441188931bd219cc34d82b11c6d37a678685a90712208c44985550aa63b4c1bf93011bd219d42d482a10d354c260289308abb31d4c3a585510aa6107c395853cabaf15542ab95d6ab9b57341e58e82abaf01441ef83beabab162c24155bf8aaa155c774954f2b7d574e2a88cb2aba3154c2ab95c1810e17ec20755b78d060a2aad7c4112b8d5166381854094670f8474140bfab6e02fcae88ed2817f5164ae08a331a22107c05f95b11cc128ce2a993490aaa11f43408f0d08fe37a415080e90afa1544ae08a330e0615040af95af1dd200c408787a710464a9c4648e60ab5f573cad795b72ba357442a88553155157462a8845f1541573e26a95a2ab9b15542ab83c72b1d516651987032b8215442a9853c946728cca2c95c12b6e1d4c3a585510aa614f45488a8d08be3b4c9a486810e55571e2a985570812101c00a857b105128cea2c95c10eba1d2c2ab95c70a763af433680bf2b62398420f84111a223a84ae68a3302c638daae6c55108663a0c555844b07be2a1a05fc551154102f605e80bf0efd5166ae68a972b9a57043938f0d2b9e516473084ab1519573e71b8195033a34440b8816314615736ae0841d0846398468895c70a7656c471b81631469571e2a88aacab83571c77c85510aa6570455455cba8121c52ae3c5512b8e2ab2ae4c5550aa65672ae3c7530e96)))) (q (q (ReplayFast.packedGroup 6 0x84c05e83cd0aee4dac4608da50ae236540d187590da635dc17482f114c115de2bb8d910c0a19ec6b988c11b4a084c2b88d9503461d645ed86d31aee0ba40ff82f91a420aec5b846059182369410980bd10ce36041e680390b3e0e1c41387ab199615c46ca81a30e9615440ca87590aa622cc08b815f0c0a366436985411aee0ba435492ef29962dc2459c213017a219c6c083cd0072167c1c38ccb104e1eac2a8855317b604440af8605116615046cc4bdb918236942b88d950da60bfc6bb48b38e06084c05e88671b020f3401c859f070e20744608da51042228c3028d9911661c9c6c492951b41181610985510c0a31e2460c213017a219c6c083cd0072167c1c38823112615dc6c886730d360ac46bd48b3817a0dcc03595d10c6e35bca7a8da08c0b084c05e88671b020f3401c859f070e2074429928b0aee364466586051b1213b4238857511660fb2302c2130aee36444338d81007202f41e6859f070e20749458853104e1e6446088211146106cb038d8d1b42177c32d86050e2235ea460cccb19ba05945ed88c11b112f6e276957f2a5d2306ae894e71add219e2b88d95297e15dc6c882130ae2365405e85571b4a16743398d8d07a2219c6c4843307c6313a433c0bd06e601acae895c71ade104c0e58da10bc655d22bbc2130ae202f40d185550eb2154c2ab837f08ba4c041758d8d2b3e4d2423e95b10b160094176840f1b1210cc6488bdb0d6a048c43384b48ae315c446085771b01230601c859f0ae202f41e9855504260e1c4118893118236442578c56918315542a988c0999715542a980ed01d63644ace8d7291830dfc980959f1ae6363c6d245958cb610cc65145718b2a362405e82130ae122ce2198d8c8b2b02f426a839d0b2a56bc1f24595817a13541ce821307ca36642a88195033a580c66e817302ca2c822bbc04109aa1d2c3ac94110dad15c62a885571b1a10cc64a456781d619d49478d8e8623071c459930d1189089e0f782410651084e188959f0426089c25084951d921b4c0ff8e06844f0c44acf8213044e39542458e590da607fc6fc4311842616840e38227017a0dcc03585550aa6155c1888d811cda0acc24b8e5506fe4c0423e93491ba603a4012801f0b0a19bc2c5840f1c964d3416481f304e61fbc2bb82410bd236c2188c213006e168411380bd0aaa154c25583cd26c636941bf930108fa4d246f780e9003e1614337829d062209cc16481f48623543c3f84213844e0c4410985671a7212ac6b545678aaa154cad8857109564d8c2b38da48ae315542a98d811caa159e23e9349002e007c2c2857d1bd2077a109c311044e02f40d1819d0eb2567c72a8d511b220f340e78567007e013cb0c80ff05ce16540f7802d042608ac1168db72b423b5c2f195f48acf567c25086d31d910c461138495092e03b469c8d811cda09ae0e7845d034606743ac803f009e3c1cb0c94c11c360b9c6e980ff051e16540f7867b005a084c115822d1b6233bcadf8e66844f089c2be85b50b724d241358d6b092e3542135c0bd044e15f49a485b504d616c4aec95af1182125c2b84227817a23241cc8041044e225c95195af0ace0c4466584a309162304acf85709997168474c8d071d66578c77748c18b4234047498ead2bc63b5a2b3c8c911821d2c3ac85670dbd23063a588c92b2115c67548d1d2bca3c42188d34f1aae3544251959f1ad509ae1358f01092e3b32135c4a909223b72113c2272b3e09ac78084a31dc509ae254849d1de9089e113849d09223b22113cecd09163b8a098c5510aaa565205ec26b1cea09ac70f826b044e0c44acb803102c602f469f9619045a04c4743821f2a4e36ca05ec26b044e15c42c285a101790c4613585710b0608acb038d3f1ce216841178e87258e22a43e88037055a4ac205ec311006e4a6cacf80bd092a122c7228e7f0da6585a188c5550aa603a40768483017909ae2aa855726ba36341358d210622196c1168da08623155c2aa935d2bae36047458e7f094258341e3859f00720e1c40f878300d61772135c2272b3e02f407685570aaa4d74aeb8d811d1639fc250960d078e167c01c83871b1a2084451881d0ae2160c1359597253635ea135c1c72516167c1b8806b2c0e36241108d6f0bd201dc3e283f308c613b4ad98d9908464b1c6d042278ae2161c3a587591c6e09ac1138e8b0dad09ae2aa85530ce619d405e93010261089e6c28e37044e34fc159859d0622391475e8e7f04d6230445dc7d12acd0c4601b81c709560c42113cd85009e38dc2ce85710af201ac01f93bf051e332cb0782b7026219d407588bb1c3e39141b880390956089c40e9397070d089e0e687eb0f8a09d41878db32ba2089c73885e11d0d22ee2b885791b0a4efc15b813101d619d41478e1f1d7a39fc6c788b711761fac4518275199e0c3c6d94ccb851e38dc2ce82ed0586572405e83770ce6125c34d88b71176228c70f8ccb199f57441138e711d0e17849874ccb80d636cca7a822d1d0d15c63a587592612332c0988571199e34fcb0c86d8a72f0f1c0334ccf999604c42b881ff2c1d0456076848b0229332e9848d85009e068c3ac826319960b9c0fa4ccba61236149a693e5199634fc7838e37054236147838e370b3a00fc0278067078e333a783c2bd2981333e6c28675199e1fc43f58825116e09ac73f8ebd1c8a) (q (ReplayFast.packedGroup 6 0x553c1f24d999b3256c2b13c5850b161942b12c18f099d201e4038342ac470b9c172812903e558763a887570506587417556218b1a1942b0fc4e7293958760cb832aac3707440ea82e49a43192c690561784fe0c9ab0ac5372769584e26784cb02560f02b08c37f06f6132ab07c1d506fe1a342cb560d8562407ab03c2a11f71581693684d0ac070a0c347560183c641da421c4d11086132a901d22723ba0f3490155fd8a2a065c26943138dd20c4aafdd16322920f3489c4d999b3247fc1e891d0abeb05442988512abcb009400f80d2abc709dc95955db825a0baaa22c1c1288912d609184b4959f578caed8aceabc7041c0848bb2abb7042c59148658e921d5c43255d98e921d5c18486d8ab8f0c1c36c55bf80a2110aad9c3c91fe51ff61a686b50ffa526a9a7c45f096921a66d0900a90cb139c36b4843824e12023dac11d073e1ad425b886510d2210c3da934f02fa04eaad8cd9923c936866d08feaab5f065c1754fb58a2614340aa93429b2b36547da42d58ff20b52ad0c44b1855565e07c81a68e0b1c14447559582b6054c2405591825a0ba2abfc4e30dbd55d600f8062aae3063c2685559835e0cf4466555390ee2042aa4d491090154ee3a887492aa53ffe02b81f49f6b3ffc1508fb4aa5f4b6c175550f80b607caa7bc05909820f0a394c7510e9214d439454f5802a007403354e58da616eaa6ec04f009a0baa04cc39f096d025604c80030129535e1278650a997535c08b54b7836e05c2a52c039095619d498c54a180a20f02a3cc67501d609d2a24c117001a025aa0cc0eb0b2935be2288d6ea82319eca6e5407853254ea169c54d05a54aee2d292ba9b4706d46d152c78b4e4b1a9f5c0732bf51a562d186949df300d477c52ab85624aaa94dc03325354f6e2d1955899b7166c66d53d3836250ca9e1c76927d54b0ea5e92c2890b167c24245678542159a370c3530dc14ede0189570a76700d41c4539f8b4a4a529abc59b258d364e1a78d92a69f112c9db534983624eca972c34f25c9444e2d6911288f31afc23c532f866e5292980c6f529414bce0dd93c2a5b306bc9ed52a383765122947c52f27a5483e2989406a4130dc499748c583962312889c03b07093bd677a911312de0cbc493511386620cf44844ef592c6261419b890a9dc70f441eb8fe699fb16b42538cfc9d9301cc2f1820c9d5313e42064e9d87f6032c2214e7f8d8e51e2738c2112b19285650a94b69c6f1d5c3a8868f26e5288e02c83be942b285422684511945285650a844b1445381e2f9840e9bd314c42404ddd8b920f0202ac055034d36de5078451191536ce6358cb309ba2ab26d2c2ad05323ee26d1c35f25e6234a6d0c3cd07ae3fe26cccd99079a0f249184d99a41e0f5c9044d95853a0acc8894d91847607ecaa44d8da8460a2a6c4c557018e069a47ec1d106f6174497848fb91f623f42cb4d85835e06d40d989d09af7220c42b4abf957e35ec5c3810714ed35ee086810914892afe5168abf02162bc26bbc32d065e2b326b9c5fb010e14ec299840c9adf02e440b87a101bd3486323859699cb14a41fb94710ac606340c885130ea24a32670c1c10efa158266ec0850a02103266cc76b0dad333e0dc92ee84d7122c25184a104d639b2665c1af2831328623e857d1b4528ce2dc935691833aa4ae88dc48b2b19d4139457185660a846944485879a4e82113c0bd032a067411385710b2a12146838213118205cc77181650aa22c82460c75d0e96155cad78a33083a3a64777866d19423aca242c5712b3e02f43ae874b0aae12144608ecd2b5e28cc20e82131d263b5c3368ead194310cc32d8c96918302f425785510aaa084c6544485817a230424284af0aa2155465448c18a2e1654acf8551032a06746808165042605cc59045958ae216d4acf88c1017a542c2ca94f697b716d4a7b4595ac061d743a585550aae108433685951d6e3b3474e8efd16e3196c21984af193516563ae874b0cda15442ab8b712bfa2f6c74985951d592f6e2aa84af090a13b4655865b1d1d2dc65b8875d0e9619b42a885531dae58147564b718aaa154c2578485194d23062b8950b2c06567c11380bd0aa6155c74c8ee31d9213b4a8285731dde3acc32d8433194122ce25794c290cf0ae414445c181d60a749b545718426089c05e9601073a0f94aed426bab3e3952113c2272b3e15c42e094bf1caa03b413545c1844e084c2e088670b4200dcacf94bf1caa386c67780ed2535219ea5f8d38844f02f42cf83cd0b82089c45981ff10ce34cc66c803102c6084c07682a5273d219e05e83cd0b3e084c01c80ed070e207441387eb0f562304a609619051e37344338ce0918303b433d829526d60be413948b38da6089c2e080bd079a167c3a9819d19ca00c410980ed070e209c3d588b31a5e16dc6f98163022e0a3c14c81df1b92005c34195b9051522ce2e08ce50062167c109822701da4a6c6f9486782c6045a113c5c1017a0f342cf959f0ae234040188213070e207441392870fa2219c703859f2b3e089c6a894e51c55089e15e8227045a087c6ee8ed71c56538c6db4867806202f41e6859f04260e1c41387ab03fe3544a609619051e38ac6ee816325b118163028d29055a3732302c29d053234ca113c753033a1a0c16b8289050e007c11345c18ae215de01e85c08ae3332c4338d810b3e) (ReplayFast.packedGroup 6 0x46611380be82271dd4949400582320014089446186ee0fc441f883d002211843e1570daac252dc2a3567986f65c32a4bc08729fe525c0164b3186622cc2b26d6792c99093e12796eaae2b31ac60b833d16095c4e2ed8660ae2344e41ec9162abf757ec89a91410792453277cc59f1df14aae2d192aaa7b700c49ed56df842e5b7aa6bc5f529ad5ae62d696b8acd306c4b34561f8eea587aac8c6c72b21543e2e8950e88f3049c23c446986ee11a23d1c4510f455a1629d9428a56f45cc95b8fca8a7314e4b42509fa13e07fc0fe8f96a13f406c0fc909eae1f41e40fc8feeae1b17242cb570ba2c6414c0fd8fc6ae134ae49d055f3abe60e12b83c1fd03fe3e6282fd05f03f63f4a8bbd05922ee07ec7e6453984be14e2b62c017003e019a29cc7510e9214e4b625705ac7a08c2b81c2030faa204ab80cc2518020cbc58956ff8be6101ab7ec1fb1ee95bee8368fe303f64712b16d62d2539472eb7d91cb07a64782b7dc3d907964812b7ac0190042019ab6ed1b907ae461ab4dc1fb24814dd69ba8d1f23e537760288ddca44f0f2c1ec83d524094236803908d03f6489a29cc5390eae5a82b37c3ad1cfd588625092b49ed746e483381fb1fb914e6354822d0bd65884a7a966f28021d443a4872d0a56103429c96f704aa5bac0728703051e0c1427196dd2b1e5bec6cc8f6b10d216acb6995310f9a224c255869e9ed75a6cb7a96e507920f5c0b18f6aadf71d443a4872d28025b74295962708f65bacb0056dd8c9635d4b20566f8c52096c3a887490e5a5bdc12a96eb2c4253d42f585ff05da18b4274966f0a66103462496dd1846322c33181b315255b7663c92572c8212e4b6e5257a4ae322ab37d621060a1d443a4872d2dee0954176862d0bfe096cb7c96392dd6088cb378c8b0cc6308ab37cc7901c6039c162966f0d1a5b76b6e83d709564902b7cca87160a042462d56f1a0ca5bc47ed56f78082225ab7ad6d92de70f241eb919696eb2dd434f56f183f6469ab77c5b107311ece09d87b306bd5bb62e4843b29415bae02796b4add3220c41056e7810a141c0ae569bad362bf256ccad903c62adab72c1631e515b8e24b8f60ac43139cb1056e196862d2c1978ab6a48312549205653a18e0c448c056218d5208b407380e307c2017c02e87510e9218a412a872d2c420b14b1d93692ca6110c202853eaca71d4411182552c42017c073805d01c608b4162963b2dbe594cb13830505195b7e0ab8328adbb41dcb5396db83f64df48ff56ad89565ab2b6bd06f20ee12acb6b96a6a0df471c83781fb1fc95b668308fd52daf07ec8c556d5a3fe07ec84056d39fd641d40fd91e09e533ca478c81fb1ec942a6926902303f642a283dd07b1fe207ec8fc56d1865e2ffab67c0c125c95b362e581f0a5c74b8cb4656cb97960be453d56c9823a047c5f156c782c6549a331c6632d195b16354872aa9af172ca6b56c386020bd453144b3823e12ca971c8b52d0d48fe9e28663916a198a7d6c07725c53ea6245849d247d3e8e7d68fa309263ea2b37c7510e921cb4162966f0a7d50e6a9885ad007650e2b60c5a9204d5afe076849526d55af6a9893ff222559beac6966ead770b1c16b82c4ad7316942cf9024a02b125480a56b78b42169c2d691fcad6b172c0f956b38b9609240f956b18ce64c62b57c4c50a2945c6b5784ab092a45c2b57d145092e44eab56c495202d5aae339869cad5320d41f856a79fda125c7fb56a598c613645435699865e5a62b51cc1306022a02b50c6a919b158065e88c432c022d42b1dc1d52c75584e6ee9613003e1202b4fc03909564c62b31c68d2cc559ee2498d1eac7359ecb1c569d8ea21d2439753bb8ed24eec9e3569b9626112c5845699827e370a89ad5fb07ae0f4489a5697a4b244a2b4ac6ed09e95a4e3af875d2c6f524423e56138eae1724b099636ad2306cc543568f836623faaa4c75f0eba5522ad0cc172b4230eab46c76906cd198e3b48662ad172f9c17b8aaaad13065c04456878ed2197ab42c7490eae5a0e35486d8ad030fdc221567f8ed2197cb3ec8b5278959ee0d981af146d59e6b3c8331067a2b92b3ccc0f065e2cbab3bc0a7085159d6108948aace71b9c0a0851d09e559c62be828aacdf594c14653f382aa4fcab36c33517d94d969b2859695f70ccc19a8afaacd700f40575669836606ac4f756678bd618aa877d0ef053a3efab32c6250b2d58eeb29802caa771d44b1d861f2a764dcab31c0fd090158be13b962f064d55c6ab89292acc300f4031565f8ea21d24395565da5b64a72b2dc019004e02ba6b8c0131ae157f63a887572bf95966543844b153d595e194828aacab09dcaa156538ebe1d7407a9596aca3085c044564f84ca2f62b10c37b2c41593657b8bf1066e30f2b25cb152c930cc457042d1823a0b4256fc33115bd591e2e483c4ac8b1d443a486d30e55590e3418288ac430df4b109641818e110ab1fc751064e58f62fa821cac6f17241de4c3f8af258da5f9cc3f15f20cdc5f9563b8d4a4d9ab02d6112c092ba6196833906762ba2b1cca7b03562bdab1bc57b0ca158862c39620ac671d7c3a8875d0e9258ca03dc5f3081501e603d8079034d58d6009801501a558ce9a381f6ac6328dc0868a52ac5f065c173562d825a583c17547298c3a1ca2b15c04d025d58a6083810b15b156c61f18424aa9f))) (q (ReplayFast.packedGroup 6 0x127c71f8386990b16cc7878599202620743c082931909404e88993a1094a3562642c5b31e1e152c6428d3d1cfa444c2528823110a14843878e1c990b1664787976f0b665e24bc68c85202600ec9cd822f19fd404e809972d1a9d5e361178d04af17153463a57898b323c3cbb785b3006a4e6c1c288270fa238bc64297879a9e57bc7144e2f9aaa57bc7174c85897215f42bc9343003e0f841e14189aeda1164787857d0b32153c0c48c85006a5dbc9cd8385103a207c3c0928b10960a4cbc284530cb65e242d98d4f1a7a350cbc38d54af133b547428ea31dda5e1e27c84b908f5321622c8f0f0b323214249972da5fa1e2441193a0990b1164787976d031232142bd85990a9e152cb9685b30846353c4868d432ede3554bc38d3d052620b43c08839103a0fbc0018384af0f153425c84ab18e95cb622c8f0f2eda145c2be85990a9e1534b9682932ede12ac953881f1096114c32d8ed51dda3a1425c847b195214a463a576f8a9a127c71f93a0ae5b15ec2cc854f0a9620b43c0884d1072207422983850cb6000c1f7972c990b153c66b85b31a2a196c2298c4d9096207c9534189aeda116478781d70b765e1c28b976f0c4e166401d8385104e1f442ff873d02fe062439c854d0c4a54c406c82af0f3a1e7c45588150e320d946468c27189a321427093048a67152c29993b1190d5e1e2cc8f0f00764e6c1c2881d104e1e0494587d1052657bcbc28e21082e153c2a5854d1c52387427c8c4718de0eb463f57858a9e152cbc457818cea0a7c138577d9a1e08a46e0576d88b23c3c2cc976d09564e8440e88232516214c44283ed25fa3a2474f8ed11dee13e42a7854b0a9a31646498ca7195a0eb427083e49d13152c744576daeda5dc688988bb104d4e6e249939aaedb3c142d98d5ea7370e1c9cd92fcae5b3bec68a8ea3121a3b5297ec54b0a9a19cc2354f0f8af2152c2a683c71e1e0f5c1ea83c91dce3a046ba84b91da2124c339846b0f12208c9534f0f878e397c1e88e4307b6395c2bc8d750972394c2cc8051078e577c69b84970ce6152c2a6846b10a622dc785c2b30d3535f60728d7c9af7152c2a68673091e3c2c6bd846a9e17152c385848f0a4135fe6e892fd1afd3bfe02895329de701fc0164ea78e1a3862735c54b0a9a124c3398e6b118d3a2638585209cd74e6c2354cd390e220ba1f6c54f0a9617841f644599e16116475388490f025dc46698e6b00820a4c7448edb87be019a149c54f0a9a0a4a753cf0b08b2153c2298cd31cd601042a6865b1e1e5cb41f183df1de63a242e183a5105e21c426f849d112e3bfa669c4590a9a334c77984a1103638fe411887109bd334e01c84592f0a334c22c881d0f023c2c2a7854d07c25e02669c4590a9e00e47538ef319a6166471f83849d4f11642a7881b1c7f207c425845501aa01a2669c4590072152c6698eff094e0e0c41188850a46059c71f4d1b8972315a669c4592efa3b6c2a79787103a207c945884b08a6194c669976d1e1d334e669854b0a92153468d8c471892311427d852b0ab212ecb3387609a37153c2a5841708463a9c68d978980ea0fbabc3c45900725e161c2859f1e155df601c849507064e6c236445988b239ac1eb8f0aabbf00fc0334459878e0104b968f0f08b2346cbbe8ef324fe15e478583d10cb63a240288d7509723b6caef878900c9577e2368491072a107c77f4459878e0104b968f0f0a9e152c2a6927f072a3c2c2bc83d107b6196c7448ef300a235d425c8edb01da01943c4846d08e612442ba8eff19b6104444f95df1d4d01962a7884f08b20354032446d8a961534076846caf074a2c440578185263a22bbfd28b113e4d5abbec3db1e154d961bc838b26c95dee3ba93ccaef31de42ae57779896310462497758ef24c1abb9c41310515dbe2a7976eaee3153c2a6804700a20e9c744576fa2265d5c22a57598a9e5d62bb6c65b1e1509ce33d8272aed714ecb8d42278182089abb4d3bf0af24f925d4c44f17515d9e35086a71a415d961aa86bd0ec14fd630893f4aec31da4b99405b80b65d82bb1c7790c86158c0c884469f670acc7d957618ba20f02bafc6c309a13ece1508fb2aebb508c14354d18b565342badc6890d0a1d82809c4a50926404abacd11308a65d5e4268820aeab19fc33e8760aea706d422680dea75332f41988c0c9c1703049d44e099c1638240d357518c7a5d3e0f188d2a8a31ae435b8596a7a706d417b945127a5599630a9664ae9b1ddc1848cceae971af4271812d2b22133c175830525b55d2635d9747875a4c0c0cf8446a94f06d4a5380deae8b06c409d57438e6a0d9aba0c6f30dde1d3c2728cd90d4e210c1d992f0ae7f0eb4a44573d8c1250ac04a573b804e1032b9cc6a119b13b9611d8d5303f63b92b9bc6bb09a151de19e8dc285df0bbca3b57358eea139c2ae57338c6a02dc3d157318bde103ab97c5cd0ec15c8e5bc9722ae5b16c493f572b8b7249fa5c7c451089e2e3ab94c537293d5c9e19a833b17dd5c960da8364ae4730641968bfa9adf06d43b48d6f06c9089e31e9425044e08fa94cd299021d47ae8fc849123d54f7e0da93df01b15c86340847aa48349048ff571f8d060a32b8ec0650096014422353ed889e4fb2b8dc6290e615c66319844b0cc95c5e3a887450cd954be0968e7f253a543ca9747e78d521cc2113c8450fcd) (q (ReplayFast.packedGroup 6 0x152c2a68c7f19021bcc27c876f0e593556117859d1a1e4a9c6a7c81d2516337e1fa822319bd343e01a9785106a0e12641c22f190633d2644d757070932161578d1e9907167401a8385104e08b43e88d432bde3882627c6690ec121b61f08d86801f175c732800f045e33b422c886d1c860a4c41987d1045a34dc70c8ad380662232436c45907c2395c116886d1a6d0fd62a7854b00ee17a41fa48b98a9e152c2a68cb7075a327a007ce65045a11642eb8d37001e395c436c4a30ada21ac436878111720a4c0ff8d8f1c8637dc0fd8d7e801f11640078e532ace1f1c3c082930b66390a007c00f08b1175e0058459078e0f5c1e883db072639947218e57045a34dc2d98e53001f125c00745b380a233246c384b90b0a563c23d934302aa005c07b806309d206fc6c44189807e2b4a007d2fd10a622dc339859d1e15002e22c81890b62002c0078f0507a23a140288041272d01963b7855c801f0f1ca2985b9001e357c03284111dee559c3e788871909019674f85e10b660fb2007c3c70b7216641e883db00ca313c00794d91a85003e33983770a9615342f083ed107620f43c48473001e175c3e14c4f8b7215e46418c4f19120fb4945889f258d322674b8d871cdd313e748977f07d922061f697831d1101961ed83d1078e313c03294530af216e464184111101320e69e8d551b0e353a440c65b191235d46418880991333c473e870b05664b4a641c70b0cb6182445d88a891033b2c25c8ee080cb196c1e883c70b0215fc2bc854b0a9a19cc0208d7b1906104473e8051294201941fd8789110200b2641c3c70729313e1e38415280522262a783ed08a607664258836801706242d88459001622240ec84d5189e1de4abc4c4f88b20624005888903b213542d888950a9e153464c8c478c86559244ac77308371aec36b41d98016116426a81890836196c0ec88950a9e152c1c5841f082a31546348c6728da157244ac00b08b213540c4841b0cb616c42a7854d08d6320c6398c8b10ca5d22444c5b103b2106c32d8889112a153c229846b10920f7c3c088a1852639e244ac54f082a114c74b884925160fb2444c41b0cb607642bc854f11120e2c20f841508a621243c0928b05260fb47378e9b1aea35ec25c8e909113010c1f18394910303a4239484d852620b43a1c84d08a515be0288eda883716c40ec841b0ade3bb220dc0432eda21ac3c082931d0a039420d456f8b62153c2a583e32806107c77d84a918b631646728c4e8a4b152c292456d8a9a137a292c49b0a4507662d885b90a9e152c0ec8d6519ae196c2298849109e1e04945888505265e1469e8d4307be11ac2088d590e160594292446b8a9e5dda0ecc5b10b3215e40ec80411a2a196c2a7854b08d60e5422988490f024a2c14983ed19e233d4a5096ed07ee319463387790cd911ae1ef8cf108ab170c1498781112907662d88599074e153c0ec87c70f9e1e04428829308aa3a1406a804108370f7ca0d41d98b320acc0ec43a78a9e196c1c8c45310962144450889b0c0e0e3e2b685dc8017062422c841b1a1e0e440058ef70b6216e46af8f05074e0e3c2548c42874f1c2c2a583952ace1f3c443852109360f8c773400b8b6216e46af846b2ace16e46af80330b623c142cc87c70f961c243c0885311463a7c02083950b623c142cc854f0a9615341ef8e81074a0e9c2b6856f0016182c23987030e863b42235c0331e0a153c2a6815f08d61f1c3e787810f2e025c00483a700823a041ef839488d700cc9608e34872316e46af8d0f006616c478285990a9e152c2a6838b072211ac0af88731dee1c2c292888111121e043cc8097012a002406a83a728363a02439c54b0a6214dc632446b9a1e00cc782846b08223a7c384956688d7343c2a7854b1dee10ac0b28aff07ee2c0a20dc1890b623c142cc84590836107c20a8ef71d3e1c2c2354533913e4a5220dc1890b623c142cc84590836057c29988731ded14ce2a585331c6a1c34644852d191921ce2a5870b0a4a221445282210c16178c6e0441b8312010c2d88f0508b2153c2a5841b00da01fc74f85e107ea16ce945889f261e38d220dc0e5015d062620d818908b25e24bc78e190b6634dc72f8cc91e1e15e42a7854b0a9257bc3e387cf0f024a2c43982932f0a390c72484172eda395c1f08c411892311ca7b843d0ab65132bc9c65b1cbd5e260c48e6508b23c3c2a78e5f0cb6114c42588a1257b4af470c576d8a9a128c26f5279802a0182809d54d0d264e3a20dc1890836397a235c3ed0bc249e220dc18908b2396c787854b0a9a106c72b849b09be404c437441b9cb6152c2a6841b1ca619cc247846b10ae404e44185210e1e386220dcf0f1cb6404c73285b31a6e5e44bc9841b19da5db42be8f0f0a9e1534bcd82931c8612e4bc4847aaf373c3c8098e65083633b42a5882f2f332214bcbc1650a455db6bc584b91c860a4c41987d12ed9106e20d9795af16310c2708c78af275e447878e492f2633b421397852f1620dc25c882b0526390abc9cf0f1cb6404c1178e64af2312a472d578f845e33b2bb6d5ef1c31404e2a7865b08a6213c4428c8589523a220c4c4592eda062401c8c851e1e15f42cc939b20260e1440e881f0f02212c149972d1df63b5474284a51dda12e423d978d8a9e1534bc584252f130fdc648572d8a9e196c22950138a9a) (ReplayFast.packedGroup 6 0x28761d38a1d19ea337c1f0844108861d440cc851499bf28741d38d1508820e9c50e8d1519720dfc417800b1a1214bc66f8d049a2b0f8467a4d058a9a341465c4d0999ea2874050882f074e11642a684e5197a1a4c5db83e10c864a0cb2095d904c1337e4cf8cde9a0b14bc6404cf58016028422c800f073212ac72f4cb98882110c3a894648a1b1434287875128d12876417800f08b228742a7882f01422a7c65c853102122c72384c709271d33c60ad93f6997320bc2a78c70814320bc2a78c95105e15346548cb9014220bc1d3800b136626dc6598c830de6348423a850d0a5e31e265cc82f1197152c65640a1905e152c656882f0a9e325400583a7105e32e4050844106f626cc64140a18c861d443ab800b074e20bc65c8cf10e7a1ce44d98c5b136e32c4690845108ea31e450c95fd0a1a557c28a868f018e0ee428b8b21031a05640ad82632c76301c99780a1066e1ffc46583990e3217fc2144cf18a9e152c64a89b3195a26dc1d68c832bfa337e23a8d20997320bc437c54d195120be2a7854d09c620bc4378c9119ca31d2437c00f08b232e42ad886e997320bc3ba84e30a9a158c2948a8f09c61dd441792f30ac614a464ec1090a9a2c32417c4e30a9615346538aa518fe20bc29b8c9b82122c9a641c441251a12e41db81990e521452630d5fd0881313650b8451195d284e506845118f51ca637b86fb0b2d1c3e321928c874f284c27183a7001e3bdc3948459095231e2247c5ab091e1c3c15796aa94271ca4bc583a7001e21bc22c48718de61cb2394c3a7001e3bdc2a6854f10e20fdc6268c99074e1dd4273958519224bcc6288a131632114428f8c9b193a1ca44354c4d90e20fdc1d3800f08b2138c50ec54f10de3252450ce810792397a441c0c7088d21c61d3882f001e11642a584e3195a21be2548ef690d71dcc30e866c905f152c2a68cb7105e32e4a09884e909b2a940848ca6905f152c2a68cb709ce5614630845114390e9e2a5854d074e20bc4268cb70a6e213e6538b2702122a92426c54f0a9a14a41fb8c98905f0e9c2a5854d109220bc63f48498a9a3202417c3a70b6714b42a68c7508ab2c340848a8e874f11541d385b3001e104472f47cb8eae10ec26945b388aa11642a584e3095632b22b6c4e518c911562718459001e115427c856d09263b422b6c45908aa31e427c854f082e14a429783f7192a32942498ed50e1a38a222ac4590a9e115420884170a5214bc1fb8e651d4e329222ac459001e13e422a8525892e3b4222ac4e318f10e9e271854b190d0e4625c84f91d52162c23d400f88b2003c2ce8391074d114e120950e88430f840c4439188a60e4422c800f08420f1c22a81891a6d148612a950e88ab108432d95670f96228c95e44538a420e461c88459001e1084005845307a22324721445388b2003c2ce83a68723116400784210cb6002c2a783910a4a22242298455109a390c73780410735114e292865b0a9e114c424884f0f0222144178e89093639e222ac59d08aa39f2292c3d107b639e21c8c459001e196c2ce854f0a4a0f6c1c8452588b2003c2108e570a43002c6c1442187ae3134b96400f88b2003c21085211cca12ac2ce8e6507ae5dbc776854d274220743c08853105e4bf47428ed509721494bc68529195114962a5854d194d148611785250842116429085b30ada11641eb8d5508b20f5c641456d99da3924bc28837105620bc721856d092e394a2d9c4210a42149422c85b319da3924bc2883b106e1e2441592fd1ca615b4721882f87a20a4a2d9c5210a4a11642ce83d7274220743c0885305264bf42d9882f1a9e33d2417c3d70a9a343c74883e11a3516ce6788d0f1cdd14862928421001e11642ce854b082e16cc41783d7274220744118781110a0a4c2908e7d19e2148c0b48e1c8a4311641eb859d2742207442992fd082e14844358eca8a430f5c22c859d2742208c442854b0a421c3c1eb859d2742207442992fd10d638a2417c459001e108429285b3082e33b472d882f10de390a417c54b07a20a4c41788851142148a437c4171cb6152c4358e5325fa215c441979690d70f842a5854d0972563c1fb8ca68b67105c25597908adb0f842d945258842003c22c822f0ada105c292886b1cae1294770486b8b3a0f6cbb7849b1cb515b62ce886b07b65dbc6768e492f0a20ec438976c8a4b108422c859d0a4a395c68283d72742209c3e8822d1c5d14960078417084211642ce83db2ede15b46768e5b10de220c29288a182d23862435ce571a0a3a5c1eb8d0e8843003c005886b1a1210842098cdf1a0a3a5cbc2883710560e646c183c7114134264358eed19bf002c464486b801e002c22c83db19be21ac24d8efb083e104468a8ea32f0a20dc4158d0890d7003c66f83db001615b443587811a130a4c6c18e8499bf108420e841307b6002c22c8cdf0936342474d9785106e20ac1498d831cf9337e1ed800b0ada21ac3c0928b0526337cbc28d831cdd337e66f8cf499ff1dd42ae400f801e002c66bc0411051175e2f78596801f175c0078cd708b21674bb78eed09565e5266bccff007600d4116822f19ad33fe22c859d2ede355464185ef0016153c9cd8385103a209c40f87810fa2212c14984530ca618ac117822d1a7a341467f8d5919e134f669e8e2f2f0e356625c8d589a7b34f4af78e1c9ab3))))) (q (q (q (ReplayFast.packedGroup 6 0xfdc624899f08e60ee46648e5f2eaa121c3368ed31cc90ee62a483d71da23344246876109fe3bda055c2f30ea2018c33e89a3097210ec28a815502b20634286955f0c86191c1dc837b001628742b694bf10ae0dec055802c90af2a1c1f7c109160902ae00586d310ae02ac21485af25de59e434183ef25662a16b458c3a943b267cbb385469347002c22183f7189211cc450467d89c6018a239c5b507250bce031847305e64a3422183ad09c619f23a0c5b524fe00642cb467d8c86191c005854b1382319465f967908a216d42d78c872cee2882179c06309ca11cc47280630016152c33e82f3097222843a042f388e60bcc03148e58c960edc22348a191420f5c1e88e4285e70df4005854b0da6138c55489c118ca0bcc22383b70cfa321c1fc85970d562ee417f88579c1e0f5c6fb42f398ca27041be864b0876348433e94930d5657ec5f282f3177111ce031800b0a961524341847309ca1d0435186d309c62ee49598aa917ca0bcc6638e0f2eaa0f4421d8dfa88e7018c2a5928d0886190c1d684730e83138c63244738a960fbc2718cbe8143002c34086830cde02821f7c00b0d021a0c33780a10cb60f5c1f794bf1ba21d042a5854d1c92394c67680f308e64a04bc247418a96153411094f31c92394c6d780f308e64a041fa43efa97e3992050c54b0a9a3a7c6f38ed101e611cc42b883907da0fd4bc2977d1e09018e005854f0a96153405087410eae193c031866f0d061a0442684cf075a10ec0cb818f2526319455484dd1d2e3b1c6f080f308e6215c41c83f507de36ec036963e80c71d5cb0886470016210c1d683b90876018c2da927f003259e2031c6430016152c0318d210b6e16bc47f888910965e4c63347418142002c2a58549251a111c22a83ad076e19f44448c6526f21d02444ca1d1cae0f6c72f47418a962a140848b0280c7152c00c89c1293a018a33ec37d0b6a49fc1c98019074d175e20b8d08890f0df42d785d681431d04946844707ee0eb424380a088ab5d54340867c8143111c1dc83b7075a4a3420183f706fa002c2a4888908aa165c050867d8cfa06842674455803211544cf94af00c522261be868109f2165c2ae899e890f002c2da85af0cda22242438e571cbe0f6c32d8c690aba13e469e4487801616d42d78889143a11ac624865b0aba3b9c27c84871da122267328eed090e126476a84f91df51d0600588e50e8216d444483f709f210ec2ae8d5907ca31223a0c00b11ca1a043ab96110c8e192c3a085969113002c2da85b71346212c7248e571cbe0f6c32d88889097287442583ed1d3e350c32d9758943b0f5c1ea8ee690974a2c40e883710965cb48898d5e9347002c2d785b511ff39942508eec91cb1d5c6aa884c8e831d443a08197031e4a4c4cf83f72d5e110a3a0c6430ea21d5c981874108a9215607284268e833394907856d9242042447f4455933e268c4c3949d08a22392050c7290ec24a3435f84030b2d002e050800b08361152292c7490e8e5d1a005c775001511662c28589076e359222ac00b0eea002c2b680a10aba14a42a68c75001602842b6855d0a524de42a68454801f3394bc5400b8142003c22c8855143a1d04292854d18a6002c3a080a10a9a353a005c7410ada0284005854d06fe35fc3a085250a9a314a42ac7410a4a15b4050800b0a9a313442a8c5306f215346bfcca908ea26cc6b248558e8214940078c4d10aa11626a7c84d1951314e1d68ca890ab0f1c2a7854d07be52247408ed125fa215441583a5075616f49f28d9c989b1164050800f09463b9a5aac15500591d0622c800f01421d0250eca1d1dcd28262988c708e83153c77384a3192914962a78525189a314a292c56d0142003c00587410a9205fc39c852506fe353c23a8c4d131a34846b284c3076e1ca42cb840325064a345aa8199034a031c289876114121dcc6348c4910e64a3c3bb8c172e2a59fcb9285ff101e17f43f094169acb348422084470806067cbaf85969ab3356472b83c91cf135661e783d51c85353e2a68c63189b313400583988a4b15346a7800f08b214946544d4f8ada02844268d4f0eae35563a8843b295a133a6a7c56d1a9e067c9468405024e028442683b906f6003c00584591da2149497e8789104635540078459189a397c4c685a9070e00bc0164d5587ee0e4a6a7c0a1164d34560cc843d0a29213626684cb033e1d5c223456d909a15b405084590a96153465b8cad0d76132c55488b918ca137424b8ec6909b028468a884c9a7b044c35d96249a2b1aec68a4d37a8160d8a68ac0a10ada133c0c781129a135cec2cb4b278d76133a2b6c0a10ada3424426c7750a9a152c9bc8b270a9615344264d09814215b4684854f0a9634541d68c93022606ec68dca9d02122c6a68ac113031e5cda626c0a1001e3132637c54f0a9631ba684c56d014201a4682c7752939313677383d51cbd2d9e6268c58943b127c72f482f8e921b5a2b6c54b0ada3194050800f155232b426e8ee68adb152c656854b0142002c22c8c870a96153c64f88b929122d9c2a68cb71cfe2f944e0837f1d3a15b40cf926d0256111c1c6963303c64e022b6d75f26061d5c35f8441074f0fe42cb40a18a9e152c2a683a7105e287465b8c9f014212e422096410c86288465f84510ad90286050800f0a4a116267ac44108861d5c66fc19f09a5) (q (ReplayFast.packedGroup 6 0x58c55e486f91fe21bca9a8dce90df385c1a9819303360d5c11589a310de33aa47fc8ff1112373c4d1c21f2a3a385a444cb81045a398c4448e1691ff37d41a9835506ae0d4459d82f51681232e0188163012d22863cc88a9261d22261a9835529f654fc72893db1cd121de19b8bec90df05c40b18ab090c321848fa849524712186250848b23d9215e0d981b513cd2126b32872a8b6716cc6ad80bf1d6e08b410f822b1dfa38c46de8d0b0f7f058c2f1803119b61deea1594e68e83072c039877e8e7b0114b9545b3806e16ca39cc01d24f119f6b5491128b6702fc0fd81191e0216cc10982b329a116ce33a86731bc6572476645238956125488d450d8b6253e2243c415008602ba0aac15501fd11ae28d9466880721dc430406386ae19343b0400f836e028c0bb400b80c6100c27180630016003c2a7854d19221dd49e68a9b02122c62005c40300c6003c005854f0a9a139c23984e318a2563c450440380c6003c2a7854b080611ac64984870a6e346a261c1091539121e0078c6e88d733fc03144598a5a527a201c54f001e018c08987750aba14a42018a8b021231b2201c0630376003c2a78b08877305645aa43a7807a3bca0c2c7732b75018e00780630a9e2a7c58e81091929018e007854f0a96327c504806302f105fe179871480c702b403140a1add2148a031c54f18e2003e00581850e72003c3a280a102fe121c1d3852500c616d42d7850d07721db43bd8c17080651b428b8c49241e10a458297150116370a201c00b00c616bc1dc84870a1a003c1d385250ca602841fb846a8773121c031850d001e0e9c292817f01420ee41fb8c488773121c031850d02fe003c1d3852518d2002c2d785b518b60ee447f4063890e003c3a383a72c2214940bf80a100c61d2422c84c30b66267c2cb8403251a031c21f45b38ee6003a261c487001e0e9c292817f01421d243a283f7241e4a343b980c70986316c65884511431130e0bf8487001e0e9c29285b30212130a2d9cb05165a11444fa44c3950e2aac22889e6874f05fc050800f0e8a15341d3920f04332ca410c8ca8874f15340bf8c808143003c3ba800f0142018c3a4800b0a96270c4e086cf0ee65d2465f8c650a1a11446438a21018e23941d3928c8143152c2a68775196d018e00787750142002c340857d001e1d243a3854b0a9a32dc03183ad18ca121c554854b195a13747638d83092a395a243c00f0d9e002a050c17f001e1d143a4800b0d02121c1fb80a10a22065c3a3854d19021b3c267417f8eea003a050c00f00161d143a48681090e0fdc050817f1091121e2208d15251905fe67285b30143003c00586810e921d143a38063075a345494683f70d9e1dd4005847311123122031ccdf088d003e0058063001e19f40bf867f0d02121c67a83ad11963454946864318b632c42ed80a0890f003c031854b10ae32b21f7c107176105fe33e800f00c61d044378487136605fc6908c8308060fdc2cb86c307de23920bfc00f00c6002c26187410b5e4c1c658817f07ee31e20bfc00b0b5e16d428b86910e7a06140bf8c790a6214bc2148b211966022c3df8337180e0884ac644878cfa003c031800b090e16d4286944718b5121e33e874110de003c03185491366121a437c37f06fa0dec63044879a4211646b287290b2e100c94681a5090e1d823a0c00f00c6232a261c00f00c6152c2618cac8a1b002c2da8888898719f400780630016215c2868cb906fe1a0426183ad076e12e44d98c5b10de51ac94686fb0e520fbc3a085af084921be00586470e82222242bc3f7001e018c63c467d801e018c43746678b5e18aa22ac307199d003e00784e32526063c0c8866708aa018c2a58c5919ca310a22ac00b078e115467284731111115642b9293078e063c06a80630016152c2a48b670c86115433e485780c6152c271949d10ad21361d6884c90af285c6728a0c801f018c2a5854d194e018c007484b85da4c6a3dfc7bf266108660848aa68157056c37f832680c702ac031854d04322a9a179c8d110320d9210cc06301561534005821902162eda10cc54d02122ca44dd89bd0a9632dc348873d02fe1ce435586a90d465d3465e8d21186e086417988d110320c0446642f3937626f438b87150a2e17fc64083f7241e1104212842b0e52010c1d7927e843315344dd89bd0a9632dc9d4958d0432514496e40ab8156339417980630a9a2a3a179c06319ca4bcc64e40ab8a96018c2a68aa518fe4f3464d406380c606440cf81a5018e02ac179800b0a9615244e189c114421aec2b68c6508a2321c65f86432eaa1d8433685af0bda165c1db88a10826110233ec56d0d76133c24080170c865c722b6c6bb09ca4c0a25fccd707c902ae031819101560bce2719292815702ac03182f30d760fba243c74f098634521f7c0c7034a067c2a4876107de0dec1db83ad0016267c39485af0cda10fe6db8c4887df134c28284408773002c2db85b50cb6212c72f42f381560fdc22083b7075a0dec03181a50a92002cbaa80cf018e067c35d87610df61d0417984cf09f6598421342f3876e0dec1d6874119ca0fdc25c850d0a6215b42cb85af2cc210a2055c063033e002c3ab87510c96191c21f84d109a60dfc34084e509c61d044508c49150e483c1f7406380c6139433e82f311ca018c0058549134612e425f80ab251a) (ReplayFast.packedGroup 6 0x22449ae47a78bee13fc2064697aeb6120233cc67329a1179e2da86ae8bcb1a04247c4f909010d1e14e82ad220d058605c854f102e1e840c5816101b10b3e9e080da859b0cbc9e342bd827e0cdc0b542718af6162c357422985ee50ca078d4db15d22bec56e40e981e203a40778229264e354a11ac0ad02ed07960f18b3881e338b40788edf046a377ca7e8ec50eaa1d340c9819b02ce12440ba81e51aa654fc778872d2ad9079611a8ddf29fa3b140788edf092238b40b380ed051e08ec0d081a50326066c01b81170f5222fc2478ef12a7a07e470440f19c5a079477882351bbe53f4762828f0e9a1d6c15e8eeb0e1a03c4339849704e10af615e80e92a0a03ba15ec1e51de208d46ef94fd1d8a1d343ad8d0300624edc3d387cd111a03c60788d5283cb08d46ef828f01d203bc1a983552a1616d4341953f1a060a346a98017112e0e6c77581e51d2909c62d58037299e1a7211ac2291aa608ac71681930336340c0b88163046a08a46a9822d1de238b411d87550e9a0d541ab8eeb0e561c3456d81e3157108d67168d0302c6064c0cd81710452354c11d81a1034a0d541a882bd1c120b2c514830115a908a60eb8ee483cb1c2475740f1856e1b6a074c1e51dd608b40788d530fb2377c01d85ad03ca3bac7168271045208d414b92b10f8e1fac9438073061e083ca08932b0aea3b1474a82750d0213e4074848084e30e0455d42299dbe354c3ec8ddf052e33f2078cd530fb2377c01d85ad1de20a7c33a82291c5a22343e6889301e21c0c34b40f18fb2377c14f8d1f03ca3bac0788235844636e2078c5ad007622343e78825121a3b7c3e6880b0f2e1f1c3f592870fb2377c33a829f03ca3bac666823b068e01cc1878271266e4cec9958275059a0b3c2f285e7046a3a540788679082e33acaae490d894a4eca114cd531a0638b40f28eeb045236e43ec8ddf0cea0a7c01d85ad111a0c3c3e387cd28224a1c4498ec526563a542f78d8b121a33aca8a8ede8fb31f6477882b329fa3b143ec967b1de11f66a7e8ec507022e042d686911db2125494d8e2c83cb0d4c1aa81e51de21f646ef953f29fa1a0c6a98ec5050e12546a647d98fb2342c3ec808b0702075c55d4c85a9c60a5c94387c7271d1f6668180350fb236e464281631c593216a938e2c8fb31f6401a803b1a0608946a947d99c5a0d5c1a994ff1d2a0e0407582990fb2022c1128aba8fb316941b8823b0392340c03a8163012e1e443cc87970efe209c3e78047070a4ac41e395df1aa5079625581e48b2b49d4a7141e58b4a0dc41a9835703ca36e4a7f8e950fb2340c01a920900ea207441188930b2a0ac471645958bc208ec0f38ddf29fa550476241e78fd6072433a80eb0f8a1dfc0f385948fb308947168c851aa507963ec81e51d8933b62c584808fb31f646768d028fb353f46ef87d9061e38b2676cced1a1708ac6a941e599da354c6858ddf0cea03cc0f292090456340a0f2c5e30b4a0dc411d81c9103a4a1c3e2822b1a0601cc76481e5006a1dfa685c5e30b4a0e041b8823b039253f45c08ec5006a01cc90480ed0ce620743bf92870f8a07947644ced8566347a675c493094a3b1427c8ede99bf1554a134cd1a8460a32664c67301da4e4a264c4c907890386076929b055a15acabe40db81b605f40704cc7869a04743e04cbf997e12a424e901e997f408c2519018994f065c1934c9d8ece050428e8dc2991302e49f64317865e4f1c09f8316946b28d46444c6f89ce4c1251acaa1193a31bc51a825b13c206b41298a3f26360c1c6308a60993b096c4f08451260a139c5414c9b8df2585a644c25d1545320e2bc8c7f8b0a1aba637ca8d285214dc5504c678eee333a22ac77708a931860f180b70c6a234c9fe80de84e319d4187827098a70c1c628c6bd0dbd313627d847a8e13169c3844be58c9635d25b3d66329252d561f1945284e703cc1394b418eae5bac1744b3b8bde103258cd18b23060f448bf4abd83a6073c1184ab1884e5cc42174aa583ae3ecc14e911094430f5c5104a9d8b5a16848a04a9b8f2e0252547c5a50b3e16a49274a878b3e5b02048c0332562537c0484a219dd2025250ec65b142f00d4644845a941344f424a91688e1300cc38449a3a326468c219919c91ff163c2c0862a91234a7493348898376044a437ce7f2a1e5642383c355024a565c1cbc6bd05cd0d6e0a58170841301142dc839681df385c1ad828f01de34d41048dad044608847318ceb271e391c3e7835d8f2e232a104c0ef1a6a08ec104830f1b9e0d74734953d2a710d760778209061e373c5c08d3500660d541a994fb1ca221bc446420981de34d41a983550412373ca7d8b811ca200cc383953d06ba39a4437c7cf0f524eda383c0ef1a6a54e411d4679868602441a08707036a2242104c20901de34d41ae803315750d761ad828f01de34d472e92b084130d6c147823b0f8e4a1c3f5835d0aea09d4138800d03c608221aed28701de4cdc55d435b81de34d411d94c72a7103be4448dcf10de332411d8353068e0d541a888ff1bea0b2c1158ceb045a087c4d18e171cc636b45df829129c60d6c1ae8237046a1f743f7826f04e203c407786790cee224247fc8891b9e03ac47f828f057a39a433a88891b9e08b410f822b1346398c6d6958119d523fe4448dcf06a6064c0cd822b1346385c0b88ceb0532))) (q (ReplayFast.packedGroup 6 0x4d9a4c9c221291526063a7872c92f70cbc1b2495783665a3225ac45f096925362cf84850b864dba4a5d5a725b1252613b82be889302e405b8448927b096c4794923831a0ca248cc323064a06343a292ee91f715fc00d48f9891647a2430c33d193903ce33d80f28b231d9ca53458d87b6473a2c3c7690cc911264d38449127915fe2bf88610afe24642c388f509ae23e22c3c4d909b626222bfc4d51c6226f44d685910afe16342c388fb09ba262c48cd61f26a91c4e3b3871290c326dc26c89008fdb122c25091848cf300cc33c43f38dce1d9c38b437f80ea17a4107437990024cba13ac19d0ec100ae17680238d7a0b9200dc37f06f2008c8f3837d23aa00ac2bf801b03be0a3c13a82bb230e443433d80f3043e435213ac02b06f2008c8fb822d00460de41be91d506f6473443091f51232248c732954c80470df413a919d06fa09d401587ed24363c1c8a9837f242e218401a80230afe161c00d81df051e0aec1f9911501da058c08b87a50fd609cc16482cb03ea421a3f6c27510c200d473185a9071209d41bf837d242e218441387ab276d09d6015822d129103ce079830f04ea1fb49954949929216942cf924692932184015802312920f1caef494980ea00d41c288270f32024c06a9354928f113c9624943879210cc6a688352ab52186015822b10c1248e8fa870d230d24662d485a323e924160a7832290c300ac1bc837f1ec63dec24a822d06f20df4214899a90ab480c1e483d7241900ae70e802a838f37dc574402b8056071c1bc8855230e444c41388210fa2228c430890506fa46741bc91870b2215fc3578703273e18a48dd4905aace46f2430c379230e444c41088a306fe46b443091bd0926266a430c5910afe1abc1bf91ad06fa46741bc91870e064e7c8dd8727236e270c92d48558056071c4bd8855055a0de41bf8947120a2734314894d129200dc43085a71c624ac44a587cf08be209488991e6920b24141be837f12ae0cdc19e894311e633c4982854090ab25ec01581c706f20df41bf8855128e241448c8957066e0cf44a188f319e2338449196bd23e124661bc837d0c52109242ac97b12320de41be885526a9246648c833911e633844d0497b80560de41be898112f611a48ea498186f20dfc23491e692f700ac0e385910afe25ec15689470a7625243578e5692f70de41be8e17130213b44bd899c93030de48f88469a226209c3e8836f855a54c2015c02b1f5611a47ee837b1ff60df480183791fde260478e807511961e443cc928b104e0e142b4807506dd260601582211f5511a61bc8fef006a088478e402b86fa400c0e38591005611a43ef932b061a0a2c7dc830f1fb911a61be90030bd201dc1bd8ffb107a0dbe1f88433200d071e0e3828f2d7a0dba1f9c37d06fe125490b436f86f63fec1be9003200e10cc0e3935501aa26044c980a71e3a00d403a80930f221e64945882717020fc20e3c3791fde0a3c0e387c706de4ac40198f6301ca4d521b7c37906de3fba0e3c3791fde071c1b7c5a123e5071e1bc837d23aa39a47f781c706fe479c1bd91cd06de0fcc9c590792e1e171c89e87c50ce619ec8fb82b922190fce94592871cd2071c11988c521aa090411090791ec601242e3803300ea11a41f94e698bc217a48fa822321a9399621991dc994f09dc17282e30e9e329a731c37906fa0dfc8ea8493242d397e3a787450db5396e0d983012d19395e1bc837f270647dc729c495247539463a7872a939b14bc4e1498186f60df4b20497589aa5882479c8f31301243e24a90e291e723cc487837906fa25d429b897b815a109a479c8f3021225ea491c92313990d1e15983469c930b7c0fa495f86f60dfc08e811f12be524c4de4e47831a4bba721c1b906d938d6184931a93870df41bf956e9247248c28e89c29c631aecb08448da36246fc246918a9c5f139c6814e2d8d76138cb084e29866e52ca224c64f06f60df406884489c43125491e4e1d878e3866011801b00cd385e0a894748e6703443994e0f84ee0e5a704c3070d7a0d5417382e5034604a4b5987609bf71a2423d4df7867a03c2574c0f115d253aa6fac51f162137b637984809bcf3f8c15991c89bc7378c15783469bc70a641588fbc8a0b1d8428286968e3f1c9438f87609bc3105c9464ddfaeae115a6e8d141092a45b26e7c6ab0db937060ab96509b7b0cc4a594dbb8b9a1aec6ba4a299f6628a26dcc37b0766546c59345eb8bd617b43b04db787661b1cb164daf8b5e36b634086ae9b3b189c30b859694732b3c51c810d14a930463b586de97e713e42a04b318d5616ea573cbf316622b9c19e8c1096630cbc5984d8b954a03f494e4d879042228c3044d7f9fde12548084d65824e2c9a6afc6810901356e3ab87490dbd3566b5b96b91fea166c7f94d558d421a9c2cb4c538eee314a533ca7f066a299a6a9d4570942128c8c74bf5867e2fd26a7c0870851353601a83849a870f142c1840e9a6b1af41754543a7e6150a68dc2991f75345601c83849a1700fc0304d038ede14d42ae4a77946a29da675c30f1bda083a666c41729f12e062b4838496731c9c3334addac3e018256dc6432c8d2aee3b5872b0e9e336255cc77509c65272457c7130cbf22bc32f4005a73a0012552c6c72bb528a65528ff6921b13e4b314891aa4a5382401c33504ca51f440194728fb3) (q (ReplayFast.packedGroup 6 0x247448f49af839e07440e98f8b26563e4a4acc91f039e07443ef879712b222344d7891d1f3126be01985d71229256694387c70fbe1e5c0e889592a62344483e4959839e07440e98f8b06fe3e42446c019112d0dfe01a94e681770b0470b81d503a60c8c0a787b71c3a241c0f183250dc623ec18681cf03a20cf44be851d017626bc118837f0b1222347c58f931e264cac4b987df083a1e5c7c880350bad22360ea81d103a62234457cf231e422564795488d867a0cfc160803312e618842eb89830f2e18d43b287cf1a22223445745d7858208cc0e881d30c42098406a9503012601d481945898036164c2c0858f0b12175a1bfc1d3067a073c47d897d0a3a0cfc16081d50646053c70e890703c60c340e890371f323cc40398033193a1f1c3e792870f2e0dfc99b88c30c7221ec3f288d3012532760e781d11f323cc468890a4935f08bc4adc8fb03aa073c0e881d31f36411c81c90a709e6422c4acc5e9128f01dca0340bb91f6385c19e897d0a3a0cfc70e81d503a60c8c0a78907039e17fc386823111e202ec47a80a712e523c647d830d0b26075401481cf03a2074c7c5902b206e40ec2d3950b206200eca088481206902ee0e78e1703a617fc11888fb061a074405d8f991f3a542c7c885a509e63e4c995897311aa4a1cb3b889f1f2a251c47144f38036164c2c0858f0b1213ca05dc01b0bc6073c0e985ff046223ec186859303aa16042c781d10b12169c05d90452092542c82095310f8e4a1c995904309e7106468440bb91f6385c4be854b03aa074c191813d064a1b8c18682c10cf613cc43f94070176331c478467b8cf653c4a08490792b20cf448347b79c2e0b044ad81e30f6d256e0ea81d30646053c19286e31c3a23ec0e7895912b626bc48347b783a2387470b87b7051e0bc4185904a935f06bc28e8c9d19c2503a3dbce17061a23ec0ea81d30646053c0e8902f027a0b043db890b123e1d9c17a8361102e203c40687e11c16247446a93d4923b146448e47b783a2073c7c781d3205e075419286e3061a385c3db906d135e41a47238973082e1074831906126564c34a984e47835e503a4d7c8fb135d1ede47d87b7135f147c28e89ae8f6f073c70b88fb03aa074c19185ff0462022c09e87b712fa1d9ca3b47b783a241a40e78e1711f607540e98323029e17fc11887b7011604f40b588f512ef029c2a247b7811632740e981d506460664192875105821edc3f088751c16230c4bb83e7251938760ea81d103a60c94191874f2b5d197e32f94849bef06e4a184ce18bfe57c2660c1e325ca4e541014951839e16042c781d30c56596c118494b9296254255ed09f256d252e0ea81cf06120afa4a0cf2d2dfa3c6a49fc767296650344b588fb138124ee490832f12d524e682e9179126b07ec7e848b5ad0e22d4ad44931a0ae07ec8b942c18582095470c492f81ca2324214492d836a5a32495c529081d24a63ba85629207067c12848ed86625c9246cc301294d100e20188d885830b04468c0210032097c03042e5815a188455e42c185ca240c46882c12ed624c2160c2c112060b961728df712510b9646881d5039e0b12160c8d103aa073c17282ed0582385c49782fd11d90b964a08e1d125a1ba470b892f066224fc3b482e511da24d40d988cd102222ac38c8519127624c449c80ad2545234670b892f19822504468833d0662240c70e892c91a324fc66089410d22385c49787691296240c70e892d05ca1ba438a88d1103256a470b892f03aa074417688ed05ee008c495494b998225043488e17125e252c49c8e471c59252e70b892f127e33044a086910ed223ec49686e919c2252a723c8d110324b62716c51d07e538760ea81d3120933060e781d31c5a330470e4e318c5202b455e4e2d9c2e098270ec2310c5224c270cc02100320182172c1cf03a617fc11880ad12610b8e18381d503a20b9417187471379385e010801904b60182160c2c1125137de08388ec91f7056c47d4ce18a3e24d2660c0a704aa24c2632c64904a12e2e4d386dd0d7a0c2a21bc74f0e8e391c193439f873e210442f84370e7e02625c0c28106552ba600d87732711272636486cf0ec1270e6358b050a3a31924c7c4a7092a45aa417c757105d262e35c85d292eb4e0c95a89751ca526263b395a706c1257e19d8b14853f0a7ca6849458a36147c660493d866e2e2a480cf5302ca469247dc1d503a61bfc19548f5835e06b447148f38a2a143c37985468aff15fc19d8339164915fe5da833d158d03860b180e086fb36141af437b8ed256aa00dc37b003615fc47d837d1c3a263c716898b11ea047c0d989c2889302e4a53437b927a23cc00d894506124c6c1bd890112be11224a2c01b131238744a249b789a613a200dc9b711e615fc00d84e7120206cc4af88fb06fa270e9fd968c936f096c9aa48e99f863f142198fc6889323a41be857f036204ec3d8879f0892037a1bdc98f06f623ea4c4ce1d13110dee228837b11d126262bf801b136e139c4c4810b11e926de4db810b1201269e3b986d691f723ec4d38e1909ce27224d3c25f26a912d635a84b486fb38749aa89c306fa587c47a437d938624020dec777037a4bba1bdc37b06fa112cb2089a693874d5412d89c2939b1dacb4149c3860223ca4dec18f25dd26b69458fac93430d240a0943c933b1af4174499b8dea) (ReplayFast.packedGroup 6 0x2a944dd854d035e074c013937712d604fc16081cf0c5208c404580a711ce02dc0e2881700560d7a0e2c02705820d3c0ea81d10f7a062c0b5811b05d6145ca1640bb8666252a014c00b1c4d009e15e8237004e00a470b82e502be3bd41b2825f0b2617fc05d8983038a13ac28e84f50bb625c4b0f897e838b0f9c4be897f014e16040df8529084e23242af40bb8b2617fc27b81c512da02ec28f89b8838b4b6440888ab101e1ffc0d787670582071431a967f0bb2176c2ea8589017614742b44589ac3e25922b4c3750dd24cbca0a87150cea17a4a0f8d7889ef4b6440888ab101e1ffc0d7876706ea0b040e2896b138e24fc374932f282a18d4b3f851d0e2a19d42f48d790bb21754a0f43659c2e00a4172815f1dea0af411b82c1130a06bc12f8593139e17fc31a967f0bb62644b0f89ca85cb0af417289270b1e272a172c2bd0052385c1728ef50b1e1c644bf42e5846e0af4053802707ce00a470b82e50b1e0d944b544f58582260c4be86350b7d0d9612f85930bfe13d44bf82c10ece0d944e3898d102a18d42ed88b12d0d13d627a968f12fd13d6374897f03a2073c2c985ff0ece503c1b285171022109c45583e30e2a3dac24d89b285cb385c485858912410af611b80291c2e0b0411981cf03a6098417286211dea08c404582bd1216249c46f8767016e4f7a15ec029058208cc70b8261046e0b940e781d30c4208c40458ef511ea0af447580b701b2385c4c281d5039e1e7c40a835f05da0bec15f8954857b385c014823709ea0b0447180b712c623d40e7823303a609843108231011603643ce87b909ee0af227ace1711ea00a4160823304c208dc17281cf03a61884118808b1dea4b6440b87a109ea18e447044f5a5b2205c3d08e1711ea0b0427a863911cd08de70c825f1c2e0b041198261039e074c2b440278052385c1608233004e08dc33d890b0b1e098417289728cf71fa470b8ef50b1e0b04119867b04c1163e0e785810b1e074c051825f0f6d1fa670c8589839e16042c781d304be162405187b7846218ac32fc53726e1162612f8e170582073c0e88589124a164c31a85ff2c3e24442ed8fe120d607e445a4237805208dc32f89cb0e330cc44b5467b85ca269419889668cbf385c4bf400f82a214c400742379c2e25fc4e580270cbe009c49081cf03a608c4013876706ca204445582370a2e204c3ea81d50b02163c0e892631c32097c3158d3501aa0b040e781d10cf625740f18f8f20c63c9c019841320ca080c83085a1144119ee18082f511dd0d96b478364846f1d9c0138029039e074c11b87190bfe08c432fc921015a267a31cc0b701b1175e8348fdf0a6707ec8df42379c2e0b0411986e70dd225a4484815112ce0b9429894ab04c1009e70b802902be3bd4013823712fe25ac05d851f136508de0138e170052234411b82c104665614130423791a2385c0af8ef50a661ba428b815f1c2e0b040e7858103a2074c2c485290b2617fc6668e4720c63f64864898312fa08dc0fd85bf8eca197a2c9c2c10466073c0e9952b046116260e781d312a215a647f856381ca08c2299c5171c2e057c77a896312da4f1c40b880d118625a4294896689ef147c4bc44f58176145ca588e1881774b6440888ab0ece04fc0e781d31b7a33846e140279c2e00a40af8ef512de272c05d80271c32097c09f8e17130a073c2c0858f03a6273c3b493c71b86205c045880d046218ac67296951389009e013858f139613d48cd91a51256102a27ace191356272c12f89cf0896587c4c840bb8a2e272c0108019125206fc03040299c2e0b040ea81d311f60c941918e1d0dc61d1409e818d029e00a44c28961138a249c17a81af03c602ec27b853309e913de43c887f0ff22064a4d968d137e272c4e784f389c6159205dc2c1005238744b081e31c2e26140ea81d30646053c493818d064a1d1418681cf03a20f9c05d823109ee0ce44aa853312b613cc7cc89af250e227c9cf8f912a160b12279c95b03aa0c340e784f311e21a4416245338a2e158c4e544f7839e07440e9902f1f1e41b4279d32b0b4e4a1c29940bb861a00a470e896103a60f9c16081e31c2e073c0e8822f017640bc7c78f2726564cd427940bb805238744b081d503a60c8c0a78927045e0f9c16081e31c2e26140e781d1067202ec7c58f2102d213cc81b8797111a1f3ca989030817700a470b81d503a60c8c0a78927061a38744b0822f07ce0b040f181d1265617a403b87df0f2e02ec27994071e4513ce01985d7134902ee0e781d102c63c4a014c1d503a60c8c0a7818d064a1d1470e8e1705821edc48381e30176242c17a84f7005208bc0ea81d3064a1d44191814f1c2e242c3b383e711f6066448e84f3058215a41b3880f0fc2382c946891a8ad306d44bb88de89e707540e781d103a6411481b8f9912b6178c4a3402986760b0447d81e3045e00a42798568805323ec186859303aa00a40e781d103a6422c7c990332086169c2f1867b0902421227bce1703aa074c191814f0f6e387448380bb058223ec0f1818d027a0c943a286e3061a073c11884f70b1215a62b1892089ef07540e781d103a613dc4578f1289ef242c19d82c1123e07540e881d312b226bc01985bf2066410c03993370ad218e4a08809109ee234c3f4887e8b7f00cc0e881d3265601d448e9037111a40c42df9530923b)))) (q (q (ReplayFast.packedGroup 6 0x3c1c1158d1c833b087c48f8e410b6e0a3c3a9819d065225c248fc2b114e233a41128dab03960ac448f85530aaa264cace82b11c56125c3398377017e0a3c99393bf1c3615e44a693091c3d29c62a98555132656741588e2b092e19cc1bb80bf0b3a01ac147821f1b56072c48f87c5103a4c9cacd8e1b241238ea48fc1770b66154c2ab85e30bd238ec48f8e22932718141588dcc834729c40d18e15056237ca0d1c99314e218146e48683051e1d640d1811903c20ba41438753033a56e2302c29904c629c41508df30c0a3c1c7204bd9891623461e988d094e30aac1528a7102323902538c2a5055639045388295054a0a3c0f082ed1b9a1d640d182e90ea6067434195b9050d29c61768992945719d44bb499393260a9c1568df2932734bc1528d3291a312bc2038d9729851bb617f82fb14e115c6aea840e8a9301b40164005807200121c1c0ed022f00e408b93230705101e25783aa869700cca6843278aa615542b8959d198d0996339867504ca3542177c5550aa637acace8ed684cb5724694419594562c1a0bbc1950a2e1d4c3a581770e5d08d66eb8ddb086637520bbc1770c5206560ca8265046a574a132c5510aa625141328519165d09962a98551128a2caa11ac1950aa22c842a885532bed06560bb8517032a067411a423f889e32520bbc5170ea615440ca819d047e2ffc1328cf9132605da132c7530e96067499f82230e5d08fe2a88d21174208fc1328a0e847f15442a98c870dda155c63885551902068c3ac825f04aa096c6458b59184618cc060832d0ed20bec17795a917b2203c3f087ff047e520497042658aa2155c63880b904ca2d6412982571846322c3b4844f11b22a4a132c5510aae31c405c8553190e05241a58d2117421554640854904ca0974611832d036a0bec1af88170316047c5494265861a09942a88d211742154c643855718e2068c3ac8c8b089e3ab42768e8f044e101c20481e10b1600941458d351bb509962a88d211742155c63887532b920c9c5ff8d311846096c12e8a0f1916113c6ed826511a22f62698d5c90aa20c9c5ff8d211742145c3a9874b0aaa154c6988c8d2e421cb2698c3490aa2154c64381490aae31c42aa8c810a922a4c08f81b3291e205c0c58d9301722d6412a8a0e864f1d4c0ce83269a4334846984d3585d6593a698c5510aa634266848c869a43145cae24d09991a146463c4cf98aa2154c6468c870a3a2c42663cedd0566354264ec4ed092231da2b8c5711bde0a746b54c4f8ce619d472a95c91ba5313605c942097cb14ac9da4b818eae1d243258647139e1b6a47acd9111e92b7e11d8e3303f634c2515cadf15d526f6ac58a2b066228b221bc303086e58bc173874513792bee3bb89bd072d18663358c4e8c1f183c30c8596950f00f4a2a49cf8d561a8c2cb49cbaa1e39fa4e3c6750b461c342f1869d116e4a1c3f58cea938b03b424a846e937f563414646bf8d7e049c26649bb959a14745dc49b9a5a2556c93b92c493671aec36d49af8dce14744c449ab87ee10aa4bfc51d12fd1df63be93cc934b18d41bd405580b201524cfc445133e59043a483e12939267e063844517ca110a37fc15b0dfe52a423f832693233f941508fb0931b033c016409f813e52da4c2c0a9013a2492052c0a5296d260eaca934a92ff05049bd95532ab125f6a87928300b51afe2658e7f0d7e0a22418c831075125e6379872a92ef16a4aa5869a92e71d5c3a486d892e35354adb496f8b925cba201c4030969006e00d949692db006c6aa496b803636724b4c01b2cc90e9e00d83a69093006c424472980361ca21dcc01b07710d6e00d835a8297006c0a5496780365d024b2c01b28a1258e00d93f892c3006cbb3495d80364fd24adc01b2a75256600d8d2092ab006c71b40c38036030a13cc01b04f1254600d93389297006c9b9494780364c2a4a1c01b259124fe00d92f49277006c978492980364a42493c01b24d5249600d926c805b006c01645978036165a48fc4172b25247634484fb0905246e2ba927c922301cc048429f806e19d414f490b894250e2484c63d1b45241e95894df2a0523fe3b6944e91f750142ee47b383661eca013c027085123d611d8d5d03fa34b2478c6bb09ca561a477cf2503f63d3213ac19b04e923b60ea81d11a6923ae3b388ec91cf0cf471648e38ece36f22c3c6350b0d23862d28942838f0d640e348df818e3782468c7771c11230e0da9760915f02e4ba9488d82a62e023fec3051c1d13262e684c88fd31a2462647b98b5a2a1a243c07f090d1ede2718d3c8a1b104c28647b58d6e5ce23cec00b1c991c660058eba8e2b002c75a467b801635222ecc00b19f117560058ebe8b7f002c746459380163aaa2c7c00b1d8116260058e728ad3002c75840cd803608cc16080cc89ef113c97444f589b61ed21b2c54d0ff90b967718da085a70d3416942e389463ea2015c32d15f5009e2178531081d006600c802b1c62009a15ec0c7251908de0da879b0f3e1f8440a88d30e6e0d9a00cc99f00323862015ce190056006601080192c3e019a0e2c00b1b6902ee0058dd8805707540e9802726ee00ac0e2896b017624820e2c97f03aa074c0139377127600ae015895d038a08dc01080192c1508de16081d103c63c9a0e2c027039e074c04582310c52267a015c2e312fe24844cf81d503a2) (q (ReplayFast.packedGroup 6 0x1f0eac8847e84b33f8c9a68585009e07bc3e1828f053a0c2c8829555002e096403047c3a38a499c8cc87f123760f4c02781ef1062463402087c29063242c7f147f1a38a499c8cc8ebd231a0f343f888310da6379a418cfe30b3e15dc7ad8d4d27fe34423f8d1c524ce466475e918d079a4d342bc8f07277e472414782b7294a44123d1c04f007e1e8cbb487c384aa01823d1c2d7220a0b2478391c9007e0a3c73083c728321fc441291c505ae4414164859d0ace46ec75e8e8323191d8604181308ebb1af4ae34759817218cc3d1475383724e623a5c40b081217dc288471f8d76139436f406b8d8e04b4a978d8b005a030c0ab813080ab01ac02a470780d65152370c06b150d1a5e035896e8c3301ac30c468580d6272233ec06b2eb917ae03585ea8a0b01ac282463780d61a5a302c06b0e3d16ce0358cd080c701ac031455780d61c1a2aac06b2c6d154e0358d8c80f301ac03c455180d65d6a242c06b2ea911860359764887301ac370442380d6508a20dc06b29190fa60359490874301ac99442ef80d6235a135c06b268d099603592c2842701ac4a341a780d624a20bbc06b0ec104c603581a6823300f4b05411580d6074438d87210c264d1c2cb40bf8eea138c20d40bd8b0a1a149f282ea80d7045401c81770b6602fc2cf9599104e208c41087ab1126228c13283e72ba218dc05e81fd03f60464255842300d5046608a859f026204640ce8f111c263c1c6b34119918236a47838d24817b09940bb85b30c6e0f9c0988115007202fcacc88211146167c08c80bd1e2223040cec65b257d02f605f8213017a1214035c1770b66099431b8131022a00e405f9599103e1e0c2cf806b07d206742ee89770cb619d417742658262045401c80bf2b32207c3c1859f00d60fa4132826b2b9a3a92135c265022a00e405f9599103e1e0c2cf806b07d209ac2ee8131022a00e405f9599103a1e0403583e9033a196c6b381fb017a046410984331e220ea44bb80090aea19f2135c2650262045401c80bf2b322074945878100d60fa40ce826b0cb60e84af584330232084c1d48f11001225dc2ba83f087431d2c05f8759017a3a1c0fe8e8b08c2384a135c115007202fcacc881f0f06167c03583e90bb909962a8822d087204c408a8039017e566440e878107d20e040ce81770b66154caf58d3f1d16355c13582651ad61554076811702be0e8444581631a65099608a8039017e56644118893033a0994ac14553822a0fa40ce81190c0a35aa21cc115007202fcacc88270fa210e22a8c0bf045a35140fd80bf042604540ce8d1e87d3045409883d7017d04c61f481310aa10fa61f48eb28aa30fa42a88eb2890b0454249859f090a209c41187ab1126108a2a8c115033a15442ab8eac8aa302fc2a88ec30da604640fe8e048aa304540ce86732d3d108e08a84ab007206740bb85b30aa2154c95094592d550fa61f48423095e3ab41f48115079606742abd59f2b923b0ca528dda8aab02fcacf811903f635421f4c3e9017e02f467d81fb0456352a1f4c0bf017a04542cf83d9006a0fa41c38823112607f40fd8555261215e47028d4b277e3c1c15b8ec31b1e376a2aac0bf017a07ec69f80bf017a07f46fe84d50e961d64230cf070dad089e0f18226884715442aa8ca907d304541c0826a834732ec2258c98822b068c08a95a283473c340d14235a9de3442048c1630121068e0bb85b3034608d42118cef017e393c2ab8d3908c239647458e4507d2392c219819d044634446d889ad0f8d155e11681a2846b068c11a822f19dd08d60bb85b30116211a0d1c4611cb23a2c7228e4f07d2392c21981a3022a39b46278e670b461d4c3ae874b0aae02fc33683d104691d4e2f084330eba1d2c2ab83c7017e19b4035865b13521f0c418883d00120fc21f4d5d11b6205dc2d986371cce178c08a8e6d07d2227c3a943e9aba236c40bb85b30c6e399c2f181151cda168c0e583e919de118472c8e8b1c8a068c62792870f8a3b242de85c704664f946c04573a71e00cca774461822a573a11ac65b18a9045611a8115017e04643a587590dbe07ec7838d38846b045408c86d31bf207f405f411582ee16ccacf8557297e575c020950b0b6a225c93f839b078e02fc08c857300d6072448f8031046a045473d8eef1d323acc02485e10b36196c03a843308c2325a11acd611d263ab476b95eb086656d4416411582ee16ccaeb8041112e02fc2b985510916045473a95f91d0d04560bb85b32b3e52fcaeb950b0082225c2da839b017e49fc2b9891f091603b41bb8031023207241e3819d0aaa155c2038049095e2344419801119222eb411a87ab00ea0ae408a8e00923f15542ab8d071a2e33dc67d8d0116e233ca3a9d30f1c351816132969e87d305dc2d985530aae0fa221cc19d2a610fae1208230864f03ac08b41a386e20dcc722419d8872046405f81fb033a068c21c86d31aae18146948683051e0c9c6a880bf02ee16cc78483eb1a720f643a943eb891615442aa83eb2bb91d4e6b3859b1aa21b4c6ab848b00d634e401c8387103e1e0cae68d4a8873067421c8d6b055a390221cc2b1033a0acc699432788ba567c193419d8c0a247c0ce959f2b9237ba0cec91f034618140ce8f071bdd067610f819d123e1d4c018816303460a3c78393272b363714736936308723c423a9c91f0346) (ReplayFast.packedGroup 6 0x1eb2510c03514412eae5d58fbf1f1e07f47f04bab975607fc0fc906a9d3312ac24b918480d70d540354e97890a3b3a6e2c63f0c82371274accd3058924d649a905c9d271694748d7090c0d3a3e01982349d1b52ec1f085d29d1718fc32089cf12e509ae11d826a9d0f55ec3538ae893231a5c4c84e858cda4c1c70349cb93962a926c8c27f05060c2a5d5d04b03f644ba4ddc3b3076a36424d1c9a3236e26ec5d549c9924e27240984e83832e02244934e75832e39d434582ea9d0302140974e7d858a39ee23f89749ccb1b2c7324e79863e03e41464c9d925232746d68c789ceb05640ab87009ce70d54493802d026203e41754e6f9b761b62736c3e11315399e162939905192f3e17c8bce97c7399c5318e4917c539a65ef8c87023a2a825e9ca83182a2f4c733c11d0f6539962f589ce9cc729040f18a62990f1ecc550412f874204ba494cc8718f2146c5884855879e0f6c8a6458d9252163442a91cd07a247ca2c6d227079e163270bce1716a139662cf9523274115be020856e9caf0f549564e558d86174a6d5c6c31b55394e8268fc103f64502727c1fd03fe3e42726c1f92159392e4778f149c93047c3d946458c8a5baa722c541156139061a981309c77462c8e394a5220538de00c896d0e5538c63a6875f0cd938b63a395769c570f8c36b4e278db252fc36f4e23881e14042174e1f810a0ee42074e1da40e478c1e6922e9bbf377c9884e1b9f2e3fec2f4900290b33f647eb85e98bd201dc21988592bd5386628185409c2f078c5e84e158bee1c02709c3550b2e1b1421196229c1f19d480741d98866556c0ec84569a5f020c016405580aa34bc0984e098a7e25e42a34a3b937a28ea702c48508460b12700c42f0a5257026f7cdef177537f636282ea8db71d5c3a486da9be71d3c6f94df992ca1b5a0fbd3910db21af40fb4df38bfa1b126f7caab020e2cb26f5c5eb0e0121a617288692b663ff26f0c429085e0ff42a04ddb8b16160c1f187a28657174c2cb415382a604c407a832a9bb315449a14dd787f64a326eacacf14722a8a3aec7770eb9264602a83c280af015c0f7488d911a26426e9c6c502ed37363a2832a9b933f4c1508fae9b8b20bc6ad89cf0615150e2a1802c9b7b1af418289cc9b6b1dac2304db184d607d235fc17b0d7d36b6255936c99bf337c361859692ef25dcb03901e9b5336a46184a1f89b2287a6d5c3b30ba536a653d84d9186d368e27c95c09b4312542558f7c9b3b15446cdc3e92685365e2a38bf30851364e25084a3093a47ea362c6c50d82165a6c8c7290772144a6c7c06312d936362fb81769b1749c436e4d8182b604c26b5c6cb0da205da6b3c6cd0daa05da6b0c019127634fa6abc4a1094e46da58ccb192de6469c1e691909aab1dcc4e78d5192ca1b626a5cd3f0e9e27326a4c6bd0db135162e78e48993b46048c48c9d230934fe3548d3d8ed61caa0bac199032205d269cc74f0e8a1b6269ac16f02da04c213ec27d005904be09781309a670acc8994d31856646aa697c4c1077d34a61558fe48003167c219800107093496ac386dd0b5e2592690c04b2b7d34762da8dac9a2f345c68e89d5021a274268ec109021627b268bc9e113f6041c4f94d07a67a540a680cf1b1f4e00c4a814cfb8e522a1a67cc3b90a2133de347895099e700c43d487972891334e07a812e88e315d42ef847109d6103a26fccd309bd33be67784db146e2ab419e8a7a99df2ca461b833d197933a6a8187410f211e56076816300621e5404a48b3a71e216c4594cd1863608c2663c2b3237931562118288989f112c6614b7188962c72285c50b150f17dc20745098a1209d2538d21d222e43948d180f324212726285840e938b0c8410e49ad8bc20dd42d18673259a4b124d4c0750ae5030e25780ed0ce6366c203409b818600b4241809b13270ee41ff80889323055c016497785660a7488e49719e2a05947e6496fa00e0a7488b494d82a600b24a3c139227124a68e59202923f049407f490b85ea078c11b48d7ab1a598a468c347132123060d883010fe34fec496443791065c7213bc277086d1e8e9b085f108511e1e1d983e48b330334128405780ae014c098454983324be49308647088d09662cc82b7220a3c1c8e486752bbe0f1c14782592d3e463212cd5df007e018478391c91c7200641ef83e3233247148dd85671b1e128c16488b710a622cc8d9825901c60394073825b20da3d6c1f48549078e3c1c8e481c906160a3c15b9105006203ac33a969f231a0f7c1f19199238a46ec1b980490f0e363a12cc04f04b23f8c3d1935b04aa07ba12cc1d704b20c142ccd1c50b323f8c0fd906d04b20b5c88282c90aee3d6c7f1829d1a221f1c3f5941904e647243f891b28b334efc2bc859920da1e8c9a64599a64e46341158f5b043e43449df8599007e46a42e2803507ae353440e8827103e1e043cc87832a06177406a844f00c20e8c028919891170f2401a867509560a8498c48478ce62712418c0e702611fc68e28f070da21b2c41887f11fc61a0471c80190d5e1c740bb89512dd620f2418c6d30d961b443f88681108e1aba3f8c6d323763c1c7f191c50af216d48c687f103f641b402781f505ae441414e8830908f1a0400c86a70e5e37b437986f1002e0094b6280f72e4236e4b02483d83f641b22e0c5ad0b811fc61ec86d32375))) (q (ReplayFast.packedGroup 6 0x49e63948176a4ef15ec10e4ed78eb61d3436f4ead9d5a12a476b52758e3609ac4a14c518eea3142514c6bd0dad25de5148976a4e33f3c14e90f4a2d30d5c2d790d122d2464265dccbb19610c9e0b28326a4c307ac4c55217a42e4982936c2eb02ae56da935cea90b16123a284c5090c6d498652483011709390607c80f51c820a1a92dc7650c660d9292bcd8d0819296e6d48cb11432296c64a524d941a31ec60e8c6d14b71da422442f185fe0bec1788a5aa47b16bc31589430b963aaa91dc76b0db13c262c28f08a44f14a4ac250a783d625aa798d0a71e612a0e5418b91020e2c0290cd3e50af21614135871d0d5d0456a5e93e50b0a0454767521785fe0bec539520d8a1a472c66c520b8d5e481eb1384849b1b17cc6c652038a8210ba8fbce7b12ed33b6676840ea3eb357c59351ed950e381c23051e9acb22aaa8e7c41124e14736b758882a39716d4bb951bd8be617dc6b351b389f211f2683c5e31a0d350e1f28d432a9e13fc34b51ada4ae31225d4cbbb175227f28d4c1b727313b6e3768edb1705315e62f8c1518ae2e44541833b1c91466eac78d750c960af28c8c2710ccd093e027824f1b6145ae38e8fcc9b6311846d851698f6a2544755513392523e2a88ec01904253be6a2f8ef880d701ac0ea8aa4a23711f44ba511789b22eda88ad00f2d3e3faa87fc6f5043943aea6e830a8beb17e42fa8d6aa1cb21943ba86dd1f9a118418550e385f60bfc53b50d186aa1af42f550ad8af2545a42dc6251aa1211e7f091c72362462cab3885b108d429e25584a72499427639d940ea1171dac6a84dd386aa374a843d1a502c63dca532c30105ea29922a1c7b512d1144e1dc85130112150a37dc6251d55102603d840b08121bec6b55085881610242c589be9eff058c7bf507582c63d92831c5392ccd411e29c8604a08b4d0c4ba5043aa1e0f92820c07b0f4e05da515c4ab14550c6e18d9519051909e635e8278a0772a541808c24a073160c2bd858b0f4540de38881692e7940d6a7a8e6112c540ce4e786daa06313e4b9044f589ea31b265dcaab09b232ea815cd051f7140668f984ab2491358629c85d31ac1400e29c85d304253ff65078c71089e322a757c14f1d5d3fee32d8ae69fc74e3469f4cfb9ace262c4418cfa9f9b1d3c3a286d69f673ecca7f4fbba376464c7aa81d923393ee66cb842e9f6702acae04da38852368c2174bc9925610ba1b1c36317920be453b4fab836e05e40b8819b0c0a21aa5b8cb0516e22cb25f5c33d17d53ea623f82be9d3f00640308e9f0b2d3e668c396bd1fb93aae3b58eaa81fb074c07e94fb042e00b27cbcae3164a0cc45784f93996208fc50c4f918da239927c5d1f12d7a4062602c44f18093df68ee96bd200d3dee4ac84469eb700d4af94f31a3fe12a48fc4f2b8a521564791d31f04d53c863d98c3a9e3b5af4b564f11acc6272a787c01726a13c368de84a9236d32fe65f96bd1b253bc6156829d220535e616b84231de12316462927b1af13c2e0c7817080030f4400041158c4604520cec59b03390246156809094570a8451549c78536271a4d0c1af134137b63778dec86b700641ad47d98fb2016a782c3c90bd102f634680bc9def1a0c4df46f98ed23bda13fc6f904fd219e341886697cb1dbc5f24afb860e2bea780c03b2931183e00c860e9cf3113c9de44c98d1639e202cc05909913bf627c84110af61034012857d090109ae0f0826a82c306c40b04efb8a9a51ba6dccdb92e6d391e19e8e469343152c4d04cc9892e33226dbcdb71cfd28862cf8a2081c300dc0704ef78bb65c6277ac6c72a5d09e6b0d82789de705bc0b686e09de3186c00c895d1296174a5e3cb4903c62f1a777d0752d3e4252776d0eb2416427491285e924313bae13d82be9dd3365c2a3868f1bc2165a6c9cd9323e212a48fb4ee7a1aa475483c91cd0bd24772772c4a1091644ea771d58d2b3924ae49584289d2316949448e909c373eac70d90069dc346ac25591829c47388c2144d77a5ae35da76ad4dd1ce53b4e7698ed506760cf45664edf9dba29ec17f8b889dbb0bec1808a529db70c045234ed985ce586c4934ed78922129c8f747d987c21f6276acb89067e2bda769cb2f187a0ce45de4ed1986a0cfc5784ecd8d1a565496d4963ac36258a51dc0f9026126f618089bd14753b2e89191290792449213fc27f06493b1eab1942b258935de53982f514bd0d8e18082f514c108f611e8362979f1dcc36c4a7f979e29fa51dc301147629ba572cae51aee2e241998bf09aef35dc19c8b7e95cb2bdc6bb8ae49d7f3afc5494ec59b220c9269bc1af1a6d3b0e5c48a53177a2dfc0d983311a6d3b066358c5b182e2fe4b488b970dd21a4c4664ebf9622042463c4d378ece34da75eca53021a2a8275dcda51d6f3f7414e90fe9d6b32cc6038331186123363b395cb11992dde39889790a7d24f649e8b769d6715fc5c34bf580562fd2758c925099d2fee0ca833d178b0cbc5fd4b47968e078c5e24eaf81060872756d36d1b5a4dfa31bc3e90c6d28ee1978a3a9b2b098c9974cdf99be05da514cd95079628a2755c9651bf21c6c0bb4ea7810a1022752c681058937ae7ee8d1f230d21ae0a88dea8c3b1db4435861d0ea21cba751c11f28b53a7e027898a9bd7066c13a814f1bd50e7e08f839e9c171f847054e9b863e154a1cfc13b073e) (q (ReplayFast.packedGroup 6 0x2e14561833d174920061c183e100a2038c073805f10020c2c479812d253a23b409883e9077247d2479c05101ca039c4798db780be0d6a479c25511e533ce63c8929266e41ec24a923491e7543c40080e301ce0c2cb0f805f01ca0e0c07983e10ade014400c8231254234bc0128087010610a4479951f0a1f143c4948ba120f631e46ab84a11b4923ce29f951f11e52006072838301e6006440083b3139e17d4118480181ca017c1c1805101ce0d6c15c86a30d5203cc2b78b31051e038c1f08d9b04aa0064b0f83c7046217d42cb83af25aa3ecc2148c79266e5c344799132870703cc1f080512af63f341c1830b0d7a33cc0308261007a36dcb3a8801025a4a7496d8eab05d5200607983e12af633cc1308fcd1b6e59d40288061007a20bc1c1830b1b6a1af487288011d57114c118480180a2018401e82611e1e0f842b78f0b05d60a2c73d858525fe09441038179143220042988c78900332cc6188cad180e3ad4475880127d136de1f0838321ca33cc0e1805100c200f4079957b04c23c3c39c882f1f9a0c2c6da856f0b7608c41208243042a08446db8eab05b20a2c73d81310b0a05741e293cf18f13aae468805100c200f41f0856f174210bc6cb89751761391e0fd907e99e70954a8780e707060c2c1f0805100be038c07290e501e615bc00c8231254234bc0438429098b23445d0438381e60c1426283e11f9a55ec69f805100c200f401782611e1e1ce4147882f0ade35641e38231058a090c10894fb051a16cc4ba85850cde1dd41c1815f01c2070c1d68cf281c331e472284eb12be5af4a68918f23de03847b34cf39e1e1ce41f0856f025e553c63c93cf02b90e0e1c196bd25e653443e78cf31ecd0e0e46683831fea3fb47fb93db1e310e0e98c8383202d131607380e301ca15bc07983e12c3e017c1828051003208c430d802d010e020c214812f026213144ba8c788c3703d416240f387c2014400c80f301c6039c02f861b06161af472382552a1e4a8478486d121a216bc0728019044609542a18eaa9e13009493681309d57097c36890d10cce16bc0cb86af27a2481a2a1c5430b923aaa723c3e10c360c2c35e86d701e6017c02880e70032038c12a950f254249740358cd92c3e03942b7835b1c8e234416c8e7b24a604c463c8541010a109a723cbb118ff59346a9461b81e6587c02f80e701ca097c06a801907c215bc02883c7051e0c149338c7f0d961b443548f9105720d6c2e483af215a088c74b861b1c8d3a5eaa192dd1c89391e97c964d1f423f5478b8fe100e6167c7b04c7f80320f844178c7f0df7185437d4c7f81e60f8402f830501ce038c072856f00a231fa6f1d6bd2db131fe7e69267051e587c00c83c706b60b1407a802d2dbe53ec14689750cde4be44afd64d119b3f54b4f8fe4912b22fc41293a12db103ce00c83e10ade014411180f30616225413088cd12be439467f8f091bc5257e2b783e10e723c3c028822301e6225413088cd0c52189c185801912be31fc6f1c6d10c5225ac6d78485253a4b4a4afc6bd105e3f3472388d105ae257c12885850332595a468cde311a1391e7238585076641145d84e47846600644af896b0d1e391caa793cf08f9391e33782c9078e0eb423a8ba919da4454b5e831123ca44242b391dc919b0c2c00c8e4721ca2332723c6d122d1233635e882f1f9a3364856895f119a2e824afc2d704a2066497f83292cb923366f18d5318f1225607983e10ee619a430f8e971715186630c8c27067e2bb230cc33912bd102619d8c8c81e7088c0288061007a3c3c39c80190bfe0f842b782ed060a499c079826108121a4435586cb0da21aa47c888670d4625440bb83b3215a0944371947f0332064493481130c32186eb2693288c331864b268f6a8c3359344664409858a20bc7e682510332067c3fd94fb051a2c9c2c292fe81e70c14933828f044600642ff83c70ee619a4310861f0c22186c44a8e0512ca37e42cb861910ce547c1d784091c8e03cc2b28889031a0c8c86ad329266a3ca40b1964b15d903ce9949335266e44348f391d501e6435299bcc8109b22a4a723c6e318f25de44448517183a2c2c7238c7ca66b5af42508d7ea6533dac732d30909423992435c86b02e123366d48857119a32ca732d18b03f6418244ac7730f0e399444a53239de23f82986d49519594c2e3b28cb29ec300e4a2f93a084e700dc97996bd0f8e1f3c3f5879701263d841398f3ca61312847ea524da49a31b4506844f18f50c468ff91d70622435a97cd6bd25f25b6277ccf6b1e2e3f847ea80351df14be6b728f96a5eb594c8c743279e2e3ec47ea83271fbd4bce01b92b0907b20f48e24d4387fe0fdc6a152f19afe5af48f981fb20f14b5e98f86969ba71c8438d8dd29ceb0b6407a82db026200b42f58e7502ed4b4e32796469a5f0b6407a8d2f0261474e8f291d30622434a742ce8508514b261d783f90b2d3c2e0cb8f0a989b283c5ac8c4d18e14b0e22188830c8e3372960c57d137d4af60568548a56f589c21152b587721452956c2ed133a0d8a950c6bd1ce54a6e3668e7306154a56a8380f505854a462fa821ca51f1af417583052ce24efa944c75b0e9a1b5a940c6ab097d37ce3ab8df2a4fb0a2cb1385529a8b35149f296eb263e05da93dc0f5005928ee49284cf07c2134a07ac0f5147512f626284bd07c9) (ReplayFast.packedGroup 6 0x3ab41318305051e03f400c83c705da188412b94290b7610bc57494bb2c72070c50c808b0dc219bc6c8813d06fa5b8405b8bdf05a603640f1823718590df6b6c96bd1199038616282d108fe3ab4182828f01fa3c3c39c80f3078e0984a1494890386038421784250aee088437083c707ca46f4207815b137e19bc4af96bd1d6a5b62070c47f1d5a08bc1118ab10dfe26fc33780e1006e257a168c2c501fa0a3c07982ed05a201041f1841f083a104478c8061105e110423f8261009e08c4108837d1c1e1f2433c91a28f9337b452d46799ee248ac9ed921c86fb0df4b7d8f6b1976196c7ac919f0e123f821bec49b1d6a0df465d8da906623014500437d8cf2368c3868f850e12486a168c2c5060a0a3c07e80f305da0f9436a86cd05a20f9436a873900320f1c31082570cda16eca5d863f15d219bc6c8821d046202b420c837d0cb33d8488a437dac9a0df2168c3e508fe3c3c39c83c704c208cca448fa31de6376c20b822306ca3e4c1688f1d25ea3f521b2c311200a403c339911486235af48e942d18446105c787826129123e8c779815f046611fc1318f931e3a3f5c0f0934d049209942c285bd0b661b8c435830d03525a9c18885a125e61f343e4880b0f060d042ee87692d1a196440988170ff21e8416884f717ba0d9464c42d193ce0b444ff4ddb8462009c2dd8dda9faf105c11189a29f4708cc0e185411ce216cc1468245049619bc09785012c9a2334b5e92f49f0701041f18061019a20bc02782509ec35af4b694a25a3be5af4804449b998628942278ca486c33dac65d8da92de241bc1b088130faa5bec32d91bf1eb2081424d834a9e4332f426c8aac9e330f8c20e957a9e0b48b484781fb20113bb60fd90ae9d5731d45468e49183919e6925901d1f0648e424b86789d3b3c845554e9587d25b9c0974e699cd230c2746ce8d1fe25a7c8114e8da87200dca6891fa9d032f7c5b08227192939d62728e7e9c7f37040164e0fa12648bc0fd900c9bdb122c25192229b47404424b901e96932ca426c8a36916b1394b9b42e392521fdc77642358ae600cc11a88b481fb017c02e80e701c600645a480fd06161af46978d430262249c04380fd0616017c00c80e701c601745a486bd1a5e350c072835b05c5350e0cb82eb04824b549f242e380ba2d2407180e700be006407e830b1a5e234435e961f05c60394098812d05ba2e84468842907c633646268ed31ed531365d8911714a5186e7078fb681fb039c0718b4900be017407980190c3600b40418131060a3a54272956901fa0b125a4c0e505c608c256dc42f132615024e4c47f1d59268e83b88ed2db623ce255969a91db3e8cb568feb1fce17a47f442e380be017407380e506b60b8a446d0050926403a171c22305c520061f285b1097d1bbe1be8de31fb50df61be96bd22fe460483085e9218d0df67eb8fa11faa3e3c7828fd885c7006402f805d01ce038c072825f01e6587c1be83e30b623f3441784470a7e225c41484130dde0c2c6da8e8302620ee42aa888d0616200416b88d117623b4c17189a290030394b268f6b20de128c59087f5a61a14ce7ef853326bd1bbe1be805f01e6097c07280e300320f8c29f8897105e587c02e80e7051e0c1430d962b005a04bc92982c5027a055c2d9828d0ec61dac2c2866f269a59347b58da920de128c590930d1b860d2c7ef453f8d765cdcb02920d2d110df612a837c870732ec9718da886fb097cb0f801900be017407380e301ca03cc1f284e50daa1b341be853f0706189439686f50de61d44377893b08f6111c4c58e8d2b260b5c18288d11d5a32745bd8ac7065e2e1a1c1c6cd0daa17ac00c862b215a15f49f28d9b07060c2c94d8ead004a1fd43a88c3f0886554414584088feb006473a840887070064182861b070600b42218dc1058a19442d9453f8032151c823853f06160ee409882d909890df636686d50bd6006407380e301ca18a41be842707060c2c3fa8751088e272401280850a0a04c475682d908111fd607180e701ca109c1c186cd0daa006412f81772d664a6c0128e9d07fe5544b49927d1d5a10264688bb087070064182861b1d0200b21bec019082e15041dc8089026200b4493861b06150ad632d8cba81e703cc1c1880107c20ad4444805100c200f47878739003215bc176817906fa0ecc1d68231040e114c2fa89cf12da009cab0830b02e22a940d495b704221024611835f101e1f84626440997421024611450f983a31f419d8b9a86fb2224368850f04c208c49698241042a08446b5848506fa1e9c94187f71ffa42323a5c10d021628c2287cadb0cd90ad6028880100c200f40178f0f0e7200641c186d10d9603cc1f0856f056a1fd418582310482085410882452b6e35ac2428aa505d6065c0c7811306fa23b46f6896d0e3a0ebc3a5850e91db18647b587f7a66e31e21bec42f06fa45ac38047f580a215bc1f080f307062004030802f007a0ad478780190da20f1c176828f060a2cc435486a324ce2ba44a88d6b0462085410887010b2e0ecc1d7951f06fa4354926437d8852350c21742b580321b4434883c705da0984a8782312e2e19b498382070bea1a5c71b8dc515b6273c256929d1396368c131861911da0ad43fa87f70fc2204c1be8b492b7a306a15ac2b5107a3dacb6c9311094238fa476cf6b1736378c98446198c32)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x954a5d822301ca585491384170aaa03cc29f8d9910d216ac97987cf0f2e16f468f80e08b7b19e4434453f9346131660a8c5f067a2c0222dc02b09d10e0e12f90030c55091612f84c91ace418c2be8c3f137e2cec22140f396321bba031c0271f7100ae031802b01e6097c00c86d30d961b441f280410b6a0184122866d15d2371434194dc848b188440042359c0210a20d3d1bb048a46e2031c06300be017407380e301ca00ac079961f0da61b2c26281a703a6088c2fa8db707060c2c73a8d2f1a8604c416e8927010e085c07283c7046a116c57296f088b732ec6268ae52df6196c991423581aa423457282348707088c0e986d307ca16d4b0f80e301ca03541e3828f0d521a8c15c83052502273c7bd8fb3297610ac2de854101562474b2696fb0706166c32d85dd1136214422d4383a33e3d644d48fe0846b3eec8dd865b2371069e03180e50462131401580f30da60f942da86d10d96018cb0f805f00ba039c07180e501aa17fc2f591cb003236dcb20853f034e08d41858e8307063c247394383822a48f211ad6390da60f1c176828f0d520ae418294bb131618b43a883250c1e32ec6d483830cc6593411a8fa110b23e3a11ac1fb205e3c9c03982348c1f386cb2691b903f6419a262c25500c50cae14e90fc848b196c8d14063805603cc031826081fb30046128331191d038679488cb00ea475c0fd9072819b4d14b5e918909224612031c6d30d960f9402085b500c2018c351868321d5018e030804f1e1e033400c89511ad609442fc8e9e805703cc1e382ed01fa006439c80e1061639d403182450ca61dcc5c597170cda4f8c26a83e309ce5394322894b0cde0cac01e8221124e4d9c76280bd098a23cc4ad80ad1d5a183c0e3802b170d183e6ac88952db25bec8378e930d2a178c86644c5844200f439c84c5015e3bcc287cead0a1e3aaa262c0ad13462ec40158de72db241bcbb88e908657006433693e31e1e1ce44a582312c7a0a0c4aa80ab08f90916070824509ce4392189c4292499091612280f301fa0984a44806301c20c2c73a86bd05da0cac020836119b20184103822104220904a6e826308fe131465d8da910ae5a3440787ff0f922ea424d833b20de0c4c3498c06898b21947ee8da31d690cae07983e5048b038407e806307c61b54079826129120c2c73a86bd1e1e1ce400c832b06fa47b412283a712b602b4a6e89c906c90916118842f048a13fc230432b81c203f403183e329ca1b54079826129120c2c73a86bd1e1e1ce400c83c705da131401e857704420184066832b29ba31942c2847f0d16364471b86ff015e3bcc30746ff844215dc1309489015a1bfc48ed64d2de113161308231085208441228ba10aa62342031c0f301c2018c5c584e70cd20c2c35e87730c4235e426248ed9a623f6a015c02b038e2fba031c0fd04460984079836107ca139c03143619e1e3e0a031c0f301fa0984a448223045e0384185873900320f1c1f286d500c655acb9886290c4e105cac6817906c2301423089510cde0d947568f3125b623445d48eef03f644521b2cbb11642041c75e4361809e09240f587291b61018e07080fd01e60984a44830b1cea0bb4031924d1ffa2e8477088d105ae11fcb6982ad2d59018e070830b0d7a03cc1f286d50bd603f413094890466088c11785ff1cea3c3c39c8019078e0bb43148627084e2474602846100c618b44a8866f2c3a0d94b0788d117520d821b2c261291208cc37f836511da30c461e8bf1066a3b82476c8570cc6330c19d96f08dff2ea424d8f930d2641dc37f969b11d93016a44875124c20944394947f1c892476119804f05ae09246d888d1123a2ea41b24a5b807a15dc2cc40e181c203f439c801901e6139435d95692c0a5cdc02084bc940333147cb49ff9846257e5ff83311919256e01e87391de65432479c66d260e01ea466c6792d5a5a9a33cd07711e619e2432cf6b10ca07ec9249237248e4f6c7c04865a146425c85093db1e5d1fee2ac92790a8919e6b6d90768657254412882150d8a0caa070c0fd060a038427387fb0cf209823fdc019134e55ec35b86b912b91bfe86c91d9210217a48e8434b9ebe47941a58fea8cf3139c089818d0eea3c3c4328fcd0ff616cc16244bf8c3e256c33640e181c20b121bec40b0af646f425f40e1860a03f4787837d1fc6187c182837d0ed603f4787938d0e5a3f8c0708739003203cc13082230c2a1894a44908512ca018cb0782610466088c14783c72dee3ff41b2437d86fa0384079867907c62004abd467981e603f418280e106fa11fc33c86f79d5a31e233ccf0f0e7255842a3853d1de605c40c893250cf218348424679aabe33c437b828c86fb03f413080e1060a3c3c1be804107c620bc03080cd1052013c2be825104220a321bec47f01e603f4070837d04c25224176860f9d5a49321bec26129120c1478787392ac214f423f8e71051a162c345840b0a29038607e8f0f01e603842738cff0c1e0b14182837c8c1f3c641f2437d89ce044c0c6877504c221947e687fb0b650d86188911485a73b9cb5e8e1a81c303f478780e10c520b4616283051fc5038618280fd01e60bb416282d101c201041f18061105e013c025898b05a61dccabd84230c1d0b4e1478f0f04c250a41288223044208442d9828d0ec619bcb26836081c3038416282d108fe) (q (ReplayFast.packedGroup 6 0xbb45989677237a33ec3a8806901ca10bcb3b8b31051e039c07196c529ea5bd403183f712b203cc2719615025e46cc0ae8cd10d1d03ce274854101e60b12031c06901ca10bc6ac84d504aa52ec12f94f51256018c01396f91b3221a497987cf0f9a209444981150cf239a208ac4c11c3a4a9c95591da81c300ac08a80e10d961b442f586d32dea16bc2a1856f044601a412a80e52d8a0b4c18586af1b5e161494e8d7485a7097c36586d10bd61b4c2d785430cce543c68280d5051e1a8c15c8f912cf23eac16982e3064e0af446f83b70a0a211c846880107ae47c48f38f6309221e52193ce972c990b8e29196f085a7543c06a834a822b038436586d10bd600ac03486d31a0a16bc11180e301ca097ca7a96f50732163408a923d12862ce433383830b0a262c38d830b1ef601ec73f81791f6a0b8a08ac0e10da616bc01583990b1a01a468286d10446095431482d30b5e17fc176830b0d5e0454242961d0b7a3b02169c62901c21b4c2d7802b073216340348d050446095407296f5051e1a8c15c83051f2252ec4c58751064a0b4c9b8964d1f32378c984832685a701a412a94bb0c521634682822301ca0354b62841705a61bbc22d95691bd20d2a22dc45b1b51148eb6e83d524bd134e1ea83db20ea2dc2260c5232b410d2eb8a8de31f423c5c0398ef881c300ac03480e11b76130466c822304aa0394b6294f50696134c185825f215a52846ba882f057a3bd4ac68b3a89a734146dd8305058a134c338876b271a1cb2338c25f215a528441782bd16764b04a7c44d3a08e5c321a5c02b00d2130468280e104aa543c2b7822301ce038c07286291f9a0d2c18584d302f219c43fa88471dea272c94e832905065652423ccef2db20f54b7847f5a11a3b4cb6e4671972e234416c81311d9a18164ba8c5a89a718a420b85391dea466a1a5c0690c4e20bc30b96f51bf218a468282552a1e15bc11180e52d8a0bb41478305058a18140bc885909a619c414694fb0b0a19bc4ba8d75095a593442383d907b60d2a338c06901ca0954111856f2a1e18a4147817910b25b14a7a96f52b1a09fc722848112d625d41db8b2119de1fd2269c06901ca0954111856f2a1e18a4147817910b20b14b628671051a53ec2c2866f12ea5284a3884d28ce318a46d9828f0bfe563413f8481138625d48548e8d16423054338833d1a6d2166846880110b25b741eb8f6302c6364c56c907890b332fc62d4801a6ea406a302c62911be14e46cf94a0898300ac070806929ea1b542608051276a138c8cd83c3082e1e9c34b44c189820c2c01580e100d20954a87856f0446039c07180e52d8a5bd417684e9095a04b455284b902621f24b7685c910b2181431489692c3a21944238c4910022e82432cba117fe0cb461148599d5a109c63c47c98daa3a6c6b34605844617fc03480e50a2e5c3429c8605108e3b043e48801900223b23e4c859176118162ff80690c0a1f245f8833518791f26196833b181d18165c481c7001e2ee45de86e71d8514e68d4958d0a81130601580e11b761b542f5806901ce038cb62830509824ed4271919b025e105c66e44c18056038416283050daa135403482552a1e15bc07380e309d212b426084b90262132434b8d670a72181437bd5610ded1816111806904aa097cb7a82ed12d63b1430287c9108e21642ed8cb090b33b84400c3d72db11f2637f90771d691bfe307868c8d2b2f340f18b4e8d1b2f2c0f18b4c8c1f183c1988be903c62da2307cbc303c62d12302c8cd18be30545fb833117a5038601596ef01c116f65bc97231731148e5b8833d189e3292070c02b0a46038473f83050d7a088c2de958d19b201a4682858d18b639ec6a988d116f22e622dec02b0a46038473f806901ce038c2aa897500d234142c68c5a8a47038418286bd044600ac034825501ce038ca7a86d5048a16f49da85230e0650045f2860516761554b75860f1632366443482af0b564bcc33c8b748c1f268c6214523805601a407280e304aa038436a85bd060a039c9da860f048a434426a822304be5b141768523244e563431590ad0afa4f94145934311a21a3458c8869038e19e45c3468d98ae52d4b6b4523805601a407380e309aa088c12a80e50aaa151420b868d1632366443482af0a4619e47594523855e16ac01b92b10f9e1ea43e387eb05924f9416b8f2b061a5e0434a85231a3d1a5688593b71e791a361768c570c8a234416b89a28c8b2e545cc8b8317262b0422f897e8c1f4ed4868825f296e46a49d893cd25464b0c3158c3f263a11822dec02b00d2038c073825501c20c1436a84e9048b1af4096949302623b3428496eb05d5038601580690616088c0708d051f9a0914ab49737032e0b1419494fa848b1634185802b1cfa316a070c02b00d20954a5d830b04460394b6296f50daa1b342f580e109c609141c1857d0c4a0b14b8689bf2cc61bda122c0e1061600ac03482552976088c07296c529ea5bd4122453f982e116e5fc833118d50916313862909c61b3436a828f04be0b140798245084e33ec22d866f2c4e09fc34683f71d5a134cb268b1889a7270c746445b92b226fc558424584be105c2a09641256e26fa079d4b72352065ca7d84d281c31b54366830b044600ac034825501ce038cb6294f5025e116c9da904701c2091416240e180d24ed407380e3051e) (ReplayFast.packedGroup 6 0xdf404f8e6886fb5934770436180563c1c11682ed2c9a38ec74e83138cb60962074c02b00d2087c783822d01d20f8c1b0957b04c103a6015803f00c2014407483e500d103a6015803f00c2012c026805126b63c3c03487390456087c783822d0daa1b3427284e701d20c2c9df928f29ba15ecac6847f06fa1034221831326424d9ca45853d0c323272189c22b043e0bb4130831304a23ab4b22853c86fb10a4742840f29120982074c06909ce139436686d509aa00ac01f8061009601449ad8f0f0e7208ac10f8f07045a073c17682b7060a0774074837d2e2e4d9c1928c230b7b257c5f18a9286fb0f1c176826104665224128837d0ea2254418983250e561a3c7fe847d24663b84275964d02be0b142818035070a209c3cc94e7012e159603a90dc8a073db44628f38858b3d7c86991e3221200c4a9340e99e1e1ce4214842f236603a41308955030903a6a44825101e633da015c02b06aa0c2c1a9874d03360b1436986ab0d521a8c07480e5296e5274b268ade81d300643af835700d209840c28cd703261594074875f0e9a19b44ae87870fed0b16015835506160a3c2de867101ca140c118928900560d54185835306ae0b140208644858b5404072828f06a60d541ab8679078e53d4b62821d0b160a34162467981de08ec1aa83570cf2385cb5e83e11a8e34ec6b188e11a81140e015835506160a3c2de86710e9a1d6c11185031c564f82281c0e501aa00ac1aa830b051e03bc72e85030dde0f5c6868d5d1b7e00d448346ef8476351c0fd8eb88cf308ec5b58cd48ce31d7c0d2874d0eb60d5c39c806904c20f1c4d383e107c64c9433680ef2ad6088c11d96bd1a8e348c69d85e91a8116f601583530ebe1d343ad8357030a03942de82312a0259dc02086d70c8b0f8ca7a927724fd16f601583570ebe061411186270c5216f4944450381de5af428185a91ad116f6015835506160a3c46480d5297a0d4c3a680ef1cba140c1e396c50c8a16f427192272c2a027c23e88cc8b7b03bc2de86459c4a0f5c71945bd84760d4c1aa83570dfd140e07796bd0fe63d6c6914185830a0982269c29d21f513063548fcd1a7d116e24e84a111f10e0e6ab9186869712448f34327825a524c098848109fa141c21340f3885e10a427f8a8681c347e468f90208157300c613832f1629027e5008f972a1230d2031c33b06722c1a015c0630056531401596c500d2039407180e701c2018c04f86d31a0a1b44365825529ea03cc18580ab252208c208ad2d7078502ae034825501ca46a40558115085e2e843a58c78822b4864175819726961502079c02b2d8a01a407280e301ce0384031809f0da6341412a825f29ea5bd435486a3060a08c4a5d85f52522273c8d480ab0a8212042178cf3125223948d68f04813f0ae443395b705b23344098406381c200ac034825501ca53d4031876b04621cac2fc90fe80c7018c185802b00d2095407380e3013e03cc94e812d1dea02f4aca813081e700ac034809f1a0a0384031830b0d7a045407987f718f247dc5d0409f80560384031830b0d7a0454079806904aa039c07186d529ca027c09684e3048a04c425c86f6813f0c2c015806904aa039c07180e52d8a53d4b7a84e9276a027c2a283270a8a08c4055963d043a160c3fd432785b23604193409f805601a49da830b04aa0394b6294f5235214b419394dd00ce35141758197013d0c9eb828552822b01a407380e301ca5b14a7a96f500820e640168e611daa15f41d08cd1051503ce031830b0d7a0384015806904aa039c07180e52cee03cc08a8cd91a0a10bc8158541253a25d428083f718b604c4ac78bb105b225da08ac02b00d20384b3b80e5085e018c18586bd04aa039c07194f52dea1b54a7281150a5e50048f684e911ca04b4122821310da1f2a08ac02b00d2039407180e704aa0384031830b01e659dc2178115025a138c09885010a810456015806901c259dc8de94e50daa1354072825500c60c2c079842f0d7a5b14a7a82ed09d246cc294892b00d2095407180e504be5bd411894ff022a01441e18697063a23441688327158e2ed45268b87175a0cf4724432786360c869be92408637176c51c42d18c8a315a08ac8831ef61d44b0140f3acee46a4a7f823080c7038401596c505a200ac070830500c604540348d051d7e00ac03480631a0a0384182811504aa52ec14780e529ea5bd407982e30ade10bcb3b902b0a820f9c1fb89751d02097c4ba8c5b0636134c291431b92ea097c6f5908d09825be2171c6bb2ad25814020902a81e701a412a80e701c60394b6294f501e604ba169cde11c4503ce0798230822b01a412a80e701ca5b14a7a823102e203ce18d82c480c7038401596c505a200ac03186d5060a0384034825501ce0394b6294f501e61b54015811502b7514c034825f276a322c63c8c490bb63cc208ac02b00d2095407080e701c60394b6294f50a8e1514271812f0a06056cb828d6681e746a4b8280f280c71b5418280e1005601a407380e301ca5b1403180510ade59dc21796ed1ace13fc079854109c60f0c097931f064208c2079ce051ccd018e366802b00d2095407380e304be5b14a7a96f500c601041cc802d0af215ec2be804d074203cc22183f708221204ac289b681e70c143288d6709920b12031c6cd0daa00ac0348255060a52ec07094f52dea))) (q (ReplayFast.packedGroup 6 0x17c61d783b709d105fe3b3817e8b9f296418082f9177d16f600c85b39d16559226bc5e309ad15fe95f856ba5720e1225fc0190eda12fa2aac19f1d0515463a785d28a7f06b44f345399f863e7c7e38f8d0bd23f12289c6111a4914468778df10cf909f6b6f827d064902be054809d12c501e603c80ae8a1f008c0c944f5a16a449c82591290bd24492278cb0b183a0cbc5fe44d78b4e54b495844d18aa211ea266d6a518b508f619c823c898f08ac16344bd8b4e4afa210ca6514fd103e2638d9a8627016c1894405a7b2329a1decd5b2ac90df67e796bd22810d867e596bd22790c6e36282e8862756441de8a230b9a0ba2068c64f01a2094203fc07f150d0bd62f8877725de434449185b285e3167c2d2917885c7066412842d381ea0a32162c4d71541069634f856b0d31064e1788193148a0bd4521419386020be45b64185a53a499c26584cd0b9e3ffa0adc86f03de543c0f8812b2ebd05666998fbe82ab03d414540e98eee4bba04fc9590881018e0158f0700c64a24015806306aa0c2c11687551a7e064c115819b02e23c1c176842101d2056406a818509ce08240778a8f02b603bc11d835306aa0d5c0aa837d013d06161a981850412593458c8c48830b135411d835306aa0d5c27285bd178d05661ab8e3104c103a6031802b08420d5418581dd045a1d5469f81930456066c0b8875f034a0d5c783818501aa097c22380e909ce489ca7a96c50e7a24bc67680ef151e05640adcce71c4a38e47198b191439056611d835306aa0d5c04f8ae7081e05565fd8b4681d300ac21080630ebe0d541ab8185297a262c18581dd056e08b43aa8d3f032608ac0cd81710eb63c1c0e780e900ba1cf4774842e81d3018c1aa83570ebe061426a802b06160adc147822d0eaa34fcaef83c707c60552035cb2118620cbc6034063805601acaef805100c6013407480e7074200fc73096c529ea044c115821f1e0e08b4417843702b25634947830b03ba13040ad815107320b4a0acc02b007e03a403595df00a2018c783882f086e0134b9b80e72d8a53d4089822b045a05640adc2090b1a31220accf070e7a163421485710c0901ae07480e700c6038c015822b043e3c1c01f81cf00ba01ac7e6815914660ee44c9802d07d21444208851482b303a4035856f00c600ac7838255264e0c1410f803f056e039c02e822b06b608b426081cf05da28cc07381132c72038c417844729763f34192825f0a82056435d84d110860b8c08d866f00da59340ad95c3058a30c44a28af6858b0d7c3d9880f0fc212745ef8b61192a5b3c658415ba32a470483490cd238644047ab91bf06e6170c02485a30392178c07580310f1505662a0964d02b2056c9868b2082b73c344a28b4882b346dc8d291c1056a46fa035c0e900ba039c031811304aa038c015822b043e3c1c01f81cf02b60c149df97690af20f9403592a1078a0b141fd840502b10966b368c26848b0cb419d8c0282b703a402e80e700c6044c071802b0456087c783803f045a073c18582b706b63f34260832502b60ee409882450a26151c28884bd1d290916015830b01d2039c0318f0700ba00fc116822b04be0adc260821f1f9a0c940ad835b051e0f1c089825508520fdc81583e712ea32c404f8e3b04b2196c740415b86b6044c0ad8c7f18f1056e089920282b331e42aa897480c700acaf686cd0daa00ac21084d501d2095407380e3043e3c1c01f822d039e0bb40ac830b048a5da40ad94f52d8a577c4938ed507424a3c3e4958d08365914ace806318ae2c64168c57f1da22e1a031c2d100c62c648da869302162a22031c06305623662031c06318320cfc57542d184be0b446cc831b26f9056e0158159277e15f4074825501c6039c18586d50842091426a822b1e0e00fc11682ed00ba587c6cd835b02b62ddcb86850e858b009401f81cf1d063704947415b805600fc07480e700ba08ac0ac80e3039e0954bb4929b06b64efc2be830b0daa10841228d9b2c3e135410f822d05da2b6c21496451b6a021437a813102362b940ad8c871861056e12f802b1e0e0bb4770815b157e1ecc0868a3682b700ac783822d17760c4c19041598d9a1b54015842101d2095407380e304be08ac10f8f07045a0bb418281dd297635840ac96c52bbe0e84162815b08860d8427193b509e21514ac684fd2c022c64573840f013d13c612f91a90a5a11f4b008b1901fa103c5eb8a8d09ea31d2207cd990bb64df20adc6d500563c1c8de8cdd02b50d8622191ad1892387458c8d990e1a3232162c0e901ce00ac0ac95df074204f4b6294f5045a095418294bb0d9a10840ee8d61056e0a3c36a822b043e3c1c0e782ed085210bc1f391bd19f6145c2808e230ea22564192868f02ba11740af9615058a316c75a8b18858b08ac10f822d06c23b84162853f06fb12ac6cc436184aa52ec12f81d706c22c646cc837d081e08143eb880d09e230e2207c3d707a2176c34a907086fb52ec30784ab20e20f4483e436184be08ac1168c690a7e38ec32d910524e647248c6888b23310566015822d01d2095418294bb007e1b3421081dd1ac20adc14784d501ce038c1158f07039e0f1c02e961f09ca0554b868c791d5a0fa423e802d02b204ba0aac02b007e039c115835b01c6097c10f8f07045a073c1768adb085210bc016853917e615040aa811b06c2) (q (ReplayFast.packedGroup 6 0x38450e912c8a23098468c8417083a4a0c13080191906356c1f2954f0fb2240c55241c784c20d5c3678ecf265a1214124864f038e05e4168c0f11755071e76786830046064c1e3841d0c6243bc417810b038d0a4600c80f90c4e185c4b28291018b139c06242918dba03e431082610c5208b41178223052205640bc880105a22ea4188c3e129110a4607c862104c208cc116822f04460f1c20b841d250605645d48311222a22343ca861a81f303e456c85af0032144c8c8861512ca304207ccaab15b208b4111801909ce1b3c364829106a24bbc12e89770bd6063c38d896d0d421a141358961133a3ff407c9254852316bc116822300322b9412b861f0c2219a47678c830d064cb42428e130522064c2884ae58032464413086150e36363a56fc3af1ef5216e30a885a95b71854312908a95b308b40ac8aab0db90b461f182d123492aae2738ba0939746947ed90fd053a2002140c281139515562aa899c951314f42a38fa92abd25de33386cf0d9217aa28ccbb1177a14645dc47258c2a1c9442d47a38b161e8a307cd7112ed0a46148860e84f30c1413c46c3894e2a22067c0cf28950936029824c87671b0c1d949098c96242218ec5fb06391a3e3ba868e9553028c8d4450b810a142a0f3c2a103cd0e7e26d839e8f7706b43dd401b83a6006a3d1c5830f450d361a68efa954b13946dc48498032212254fc76b1c6d2a261c08dac8feb1fd45904631975229ba317c62f0c621f124d1ca7f13451b1613d86c505d225444814a87a2aa452c86085e920b129fe1d889be864345c419081fd20ed23e60cb819f11f1159653f80730ac929fe01980970f221e5c94387cf041a3444873488d9fd6223480749019202421a537cfc72d7a44e2173c53702f10a1e2aa82e681f30a2414380f9267d21c63b7852b10e1299e5bf8bb9176e100c5b9488d9e36401444680352d611b062c286c12c4529965d28b8506622dea331c663171105660ac82a7054a34a20acc159055a0ac47e94a63806a579a50ec1ff1fbd1236246893c91e723cc2a244cb943a0ab4b0643b38766132a52cc4e7111129169f0832894870f8c1944a39865228d62d88cd694470ebc3258440829b05340444a1d998e3f724d3c9a7172d283e4008ba9234928064ac928c93974974016490182ce2402126c24d03dd272600b89c3aaaa1614aab488b802e55d23dcc88b0f723fdc2ce8ff2937f255422349b78566463a4d3cbbb08a227f21a9c3530509268e01689551bad17262e48d74931b005c88d43a792aa0e9c221498183224a4a4bbc0192a8a0e9a195c2ad065520064008bb0908f211c8d582a121f9045e0b1811692d30274054802c92bf2e1c5f7833315e1211e14c82b122310b4616880f10d123ab2206c199032205c218fd58d2a86103216cc2d905b60c7c13a8130832b06544238beb061a0cdc0ca493d9fc250e48c541c794ce0cb419d8a6e81e324f407881c717e924f60e3893d01e12576157943892b7279c54f844f15552556065898c92572e14576833317d924a677192da924f304c19c8afc8cc72eec3318b3692471d1c4c0438388b60e0a48ec35104a6481a484c3b71ca9241e0d88c608def1bdc26748cd919a2ec247cc089124923ce85694f90a2923b619889888e270d9ca0487128d171a2ca45431f82620c7c0aa48d78de637ea44ac1631f0d222e3dc85ab0b4247fa432cf2303e50efe27384e3077d21662cc8260908f2f1460c46518ca20982417d727186a0cb4605480384a20982344d58d2cc61a22400cacd0a3e2ef43148ba08d130c9419186892b29198e31a86628ff730f46158bcb1876496c61b47f5965e146459542e3803209fc191895105c51fce08e88c08faf1bd433e47cbacc6563496d47c981f65b9a3cad6631ce24b6a194c06306524c143c584e706511e2e9d5806280570c240154761855a3bc414e81fb207d1d560bd88d08dff2cb44fa844f16390ca6116832900551bde3a787570eb6337a377ce4105111966a44926701a10ca619483c727550ca6116802b060e0ca2328c0d124ce1cca194c22d00560ca49d5454391ae53ea23ed6631d4a1202194c22d0dde0d44184825b06d6094c78787392976150c1f086d30d9a13942f5832908fa2ec432c866f2686233223ec6f711d90ca612d822d06522ec446693430d1211f45d48ba1241e294c0848acc8653094c1a88223045a08bc468828918aa0a140bd868b0b0a19443a9958d065206642218b3b082e3ab43c546b7905e3154468454387ca1bbc12994bb04b63c3c184836b06a20064111822d05da1adc2d786cb10ce17ac2a191911d9e36bc903867f265a0eb437f87610eaa483c3ca87b399662f7c6548c07100632b23cace650f2a136465e833518191e565318aa7155a29b44018aa88eab1d543c5ca350f0f041c59047619b4a3daa3aac10d16911bfe5d88c4d25e11ade00c822d0dae1bfc35b86b912d51bfe5d08c7911a205ec4ba46f7855a0ac480746ef845a00aa18ec087063a087236acc2316b2283c4848c708c0f308cb688b108ad715ac303429185220a8c69345158e52145234fcda12dc63d9a34ccdf519191a56a8f85148d2724ec395408181021d82347c6bb2afd19e651682f915a9187629a861c897712ec2824671803e034c07a4645a68645c2307cd2d052e371a302c77300321a84353894b0cd9) (ReplayFast.packedGroup 6 0x25b451c80c92dee4dc24b6ca4314e216d44b64a85844250ba538ca43105e298e2da8cd694875dac5aa8aba90af215c1b34a398c524f82401c221100528963a38e5090b3087c42c496d815a02a441440d9836a03623aac2ad0ea918fe00c876d2cbe18fc320896c8edb1db43364809868a00dc40492b0943b50ac1bf4a0f8626524a503ca0706fd2826a738a07a8562cca377c18301ae05aa29fd1772e0e14fa16cc2d90ddd04d62be857902692816250848b1fd927fe01f941a928f196c1eb856a8e2705eca5494828a4b251c292441b88361c4a4e5c4e701c2373c4b249c5842219624dbc141275d26a60aa95e50515260612f806892e30c041b34445823e136cba241158eea11841aa961f088a4ed444184ff27b2329c08a496f823e136c09d494d89c64c12292c4e1075a14944c08446928f0eb43a4875709c255c24a2c6e728810a8615094d292870c1c031493dad7a3d0c8a18709226d249e5c08446923b2a4c1808c2292070bb46bb886f0fed23ce12d8d76841f178c10748f184b6018a1bcc37925b12336b3e8586918b097c54248a19fa23c547e98fc11f8a3efc01a85e11142024a446cc6704c11f0e1f485e48a871f0c2a1486b854251e2417c53b02f11fee6258a07089e31023ecc61f06510b7e02580d281ff066407f41f185be07c23ebc11d17a9198e12f866314a606cc5c447958f2a059c7bf47959eaa05948db47618ed6597c3eb8d3c8eab26dc7ea46bf9eea402c35f922e8e4b1434669471382aa0baa288d65f0a211c3e2a089930a8d1c167728a088d2f1bd43b7872a8d271b7460886ae87871a5c1e145bb803216ec34946d5a25207f483246d1a2ca3d242b98fc68bf31b3c36485eb128625dc325871b0d0909d639387248107020c13a85f913891b164938b8c8d7f26a490a461b8336066430d466babf607e44344669a132125483e466796ce4aca30dc3e90c3519563fa9495128a32b2318c98f227d18867e78f4d22f226a48ab461b9b36589c6ec45eda64624f22efc2ad287116762ce91ff0b4647f22cec59b0b3a48022e6c5a31a25134e2698fd48b9707e483e45719de2346c99145658a023a9a283c0fb010a141c2b8453f8a7e45da2a8cbe708962f72293c1650a4d14fe81081f921490cae1958fb705323f6a299c6550e09144e42b85130362281207fc19f01fe255228ac1ab0a7d09662e683c4848b091412c451390ae29ea288c72b0aa21a4a286ce7f0d7d140e3aa8eac89330eb404f435386a63152248c8d111991236009801f14fd10766c28a2c8647124489d429191f25cda123c96f14e107b693184ce838f303426c8a6c82b70c8caa1894c81f3056c6d540c9819208b401580f901921884194841d0c52104c1c681c70da633fc3688ecf03da2474067806083db088c767932d0d0608bc0bc822d04c203c41ab92831396121437f8f930936092428f8532838f032407c861700c60dac3138019038e37e207cc0f904ba28e406441c7819203e412e8a42822f298c6a640f980c60322066c1fd2015032614880c9071a104c20e861701f216bc06680190d46273c4b280e1022e1ddc71341178c4216bc116822f044600641308951057e05e40e381c3022e3c3c2cc411786ae091c0f680f51c7e0a32064c2910c2e18a407c85af019a08b41178223078e006435189cf12ca038406482532e9a1ddc977871f031e064415f847f022e2b7c39c848c822f185c310828f00320c6ca8785cb088e045c37f8f93035304244ad411794de06a47f590051e36125407681171fb506a6b5e81ff23c1032600c80f90b5e033435182910c4209844a88629045a08bc11182bf038e06a4068825101921034246ce451e1e3bda0d4c223045a033411780f9052218a431086170032098415f81c70b5e1a8c4a8835712ca1a4414785ff078e078412392670e723c3c77b83e5088e391427286cf0d0a2ac443586e30a2e06a417a8a6f09361fec3b3871285eb5b0cb65429181f216bc066822d045e0064148866b04ae184412e86690a2635541f184e711e21a8c354828f078e0f8439c8f0f13164d0c0f0826b2976252417a817909325af424681ff2c9a448a246d64d091912669a28c7885eb151c3d3840d0e1e308c17a89ff0da90bd61808a9285230a4407c85af19ad0a46111822f045a033407c829105ea1aa41ab89770cce42b424c87750ac231440c8934d18c9126611780cd044608b407c829105ea05e4354835712ee16bc14783c729f24a0c7fe8a251efa240463c8499128e28c217ac6a906ae25dc33385af057e17b42ef94f9215a006417a868f18a211fc9a68c650332103447942f584660a3c2a3853d1512057c78584eb0ada3ff42818565200223147d34291857e1aa433385ed0b5e599c13083511e1e0bd20e3c6270c2e1b1413d90a681f3033411682c6819b033407c86270c2e00643bb89650dbe0334633801901f2185c313877725de06344b2931b04a60d44314822d045e0f1c6a88ecf1b5e320c34184852c465b340e383e305224d145d88b2121c625c2148c7612d7a200483d41c7882e14542a040cd803203e4313861712ca0334070c77509ce1b7a066c223052203e43148ecf265a1a0c6d7822d0c42185c313822f038e144400c896504c20f1c0bc80f1019a14341c69283050e283c0c990ee819b03348778eb708b6438a066c801019a)))) (q (q (ReplayFast.packedGroup 6 0x97cb268cbb0caa47048d2865b237d093e02f805d15ba3b7a10bc09b01ce039412a805f00ba2b7417680e304be0f841f1827303260d5435e8557005a09ec9b4827d0ed648ec35094c10d4e1c747bd8231049e085c93e802284fb1c3c6a7854684f710bc90b427984f61b02139c09b05da352c27283e307c2017c02e8add01ca039c071835b04e61a8c16382c3252a087c13d847f005a0d8c3878eac84e70bb46a5825504e6077410f8f7b123a089e21784290e1e15046cb83e704f256340f7842106c6173c113827d270e19e213ec3372d861a34462906d0cb619a2113c2ed044e0cdc36a91a6844f4e1c56a8aef044e2aca139c2ed04622cc415f8f7b123a1e8c214831d1c3e006a04dc05f00ba0bb4111809b04e60a0413e8629045a2b74072835b050759345d5427d803209fc13e896b0ea239b4999428184e6189c31486170032088c04d822d05da039402e805f04be143c0c9899d0aaa333493182d105020a0c3578d5084e7017c02e8add1239026e00c825505da097c9f285790b06026c521862a8137017c00c805d01ce038c17680e504aa52ec2ab802d00da543c73a93e50b0a160c2bc82c9045a2b7406a83c7132618a404d83530dba35441f1925d0f720b1c145936902b209cc38780f110023f7a1a9c05f0032017407380e305da039412a94bb0aae00b403693e50b0a543c1168add01aa3b3c147965510ca1b3c1f2889702f2593432a8f571fbe3a3c8df41f18e9e1d1c13581f085b71d1c16d83528c0f19cc73b44f1815613c4197860689e313c453445878c3e2912278c0ab021213c225fc0190d521dac42d8d4a815724ac05589f1146213c4588961f15fa137457681b304be5c043b4887105da0c1456b811d28b502ae4388877015612fc5768587060228c22c3caed2e022b844388877015603542c385db12c9161e552892d2b5a161c5844aa581aa11444b2cafd12ca2c422c3c76b0d5220544588817101a161c3308ab50bfe4a0c3f3897907ce145c9f38b0e950b06cc3b485db2e0625c2495c877015621c46a58877015621c4354801915b521c6495887115c20cb45614871865e0ce45bd46078c0e21dc0558aed17da0ccc5c288711826587c4b2c4e701921302438c3c712ca2bb45f68333170a21dc05587e70a2e1aa42788a2510e23084b508dbd017e2a124b2c87701562bb45f68333170a1aa400c861f0c4a18544b28a4524752a1660f84d508062f0243bc8772c922bb243bc33d10ed226e9998d5b1b61184600c86110f163492418d4a10b190f4647880e51e6e43744188fa5045a438486f865b0b360354542856f21b643242e183d10bba226c3cb816301292a164188fa501ca437411690e12176437c32d825f08522a5418081bd184920c641881ff21bd20c647890ba8c7f16c4464453b8c7e412488f853b03f63ef23edc04f2a651e4e06480688edb094c031463fa23e14ec7de863f03fe43e231fc04f0f160f1c031853b1f7a096c03088d100825af4888453b845a14ec890460b8ea6018a29dd11f220e08ac10f8f41216600c40b194e70f3222a40ce9118872f1e2c47880c886ff038c418434380e61f6c3c988a329c2025c19b8b32800f538c18787dd10160d0a000c397065200040039179045615dc49a400792da0ca41cb800122863d3c01a815f000e209c3cc837f283a431403a8ae722b1001e1cb832912da00048a182f122f20e141eb9164800300041cb896d0c163d0c8a08ad9154a0ca4381815f000e18fc06a80950f3222a429d463f86520e5c000863e8a7714ec304463f92da4504721821f0c7e3f040fd904d04820982305c39712da00048a09123154a390c19480ad0c7e14ec5d18c25065a2a14600453b8cb644e2000c397154a390c19487030002028c056853b0c1618fc1158261044250d43b6865b1f8e00ec95d85e321791db63048ba3184a3004453832d104a444c7df460b8152028c1cb896d078e506c89a453b800202b4051839706520bc49d88703225e14ec1e3863f087e458a29dc0391a2a4aec41385e30fa2430c1b782251f9d00061cb832905e21c0c0af80011e9a00d455d915714122b9c861400186522b645528001000f53041184001872e0ca4178853b12da4ec4381815f15d6182c44f88a70f024a2c4128ae507ce2aec2148f49128e00040038f4508620f846ee876d23592b961cb832905e21c0c5724aeb872e0ca417887030bc22b965728ae79ae605e2572cf4722a20f5c32d8d871a99281e12f8c7a8a770e5c194896d0a7645d489e85a515ca3d2c503817895cb25b41cb853b227a0ca48ba85a522e608ac1108fcb217e00ec2f1894722bd0b3e167892c8a770ca429d942d182114ee9d8853b18221aec3fb4ad98652289491d4a078e06057c55d91531ae6281c85f4abb80ea4e7ca15941c872f0e5c5528e4303250e5e19480190ed61af436c86a7072e1c7449d8ad903d62aea56cc6bd015e498c4ce4abba6e218fc44643978ed61af436c86a10d4e0d54552801902ee252c4a889591576535ca178ad9072e56dc00f96b495b30b8478580a9013a3b6255dc6bd015e2aae785899c954b0ca46a54a89899e261600c89851e1529c67e084951f9128e64aa93c8865328e4194806894871dac93a908a86b706dc02f805d06b528e6064832981460ca439381788653006431286150c3e25b4194908a92db) (q (ReplayFast.packedGroup 6 0x3d247a6859b0cb63c9410692bf1e6a087c72540818046006c07283c701023d347a48f4f1e4a3d0c2cf865b03f63c5410f8f35007215fa04dc5e3259a4afa049d3a51f9d020600d80590046017402f80d5078e020404d800301260bc41c288270f32025407a81632d2d03d607380e30102074c04d806d005a01d40e483e90006003410f82f1070a2084451881d10a603540ea80f51f9e3f1c7e88a711f92336c6ef843108e103d606a82f1070a209c3cc80951042228cb5e893901ea18220ead15720a207ec7e241c9aa0237fa07ac33f21dd024e0118059078e006c0498080813703540d08093843e394a040c0d50102068489c914321e242dc8a0819d113e4a1ca7191228103000c03990bd218640b485b90c50b3e17141c2865b2a450166011801b01ca039c071805d00be03541e381d501260f842b780590102072404d806d005a03d467180731b4d026e04d815703423d347a4865b1e9d055e89c9143029b196c8a0409b813658640ab821b20a6458c8af9139029a459a10dc1a1228642dc8a0904d0b3a085e0ce820d8b8a23ea0d0c2f128c5055e7a68f251e963d0c7a8814d8b8a127c72c409b9ab2392c044d4631ca5020602c80930ade0f84011801b01ca039c071805d00be03541e38089029a02043ad81a129fa133a040d59103aa03d4016806d1b82026c146828511f21a0c147821f01010536072801b01260f842b78059029a10a4b0f87f6829b457c7a5917322ea454c89e859f0bc200d44a3408981260f846ad82bc80b3024c1f081d50046039407380e300ba017c116805904aa096c11188f501ea00b46e0814d0112065c04d83ad057a267c3ab87490ea22d0416982850d060a0c823872c8137026cac8825905d1026e16994fb0b0a1a1c26783c480b3039c07180e5045a024c02f805d039223d40ea80f5005a0214098809b27a201641f084170abe008c12d862902f20a0c92e86de8137039c071822d00be01740e488f503aa03d401680850bde008c12f825b013618ac000933f09e22eaa04dc09307c216bc36e40938136008c00d805d00be0f1c0ab8093043e5c2a049c0e301ce039406a821f012507260ea9501010e49ea049c1d511ea392c07a802d00da021c49c809302a63f3a049c03301261e443cc87811152072482d914d2bd6455a0e4c1fb258e41420abc2230137008c00d80e500ba017c1e3809b045a055c1f18e4b02ae16c4116970b01ce038c47a81c92ee614e20e4c1d501ea00b403685b101aa00cc0e4905b209e415c2e180931d1e1e4414787810a1a11fc82a84af074a10ccbb99050839316c40fd90c3229a17a4bb9915682af08b472980e301ce08b407280d511ea03d40ea802d1c9601b401a81571f9e167ca304157806a517c8894155abfe42e204dc0230036039407380e301aa0f1c2b1815502ae430c82d914d22f244bc0e583730b8e178cb0c917b01361c342d1889f25961e0433983ab22da12b423f415781ca006c1e380d501c6039c011815502ae3d1479a8f4f0b86166c32d88fb257d055e072801b078e035407180e7004605540ab90c5217242d432d81d9206e42ec860801b216a039412f80d502c60d6c5108b13082242da0abc0e500360f1c06a80e301ce008c0aa807302ae453c82e8373009200c40498ce90f221e041d584ad01da11fc8b7415780e6067445387970062024a0aad16520a645247018f4922c642f42cd81c90b8a0dcc02480730bc600c40498ce90f221e043e283ab0cde119c2568d9b22b9052e32d893481f3196c0ce85e3113e229c100928710a21f4c1068e0b08ad026e9878cdb22f50206537893d1141008e011858504aa4f92011c02300be017456e81d10036039407380e304be03541e3825529764f94a8785570af239d4016806d01360204aa180f9044653fc310814b125e1b440a98e8f1e960ad47a741539fa23c547e18fc50cb607620a5c0d50c4206f412f88290da224f45d08fd11f7e352c32d80fc81f3039407382552976074402f8081013608c402e80e30aae543c73a93e50b0615e435e802315ba5acc00d82bf0d260f8c5d886451ba6320a040c05f03a2017407380e301ca0954a5d8557005a06f456e94bd00360b84098808124a6055c0a581551b7a1c3cb2680f88137017c0e8805d01ce038c12a94bb0aae00b4a878e75037a2b741169769043e352cb2a809a81f31954896409b845a074407280e300ba017c1ad870f01360f8c519899304e5026e2178ebe8047095402f81d100ba039c07194bb0aae00b49f285790b0a1af41479769037a5acca5e801b0d260f8c9b481590d9e1a1464186f50e3a154c9dc887121dd006e12d801901ca0d6c01182ed042e1b7412786a30136130476b8d5b2666039c072825500be017456e80e30a82151c1dc8131003615bc20892b51b36103cb02829101f2086c4e7401b85da13042a083b90a8e356c932933304aa10a400d84c104aa089a011c2170136093c17686dd01ca095402f805d15ba054c1f2842f2a1e35dc48180230576427a0a9c09b01ca017c10b82ed049e373c414842b1ab6038c2b7844701ce01740bc84c11dae4ccc56e827b07d2359467c95c102a609ca13dc09b01ca017c10b82ed049e373c414842b00ba2b740bc86dd0d461304999802d2dbe0ffc20084810b2e0ecc139c25f04e61e543fa91b7248649147fd922484e7) (ReplayFast.packedGroup 6 0x518c3cc95fb1cae209ca9b84ab1ba245ec11ec4b92a3d06867e7970b1ca6039472580350036097c06a893907220f045408c4b03425af441386570cba01bc039825b04aa1e646098b51012a06cc11e43919f9e5c2c72995fb1cae0f1468f862119fa37441c8853e878b3f3c1568baa8783444c1c2859f1f9d0ee6a8791cc8767143449443a7863a4c9a1d2c95508850e4e03183690e0d0e3e386838e872312e41c8438f861e0e3a1c8d1b3004a0e421c7c80710d50df632d838f128d059e1be816702ca3d621bec895237d0dce34f81631d3246d21b1c261043e09421adc1b902e10d560d889f486a73dec711433f83120f92193cf5f02c6460a0adc59b02b50bc617885750b99011e86780470e81089e2a4822702ba1f242808ead119e31e20c4c03f00a2062418fc01b00c10c76184806285e3168c34e909b24110ba638685a30bc62ccc44f92870fd619d467542e18742577a16ec2dd00ad0b5616a87e285b70c144ce42d98b2e24ec2f5872e85a70b5c43342d19dfa20a400a801724d50ade2d394cd10b909a615b92da8337066c13442b5836625c211cc51b136d00860108238817b18a405e42978eae0b6a148c28f0d6d0a361aa8326850f586c1434283807a0e9a140c4bb1bb109ce2d2856a84d30634284424586b226f211cc01314fd089e37e831e842f16bc6e941d38a6a3caa0d5c24514c9068e29a971a82af1dd42304155835606b40d789d882a7006c03340bd828602f207ed2171b7a35da05ec587130e189430a908b0b0e02f404c86a900021b1205ec22d0c3e261c312861514862eaa04cc25d148a4c6c62440558c4624ec66f400b84be006c8d680a701321e2c07380e304aa5b140058355025a56441898a0f1cc202f402083268017006c12f825b2b4247a418081b30f16026402a800b2bf6154408e80fd10261ebc42a813a81fb0d9c3b186bb1c4d002e02a82552976006c12f825b2b4247a418081b32dea53d43c591ad014e026425680d50506204c3d7800b0082054c49284d52e6d002ead083010506204c3ea800b03ae08b410f8205040205547a7822701f905560aa9143216e055c10b415585e206846a6807302aa2072005c3010506203c3f0881703660d240058e4b1ca609a401a89390342074c988806f00e201cc40e818b0f0204741d582391679015612a94bb0036097c12d95a123d20c04a7a96c501c6039c3c591ad014e026406a856f00a20f04aef85851c9601540d18269085e59dc247870518b509a672991ad0c5231ac5d5833b067a28841be41a38506204c3d781b309aa054e3eb813a80ab394c47a8583235a09a40a98e570f1a12e402a917b04e6388c68f8629051e320a04cc0990036096c12f91e90602568204cc25f003647a40d1825b2b420a040d984db27ba1ebc409895704be006c8f481a304b6568414081b309b64f743d788130f5a217c08f8ca32e860262140c01b04be096cad091e90366068c14093dd0f5e204c141c95718d1068e0d18c62850347a426684db034509f60648c4684f70c2413042738cd237440fc90151fe509b62e58ff284d30f5c02c426784ce402c2cf8fea84cf16842d691e084b31a6463c424f849e1da43b38c8e849f30943b28c268437192c15e8a2300d108369998d5b0bf902067d69297010107667fe845925f5056e32d815b26ad07362d8841302860e4a0e4c25d00c506762e1952082b7170c47d41539f823f3c1eb8fc68007227c4539287104a083c00183888287006c06440fd843e08ac79a40f98dd609b40a140f5806a57a204dca051afd017e056802680bb4b1403a94e880b3393c729401b91e2006a011c42305b1006e00d805d045a016402f80230ade054c8a6402380ba08b400d80e501aa0f1c0118f4d1f9e450488988270f32020411190c2810300cca81402380ba08b4011801b01ca392c02e822d003603541e380811f8200d42cf8385104e1e641118089aa063e7a040c1fb00bf016402e822d0046006c07280d5078e3c94827856f044601b202cc05d045a0164011801b01ca035402f8f2520b63e3481e8223209640b414b80731d1d01b67c6902d00e6416c2d0808880bf0174116802300360394725805d045a016400d805f21ea07ec7d7405f80ba088c02e822d0036017c7cf81fb2185017e02e822d00462eac024837301aa017a02ec0590046006c07280d5010215bc02e8f4f21ee41748a7804906e624e410f9131218a017e039803101d6058c3a0951080bb02042b783e300b2008c00d80e501ce038c02e805f078e01b487990f5207a196c2cd81fb041a3ebc95f821f216101b607a80d5043601b40e781d704b6087c0ad80fd013642e489285950339026e06a80f9013503f686181c9225d03e612f80d50cb6166c0ec822707a242d481b820d21821824208870301f9026e82d902d00e603e2036c1cd01aa074c1b9806d00e6093c82d8f8d0cb6166c2e18e8f0066026c1348d06849f01cc1b98049044e3f3c019857319d2099c68342278cb6085e2cd821683a74534827815383f63f0a036c0d500da08ec82d8f8d205a415c32d81d303b24144043802d07d2415414e848b116501b606a815321863f3c8b981d324e238342b9938f00da1f1c016878107d2101c8b6415383f634b47e58f9f02a6074c043802d07d22f647e4421bae16087c89490bd03930c3c0188d0681eb))) (q (ReplayFast.packedGroup 6 0x2cd2248c7b51d0d106e12e8b6288132d2c5a196e106624ec45b2412196962d8ca218ce5156e2d7c430851d02410c6e12f831b04aa28fc5b181b30602255c40987af00362d4c4b78b6115722d721f7c3e727950efe33384e8868f0fbc59043258366047c4b784db0f5a1ebc42f88132e8612da18dc25b04aa2d2a093c6bb0c9e4c0c1d68733024e12c4ab441a3834638bca6242d9a85a174c16c4313868e37220cac13f062902969708315027e2c7a04cc01b045a015c1c0806d0132006412d86270c2e18a45d5831314ba3b6c18d8ca7032e02940ca4313845a015c04c825b070201b400d828300320f5c1e4826d064a064cac883130b92237cac28ede864b185c3138057057e0b1c341896b2cf201443678325077e002a192c5f111be4ed204cc381045a006402b879304be006c03680cd01320f5c1e4826d04b635dc90b82c70aea0c4a141c0cd2e1509b6335908281330264b51424382e2392a02cce5300b209b2066c0cd03f207fc84840cd819a3e52113c22703f207fc855417182e207e40ff8f32844f40940fe8f9a82e33c7c0fe8f1281df065c2864057863a015a03cc9f11612113c589405780c6096c031836900d23c3c39c83e107c603240778057119e01e421786d318f23ab40b8821f1a161f2c1d08227019d05c64678ba1060e140a03cc06300ae233c03483e3019203bc1f087391e1e0da400c803d0aee1424141822b044226fc4aa80cf2d3a4af436984572d0219540ae85d720f642a434486c305622ec202bc01900c60da403483e101de01e41f180c906d6090c0b8850d007e0c1ca44805709ce1b4ca72851126823822121c01900c60da403483e101de01e428b83e301920daca44873905da13540cb81990886111c28085f30eae09242b18243105e0b9c9cc8eaf0da608c41e2803f0afa552420d8a3b064a1ecc5d84325a0ee398c0858a66848703bc03483e10332110c22385010ea2032427386d31a7a150203ccf0f00d200f42848283032e05b4067841900f103be03483e301920f84031836b06d2090c2bb8509032e066407783250ad608ac27386d30a1e262c2dd8e18864b090c0778063119e0dac1b485090332008c03483e30da61b340cd840881df018c1b482430a1206640cb803d00d2032439c8f0f01de1b4c24884e50a5e5a4c2838151064914be467806907c61026756822b081112460cb803d0192250c1428713029e381c192d5b100f103be3a8806304863c3c129825d0442589c61f80ef064a0c1c14440ef848600f403183690a1206640cb856b0456094c03c857700d20f8c39c8f0f0b0e057429784fd0a521abc248405581de0152170c0ef05c10b7607782dc85b303bc16c439381de0e4a1bfc0ef06fd106e077841a8b2b03bc44d458781de26a21e1c0ef0785008e07780228aff03bc3e1457581de17e203cc0ef00f10a460778290850303bc140457381de1bea268c0ef09a115ae0778d348ac703bc92b455f81de17d22abc0ef1b191556077911c8aa703bc820455181de18da097c0ef025d14e607789908a3703bc6b5450f81de359a02bc0ef00ad143607787068a1303bc370450581de1a1226ec0ef0cf912ee07785ea896303bc282448581de1212201c0ef1b110fa607783e8874303bc1d042ef81de0bba109c0ef042505de0778176826303bc098424381de01a4064806306d2100c383803f046203bc031836908061c1c0348f0f0486250c272812e8487090cb1a440380c601a4637806907c6032439c8063080612ec258440380d20f8c0648739080612ee71184290af617ec1e282308807018c1b4836b00d20f8c06484030975092612496ea880703bc28b84d512861b4c2728e092ac21d849cc8151108e2e745cd8b9f16f6100c5b744bb919e05e421784b112022c42258c25d1ff90b1626682c509ba136c65442c5858a2a9a257c0ef1b39122e6578cb518662184591448181de49f40128670845306cc114447faa1e5ad444144678c9240ca22cc25f0f25115e39c966a88471a441e8442181de06e4054893e883b1a943568596882711442258a0a881f057c2078a8d0e962922207c10702122e6a200c0ef24150ffe9648a0085e30ac438682f083bf0ab401b9546826b0c7409a81de87a30c7416143c5863a4efa1baca57067a289a090d2d9102222ac40b880d101e1d9c0d783490a96503437393d72ce6239c968803106ea01d4962867301da3b1c44f928b10a6556c23780b9134212c4090888f0efe18f449943c183621fc21a8c1b906150686077872712ed03be0d088f506a21cf4077435786ea01d43c243518ebe1d341ab83510036050ca94415582aa59a420e42d188220b4211dc5a5143a4afa077c3c5045a0f0407783c52a7e3c1c10f822b047636fc6868e331e06379401a96c6847708ac10f859f07fe00d41e8823b1c72178c4a38e24847708ec20081fd1b8d100620096c71c2110060fe823a87ff08ec0fe8ce287a308ec0fe8da6878b0d4403188f487830684a8343918e1a10820d0c35100c5043e075810e8297111c37f40898e3a1c8c135406d81ca0354729970b1c9600d40d083d70782209c3cc814b044601b40fd808882970f5c2cf80d50296285a0d0c0e51c96006cb6280e301ce03541c88223034210bc2148fcf1ca623d43c6917b078a1f0c6e88d1e87233f3c54e970b1ca600d486180732a06) (q (ReplayFast.packedGroup 6 0xa41e394c50f3900a62ec879d017600a42ec871502ca02fc02185b50a9e152c2a680f7071a5cd458e892116562ca41fb89bb197103de2a7854b15fe2c146728b028053010c05f94c50a9e03dc0dd8b1d02c600a20ddc411008616d40dd83ad088233d400c868112b106ee2a6821881ef152c2a6852901ee149442740f78a9e152c58d84c3192502fe53180428177010c0bc8a63008616d42a7854b0a9a21cc20885310a6e0e344e08c9f196e22e451c84790931024641c83ec8087163c021809109561e72048c58f017617640e28043083e128c1584043838a02ec2ec80910baa163c14d879d0086164c97e8853116e19cc20f8a330cf64a140144043838a02ec2ec829b0f3a107c021854f0a9615341688829072a160405f8c95195a32a423b8a38817f0a6c3ce81c5017617642a7854d01ee02fc64840f7a54a107c02183950a4a06ec9a1823b09fa03dc0df8402853707142c780910baa168c05d85d90a960a6c33d803b055e164c1c4881d25160fb42df841908c90abe01d92fd056e0abc01442a181ca183a14dc0bb045617620e2c58f0122175405d85d90e2a071414d879d1d122214411953705c90a6e38a81c5012217542c780bb0bb2010c14d83950e320a84158cb550ad10a8622283df0b110a6e20a88810b7d0716254858e8177163c04885d501761c540e282b100510716254870b0a4e22144528887117e246c94f40bb8b1e02442ea81c50cf60a6c05d879c85370f742c982d108c616fa05dc3dd0b26168c0458381254e12ac1fa8823121a224c15080ba838b163c04885d507ba164c2d1854f00521c34aa685bf121a02ec14d82e9043e0712231c54f2ab622ec41f43dd88f61e741ee85bf1af61c54231856909124bf442e87d1082228cc33d8ad30051118e2088b5487bb11ec3ce854f2ab620ec41b878910564bf424484630ad219ec39e8719078e0f74149858888f700d4735446589f231da231d55b107e1f442d19012888b15341e984df052505a60b4931088370f3438c4409af32208a1fac5d90b7e1e742d484ab073f5e1441a93b2812308b40484169a59e0a4a048c22f0bb200a42c78091045e0e7c2c7816901924f8433d8ad30f9e20943e385ab04461e749d9928b092607142c983f50b7e17bc9548ea882d3088c064822f0b1e4f842ec81c50cf600a438a879d00e616ac0b4439f844617640e2867b005200cc56987c70f9e4a2c3cb978527d616fc20b8714812308b4117858f044603542ec81c50cf600a403985ab012105a6252816901e90d5e271877513650b96115867a85ab0f34149423b88f64d0c2969544836f0b544694115a6b615dc1f540fd81fa006408a825d01f9045608a82ed1aee1af4ac3411585da485cb8b8e2d179e3a2c28240fd801e0bb4446400f84b60e7c007811501ca097c17680fd215a09549f28aaa830b1af44b1411585da0e7c204800f073e006c07281b701aa057c176804f1cc25accaef8041242e03f4b51828f2732061411d844b05ca0c0460d811518450b965458a93022b2ae408a423b84be40ea0c2c18503fe0b942ed900d1e363fac229823b1f4d061635f8185048253fa0c2c2671eea439c488900a801f0614176801b073e1af481a800f0082004ca7a80e508120d5c558825508fd0d5e176801b0d7a40d400996b3001e010401f865f082e237c4be800b0cce0d5c2c684cd0dda3df2204c0e515550616176801b073e1af481a800f0082197c072801908523b7c00d86bd206a010401f80132d8a038c07281b7051e36f49cc8b3115565acc163847d1dd6061470a8504830b006c0c293d91ef6163400583bf899a3df21cfcd770cbe0bd21abc531077d09d613a86a9124627320ddcca108f5048601b92992561040698d8260811b28fc0468101011a0bb498d8b6082030c045a5408d96c202345a5810118de048451f831b13ee06c405c8b53073e25345ae4121863627dc2268c6f16a504060468b4b03821ddc51f831b13ee2d6c6378b5316ae51146728b6525264f345af84e3156e2d7422287ad0f6221d43cf88b12ce64f5c232810108a2106a080ca3f063627dc499943f01b602d4047825d06ae5c4c5b1408d863627dc51f81b106b206ec1af8813102e1ebc3d0880d16c202345a9844516ba138c08092e916b62d5c27197291a06339455b87b716ca2d7c22e967282030c6c4fb8451089a2d5c5ad8d0302422d92046cb61063627dc51f81b103760d7c40b880d09ce12dc55b808d19fe1edc5ab852908ba38bc5af967316c902365b0831b13ee28fc0d881bb06be204445588170f7a203c1a48b5d0812023428b9734811b28fc08f84b7156e139c4068933126e0c6c4fb84b1011a023c5ab8e2f16ca33fc3b3852916be59cc37388e71342041c080846325a24fc434d44b7aef62d5a258c4e7063627dc9768889156d102651f8b5d023e1534273831b13ee06c44448cff156e145c377878f02822d7c2948b56867702e446c41bb83762cd419c833b156e2d949d88b6083770d6418d89f709622d8c5b08409096e2d4c22882cf0116058c55b81bb273112de5b0831b0192139c4448ab7067a13045b244b196c212c440987af06b20c6c4fb8a3f081212dc5b2833d156e06ecab98b53088a13cc5ae44b78d52266a258c359063627dc51f81b112ae0d9c5b1876716c22d949d88409156e1bd419c861f1a7e) (ReplayFast.packedGroup 6 0x46e48dd8f55009a0e6c0f9919c809b3d5401891b92376166c0d38795033a087c865402b850a28cc01582eb07be0f8c00d804100320c8c07f817908561b746ad82191a9633fc0a980611e1e0c2c026848d139e22d41fe951f0caa0ca207fc2850646010407f828705d60f8c982802b0036054c787821f04c2356c2cc42878056086207fc02b06460a1410c8019008200ac14285b907360c7c10f80ff022b37cc14340ff80560bac00d80ff234e44a40fe9065009e04540f740ff850a16e400c804105d60f7c1cd802b063e0c8c16180ff00360f1c1c4813912b50e26898912f224a056c8934323a64e0a1218fc2850b724efc142802b05d60f8c15d86dc81ff027c22186810d0603fa142c02b063d07368b58d3c80570bac1f18351074e00ac4a183df0036010400c80611e1e0e4c031804d009e0dac45a8323050a0e7c12e8389072a07341d2439f86d6225c12e83959baa3dacb7896fb189a196c148964326450a160a78179050a225c12e8f6b19765bc4b7d8c4d0cb615c2191c2eb07be006c0208061009a22d41d3802b0096013c1c983e306a2250c17680192a0a0c8c0a781510ad60e34690838909223dac2eb8519093a1eca1c4c3891ed50e3620a854887135bc42eb849d1f250c8e17583df00360104030804d116a0e9c031836b0726063402783e306a235c4243841f04ba094c690861b06465bc21b0c04100cd0d76027806686a34c140314329a34a0c8e00d86ff235e3e4a18fc2eb00360104030804f175506a60d486fe8617356c4c542eb80821cf4730878b17550ba687782a7052a3ec2033c31f00cd054e01f935b009e054a11ec71b04790b96129821d02dd0b064ce81928317062c54140bd858202f216ac2b72e22395c1ed914085830f1c393923b299236ecafd42b7a2560adc00d82c100ce010495782d4856f44ac15b8fcb00d20f1c16a935912610b5615b8fcb00820ab41b042d182c6045a160c2b71f96013c49842b7a2be45cc116822b043e45d47a590bf0f7e44aa15ac073257e0d7445342b18c62263c19142af94e62a5c4d78a90853729cc54b897f15210a4e07285088187128c061428985ae247a13ec2850d160a22136d61f019109ae05b80df275a5092123c42900f106763bd92be80131d0c41688bd00120fc40ce8836847b1c840bb423b82865bba10cc1cf0b65070634884d50db906ee05d8ea08317062c0dd8a2e81f3047c9a740ab8e3a1c8c0bb40978a3e2a3203ccb1100f22604ab981c115da139c518825f13e206c448a8301012e2c2412b8ab501562c543b38367101e1f84ba88ad700c63142055c25f0192124204bc25f04f901e65888a311626084c576876903660c0415a88130f5e08ec04b8afd00f21494586821927b901e64f88b130ed22c2403c8448812f27c45898aed0ed20ad440a88b1101e1ffc40987d5060206cc48989170bb6230c2288a850eb2081455a88d90cca198416781e11612034405980b50b4e00dc04b8791042218bc3bf8ae1015603e211dc21315da1da451882b510261ebc18081b32c3e2bf44b78ab91619086626c8b0a8427096c637806883e757849ab41eda0be45ea0e2cf0f00d21394a8f41bf83fa3e720ddc109021a291a0c5c10902162b020bac86900b20a0c0ff83c904d905be064823082d312ac80f40fb8ed6010c9c240d3a01e4c9c8f240a984d607ca021c3290085028e00c894a813b08cc16089508087010ca1782210086053c1ad80630001010e000804312da034c369876b25d6006435086a727621c0c0af8179105e1c7428d896112965bfc4788ffd24523dc49088abb23b9010e36986cb0ed64bac00c80a3015202740218eb11e1e357a021c09d0d961dac97580ad0ac6088402186a90d4e08ac05180d30da6006435093b12e4203ec397851b02de25844a88ffd0902091a07dc6a90d4e08ac056804301a61b4c00c93b10e3a24ec0b480fb08aa53b475d8ba082d31d440518253061607ac0ba880281a7034c9d896850fed03ee38e80fb04c2010c0bc40fb8e3a4dc2069c6d30d961dac97580190d421a9c35480fb06160d440b4896112a2210cb0983b504b64da40699549151105a636986a10ed64bac36588430d521a9c00c80fb06a20c2c0bb82130e3a0edc1dd825b04a64da40698551084207b207dc843025a3bd494e89512cc605dc47e82ea804b009429940f7804a52e205fc025031502ee012878e814300943e04091804a223a021c22f0c0900a60a88694804b00a40288119004900a62c480430f3a106c0148781103a0242014c04300521e72048c0430f3a009488982e480870244a6280428123009402185b5078e1c64149950524a220b42ea80910b7d00a616a8718804b176401480350a9600942ea80a10e2a129c20488c6814300a401285d50b4a010c05d85930d0217642a7854b0e3202842c480bf0ad212841ec839f0b7e1794a8984f925ee0eb462c40bf804a175438c80a10b12010c05d85930bb200a42d286810702153411e84b901f6544c3f485bf0852343c64083c70ab2156c29c40a18bb200a401a83cd02d1009638c80bb0b2600a42ec854b0b3e009438a84a702ca02849d940258052167c02185d9004a16fc68783c707b20f342b485890d9e014425c87e90785009620b85ef1d5200942f240bb8bb200a424a846d0f12208c90485d52a6e08b433d40298086))))) (q (q (q (ReplayFast.packedGroup 6 0x31e2012cc79004a587c5064025983a050c5cd899701aa009413081d18ef2139c2de866d060a3712012c09706022e6c12b8c7b1cb6204c40788110faa22ac27381d10eea5cd452c802483a3050c26040258a2e01e43b4834918fa15147388bfd06f20c4c714829f004a0812030c4e319fd014e0f7805300c1066672d809682eb296403c402380c60bac1b48022820b06640c8850c81330c1c98d4085820a4b44763407b878e01a4026c0e5078e23c41e695fb07ba05d412f804d00f602142c6828329ea09240798098810b03941ee807b085e10a41e3825f11e20f340ba804d1c3a57ec073858d02a60b84aef825b032e0214285850103a2267470385051a9636641c88b1880f723c4afd824700f6054c01f818511e501ee12383c704be23c41e68175009a57ec2c68321081601ec2fb80998a0a0262190c09710d20f1c12f88f1079a05d402683dd2bf6039406a81ff05fe1afa123c3c729e905d61ee83c711e257ec1e680e701c603942c696c529ea1a3c3ba82470852489c07991ed04ca04bc1908174848f1dd49da83c711e257ec007868f29ea5b141ee83cd01ce038c07283ed048e025c180825b021230721f6c5530aca1af40974321832e1a3c0a980e50852096c91380f30a0e4ab4703850506410f7600b858c879b0f1cb7a88830c8e192c12495fb12e6273ca608174874328dc536833715590e66294855c85a3493c16883992052054c857878b03fa45f21ccc39922fa07fc92743998f160b461d083e324022a3c1cc9029078e087c11590ed23923e2403982d087430e6481483c724960f341d09200879b0e6481483a70db90e86115821f1f1243b48e4807310365174465439983ae493c8148eed003600641e39029005a47242349200826b16c400d839880270c7409a801313910c4e37488ec85570ffc7bd40bd8e5602f439641d386260aac0e9402d9e1e1ce4020804f00590cc696c955327ad0bbe17786f50872190454f42dd89ee19cc2d189ad258a18ec44f809110a61acc23742518162060c96f8250855f1c341a2429b855a5b6207fc33301fd03e626c80f881df063c0774295832e0b72148c301150909d62bc8274833706640cd4021803e0082146cecb09e90a06514829080ab184c02a415b87b6056a113c227127109ee1e3883084eb161456f421780822632104c0b9192d07de0df84ab00b107b632a853e837f07b410481ff037d074e29d8295062502664348d9903fe1e348f040178c7e050c034825504b608b43c580170bfe026402781f7077207bcb5d877502b2002c76f866283a3004c028804f030a064cafd4017a97e005c1cb814300d208b404cc09900b1005e0a182490d9e12142d781d10d9212ec2cb85d1042e1c9c35786d3009e019c00b857702a652fc034825f04aa039c0718b3903de0a344a481d309d1085e0278067002e15dc12481d1297e050c034878b04be148412a888327ca07bc2c18217215a109c36795850502283c274426da3d6129c710409381263f42104ce4d204d05f684e923e812f025c54940c58742019a04bc275109609b454b820900f229cc96c88111156203c3f0833d04f6277404b827505da05f454083cd152a1d940628691034e1c5c54886e9066109ee0be961f1501025e1368a970412025c03c427584ea2a32047c08f199109d61368a97041201e413a8a73067a09ec14d8497055d0cc61ee8a6884f709b454b820900f2147c198827514e64b6440888ab101e1f8419e834902fa2a04b0f89dd09ce1dd41e68a9507ba29a4374831711c6262410384a3004a0adcad683051516196413d40258d221d9401243dd879a2a54ac68e7107e50cc6104835684eb05f46378a80804b09d4012420982fa2964540417d82fa29cc1368a9706e60824198833d14d22aa403c420986e605f4104806300562eac2908b1884130f1c104818916310dce1e3806882fb0f3454a826d152e1d9498d825b13ba11441298373147a05f42ed92e7115a1f84972830714bd02d605a94a686e70f3454a826d152e1d941299733147909d635886d684db09b413a800106af103c03c427587da018a136c26d15021dac1f686a904ea34fc3f3965f12f21bd428b8a9114d20d5c176830506e60f74278437394e60f3454a95a9102e203c40a880d0ffe22c49f393e90df20f9c1038a8b057a19421abc6a90ed609d44bc8d3f0dea29a43f385172cbe0f3454a83ed14e61da400083c300f25a640458a9306ae2a34268837284eb23dc1f8827487e7081c98a8a3c87e328d43ec43ed879a2a541f685db04da2a021f6c3ed05da0f3454a830704b6297c4ee8253147a02dc66043eda6362a4a136c26d07bb4ec4549426d952609b427383dd098229221eec74b15190f3612e8a93130209b42738e2d00c6561a1e4d55325b10f0e1e183e30082362a1e1cb5508e61b721ddc17900f10a160bc8284876f078c0db43b584664f921d2c0e508ad0e7e25082b6872b0ab489840c59aee1af406243898eea3522194d5e308090c8e35d84e500325814028802c863f00641d24271808609c2179c5790b0a1ae434942eb8eee018a143c8830015069e0da81a6850b240403c42198ff6104c639844d142107ce07582992995069e3b382f307e503fe09f947a80c3543cb668446809b002c50a402b850a08ac142822d050a16e417583df07c6010401591a32326) (q (ReplayFast.packedGroup 6 0x26ac11f409191d62044455880f0ffe1ba40489589195a0094298942881231da438b851728520092035cb2100d62ec4042c107154101ae0298c3100aa01846038a1916420b3440787ff102e1e843de813f00d606d400c808519664cbc012826301223224430816b192a32b428b83f707a21aac351895901b61144a358cb918b60ebc394409196420184603805318620154166808519662044455809102ca238a048c08b16420184603805318620154166880f0ffe0214659932f04c650541038817004a1ba414788111156211403580190bfe180c3008231063a07740ed826104663b243ee889329a6239c656809107ee0454328409180aa1da41a48a19136226d47c98c950c66322405c93bb012201cc33b8434810b014c618805500c2301c59082cd101e1ffc03580250d5204fc3148d3f0dc6036418a406180a6018404280bf013232cc37a81431a7d026650c8c3100aa2c8496c88111156203c3f08817101a1e8419e8703061a1da40da834913620264ac68cad0caa150419896730196239c37390cd01da0b7446a40bf810a2a840308053143230c402a80c91cb6203c3f08025013202b4a45890504621d3c3a2831d05761b6204cc20704224c54046408580a6098402a805318621da450c8aa101322a840298c31010a02fc08f80551432034408ec4d5118103465508bb1010a084406881e9020e2c840a796750d1249a49998289138502fe5508061195202fc272966e810b084403080851952139455080bf0ada049c1d6819702561c946e640bf80aa014c6188769143202667c9833b192902165508bdf00aa014c618876917620bf442b88130ff2203c35a94730f0e098c61887690692521c65980851ce232b2042c6e7012218cc4e28c9480c3316c02a805318621da450c81b511861d640468c9500c207841488aa080a70474042805316420584184812d06b229dc04c8777003201541a78635016e05dc9858cb3004a5ccc62d8175180e02fc38f8ca882eb18d40ba877706124bbc0c8818d04ee326c5ef89070db208fc35582aa82ef058418484be817f1ba409f811f069a02fc5ef88051b2a2bea0bac6b10d7a1aec5ef96c905f20eda0b0c053010a0d641a38a76825b021450c4053810a014c50c40f180860732029c0692e9a02141ac8a7700aa2ec412980c908aa02348718bdf016e078c97289070fc608fc3ea80530406080432d82ad107902160788e35010a0dcc6378b00810b01541ac8a77010a04b43b28d170362041c6378b912e660472096cb25020e2ed2058c6352e9d015602a80b1159e2a8a08ec25301190216a22802480ab32c40428aa300aa38d461940bd817a30ca058c085023a02c4619411d996203c63be802481b3098c1e840bd816202160428024814f022c9f7408584b6036405e8caf0dce30cc3b38703154606cc06a80f106ce205c408880d1156029c591848b067a147419880850195029e05382e71961036665a9401196102f69138cb081632a8c02ac02519620c04bbd8b2300aa02c40bb879f102a5562058c08b0602286c0da802502ee1d9c19e9559102e204440688ab016202f464b8ce5195e0cc428e86e71372032a05ec3012ab20d240b0811b023a047c5f08cab0d8e05d2058c33d036a17fc0a180cb18ba32bc4578ce5192d01561808a1b036a32c402a879f102a4b641af8367196a0cbc19c876318122ecc35486f50d2e0e5c05e4055943632c4180815f036a0d6400c863901b2023405880b9020e325ca4492831766193c1ce819918ba0c940128cab025a0fe4472876f0a6a107402a87308333286c0da8639011a036405c8c972912041c5d980b11962006413a83b12e6a139c28b8113031e0664604832f199650ec9a441998ffa07d40304177804a32d46588629011614d40d1842e82eb00644578c5d09c2133c22e897f195e14a423a842b085e0ff49b2412d9866122c06c8ce5041103c661983011545032e198967309da503205ac0f1005502ce52982f916e5026628a835480c308440684025804a310c04c8c7900c2135405981751a0a2834130844d0c225dd463640b38132307404b83010366009462189951332032c046831b04ae283463d85db0ed2396c3ac8291059e0dec46c80b5101e31b40f080310e7618b40c180b30ffe0344103821117fa0c5c12881f30631032e0128c4300c2025c26d8c750d76026460e830118f206cc0bb8c7b04be283405b887d0b22242c11b8c7d17ae078430f82ef2e95018606580610132307404b830104ae095463d8a0d0ed20f040c388d8819701840128099183a025c18081b318860234065896f025a31d20bbc5db134904b663c8ab9004a01a2065c7b10f5e1e7c409887d0332281c5064061804a026460e8097060231e46218175011a08145068261089a1de46368643048e2f5c0308c75064a0e742309763264a110406587a680c300946218099183a025c0ba808d040a28341238bd704c21134636864318f21de43638177025a01842718b2709f63c42123c301023a4f4c0f187350e6e06da102c175011a009404c8c1d012e0c040d98c4304be31ec72d8291102607840f187af17ae25bc63a80632b2105d60128c4304ae09545094099812e096c5068253011a0094621825d18f6114463c890701322f5a012cc79004a05d404b41ef820e01e20bac10702e900965cd80251c6a) (ReplayFast.packedGroup 6 0x5afc9b58005103a208c7b7800d250e224c044820f1ef20cdc0d2410f805a0e04075c3c713fe01ea044cf531e920a9479c8091005a3dd42cf813107021a240448f3f061e03ac5be936b03b6007e1e3941b00f5004e79c8f49005a004c344816b094e12847b98f71003e3cfc044c2bb0f95007e3678f53054a1a047bb85e3061e03ac08792870fd6082c995826f04663db416482cb09f2123c796801f10ca02240fa410f9ea600b401c86810b6e3ddc09883810f4a227c087815f02ea1c0c3578d971c6a562a0bac02d1eea167c599416b82ea00b2001c02d000605ac0bac4ab1ef105ae01686d309423dc2009c02d092a3dba001c21f1e723d4c009830d072e3ddc2f1802d1eea167c7838f7900064c3a009c0131e0e3de2009c3971eee178c0e5831d005a3dd42cf8371138e3cfc00992db1e5a3dbc2e2867326264aaa0b4cf7503fe3c6a098c1311ee2058602b814b9eea3d240ff8f1b02a6052a098c1311ef204e47a4802d1eea0f647838f1b1ea612842ef414b83fa3cb2098c1c1005a127c26a802d07021e2c7a983c7067e257478d4083852a020c0984149835e25ea096c007092a4682095c50519fd049e17482a5055a0a647d7411d8356241430c4115a072009a082d77b171902fe05f8057274604144a19266820b015c1f2878a817f078405f8105022a5b5402b81fb09464062082c4a1017e07ec082811583c207da082c057203102fe9d38057017e05a47f740fb80820312048c02d0702006c06a80e529ea1e2c12a825b01f60a0c9f282670a4252ec2c1807b1a2a209c3cc80911db61bb44a496bd043a3402048cd15104e1e6406a8f490122025207dc01b29ea1e2c072825b070203541168153031200fc10f80d900f603c47a48f5b217903c60c28a5c81b316942cf922e81a702641b240cd804a032e04b80c9821201e2061cf21196501f60f78096806f0e04016c007008a001c020835d005a1db4141402d800e0114020802d006e0cac03e83970062018c12e82310f16006c02b8063008a4234061841f00a6127478240c380ae018c982831d174101f61ae8282806f0114061807d00ae00dc84640c38082135403e8943063a019c175801f052e590c36b407d808a00c4141402d800e01140168031019900b600380410ade01140168fc71ff2402c02b900707a600c47ca807d063a250c0bd90050186034cb21801f00cd01f6022802d1f8e00c47ca832b063a0114805856f1ff2015c8038fb717b240141cb802b003203242da94c50d0234742af8ae90036260c130873900fa0b92064d007201a402c8078fcd1a7a1c340f28566805b00ac156802c806f0b5ca5d402d808a006401b825f005a07241414037805615bc0228031006e03241419091240a0e5c02b80490b8e48bc84685a725621f1c3e6878110161e2c1e3801b0752101c1d582610e7210c490f84ad04420d641b482df07d2547c7ba923102c60aba064c0370b4207ec82992b10f9a202c3c58397212600ac022801b04c21ce411083591e5a058c1a08345061a1c34172855f212900c6020835c800f001c7f5803121a647840ff96d3227209044a194ba806300c48f18397019100c60648031000e3fac01b85a723060ab495887c7250e53847af85e3041608cc06540d180a2019a065c00700ae5b4c82187da8193032c89c4031800e3fac2d3830d00623d7c06480d101b203c48ed84c725b503c60038feb23ca559c3e6889322720aa430340d981a24794064830d01b2476c96d830529f503660038feb2ace1f3444992ab23050346064830d000e1a0c065913905725824b6940cba3c2001c0ff8fea8193442418791828063001c1038ce0800f08ac116821f1ebe478c8c190d300620c9c00391e524661c345044007800e442415d86830b6e08ac1938f5f0062087c869822d23c6224418694d50515001e11583271ebe00c410f90d3230608b48f1829929c60c3c1c780eb000e1f7c3ee91e52b021c0c3d487ef101616dc33786af021e09bc1a0831d05ee44e205ac4ab05e101162dc83c5008a232436e4045a982087c0a985b9008a49fc0a1801b078a073c15d86a9016a246413f82e315d2098205ac22b005616e4022927f00361ce478783c5297e041405a821f02a6050c6c18a33039e356c351956506160c8c2cb8363041a0ff4ba6805307361954064879502964892064c3a1038e2d2426c8337197902d610f81530b72011493f8143003652fc1e281cf260a02d40828d5b03a20d8a05aca33034652fcb9493050b7202d499686ae817f12842518ff6803b25d40294015803a00540334099ac6204240858acc81233d240b1912880d714d4012406180a6015450c8c3100d602440308bb1154200040218397060a1cc40788bdf09aa1fca030c061180e0264656806b012201540298c31143206d419693c5101e1ffca3e8bdf1286000204cc09101f601aa048c06b00c2301c02a8053186228640da8cb31d6a1ba447588170f4221145508091030606040a48cad017e009429880cb01921a440bf85ff0132037a065c397013250fa064c0c92bea483c1f38e791929032608e8e5e817f1da404593de812301ac04880ad004902460308c071966014c75a809100d630c450c88eb101e1ffca518263102222ac374805502f2145c211933081232ec40298c31143201846038cb31d6a01ac04880548133))) (q (ReplayFast.packedGroup 6 0x1640df80b507ae02ba01dc091005223c40078973008e0a1a014c8f1001e02442b7802912e60a1a014c02900761044ac2403b8052039c07d801b11e204d40208067008a5b1400a80e5001e024412f8d210856002c29b852902ba334416181d31baa062c2258ba71496042456240298036514a007c0e5010e00a400780cc8053006c01d801700b601ecb76818900ea10bcb62801501ce038c47886c90d9e14140558557090a13fc079870115524d4c2718d7519060ca4014407b807601d400d93ab002e5b14040805b010e5bd400a825501c623c403d8a5d1db61b24367949304f21aac2ab84e91ef62f22043c03b00ea23c436486cf010e025c00d93ab04aa135412f804700f6312c6098e5b0366204c3d793dd045204ec6228bd10236524c1bf8b410335021e01d86cf0d92005400d801704aa01d4478809100b6155c023808700da013cb5983b917920a1a043c03b0d9e1b2400d801700b6155cb7a801501ce038c03a94c105c216dc3518352808f14840c4806c8077024401d804680fb0244023cd05001500ee03a88f1003609549d583b9007601f401f8091003601b402396a28077006cb7a96c504aa0ee4063807500761a04040862712d6256448492650905020602d85e5085d00ee00d96f504aa0ee49d580c700ea23c403e803f010221bc4728d5b057a0fe44e7819305aa00ea040c03f04aa0ee4682807511e201b400d82c5213d01f603380511ab6220a03ac01b2989016ea628428808f01641ea909e8077006c94e8a5d00d900a609782bf099214141634023803600fc0c490350eae220a00fc0291fc200ac8c5803b2d7a007c153912e803f007c011802b231600a47f0803b2d7a0a3c02d80470ae2182c8e38f0f2b6d00ee1e3803b0f1644ba01dc023003e469c0bc8029007647147ac8fe1054e1c2403e403b8102007c7ac802302f21164015918b008e471c39385af199a467c03a815f00523f842d68116804700ec1cb912f08b2469c015918b003e008c03c80291fc2011c1538167238e068429196bc8077469c015918b003e3d64011807900523f848e2816700761c24b5e807d81aa467a01dc07d004700ac8c591a7003e00a47f0803b0b5a0224217842901aa0e1440e88532d7a0a3c8e28231010e016c1538571225e015c8dc84a101da0f94011823516423e4c329890d02063a4c23891b0804710f421d802281db016c03440d5a34e00ac8c580291fc20f1c291807b0f16011c89782a7238e347c24a91b1097240c2044d1a70056462c0148fe1072e050c89780890a4601ec1538cfd1a3e46fc24a8417236221b425c821b2b1d02068d3802b0101007e110802b00b6007c8c580291fc200ec06a912f072e4714988881d0f025af41478057237212842f680ed232e0f941d987db2362101c83540ed807a034206ac0291fc200ac8c5805b003e022615396bc80e710542438b5503b100a60158029045a4712014d18b0b4a08ac7ac80730ca602246a6882111464afc0144073a316469c1158f59007e16942ff807300b603544ff81532552222c8cb807b20d623846a6919f103a1e041d184310432285421785292636381c42c40d5867e0f1c8d3918b0b4a0f848cb821f219e08ac2f18f59006a3d6c6a68273089e20743c083a302a641aa039c0731e0e471a039c047074e462a023c371007216a4953881d104e1f44ab38fe1015e44bc1158f5900520f142bc8397238a011c8d8928700e6538476485e3061a08cc13493e52206079c83540af815e00ac8c5878d1fc102be015918b1456440c1768047015e46c47ac8153044a150a057c047236208b451591030956022c1c080af085e059c1dd40af804a24342144047a4de00ac8c592a7103a00e40768377007e019c10f804680b700ac02d801b11e244bc057818900f606f4b5140afa31602bc8e285a500b603947ac809711e244bc06a8fe1006a0a9c9588d1f0f9e042454d40afa34e462c0728f5901aa088c11690cf1fc216b47ad8081802e148a02dc8f100b62eac00d88f1225e016c01f8189002a01ec12d80f080b7469c06a80af233e006c02d80e502a63d642148fe104460204867405b886210cc02d9196815f462c05791c5082e46fc1cb912f045a3f841538cfc815f03948c585ff085e038c073815311e23f84897878d054e471c68f857f092a46c2014c21f219d0006000802788b20ef2000c459188e097c4c084590e723c3c12b800104ba38b41f083e3000a00a401f97690456087c9df80ef12c609f42bd82c1004e102c08e828c8053097c4c084590e720f8c01480ad022a05ba014c25f08b23c3c000825d1c5a00140148577015e08845d5827d023900a612f898108b23c3c000825d1c5a5c5c1f18005026208c430692170ee61c7c5e78029004a071429e82b082d3062402283e482c31164716414b807a3bfc21b41319302116471680e0821f0f9c13540eb898a496200fc03d003d004e0e4801308b20a0c12495648113011412f80ea802711640e48e2d002653045e740138392001622c85bc800700b409880031e3605847b880131ed20f2c25085c11e7e02243418381000a3d2415c83e512825554478888a811300b40018f1b02c23dc40098f6907965dc47bc40138296000c4a19267128100160b48003800608b410f8091021e004c7a98f391eee3d240168f750b3e04c401c82a5070e) (q (ReplayFast.packedGroup 6 0x22643e888a31a224afc304828f21761c0c120802b27ca2b4c2c285e722b50086013856f056e01040108015012605dc09d811702f61364ad28cba804300ec1b08d5b004101ce2b780a502621054150800100e603eca4481b901dd02962b780091f8a0adc8ab83db0b4e08ec02d91470b86177444c88a3044212f485d40938dba473c67f4009856e08ec2f080a501263f3c2cd856f07b60f9c47480091f850296052802b006223bc1568708814b15bc15b80a502b607ec2bb904e814b08842b7914d21860f3c2f4857720b5028e1f1803a813b08ec01882268137003c36e408b8116025a048ca590075022e0128c2300762964064408585da02fa035cabf17125dec5c2404397622dcc5dc84b5176d008e01d800f028634f469c8a2500ae3362007c08511fe01ac0428505297e1b4c03280230d52003c09788d7298206aa007c06b010a141437986c9047a52fc03280430116003c0d08d7d0509022e03580850a0a1bcc35386c90aaa08f4a5f80650ed6086ca7a8563029610ba042c065037a5a72035c1bd00ca5a740de80650d421a9c3b5806b0ade00c4014406b8d5201ac28d8f070ed6250c37a84dd0076019401183c7025e235c1c1845b013636947c596bd069501ae35386a100ca1aa434981bd2859019601186a900860d5c29a80988047008c354804301a5008e01180850a0a01ac0324085837a008c3b580a50d421a9c05180610122036c02986a10d4e02740518055011a040c0428089185206b405b844f011603743dd879b027e05044208bef185e39e429583ee81171a8435380a300aa014c0428089020630a42278091035a027404681bd0116009429a81a3021e10b2042c6a9008604d404880db0d421a9c0518055020602140788107153103c69e381af102e1e8427b409181b6014c35086a701460154081804301222bc458b8d6f16422c04717802481b70214029804301e22bc40e580db164103c602986a10d4e028c354808500860ce44af80db00c1021602986a900862b1c5c38085065e2df45d880dba6020092042c6a9010a2ec2052c5170e5d02163548053010a2ebc05280251c5e33940df4085810a029630e8024810b1aa40218ac700a62e1c02a8769278e205c4068085004a18a49808535014a2df2042c02300a61aa428b9735037e0474095402380a61aa4021871d0dea1c6c3798085158e03545be8baf170e2ec401180550ed2052440b87a1101a02940b297351722114406d40a5865e04fc6e193e7004a022c1f381a30859021604287ff101e1bd402986a90086008c0aa8abf00aa072c9e240858d4e03c437886f30dea1c7437180530d52010c3b58085157e072c0e680ff014a098c01181cf00aa062c3698561031e05e40d241cfac5229820c5c01f0e9e03842ed818a80a7097402941cd94d6041c5714085810a2c820e5c32d06722b8a07fc0ff28fa2c7a0a4cac702922df2098c38d0261004e00980ee838b06f498b41c3837a597a0e0c1bd26a505c60b88b76837f2e4402a80d5174e35bc5c341bd828600ea0bcc1eb01dd05c600b83970dba050c9f085af08b20e5c6ad814302f205c4a7c90ad045e08b48c8828f037a07040df83bf130a5cda0dfc1bf2941070613d81bf881a4a320dec459028605e41cb8d5b02e208b42a38259201245840ff922c8033193400c41178d76045a0d5d345056207fc13640a1869e02dc0504029ad3a06aa00cc01908cd002e005802880e7002c03941a9801606a200ec00b0039014e005805280c3002c03041bb80160b92080c00b020106ce00c896882df002c0b741ab80320b620aac00b02a9069600c8dfc8343002c10c419b80160e4a0ccc00b1005064e00c8926831b00644e541898016144a0c0c019134505fe00589a682f7002c50f4179801610fa0bbc00b12b505d600c86f682e300642b9409f8032027a0b5c00b0935059e0058ffc82bb002c5d4415780161bfa09ec00b1e1d04ee0058f92826b002c68b41318016121a097c01912cd047600c89608237002c6b8411780325812081c01912b103c600c893a81df002c13040ed8016070a075c00b13c1039e00589e881cb002c46e40e38016236a06ac00b13f5034600589fc818f002c4ea40bd8016275a05ac00b13bd02be00589ea8157002c4ed4091801627ca044c00b1405021e00589d28107002c4fc4081801627b203fc00b13cd01f600589e280f7002c4f7407580162742036c00b13b101a600589e480b7455c32d9158809b1a8c023c019055500ee0058068805309040f8826106060da41b5824d2d9a020a011c4592e2d006e01e80d107c9003e212807f085d002e00d800f11e200a40058023009a1dd47374023801e23c400580750046013cb59803a804701d402d801b001e23c49d5800b008e00a412a80e700da5644170802300fa311404b8c1316a204f462084d5023e06cc1a480c1037501d602d801b001e23c4005802904aa039c07194bb12e61b742718775095e580202dc01b11e200a400793ab0016011cb62801504aa039c072809104be500402d94bb00da08b4170821f2cee10bc280853702ba1a248b880eb0179016e478800f12e6002c478800f0075011e1c48a5c807734e40ab400b8122006c478800f12e60a1c0c4803b2756002c1638eda801723c40148091001e25cc14381890dba005c01d825500160ee4072822702e2) (ReplayFast.packedGroup 6 0x6d40118a2706ea4b6440b8097101a5cd41cc8517149a29440be92ed0dce069c2358603011d00d6048801a806750dc1984017802e006a017c0030075006e00d809d002203440178a5300662cdc483830716e500ce129802f80c6006e0698c6700d63b74009c0090075004600980ef000600f4629801b002603740089283166e18d40778033176e2dcc35a812303c602cc0db4011807a004c06e8ba10036113c22883fb07ee00e443c887b10fe218c3f28011005e006c228844f002600f45d080dd07f60fdc01c887f10f2218c43d87e5002203bcb9f966f166e02c45b9402f989a314c02140119772253c4a980dd01de13542728043176e294c0298307023e03e40d8845f0e7e00d41ce9489166e234c05081e1074601240a38145030a20cc01780108073004c06e8ba107ee2ee41f3803d01de00e401184e5177a2edc0298519128900e600980dd17420fdc0118519002603745d083f717720f9c0778023177a1b9c2778039176100f601e801b0026294c03580dd01de00cc5db8c4d007d00f6009801b00d603bc529803d09aa13945db803f823e230201ec01301de006c03080dd17420fdc5dc8023177a1b9c28c83e700d600e4277887f10323b74496403988ba117c4268bb6806b2edc5298c4d0965004e00d8213002601aa00dc01b01a900ce2b6819f2791006e068801b14b2031c0848080803703bc00bc0c70eea020c9e6808102120352009c033019a00cc0118013002e29345638bb5175e218406b801a802f004c01d8033036a113c011801714ae0dd45138a4b14a24f1429286e7102e293c4068238802f005c019c45114b2041200dc44f08a2005c5638b91175e2e9c4d08525023e2eb200bc44f08a204245628ac10a4a2b2408f84d91181004e67285292e6a2e3a003c0070075003e00186dc8013005c0a18009072a004c00b40098036002400b83c7001e3c0441387d106de007a00dc00f00360152012c38107c9006e32d8009002e0f1c0078f01104e1f441b79128802f002400180070702005c00d8f14802f001c004800f0006050c7e882b71f9e34ac00b800d80720f1c2d28387103e1e0c41387990f5603d404a800d00e201bc0888137026602ec3cd837d01bd005e0b18fbe80270f1c00794390011003e0018032800f05a4001c3e307c2004c02b8017007a019401f821f02a6011403c802500ca015c1f183e10026005c01e803f043e054c022807918ce005c1f18013007a10a4217806507c200fc10f8153008a01e400a80f30006160c2c5800707fa015c0808540800f1dc40078848800700f4009801507c6005c032805707c200fc10f8153008a040403c842f0852017c08e800701b2000c01a8052808b019c02580152912094c632805f1c462f24022406580ca00f400b80ad07d601e401e8013002a0f8c00b80f3009e094c3bb80a8815b0194124805707c20c442238079032203a2032c3e3002e004c01e801500ae0a0c2738065023a0454118406587c6004c01e805707c20c440128078807b04f400b805700260f8401e822b015a15dc08c804b00ca0c4418f81812d0201e420c969d26360172032c057045615dc1418013015a139c08e4035878e0f8c0038035070a208400b8065018a04f42f240c5800e125401a812d121e0d0c9104065800e00d42558ee105a20d0c8744025a6360094223819128fe0db40e04025a6361d2466781c1001e070a009c4e7012e015c00980e1062201e463380c900a5004e02b80250026005c1f180c5078e022c0328301012d01960038003006a03641c2881d250e08cc8b28ec9217a087c1208282804b0314012828500ca1dc4721931b02e100961f18007002e03640628003006a0f841e38385104e1e6498d80250a8e55841ad4025804a000c065815f037205cc6b68df70a92342490940c580ae03142bb822b05050316273805701c20c441f084d5078e139464080c50232050c07e811a818b03140118c6704b208842bb854705422a1a062c09718460624751802301fd009e01380c4823b047406240e7842a319206dc23300f1009e06d851f01cd0006000802680170004005411d800206a200ec00100390156000805480c3000403041018002040208bc0011ba9043e0008dee8207000420040ff8002093a078c001033103be000817e81db00040bb40e7800205aa070c00102cd0376000815c81b700040ab40c5800204ea05fc00101cd02960008af88147000452a409d80022eea049c00114f901e600080ee805307143b8867f005101ce01e83a502da066a002c31d0db9000612e803b02c2000403180e08003018c000800501a500060e4800080bb15040f6405b88c2146c132853e808b03b40624033873e0022013c0ef048202b4118402182c6232c006812080130024010803b004e050c7e0800700b215dc54e91432282196c7a18033008a01e40b19122808b3d0c124815f00ba067489b90b70c1a114c2068446804f050c7e08a9d228601642bb8f430852009c85b8241224653fc9f294bb061a15e42c2894902c6077c381870d0d5e4512013cfc10066001c8a0865b153a12f40ce84d7113e4a1ca708333224500860048007045a450c1158f43004e053401040278b364502010c21f22460ad485b4009808a028c01682b7013a08ec004856f00e6008402d8fc522ae451c7a385a707b6170c0ea85dd113a)))) (q (q (ReplayFast.packedGroup 5 0xc2bb81ff003e0a8c0088c5300330bb403c801901e101360eb816e8093094c01940398eee013c0178594806700cc03c8213148100ce03c803300260c24008810b011900ce03c821305da0be417f8011167e01e4629803909aa00cc01d4047800e5bea01ec41f07c900ce019807900062af49f280150aee52ec2c18277037500ce0198003157a0bcc9f2403380f2004409e800309963aec1839642802f00f40194001802e0004030810914f5000601d801700023b7c02340018002011e03180088003005c57b81bd05ea011416d80070002022a022c125025206cc785403dae3e00d200bc03b002e015404580932ef604240524017802e14940458ce5008a00f4273977b022628b40c8810d0022018c0238dcf009900f601e80170116339402280492ef6042457a4049808a136400b808b08be339429284e70286011cb909239243a196c91b403d802e14940458ce5008a29e4273977b02262bcc0c8803d008f018c09e82170db60602022c08b14ee005c273977b02262bc40c8803d000a041c008403d820e004435186ab008d005e273808b002e30a4b948aef021229d200bc03d01165ca4227807b0112042400b403d805a0e0402283e526ba0d4401e404586a21a3a021c085006500fe77b8034807b001c14140398eba0aec57d4035857e049c008403382b20b1c008401b84ee004200bc0970036008c057803900da005c01a803300d201d40a083c926f5006e00d80eb006601a422e845f0f6e01f200dc03900da00cc034801700ea006c0de8703066221842a080a68073084c03f4035806601a400b80750a3a006a019c07f0066025c05f852919ca5cd405a844b015500ce05f8023015e1d9401980870c6a13ac00b807501c6039403f821300da055419e92d92786233440b880f0c06180442287e10ffe025c67280b5018256f4a12820700ee563421a80bd0dca03dc33b81948067006c03f80970a525cd405f807f012e339405a86330066005c03a80ab042601b419e85db277500ce05f80330156112c04b93cf016900ce04b803d00fd006e01180ae802f01fcbbd80968023006c008821300d5004602288170f42005c01f8011036a00cc0c380de8067006c022804300765cd428b877509ce0e6400b803f0022205c40687a1101e00d40da8349004600cc5688acb007202ec9ea80b701720f9c5579283158900e60da818301bd00ce00d804300761dd42738399007200cc0848bae806701144078039002e06d41a48023028202ec05b80b902122ed40468033174d011601f8e5b0071010e01a80cc807f00d408b403d8a525cd201cc02314ae028c008803b0036139c3ba8035002e) (q (ReplayFast.packedGroup 4 0x2c0eb831d058d002e01481d7001a002c18e8058801700ec017814303ae3564014801d001a0a3c97987cf0f2e009400f91fd23e63d94005801302720082005c2b90016443c64290d6804b003401d801d03ae0092014c00d051e00ec1e396bc804b07fc009800b02dd00360eb8011001a00943aa802900210096008802500530ab40154025802200941538012804b0034008813d03ae015416982ad09a5003600882ad0702004401d802f028600740eb8025054e0acc14e801300c60034982801f03f600a4229804720ca196c0874029807600bc1f2400d82be0d6c3a981510702004401d802f028604f400f80291eba132c0218de71c7a0032014c01f070200440a195b71abe3cec75d8dcb220a1fb400640258076013400ec03f00760024001801d00c60bac08c857704a60144012803d07ca0e5c20a838b019e00a41848102804b00fc01d800900c60d642bb801d072e075c1d2807302be009402b8bdb03ae356483d804f00aa1c44404405780565b62012c03b00060464028802480ab075c14d401d8232014401f803b0012018c110800303ae015400882ad11a200ac1d9801c80ab00fc01d831d0011013e72391fc807f00ec0ff82ed03ae000c09e81190aee012c00f82a30022006498d804f01361b74ba6805d044200fa027c1190096) (ReplayFast.packedGroup 3 0xda41b58015027a008400f8025052605440b68d5f268a014a012c28f04e21d4c0dd401f8026018c1b5813d0006007a010c13d0006001c147802b01f64c140cb814f02a20a046af82710b6a56dc0ba8ebb00a6008c0e383350185007e0038280803b018c009828f00064c1404c805280270c74008400d808a0b6a005c3eb1755001601d800d00160e041b083df006200b40258005000201e403194890026039c180818d01d90016006831d005e00ec005930506c2012c1c0802d006201041ef800d051e050c00e81d70026089c12183c303fe07e4384838b21124ccc3bb8c67000a008c6ad81930736009c02d400b801a))) (q (ReplayFast.packedGroup 2 0x1c1da85770b0606ea000c0070026002400e814300260024011800101b6004409e8221003e00840058017001a0912008c0190021002e0058032801b00340084025846652ea010c2410065007e1088032803304f4001800700f205bc52d85770496006200ec2fb0001004e3c58005800a004c003801d00c6) (q (ReplayFast.packedGroup 1 0x140078001000e00d4341800900064c6c1ac800b157a04e453b84a1093a016429f85b507be00dc02091cf013e0472005c0490016006c012400b802a) (ReplayFast.packedGroup 0 0x7600040028c67000a00240038003000200e41528baa8007)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok38329 : (runProg 6 (evenMask 217) (s38329,get4 s38329 0) p38329).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H1_R1_H3_R1_H1_R1_H3_R1_H4_R1.H2 := by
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
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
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
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z578 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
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
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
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
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z734 := (m.upC 14 0 [12, 46] (by decide))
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
  have Z753 := (m.upC 14 1 [10, 46] (by decide))
  have Z754 := (m.upC 14 1 [6, 30] (by decide))
  have Z757 := (m.lowC 14 1 [15, 12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z763 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z766 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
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
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z979 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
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
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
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
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1241 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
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
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1295 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1298 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1304 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1307 := (m.upC 25 0 [29, 9, 57] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1318 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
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
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1454 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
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
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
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
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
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
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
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
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2037 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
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
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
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
  have Z2341 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2355 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2369 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2372 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2374 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2389 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2399 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2400 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2492 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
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
  have Z2516 := (m.upC 48 0 [50, 32] (by decide))
  have Z2517 := (m.upC 48 0 [50, 16] (by decide))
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
  have Z2539 := (m.upC 48 1 [32, 16] (by decide))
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
  have Z2572 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2576 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2596 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2634 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2635 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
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
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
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
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2873 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2917 := (m.upC 56 0 [57, 60, 48] (by decide))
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
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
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
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3035 := (m.upC 58 0 [62, 50, 42] (by decide))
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
  have Z3071 := (m.sepC 59 (by decide))
  have Z3100 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3101 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3109 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3110 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3137 := (m.upC 60 0 [62, 56, 28] (by decide))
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
  have Z3182 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3190 := (m.upC 61 0 [63, 57, 29] (by decide))
  have Z3192 := (m.upC 61 0 [63, 53, 29] (by decide))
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
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3217 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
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
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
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
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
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
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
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
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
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
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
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
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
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
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3973 := (m.poolC true [7, 11] [16] 0 0 (by decide))
  have Z3975 := (m.poolC true [7, 11] [32] 0 0 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4062 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4070 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4108 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4150 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4153 := (m.poolC true [13, 37] [16] 0 0 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4174 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4314 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4334 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4341 := (m.poolC true [22, 41] [16] 0 0 (by decide))
  have Z4342 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4343 := (m.poolC true [22, 41] [32] 0 0 (by decide))
  have Z4350 := (m.poolC true [22, 44] [16] 1 0 (by decide))
  have Z4354 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4366 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4376 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [25, 44] [32] 0 1 (by decide))
  have Z4405 := (m.poolC true [25, 47] [16] 0 0 (by decide))
  have Z4406 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4407 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4418 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4420 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4450 := (m.poolC true [26, 44] [16] 1 0 (by decide))
  have Z4454 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4474 := (m.poolC true [28, 35] [16] 1 0 (by decide))
  have Z4478 := (m.poolC true [28, 37] [16] 1 0 (by decide))
  have Z4494 := (m.poolC true [28, 44] [16] 1 0 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 44] [16] 1 0 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4540 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4554 := (m.poolC true [35, 37] [16] 1 0 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4576 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4593 := (m.poolC true [37, 41] [16] 0 0 (by decide))
  have Z4594 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [37, 44] [32] 0 1 (by decide))
  have Z4606 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4608 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4610 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4618 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4637 := (m.poolC true [38, 55] [16] 0 0 (by decide))
  have Z4646 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4654 := (m.poolC true [41, 44] [16] 1 0 (by decide))
  have Z4657 := (m.poolC true [41, 47] [16] 0 0 (by decide))
  have Z4658 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4659 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4660 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4662 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4678 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4690 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4694 := (m.poolC true [44, 47] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [44, 61] [16] 1 0 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 44] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 44] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 44] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5891 := (m.poolC false [18] [30, 46] 1 0 (by decide))
  have Z5907 := (m.poolC false [27] [30, 46] 1 0 (by decide))
  have Z5915 := (m.poolC false [33] [30, 46] 1 0 (by decide))
  have Z5918 := (m.poolC false [34] [30, 46] 0 1 (by decide))
  have Z5935 := (m.poolC false [43] [30, 46] 1 0 (by decide))
  have Z5942 := (m.poolC false [51] [30, 46] 0 1 (by decide))
  have Z5943 := (m.poolC false [51] [30, 46] 1 0 (by decide))
  have Z5951 := (m.poolC false [57] [30, 46] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6035 := (m.poolC false [5, 17] [46] 0 0 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 18] [30] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6043 := (m.poolC false [5, 20] [46] 0 0 (by decide))
  have Z6052 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 29] [30] 1 0 (by decide))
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
  have Z6078 := (m.poolC false [5, 40] [30] 1 0 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 43] [30] 1 0 (by decide))
  have Z6083 := (m.poolC false [5, 43] [46] 0 0 (by decide))
  have Z6084 := (m.poolC false [5, 43] [46] 0 1 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6092 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 53] [30] 1 0 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6099 := (m.poolC false [5, 57] [46] 0 0 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6170 := (m.poolC false [17, 18] [30] 1 0 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6176 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6185 := (m.poolC false [17, 27] [30] 0 0 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6188 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6190 := (m.poolC false [17, 29] [30] 1 0 (by decide))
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
  have Z6206 := (m.poolC false [17, 39] [30] 1 0 (by decide))
  have Z6207 := (m.poolC false [17, 39] [46] 0 0 (by decide))
  have Z6208 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6210 := (m.poolC false [17, 40] [30] 1 0 (by decide))
  have Z6211 := (m.poolC false [17, 40] [46] 0 0 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6214 := (m.poolC false [17, 43] [30] 1 0 (by decide))
  have Z6215 := (m.poolC false [17, 43] [46] 0 0 (by decide))
  have Z6216 := (m.poolC false [17, 43] [46] 0 1 (by decide))
  have Z6219 := (m.poolC false [17, 45] [46] 0 0 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6223 := (m.poolC false [17, 51] [46] 0 0 (by decide))
  have Z6224 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6227 := (m.poolC false [17, 53] [46] 0 0 (by decide))
  have Z6228 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6234 := (m.poolC false [18, 20] [30] 1 0 (by decide))
  have Z6236 := (m.poolC false [18, 20] [46] 0 1 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6250 := (m.poolC false [18, 29] [30] 1 0 (by decide))
  have Z6252 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6254 := (m.poolC false [18, 33] [30] 1 0 (by decide))
  have Z6255 := (m.poolC false [18, 33] [46] 0 0 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6258 := (m.poolC false [18, 34] [30] 1 0 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6262 := (m.poolC false [18, 36] [30] 1 0 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6266 := (m.poolC false [18, 39] [30] 1 0 (by decide))
  have Z6268 := (m.poolC false [18, 39] [46] 0 1 (by decide))
  have Z6270 := (m.poolC false [18, 40] [30] 1 0 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6274 := (m.poolC false [18, 43] [30] 1 0 (by decide))
  have Z6276 := (m.poolC false [18, 43] [46] 0 1 (by decide))
  have Z6278 := (m.poolC false [18, 45] [30] 1 0 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6282 := (m.poolC false [18, 51] [30] 1 0 (by decide))
  have Z6283 := (m.poolC false [18, 51] [46] 0 0 (by decide))
  have Z6286 := (m.poolC false [18, 53] [30] 1 0 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6302 := (m.poolC false [20, 27] [30] 1 0 (by decide))
  have Z6304 := (m.poolC false [20, 27] [46] 0 1 (by decide))
  have Z6308 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6316 := (m.poolC false [20, 34] [46] 0 1 (by decide))
  have Z6323 := (m.poolC false [20, 39] [46] 0 0 (by decide))
  have Z6328 := (m.poolC false [20, 40] [46] 0 1 (by decide))
  have Z6330 := (m.poolC false [20, 43] [30] 1 0 (by decide))
  have Z6331 := (m.poolC false [20, 43] [46] 0 0 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6339 := (m.poolC false [20, 51] [46] 0 0 (by decide))
  have Z6346 := (m.poolC false [20, 57] [30] 1 0 (by decide))
  have Z6348 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6402 := (m.poolC false [24, 27] [30] 1 0 (by decide))
  have Z6404 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6405 := (m.poolC false [24, 29] [30] 0 0 (by decide))
  have Z6408 := (m.poolC false [24, 29] [46] 0 1 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6411 := (m.poolC false [24, 33] [46] 0 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6420 := (m.poolC false [24, 36] [46] 0 1 (by decide))
  have Z6423 := (m.poolC false [24, 39] [46] 0 0 (by decide))
  have Z6424 := (m.poolC false [24, 39] [46] 0 1 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6430 := (m.poolC false [24, 43] [30] 1 0 (by decide))
  have Z6431 := (m.poolC false [24, 43] [46] 0 0 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6439 := (m.poolC false [24, 51] [46] 0 0 (by decide))
  have Z6440 := (m.poolC false [24, 51] [46] 0 1 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6450 := (m.poolC false [27, 29] [30] 1 0 (by decide))
  have Z6452 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6455 := (m.poolC false [27, 33] [46] 0 0 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6459 := (m.poolC false [27, 34] [46] 0 0 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6462 := (m.poolC false [27, 36] [30] 1 0 (by decide))
  have Z6464 := (m.poolC false [27, 36] [46] 0 1 (by decide))
  have Z6466 := (m.poolC false [27, 39] [30] 1 0 (by decide))
  have Z6468 := (m.poolC false [27, 39] [46] 0 1 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6474 := (m.poolC false [27, 43] [30] 1 0 (by decide))
  have Z6476 := (m.poolC false [27, 43] [46] 0 1 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6483 := (m.poolC false [27, 51] [46] 0 0 (by decide))
  have Z6486 := (m.poolC false [27, 53] [30] 1 0 (by decide))
  have Z6488 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6499 := (m.poolC false [29, 34] [46] 0 0 (by decide))
  have Z6500 := (m.poolC false [29, 34] [46] 0 1 (by decide))
  have Z6503 := (m.poolC false [29, 36] [46] 0 0 (by decide))
  have Z6504 := (m.poolC false [29, 36] [46] 0 1 (by decide))
  have Z6506 := (m.poolC false [29, 39] [30] 1 0 (by decide))
  have Z6507 := (m.poolC false [29, 39] [46] 0 0 (by decide))
  have Z6511 := (m.poolC false [29, 40] [46] 0 0 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6514 := (m.poolC false [29, 43] [30] 1 0 (by decide))
  have Z6515 := (m.poolC false [29, 43] [46] 0 0 (by decide))
  have Z6520 := (m.poolC false [29, 45] [46] 0 1 (by decide))
  have Z6522 := (m.poolC false [29, 51] [30] 1 0 (by decide))
  have Z6523 := (m.poolC false [29, 51] [46] 0 0 (by decide))
  have Z6524 := (m.poolC false [29, 51] [46] 0 1 (by decide))
  have Z6526 := (m.poolC false [29, 53] [30] 1 0 (by decide))
  have Z6528 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6529 := (m.poolC false [29, 57] [30] 0 0 (by decide))
  have Z6531 := (m.poolC false [29, 57] [46] 0 0 (by decide))
  have Z6532 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6543 := (m.poolC false [33, 39] [46] 0 0 (by decide))
  have Z6544 := (m.poolC false [33, 39] [46] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 40] [30] 1 0 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6551 := (m.poolC false [33, 43] [46] 0 0 (by decide))
  have Z6552 := (m.poolC false [33, 43] [46] 0 1 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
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
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6583 := (m.poolC false [34, 43] [46] 0 0 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6592 := (m.poolC false [34, 51] [46] 0 1 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6599 := (m.poolC false [34, 57] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6603 := (m.poolC false [36, 39] [46] 0 0 (by decide))
  have Z6604 := (m.poolC false [36, 39] [46] 0 1 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6610 := (m.poolC false [36, 43] [30] 1 0 (by decide))
  have Z6611 := (m.poolC false [36, 43] [46] 0 0 (by decide))
  have Z6612 := (m.poolC false [36, 43] [46] 0 1 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6627 := (m.poolC false [36, 57] [46] 0 0 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6631 := (m.poolC false [39, 40] [46] 0 0 (by decide))
  have Z6632 := (m.poolC false [39, 40] [46] 0 1 (by decide))
  have Z6634 := (m.poolC false [39, 43] [30] 1 0 (by decide))
  have Z6635 := (m.poolC false [39, 43] [46] 0 0 (by decide))
  have Z6636 := (m.poolC false [39, 43] [46] 0 1 (by decide))
  have Z6639 := (m.poolC false [39, 45] [46] 0 0 (by decide))
  have Z6640 := (m.poolC false [39, 45] [46] 0 1 (by decide))
  have Z6642 := (m.poolC false [39, 51] [30] 1 0 (by decide))
  have Z6643 := (m.poolC false [39, 51] [46] 0 0 (by decide))
  have Z6644 := (m.poolC false [39, 51] [46] 0 1 (by decide))
  have Z6647 := (m.poolC false [39, 53] [46] 0 0 (by decide))
  have Z6651 := (m.poolC false [39, 57] [46] 0 0 (by decide))
  have Z6652 := (m.poolC false [39, 57] [46] 0 1 (by decide))
  have Z6654 := (m.poolC false [40, 43] [30] 1 0 (by decide))
  have Z6655 := (m.poolC false [40, 43] [46] 0 0 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6662 := (m.poolC false [40, 51] [30] 1 0 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6664 := (m.poolC false [40, 51] [46] 0 1 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6671 := (m.poolC false [40, 57] [46] 0 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6674 := (m.poolC false [43, 45] [30] 1 0 (by decide))
  have Z6675 := (m.poolC false [43, 45] [46] 0 0 (by decide))
  have Z6676 := (m.poolC false [43, 45] [46] 0 1 (by decide))
  have Z6678 := (m.poolC false [43, 51] [30] 1 0 (by decide))
  have Z6679 := (m.poolC false [43, 51] [46] 0 0 (by decide))
  have Z6680 := (m.poolC false [43, 51] [46] 0 1 (by decide))
  have Z6682 := (m.poolC false [43, 53] [30] 1 0 (by decide))
  have Z6683 := (m.poolC false [43, 53] [46] 0 0 (by decide))
  have Z6684 := (m.poolC false [43, 53] [46] 0 1 (by decide))
  have Z6686 := (m.poolC false [43, 57] [30] 1 0 (by decide))
  have Z6687 := (m.poolC false [43, 57] [46] 0 0 (by decide))
  have Z6688 := (m.poolC false [43, 57] [46] 0 1 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6692 := (m.poolC false [45, 51] [46] 0 1 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6699 := (m.poolC false [45, 57] [46] 0 0 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6702 := (m.poolC false [51, 53] [30] 1 0 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6704 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6707 := (m.poolC false [51, 57] [46] 0 0 (by decide))
  have Z6708 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6711 := (m.poolC false [53, 57] [46] 0 0 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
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
  have Z6928 := (m.poolC false [5, 18, 45] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 24, 39] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 39, 40] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 40, 43] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [17, 18, 45] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [17, 20, 40] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [17, 24, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [17, 27, 40] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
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
  have Z7262 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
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
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [18, 20, 24] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [18, 20, 40] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [18, 20, 45] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [18, 20, 57] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [18, 24, 27] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [18, 24, 36] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [18, 24, 45] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [18, 27, 40] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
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
  have Z7353 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [18, 33, 45] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [18, 36, 40] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [18, 36, 43] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [18, 36, 53] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [18, 39, 45] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [18, 40, 43] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [18, 40, 51] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [18, 43, 45] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [18, 43, 57] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [18, 45, 51] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [18, 45, 53] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [18, 45, 57] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [20, 24, 27] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [20, 27, 45] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [20, 29, 36] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [20, 29, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [20, 29, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [20, 36, 53] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [20, 39, 40] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [20, 39, 43] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [20, 39, 57] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [20, 43, 45] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [24, 27, 33] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [24, 27, 51] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [24, 29, 33] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [24, 29, 43] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [24, 29, 45] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [24, 33, 39] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [24, 33, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [24, 36, 43] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [24, 39, 43] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [24, 43, 57] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [27, 29, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [27, 29, 36] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [27, 34, 45] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [27, 36, 45] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [27, 36, 57] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [27, 39, 40] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [27, 40, 43] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [27, 40, 45] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [27, 40, 51] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [27, 40, 53] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 40] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [29, 36, 39] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [29, 36, 43] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 36, 51] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [29, 39, 40] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [29, 40, 43] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [29, 40, 45] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 40, 51] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [29, 40, 53] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [29, 40, 57] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [29, 43, 53] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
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
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 39, 45] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [36, 40, 43] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [36, 43, 45] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 43, 57] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [39, 40, 43] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [39, 40, 51] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [39, 40, 53] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [39, 40, 57] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [40, 43, 45] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [40, 43, 51] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [40, 43, 53] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [40, 43, 57] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [40, 45, 51] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 53] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h10 h20 h38 h48 h68 h76 h84 h86 h88 h94 h104 h106 h116 h124
  have u10 := posOk (f:=f) (i:=10) ((cell (p:=z) (x:=9) (s:=0) (by decide) (by decide)).mpr h10)
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := negOk (f:=f) (i:=48) (fun eq => h48 ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := posOk (f:=f) (i:=68) ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mpr h68)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u1 := Z1
  have u65 := Z2
  have u4 := (R u68 Z141 68)
  have u74 := (R u10 Z459 10)
  have u15 := Z724
  have u79 := Z725
  have u22 := (R u86 Z1076 86)
  have u24 := (R u88 Z1182 88)
  have u49 := Z2507
  have u113 := Z2508
  have u60 := (R u124 Z3071 124)
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s38329 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3591,(R Z7265 u104 104),(R u1 Z3 1)⟩,⟨(R (R u20 (R Z991 u4 4) 20) u24 24),(R Z4845 u48 48),Z7768,(R (R u20 (R Z991 u4 4) 20) u24 24)⟩,⟨Z1907,(R Z5677 u38 38),Z1907,Z1907⟩,⟨Z2755,Z6464,Z2755,Z2755⟩⟩,⟨⟨(R u65 Z232 65),Z3742,Z7361,(R u65 Z232 65)⟩,⟨Z1273,(R (R Z5012 u38 38) u76 76),Z1273,Z1273⟩,⟨(R Z2134 u106 106),(R (R Z5803 u38 38) u48 48),(R Z2134 u106 106),(R Z2134 u106 106)⟩,⟨(R u113 Z2946 113),(R Z6591 u116 116),(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨(R u10 Z460 10),(R (R Z4108 u48 48) u76 76),(R Z7584 u94 94),(R u10 Z460 10)⟩,⟨(R u20 Z1411 20),(R Z5150 u106 106),(R u20 Z1411 20),(R u20 Z1411 20)⟩,⟨Z2330,Z6080,Z2330,Z2330⟩,⟨Z3175,Z6700,Z3175,Z3175⟩⟩,⟨⟨(R u15 Z731 15),(R Z4540 u48 48),(R Z7689 u94 94),(R u15 Z731 15)⟩,⟨Z1712,Z5531,Z1712,Z1712⟩,⟨(R u113 Z2529 113),Z6256,(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨Z3318,(R Z7028 u116 116),Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3635,(R Z7287 u116 116),(R u65 Z26 65)⟩,⟨(R u88 (R u86 Z1105 86) 88),(R Z4894 u48 48),(R Z7821 u104 104),(R u88 (R u86 Z1105 86) 88)⟩,⟨Z1969,(R Z5720 u38 38),Z1969,Z1969⟩,⟨(R u86 Z2795 86),(R Z6503 u94 94),(R u86 Z2795 86),(R u86 Z2795 86)⟩⟩,⟨⟨Z286,Z3811,Z7390,Z286⟩,⟨(R u10 Z1298 10),(R (R (R Z5038 u48 48) u76 76) u106 106),(R u10 Z1298 10),(R u10 Z1298 10)⟩,⟨(R u10 Z2151 10),Z5829,(R u10 Z2151 10),(R u10 Z2151 10)⟩,⟨(R u124 Z2992 124),(R Z6620 u116 116),(R u124 Z2992 124),(R u124 Z2992 124)⟩⟩,⟨⟨(R u15 Z530 15),(R Z4174 u48 48),Z7632,(R u15 Z530 15)⟩,⟨Z1493,(R (R Z5174 u48 48) u106 106),Z1493,Z1493⟩,⟨(R (R Z2369 u38 38) u48 48),Z6172,(R (R Z2369 u38 38) u48 48),(R (R Z2369 u38 38) u48 48)⟩,⟨Z3214,Z6917,Z3214,Z3214⟩⟩,⟨⟨(R u79 Z752 79),(R (R Z4608 u38 38) u48 48),(R (R Z7712 u94 94) u104 104),(R u79 Z752 79)⟩,⟨Z1782,(R (R Z5555 u38 38) u48 48),Z1782,Z1782⟩,⟨(R u49 Z2545 49),Z6288,(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨Z3397,(R Z7191 u94 94),Z3397,Z3397⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3680,Z7322,(R u68 (R u65 Z65 65) 68)⟩,⟨(R u88 Z1156 88),(R (R Z4962 u48 48) u76 76),(R Z7841 u116 116),(R u88 Z1156 88)⟩,⟨(R Z2024 u104 104),(R Z5753 u38 38),(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨(R u127 Z2837 127),(R Z6532 u94 94),(R u127 Z2837 127),(R u127 Z2837 127)⟩⟩,⟨⟨(R u15 Z320 15),Z3849,Z7430,(R u15 Z320 15)⟩,⟨(R Z1336 u94 94),Z5105,(R Z1336 u94 94),(R Z1336 u94 94)⟩,⟨Z2224,(R Z5865 u48 48),Z2224,Z2224⟩,⟨(R u127 Z3057 127),(R Z6651 u104 104),(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R u15 Z622 15),Z4366,(R Z7649 u116 116),(R u15 Z622 15)⟩,⟨(R Z1521 u22 22),Z5443,(R Z1521 u22 22),(R Z1521 u22 22)⟩,⟨(R Z2397 u106 106),Z6202,(R Z2397 u106 106),(R Z2397 u106 106)⟩,⟨(R u63 Z3244 63),Z6970,(R u63 Z3244 63),(R u63 Z3244 63)⟩⟩,⟨⟨(R u79 Z794 79),(R Z4694 u48 48),(R Z7728 u94 94),(R u79 Z794 79)⟩,⟨Z1814,(R Z5589 u38 38),Z1814,Z1814⟩,⟨(R u49 Z2596 49),(R Z6339 u116 116),(R u49 Z2596 49),(R u49 Z2596 49)⟩,⟨Z3460,Z7228,Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R (R (R u68 Z188 68) u76 76) u84 84),Z3718,(R Z7343 u94 94),(R (R (R u68 Z188 68) u76 76) u84 84)⟩,⟨(R u88 (R Z1233 u84 84) 88),(R (R Z4984 u76 76) u106 106),(R u88 (R Z1233 u84 84) 88),(R u88 (R Z1233 u84 84) 88)⟩,⟨Z2093,Z5774,Z2093,Z2093⟩,⟨(R Z2882 u24 24),(R Z6560 u116 116),(R Z2882 u24 24),(R Z2882 u24 24)⟩⟩,⟨⟨(R (R Z379 u4 4) u24 24),Z4002,Z7466,(R (R Z379 u4 4) u24 24)⟩,⟨Z1381,(R Z5129 u38 38),Z1381,Z1381⟩,⟨Z2273,Z6052,Z2273,Z2273⟩,⟨(R u124 (R Z3123 u116 116) 124),Z6675,(R u124 (R Z3123 u116 116) 124),(R u124 (R Z3123 u116 116) 124)⟩⟩,⟨⟨(R u10 Z676 10),Z4466,(R Z7669 u104 104),(R u10 Z676 10)⟩,⟨(R Z1628 u24 24),(R (R Z5490 u48 48) u106 106),(R Z1628 u24 24),(R Z1628 u24 24)⟩,⟨Z2503,(R Z6224 u116 116),Z2503,Z2503⟩,⟨(R u127 Z3263 127),Z6995,(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨Z917,(R (R Z4744 u76 76) u106 106),(R (R Z7751 u104 104) u116 116),Z917⟩,⟨(R u68 Z1853 68),(R Z5635 u106 106),(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨(R u49 Z2706 49),Z6431,(R u49 Z2706 49),(R u49 Z2706 49)⟩,⟨Z3536,(R (R Z7245 u94 94) u116 116),Z3536,Z3536⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3601,(R Z7274 u104 104),(R u1 Z8 1)⟩,⟨(R Z1044 u22 22),(R Z4864 u48 48),(R Z7781 u104 104),(R Z1044 u22 22)⟩,⟨Z1919,(R Z5690 u106 106),Z1919,Z1919⟩,⟨(R (R Z2777 u22 22) u38 38),Z6474,(R (R Z2777 u22 22) u38 38),(R (R Z2777 u22 22) u38 38)⟩⟩,⟨⟨Z244,Z3749,(R Z7374 u116 116),Z244⟩,⟨Z1285,(R Z5020 u76 76),Z1285,Z1285⟩,⟨Z2139,(R Z5810 u38 38),Z2139,Z2139⟩,⟨(R u113 Z2955 113),Z6599,(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R u10 Z472 10),Z4142,(R Z7590 u104 104),(R u10 Z472 10)⟩,⟨(R u124 Z1433 124),(R Z5157 u38 38),(R u124 Z1433 124),(R u124 Z1433 124)⟩,⟨Z2340,Z6087,Z2340,Z2340⟩,⟨Z3192,(R Z6706 u116 116),Z3192,Z3192⟩⟩,⟨⟨(R u15 Z739 15),(R Z4564 u106 106),(R Z7693 u94 94),(R u15 Z739 15)⟩,⟨(R Z1737 u38 38),(R Z5538 u48 48),(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨(R u113 Z2533 113),Z6264,(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨Z3324,Z7036,Z3324,Z3324⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3642,Z7292,(R u65 Z31 65)⟩,⟨(R u86 Z1112 86),(R Z4908 u76 76),(R Z7825 u104 104),(R u86 Z1112 86)⟩,⟨(R Z1973 u104 104),(R Z5725 u106 106),(R Z1973 u104 104),(R Z1973 u104 104)⟩,⟨(R u86 Z2799 86),(R Z6511 u94 94),(R u86 Z2799 86),(R u86 Z2799 86)⟩⟩,⟨⟨(R u86 Z290 86),Z3817,Z7394,(R u86 Z290 86)⟩,⟨Z1303,(R (R Z5047 u48 48) u76 76),Z1303,Z1303⟩,⟨(R u10 Z2155 10),(R (R Z5839 u48 48) u106 106),(R u10 Z2155 10),(R u10 Z2155 10)⟩,⟨(R u124 Z3004 124),Z6628,(R u124 Z3004 124),(R u124 Z3004 124)⟩⟩,⟨⟨(R u79 Z555 79),Z4314,(R (R Z7636 u94 94) u104 104),(R u79 Z555 79)⟩,⟨(R Z1497 u94 94),(R Z5179 u48 48),(R Z1497 u94 94),(R Z1497 u94 94)⟩,⟨Z2376,Z6184,Z2376,Z2376⟩,⟨Z3224,Z6922,Z3224,Z3224⟩⟩,⟨⟨Z758,Z4637,(R (R Z7716 u94 94) u104 104),Z758⟩,⟨Z1788,(R Z5562 u48 48),Z1788,Z1788⟩,⟨(R u49 Z2549 49),Z6304,(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3418,Z7196,Z3418,Z3418⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3689,Z7331,(R u1 Z104 1)⟩,⟨(R u88 Z1162 88),(R (R Z4970 u38 38) u76 76),(R Z7847 u116 116),(R u88 Z1162 88)⟩,⟨Z2029,(R (R Z5757 u38 38) u48 48),Z2029,Z2029⟩,⟨(R u127 Z2847 127),Z6539,(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨(R u79 Z340 79),Z3868,(R Z7436 u94 94),(R u79 Z340 79)⟩,⟨Z1341,Z5109,Z1341,Z1341⟩,⟨Z2235,Z5915,Z2235,Z2235⟩,⟨(R u124 Z3100 124),Z6656,(R u124 Z3100 124),(R u124 Z3100 124)⟩⟩,⟨⟨(R u15 Z634 15),(R Z4396 u106 106),(R Z7653 u104 104),(R u15 Z634 15)⟩,⟨(R u63 (R u15 Z1563 15) 63),(R Z5455 u38 38),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨Z2401,(R Z6207 u104 104),Z2401,Z2401⟩,⟨(R u127 Z3250 127),(R Z6975 u104 104),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨(R u49 (R u1 Z827 1) 49),(R Z4712 u48 48),(R Z7732 u94 94),(R u49 (R u1 Z827 1) 49)⟩,⟨Z1819,(R Z5601 u106 106),Z1819,Z1819⟩,⟨(R u113 Z2632 113),Z6404,(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3489,Z7232,Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R (R (R u68 Z192 68) u76 76) u84 84),Z3724,(R Z7349 u94 94),(R (R (R u68 Z192 68) u76 76) u84 84)⟩,⟨Z1242,(R (R Z4993 u38 38) u76 76),Z1242,Z1242⟩,⟨Z2102,(R Z5783 u48 48),Z2102,Z2102⟩,⟨(R u88 Z2889 88),Z6566,(R u88 Z2889 88),(R u88 Z2889 88)⟩⟩,⟨⟨Z406,(R Z4036 u48 48),(R Z7473 u104 104),Z406⟩,⟨Z1392,Z5137,Z1392,Z1392⟩,⟨(R (R Z2290 u76 76) u106 106),(R Z6060 u94 94),(R (R Z2290 u76 76) u106 106),(R (R Z2290 u76 76) u106 106)⟩,⟨(R u63 Z3128 63),(R Z6680 u116 116),(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨Z691,Z4494,Z7673,Z691⟩,⟨(R u88 Z1649 88),(R Z5505 u48 48),(R u88 Z1649 88),(R u88 Z1649 88)⟩,⟨(R u49 Z2510 49),Z6230,(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨(R u63 Z3273 63),(R Z7002 u104 104),(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩,⟨⟨Z960,(R Z4748 u76 76),Z7755,Z960⟩,⟨Z1885,(R Z5649 u48 48),Z1885,Z1885⟩,⟨(R u49 Z2719 49),(R Z6440 u116 116),(R u49 Z2719 49),(R u49 Z2719 49)⟩,⟨Z3543,Z7249,Z3543,Z3543⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3615,Z7278,(R u1 Z18 1)⟩,⟨(R u86 Z1051 86),(R Z4873 u38 38),(R Z7798 u104 104),(R u86 Z1051 86)⟩,⟨Z1955,Z5706,Z1955,Z1955⟩,⟨(R u86 Z2783 86),Z6486,(R u86 Z2783 86),(R u86 Z2783 86)⟩⟩,⟨⟨(R Z268 u22 22),Z3771,(R (R Z7380 u104 104) u116 116),(R Z268 u22 22)⟩,⟨Z1289,(R (R Z5024 u38 38) u76 76),Z1289,Z1289⟩,⟨(R u10 Z2143 10),(R Z5817 u106 106),(R u10 Z2143 10),(R u10 Z2143 10)⟩,⟨Z2965,Z6607,Z2965,Z2965⟩⟩,⟨⟨(R u10 Z481 10),Z4150,Z7596,(R u10 Z481 10)⟩,⟨Z1454,(R (R Z5161 u38 38) u48 48),Z1454,Z1454⟩,⟨Z2344,(R Z6092 u116 116),Z2344,Z2344⟩,⟨Z3197,Z6712,Z3197,Z3197⟩⟩,⟨⟨(R u79 Z744 79),Z4586,(R (R Z7698 u94 94) u104 104),(R u79 Z744 79)⟩,⟨Z1757,(R Z5544 u106 106),Z1757,Z1757⟩,⟨(R u113 Z2537 113),Z6272,(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3372,Z7178,Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u10 (R u1 Z40 1) 10),Z3649,Z7297,(R u10 (R u1 Z40 1) 10)⟩,⟨(R (R u86 Z1127 86) u94 94),(R (R Z4912 u38 38) u76 76),(R (R Z7831 u104 104) u116 116),(R (R u86 Z1127 86) u94 94)⟩,⟨Z1977,(R (R Z5734 u48 48) u106 106),Z1977,Z1977⟩,⟨(R u63 Z2811 63),(R Z6520 u94 94),(R u63 Z2811 63),(R u63 Z2811 63)⟩⟩,⟨⟨Z300,Z3829,Z7411,Z300⟩,⟨(R u10 Z1307 10),Z5090,(R u10 Z1307 10),(R u10 Z1307 10)⟩,⟨Z2205,(R (R Z5847 u48 48) u106 106),Z2205,Z2205⟩,⟨Z3018,(R Z6635 u104 104),Z3018,Z3018⟩⟩,⟨⟨(R u10 Z568 10),(R Z4334 u38 38),(R Z7641 u94 94),(R u10 Z568 10)⟩,⟨Z1504,Z5191,Z1504,Z1504⟩,⟨Z2383,(R Z6190 u94 94),Z2383,Z2383⟩,⟨(R Z3228 u94 94),Z6928,(R Z3228 u94 94),(R Z3228 u94 94)⟩⟩,⟨⟨(R u15 Z763 15),(R (R Z4657 u48 48) u106 106),(R (R Z7720 u94 94) u116 116),(R u15 Z763 15)⟩,⟨Z1798,(R (R Z5568 u48 48) u106 106),Z1798,Z1798⟩,⟨(R u113 Z2573 113),Z6312,(R u113 Z2573 113),(R u113 Z2573 113)⟩,⟨Z3436,(R Z7216 u94 94),Z3436,Z3436⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3694,Z7335,(R u68 (R u65 Z118 65) 68)⟩,⟨Z1181,(R Z4974 u76 76),Z1181,Z1181⟩,⟨Z2049,Z5762,Z2049,Z2049⟩,⟨Z2855,Z6546,Z2855,Z2855⟩⟩,⟨⟨(R u79 Z346 79),Z3879,(R Z7442 u94 94),(R u79 Z346 79)⟩,⟨Z1362,Z5114,Z1362,Z1362⟩,⟨Z2240,(R Z5943 u116 116),Z2240,Z2240⟩,⟨(R u124 Z3110 124),(R Z6663 u116 116),(R u124 Z3110 124),(R u124 Z3110 124)⟩⟩,⟨⟨(R u79 Z648 79),(R Z4406 u48 48),(R Z7660 u104 104),(R u79 Z648 79)⟩,⟨(R u127 (R u79 Z1589 79) 127),(R Z5464 u38 38),(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R u127 (R u79 Z2437 79) 127),Z6212,(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨(R u127 Z3254 127),Z6981,(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R u113 (R u65 Z853 65) 113),(R Z4733 u76 76),Z7740,(R u113 (R u65 Z853 65) 113)⟩,⟨Z1824,(R Z5608 u38 38),Z1824,Z1824⟩,⟨(R u113 Z2636 113),Z6411,(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3496,Z7236,Z3496,Z3496⟩⟩⟩,⟨⟨⟨(R u1 Z199 1),Z3729,Z7353,(R u1 Z199 1)⟩,⟨Z1257,(R Z5002 u76 76),Z1257,Z1257⟩,⟨Z2108,(R (R Z5792 u38 38) u48 48),Z2108,Z2108⟩,⟨(R u49 Z2917 49),Z6572,(R u49 Z2917 49),(R u49 Z2917 49)⟩⟩,⟨⟨(R u1 Z423 1),(R Z4078 u76 76),Z7568,(R u1 Z423 1)⟩,⟨(R u20 Z1396 20),(R Z5141 u106 106),(R u20 Z1396 20),(R u20 Z1396 20)⟩,⟨Z2317,Z6067,Z2317,Z2317⟩,⟨(R u127 Z3152 127),Z6686,(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R (R Z718 u74 74) u94 94),Z4514,Z7677,(R (R Z718 u74 74) u94 94)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z5514 u106 106),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u49 Z2516 49),Z6242,(R u49 Z2516 49),(R u49 Z2516 49)⟩,⟨(R u127 Z3294 127),(R Z7017 u104 104),(R u127 Z3294 127),(R u127 Z3294 127)⟩⟩,⟨⟨(R Z965 u84 84),(R Z4759 u38 38),Z7759,(R Z965 u84 84)⟩,⟨(R Z1894 u38 38),(R Z5659 u48 48),(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨(R u113 Z2733 113),(R Z6450 u94 94),(R u113 Z2733 113),(R u113 Z2733 113)⟩,⟨Z3560,Z7253,Z3560,Z3560⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3619,Z7283,(R u65 Z22 65)⟩,⟨(R u86 Z1058 86),(R (R Z4885 u48 48) u106 106),Z7808,(R u86 Z1058 86)⟩,⟨Z1959,Z5716,Z1959,Z1959⟩,⟨Z2791,(R Z6495 u94 94),Z2791,Z2791⟩⟩,⟨⟨(R (R Z273 u22 22) u38 38),Z3795,(R Z7385 u116 116),(R (R Z273 u22 22) u38 38)⟩,⟨(R u10 Z1294 10),(R (R Z5029 u76 76) u106 106),(R u10 Z1294 10),(R u10 Z1294 10)⟩,⟨Z2147,(R Z5824 u48 48),Z2147,Z2147⟩,⟨(R Z2988 u60 60),Z6612,(R Z2988 u60 60),(R Z2988 u60 60)⟩⟩,⟨⟨(R u10 Z485 10),(R Z4156 u38 38),(R Z7617 u104 104),(R u10 Z485 10)⟩,⟨Z1473,Z5166,Z1473,Z1473⟩,⟨Z2354,Z6098,Z2354,Z2354⟩,⟨Z3201,Z6907,Z3201,Z3201⟩⟩,⟨⟨(R u79 Z748 79),(R (R Z4595 u38 38) u106 106),(R Z7703 u94 94),(R u79 Z748 79)⟩,⟨(R Z1762 u106 106),Z5550,(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨Z2541,Z6280,Z2541,Z2541⟩,⟨Z3380,Z7184,Z3380,Z3380⟩⟩⟩,⟨⟨⟨(R u10 (R u1 Z44 1) 10),Z3665,Z7305,(R u10 (R u1 Z44 1) 10)⟩,⟨(R Z1150 u24 24),(R Z4918 u76 76),Z7835,(R Z1150 u24 24)⟩,⟨Z2003,(R Z5743 u48 48),Z2003,Z2003⟩,⟨(R u63 Z2821 63),(R Z6526 u94 94),(R u63 Z2821 63),(R u63 Z2821 63)⟩⟩,⟨⟨(R u15 Z309 15),Z3843,Z7425,(R u15 Z309 15)⟩,⟨Z1318,Z5101,Z1318,Z1318⟩,⟨Z2217,Z5854,Z2217,Z2217⟩,⟨(R u127 (R u124 Z3049 124) 127),(R (R Z6642 u104 104) u116 116),(R u127 (R u124 Z3049 124) 127),(R u127 (R u124 Z3049 124) 127)⟩⟩,⟨⟨(R u10 Z581 10),Z4350,(R Z7645 u104 104),(R u10 Z581 10)⟩,⟨Z1512,Z5430,Z1512,Z1512⟩,⟨Z2390,Z6196,Z2390,Z2390⟩,⟨(R u63 Z3235 63),(R Z6939 u104 104),(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨(R u79 Z787 79),(R Z4662 u106 106),(R (R Z7724 u94 94) u116 116),(R u79 Z787 79)⟩,⟨Z1809,(R Z5577 u48 48),Z1809,Z1809⟩,⟨(R u113 Z2577 113),Z6330,(R u113 Z2577 113),(R u113 Z2577 113)⟩,⟨Z3452,Z7222,Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3703,Z7339,(R u65 Z129 65)⟩,⟨(R u88 Z1216 88),(R Z4979 u76 76),(R u88 Z1216 88),(R u88 Z1216 88)⟩,⟨(R (R Z2054 u38 38) u48 48),(R Z5769 u106 106),(R (R Z2054 u38 38) u48 48),(R (R Z2054 u38 38) u48 48)⟩,⟨Z2865,Z6552,Z2865,Z2865⟩⟩,⟨⟨(R (R Z374 u4 4) u24 24),Z3886,Z7452,(R (R Z374 u4 4) u24 24)⟩,⟨Z1370,(R Z5120 u106 106),Z1370,Z1370⟩,⟨Z2246,Z6036,Z2246,Z2246⟩,⟨(R u124 (R Z3119 u116 116) 124),Z6670,(R u124 (R Z3119 u116 116) 124),(R u124 (R Z3119 u116 116) 124)⟩⟩,⟨⟨(R u79 Z659 79),Z4426,Z7665,(R u79 Z659 79)⟩,⟨Z1606,(R (R Z5477 u38 38) u48 48),Z1606,Z1606⟩,⟨Z2492,Z6219,Z2492,Z2492⟩,⟨(R u127 Z3258 127),(R (R Z6989 u94 94) u116 116),(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨(R Z889 u22 22),(R Z4740 u76 76),Z7747,(R Z889 u22 22)⟩,⟨Z1832,(R (R Z5621 u38 38) u48 48),Z1832,Z1832⟩,⟨(R u20 Z2660 20),(R Z6423 u104 104),(R u20 Z2660 20),(R u20 Z2660 20)⟩,⟨Z3517,(R Z7240 u94 94),Z3517,Z3517⟩⟩⟩,⟨⟨⟨(R u65 Z221 65),Z3737,Z7357,(R u65 Z221 65)⟩,⟨Z1264,(R Z5006 u76 76),Z1264,Z1264⟩,⟨Z2125,(R (R (R Z5798 u38 38) u48 48) u106 106),Z2125,Z2125⟩,⟨(R u49 Z2930 49),Z6583,(R u49 Z2930 49),(R u49 Z2930 49)⟩⟩,⟨⟨(R u65 Z449 65),(R (R Z4096 u76 76) u106 106),Z7577,(R u65 Z449 65)⟩,⟨(R u20 Z1402 20),Z5145,(R u20 Z1402 20),(R u20 Z1402 20)⟩,⟨Z2326,(R Z6075 u104 104),Z2326,Z2326⟩,⟨(R u127 Z3163 127),(R Z6692 u116 116),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R (R Z722 u74 74) u94 94),(R Z4526 u106 106),(R Z7685 u116 116),(R (R Z722 u74 74) u94 94)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5522,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2525 113),(R Z6250 u94 94),(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨(R u127 Z3298 127),(R Z7021 u104 104),(R u127 Z3298 127),(R u127 Z3298 127)⟩⟩,⟨⟨(R u20 Z972 20),(R Z4817 u38 38),(R Z7763 u116 116),(R u20 Z972 20)⟩,⟨Z1900,(R Z5668 u48 48),Z1900,Z1900⟩,⟨(R u113 Z2744 113),Z6456,(R u113 Z2744 113),(R u113 Z2744 113)⟩,⟨Z3575,(R Z7258 u104 104),Z3575,Z3575⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3593,Z7267,(R u1 Z4 1)⟩,⟨(R (R u20 (R Z995 u4 4) 20) u24 24),(R Z4852 u106 106),(R Z7777 u104 104),(R (R u20 (R Z995 u4 4) 20) u24 24)⟩,⟨Z1911,(R Z5679 u38 38),Z1911,Z1911⟩,⟨Z2764,(R Z6466 u104 104),Z2764,Z2764⟩⟩,⟨⟨(R u65 Z237 65),Z3745,(R Z7367 u116 116),(R u65 Z237 65)⟩,⟨Z1274,(R (R Z5014 u76 76) u106 106),Z1274,Z1274⟩,⟨Z2135,(R Z5804 u38 38),Z2135,Z2135⟩,⟨(R u113 Z2947 113),(R Z6592 u116 116),(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨(R u10 Z465 10),Z4130,(R (R Z7585 u94 94) u116 116),(R u10 Z465 10)⟩,⟨Z1421,Z5152,Z1421,Z1421⟩,⟨Z2331,Z6082,Z2331,Z2331⟩,⟨Z3177,(R Z6702 u116 116),Z3177,Z3177⟩⟩,⟨⟨(R u15 Z732 15),Z4542,(R (R Z7690 u94 94) u104 104),(R u15 Z732 15)⟩,⟨(R Z1734 u38 38),Z5532,(R Z1734 u38 38),(R Z1734 u38 38)⟩,⟨(R u113 Z2530 113),Z6258,(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3320,Z7029,Z3320,Z3320⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3637,Z7289,(R u65 Z27 65)⟩,⟨(R u88 (R u86 Z1106 86) 88),(R Z4898 u48 48),(R Z7822 u104 104),(R u88 (R u86 Z1106 86) 88)⟩,⟨Z1970,(R (R Z5721 u38 38) u48 48),Z1970,Z1970⟩,⟨Z2796,(R Z6504 u94 94),Z2796,Z2796⟩⟩,⟨⟨(R u86 Z287 86),Z3813,Z7391,(R u86 Z287 86)⟩,⟨Z1299,(R (R Z5039 u76 76) u106 106),Z1299,Z1299⟩,⟨(R u10 Z2152 10),(R Z5832 u48 48),(R u10 Z2152 10),(R u10 Z2152 10)⟩,⟨(R u124 Z2995 124),Z6623,(R u124 Z2995 124),(R u124 Z2995 124)⟩⟩,⟨⟨(R u15 Z531 15),(R Z4176 u48 48),(R Z7633 u94 94),(R u15 Z531 15)⟩,⟨(R Z1494 u94 94),(R Z5175 u106 106),(R Z1494 u94 94),(R Z1494 u94 94)⟩,⟨(R (R Z2370 u38 38) u48 48),Z6174,(R (R Z2370 u38 38) u48 48),(R (R Z2370 u38 38) u48 48)⟩,⟨Z3215,Z6919,Z3215,Z3215⟩⟩,⟨⟨(R u79 Z753 79),(R Z4610 u38 38),(R (R Z7713 u94 94) u104 104),(R u79 Z753 79)⟩,⟨Z1783,(R Z5556 u38 38),Z1783,Z1783⟩,⟨(R u49 Z2546 49),Z6290,(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨Z3399,Z7192,Z3399,Z3399⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3684,Z7324,(R u65 Z68 65)⟩,⟨(R u88 Z1158 88),(R Z4966 u76 76),(R Z7843 u116 116),(R u88 Z1158 88)⟩,⟨(R Z2025 u104 104),(R (R Z5754 u38 38) u106 106),(R Z2025 u104 104),(R Z2025 u104 104)⟩,⟨(R u127 Z2840 127),Z6535,(R u127 Z2840 127),(R u127 Z2840 127)⟩⟩,⟨⟨(R u79 Z328 79),Z3854,(R Z7431 u116 116),(R u79 Z328 79)⟩,⟨(R (R Z1337 u74 74) u94 94),(R Z5106 u38 38),(R (R Z1337 u74 74) u94 94),(R (R Z1337 u74 74) u94 94)⟩,⟨Z2229,(R Z5870 u48 48),Z2229,Z2229⟩,⟨(R u127 Z3061 127),(R Z6652 u104 104),(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R u15 Z630 15),Z4376,Z7650,(R u15 Z630 15)⟩,⟨(R Z1525 u22 22),(R Z5447 u106 106),(R Z1525 u22 22),(R Z1525 u22 22)⟩,⟨Z2398,Z6203,Z2398,Z2398⟩,⟨(R u63 Z3247 63),Z6972,(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨(R Z810 u76 76),(R Z4696 u48 48),(R Z7729 u94 94),(R Z810 u76 76)⟩,⟨Z1815,(R Z5594 u48 48),Z1815,Z1815⟩,⟨(R u49 Z2597 49),Z6346,(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3465,Z7229,Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R (R u68 Z189 68) u76 76),Z3719,(R Z7345 u94 94),(R (R u68 Z189 68) u76 76)⟩,⟨Z1235,(R (R Z4987 u48 48) u76 76),Z1235,Z1235⟩,⟨Z2095,(R Z5775 u48 48),Z2095,Z2095⟩,⟨(R Z2883 u24 24),Z6562,(R Z2883 u24 24),(R Z2883 u24 24)⟩⟩,⟨⟨(R u88 (R u68 Z385 68) 88),Z4006,(R Z7468 u104 104),(R u88 (R u68 Z385 68) 88)⟩,⟨Z1388,(R Z5131 u106 106),Z1388,Z1388⟩,⟨(R u124 Z2274 124),Z6054,(R u124 Z2274 124),(R u124 Z2274 124)⟩,⟨Z3124,Z6676,Z3124,Z3124⟩⟩,⟨⟨(R u10 Z688 10),Z4470,(R (R Z7670 u104 104) u116 116),(R u10 Z688 10)⟩,⟨Z1629,(R Z5491 u106 106),Z1629,Z1629⟩,⟨(R Z2504 u104 104),Z6226,(R Z2504 u104 104),(R Z2504 u104 104)⟩,⟨Z3264,Z6996,Z3264,Z3264⟩⟩,⟨⟨(R u20 Z922 20),(R Z4745 u76 76),(R Z7752 u104 104),(R u20 Z922 20)⟩,⟨(R u68 Z1859 68),(R Z5639 u48 48),(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨(R u49 Z2707 49),Z6436,(R u49 Z2707 49),(R u49 Z2707 49)⟩,⟨Z3539,(R Z7246 u94 94),Z3539,Z3539⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3602,(R (R Z7275 u104 104) u116 116),(R u1 Z9 1)⟩,⟨(R Z1045 u22 22),(R Z4868 u38 38),Z7787,(R Z1045 u22 22)⟩,⟨Z1920,(R Z5692 u106 106),Z1920,Z1920⟩,⟨(R (R Z2778 u22 22) u38 38),Z6476,(R (R Z2778 u22 22) u38 38),(R (R Z2778 u22 22) u38 38)⟩⟩,⟨⟨Z247,Z3756,Z7375,Z247⟩,⟨Z1286,(R (R Z5021 u38 38) u76 76),Z1286,Z1286⟩,⟨(R u10 Z2140 10),(R (R Z5811 u38 38) u48 48),(R u10 Z2140 10),(R u10 Z2140 10)⟩,⟨(R u113 Z2956 113),Z6600,(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R u10 Z475 10),Z4146,Z7591,(R u10 Z475 10)⟩,⟨(R (R Z1441 u76 76) u84 84),(R (R Z5158 u38 38) u106 106),(R (R Z1441 u76 76) u84 84),(R (R Z1441 u76 76) u84 84)⟩,⟨Z2341,Z6088,Z2341,Z2341⟩,⟨Z3194,(R Z6707 u116 116),Z3194,Z3194⟩⟩,⟨⟨(R u15 Z741 15),Z4568,(R (R Z7694 u94 94) u116 116),(R u15 Z741 15)⟩,⟨Z1750,Z5541,Z1750,Z1750⟩,⟨(R u113 Z2534 113),(R Z6266 u104 104),(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3325,Z7173,Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3644,Z7294,(R u65 Z32 65)⟩,⟨(R u88 (R u86 Z1114 86) 88),(R Z4909 u76 76),(R Z7826 u104 104),(R u88 (R u86 Z1114 86) 88)⟩,⟨(R Z1974 u104 104),(R Z5728 u48 48),(R Z1974 u104 104),(R Z1974 u104 104)⟩,⟨Z2800,(R Z6512 u94 94),Z2800,Z2800⟩⟩,⟨⟨(R u86 Z292 86),Z3823,(R Z7395 u116 116),(R u86 Z292 86)⟩,⟨(R u10 Z1304 10),(R (R Z5051 u48 48) u76 76),(R u10 Z1304 10),(R u10 Z1304 10)⟩,⟨(R u10 Z2156 10),(R Z5840 u106 106),(R u10 Z2156 10),(R u10 Z2156 10)⟩,⟨(R u124 Z3006 124),(R Z6631 u104 104),(R u124 Z3006 124),(R u124 Z3006 124)⟩⟩,⟨⟨(R u79 Z556 79),Z4318,(R Z7638 u94 94),(R u79 Z556 79)⟩,⟨Z1499,(R Z5183 u48 48),Z1499,Z1499⟩,⟨Z2377,Z6185,Z2377,Z2377⟩,⟨(R Z3225 u94 94),Z6924,(R Z3225 u94 94),(R Z3225 u94 94)⟩⟩,⟨⟨(R u15 Z759 15),Z4646,(R (R Z7717 u94 94) u104 104),(R u15 Z759 15)⟩,⟨Z1789,Z5565,Z1789,Z1789⟩,⟨(R u49 Z2550 49),(R Z6308 u94 94),(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨Z3420,Z7197,Z3420,Z3420⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3690,(R Z7332 u94 94),(R u68 (R u65 Z115 65) 68)⟩,⟨(R u88 Z1165 88),(R Z4971 u76 76),Z7848,(R u88 Z1165 88)⟩,⟨Z2036,(R Z5758 u38 38),Z2036,Z2036⟩,⟨(R u127 Z2849 127),Z6540,(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨(R u79 Z341 79),Z3873,(R Z7439 u94 94),(R u79 Z341 79)⟩,⟨Z1343,Z5110,Z1343,Z1343⟩,⟨Z2236,Z5918,Z2236,Z2236⟩,⟨(R u124 Z3101 124),Z6659,(R u124 Z3101 124),(R u124 Z3101 124)⟩⟩,⟨⟨(R u79 Z645 79),Z4400,Z7656,(R u79 Z645 79)⟩,⟨(R u63 (R u15 Z1569 15) 63),(R Z5457 u106 106),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u63 (R u15 Z2417 15) 63),(R Z6208 u104 104),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨(R u127 Z3251 127),Z6977,(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨(R u49 (R u1 Z830 1) 49),(R Z4718 u48 48),(R Z7734 u104 104),(R u49 (R u1 Z830 1) 49)⟩,⟨Z1820,(R Z5604 u48 48),Z1820,Z1820⟩,⟨(R u113 Z2633 113),(R Z6405 u94 94),(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3491,Z7233,Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R (R (R u68 Z193 68) u76 76) u84 84),Z3725,(R (R Z7350 u94 94) u116 116),(R (R (R u68 Z193 68) u76 76) u84 84)⟩,⟨Z1248,(R (R Z4995 u76 76) u106 106),Z1248,Z1248⟩,⟨Z2104,(R Z5785 u48 48),Z2104,Z2104⟩,⟨(R u88 Z2900 88),Z6567,(R u88 Z2900 88),(R u88 Z2900 88)⟩⟩,⟨⟨(R u10 (R u1 Z414 1) 10),Z4046,Z7479,(R u10 (R u1 Z414 1) 10)⟩,⟨Z1393,Z5138,Z1393,Z1393⟩,⟨Z2295,Z6062,Z2295,Z2295⟩,⟨(R u63 Z3137 63),Z6682,(R u63 Z3137 63),(R u63 Z3137 63)⟩⟩,⟨⟨Z695,(R Z4498 u48 48),Z7674,Z695⟩,⟨(R u88 Z1650 88),Z5509,(R u88 Z1650 88),(R u88 Z1650 88)⟩,⟨(R u49 Z2511 49),Z6232,(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨(R u127 (R u124 Z3291 124) 127),(R Z7006 u116 116),(R u127 (R u124 Z3291 124) 127),(R u127 (R u124 Z3291 124) 127)⟩⟩,⟨⟨Z961,(R Z4750 u76 76),(R Z7756 u116 116),Z961⟩,⟨Z1886,Z5653,Z1886,Z1886⟩,⟨(R u113 Z2727 113),Z6444,(R u113 Z2727 113),(R u113 Z2727 113)⟩,⟨Z3553,(R Z7250 u104 104),Z3553,Z3553⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3616,Z7279,(R u65 Z19 65)⟩,⟨(R u86 Z1052 86),Z4877,(R Z7799 u104 104),(R u86 Z1052 86)⟩,⟨Z1956,(R Z5708 u38 38),Z1956,Z1956⟩,⟨Z2787,Z6488,Z2787,Z2787⟩⟩,⟨⟨(R (R Z270 u22 22) u38 38),Z3773,(R Z7381 u104 104),(R (R Z270 u22 22) u38 38)⟩,⟨Z1290,(R (R (R Z5025 u38 38) u48 48) u76 76),Z1290,Z1290⟩,⟨Z2144,(R Z5818 u106 106),Z2144,Z2144⟩,⟨Z2984,Z6608,Z2984,Z2984⟩⟩,⟨⟨(R u10 Z482 10),(R Z4153 u38 38),Z7604,(R u10 Z482 10)⟩,⟨Z1469,(R Z5162 u38 38),Z1469,Z1469⟩,⟨Z2345,Z6094,Z2345,Z2345⟩,⟨Z3198,Z6901,Z3198,Z3198⟩⟩,⟨⟨(R u79 Z745 79),(R Z4592 u38 38),(R Z7700 u94 94),(R u79 Z745 79)⟩,⟨(R Z1759 u106 106),Z5545,(R Z1759 u106 106),(R Z1759 u106 106)⟩,⟨(R u113 Z2538 113),Z6274,(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨Z3375,Z7180,Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3651,Z7299,(R u1 Z41 1)⟩,⟨Z1129,(R Z4913 u76 76),(R Z7832 u104 104),Z1129⟩,⟨Z1978,(R Z5735 u106 106),Z1978,Z1978⟩,⟨(R u63 Z2814 63),(R (R Z6522 u94 94) u116 116),(R u63 Z2814 63),(R u63 Z2814 63)⟩⟩,⟨⟨(R u15 Z302 15),Z3830,Z7422,(R u15 Z302 15)⟩,⟨(R u10 Z1308 10),Z5091,(R u10 Z1308 10),(R u10 Z1308 10)⟩,⟨Z2211,(R (R Z5849 u48 48) u106 106),Z2211,Z2211⟩,⟨(R u63 Z3035 63),(R Z6636 u104 104),(R u63 Z3035 63),(R u63 Z3035 63)⟩⟩,⟨⟨(R u10 Z569 10),(R Z4341 u106 106),(R Z7642 u94 94),(R u10 Z569 10)⟩,⟨Z1506,Z5419,Z1506,Z1506⟩,⟨Z2384,(R Z6192 u94 94),Z2384,Z2384⟩,⟨(R Z3229 u94 94),(R Z6929 u116 116),(R Z3229 u94 94),(R Z3229 u94 94)⟩⟩,⟨⟨(R u15 Z764 15),(R (R Z4658 u48 48) u106 106),(R Z7721 u94 94),(R u15 Z764 15)⟩,⟨Z1799,(R Z5569 u106 106),Z1799,Z1799⟩,⟨(R u113 Z2574 113),Z6316,(R u113 Z2574 113),(R u113 Z2574 113)⟩,⟨Z3437,Z7217,Z3437,Z3437⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3697,(R Z7336 u104 104),(R u65 Z126 65)⟩,⟨(R u88 (R u86 Z1210 86) 88),(R (R Z4975 u48 48) u76 76),(R u88 (R u86 Z1210 86) 88),(R u88 (R u86 Z1210 86) 88)⟩,⟨(R (R Z2051 u38 38) u48 48),(R Z5764 u48 48),(R (R Z2051 u38 38) u48 48),(R (R Z2051 u38 38) u48 48)⟩,⟨Z2859,Z6547,Z2859,Z2859⟩⟩,⟨⟨Z349,Z3880,(R Z7446 u104 104),Z349⟩,⟨Z1364,Z5115,Z1364,Z1364⟩,⟨Z2241,Z5951,Z2241,Z2241⟩,⟨(R u124 Z3113 124),(R Z6664 u116 116),(R u124 Z3113 124),(R u124 Z3113 124)⟩⟩,⟨⟨(R u79 Z656 79),(R Z4407 u48 48),Z7662,(R u79 Z656 79)⟩,⟨(R u127 (R u79 Z1595 79) 127),(R Z5466 u106 106),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u127 (R u79 Z2443 79) 127),Z6214,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨(R u127 Z3255 127),(R (R Z6985 u94 94) u104 104),(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨(R u113 (R u65 Z856 65) 113),(R Z4736 u76 76),(R Z7741 u104 104),(R u113 (R u65 Z856 65) 113)⟩,⟨Z1826,(R Z5610 u106 106),Z1826,Z1826⟩,⟨(R Z2645 u116 116),Z6412,(R Z2645 u116 116),(R Z2645 u116 116)⟩,⟨Z3508,Z7237,Z3508,Z3508⟩⟩⟩,⟨⟨⟨(R u1 Z200 1),Z3730,Z7354,(R u1 Z200 1)⟩,⟨Z1259,(R (R Z5003 u38 38) u76 76),Z1259,Z1259⟩,⟨Z2109,(R Z5793 u38 38),Z2109,Z2109⟩,⟨(R u49 Z2920 49),(R Z6575 u104 104),(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨(R u1 Z426 1),(R Z4080 u76 76),(R Z7571 u104 104),(R u1 Z426 1)⟩,⟨Z1397,Z5142,Z1397,Z1397⟩,⟨Z2318,Z6068,Z2318,Z2318⟩,⟨(R u127 Z3153 127),Z6687,(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R Z719 u74 74),(R Z4518 u38 38),(R Z7679 u116 116),(R Z719 u74 74)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z5517 u48 48),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u49 Z2517 49),Z6244,(R u49 Z2517 49),(R u49 Z2517 49)⟩,⟨(R u127 (R u124 Z3295 124) 127),(R Z7018 u104 104),(R u127 (R u124 Z3295 124) 127),(R u127 (R u124 Z3295 124) 127)⟩⟩,⟨⟨(R Z966 u84 84),(R Z4761 u106 106),(R Z7760 u116 116),(R Z966 u84 84)⟩,⟨(R Z1896 u38 38),Z5660,(R Z1896 u38 38),(R Z1896 u38 38)⟩,⟨(R u113 Z2738 113),(R Z6452 u94 94),(R u113 Z2738 113),(R u113 Z2738 113)⟩,⟨Z3561,(R Z7254 u116 116),Z3561,Z3561⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3620,(R Z7284 u116 116),(R u65 Z23 65)⟩,⟨(R u86 Z1059 86),(R Z4886 u106 106),Z7811,(R u86 Z1059 86)⟩,⟨Z1960,(R Z5717 u38 38),Z1960,Z1960⟩,⟨(R u86 Z2792 86),(R Z6496 u94 94),(R u86 Z2792 86),(R u86 Z2792 86)⟩⟩,⟨⟨Z277,Z3799,Z7387,Z277⟩,⟨Z1295,(R Z5030 u76 76),Z1295,Z1295⟩,⟨Z2148,Z5825,Z2148,Z2148⟩,⟨(R Z2989 u60 60),Z6615,(R Z2989 u60 60),(R Z2989 u60 60)⟩⟩,⟨⟨Z512,Z4158,Z7622,Z512⟩,⟨Z1490,Z5167,Z1490,Z1490⟩,⟨Z2355,Z6099,Z2355,Z2355⟩,⟨Z3208,(R Z6910 u104 104),Z3208,Z3208⟩⟩,⟨⟨(R u79 Z749 79),(R (R Z4596 u38 38) u106 106),(R (R Z7705 u94 94) u104 104),(R u79 Z749 79)⟩,⟨(R Z1763 u106 106),(R (R Z5552 u38 38) u106 106),(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨(R u49 Z2542 49),(R Z6282 u116 116),(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨Z3392,Z7186,Z3392,Z3392⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3666,Z7306,(R u1 Z45 1)⟩,⟨(R Z1151 u24 24),(R Z4920 u76 76),Z7836,(R Z1151 u24 24)⟩,⟨Z2015,(R Z5747 u48 48),Z2015,Z2015⟩,⟨(R u63 Z2823 63),(R Z6528 u94 94),(R u63 Z2823 63),(R u63 Z2823 63)⟩⟩,⟨⟨(R u15 Z314 15),Z3845,Z7426,(R u15 Z314 15)⟩,⟨Z1323,Z5102,Z1323,Z1323⟩,⟨Z2218,(R Z5857 u48 48),Z2218,Z2218⟩,⟨(R u127 (R u124 Z3050 124) 127),(R (R Z6643 u104 104) u116 116),(R u127 (R u124 Z3050 124) 127),(R u127 (R u124 Z3050 124) 127)⟩⟩,⟨⟨(R Z590 u4 4),(R Z4354 u48 48),Z7646,(R Z590 u4 4)⟩,⟨Z1513,Z5431,Z1513,Z1513⟩,⟨Z2394,Z6198,Z2394,Z2394⟩,⟨(R u63 Z3238 63),(R Z6960 u94 94),(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨(R u79 Z788 79),(R Z4678 u48 48),(R Z7725 u94 94),(R u79 Z788 79)⟩,⟨Z1811,(R Z5581 u48 48),Z1811,Z1811⟩,⟨(R Z2593 u116 116),Z6331,(R Z2593 u116 116),(R Z2593 u116 116)⟩,⟨Z3455,(R Z7224 u116 116),Z3455,Z3455⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3704,(R Z7340 u116 116),(R u65 Z130 65)⟩,⟨(R u88 (R u86 Z1222 86) 88),(R Z4980 u76 76),(R u88 (R u86 Z1222 86) 88),(R u88 (R u86 Z1222 86) 88)⟩,⟨(R (R Z2056 u38 38) u48 48),(R (R Z5770 u48 48) u106 106),(R (R Z2056 u38 38) u48 48),(R (R Z2056 u38 38) u48 48)⟩,⟨Z2871,Z6555,Z2871,Z2871⟩⟩,⟨⟨(R (R Z376 u4 4) u24 24),(R Z3973 u76 76),Z7453,(R (R Z376 u4 4) u24 24)⟩,⟨Z1371,Z5126,Z1371,Z1371⟩,⟨Z2251,Z6038,Z2251,Z2251⟩,⟨(R u124 Z3120 124),Z6671,(R u124 Z3120 124),(R u124 Z3120 124)⟩⟩,⟨⟨(R u79 Z660 79),Z4450,Z7666,(R u79 Z660 79)⟩,⟨Z1618,(R Z5481 u106 106),Z1618,Z1618⟩,⟨Z2493,Z6220,Z2493,Z2493⟩,⟨(R u127 Z3259 127),(R Z6990 u94 94),(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨(R u86 Z907 86),(R Z4741 u76 76),(R Z7748 u104 104),(R u86 Z907 86)⟩,⟨Z1835,(R Z5625 u106 106),Z1835,Z1835⟩,⟨(R u20 Z2666 20),(R Z6424 u104 104),(R u20 Z2666 20),(R u20 Z2666 20)⟩,⟨Z3521,(R (R Z7241 u94 94) u104 104),Z3521,Z3521⟩⟩⟩,⟨⟨⟨(R u65 Z225 65),Z3738,Z7358,(R u65 Z225 65)⟩,⟨Z1265,(R (R Z5008 u48 48) u76 76),Z1265,Z1265⟩,⟨(R Z2130 u106 106),(R (R Z5799 u38 38) u106 106),(R Z2130 u106 106),(R Z2130 u106 106)⟩,⟨(R u49 Z2932 49),Z6584,(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R u65 Z450 65),(R Z4098 u76 76),(R Z7578 u94 94),(R u65 Z450 65)⟩,⟨(R u20 Z1405 20),Z5147,(R u20 Z1405 20),(R u20 Z1405 20)⟩,⟨Z2327,(R Z6076 u104 104),Z2327,Z2327⟩,⟨(R u127 Z3164 127),Z6695,(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R (R Z723 u74 74) u94 94),(R Z4528 u106 106),(R Z7686 u116 116),(R (R Z723 u74 74) u94 94)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z5523 u38 38),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2526 113),(R Z6252 u94 94),(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨(R u127 Z3299 127),Z7022,(R u127 Z3299 127),(R u127 Z3299 127)⟩⟩,⟨⟨(R u20 Z974 20),(R Z4819 u106 106),Z7765,(R u20 Z974 20)⟩,⟨Z1901,Z5671,Z1901,Z1901⟩,⟨(R u113 Z2745 113),Z6459,(R u113 Z2745 113),(R u113 Z2745 113)⟩,⟨Z3578,Z7260,Z3578,Z3578⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3595,(R Z7272 u104 104),(R u1 Z5 1)⟩,⟨(R (R u20 (R Z996 u4 4) 20) u24 24),(R Z4855 u48 48),(R (R Z7779 u104 104) u116 116),(R (R u20 (R Z996 u4 4) 20) u24 24)⟩,⟨Z1912,(R Z5683 u48 48),Z1912,Z1912⟩,⟨(R Z2774 u38 38),(R Z6468 u104 104),(R Z2774 u38 38),(R Z2774 u38 38)⟩⟩,⟨⟨(R u65 Z238 65),Z3746,Z7371,(R u65 Z238 65)⟩,⟨Z1282,(R Z5016 u76 76),Z1282,Z1282⟩,⟨Z2137,(R Z5806 u38 38),Z2137,Z2137⟩,⟨(R u113 Z2952 113),Z6595,(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R u10 Z470 10),Z4136,(R Z7586 u94 94),(R u10 Z470 10)⟩,⟨(R u124 Z1424 124),(R Z5153 u48 48),(R u124 Z1424 124),(R u124 Z1424 124)⟩,⟨Z2338,Z6083,Z2338,Z2338⟩,⟨Z3182,(R Z6703 u116 116),Z3182,Z3182⟩⟩,⟨⟨(R u15 Z734 15),Z4550,(R Z7691 u94 94),(R u15 Z734 15)⟩,⟨(R Z1735 u38 38),(R Z5533 u38 38),(R Z1735 u38 38),(R Z1735 u38 38)⟩,⟨(R u113 Z2531 113),Z6260,(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3321,Z7030,Z3321,Z3321⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3639,(R Z7290 u116 116),(R u65 Z28 65)⟩,⟨(R u86 Z1108 86),(R Z4900 u48 48),(R Z7823 u104 104),(R u86 Z1108 86)⟩,⟨(R Z1971 u104 104),(R Z5722 u38 38),(R Z1971 u104 104),(R Z1971 u104 104)⟩,⟨(R u86 Z2797 86),(R (R Z6506 u94 94) u104 104),(R u86 Z2797 86),(R u86 Z2797 86)⟩⟩,⟨⟨Z288,Z3814,(R Z7392 u116 116),Z288⟩,⟨(R u10 Z1300 10),(R Z5042 u76 76),(R u10 Z1300 10),(R u10 Z1300 10)⟩,⟨Z2153,(R Z5834 u48 48),Z2153,Z2153⟩,⟨Z2998,Z6624,Z2998,Z2998⟩⟩,⟨⟨(R u79 Z550 79),Z4178,(R Z7634 u94 94),(R u79 Z550 79)⟩,⟨(R Z1495 u94 94),(R Z5177 u106 106),(R Z1495 u94 94),(R Z1495 u94 94)⟩,⟨(R (R Z2372 u38 38) u48 48),Z6176,(R (R Z2372 u38 38) u48 48),(R (R Z2372 u38 38) u48 48)⟩,⟨Z3217,Z6920,Z3217,Z3217⟩⟩,⟨⟨(R u79 Z754 79),(R Z4618 u38 38),(R (R Z7714 u94 94) u104 104),(R u79 Z754 79)⟩,⟨Z1786,(R Z5558 u38 38),Z1786,Z1786⟩,⟨(R u49 Z2547 49),Z6292,(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3412,Z7194,Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3686,Z7328,(R u65 Z71 65)⟩,⟨(R u88 Z1159 88),(R Z4968 u76 76),Z7844,(R u88 Z1159 88)⟩,⟨(R Z2027 u104 104),(R Z5755 u38 38),(R Z2027 u104 104),(R Z2027 u104 104)⟩,⟨(R u127 Z2841 127),Z6536,(R u127 Z2841 127),(R u127 Z2841 127)⟩⟩,⟨⟨(R u79 Z331 79),Z3861,Z7432,(R u79 Z331 79)⟩,⟨(R (R Z1339 u74 74) u94 94),Z5107,(R (R Z1339 u74 74) u94 94),(R (R Z1339 u74 74) u94 94)⟩,⟨Z2230,Z5891,Z2230,Z2230⟩,⟨(R u127 Z3062 127),Z6654,(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R u15 Z631 15),Z4384,Z7651,(R u15 Z631 15)⟩,⟨(R Z1526 u22 22),(R Z5450 u48 48),(R Z1526 u22 22),(R Z1526 u22 22)⟩,⟨(R Z2399 u106 106),Z6204,(R Z2399 u106 106),(R Z2399 u106 106)⟩,⟨(R u127 Z3248 127),Z6973,(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨Z811,Z4706,(R (R Z7730 u94 94) u116 116),Z811⟩,⟨Z1817,Z5598,Z1817,Z1817⟩,⟨(R u49 Z2598 49),Z6348,(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3467,Z7230,Z3467,Z3467⟩⟩⟩,⟨⟨⟨(R (R u68 Z190 68) u84 84),Z3721,(R (R Z7346 u94 94) u104 104),(R (R u68 Z190 68) u84 84)⟩,⟨Z1236,(R Z4990 u76 76),Z1236,Z1236⟩,⟨Z2096,(R Z5779 u48 48),Z2096,Z2096⟩,⟨(R Z2884 u24 24),Z6563,(R Z2884 u24 24),(R Z2884 u24 24)⟩⟩,⟨⟨(R u88 (R u68 Z391 68) 88),(R Z4014 u38 38),(R Z7469 u104 104),(R u88 (R u68 Z391 68) 88)⟩,⟨Z1389,(R Z5134 u48 48),Z1389,Z1389⟩,⟨(R u124 Z2276 124),Z6056,(R u124 Z2276 124),(R u124 Z2276 124)⟩,⟨(R u63 Z3125 63),(R Z6678 u116 116),(R u63 Z3125 63),(R u63 Z3125 63)⟩⟩,⟨⟨(R u10 Z689 10),Z4474,(R Z7671 u104 104),(R u10 Z689 10)⟩,⟨(R Z1630 u24 24),(R Z5493 u106 106),(R Z1630 u24 24),(R Z1630 u24 24)⟩,⟨(R Z2505 u104 104),Z6227,(R Z2505 u104 104),(R Z2505 u104 104)⟩,⟨(R u63 Z3266 63),(R Z6998 u116 116),(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨Z936,(R Z4746 u76 76),(R Z7753 u104 104),Z936⟩,⟨(R (R Z1865 u104 104) u116 116),(R Z5643 u48 48),(R (R Z1865 u104 104) u116 116),(R (R Z1865 u104 104) u116 116)⟩,⟨(R u49 Z2713 49),(R Z6438 u116 116),(R u49 Z2713 49),(R u49 Z2713 49)⟩,⟨Z3540,(R Z7247 u94 94),Z3540,Z3540⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3613,(R Z7276 u104 104),(R u1 Z12 1)⟩,⟨(R Z1046 u22 22),(R (R Z4869 u38 38) u106 106),(R Z7788 u116 116),(R Z1046 u22 22)⟩,⟨Z1922,(R Z5694 u48 48),Z1922,Z1922⟩,⟨(R (R Z2779 u22 22) u38 38),(R Z6482 u116 116),(R (R Z2779 u22 22) u38 38),(R (R Z2779 u22 22) u38 38)⟩⟩,⟨⟨Z249,Z3763,(R Z7378 u104 104),Z249⟩,⟨Z1287,(R (R (R Z5022 u38 38) u76 76) u106 106),Z1287,Z1287⟩,⟨Z2141,(R (R Z5813 u38 38) u48 48),Z2141,Z2141⟩,⟨(R u113 Z2958 113),(R Z6603 u104 104),(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R u10 Z478 10),Z4147,Z7592,(R u10 Z478 10)⟩,⟨Z1447,(R Z5159 u38 38),Z1447,Z1447⟩,⟨Z2342,(R Z6090 u116 116),Z2342,Z2342⟩,⟨Z3195,(R Z6708 u116 116),Z3195,Z3195⟩⟩,⟨⟨(R u79 Z742 79),(R Z4574 u48 48),(R Z7695 u94 94),(R u79 Z742 79)⟩,⟨Z1751,(R Z5542 u38 38),Z1751,Z1751⟩,⟨(R u113 Z2535 113),(R Z6268 u104 104),(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨Z3326,Z7176,Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3645,Z7295,(R u65 Z34 65)⟩,⟨(R u88 (R u86 Z1115 86) 88),(R Z4910 u76 76),(R (R Z7827 u104 104) u116 116),(R u88 (R u86 Z1115 86) 88)⟩,⟨Z1975,(R Z5732 u106 106),Z1975,Z1975⟩,⟨Z2806,(R Z6514 u94 94),Z2806,Z2806⟩⟩,⟨⟨(R u86 Z293 86),Z3826,(R Z7396 u116 116),(R u86 Z293 86)⟩,⟨(R u10 Z1305 10),(R (R Z5053 u48 48) u76 76),(R u10 Z1305 10),(R u10 Z1305 10)⟩,⟨Z2189,(R (R Z5843 u48 48) u106 106),Z2189,Z2189⟩,⟨Z3009,(R Z6632 u104 104),Z3009,Z3009⟩⟩,⟨⟨(R u79 Z557 79),Z4322,(R Z7639 u94 94),(R u79 Z557 79)⟩,⟨Z1501,(R Z5187 u48 48),Z1501,Z1501⟩,⟨Z2378,Z6186,Z2378,Z2378⟩,⟨(R Z3226 u94 94),(R Z6925 u104 104),(R Z3226 u94 94),(R Z3226 u94 94)⟩⟩,⟨⟨(R u15 Z760 15),(R Z4652 u106 106),(R Z7718 u94 94),(R u15 Z760 15)⟩,⟨Z1796,(R Z5566 u106 106),Z1796,Z1796⟩,⟨(R u49 Z2551 49),Z6310,(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨Z3432,Z7201,Z3432,Z3432⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3691,Z7333,(R u68 (R u65 Z116 65) 68)⟩,⟨Z1167,(R (R Z4972 u76 76) u106 106),(R Z7850 u116 116),Z1167⟩,⟨Z2037,(R Z5760 u38 38),Z2037,Z2037⟩,⟨(R u127 Z2850 127),(R Z6543 u104 104),(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨(R u79 Z343 79),Z3874,(R Z7440 u94 94),(R u79 Z343 79)⟩,⟨Z1355,(R Z5111 u48 48),Z1355,Z1355⟩,⟨Z2237,Z5935,Z2237,Z2237⟩,⟨(R u124 Z3107 124),Z6660,(R u124 Z3107 124),(R u124 Z3107 124)⟩⟩,⟨⟨(R u79 Z646 79),Z4404,(R Z7657 u116 116),(R u79 Z646 79)⟩,⟨(R u63 (R u15 Z1572 15) 63),(R Z5460 u48 48),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u63 (R u15 Z2420 15) 63),Z6210,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨(R u127 Z3252 127),(R Z6979 u116 116),(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨(R u49 (R u1 Z831 1) 49),(R Z4720 u48 48),Z7736,(R u49 (R u1 Z831 1) 49)⟩,⟨Z1821,Z5605,Z1821,Z1821⟩,⟨(R u113 Z2634 113),(R Z6408 u94 94),(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3493,Z7234,Z3493,Z3493⟩⟩⟩,⟨⟨⟨Z194,Z3726,(R Z7351 u94 94),Z194⟩,⟨Z1254,(R (R Z4998 u48 48) u76 76),Z1254,Z1254⟩,⟨Z2105,(R (R Z5789 u38 38) u106 106),Z2105,Z2105⟩,⟨(R (R Z2906 u104 104) u116 116),Z6568,(R (R Z2906 u104 104) u116 116),(R (R Z2906 u104 104) u116 116)⟩⟩,⟨⟨(R u10 (R u1 Z415 1) 10),(R Z4062 u76 76),Z7488,(R u10 (R u1 Z415 1) 10)⟩,⟨Z1394,(R Z5139 u38 38),Z1394,Z1394⟩,⟨Z2300,Z6063,Z2300,Z2300⟩,⟨(R u63 Z3140 63),Z6683,(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨Z706,Z4502,(R Z7675 u116 116),Z706⟩,⟨(R Z1655 u94 94),Z5510,(R Z1655 u94 94),(R Z1655 u94 94)⟩,⟨(R u49 Z2514 49),Z6234,(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨(R u127 Z3292 127),(R Z7009 u104 104),(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩,⟨⟨Z962,Z4754,Z7757,Z962⟩,⟨(R Z1892 u38 38),(R Z5654 u38 38),(R Z1892 u38 38),(R Z1892 u38 38)⟩,⟨(R u113 Z2731 113),Z6446,(R u113 Z2731 113),(R u113 Z2731 113)⟩,⟨Z3557,Z7251,Z3557,Z3557⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3617,(R Z7280 u116 116),(R u65 Z20 65)⟩,⟨(R u86 Z1053 86),(R Z4879 u48 48),(R (R Z7800 u104 104) u116 116),(R u86 Z1053 86)⟩,⟨Z1957,(R Z5710 u106 106),Z1957,Z1957⟩,⟨(R u86 Z2788 86),Z6492,(R u86 Z2788 86),(R u86 Z2788 86)⟩⟩,⟨⟨(R (R Z271 u22 22) u38 38),Z3793,(R Z7382 u104 104),(R (R Z271 u22 22) u38 38)⟩,⟨(R u10 Z1291 10),(R (R Z5026 u38 38) u76 76),(R u10 Z1291 10),(R u10 Z1291 10)⟩,⟨(R u10 Z2145 10),(R (R Z5819 u48 48) u106 106),(R u10 Z2145 10),(R u10 Z2145 10)⟩,⟨(R Z2986 u60 60),Z6610,(R Z2986 u60 60),(R Z2986 u60 60)⟩⟩,⟨⟨(R u10 Z483 10),(R Z4154 u38 38),Z7607,(R u10 Z483 10)⟩,⟨Z1470,(R Z5164 u38 38),Z1470,Z1470⟩,⟨Z2347,Z6095,Z2347,Z2347⟩,⟨Z3199,Z6905,Z3199,Z3199⟩⟩,⟨⟨(R u79 Z746 79),(R (R Z4593 u38 38) u106 106),(R Z7701 u94 94),(R u79 Z746 79)⟩,⟨(R Z1760 u106 106),Z5546,(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨(R u113 Z2539 113),Z6276,(R u113 Z2539 113),(R u113 Z2539 113)⟩,⟨Z3376,(R Z7181 u104 104),Z3376,Z3376⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3661,Z7301,(R u1 Z42 1)⟩,⟨Z1141,(R (R Z4914 u76 76) u106 106),Z7833,Z1141⟩,⟨Z2001,(R Z5737 u106 106),Z2001,Z2001⟩,⟨(R u63 Z2815 63),(R (R Z6523 u94 94) u116 116),(R u63 Z2815 63),(R u63 Z2815 63)⟩⟩,⟨⟨(R u15 Z305 15),Z3832,(R Z7423 u94 94),(R u15 Z305 15)⟩,⟨Z1310,(R Z5093 u38 38),Z1310,Z1310⟩,⟨Z2212,(R Z5851 u106 106),Z2212,Z2212⟩,⟨(R u63 Z3037 63),(R Z6639 u104 104),(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R u10 Z577 10),(R Z4342 u106 106),Z7643,(R u10 Z577 10)⟩,⟨Z1507,(R Z5424 u106 106),Z1507,Z1507⟩,⟨Z2388,Z6194,Z2388,Z2388⟩,⟨(R u63 Z3233 63),Z6934,(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨(R u15 Z766 15),(R (R Z4659 u48 48) u106 106),(R Z7722 u94 94),(R u15 Z766 15)⟩,⟨Z1800,(R Z5571 u106 106),Z1800,Z1800⟩,⟨(R u113 Z2575 113),(R Z6323 u104 104),(R u113 Z2575 113),(R u113 Z2575 113)⟩,⟨Z3439,Z7218,Z3439,Z3439⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3699,Z7337,(R u65 Z127 65)⟩,⟨(R u88 (R u86 Z1211 86) 88),(R Z4976 u76 76),(R u88 (R u86 Z1211 86) 88),(R u88 (R u86 Z1211 86) 88)⟩,⟨(R (R Z2052 u38 38) u48 48),Z5765,(R (R Z2052 u38 38) u48 48),(R (R Z2052 u38 38) u48 48)⟩,⟨Z2860,Z6548,Z2860,Z2860⟩⟩,⟨⟨Z353,Z3881,Z7448,Z353⟩,⟨Z1366,Z5116,Z1366,Z1366⟩,⟨Z2242,Z6034,Z2242,Z2242⟩,⟨(R u124 Z3116 124),Z6667,(R u124 Z3116 124),(R u124 Z3116 124)⟩⟩,⟨⟨(R u79 Z657 79),Z4418,Z7663,(R u79 Z657 79)⟩,⟨(R u127 (R u79 Z1598 79) 127),(R Z5469 u48 48),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u127 (R u79 Z2446 79) 127),Z6215,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨(R u127 Z3256 127),(R Z6987 u94 94),(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨(R u113 (R u65 Z857 65) 113),(R Z4737 u76 76),Z7743,(R u113 (R u65 Z857 65) 113)⟩,⟨Z1829,(R Z5613 u48 48),Z1829,Z1829⟩,⟨(R u20 Z2654 20),Z6416,(R u20 Z2654 20),(R u20 Z2654 20)⟩,⟨Z3510,(R Z7238 u94 94),Z3510,Z3510⟩⟩⟩,⟨⟨⟨(R u1 Z201 1),Z3733,(R Z7355 u104 104),(R u1 Z201 1)⟩,⟨Z1260,(R Z5004 u76 76),Z1260,Z1260⟩,⟨Z2121,(R (R Z5796 u38 38) u106 106),Z2121,Z2121⟩,⟨(R u49 Z2921 49),(R Z6576 u104 104),(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨(R u65 Z446 65),(R Z4084 u76 76),(R Z7575 u116 116),(R u65 Z446 65)⟩,⟨(R u20 Z1399 20),Z5143,(R u20 Z1399 20),(R u20 Z1399 20)⟩,⟨Z2319,Z6071,Z2319,Z2319⟩,⟨(R u127 Z3154 127),Z6688,(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R (R Z720 u74 74) u94 94),(R Z4520 u38 38),Z7680,(R (R Z720 u74 74) u94 94)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5520,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u49 Z2518 49),Z6246,(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨(R u127 (R u124 Z3296 124) 127),(R (R Z7019 u104 104) u116 116),(R u127 (R u124 Z3296 124) 127),(R u127 (R u124 Z3296 124) 127)⟩⟩,⟨⟨(R Z967 u84 84),(R Z4764 u48 48),Z7761,(R Z967 u84 84)⟩,⟨Z1897,Z5662,Z1897,Z1897⟩,⟨(R u113 Z2739 113),Z6454,(R u113 Z2739 113),(R u113 Z2739 113)⟩,⟨Z3563,Z7255,Z3563,Z3563⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3632,Z7285,(R u65 Z24 65)⟩,⟨Z1075,Z4889,(R Z7818 u104 104),Z1075⟩,⟨Z1967,(R (R Z5718 u38 38) u106 106),Z1967,Z1967⟩,⟨Z2793,(R Z6499 u94 94),Z2793,Z2793⟩⟩,⟨⟨(R u86 Z281 86),Z3800,Z7388,(R u86 Z281 86)⟩,⟨(R u10 Z1296 10),(R Z5031 u76 76),(R u10 Z1296 10),(R u10 Z1296 10)⟩,⟨(R u10 Z2149 10),Z5827,(R u10 Z2149 10),(R u10 Z2149 10)⟩,⟨Z2990,Z6616,Z2990,Z2990⟩⟩,⟨⟨(R u15 Z518 15),(R Z4162 u106 106),Z7626,(R u15 Z518 15)⟩,⟨Z1491,(R Z5168 u48 48),Z1491,Z1491⟩,⟨Z2358,Z6100,Z2358,Z2358⟩,⟨Z3209,Z6912,Z3209,Z3209⟩⟩,⟨⟨(R u79 Z750 79),(R Z4604 u38 38),(R Z7707 u94 94),(R u79 Z750 79)⟩,⟨Z1765,(R Z5553 u38 38),Z1765,Z1765⟩,⟨(R u49 Z2543 49),(R Z6283 u116 116),(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨Z3393,Z7187,Z3393,Z3393⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3668,Z7320,(R u68 (R u65 Z62 65) 68)⟩,⟨(R Z1153 u24 24),(R (R Z4957 u38 38) u76 76),(R Z7837 u116 116),(R Z1153 u24 24)⟩,⟨Z2016,(R Z5749 u48 48),Z2016,Z2016⟩,⟨(R u63 Z2826 63),(R Z6529 u94 94),(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨(R u15 Z315 15),Z3847,(R Z7427 u104 104),(R u15 Z315 15)⟩,⟨Z1329,Z5103,Z1329,Z1329⟩,⟨Z2219,(R Z5859 u48 48),Z2219,Z2219⟩,⟨(R u127 (R u124 Z3051 124) 127),(R (R Z6644 u104 104) u116 116),(R u127 (R u124 Z3051 124) 127),(R u127 (R u124 Z3051 124) 127)⟩⟩,⟨⟨Z618,(R Z4356 u48 48),Z7647,Z618⟩,⟨Z1516,Z5433,Z1516,Z1516⟩,⟨(R Z2395 u106 106),Z6199,(R Z2395 u106 106),(R Z2395 u106 106)⟩,⟨(R u63 Z3239 63),Z6961,(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩,⟨⟨(R u79 Z792 79),(R Z4680 u48 48),(R Z7726 u94 94),(R u79 Z792 79)⟩,⟨Z1812,(R Z5583 u48 48),Z1812,Z1812⟩,⟨Z2594,Z6336,Z2594,Z2594⟩,⟨Z3456,Z7226,Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u68 Z174 68),Z3706,Z7341,(R u68 Z174 68)⟩,⟨(R u88 (R u86 Z1223 86) 88),(R Z4981 u76 76),(R u88 (R u86 Z1223 86) 88),(R u88 (R u86 Z1223 86) 88)⟩,⟨Z2083,(R Z5771 u106 106),Z2083,Z2083⟩,⟨Z2873,(R Z6558 u116 116),Z2873,Z2873⟩⟩,⟨⟨(R Z377 u24 24),(R Z3975 u76 76),(R Z7461 u104 104),(R Z377 u24 24)⟩,⟨Z1375,Z5127,Z1375,Z1375⟩,⟨Z2257,Z6040,Z2257,Z2257⟩,⟨(R u124 (R Z3121 u116 116) 124),Z6672,(R u124 (R Z3121 u116 116) 124),(R u124 (R Z3121 u116 116) 124)⟩⟩,⟨⟨Z669,(R Z4454 u48 48),(R Z7667 u104 104),Z669⟩,⟨Z1619,(R Z5488 u106 106),Z1619,Z1619⟩,⟨(R Z2501 u104 104),(R Z6222 u116 116),(R Z2501 u104 104),(R Z2501 u104 104)⟩,⟨(R u127 Z3260 127),(R Z6991 u94 94),(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨(R u86 Z908 86),(R (R Z4742 u38 38) u76 76),(R Z7749 u104 104),(R u86 Z908 86)⟩,⟨Z1846,(R Z5628 u48 48),Z1846,Z1846⟩,⟨(R Z2668 u60 60),Z6428,(R Z2668 u60 60),(R Z2668 u60 60)⟩,⟨Z3522,(R Z7243 u94 94),Z3522,Z3522⟩⟩⟩,⟨⟨⟨(R u65 Z226 65),Z3739,(R Z7359 u116 116),(R u65 Z226 65)⟩,⟨Z1267,(R Z5009 u76 76),Z1267,Z1267⟩,⟨(R Z2131 u106 106),(R (R Z5801 u38 38) u106 106),(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨(R u113 Z2940 113),Z6587,(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨(R u65 Z452 65),(R Z4100 u76 76),(R (R Z7581 u94 94) u104 104),(R u65 Z452 65)⟩,⟨Z1406,(R Z5148 u38 38),Z1406,Z1406⟩,⟨Z2328,Z6078,Z2328,Z2328⟩,⟨(R u127 Z3165 127),Z6696,(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R u15 Z728 15),Z4534,Z7687,(R u15 Z728 15)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z5525 u106 106),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2527 113),Z6254,(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨(R u127 Z3300 127),Z7026,(R u127 Z3300 127),(R u127 Z3300 127)⟩⟩,⟨⟨(R u20 Z979 20),(R Z4822 u48 48),(R Z7766 u116 116),(R u20 Z979 20)⟩,⟨Z1905,(R (R Z5673 u38 38) u106 106),Z1905,Z1905⟩,⟨Z2750,Z6460,Z2750,Z2750⟩,⟨Z3579,(R Z7262 u116 116),Z3579,Z3579⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3598,(R Z7273 u104 104),(R u1 Z7 1)⟩,⟨Z1023,(R Z4859 u38 38),(R Z7780 u104 104),Z1023⟩,⟨Z1918,(R (R Z5689 u48 48) u106 106),Z1918,Z1918⟩,⟨(R (R Z2776 u22 22) u38 38),Z6472,(R (R Z2776 u22 22) u38 38),(R (R Z2776 u22 22) u38 38)⟩⟩,⟨⟨(R u65 Z239 65),Z3747,Z7372,(R u65 Z239 65)⟩,⟨Z1283,(R (R Z5017 u48 48) u76 76),Z1283,Z1283⟩,⟨Z2138,(R (R Z5807 u38 38) u48 48),Z2138,Z2138⟩,⟨(R u113 Z2953 113),Z6596,(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R u10 Z471 10),Z4138,(R Z7587 u94 94),(R u10 Z471 10)⟩,⟨(R u124 Z1427 124),Z5156,(R u124 Z1427 124),(R u124 Z1427 124)⟩,⟨Z2339,Z6084,Z2339,Z2339⟩,⟨Z3190,(R Z6704 u116 116),Z3190,Z3190⟩⟩,⟨⟨(R u15 Z735 15),(R Z4554 u38 38),(R Z7692 u94 94),(R u15 Z735 15)⟩,⟨Z1736,(R Z5535 u106 106),Z1736,Z1736⟩,⟨(R u113 Z2532 113),Z6262,(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨Z3323,(R Z7031 u116 116),Z3323,Z3323⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3641,(R Z7291 u116 116),(R u65 Z29 65)⟩,⟨(R u86 Z1109 86),(R Z4907 u76 76),(R (R Z7824 u104 104) u116 116),(R u86 Z1109 86)⟩,⟨(R Z1972 u104 104),(R Z5724 u38 38),(R Z1972 u104 104),(R Z1972 u104 104)⟩,⟨(R u86 Z2798 86),(R (R Z6507 u94 94) u104 104),(R u86 Z2798 86),(R u86 Z2798 86)⟩⟩,⟨⟨(R u86 Z289 86),Z3816,Z7393,(R u86 Z289 86)⟩,⟨(R u10 Z1302 10),(R (R Z5043 u48 48) u76 76),(R u10 Z1302 10),(R u10 Z1302 10)⟩,⟨(R u10 Z2154 10),(R Z5838 u106 106),(R u10 Z2154 10),(R u10 Z2154 10)⟩,⟨(R u124 Z3002 124),Z6627,(R u124 Z3002 124),(R u124 Z3002 124)⟩⟩,⟨⟨(R u79 Z551 79),Z4186,(R Z7635 u94 94),(R u79 Z551 79)⟩,⟨(R Z1496 u94 94),Z5178,(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨(R (R Z2374 u38 38) u48 48),Z6182,(R (R Z2374 u38 38) u48 48),(R (R Z2374 u38 38) u48 48)⟩,⟨Z3220,(R Z6921 u94 94),Z3220,Z3220⟩⟩,⟨⟨(R u79 Z757 79),(R Z4636 u48 48),(R (R (R Z7715 u94 94) u104 104) u116 116),(R u79 Z757 79)⟩,⟨Z1787,(R Z5559 u106 106),Z1787,Z1787⟩,⟨(R u49 Z2548 49),Z6302,(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨Z3417,(R Z7195 u104 104),Z3417,Z3417⟩⟩⟩,⟨⟨⟨Z88,Z3688,Z7330,Z88⟩,⟨(R u88 Z1161 88),(R Z4969 u76 76),(R Z7846 u116 116),(R u88 Z1161 88)⟩,⟨(R Z2028 u104 104),(R Z5756 u38 38),(R Z2028 u104 104),(R Z2028 u104 104)⟩,⟨(R u127 Z2846 127),Z6538,(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨(R u79 Z335 79),Z3866,(R Z7434 u94 94),(R u79 Z335 79)⟩,⟨(R (R Z1340 u74 74) u94 94),(R Z5108 u106 106),(R (R Z1340 u74 74) u94 94),(R (R Z1340 u74 74) u94 94)⟩,⟨Z2231,Z5907,Z2231,Z2231⟩,⟨(R u127 Z3063 127),Z6655,(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R u15 Z633 15),(R Z4388 u38 38),Z7652,(R u15 Z633 15)⟩,⟨Z1553,Z5454,Z1553,Z1553⟩,⟨(R Z2400 u106 106),(R Z6206 u104 104),(R Z2400 u106 106),(R Z2400 u106 106)⟩,⟨(R u127 Z3249 127),Z6974,(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨(R u49 (R u1 Z821 1) 49),(R Z4710 u48 48),(R (R Z7731 u94 94) u116 116),(R u49 (R u1 Z821 1) 49)⟩,⟨Z1818,(R Z5599 u38 38),Z1818,Z1818⟩,⟨(R u49 Z2610 49),Z6402,(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3488,(R Z7231 u104 104),Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R (R (R u68 Z191 68) u76 76) u84 84),Z3722,(R Z7348 u94 94),(R (R (R u68 Z191 68) u76 76) u84 84)⟩,⟨Z1241,(R Z4991 u76 76),Z1241,Z1241⟩,⟨Z2099,Z5780,Z2099,Z2099⟩,⟨(R Z2885 u24 24),Z6564,(R Z2885 u24 24),(R Z2885 u24 24)⟩⟩,⟨⟨(R u88 (R u68 Z396 68) 88),(R Z4034 u48 48),(R (R Z7471 u104 104) u116 116),(R u88 (R u68 Z396 68) 88)⟩,⟨Z1390,Z5135,Z1390,Z1390⟩,⟨(R u124 Z2285 124),(R Z6058 u94 94),(R u124 Z2285 124),(R u124 Z2285 124)⟩,⟨(R u63 Z3127 63),(R Z6679 u116 116),(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R u10 Z690 10),(R Z4478 u38 38),(R Z7672 u104 104),(R u10 Z690 10)⟩,⟨(R Z1631 u24 24),(R Z5499 u48 48),(R Z1631 u24 24),(R Z1631 u24 24)⟩,⟨(R u49 Z2509 49),Z6228,(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨(R u63 Z3268 63),Z7000,(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨Z937,(R (R Z4747 u48 48) u76 76),Z7754,Z937⟩,⟨Z1871,(R Z5647 u48 48),Z1871,Z1871⟩,⟨(R u49 Z2718 49),(R Z6439 u116 116),(R u49 Z2718 49),(R u49 Z2718 49)⟩,⟨Z3542,Z7248,Z3542,Z3542⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3614,(R Z7277 u104 104),(R u1 Z15 1)⟩,⟨(R Z1048 u22 22),(R (R Z4872 u38 38) u48 48),(R Z7795 u116 116),(R Z1048 u22 22)⟩,⟨Z1923,(R Z5704 u48 48),Z1923,Z1923⟩,⟨Z2782,(R Z6483 u116 116),Z2782,Z2782⟩⟩,⟨⟨Z258,Z3765,(R Z7379 u104 104),Z258⟩,⟨Z1288,(R (R Z5023 u38 38) u76 76),Z1288,Z1288⟩,⟨Z2142,(R Z5815 u38 38),Z2142,Z2142⟩,⟨Z2961,(R Z6604 u104 104),Z2961,Z2961⟩⟩,⟨⟨(R u10 Z480 10),Z4148,(R Z7594 u116 116),(R u10 Z480 10)⟩,⟨Z1452,(R Z5160 u38 38),Z1452,Z1452⟩,⟨Z2343,(R Z6091 u116 116),Z2343,Z2343⟩,⟨Z3196,Z6711,Z3196,Z3196⟩⟩,⟨⟨(R u79 Z743 79),(R Z4576 u48 48),(R Z7696 u94 94),(R u79 Z743 79)⟩,⟨Z1754,Z5543,Z1754,Z1754⟩,⟨(R u113 Z2536 113),Z6270,(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨Z3327,(R Z7177 u94 94),Z3327,Z3327⟩⟩⟩,⟨⟨⟨Z35,Z3647,(R Z7296 u94 94),Z35⟩,⟨(R u88 (R u86 Z1118 86) 88),(R Z4911 u76 76),(R (R Z7830 u104 104) u116 116),(R u88 (R u86 Z1118 86) 88)⟩,⟨(R Z1976 u104 104),(R Z5733 u106 106),(R Z1976 u104 104),(R Z1976 u104 104)⟩,⟨(R u63 Z2808 63),(R Z6515 u94 94),(R u63 Z2808 63),(R u63 Z2808 63)⟩⟩,⟨⟨Z295,Z3827,Z7397,Z295⟩,⟨Z1306,Z5088,Z1306,Z1306⟩,⟨Z2191,(R Z5844 u106 106),Z2191,Z2191⟩,⟨(R Z3016 u106 106),(R Z6634 u104 104),(R Z3016 u106 106),(R Z3016 u106 106)⟩⟩,⟨⟨(R Z562 u76 76),Z4326,(R (R Z7640 u94 94) u116 116),(R Z562 u76 76)⟩,⟨Z1503,(R Z5189 u48 48),Z1503,Z1503⟩,⟨Z2382,Z6188,Z2382,Z2382⟩,⟨(R Z3227 u94 94),Z6927,(R Z3227 u94 94),(R Z3227 u94 94)⟩⟩,⟨⟨(R u15 Z761 15),(R Z4654 u106 106),(R Z7719 u94 94),(R u15 Z761 15)⟩,⟨Z1797,(R Z5567 u106 106),Z1797,Z1797⟩,⟨(R u113 Z2572 113),Z6311,(R u113 Z2572 113),(R u113 Z2572 113)⟩,⟨Z3434,Z7215,Z3434,Z3434⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3692,Z7334,(R u68 (R u65 Z117 65) 68)⟩,⟨Z1168,(R Z4973 u76 76),(R Z7852 u116 116),Z1168⟩,⟨Z2040,(R Z5761 u106 106),Z2040,Z2040⟩,⟨(R u127 Z2852 127),(R Z6544 u104 104),(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨(R u79 Z344 79),Z3875,(R (R Z7441 u94 94) u116 116),(R u79 Z344 79)⟩,⟨Z1356,Z5112,Z1356,Z1356⟩,⟨Z2238,(R Z5942 u116 116),Z2238,Z2238⟩,⟨(R u124 Z3109 124),(R Z6662 u116 116),(R u124 Z3109 124),(R u124 Z3109 124)⟩⟩,⟨⟨(R u79 Z647 79),(R Z4405 u48 48),Z7658,(R u79 Z647 79)⟩,⟨(R u63 (R u15 Z1573 15) 63),Z5461,(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u63 (R u15 Z2421 15) 63),Z6211,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨(R u127 Z3253 127),Z6980,(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R u113 (R u65 Z847 65) 113),Z4726,(R Z7738 u116 116),(R u113 (R u65 Z847 65) 113)⟩,⟨Z1823,Z5607,Z1823,Z1823⟩,⟨(R u113 Z2635 113),Z6410,(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3495,(R Z7235 u116 116),Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u1 Z195 1),Z3727,(R Z7352 u94 94),(R u1 Z195 1)⟩,⟨Z1256,(R Z5001 u76 76),Z1256,Z1256⟩,⟨Z2107,(R Z5791 u38 38),Z2107,Z2107⟩,⟨Z2912,Z6571,Z2912,Z2912⟩⟩,⟨⟨(R u1 Z420 1),(R Z4070 u76 76),(R Z7567 u94 94),(R u1 Z420 1)⟩,⟨Z1395,Z5140,Z1395,Z1395⟩,⟨Z2316,Z6064,Z2316,Z2316⟩,⟨(R u127 Z3151 127),Z6684,(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨Z712,Z4510,Z7676,Z712⟩,⟨Z1659,(R Z5512 u38 38),Z1659,Z1659⟩,⟨(R u49 Z2515 49),Z6236,(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨(R u127 Z3293 127),(R Z7016 u104 104),(R u127 Z3293 127),(R u127 Z3293 127)⟩⟩,⟨⟨(R Z964 u84 84),Z4757,Z7758,(R Z964 u84 84)⟩,⟨(R Z1893 u38 38),(R Z5656 u106 106),(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨(R u113 Z2732 113),Z6448,(R u113 Z2732 113),(R u113 Z2732 113)⟩,⟨Z3559,Z7252,Z3559,Z3559⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3618,Z7282,(R u65 Z21 65)⟩,⟨(R u86 Z1057 86),(R Z4884 u106 106),Z7803,(R u86 Z1057 86)⟩,⟨Z1958,(R Z5713 u48 48),Z1958,Z1958⟩,⟨(R u86 Z2789 86),(R Z6494 u94 94),(R u86 Z2789 86),(R u86 Z2789 86)⟩⟩,⟨⟨(R (R Z272 u22 22) u38 38),Z3794,Z7383,(R (R Z272 u22 22) u38 38)⟩,⟨Z1293,(R (R Z5028 u38 38) u76 76),Z1293,Z1293⟩,⟨(R u10 Z2146 10),(R Z5820 u106 106),(R u10 Z2146 10),(R u10 Z2146 10)⟩,⟨(R Z2987 u60 60),Z6611,(R Z2987 u60 60),(R Z2987 u60 60)⟩⟩,⟨⟨(R u10 Z484 10),(R Z4155 u38 38),(R Z7613 u104 104),(R u10 Z484 10)⟩,⟨Z1471,(R Z5165 u106 106),Z1471,Z1471⟩,⟨Z2348,Z6096,Z2348,Z2348⟩,⟨Z3200,(R Z6906 u94 94),Z3200,Z3200⟩⟩,⟨⟨(R u79 Z747 79),(R (R Z4594 u38 38) u106 106),(R (R Z7702 u94 94) u116 116),(R u79 Z747 79)⟩,⟨Z1761,(R Z5547 u48 48),Z1761,Z1761⟩,⟨(R u113 Z2540 113),Z6278,(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨Z3378,Z7183,Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R u10 (R u1 Z43 1) 10),Z3663,Z7303,(R u10 (R u1 Z43 1) 10)⟩,⟨Z1142,(R (R Z4917 u48 48) u76 76),(R Z7834 u116 116),Z1142⟩,⟨Z2002,(R Z5739 u48 48),Z2002,Z2002⟩,⟨(R u63 Z2820 63),(R (R Z6524 u94 94) u116 116),(R u63 Z2820 63),(R u63 Z2820 63)⟩⟩,⟨⟨(R u15 Z308 15),Z3842,Z7424,(R u15 Z308 15)⟩,⟨Z1316,(R Z5095 u106 106),Z1316,Z1316⟩,⟨Z2214,(R Z5853 u48 48),Z2214,Z2214⟩,⟨(R u127 (R u124 Z3045 124) 127),(R Z6640 u104 104),(R u127 (R u124 Z3045 124) 127),(R u127 (R u124 Z3045 124) 127)⟩⟩,⟨⟨(R u10 Z578 10),(R Z4343 u106 106),Z7644,(R u10 Z578 10)⟩,⟨Z1510,(R Z5427 u48 48),Z1510,Z1510⟩,⟨Z2389,Z6195,Z2389,Z2389⟩,⟨(R u63 Z3234 63),Z6938,(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨(R u79 Z786 79),(R (R Z4660 u48 48) u106 106),(R Z7723 u94 94),(R u79 Z786 79)⟩,⟨Z1808,(R Z5573 u48 48),Z1808,Z1808⟩,⟨(R u113 Z2576 113),Z6328,(R u113 Z2576 113),(R u113 Z2576 113)⟩,⟨Z3451,(R Z7220 u104 104),Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3701,Z7338,(R u65 Z128 65)⟩,⟨(R u88 (R u86 Z1212 86) 88),(R Z4978 u76 76),(R u88 (R u86 Z1212 86) 88),(R u88 (R u86 Z1212 86) 88)⟩,⟨(R Z2053 u38 38),(R Z5768 u106 106),(R Z2053 u38 38),(R Z2053 u38 38)⟩,⟨Z2862,Z6551,Z2862,Z2862⟩⟩,⟨⟨Z357,Z3885,(R Z7450 u116 116),Z357⟩,⟨Z1369,(R Z5118 u38 38),Z1369,Z1369⟩,⟨Z2244,Z6035,Z2244,Z2244⟩,⟨(R u124 (R Z3118 u116 116) 124),Z6668,(R u124 (R Z3118 u116 116) 124),(R u124 (R Z3118 u116 116) 124)⟩⟩,⟨⟨(R u79 Z658 79),Z4420,(R Z7664 u116 116),(R u79 Z658 79)⟩,⟨(R u127 (R u79 Z1599 79) 127),(R (R Z5474 u38 38) u106 106),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u127 (R u79 Z2447 79) 127),Z6216,(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨(R u127 Z3257 127),(R Z6988 u94 94),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨Z864,(R Z4739 u76 76),(R Z7745 u116 116),Z864⟩,⟨Z1830,(R (R Z5618 u38 38) u106 106),Z1830,Z1830⟩,⟨(R u20 Z2657 20),Z6420,(R u20 Z2657 20),(R u20 Z2657 20)⟩,⟨Z3514,(R Z7239 u94 94),Z3514,Z3514⟩⟩⟩,⟨⟨⟨(R u1 Z213 1),Z3735,Z7356,(R u1 Z213 1)⟩,⟨Z1262,(R (R Z5005 u76 76) u106 106),Z1262,Z1262⟩,⟨Z2122,(R (R Z5797 u38 38) u106 106),Z2122,Z2122⟩,⟨(R u49 Z2927 49),Z6580,(R u49 Z2927 49),(R u49 Z2927 49)⟩⟩,⟨⟨(R u65 Z447 65),(R (R Z4086 u38 38) u76 76),Z7576,(R u65 Z447 65)⟩,⟨Z1400,(R Z5144 u48 48),Z1400,Z1400⟩,⟨Z2321,Z6072,Z2321,Z2321⟩,⟨(R u127 Z3162 127),(R Z6691 u116 116),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R Z721 u94 94),Z4522,(R Z7682 u116 116),(R Z721 u94 94)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5521,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u49 Z2524 49),Z6248,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨(R u127 (R u124 Z3297 124) 127),(R Z7020 u104 104),(R u127 (R u124 Z3297 124) 127),(R u127 (R u124 Z3297 124) 127)⟩⟩,⟨⟨Z969,(R Z4806 u106 106),Z7762,Z969⟩,⟨Z1899,(R Z5665 u106 106),Z1899,Z1899⟩,⟨(R u113 Z2743 113),Z6455,(R u113 Z2743 113),(R u113 Z2743 113)⟩,⟨Z3566,Z7256,Z3566,Z3566⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3633,Z7286,(R u65 Z25 65)⟩,⟨(R u88 (R u86 Z1103 86) 88),(R Z4890 u48 48),(R (R Z7820 u104 104) u116 116),(R u88 (R u86 Z1103 86) 88)⟩,⟨Z1968,(R Z5719 u38 38),Z1968,Z1968⟩,⟨(R u86 Z2794 86),(R Z6500 u94 94),(R u86 Z2794 86),(R u86 Z2794 86)⟩⟩,⟨⟨Z284,Z3810,(R Z7389 u116 116),Z284⟩,⟨Z1297,(R (R Z5032 u48 48) u76 76),Z1297,Z1297⟩,⟨Z2150,(R Z5828 u48 48),Z2150,Z2150⟩,⟨(R Z2991 u60 60),(R Z6619 u116 116),(R Z2991 u60 60),(R Z2991 u60 60)⟩⟩,⟨⟨(R u15 Z519 15),Z4170,(R Z7631 u116 116),(R u15 Z519 15)⟩,⟨Z1492,(R Z5173 u106 106),Z1492,Z1492⟩,⟨Z2367,Z6170,Z2367,Z2367⟩,⟨Z3211,(R Z6914 u116 116),Z3211,Z3211⟩⟩,⟨⟨(R u79 Z751 79),(R (R Z4606 u38 38) u48 48),(R (R Z7709 u94 94) u116 116),(R u79 Z751 79)⟩,⟨Z1770,(R Z5554 u38 38),Z1770,Z1770⟩,⟨(R u49 Z2544 49),Z6286,(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨Z3395,Z7190,Z3395,Z3395⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3670,(R Z7321 u94 94),(R u68 (R u65 Z64 65) 68)⟩,⟨(R Z1154 u24 24),(R (R Z4959 u76 76) u106 106),Z7839,(R Z1154 u24 24)⟩,⟨Z2022,Z5751,Z2022,Z2022⟩,⟨(R u127 Z2834 127),(R Z6531 u94 94),(R u127 Z2834 127),(R u127 Z2834 127)⟩⟩,⟨⟨(R u15 Z318 15),Z3848,Z7429,(R u15 Z318 15)⟩,⟨(R (R Z1335 u74 74) u94 94),Z5104,(R (R Z1335 u74 74) u94 94),(R (R Z1335 u74 74) u94 94)⟩,⟨Z2223,(R Z5863 u48 48),Z2223,Z2223⟩,⟨(R u127 Z3056 127),(R Z6647 u104 104),(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R u15 Z621 15),Z4358,Z7648,(R u15 Z621 15)⟩,⟨Z1519,(R Z5439 u48 48),Z1519,Z1519⟩,⟨(R Z2396 u106 106),Z6200,(R Z2396 u106 106),(R Z2396 u106 106)⟩,⟨(R u63 Z3241 63),(R Z6964 u104 104),(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨(R u79 Z793 79),Z4690,(R (R Z7727 u94 94) u116 116),(R u79 Z793 79)⟩,⟨Z1813,Z5587,Z1813,Z1813⟩,⟨(R u49 Z2595 49),(R Z6338 u116 116),(R u49 Z2595 49),(R u49 Z2595 49)⟩,⟨Z3458,(R Z7227 u94 94),Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u68 Z180 68),Z3716,Z7342,(R u68 Z180 68)⟩,⟨(R u88 (R u86 Z1224 86) 88),(R (R Z4982 u38 38) u76 76),(R u88 (R u86 Z1224 86) 88),(R u88 (R u86 Z1224 86) 88)⟩,⟨Z2084,(R Z5773 u106 106),Z2084,Z2084⟩,⟨(R Z2881 u24 24),(R Z6559 u116 116),(R Z2881 u24 24),(R Z2881 u24 24)⟩⟩,⟨⟨(R (R Z378 u4 4) u24 24),Z3978,(R Z7465 u116 116),(R (R Z378 u4 4) u24 24)⟩,⟨Z1376,Z5128,Z1376,Z1376⟩,⟨(R (R Z2263 u48 48) u60 60),Z6043,(R (R Z2263 u48 48) u60 60),(R (R Z2263 u48 48) u60 60)⟩,⟨(R u124 (R Z3122 u116 116) 124),Z6674,(R u124 (R Z3122 u116 116) 124),(R u124 (R Z3122 u116 116) 124)⟩⟩,⟨⟨Z671,(R Z4456 u48 48),(R Z7668 u104 104),Z671⟩,⟨(R Z1627 u24 24),(R Z5489 u106 106),(R Z1627 u24 24),(R Z1627 u24 24)⟩,⟨(R Z2502 u104 104),(R Z6223 u116 116),(R Z2502 u104 104),(R Z2502 u104 104)⟩,⟨(R u127 Z3261 127),(R Z6994 u104 104),(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨(R Z914 u84 84),(R Z4743 u76 76),(R Z7750 u104 104),(R Z914 u84 84)⟩,⟨(R u68 Z1848 68),(R (R Z5634 u48 48) u106 106),(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨Z2700,Z6430,Z2700,Z2700⟩,⟨Z3524,(R Z7244 u94 94),Z3524,Z3524⟩⟩⟩,⟨⟨⟨(R u65 Z227 65),Z3741,Z7360,(R u65 Z227 65)⟩,⟨Z1268,(R Z5011 u76 76),Z1268,Z1268⟩,⟨(R Z2133 u106 106),(R Z5802 u38 38),(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨(R u113 Z2943 113),Z6588,(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨(R Z455 u74 74),(R (R Z4106 u48 48) u76 76),(R Z7583 u94 94),(R Z455 u74 74)⟩,⟨(R u20 Z1408 20),Z5149,(R u20 Z1408 20),(R u20 Z1408 20)⟩,⟨Z2329,Z6079,Z2329,Z2329⟩,⟨(R u127 Z3166 127),Z6699,(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R u15 Z730 15),(R Z4538 u48 48),(R Z7688 u94 94),(R u15 Z730 15)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z5528 u48 48),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2528 113),Z6255,(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨Z3317,Z7027,Z3317,Z3317⟩⟩,⟨⟨(R u20 Z985 20),(R Z4834 u48 48),(R Z7767 u116 116),(R u20 Z985 20)⟩,⟨Z1906,(R (R Z5676 u38 38) u48 48),Z1906,Z1906⟩,⟨Z2753,Z6462,Z2753,Z2753⟩,⟨Z3589,Z7264,Z3589,Z3589⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p38329 ok38329)
