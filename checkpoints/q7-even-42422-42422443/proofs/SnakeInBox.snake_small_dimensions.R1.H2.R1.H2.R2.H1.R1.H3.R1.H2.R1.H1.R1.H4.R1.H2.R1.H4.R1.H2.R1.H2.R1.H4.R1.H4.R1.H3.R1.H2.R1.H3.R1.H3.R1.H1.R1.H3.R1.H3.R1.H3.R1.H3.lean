import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H3_R1_H1_R1_H3_R1_H3_R1_H3_R1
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
private def s33502 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3506559) (lf 93462246801446) (lf 57349)) (node (lf 59926403964941) (lf 981884780365135896) (lf 59926403964941) (lf 59926403964941)) (node (lf 103366625961301253300994070) (lf 963870381587464246) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 70926889558125) (lf 909834889686761540) (lf 70926889558125) (lf 70926889558125))) (node (node (lf 86321394720907) (lf 107214598209590) (lf 9002857882564526833714) (lf 86321394720907)) (node (lf 35737953558553) (lf 1116978477548273692) (lf 35737953558553) (lf 35737953558553)) (node (lf 1135028616763637916) (lf 8043744292016778559552) (lf 1135028616763637916) (lf 1135028616763637916)) (node (lf 17249018049) (lf 1098959680723648520) (lf 17249018049) (lf 17249018049))) (node (node (lf 1677910023) (lf 112159849906192) (lf 9002920938456868274236) (lf 1677910023)) (node (lf 680003) (lf 819750793317302316) (lf 680003) (lf 680003)) (node (lf 68727060930667) (lf 9150566958536455831630) (lf 68727060930667) (lf 68727060930667)) (node (lf 3457327) (lf 1099008059235991560) (lf 3457327) (lf 3457327))) (node (node (lf 8117414157133615939732) (lf 963882480107700240) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 121509793800333) (lf 1135026961187029036) (lf 121509793800333) (lf 121509793800333)) (node (lf 13724918087124272316500) (lf 105012756545548) (lf 13724918087124272316500) (lf 13724918087124272316500)) (node (lf 3539287) (lf 9003074034455920082956) (lf 3539287) (lf 3539287)))) (node (node (node (lf 1409359877) (lf 13691805720) (lf 891816085010481190) (lf 1409359877)) (node (lf 1581231) (lf 1080969471201902616) (lf 1581231) (lf 1581231)) (node (lf 1777753) (lf 9298023806540972556346) (lf 1777753) (lf 1777753)) (node (lf 141304224719085) (lf 945866978798223434) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 9731956871) (lf 981891934036115520) (lf 103361072824376) (lf 9731956871)) (node (lf 102816351084699) (lf 7084387479601361141788) (lf 102816351084699) (lf 102816351084699)) (node (lf 942187) (lf 113263120121934) (lf 942187) (lf 942187)) (node (lf 3211529) (lf 97860293378056) (lf 3211529) (lf 3211529))) (node (node (lf 48929945329673) (lf 8043483056850111528976) (lf 8117477227315245695044) (lf 48929945329673)) (node (lf 12027664488512300269574) (lf 1080963973643681836) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 1957999) (lf 9298140915524447191126) (lf 1957999) (lf 1957999)) (node (lf 3391803) (lf 891789696731234316) (lf 3391803) (lf 3391803))) (node (node (lf 1319055) (lf 9150566924451595370512) (lf 1319055) (lf 1319055)) (node (lf 131405532684431) (lf 9297996778346138517550) (lf 131405532684431) (lf 131405532684431)) (node (lf 16712130775) (lf 1062954525352886292) (lf 16712130775) (lf 16712130775)) (node (lf 3514795) (lf 801722104512135188) (lf 3514795) (lf 3514795)))) (node (node (node (lf 13745036271621) (lf 112160655564828) (lf 129749620686886) (lf 13745036271621)) (node (lf 11289920815357025861650) (lf 136353133035544) (lf 11289920815357025861650) (lf 11289920815357025861650)) (node (lf 104576584825608357357895706) (lf 8855401027962940342330) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 1056879) (lf 1062968266563772504) (lf 1056879) (lf 1056879))) (node (node (lf 9731956877) (lf 119860459233370) (lf 111057654333496) (lf 9731956877)) (node (lf 68723839311917) (lf 9298023790048298139676) (lf 68723839311917) (lf 68723839311917)) (node (lf 7449944167) (lf 1135026966287581274) (lf 7449944167) (lf 7449944167)) (node (lf 3375385) (lf 120952453529608) (lf 3375385) (lf 3375385))) (node (node (lf 12550627475) (lf 900815592649768976) (lf 7969939304621831503942) (lf 12550627475)) (node (lf 118760746303684) (lf 981890277923356716) (lf 118760746303684) (lf 118760746303684)) (node (lf 16040714415) (lf 105015306240008) (lf 16040714415) (lf 16040714415)) (node (lf 3293509) (lf 909804095509299212) (lf 3293509) (lf 3293509))) (node (node (lf 10805813393) (lf 1116978477548142616) (lf 10805813393) (lf 10805813393)) (node (lf 102158438020455122562727954) (lf 981880382318870574) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 66527500640313) (lf 134148203995174) (lf 66527500640313) (lf 66527500640313)) (node (lf 3342701) (lf 7748479269057321205780) (lf 3342701) (lf 3342701)))) (node (node (node (lf 11476787339) (lf 136352529055788) (lf 846770195413827626) (lf 11476787339)) (node (lf 2007229) (lf 1117012562409111576) (lf 2007229) (lf 2007229)) (node (lf 68725718605853) (lf 963882483328925760) (lf 68725718605853) (lf 68725718605853)) (node (lf 2023615) (lf 909804095508938760) (lf 2023615) (lf 2023615))) (node (node (lf 14161240211) (lf 138551552344148) (lf 134148204068920) (lf 14161240211)) (node (lf 1581247) (lf 8043708243428550230044) (lf 1581247) (lf 1581247)) (node (lf 1925227) (lf 1135024767532761174) (lf 1925227) (lf 1925227)) (node (lf 3522847) (lf 1098986069003108360) (lf 3522847) (lf 3522847))) (node (node (lf 85837127663780156267462668) (lf 900825488254566416) (lf 1062968266563846232) (lf 85837127663780156267462668)) (node (lf 129207314800843) (lf 136353133035564) (lf 129207314800843) (lf 129207314800843)) (node (lf 16577896691) (lf 134148203995144) (lf 16577896691) (lf 16577896691)) (node (lf 3244369) (lf 882782499758440460) (lf 3244369) (lf 3244369))) (node (node (lf 25841543503883) (lf 837765192095219736) (lf 25841543503883) (lf 25841543503883)) (node (lf 64327135158341) (lf 9150449851752004452406) (lf 64327135158341) (lf 64327135158341)) (node (lf 8389615707) (lf 1098976173398679602) (lf 8389615707) (lf 8389615707)) (node (lf 3449251) (lf 8707754996888236507156) (lf 3449251) (lf 3449251))))) (node (node (node (node (lf 90119) (lf 109964250185744) (lf 1062947375842476070) (lf 90119)) (node (lf 11068532865973856059404) (lf 864793387331960856) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 135804250415315) (lf 8855419040162426601526) (lf 135804250415315) (lf 135804250415315)) (node (lf 68726792364093) (lf 972885278027612228) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 85771571798154) (lf 878307492936286266) (lf 9002920932959310135346) (lf 85771571798154)) (node (lf 1405189058262908952) (lf 918829991964557340) (lf 1405189058262908952) (lf 1405189058262908952)) (node (lf 17248788697) (lf 9150566950839874437184) (lf 17248788697) (lf 17248788697)) (node (lf 3162371) (lf 103358119854088) (lf 3162371) (lf 3162371))) (node (node (lf 12282159251) (lf 981863889643962384) (lf 972880880585080892) (lf 12282159251)) (node (lf 1728707) (lf 95663149137964) (lf 1728707) (lf 1728707)) (node (lf 13429734148749317144620) (lf 9298276019115222040654) (lf 13429734148749317144620) (lf 13429734148749317144620)) (node (lf 3195187) (lf 6936642381429482881036) (lf 3195187) (lf 3195187))) (node (node (lf 270363) (lf 1135019265948090384) (lf 270363) (lf 270363)) (node (lf 990904631520952460) (lf 6863008546213539004462) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 16712114419) (lf 860280997248581652) (lf 16712114419) (lf 16712114419)) (node (lf 3277145) (lf 945837291111497748) (lf 3277145) (lf 3277145)))) (node (node (node (lf 4630683653) (lf 119859854393368) (lf 103361072824358) (lf 4630683653)) (node (lf 16174669969) (lf 113263120072728) (lf 16174669969) (lf 16174669969)) (node (lf 66526426865689) (lf 981894682412531770) (lf 66526426865689) (lf 66526426865689)) (node (lf 139104664527069) (lf 1098989367538212938) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 13892706443) (lf 13691846691) (lf 972885277557686328) (lf 13892706443)) (node (lf 9224227824150620029098) (lf 837755298235498524) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 1892547) (lf 1117005970708299854) (lf 1892547) (lf 1892547)) (node (lf 3326217) (lf 945853783786012680) (lf 3326217) (lf 3326217))) (node (node (lf 84628054252200188107210772) (lf 819734300642869264) (lf 945863680867319876) (lf 84628054252200188107210772)) (node (lf 127007486189767) (lf 109963645501484) (lf 127007486189767) (lf 127007486189767)) (node (lf 7584210991) (lf 9150666044325327929434) (lf 7584210991) (lf 7584210991)) (node (lf 3350935) (lf 1098955282677284876) (lf 3350935) (lf 3350935))) (node (node (lf 1564827) (lf 9298275985030361579536) (lf 1564827) (lf 1564827)) (node (lf 130855776862350) (lf 9150449847353957941294) (lf 130855776862350) (lf 130855776862350)) (node (lf 16577781975) (lf 105014769303590) (lf 16577781975) (lf 16577781975)) (node (lf 3342691) (lf 882786895388934164) (lf 3342691) (lf 3342691)))) (node (node (node (lf 1188963496839159814) (lf 963877533110681628) (lf 9002812842170206535722) (lf 1188963496839159814)) (node (lf 12550824083) (lf 981897974504865816) (lf 12550824083) (lf 12550824083)) (node (lf 138003542139083) (lf 9298239979323086733370) (lf 138003542139083) (lf 138003542139083)) (node (lf 1007711) (lf 1098999263142862940) (lf 1007711) (lf 1007711))) (node (node (lf 1543675923) (lf 113262784577614) (lf 990907372917112888) (lf 1543675923)) (node (lf 106115557187741) (lf 981894680399265820) (lf 106115557187741) (lf 106115557187741)) (node (lf 6912794663) (lf 113263388557390) (lf 6912794663) (lf 6912794663)) (node (lf 3522841) (lf 882808885621522440) (lf 3522841) (lf 3522841))) (node (node (lf 14698373275) (lf 7084369458605781860368) (lf 9002983994349209714758) (lf 14698373275)) (node (lf 1663051) (lf 13691846700) (lf 1663051) (lf 1663051)) (node (lf 7584211053) (lf 107758515421192) (lf 7584211053) (lf 7584211053)) (node (lf 3227975) (lf 76972793724940) (lf 3227975) (lf 3227975))) (node (node (lf 1319057) (lf 102258474057752) (lf 1319057) (lf 1319057)) (node (lf 1089990970954113218) (lf 9150666020136072118318) (lf 1089990970954113218) (lf 1089990970954113218)) (node (lf 113643749955258445145505848) (lf 882798991828877354) (lf 113643749955258445145505848) (lf 113643749955258445145505848)) (node (lf 3441009) (lf 8707709960891962720276) (lf 3441009) (lf 3441009)))) (node (node (node (lf 13624500363) (lf 112163273687086) (lf 9002893906963499352106) (lf 13624500363)) (node (lf 1499191) (lf 1135043453861691416) (lf 1499191) (lf 1499191)) (node (lf 1567320846287716380) (lf 1135019269169315904) (lf 1567320846287716380) (lf 1567320846287716380)) (node (lf 8658067577) (lf 76972793364488) (lf 8658067577) (lf 8658067577))) (node (node (lf 15944596496403) (lf 1117012567442522202) (lf 7748515319844572790844) (lf 15944596496403)) (node (lf 1581121) (lf 981870486714220572) (lf 1581121) (lf 1581121)) (node (lf 7181262891) (lf 1117024662674407536) (lf 7181262891) (lf 7181262891)) (node (lf 3309863) (lf 1098987168514752520) (lf 3309863) (lf 3309863))) (node (node (lf 103914386186381) (lf 8043645186436697161744) (lf 1099008059235991656) (lf 103914386186381)) (node (lf 8634058124478226456770) (lf 1117005965339246636) (lf 8634058124478226456770) (lf 8634058124478226456770)) (node (lf 16577880275) (lf 76972189597708) (lf 16577880275) (lf 16577880275)) (node (lf 3162451) (lf 909804097522712588) (lf 3162451) (lf 3162451))) (node (node (lf 90068884532266470469812234) (lf 927837185984806936) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 51133264076821) (lf 963880283634581558) (lf 51133264076821) (lf 51133264076821)) (node (lf 16980599027) (lf 12818645048) (lf 16980599027) (lf 16980599027)) (node (lf 3219847) (lf 7969939277134040809492) (lf 3219847) (lf 3219847))))) (node (node (node (node (lf 1138823) (lf 1134986279256350736) (lf 108856349229094) (lf 1138823)) (node (lf 61026049777679) (lf 1080966172666970136) (lf 61026049777679) (lf 61026049777679)) (node (lf 135804116164807) (lf 9298239977124063477814) (lf 135804116164807) (lf 135804116164807)) (node (lf 114852675792889672121417788) (lf 1062957271447494724) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 1171471) (lf 963877535123947578) (lf 1098976173398753330) (lf 1171471)) (node (lf 94902964506261946789871642) (lf 9150368772665060474908) (lf 94902964506261946789871642) (lf 94902964506261946789871642)) (node (lf 14765719712) (lf 9298276011418640646208) (lf 14765719712) (lf 14765719712)) (node (lf 3227907) (lf 129749620146184) (lf 3227907) (lf 3227907))) (node (node (lf 14429905047) (lf 702640709660016656) (lf 8707854098070271393852) (lf 14429905047)) (node (lf 1459221259480481796) (lf 1116988373152940076) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 139104396091627) (lf 1080983764853276756) (lf 139104396091627) (lf 139104396091627)) (node (lf 3359031) (lf 8117234002149041668108) (lf 3359031) (lf 3359031))) (node (node (lf 221199) (lf 981863889644453904) (lf 221199) (lf 221199)) (node (lf 1695823) (lf 9150404811357684154414) (lf 1695823) (lf 1695823)) (node (lf 2023543) (lf 882786897200971796) (lf 2023543) (lf 2023543)) (node (lf 3473755) (lf 1098959680723795988) (lf 3473755) (lf 3473755)))) (node (node (node (lf 2617319431) (lf 138551552344088) (lf 1062957271447273510) (lf 2617319431)) (node (lf 16174817425) (lf 131954818023448) (lf 16174817425) (lf 16174817425)) (node (lf 16711885015) (lf 112162668970042) (lf 16711885015) (lf 16711885015)) (node (lf 9445872513900345131228) (lf 115455701016658) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 7600842263877932630150) (lf 117661167542358) (lf 1098986069003108408) (lf 7600842263877932630150)) (node (lf 1548349) (lf 9150422815860589019164) (lf 1548349) (lf 1548349)) (node (lf 133056612319426) (lf 131954818023508) (lf 133056612319426) (lf 133056612319426)) (node (lf 3293453) (lf 1062947375842476040) (lf 3293453) (lf 3293453))) (node (node (lf 1946378251) (lf 112159850070032) (lf 8707836088069808390212) (lf 1946378251)) (node (lf 127008023109831) (lf 1080966172666970156) (lf 127008023109831) (lf 127008023109831)) (node (lf 16175194347) (lf 107764958093380) (lf 16175194347) (lf 16175194347)) (node (lf 3473729) (lf 801717703244398604) (lf 3473729) (lf 3473729))) (node (node (lf 855771900466610318) (lf 837755296490422296) (lf 855771900466610318) (lf 855771900466610318)) (node (lf 22549217296) (lf 109962840408110) (lf 22549217296) (lf 22549217296)) (node (lf 2039929) (lf 107764957872166) (lf 2039929) (lf 2039929)) (node (lf 3260777) (lf 972858889278521364) (lf 3260777) (lf 3260777)))) (node (node (node (lf 5033271307) (lf 1135014318951071772) (lf 972870983906426922) (lf 5033271307)) (node (lf 133603213598867) (lf 119852807913496) (lf 133603213598867) (lf 133603213598867)) (node (lf 1126020867820241098) (lf 109964048367680) (lf 1126020867820241098) (lf 1126020867820241098)) (node (lf 2105595) (lf 1099008059235991647) (lf 2105595) (lf 2105595))) (node (node (lf 5570453523) (lf 1117005970372755534) (lf 990910671452045368) (lf 5570453523)) (node (lf 12953559197) (lf 927853683893977116) (lf 12953559197) (lf 12953559197)) (node (lf 66528037642343) (lf 117661435084884) (lf 66528037642343) (lf 66528037642343)) (node (lf 3473693) (lf 972880879511109640) (lf 3473693) (lf 3473693))) (node (node (lf 33537050976269) (lf 9150404794865009737744) (lf 972888577166475338) (lf 33537050976269)) (node (lf 12175328519691862294538) (lf 119860189937708) (lf 12175328519691862294538) (lf 12175328519691862294538)) (node (lf 16175194349) (lf 115455096930312) (lf 16175194349) (lf 16175194349)) (node (lf 3162443) (lf 7305757406889440149516) (lf 3162443) (lf 3162443))) (node (node (lf 417827) (lf 113254932512792) (lf 417827) (lf 417827)) (node (lf 8929206034056095482002) (lf 918836590779252790) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 140754200477940) (lf 105014769811498) (lf 140754200477940) (lf 140754200477940)) (node (lf 3178869) (lf 7748515297854340235284) (lf 3178869) (lf 3178869)))) (node (node (node (lf 24740957921293) (lf 107214061338670) (lf 1062942977796407338) (lf 24740957921293)) (node (lf 65424633258023) (lf 864776894657429532) (lf 65424633258023) (lf 65424633258023)) (node (lf 14832853149) (lf 8855365002464456196160) (lf 14832853149) (lf 14832853149)) (node (lf 8658034753) (lf 801722100888010760) (lf 8658034753) (lf 8658034753))) (node (node (lf 10182728842672787832836) (lf 1135043458626453624) (lf 9002893916859104002108) (lf 10182728842672787832836)) (node (lf 11806492703664705601568) (lf 8043744272225569259548) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 15906726059) (lf 981897974504915022) (lf 15906726059) (lf 15906726059)) (node (lf 3309867) (lf 1062964968028782600) (lf 3309867) (lf 3309867))) (node (node (lf 121506840682645) (lf 112163608985616) (lf 121506840682645) (lf 121506840682645)) (node (lf 8634058124478159274122) (lf 131948912214060) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 16309182643) (lf 882810539720867852) (lf 16309182643) (lf 16309182643)) (node (lf 3391829) (lf 9002956940865608237068) (lf 3391829) (lf 3391829))) (node (node (lf 129205167022219) (lf 1116988373152940056) (lf 129205167022219) (lf 129205167022219)) (node (lf 64327672045637) (lf 1135017069474971702) (lf 64327672045637) (lf 64327672045637)) (node (lf 16846315739) (lf 882810542942093372) (lf 16846315739) (lf 16846315739)) (node (lf 3441021) (lf 972858890352525332) (lf 3441021) (lf 3441021))))) (node (node (node (node (lf 1597579) (lf 4496654360) (lf 6979780646) (lf 1597579)) (node (lf 11745452175) (lf 112163071459352) (lf 11745452175) (lf 11745452175)) (node (lf 972895731106496662) (lf 7600923351756606799930) (lf 972895731106496662) (lf 972895731106496662)) (node (lf 139105067245789) (lf 945864779774967878) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 3154239495) (lf 112163273834560) (lf 909830483788398648) (lf 3154239495)) (node (lf 103916399648939) (lf 918834390011133980) (lf 103916399648939) (lf 103916399648939)) (node (lf 843877) (lf 119860459274330) (lf 843877) (lf 843877)) (node (lf 3318163) (lf 882798990016725000) (lf 3318163) (lf 3318163))) (node (node (lf 31337759301641) (lf 900805697044971536) (lf 7969885260326791331908) (lf 31337759301641)) (node (lf 13423386818) (lf 109963377033260) (lf 13423386818) (lf 13423386818)) (node (lf 138554573168874) (lf 1135039055815114836) (lf 138554573168874) (lf 138554573168874)) (node (lf 3277113) (lf 765688905285812236) (lf 3277113) (lf 3277113))) (node (node (lf 516111) (lf 8855401004873196158992) (lf 516111) (lf 516111)) (node (lf 100949364644899552838074382) (lf 918836590242381870) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 7986798679) (lf 972858889748545556) (lf 7986798679) (lf 7986798679)) (node (lf 3244381) (lf 7453250299084138692628) (lf 3244381) (lf 3244381)))) (node (node (node (lf 13355835527) (lf 878301993364799516) (lf 972888576092618790) (lf 13355835527)) (node (lf 63225878437907) (lf 13690896408) (lf 63225878437907) (lf 63225878437907)) (node (lf 1794139) (lf 927843783457488954) (lf 1794139) (lf 1794139)) (node (lf 9335178535360133824700) (lf 1098993770618060882) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 1140973577) (lf 138551888470140) (lf 1062958370958917688) (lf 1140973577)) (node (lf 33539064438813) (lf 7600923335263932383260) (lf 33539064438813) (lf 33539064438813)) (node (lf 7852630117) (lf 1080981571735781462) (lf 7852630117) (lf 7852630117)) (node (lf 3195157) (lf 108856349229064) (lf 3195157) (lf 3195157))) (node (node (lf 10537361555) (lf 1080943082922672144) (lf 1062957271447568452) (lf 10537361555)) (node (lf 8486466154191170060422) (lf 112163071459372) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 16040943823) (lf 105013292728328) (lf 16040943823) (lf 16040943823)) (node (lf 3178821) (lf 9002812825677532119052) (lf 3178821) (lf 3178821))) (node (node (lf 4362346525) (lf 85767544340504) (lf 4362346525) (lf 4362346525)) (node (lf 1728595) (lf 1135017068938100782) (lf 1728595) (lf 1728595)) (node (lf 66528440295481) (lf 12818645030) (lf 66528440295481) (lf 66528440295481)) (node (lf 3195245) (lf 1098959680723943444) (lf 3195245) (lf 3195245)))) (node (node (node (lf 9597722763) (lf 13691805740) (lf 1098971775351849002) (lf 9597722763)) (node (lf 16443220147) (lf 981902372551442456) (lf 16443220147) (lf 16443220147)) (node (lf 1126020317460381850) (lf 1117002671636545600) (lf 1126020317460381850) (lf 1126020317460381850)) (node (lf 2056439) (lf 801717702841434120) (lf 2056439) (lf 2056439))) (node (node (lf 14161191059) (lf 131948912214051) (lf 120953259130936) (lf 14161191059)) (node (lf 532543) (lf 1117004868243882012) (lf 532543) (lf 532543)) (node (lf 1621357445551800420) (lf 138552156323924) (lf 1621357445551800420) (lf 1621357445551800420)) (node (lf 3408159) (lf 1098981670956531720) (lf 3408159) (lf 3408159))) (node (node (lf 85835946946058649289785356) (lf 918836588229115920) (lf 9002984000946279481426) (lf 85835946946058649289785356)) (node (lf 113813212455051) (lf 113263388508204) (lf 113813212455051) (lf 113813212455051)) (node (lf 7852679251) (lf 6980100104) (lf 7852679251) (lf 7852679251)) (node (lf 3293515) (lf 846753702739410956) (lf 3293515) (lf 3293515))) (node (node (lf 10847144907794593103878) (lf 131948911886360) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 48933972369429) (lf 7600923349557583544374) (lf 48933972369429) (lf 48933972369429)) (node (lf 140754200461528) (lf 105015306682418) (lf 140754200461528) (lf 140754200461528)) (node (lf 3252619) (lf 8707745989688981749780) (lf 3252619) (lf 3252619)))) (node (node (node (lf 9887652990688889487364) (lf 878307492667850806) (lf 1062947375842525234) (lf 9887652990688889487364)) (node (lf 104465887019158) (lf 85767544471580) (lf 104465887019158) (lf 104465887019158)) (node (lf 16980353229) (lf 981890277923520576) (lf 16980353229) (lf 16980353229)) (node (lf 2105597) (lf 945837291111350280) (lf 2105597) (lf 2105597))) (node (node (lf 10182981046451145187332) (lf 819734300642705424) (lf 9002902924058358759484) (lf 10182981046451145187332)) (node (lf 1153027620231151776) (lf 9298140883638609985564) (lf 1153027620231151776) (lf 1153027620231151776)) (node (lf 16846250155) (lf 8855401038958056620110) (lf 16846250155) (lf 16846250155)) (node (lf 3457325) (lf 1098997064119549960) (lf 3457325) (lf 3457325))) (node (node (lf 121506572181645) (lf 1080973871396290576) (lf 121506572181645) (lf 121506572181645)) (node (lf 130306960629963) (lf 1117010363385823276) (lf 130306960629963) (lf 130306960629963)) (node (lf 66528306159701) (lf 945860934504169484) (lf 66528306159701) (lf 66528306159701)) (node (lf 3408215) (lf 990868890815528972) (lf 3408215) (lf 3408215))) (node (node (lf 128655344099466) (lf 112162400288792) (lf 128655344099466) (lf 128655344099466)) (node (lf 102762974726248130400632900) (lf 1135019268498227254) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 16846119099) (lf 105015977771068) (lf 16846119099) (lf 16846119099)) (node (lf 3359103) (lf 9003001981259928535060) (lf 3359103) (lf 3359103)))))) (node (node (node (node (node (lf 90117) (lf 3539327) (lf 846770192460890150) (lf 90117)) (node (lf 59927477723149) (lf 1080963973643681816) (lf 59927477723149) (lf 59927477723149)) (node (lf 103367511432038939215151126) (lf 1080963973643927606) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 68727329366109) (lf 909834883244310596) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 112709673787531) (lf 963877534855512118) (lf 8707746006181656166450) (lf 112709673787531)) (node (lf 66524816023607) (lf 1134992876326191132) (lf 66524816023607) (lf 66524816023607)) (node (lf 778331) (lf 8855401031261475225664) (lf 778331) (lf 778331)) (node (lf 2105585) (lf 93461307244552) (lf 2105585) (lf 2105585))) (node (node (lf 3691192343) (lf 927820693310210064) (lf 7969939299124273365052) (lf 3691192343)) (node (lf 1614019) (lf 837765192095219756) (lf 1614019) (lf 1614019)) (node (lf 68727060930661) (lf 9298140911126400680014) (lf 68727060930661) (lf 68727060930661)) (node (lf 3506479) (lf 666609713215078412) (lf 3506479) (lf 3506479))) (node (node (lf 8117414157133615939724) (lf 981896878617214992) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 130305886822541) (lf 1117024657037197356) (lf 130305886822541) (lf 130305886822541)) (node (lf 13724936101522781798484) (lf 1062926485121916940) (lf 13724936101522781798484) (lf 13724936101522781798484)) (node (lf 3178841) (lf 81367618863124) (lf 3178841) (lf 3178841)))) (node (node (node (lf 4630585349) (lf 113262784528408) (lf 909830483788398630) (lf 4630585349)) (node (lf 1433745) (lf 1116998268757737496) (lf 1433745) (lf 1433745)) (node (lf 66526426882133) (lf 112163609329722) (lf 66526426882133) (lf 66526426882133)) (node (lf 141304224719069) (lf 972888576562495562) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 11745239183) (lf 1080971125838446656) (lf 1062952873400696888) (lf 11745239183)) (node (lf 138001260109995) (lf 900822190524940316) (lf 138001260109995) (lf 138001260109995)) (node (lf 106994141370981130044981282) (lf 963883583377424462) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3227913) (lf 846774590507466760) (lf 3227913) (lf 3227913))) (node (node (lf 48932092846101) (lf 8855139796094808195088) (lf 9002920942854914785348) (lf 48932092846101)) (node (lf 12027736546106338197510) (lf 1116992771199516716) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 7584211051) (lf 9150666042126304673878) (lf 7584211051) (lf 7584211051)) (node (lf 3440955) (lf 972854491231862796) (lf 3440955) (lf 3440955))) (node (node (lf 1564833) (lf 9298140877041540218896) (lf 1564833) (lf 1564833)) (node (lf 130855776895174) (lf 900825490267832366) (lf 130855776895174) (lf 130855776895174)) (node (lf 16712130743) (lf 1062930883168428052) (lf 16712130743) (lf 16712130743)) (node (lf 3162467) (lf 8707664924895688933396) (lf 3162467) (lf 3162467)))) (node (node (node (lf 9739988966106397196292) (lf 112163273539612) (lf 1099008059235991590) (lf 9739988966106397196292)) (node (lf 12550856883) (lf 138552156323864) (lf 12550856883) (lf 12550856883)) (node (lf 121510733439179) (lf 8855419042361449857082) (lf 121510733439179) (lf 121510733439179)) (node (lf 1056863) (lf 1098997064119607384) (lf 1056863) (lf 1056863))) (node (node (lf 10805715085) (lf 131955087138928) (lf 1062960569982206008) (lf 10805715085)) (node (lf 68723839311901) (lf 112163609083932) (lf 68723839311901) (lf 68723839311901)) (node (lf 7047274567) (lf 1117024662405972080) (lf 7047274567) (lf 7047274567)) (node (lf 3408153) (lf 6979780616) (lf 3408153) (lf 3408153))) (node (node (lf 14698111123) (lf 783705505637187600) (lf 9002956972751445442630) (lf 14698111123)) (node (lf 13490503876) (lf 1080969471201902636) (lf 13490503876) (lf 13490503876)) (node (lf 8855513644349823500462) (lf 12818251784) (lf 8855513644349823500462) (lf 8855513644349823500462)) (node (lf 3342661) (lf 945832893065134092) (lf 3342661) (lf 3342661))) (node (node (lf 12953329821) (lf 1134992876326060056) (lf 12953329821) (lf 12953329821)) (node (lf 133605361377491) (lf 1080959575597416494) (lf 133605361377491) (lf 133605361377491)) (node (lf 113643749955258445950943320) (lf 105014769418282) (lf 113643749955258445950943320) (lf 113643749955258445950943320)) (node (lf 3211631) (lf 7969840197942238478356) (lf 3211631) (lf 3211631)))) (node (node (node (lf 13624270987) (lf 138551552344108) (lf 8707709972986590625834) (lf 13624270987)) (node (lf 16443220117) (lf 1135026961187029016) (lf 16443220117) (lf 16443220117)) (node (lf 68725718556701) (lf 981896881838440512) (lf 68725718556701) (lf 68725718556701)) (node (lf 1958079) (lf 945832893064773640) (lf 1958079) (lf 1958079))) (node (node (lf 14161436819) (lf 981902379597906006) (lf 1099008059235991608) (lf 14161436819)) (node (lf 1564859) (lf 8855364982673246896156) (lf 1564859) (lf 1564859)) (node (lf 7449976939) (lf 1080983771027472474) (lf 7449976939) (lf 7449976939)) (node (lf 3162407) (lf 972886377069330440) (lf 3162407) (lf 3162407))) (node (node (lf 85837127663781805736230924) (lf 918839886764048400) (lf 1098997064119681112) (lf 85837127663781805736230924)) (node (lf 120410416439435) (lf 138552156323884) (lf 120410416439435) (lf 120410416439435)) (node (lf 16846332147) (lf 860268902083624972) (lf 16846332147) (lf 16846332147)) (node (lf 3260753) (lf 9002893890470824935436) (lf 3260753) (lf 3260753))) (node (node (lf 58827831894059) (lf 864786790262095896) (lf 58827831894059) (lf 58827831894059)) (node (lf 46734814781461) (lf 9298023804341949300790) (lf 46734814781461) (lf 46734814781461)) (node (lf 8389615675) (lf 105015977410616) (lf 8389615675) (lf 8389615675)) (node (lf 3506553) (lf 9002902902068126203924) (lf 3506553) (lf 3506553))))) (node (node (node (node (lf 155655) (lf 112163273441296) (lf 1098976173398310950) (lf 155655)) (node (lf 1351139265865949196) (lf 109963645501464) (lf 1351139265865949196) (lf 1351139265865949196)) (node (lf 119311441748119) (lf 9150566945342316298294) (lf 119311441748119) (lf 119311441748119)) (node (lf 114852675792889672658419804) (lf 990899676537126980) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 112159850864778) (lf 109964250529850) (lf 9002956961756329164850) (lf 112159850864778)) (node (lf 1405189058732695576) (lf 783712102706954268) (lf 1405189058732695576) (lf 1405189058732695576)) (node (lf 14832836769) (lf 9298140903429819285568) (lf 14832836769) (lf 14832836769)) (node (lf 3187075) (lf 111055640772616) (lf 3187075) (lf 3187075))) (node (node (lf 14429642899) (lf 1080943082922508304) (lf 8707836083671761879100) (lf 14429642899)) (node (lf 1613893) (lf 963865983540641836) (lf 1613893) (lf 1613893)) (node (lf 13429788193594314407980) (lf 981902372551442516) (lf 13429788193594314407980) (lf 13429788193594314407980)) (node (lf 3277107) (lf 7231790286609372577804) (lf 3277107) (lf 3277107))) (node (node (lf 270351) (lf 927820693713305616) (lf 270351) (lf 270351)) (node (lf 1062962225558880396) (lf 7084369475098456277038) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 16980549875) (lf 105013293023252) (lf 16980549875) (lf 16980549875)) (node (lf 3293529) (lf 990873288056291348) (lf 3293529) (lf 3293529)))) (node (node (node (lf 1105927) (lf 131948911812632) (lf 1062952873400696870) (lf 1105927)) (node (lf 1581201) (lf 13422460952) (lf 1581201) (lf 1581201)) (node (lf 1549304248486510676) (lf 1080973874214862906) (lf 1549304248486510676) (lf 1549304248486510676)) (node (lf 139104664527037) (lf 972892974609006674) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 11745222791) (lf 13691846851) (lf 990899676335603768) (lf 11745222791)) (node (lf 9224227824150620029082) (lf 7896044218846057807900) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 1990891) (lf 1135020369217814606) (lf 1990891) (lf 1990891)) (node (lf 3178765) (lf 972875381952888840) (lf 3178765) (lf 3178765))) (node (node (lf 84628054252200188107210760) (lf 837748699420786704) (lf 8707809066472044118084) (lf 84628054252200188107210760)) (node (lf 113812943986823) (lf 112162668757036) (lf 113812943986823) (lf 113812943986823)) (node (lf 7449960527) (lf 9298276025712291807322) (lf 7449960527) (lf 7449960527)) (node (lf 3375425) (lf 6567806579146423091212) (lf 3375425) (lf 3375425))) (node (node (lf 1237135) (lf 85764859985944) (lf 1237135) (lf 1237135)) (node (lf 1071970524325265550) (lf 9298023799943902789678) (lf 1071970524325265550) (lf 1071970524325265550)) (node (lf 16577781943) (lf 105015306240038) (lf 16577781943) (lf 16577781943)) (node (lf 3178857) (lf 891794094777892884) (lf 3178857) (lf 3178857)))) (node (node (node (lf 1188963496839159812) (lf 981891931620196380) (lf 846770192461004842) (lf 1188963496839159812)) (node (lf 16308986035) (lf 1080977167783411736) (lf 16308986035) (lf 16308986035)) (node (lf 121510733373595) (lf 9298276008120105762874) (lf 121510733373595) (lf 121510733373595)) (node (lf 974959) (lf 129755190755432) (lf 974959) (lf 974959))) (node (node (lf 1812111379) (lf 963883583041880142) (lf 115455700910136) (lf 1812111379)) (node (lf 139101174472891) (lf 1080973872201596956) (lf 139101174472891) (lf 139101174472891)) (node (lf 16040911047) (lf 981897982155374670) (lf 16040911047) (lf 16040911047)) (node (lf 3375389) (lf 891816085010481160) (lf 3375389) (lf 3375389))) (node (node (lf 8043618171440365453450) (lf 900819990696345616) (lf 9003002008747719229510) (lf 8043618171440365453450)) (node (lf 12175328519692063694914) (lf 113263120072748) (lf 12175328519692063694914) (lf 12175328519692063694914)) (node (lf 7584211049) (lf 108858027065352) (lf 7584211049) (lf 7584211049)) (node (lf 3260743) (lf 1062926485121597452) (lf 3260743) (lf 3260743))) (node (node (lf 1581217) (lf 105557411594264) (lf 1581217) (lf 1581217)) (node (lf 981902380672499858) (lf 9298276001523035996206) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 136905775554777) (lf 945860936517435434) (lf 136905775554777) (lf 136905775554777)) (node (lf 3457393) (lf 9002857866071852417044) (lf 3457393) (lf 3457393)))) (node (node (node (lf 7453250302387237781643) (lf 927848737299611694) (lf 909820590197129258) (lf 7453250302387237781643)) (node (lf 31339772796967) (lf 783712100156801052) (lf 31339772796967) (lf 31339772796967)) (node (lf 1567320846287667228) (lf 927847081992372288) (lf 1567320846287667228) (lf 1567320846287667228)) (node (lf 8658067569) (lf 1062926485121237000) (lf 8658067569) (lf 8658067569))) (node (node (lf 46731190509587) (lf 1135026965952036954) (lf 7969876248729490063420) (lf 46731190509587)) (node (lf 11806208975238779568160) (lf 1080949679992766492) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 16040960235) (lf 1135039061183922288) (lf 16040960235) (lf 16040960235)) (node (lf 3326247) (lf 972888576092618760) (lf 3326247) (lf 3326247))) (node (node (lf 121506572230797) (lf 8855301925681393827856) (lf 121506572230797) (lf 121506572230797)) (node (lf 8043708269824413548682) (lf 1135020364117164076) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 16577880243) (lf 765688908842614796) (lf 16577880243) (lf 16577880243)) (node (lf 3195219) (lf 9002920912068589207564) (lf 3195219) (lf 3195219))) (node (node (lf 102816082649227) (lf 95663149137944) (lf 102816082649227) (lf 102816082649227)) (node (lf 64327403610181) (lf 981894682144096310) (lf 64327403610181) (lf 64327403610181)) (node (lf 16980599019) (lf 129755190755384) (lf 16980599019) (lf 16980599019)) (node (lf 3375485) (lf 8117513229723985657876) (lf 3375485) (lf 3375485))))) (node (node (node (node (lf 1204359) (lf 1134986279256612880) (lf 111055640920102) (lf 1204359)) (node (lf 11142328850567594852390) (lf 1116994970222805016) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 118211661586583) (lf 9298276005921082507318) (lf 118211661586583) (lf 118211661586583)) (node (lf 114852565098911132447113276) (lf 1098986074036666436) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 3154255887) (lf 981891933633462330) (lf 9003074055346641010738) (lf 3154255887)) (node (lf 94905178124558541550665770) (lf 9297942725255005323292) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 140752254075040) (lf 113263389507662) (lf 140752254075040) (lf 140752254075040)) (node (lf 3260675) (lf 134148203528200) (lf 3260675) (lf 3260675))) (node (node (lf 963870385950048390) (lf 6420169578360718196752) (lf 1062952873401057340) (lf 963870385950048390)) (node (lf 11953940565910645915652) (lf 1135002771930857516) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 132507057873101) (lf 1117012562409111636) (lf 132507057873101) (lf 132507057873101)) (node (lf 3424567) (lf 666609717644263436) (lf 3424567) (lf 3424567))) (node (node (lf 516123) (lf 1080943082922999824) (lf 516123) (lf 516123)) (node (lf 5302214727) (lf 9297978763947629002798) (lf 5302214727) (lf 5302214727)) (node (lf 8121147479) (lf 891794096455729172) (lf 8121147479) (lf 8121147479)) (node (lf 3490139) (lf 765693304271880212) (lf 3490139) (lf 3490139)))) (node (node (node (lf 4764803079) (lf 85764860043292) (lf 1098986069003108390) (lf 4764803079)) (node (lf 131954281660560) (lf 136352864600088) (lf 131954281660560) (lf 131954281660560)) (node (lf 136903762043081) (lf 1080976073238118458) (lf 136903762043081) (lf 136903762043081)) (node (lf 9445872513900345131196) (lf 1062964973599031378) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 1187857) (lf 119860190797914) (lf 945864778902454328) (lf 1187857)) (node (lf 35738222026797) (lf 9297996768450533867548) (lf 35738222026797) (lf 35738222026797)) (node (lf 7315726437) (lf 136352864600148) (lf 7315726437) (lf 7315726437)) (node (lf 3326221) (lf 1098976173398310920) (lf 3326221) (lf 3326221))) (node (node (lf 3959660571) (lf 79170474704912) (lf 9002983993249698086980) (lf 3959660571)) (node (lf 8486466157489772093634) (lf 1116994970222805036) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 16175194343) (lf 12818645087) (lf 16175194343) (lf 16175194343)) (node (lf 3506497) (lf 6936777489418304241676) (lf 3506497) (lf 3506497))) (node (node (lf 1318945) (lf 864776894657298456) (lf 1318945) (lf 1318945)) (node (lf 184725470298128) (lf 981894681607225390) (lf 184725470298128) (lf 184725470298128)) (node (lf 66528440393833) (lf 107758515421222) (lf 66528440393833) (lf 66528440393833)) (node (lf 3309929) (lf 990873288056438804) (lf 3309929) (lf 3309929)))) (node (node (node (lf 2885804043) (lf 100060054863916) (lf 990885382684344362) (lf 2885804043)) (node (lf 1089973376620322962) (lf 131948912214040) (lf 1089973376620322962) (lf 1089973376620322962)) (node (lf 990912328639266970) (lf 963880284305670208) (lf 990912328639266970) (lf 990912328639266970)) (node (lf 2105591) (lf 666609712007053320) (lf 2105591) (lf 2105591))) (node (node (lf 10134659219) (lf 1135020368882270286) (lf 118754235842616) (lf 10134659219)) (node (lf 16980123837) (lf 112160655704092) (lf 16980123837) (lf 16980123837)) (node (lf 66528037642341) (lf 119860458373204) (lf 66528037642341) (lf 66528037642341)) (node (lf 3490077) (lf 990895278289027080) (lf 3490077) (lf 3490077))) (node (node (lf 51129237020685) (lf 9297978747454954586128) (lf 9002983996548232970314) (lf 51129237020685)) (node (lf 99740291233317385788735498) (lf 131954818023468) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 17248952557) (lf 118753631862792) (lf 17248952557) (lf 17248952557)) (node (lf 3195211) (lf 7453331359479384997900) (lf 3195211) (lf 3195211))) (node (node (lf 56628540203047) (lf 5637505048) (lf 56628540203047) (lf 56628540203047)) (node (lf 51133264076883) (lf 9150422830154240180278) (lf 51133264076883) (lf 51133264076883)) (node (lf 1153058410315284696) (lf 1062942977796333610) (lf 1153058410315284696) (lf 1153058410315284696)) (node (lf 3228021) (lf 7969876226739257507860) (lf 3228021) (lf 3228021)))) (node (node (node (lf 24740957888517) (lf 1080971124630487086) (lf 1098971775352242218) (lf 24740957888517)) (node (lf 93696104730989123407855638) (lf 109961632120860) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 139103053766861) (lf 9150512907644345892928) (lf 139103053766861) (lf 139103053766861)) (node (lf 8657969217) (lf 81367618715656) (lf 8657969217) (lf 8657969217))) (node (node (lf 10182981046451145187346) (lf 702640708586242064) (lf 8117459208518689669180) (lf 10182981046451145187346)) (node (lf 11806492703664705568800) (lf 8855401011470265925660) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 16040943819) (lf 1080977167783460942) (lf 16040943819) (lf 16040943819)) (node (lf 3375405) (lf 1098993765584617480) (lf 3375405) (lf 3375405))) (node (node (lf 103914654638221) (lf 927851484065415184) (lf 103914654638221) (lf 103914654638221)) (node (lf 121509793849541) (lf 136347495596076) (lf 121509793849541) (lf 121509793849541)) (node (lf 9224480056519836713138) (lf 882782499154460684) (lf 9224480056519836713138) (lf 9224480056519836713138)) (node (lf 3424597) (lf 972854492306014220) (lf 3424597) (lf 3424597))) (node (node (lf 102266259726474) (lf 1135002771930857496) (lf 102266259726474) (lf 102266259726474)) (node (lf 51132995510293) (lf 112162400534582) (lf 51132995510293) (lf 51132995510293)) (node (lf 16846315707) (lf 882808887433527356) (lf 16846315707) (lf 16846315707)) (node (lf 3473789) (lf 8707836061681529323540) (lf 3473789) (lf 3473789))))) (node (node (node (node (lf 1597587) (lf 107214866432024) (lf 129749620293670) (lf 1597587)) (node (lf 16040452267) (lf 927847081589604376) (lf 16040452267) (lf 16040452267)) (node (lf 1108004270019068054) (lf 864793388674187322) (lf 1108004270019068054) (lf 1108004270019068054)) (node (lf 139105067180253) (lf 972886377539240006) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 5301723143) (lf 927848738507571264) (lf 945859281344233528) (lf 5301723143)) (node (lf 103916399648923) (lf 8855256896282189807644) (lf 103916399648923) (lf 103916399648923)) (node (lf 876645) (lf 131955087179888) (lf 876645) (lf 876645)) (node (lf 3350935) (lf 909820588183601160) (lf 3350935) (lf 3350935))) (node (node (lf 18143619751945) (lf 918820095554453520) (lf 8117459212916736180292) (lf 18143619751945)) (node (lf 13691822274) (lf 112162400288812) (lf 13691822274) (lf 13691822274)) (node (lf 131957302051020) (lf 1135043453861691476) (lf 131957302051020) (lf 131957302051020)) (node (lf 3309881) (lf 801717702841647116) (lf 3309881) (lf 3309881))) (node (node (lf 86441664369572614215221262) (lf 9150548910053085855760) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 131405532717255) (lf 837765193840148526) (lf 131405532717255) (lf 131405532717255)) (node (lf 7986667575) (lf 990873288258060308) (lf 7986667575) (lf 7986667575)) (node (lf 3277149) (lf 765693307493105684) (lf 3277149) (lf 3277149)))) (node (node (node (lf 13355901063) (lf 878307490923020316) (lf 1098993765584617510) (lf 13355901063)) (node (lf 11289668611578869858322) (lf 117661435084824) (lf 11289668611578869858322) (lf 11289668611578869858322)) (node (lf 51133398278219) (lf 1080966172667183162) (lf 51133398278219) (lf 51133398278219)) (node (lf 9445872510601273245884) (lf 1098993765584724050) (lf 9445872510601273245884) (lf 9445872510601273245884))) (node (node (lf 1140957193) (lf 113263389466702) (lf 1098987168514752568) (lf 1140957193)) (node (lf 68723570860077) (lf 864776895999770652) (lf 68723570860077) (lf 68723570860077)) (node (lf 7315693637) (lf 1135024767264325718) (lf 7315693637) (lf 7315693637)) (node (lf 3277077) (lf 111055640920072) (lf 3277077) (lf 3277077))) (node (node (lf 10537361547) (lf 1116971880478507024) (lf 1098986069003403332) (lf 10537361547)) (node (lf 8486466157489704943750) (lf 927847081589604396) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 16040943791) (lf 4228169736) (lf 16040943791) (lf 16040943791)) (node (lf 3195205) (lf 846753699786588172) (lf 3195205) (lf 3195205))) (node (node (lf 2214797329) (lf 963856087935844376) (lf 2214797329) (lf 2214797329)) (node (lf 50033618231379) (lf 112161863663662) (lf 50033618231379) (lf 50033618231379)) (node (lf 66528306077785) (lf 129755190755366) (lf 66528306077785) (lf 66528306077785)) (node (lf 3244397) (lf 7231970434992514236436) (lf 3244397) (lf 3244397)))) (node (node (node (lf 10403029131) (lf 5637693484) (lf 7231970447087142141994) (lf 10403029131)) (node (lf 1466517) (lf 1080981565829988376) (lf 1466517) (lf 1466517)) (node (lf 1810525) (lf 1135017070146060352) (lf 1810525) (lf 1810525)) (node (lf 2056431) (lf 76969572139016) (lf 2056431) (lf 2056431))) (node (node (lf 12013723795) (lf 131948912214083) (lf 1062970465587003448) (lf 12013723795)) (node (lf 516155) (lf 1135019266753396764) (lf 516155) (lf 516155)) (node (lf 1621361843598311524) (lf 981902380201885782) (lf 1621361843598311524) (lf 1621361843598311524)) (node (lf 3440927) (lf 945863679390810120) (lf 3440927) (lf 3440927))) (node (node (lf 85837127537679366701088780) (lf 837748701165731856) (lf 9003002015344788996178) (lf 85837127537679366701088780)) (node (lf 129207314784459) (lf 13690896428) (lf 129207314784459) (lf 129207314784459)) (node (lf 7852679219) (lf 129755190755336) (lf 7852679219) (lf 7852679219)) (node (lf 3490127) (lf 8707709956493916209164) (lf 3490127) (lf 3490127))) (node (node (lf 10847144912192639614982) (lf 136347495268376) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 51132995625029) (lf 864791189650931766) (lf 51132995625029) (lf 51132995625029)) (node (lf 2056315) (lf 1062954527366152242) (lf 2056315) (lf 2056315)) (node (lf 3375481) (lf 9002893894868871446548) (lf 3375481) (lf 3375481)))) (node (node (node (lf 9887652997286160605194) (lf 109964250497078) (lf 1098976173398360114) (lf 9887652997286160605194)) (node (lf 135252682399922) (lf 963856087935975452) (lf 135252682399922) (lf 135252682399922)) (node (lf 14832738461) (lf 1080969471202066496) (lf 14832738461) (lf 14832738461)) (node (lf 17249050817) (lf 990873288056143880) (lf 17249050817) (lf 17249050817))) (node (node (lf 10537312403) (lf 837748699420622864) (lf 8117477222917199183932) (lf 10537312403)) (node (lf 565315) (lf 9150666010240467468316) (lf 565315) (lf 565315)) (node (lf 15772246187) (lf 9150548944137946316878) (lf 15772246187) (lf 15772246187)) (node (lf 3506477) (lf 1098999263142838280) (lf 3506477) (lf 3506477))) (node (node (lf 121508719730829) (lf 1117002668415320080) (lf 121508719730829) (lf 121508719730829)) (node (lf 121509793849485) (lf 1135024762163740716) (lf 121509793849485) (lf 121509793849485)) (node (lf 68727329415253) (lf 945832893937762316) (lf 68727329415253) (lf 68727329415253)) (node (lf 3424599) (lf 9003001976861882023948) (lf 3424599) (lf 3424599))) (node (node (lf 1053944579064422538) (lf 927841584031383576) (lf 1053944579064422538) (lf 1053944579064422538)) (node (lf 102762974726248130400632852) (lf 8043708257722201391158) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 9298289549712696230074) (lf 1062954528037240892) (lf 9298289549712696230074) (lf 9298289549712696230074)) (node (lf 3383707) (lf 1062930883168501780) (lf 3383707) (lf 3383707)))))) (node (node (node (node (node (lf 155653) (lf 878287698908119056) (lf 909820588183601190) (lf 155653)) (node (lf 1351112876580225036) (lf 1116992771199516696) (lf 1351112876580225036) (lf 1351112876580225036)) (node (lf 103367511432038939215052822) (lf 1116992771199762486) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 68727329366077) (lf 945863686705791044) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 112710479093899) (lf 981891933365026870) (lf 9002893911361545863218) (lf 112710479093899)) (node (lf 66524279136281) (lf 6862972507520915324956) (lf 66524279136281) (lf 66524279136281)) (node (lf 778327) (lf 9150548936441364922432) (lf 778327) (lf 778327)) (node (lf 17248952513) (lf 97859890626568) (lf 17248952513) (lf 17248952513))) (node (node (lf 5838675991) (lf 79170474541072) (lf 945859282820808764) (lf 5838675991)) (node (lf 1630403) (lf 109962840096812) (lf 1630403) (lf 1630403)) (node (lf 68727060930605) (lf 9150666037728258162766) (lf 68727060930605) (lf 68727060930605)) (node (lf 3522863) (lf 6567707499954620760076) (lf 3522863) (lf 3522863))) (node (node (lf 8117414155484147122316) (lf 1080976070419546128) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 130306960629901) (lf 1135039055815114796) (lf 130306960629901) (lf 130306960629901)) (node (lf 13724936103172250566740) (lf 1098955282677751820) (lf 13724936103172250566740) (lf 13724936103172250566740)) (node (lf 3211609) (lf 846758097832951828) (lf 3211609) (lf 3211609)))) (node (node (node (lf 1409392645) (lf 13086916632) (lf 972880879511109670) (lf 1409392645)) (node (lf 1974447) (lf 1135012667535654936) (lf 1974447) (lf 1974447)) (node (lf 48934106603545) (lf 927851486883987514) (lf 48934106603545) (lf 48934106603545)) (node (lf 141304224653533) (lf 990902975072010314) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 13892722831) (lf 1116999922857476160) (lf 1098981670956531768) (lf 13892722831)) (node (lf 138001260109979) (lf 918836589034422300) (lf 138001260109979) (lf 138001260109979)) (node (lf 1925351) (lf 981897981886939214) (lf 1925351) (lf 1925351)) (node (lf 3260681) (lf 891810587452260360) (lf 3260681) (lf 3260681))) (node (node (lf 48932092846089) (lf 9150287701274697891856) (lf 7969939303522319876164) (lf 48932092846089)) (node (lf 12027736550504384708614) (lf 1135007169977434156) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 7584211047) (lf 9298239994716249522262) (lf 7584211047) (lf 7584211047)) (node (lf 3473723) (lf 76972793577484) (lf 3473723) (lf 3473723))) (node (node (lf 1269911) (lf 9150666003643397701648) (lf 1269911) (lf 1269911)) (node (lf 113813011087502) (lf 918839888777314350) (lf 113813011087502) (lf 113813011087502)) (node (lf 16577880279) (lf 1098983322371915796) (lf 16577880279) (lf 16577880279)) (node (lf 3195235) (lf 9002812830075578630164) (lf 3195235) (lf 3195235)))) (node (node (node (lf 1188959098322862084) (lf 927848736091652124) (lf 7453286339975785627690) (lf 1188959098322862084)) (node (lf 12282388627) (lf 113255335444504) (lf 12282388627) (lf 12282388627)) (node (lf 138003542139091) (lf 9150566947541339553850) (lf 138003542139091) (lf 138003542139091)) (node (lf 1007735) (lf 120953259155548) (lf 1007735) (lf 1007735))) (node (node (lf 87970662170764) (lf 136353133650040) (lf 1098989367538040888) (lf 87970662170764)) (node (lf 68723570745373) (lf 927851484870721564) (lf 68723570745373) (lf 68723570745373)) (node (lf 7047274535) (lf 1135039060915486832) (lf 7047274535) (lf 7047274535)) (node (lf 3424537) (lf 129749620293640) (lf 3424537) (lf 3424537))) (node (node (lf 12550627467) (lf 9150368766067990708240) (lf 972886378143219782) (lf 12550627467)) (node (lf 14497161414) (lf 1116998268757737516) (lf 14497161414) (lf 14497161414)) (node (lf 1974385) (lf 105015977410568) (lf 1974385) (lf 1974385)) (node (lf 3162439) (lf 972854491232010252) (lf 3162439) (lf 3162439))) (node (node (lf 1319069) (lf 95660598984728) (lf 1319069) (lf 1319069)) (node (lf 120410953375891) (lf 1116988373153251374) (lf 120410953375891) (lf 120410953375891)) (node (lf 113643749955258445950943288) (lf 860290894329774122) (lf 113643749955258445950943288) (lf 113643749955258445950943288)) (node (lf 3285391) (lf 8117414150532183326740) (lf 3285391) (lf 3285391)))) (node (node (node (lf 11476885643) (lf 878307492130979886) (lf 7969876238833885413418) (lf 11476885643)) (node (lf 2007189) (lf 1117024657037197336) (lf 2007189) (lf 2007189)) (node (lf 1567320846287716436) (lf 1080976073640771648) (lf 1567320846287716436) (lf 1567320846287716436)) (node (lf 1153058960071049406) (lf 972854491231649800) (lf 1153058960071049406) (lf 1153058960071049406))) (node (node (lf 7748434236364146507923) (lf 1117010368419266646) (lf 7305793462074738245692) (lf 7748434236364146507923)) (node (lf 1564855) (lf 9150512887853136592924) (lf 1564855) (lf 1564855)) (node (lf 7315742795) (lf 1117012568046501978) (lf 7315742795) (lf 7315742795)) (node (lf 3211559) (lf 108858631045128) (lf 3211559) (lf 3211559))) (node (node (lf 86322065875085) (lf 864770298930003984) (lf 9003074076237361938520) (lf 86322065875085)) (node (lf 129206509461643) (lf 113255335444524) (lf 129206509461643) (lf 129206509461643)) (node (lf 16443662547) (lf 666609717040283660) (lf 16443662547) (lf 16443662547)) (node (lf 3293521) (lf 891789699013197836) (lf 3293521) (lf 3293521))) (node (node (lf 58827026554891) (lf 109962840096792) (lf 58827026554891) (lf 58827026554891)) (node (lf 64327135158293) (lf 112163609296950) (lf 64327135158293) (lf 64327135158293)) (node (lf 8255266875) (lf 107764957872184) (lf 8255266875) (lf 8255266875)) (node (lf 3539321) (lf 7748542319452104507412) (lf 3539321) (lf 3539321))))) (node (node (node (node (lf 155659) (lf 79170474631184) (lf 103358120001574) (lf 155659)) (node (lf 1433647) (lf 112162668757016) (lf 1433647) (lf 1433647)) (node (lf 135804250415303) (lf 9298140897932261146678) (lf 135804250415303) (lf 135804250415303)) (node (lf 114852675792889672658419772) (lf 107764958167108) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 112160656171146) (lf 112163273785402) (lf 9003001997752602951730) (lf 112160656171146)) (node (lf 1531963) (lf 7895990175650529263644) (lf 1531963) (lf 1531963)) (node (lf 17248755873) (lf 9150666030031676768320) (lf 17248755873) (lf 17248755873)) (node (lf 3195139) (lf 118753161691144) (lf 3195139) (lf 3195139))) (node (node (lf 12282159239) (lf 1116971880478343184) (lf 9002983988851651575868) (lf 12282159239)) (node (lf 1459221260487139394) (lf 981880382318559276) (lf 1459221260487139394) (lf 1459221260487139394)) (node (lf 13429788191944845590572) (lf 1080981565829988436) (lf 13429788191944845590572) (lf 13429788191944845590572)) (node (lf 3309875) (lf 7748299120674179547148) (lf 3309875) (lf 3309875))) (node (node (lf 778273) (lf 7896134284241535614992) (lf 778273) (lf 778273)) (node (lf 1062970472097464460) (lf 918834391219093550) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 16980582645) (lf 860290892853379092) (lf 16980582645) (lf 16980582645)) (node (lf 3359067) (lf 81370840088596) (lf 3359067) (lf 3359067)))) (node (node (node (lf 1006706695) (lf 131948912074776) (lf 1098981670956531750) (lf 1006706695)) (node (lf 1974465) (lf 117661166649368) (lf 1974465) (lf 1974465)) (node (lf 1549304248486494232) (lf 1117002671233892410) (lf 1549304248486494232) (lf 1549304248486494232)) (node (lf 139104664395965) (lf 990907373118521426) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 13892706439) (lf 113263121031246) (lf 107759119401016) (lf 13892706439)) (node (lf 9224227824150619963546) (lf 8043618171436002656284) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 1925315) (lf 117661166649428) (lf 1925315) (lf 1925315)) (node (lf 3244301) (lf 990889780730806280) (lf 3244301) (lf 3244301))) (node (node (lf 1269787) (lf 864770297587662864) (lf 9002956971651933814852) (lf 1269787)) (node (lf 127008023060679) (lf 927843783054671916) (lf 127008023060679) (lf 127008023060679)) (node (lf 7449731119) (lf 9298276037806919712880) (lf 7449731119) (lf 7449731119)) (node (lf 3408193) (lf 765688906225369100) (lf 3408193) (lf 3408193))) (node (node (lf 1564823) (lf 783712100156669976) (lf 1564823) (lf 1564823)) (node (lf 7583948817) (lf 112163609231406) (lf 7583948817) (lf 7583948817)) (node (lf 16577650871) (lf 12818251814) (lf 16577650871) (lf 16577650871)) (node (lf 3211625) (lf 909808493555810324) (lf 3211625) (lf 3211625)))) (node (node (node (lf 1138699) (lf 1080971123422527516) (lf 882798990016839722) (lf 1138699)) (node (lf 102816619585683) (lf 1117005965339246616) (lf 102816619585683) (lf 102816619585683)) (node (lf 138003407855819) (lf 112163609378880) (lf 138003407855819) (lf 138003407855819)) (node (lf 974943) (lf 134153237332072) (lf 974943) (lf 974943))) (node (node (lf 3422724115) (lf 981897981551394894) (lf 1062964968028782648) (lf 3422724115)) (node (lf 12685107357) (lf 1117002669220626460) (lf 12685107357) (lf 12685107357)) (node (lf 16577781959) (lf 1117005970976735310) (lf 16577781959) (lf 16577781959)) (node (lf 3391773) (lf 909830483788398600) (lf 3391773) (lf 3391773))) (node (node (lf 1286173) (lf 819734302656217104) (lf 8117513259410799607882) (lf 1286173)) (node (lf 12175256455500754599946) (lf 13422460972) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 7584194665) (lf 111057050353672) (lf 7584194665) (lf 7584194665)) (node (lf 3293511) (lf 1098955282677432332) (lf 3293511) (lf 3293511))) (node (node (lf 319523) (lf 13422133272) (lf 319523) (lf 319523)) (node (lf 1089988771729391762) (lf 7084387493895012302902) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 141303956283609) (lf 972870984376451114) (lf 141303956283609) (lf 141303956283609)) (node (lf 3482023) (lf 7305793440084505690132) (lf 3482023) (lf 3482023)))) (node (node (node (lf 1155085) (lf 95663149137955) (lf 9002920928561263624234) (lf 1155085)) (node (lf 31339772796951) (lf 819740897712635932) (lf 31339772796951) (lf 31339772796951)) (node (lf 14832853197) (lf 7896134310629814681664) (lf 14832853197) (lf 14832853197)) (node (lf 8658067521) (lf 1098955282677071880) (lf 8658067521) (lf 8658067521))) (node (node (lf 46731190542357) (lf 1117024662070427760) (lf 882808888037507132) (lf 46731190542357)) (node (lf 11806492703664705601592) (lf 1116978477548601372) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 16846266603) (lf 1135043459230433400) (lf 16846266603) (lf 16846266603)) (node (lf 3162411) (lf 1098989367538040840) (lf 3162411) (lf 3162411))) (node (node (lf 121508719730843) (lf 9150449830861283524624) (lf 121508719730843) (lf 121508719730843)) (node (lf 8634004080183119200394) (lf 117653516222508) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 16846315731) (lf 105012756152332) (lf 16846315731) (lf 16846315731)) (node (lf 3227987) (lf 7969939272735994298380) (lf 3227987) (lf 3227987))) (node (node (lf 129205167055019) (lf 981880382318559256) (lf 129205167055019) (lf 129205167055019)) (node (lf 48933972254741) (lf 1080973873946427446) (lf 48933972254741) (lf 48933972254741)) (node (lf 16980599003) (lf 134153237332024) (lf 16980599003) (lf 16980599003)) (node (lf 3391869) (lf 945837292588253204) (lf 3391869) (lf 3391869))))) (node (node (node (node (lf 1597575) (lf 1135014318145765392) (lf 118753161838630) (lf 1597575)) (node (lf 11142328850567594852366) (lf 1135009369000722456) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 135804116066455) (lf 900825491073138746) (lf 135804116066455) (lf 135804116066455)) (node (lf 114852675792886373586534460) (lf 1098986069003329604) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 5301739535) (lf 1135014320964337722) (lf 882808885621522488) (lf 5301739535)) (node (lf 94905178124558541550665754) (lf 7084369465202851627036) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 17181671584) (lf 13691846740) (lf 17181671584) (lf 17181671584)) (node (lf 3285391) (lf 93462246801416) (lf 3285391) (lf 3285391))) (node (node (lf 13745439023113) (lf 6862891436130552741904) (lf 1098981670956892220) (lf 13745439023113)) (node (lf 11953940565910645915652) (lf 837769590141796396) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 139104127639757) (lf 1135026961187029076) (lf 139104127639757) (lf 139104127639757)) (node (lf 3506487) (lf 8707529812508821061644) (lf 3506487) (lf 3506487))) (node (node (lf 778267) (lf 1116971880478834704) (lf 778267) (lf 778267)) (node (lf 7449731147) (lf 7084387489496965791790) (lf 7449731147) (lf 7449731147)) (node (lf 8121147447) (lf 909808494965243924) (lf 8121147447) (lf 8121147447)) (node (lf 3539291) (lf 6936741465019331723284) (lf 3539291) (lf 3539291)))) (node (node (node (lf 4765048839) (lf 85766403620892) (lf 972886377069330470) (lf 4765048839)) (node (lf 1466419) (lf 138551887888408) (lf 1466419) (lf 1466419)) (node (lf 16711885001) (lf 1117004870257147962) (lf 16711885001) (lf 16711885001)) (node (lf 9445872513900345000124) (lf 1062964968028889170) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 9346855575561) (lf 131954818703472) (lf 972886377069330488) (lf 9346855575561)) (node (lf 35738222026781) (lf 900825489059872796) (lf 35738222026781) (lf 35738222026781)) (node (lf 7852597349) (lf 138551887888468) (lf 7852597349) (lf 7852597349)) (node (lf 3490065) (lf 103358120001544) (lf 3490065) (lf 3490065))) (node (node (lf 6107144219) (lf 963849490866208784) (lf 990899677141106756) (lf 6107144219)) (node (lf 7896134315035445444742) (lf 1135009369000722476) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 16175194319) (lf 105012755791880) (lf 16175194319) (lf 16175194319)) (node (lf 3522881) (lf 801717706465624076) (lf 3522881) (lf 3522881))) (node (node (lf 2214830105) (lf 109961631989784) (lf 2214830105) (lf 2214830105)) (node (lf 184725470298128) (lf 1080973873409556526) (lf 184725470298128) (lf 184725470298128)) (node (lf 66528440393785) (lf 108864469516326) (lf 66528440393785) (lf 66528440393785)) (node (lf 3342697) (lf 81370840236052) (lf 3342697) (lf 3342697)))) (node (node (node (lf 2885902347) (lf 107215269134380) (lf 93465468141610) (lf 2885902347)) (node (lf 1548467) (lf 136347495596056) (lf 1548467) (lf 1548467)) (node (lf 1126020867820241050) (lf 981894682815184960) (lf 1126020867820241050) (lf 1126020867820241050)) (node (lf 2105583) (lf 76968364179464) (lf 2105583) (lf 2105583))) (node (node (lf 10403094675) (lf 117660831105108) (lf 1062968266563715128) (lf 10403094675)) (node (lf 16980091037) (lf 963882480913006620) (lf 16980091037) (lf 16980091037)) (node (lf 13282196226605860044900) (lf 131955086458964) (lf 13282196226605860044900) (lf 13282196226605860044900)) (node (lf 3522845) (lf 103361072824328) (lf 3522845) (lf 3522845))) (node (node (lf 51131384569877) (lf 7084387473004291375120) (lf 9003002010946742485066) (lf 51131384569877)) (node (lf 120410416455883) (lf 136352864600108) (lf 120410416455883) (lf 120410416455883)) (node (lf 140753663541484) (lf 120952655151112) (lf 140753663541484) (lf 140753663541484)) (node (lf 3244363) (lf 7748479264659274694668) (lf 3244363) (lf 3244363))) (node (node (lf 56628540137479) (lf 117653515894808) (lf 56628540137479) (lf 56628540137479)) (node (lf 48933972369477) (lf 900825490804703286) (lf 48933972369477) (lf 48933972369477)) (node (lf 136905708437720) (lf 105015306289202) (lf 136905708437720) (lf 136905708437720)) (node (lf 3277173) (lf 8117450179329202356244) (lf 3277173) (lf 3277173)))) (node (node (node (lf 80999653353768227677749252) (lf 1135014320159031342) (lf 972875381952938034) (lf 80999653353768227677749252)) (node (lf 93696104730989123407757334) (lf 112160655376412) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 121510733389981) (lf 9298086860234290741312) (lf 121510733389981) (lf 121510733389981)) (node (lf 17249050873) (lf 846758097832804360) (lf 17249050873) (lf 17249050873))) (node (node (lf 10182981044251920580612) (lf 79167790186512) (lf 891816087292264508) (lf 10182981044251920580612)) (node (lf 12953559201) (lf 9150548916650155622428) (lf 12953559201) (lf 12953559201)) (node (lf 16040943787) (lf 1135020364117213262) (lf 16040943787) (lf 16040943787)) (node (lf 3391789) (lf 118754235842568) (lf 3391789) (lf 3391789))) (node (node (lf 121506840682637) (lf 109960827142160) (lf 121506840682637) (lf 121506840682637)) (node (lf 130305886871749) (lf 138546787287084) (lf 130305886871749) (lf 130305886871749)) (node (lf 2007157) (lf 891789698409218060) (lf 2007157) (lf 2007157)) (node (lf 3539285) (lf 8707836057283482812428) (lf 3539285) (lf 3539285))) (node (node (lf 128655344124075) (lf 837769590141796376) (lf 128655344124075) (lf 128655344124075)) (node (lf 64327672045589) (lf 1080976072969682998) (lf 64327672045589) (lf 64327672045589)) (node (lf 16846250203) (lf 891816086688284732) (lf 16846250203) (lf 16846250203)) (node (lf 3506557) (lf 9002983966861419020308) (lf 3506557) (lf 3506557))))) (node (node (node (node (lf 106662426919046) (lf 107215269134360) (lf 134148203675686) (lf 106662426919046)) (node (lf 16040452239) (lf 105558753935384) (lf 16040452239) (lf 16040452239)) (node (lf 1108004270018969750) (lf 8855301948771138011194) (lf 1108004270018969750) (lf 1108004270018969750)) (node (lf 139105067180221) (lf 990900776048754758) (lf 139105067180221) (lf 139105067180221))) (node (node (lf 5301985295) (lf 107215269298240) (lf 972880879511109688) (lf 5301985295)) (node (lf 103916399583387) (lf 9150404801462079504412) (lf 103916399583387) (lf 103916399583387)) (node (lf 876647) (lf 136353133691000) (lf 876647) (lf 876647)) (node (lf 3522823) (lf 1062942977795899400) (lf 3522823) (lf 3522823))) (node (node (lf 31338296188949) (lf 702640712344371216) (lf 9002902928456405270596) (lf 31338296188949)) (node (lf 1630279) (lf 963870381587218476) (lf 1630279) (lf 1630279)) (node (lf 138554371817676) (lf 8855419057754612645974) (lf 138554371817676) (lf 138554371817676)) (node (lf 3326265) (lf 76969572352012) (lf 3326265) (lf 3326265))) (node (node (lf 1319067) (lf 9298122862643030704144) (lf 1319067) (lf 1319067)) (node (lf 113813078204559) (lf 8043618181331607306286) (lf 113813078204559) (lf 113813078204559)) (node (lf 16712130803) (lf 105013293416468) (lf 16712130803) (lf 16712130803)) (node (lf 3293533) (lf 9002776801278559600660) (lf 3293533) (lf 3293533)))) (node (node (node (lf 108861718642823) (lf 109964250284060) (lf 118754235842598) (lf 108861718642823)) (node (lf 11289920815357227327522) (lf 119860458373144) (lf 11289920815357227327522) (lf 11289920815357227327522)) (node (lf 67626072694811) (lf 1135009369000935482) (lf 67626072694811) (lf 67626072694811)) (node (lf 1056891) (lf 990910671653404760) (lf 1056891) (lf 1056891))) (node (node (lf 2214731785) (lf 13691805780) (lf 972888576092618808) (lf 2214731785)) (node (lf 68723570860061) (lf 8855301932278463594524) (lf 68723570860061) (lf 68723570860061)) (node (lf 7852564549) (lf 1080983770759037018) (lf 7852564549) (lf 7852564549)) (node (lf 3293461) (lf 115454224302088) (lf 3293461) (lf 3293461))) (node (node (lf 12550643867) (lf 1134986279256424464) (lf 9003074065242245660740) (lf 12550643867)) (node (lf 119310502125765) (lf 105558753935404) (lf 119310502125765) (lf 119310502125765)) (node (lf 16040911055) (lf 12818104328) (lf 16040911055) (lf 16040911055)) (node (lf 3227973) (lf 882782497342423052) (lf 3227973) (lf 3227973))) (node (node (lf 4362346521) (lf 981870486713761816) (lf 4362346521) (lf 4362346521)) (node (lf 47834460741651) (lf 927837186387722286) (lf 47834460741651) (lf 47834460741651)) (node (lf 66528306077753) (lf 129749620613158) (lf 66528306077753) (lf 66528306077753)) (node (lf 3260781) (lf 7305757411287486660628) (lf 3260781) (lf 3260781)))) (node (node (node (lf 11476770955) (lf 13086916652) (lf 7748479281151949111338) (lf 11476770955)) (node (lf 2007219) (lf 1117010363385823256) (lf 2007219) (lf 2007219)) (node (lf 68725718605909) (lf 927853686309896256) (lf 68725718605909) (lf 68725718605909)) (node (lf 2056383) (lf 846753699786227720) (lf 2056383) (lf 2056383))) (node (node (lf 14161207443) (lf 131954482479188) (lf 1098999263142838328) (lf 14161207443)) (node (lf 516151) (lf 927827290783072284) (lf 516151) (lf 516151)) (node (lf 1621361844068098150) (lf 1080981572004216918) (lf 1621361844068098150) (lf 1621361844068098150)) (node (lf 3473695) (lf 990899676335603720) (lf 3473695) (lf 3473695))) (node (node (lf 85837127663781805736280084) (lf 9150422809263519252496) (lf 1098993765584797778) (lf 85837127663781805736280084)) (node (lf 120410282221707) (lf 117661435084844) (lf 120410282221707) (lf 120410282221707)) (node (lf 7986896947) (lf 129749620613128) (lf 7986896947) (lf 7986896947)) (node (lf 3178833) (lf 9002857861673805905932) (lf 3178833) (lf 3178833))) (node (node (lf 1400875) (lf 138546786959384) (lf 1400875) (lf 1400875)) (node (lf 64327672045651) (lf 8043645207327418089526) (lf 64327672045651) (lf 64327672045651)) (node (lf 8389615731) (lf 1098976173398417458) (lf 8389615731) (lf 8389615731)) (node (lf 3408249) (lf 7748524305053594992660) (lf 3408249) (lf 3408249)))) (node (node (node (lf 9887652997285959254020) (lf 112163273752630) (lf 846774593460338738) (lf 9887652997285959254020)) (node (lf 1107989974220161174) (lf 981870486713892892) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 16980353181) (lf 1116998268757901376) (lf 16980353181) (lf 16980353181)) (node (lf 17249018097) (lf 81370839941128) (lf 17249018097) (lf 17249018097))) (node (node (lf 10470203538) (lf 864770297587499024) (lf 909830485801779260) (lf 10470203538)) (node (lf 581699) (lf 9298239962830412316700) (lf 581699) (lf 581699)) (node (lf 9224444023324234301610) (lf 9298122896727891165262) (lf 9224444023324234301610) (lf 9224444023324234301610)) (node (lf 3359023) (lf 129749620686856) (lf 3359023) (lf 3359023))) (node (node (lf 6936696433977169445004) (lf 1135017066924834832) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 130305886871693) (lf 1080983764853276716) (lf 130305886871693) (lf 130305886871693)) (node (lf 68727597867093) (lf 972854491702034444) (lf 68727597867093) (lf 68727597867093)) (node (lf 3473751) (lf 1062926485121990668) (lf 3473751) (lf 3473751))) (node (node (lf 33538124898317) (lf 100061195714584) (lf 33538124898317) (lf 33538124898317)) (node (lf 1761367) (lf 9150512902146787754038) (lf 1761367) (lf 1761367)) (node (lf 2072701) (lf 1098983325056270396) (lf 2072701) (lf 2072701)) (node (lf 3408255) (lf 1098959680724336660) (lf 3408255) (lf 3408255)))))) (node (node (node (node (node (lf 286725) (lf 878307490117713936) (lf 97860293378086) (lf 286725)) (node (lf 1351139265865949226) (lf 1135007169977434136) (lf 1351139265865949226) (lf 1351139265865949226)) (node (lf 119311441748167) (lf 1135007169977679926) (lf 119311441748167) (lf 119311441748167)) (node (lf 68727329235005) (lf 945863680263340100) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 112710479126669) (lf 1135014320695902262) (lf 9002902918560800620594) (lf 112710479126669)) (node (lf 66524816023577) (lf 900815593455075356) (lf 66524816023577) (lf 66524816023577)) (node (lf 778319) (lf 8855419045659984740416) (lf 778319) (lf 778319)) (node (lf 2105537) (lf 3758407688) (lf 2105537) (lf 2105537))) (node (node (lf 5838921751) (lf 963849490866044944) (lf 9002956967253887303740) (lf 5838921751)) (node (lf 1663171) (lf 112161863352364) (lf 1663171) (lf 1663171)) (node (lf 13429788193594314408036) (lf 9298239990318203011150) (lf 13429788193594314408036) (lf 13429788193594314408036)) (node (lf 3162419) (lf 666609714423037964) (lf 3162419) (lf 3162419))) (node (node (lf 8117414157133615890572) (lf 1117004867438575632) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 1062970472097464516) (lf 1135043453861691436) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 139104933028083) (lf 105013292875796) (lf 139104933028083) (lf 139104933028083)) (node (lf 3227993) (lf 882786895388786708) (lf 3227993) (lf 3227993)))) (node (node (node (lf 4630618117) (lf 117660831105048) (lf 990895278289027110) (lf 4630618117)) (node (lf 12953444497) (lf 13691846680) (lf 12953444497) (lf 12953444497)) (node (lf 66526426882073) (lf 109963645714490) (lf 66526426882073) (lf 66526426882073)) (node (lf 141304224653501) (lf 1062960569982378058) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 11745222795) (lf 1135014321366990912) (lf 945863679390810168) (lf 11745222795)) (node (lf 7010609527555859234970) (lf 7600896313666168111132) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 1990887) (lf 1080977173689270350) (lf 1990887) (lf 1990887)) (node (lf 3293449) (lf 909824986230177800) (lf 3293449) (lf 3293449))) (node (node (lf 84628054144109948558278664) (lf 9297861653864642740240) (lf 8117513256112264724548) (lf 84628054144109948558278664)) (node (lf 118211393167559) (lf 864793387331960876) (lf 118211393167559) (lf 118211393167559)) (node (lf 7584211023) (lf 9298276023513268551766) (lf 7584211023) (lf 7584211023)) (node (lf 3506491) (lf 1062926485121449996) (lf 3506491) (lf 3506491))) (node (node (lf 1269903) (lf 9298239956233342550032) (lf 1269903) (lf 1269903)) (node (lf 130855776895118) (lf 864786791604420654) (lf 130855776895118) (lf 130855776895118)) (node (lf 16577880247) (lf 1098959680724262932) (lf 16577880247) (lf 16577880247)) (node (lf 3309923) (lf 846758097833099284) (lf 3309923) (lf 3309923)))) (node (node (node (lf 1188963496369373188) (lf 107212853379100) (lf 801734199140040746) (lf 1188963496369373188)) (node (lf 16308953267) (lf 963883575726948376) (lf 16308953267) (lf 16308953267)) (node (lf 121510733439131) (lf 9150666026733141884986) (lf 121510733439131) (lf 121510733439131)) (node (lf 1007727) (lf 1062970465587028060) (lf 1007727) (lf 1007727))) (node (node (lf 1204243) (lf 138552156905596) (lf 972892974139195448) (lf 1204243)) (node (lf 12953559227) (lf 109961632448540) (lf 12953559227) (lf 12953559227)) (node (lf 7986798631) (lf 1135043458961997944) (lf 7986798631) (lf 7986798631)) (node (lf 3490073) (lf 134148203675656) (lf 3490073) (lf 3490073))) (node (node (lf 14698111115) (lf 9297942718657935556624) (lf 8707836089169320017990) (lf 14698111115)) (node (lf 14497161412) (lf 1135012667535654956) (lf 14497161412) (lf 14497161412)) (node (lf 62129856946281) (lf 107764957872136) (lf 62129856946281) (lf 62129856946281)) (node (lf 3211591) (lf 990868890009927692) (lf 3211591) (lf 3211591))) (node (node (lf 12953329809) (lf 100059182366744) (lf 12953329809) (lf 12953329809)) (node (lf 133605092909203) (lf 1135002771931168814) (lf 133605092909203) (lf 133605092909203)) (node (lf 113643749955258445950812216) (lf 882810541734133802) (lf 113643749955258445950812216) (lf 113643749955258445950812216)) (node (lf 3375473) (lf 846758100785922068) (lf 3375473) (lf 3375473)))) (node (node (node (lf 13624369291) (lf 109964250431534) (lf 882798992432857130) (lf 13624369291)) (node (lf 134153036513428) (lf 1135039055815114776) (lf 134153036513428) (lf 134153036513428)) (node (lf 1567303803656110108) (lf 1117004870659801152) (lf 1567303803656110108) (lf 1567303803656110108)) (node (lf 2105473) (lf 990868890009567240) (lf 2105473) (lf 2105473))) (node (node (lf 1220629) (lf 1135024766928781398) (lf 7453367414664683094076) (lf 1220629)) (node (lf 1564847) (lf 963856087936303132) (lf 1564847) (lf 1564847)) (node (lf 7315742763) (lf 1135026966556016730) (lf 7315742763) (lf 7315742763)) (node (lf 3260711) (lf 1062958370958917640) (lf 3260711) (lf 3260711))) (node (node (lf 121506572230805) (lf 7896071233846752313360) (lf 1098999263142936668) (lf 121506572230805)) (node (lf 129207314768011) (lf 963883575726948396) (lf 129207314768011) (lf 129207314768011)) (node (lf 16443662515) (lf 105012756004876) (lf 16443662515) (lf 16443662515)) (node (lf 3342673) (lf 9002902897670079692812) (lf 3342673) (lf 3342673))) (node (node (lf 90068884532267570048622626) (lf 112161863352344) (lf 90068884532267570048622626) (lf 90068884532267570048622626)) (node (lf 64327672078421) (lf 927851486615552054) (lf 64327672078421) (lf 64327672078421)) (node (lf 8255135803) (lf 115461539381304) (lf 8255135803) (lf 8255135803)) (node (lf 3187075) (lf 9002920916466635718676) (lf 3187075) (lf 3187075))))) (node (node (node (node (lf 77978150488493595035746308) (lf 107212048072720) (lf 107756703383590) (lf 77978150488493595035746308)) (node (lf 25841409253391) (lf 981886979388424216) (lf 25841409253391) (lf 25841409253391)) (node (lf 119311441649815) (lf 9150666024534118629430) (lf 119311441649815) (lf 119311441649815)) (node (lf 114852675792889672658288700) (lf 107759119622212) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 112160656195725) (lf 927848738104918074) (lf 1062947375842918450) (lf 112160656195725)) (node (lf 33539064487979) (lf 8855220867485170778140) (lf 33539064487979) (lf 33539064487979)) (node (lf 17181671640) (lf 9298239982621621616704) (lf 17181671640) (lf 17181671640)) (node (lf 3219847) (lf 6979633160) (lf 3219847) (lf 3219847))) (node (node (lf 14429642887) (lf 1134986279256260624) (lf 990895279094595644) (lf 14429642887)) (node (lf 1459212463387459588) (lf 1080959575597105196) (lf 1459212463387459588) (lf 1459212463387459588)) (node (lf 13429788193594314358828) (lf 1135024762163740756) (lf 13429788193594314358828) (lf 13429788193594314358828)) (node (lf 3326259) (lf 7969660049559096819724) (lf 3326259) (lf 3326259))) (node (node (lf 221207) (lf 963849490866536464) (lf 221207) (lf 221207)) (node (lf 1062970472097415308) (lf 819750795330633774) (lf 1062970472097415308) (lf 1062970472097415308)) (node (lf 138555110105330) (lf 882810540257738772) (lf 138555110105330) (lf 138555110105330)) (node (lf 3391835) (lf 1062930883167961108) (lf 3391835) (lf 3391835)))) (node (node (node (lf 1543577607) (lf 136352529055768) (lf 945863679390810150) (lf 1543577607)) (node (lf 1974417) (lf 119860189937688) (lf 1974417) (lf 1974417)) (node (lf 14564384969) (lf 1135017069743407162) (lf 14564384969) (lf 14564384969)) (node (lf 139104127525053) (lf 115461539561554) (lf 139104127525053) (lf 139104127525053))) (node (node (lf 13892968591) (lf 13423370324) (lf 1062957271447273528) (lf 13892968591)) (node (lf 9224227823600260169882) (lf 8855274910680699322396) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 1990851) (lf 119860189937748) (lf 1990851) (lf 1990851)) (node (lf 3260685) (lf 97863514603528) (lf 3260685) (lf 3260685))) (node (node (lf 1946378259) (lf 109960826814480) (lf 972885278631592004) (lf 1946378259)) (node (lf 118210990497927) (lf 102260219002924) (lf 118210990497927) (lf 118210990497927)) (node (lf 110620845065368920025317422) (lf 105013293342740) (lf 110620845065368920025317422) (lf 110620845065368920025317422)) (node (lf 3440961) (lf 765688909446594572) (lf 3440961) (lf 3440961))) (node (node (lf 1564815) (lf 819740897712504856) (lf 1564815) (lf 1564815)) (node (lf 22549495886) (lf 927851486078681134) (lf 22549495886) (lf 22549495886)) (node (lf 9150697582724241866934) (lf 105015977410598) (lf 9150697582724241866934) (lf 9150697582724241866934)) (node (lf 3228009) (lf 945837291111645204) (lf 3228009) (lf 3228009)))) (node (node (node (lf 2885787659) (lf 1116999920441557020) (lf 909820588183715882) (lf 2885787659)) (node (lf 133603213631667) (lf 1135020364117164056) (lf 133603213631667) (lf 133603213631667)) (node (lf 138003407855771) (lf 927851487286640704) (lf 138003407855771) (lf 138003407855771)) (node (lf 115457138689183988937637950) (lf 134148204068959) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 5570207763) (lf 1080977173353726030) (lf 1098993765584617528) (lf 5570207763)) (node (lf 16980091067) (lf 1135017067730141212) (lf 16980091067) (lf 16980091067)) (node (lf 135255904018630) (lf 1135020369486250062) (lf 135255904018630) (lf 135255904018630)) (node (lf 3440925) (lf 945859281344233480) (lf 3440925) (lf 3440925))) (node (node (lf 18143888187405) (lf 7896026197850478526480) (lf 9002956974950468698186) (lf 18143888187405)) (node (lf 12175328513094792527882) (lf 117661166649388) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 13577380161132323242088) (lf 115461539381256) (lf 13577380161132323242088) (lf 13577380161132323242088)) (node (lf 3342663) (lf 7231970430594467725324) (lf 3342663) (lf 3342663))) (node (node (lf 352291) (lf 13690568728) (lf 352291) (lf 352291)) (node (lf 1089990970752647314) (lf 900822192269770806) (lf 1089990970752647314) (lf 1089990970752647314)) (node (lf 1153058410315284696) (lf 990885382885965866) (lf 1153058410315284696) (lf 1153058410315284696)) (node (lf 3539313) (lf 7453367392674450538516) (lf 3539313) (lf 3539313)))) (node (node (node (lf 24740957888523) (lf 95663149309998) (lf 9002956957358282653738) (lf 24740957888523)) (node (lf 65424767508531) (lf 837755296490553372) (lf 65424767508531) (lf 65424767508531)) (node (lf 16980353243) (lf 8043708263219759530048) (lf 16980353243) (lf 16980353243)) (node (lf 8658034801) (lf 81366410756104) (lf 8658034801) (lf 8658034801))) (node (node (lf 46731190509573) (lf 1135039060579942512) (lf 8707746011679214305340) (lf 46731190509573)) (node (lf 96718788228421268288241696) (lf 1134992876326518812) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 15906726091) (lf 963883575726997582) (lf 15906726091) (lf 15906726091)) (node (lf 3195179) (lf 990907372917112840) (lf 3195179) (lf 3195179))) (node (node (lf 88521223348365) (lf 9298023783451228373008) (lf 88521223348365) (lf 88521223348365)) (node (lf 8634058123378647646346) (lf 119852807913516) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 16846315699) (lf 860290892316508172) (lf 16846315699) (lf 16846315699)) (node (lf 3277139) (lf 8117513225325939146764) (lf 3277139) (lf 3277139))) (node (node (lf 129204361715851) (lf 1080959575597105176) (lf 129204361715851) (lf 129204361715851)) (node (lf 64327403610133) (lf 1117002670965456950) (lf 64327403610133) (lf 64327403610133)) (node (lf 16980598971) (lf 134148203995192) (lf 16980598971) (lf 16980598971)) (node (lf 3416479) (lf 9002956945263654748180) (lf 3416479) (lf 3416479))))) (node (node (node (node (lf 1204363) (lf 107212852920344) (lf 120952453529638) (lf 1204363)) (node (lf 11142328850567594819598) (lf 109964048203800) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 1108004270019068102) (lf 918839889582620730) (lf 1108004270019068102) (lf 1108004270019068102)) (node (lf 139105067245805) (lf 909835982755938374) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 5301723147) (lf 109964250579008) (lf 891816085010481208) (lf 5301723147)) (node (lf 94905178124558541550600218) (lf 900819991501651996) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 17181638816) (lf 117661436018774) (lf 17181638816) (lf 17181638816)) (node (lf 3293443) (lf 846770192460890120) (lf 3293443) (lf 3293443))) (node (node (lf 31337759301653) (lf 7084252365015470014480) (lf 9003074060844199149628) (lf 31337759301653)) (node (lf 112163609419970) (lf 864791188308672556) (lf 112163609419970) (lf 112163609419970)) (node (lf 139104396091597) (lf 1117024657037197396) (lf 139104396091597) (lf 139104396091597)) (node (lf 3178809) (lf 9002677717688710758412) (lf 3178809) (lf 3178809))) (node (node (lf 778263) (lf 1134986279256752144) (lf 778263) (lf 778263)) (node (lf 5302214671) (lf 900822191732899886) (lf 5302214671) (lf 5302214671)) (node (lf 7986896951) (lf 945860935041040404) (lf 7986896951) (lf 7986896951)) (node (lf 3195229) (lf 7231889370199221420052) (lf 3195229) (lf 3195229)))) (node (node (node (lf 79187223900077411688054791) (lf 878297595318222876) (lf 1062958370958917670) (lf 79187223900077411688054791)) (node (lf 63225610002451) (lf 113263388508184) (lf 63225610002451) (lf 63225610002451)) (node (lf 136354006221000) (lf 1135019268766662714) (lf 136354006221000) (lf 136354006221000)) (node (lf 9445872513899808129212) (lf 1098993765584617535) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 1140973581) (lf 136352865214584) (lf 990900775847247928) (lf 1140973581)) (node (lf 68723839311931) (lf 918839887569354780) (lf 68723839311931) (lf 68723839311931)) (node (lf 7047258181) (lf 981902379933450326) (lf 7047258181) (lf 7047258181)) (node (lf 3178773) (lf 107756703383560) (lf 3178773) (lf 3178773))) (node (node (lf 6107389979) (lf 981863889644126224) (lf 9003002007648207601732) (lf 6107389979)) (node (lf 8486430125394151096454) (lf 109964048203820) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 16175194287) (lf 76972189384712) (lf 16175194287) (lf 16175194287)) (node (lf 3547567) (lf 8707664920497642422284) (lf 3547567) (lf 3547567))) (node (node (lf 2214830097) (lf 112160655245336) (lf 2214830097) (lf 2214830097)) (node (lf 22549495824) (lf 1117002670428586030) (lf 22549495824) (lf 22549495824)) (node (lf 66528440295513) (lf 118760074313766) (lf 66528440295513) (lf 66528440295513)) (node (lf 3178861) (lf 1062930883168108564) (lf 3178861) (lf 3178861)))) (node (node (node (lf 5033517067) (lf 13423370284) (lf 1062942977796014122) (lf 5033517067)) (node (lf 12685041813) (lf 138546787287064) (lf 12685041813) (lf 12685041813)) (node (lf 1126020867820175514) (lf 1080973874617516096) (lf 1126020867820175514) (lf 1126020867820175514)) (node (lf 2105535) (lf 765688905285599240) (lf 2105535) (lf 2105535))) (node (node (lf 12013707411) (lf 119859854393428) (lf 1098997064119550008) (lf 12013707411)) (node (lf 1135012671898730652) (lf 1080976071224852508) (lf 1135012671898730652) (lf 1135012671898730652)) (node (lf 13282196226605860044900) (lf 136353133035604) (lf 13282196226605860044900) (lf 13282196226605860044900)) (node (lf 3359007) (lf 1062952873400696840) (lf 3359007) (lf 3359007))) (node (node (lf 51131384569869) (lf 900822189719633936) (lf 972892975212986450) (lf 51131384569869)) (node (lf 129206509478091) (lf 138551887888428) (lf 129206509478091) (lf 129206509478091)) (node (lf 1990771) (lf 12818645000) (lf 1990771) (lf 1990771)) (node (lf 3260747) (lf 8117414146134136815628) (lf 3260747) (lf 3260747))) (node (node (lf 10846928735012479320070) (lf 119852807585816) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 64327403610195) (lf 918839889314185270) (lf 64327403610195) (lf 64327403610195)) (node (lf 140754200477912) (lf 882810542271004722) (lf 140754200477912) (lf 140754200477912)) (node (lf 3309941) (lf 882786897804951572) (lf 3309941) (lf 3309941)))) (node (node (node (lf 9887580933094851559428) (lf 837769590745808950) (lf 97863514652722) (lf 9887580933094851559428)) (node (lf 135801968418967) (lf 927827290380140572) (lf 135801968418967) (lf 135801968418967)) (node (lf 139103053766813) (lf 963875879145603136) (lf 139103053766813) (lf 139103053766813)) (node (lf 17249050865) (lf 882786895388639240) (lf 17249050865) (lf 17249050865))) (node (node (lf 10182981046450943836164) (lf 783705503086870544) (lf 8707755018878469062716) (lf 10182981046450943836164)) (node (lf 17248559293) (lf 8855419025868775440412) (lf 17248559293) (lf 17248559293)) (node (lf 16846250187) (lf 8043744299713359953998) (lf 16846250187) (lf 16846250187)) (node (lf 3440941) (lf 1062968266563715080) (lf 3440941) (lf 3440941))) (node (node (lf 103914386137229) (lf 981894679593959440) (lf 103914386137229) (lf 103914386137229)) (node (lf 112713566560397) (lf 1080981565829988396) (lf 112713566560397) (lf 112713566560397)) (node (lf 68727597867123) (lf 909804096918732812) (lf 68727597867123) (lf 68727597867123)) (node (lf 3359063) (lf 9002983962463372509196) (lf 3359063) (lf 3359063))) (node (node (lf 128654538793098) (lf 109963377033240) (lf 128654538793098) (lf 128654538793098)) (node (lf 64327135043605) (lf 1117004869988712502) (lf 64327135043605) (lf 64327135043605)) (node (lf 16846250171) (lf 945860937725395004) (lf 16846250171) (lf 16846250171)) (node (lf 3539325) (lf 990873288862040084) (lf 3539325) (lf 3539325))))) (node (node (node (node (lf 872488965) (lf 13423370264) (lf 882808885621522470) (lf 872488965)) (node (lf 1071961176664260750) (lf 981890277923356696) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 1108003719927611542) (lf 9150449853951027707962) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 139105067049149) (lf 1062958370959122502) (lf 139105067049149) (lf 139105067049149))) (node (node (lf 9731956875) (lf 963877535526600768) (lf 990895278289027128) (lf 9731956875)) (node (lf 138001394393259) (lf 9297978754052024352796) (lf 138001394393259) (lf 138001394393259)) (node (lf 942183) (lf 138552156946556) (lf 942183) (lf 942183)) (node (lf 3178761) (lf 1098971775351734280) (lf 3178761) (lf 3178761))) (node (node (lf 31337759285257) (lf 7895909104260166680592) (lf 7748542345840383574084) (lf 31337759285257)) (node (lf 12027736550504854511682) (lf 981884780365135916) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 138554573168844) (lf 9150566962934502342742) (lf 138554573168844) (lf 138554573168844)) (node (lf 3359035) (lf 846753699786440716) (lf 3359035) (lf 3359035))) (node (node (lf 1319063) (lf 8855419019271705673744) (lf 1319063) (lf 1319063)) (node (lf 131405532717199) (lf 9150422825756193669166) (lf 131405532717199) (lf 131405532717199)) (node (lf 16712130791) (lf 81370840555540) (lf 16712130791) (lf 16712130791)) (node (lf 3318163) (lf 6936777493816350752788) (lf 3318163) (lf 3318163)))) (node (node (node (lf 13745036271623) (lf 112160655302684) (lf 1062968266563715110) (lf 13745036271623)) (node (lf 11289920813158002606098) (lf 131955086458904) (lf 11289920813158002606098) (lf 11289920813158002606098)) (node (lf 104576584825608357357961242) (lf 8043744288718243676218) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 1056887) (lf 118754235899992) (lf 1056887) (lf 1056887))) (node (node (lf 10035172900632860393480) (lf 117661435977814) (lf 990902974870536248) (lf 10035172900632860393480)) (node (lf 35738221912093) (lf 9150449837458353291292) (lf 35738221912093) (lf 35738221912093)) (node (lf 1892455) (lf 1117012567778066522) (lf 1892455) (lf 1892455)) (node (lf 3326229) (lf 118753161838600) (lf 3326229) (lf 3326229))) (node (node (lf 14698127515) (lf 6862972500923845558288) (lf 7748542346939895201862) (lf 14698127515)) (node (lf 118760746303684) (lf 963875879145439276) (lf 118760746303684) (lf 118760746303684)) (node (lf 16040911023) (lf 105014769303560) (lf 16040911023) (lf 16040911023)) (node (lf 3260741) (lf 891789696731381772) (lf 3260741) (lf 3260741))) (node (node (lf 4362346513) (lf 1080949679992307736) (lf 4362346513) (lf 4362346513)) (node (lf 102158438020456222141603906) (lf 963865983540953134) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 66528305946681) (lf 134153237332006) (lf 66528305946681) (lf 66528305946681)) (node (lf 3309933) (lf 7453331363877431509012) (lf 3309933) (lf 3309933)))) (node (node (node (lf 13624254603) (lf 136347495456812) (lf 8117414162626811232298) (lf 13624254603)) (node (lf 1548437) (lf 1080983764853276696) (lf 1548437) (lf 1548437)) (node (lf 51133398294557) (lf 112163071623232) (lf 51133398294557) (lf 51133398294557)) (node (lf 2023663) (lf 891789696731021320) (lf 2023663) (lf 2023663))) (node (node (lf 12013756563) (lf 136352529055828) (lf 129749620686904) (lf 12013756563)) (node (lf 516143) (lf 7896134290838605381660) (lf 516143) (lf 516143)) (node (lf 1621361844068098148) (lf 1117010369023246422) (lf 1621361844068098148) (lf 1621361844068098148)) (node (lf 3490079) (lf 1062957271447273480) (lf 3490079) (lf 3490079))) (node (node (lf 85837127663781805736280076) (lf 9297996761853464100880) (lf 990910672257384536) (lf 85837127663781805736280076)) (node (lf 129206375243915) (lf 131955086458924) (lf 129206375243915) (lf 129206375243915)) (node (lf 7718199347) (lf 134153237331976) (lf 7718199347) (lf 7718199347)) (node (lf 3211601) (lf 7748515293456293724172) (lf 3211601) (lf 3211601))) (node (node (lf 32438747504683) (lf 819750793317302296) (lf 32438747504683) (lf 32438747504683)) (node (lf 51132995624981) (lf 8855301946572114755638) (lf 51132995624981) (lf 51132995624981)) (node (lf 8389615723) (lf 1098983324385181746) (lf 8389615723) (lf 8389615723)) (node (lf 3424633) (lf 7969885233938512265236) (lf 3424633) (lf 3424633)))) (node (node (node (lf 9887652997286160605188) (lf 927848737836482614) (lf 8707709977384637136946) (lf 9887652997286160605188)) (node (lf 135252682399894) (lf 1080949679992438812) (lf 135252682399894) (lf 135252682399894)) (node (lf 139103053652125) (lf 1135012667535818816) (lf 139103053652125) (lf 139103053652125)) (node (lf 2105593) (lf 1062930883167813640) (lf 2105593) (lf 2105593))) (node (node (lf 1237015) (lf 109960826650640) (lf 8707773033276978577468) (lf 1237015)) (node (lf 614467) (lf 9298275991627431346204) (lf 614467) (lf 614467)) (node (lf 1941613) (lf 8855419053356566134862) (lf 1941613) (lf 1941613)) (node (lf 3408175) (lf 134148204068872) (lf 3408175) (lf 3408175))) (node (node (lf 8117288054694580748428) (lf 112159850397712) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 130306960629957) (lf 1117012562409111596) (lf 130306960629957) (lf 130306960629957)) (node (lf 13724936103172250681444) (lf 990868890211549196) (lf 13724936103172250681444) (lf 13724936103172250681444)) (node (lf 3490135) (lf 1098955282677825548) (lf 3490135) (lf 3490135))) (node (node (lf 59927477723179) (lf 963870381587218456) (lf 59927477723179) (lf 59927477723179)) (node (lf 65426780905495) (lf 9298086854736732602422) (lf 65426780905495) (lf 65426780905495)) (node (lf 68727732084845) (lf 891820484734795844) (lf 68727732084845) (lf 68727732084845)) (node (lf 3441023) (lf 9003074038853966594068) (lf 3441023) (lf 3441023)))))))
set_option maxRecDepth 524288 in
private def p33502 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1c7a388c7fb0e211f0e3e287d48f371f143cd47898f8a1e2238cc7c50e311e663ec87988ec31f643b047558fb21d52356c7d90d5914be3f4852e8f0b1fa43c2475f8fd21d7a36fc7e70dbd1a263f386888ed31f9c3b4464f9006193a3d3c7fd0c9d1e96400864e8f471ffc32746e18ff2193a297c7c30a5d128e3d284a28dbf1e8c25146dd8f4e128a0cdc6df03351b6e36e819a8daf1b840cd469d8db6066a34bc6d7033500de34e8036801f1a5c00746938d26003a348c691001d1a36346800e8d131a24007429185b60a4214ac2db05290a5e16d8296887f120c21f4403890a100a200c4850801101624284048733121c1cc434d85fe0d321a8c2ff06a10d2e17f834a87830c041e0474786061d1a917c2e3245d467e181919ea41b0b8c9065215861248520f4c4e903d1470e18391c2a3430bec8d051c185b64702350c2fd0d41087e173821ea2d70c1c8b54371860e0dc21b5c30706d50da6183836884f70b9413d427f85ca09fa1e4c30907910abe17182ae85530b8c15442a785c60a9a1e8c30907a10f2e18483ca86730c1419c427985ca09e213ec2e504f90cee182833a866f0c1419b4333860a0cca19ac30506690db6183836c86df0c1c1b743cf86120f3a17cc2e105f1468e17291a2a3af033411f91d701ed1b163f086c4a48f111c0d846d98db2066a922d1ef06251dfe3d0877e8e271f8438952438b024906189923f8e821f5a819c0cd24413e1e7c39032a47b086491dc06103ed449635e87d6a05f14442584fe98156029c00e431385f60c4a7e9d22b0aa93e267c483d707de0fac7e84f899f120f941f08fd29f133fa41fb9124879b0c241e64f879f0e3e241fb902e9f0f0f941f08f86a47306e415a92378266057291ac3e5224d44a61fb83e522511b5639b86d4a4670574101815aa46304dc2f383bb087d48be2f782a8a45b07b4154522b8a6614c425847df8fc21f7a641cc8318f548a676a8e6902a239f2641cc830776321a733d2291cce05540ab8e529ccf39ec0a88e66a45339d472e81531da5489e7ed913307b244b2912cff9226e0f8c8ad52238ca61964318522185f600a407a91ef06250f362b883cca43f484c55f8ab105662a0281dc5a9065a1072819cf9120760f8c819521d9f96441c1f190f0879b038c1e6521b9446284c15989daa4333d5478483e31e9d485e18384fb0961484e9098b45056a2cca155c2e305550c6e1b9831aa42b03641e7423f83a208fa909c2b9057e307a908cb7907762dfa907c30901b20f32906c5ef055546f633b91bca4170c241e65209898600cc26d9207808e44763d986a78f3e1a9a7b5c66102e11ea67b383931ed5157688e83932245131e049821684e3131c2ae82710946076c34d87a8855b0b8c156520585c617bc1565203827a060a900c4fb00d207e28ffc4b709b547f629f853b09610c3e17d830ea3f71a0c24b51f992e22b0c0388b48a3ef2704486807113b53c3e787812502423c1a787cf45023e3c3a8fac4b7062547ce32c86510bad47c6335860e8d330bfc274869903d3073c02b81e8862b12ec18a47418f3e1d0235ec79f0d7947be3a186bf8e521afa8f6c1c50ca247ae23d84949ddf3bbc1fa83df1de53bbe77783e51df547a625284a70bf5479e05283a6a3cb0b8434381cb05f1478e3438494a3c314a416f80930429477e33682eea3bb0bec25d8310a3b7013c8db450d8972181428651d98ab60fbc06680f5047e475e38386b6a3a71a1c8e951d582420fbc07a47078fce1c1a8e9c1cb092d474605280c484e70b7413951cf8bb21cea8e6c0230621472e1828039015e0cea37ec7fb0df947260d181af01891b363f786cca38f17ac2f484b0a38b13cc2a1463b815e18ea8e1c05f06dd47062f38137052946fe17185f7237b14c4332418785c617e43324185830a06740c351bb87ee033407b46a1899200d419245d98fd21a822eac5d90ca617528dcc6770c611b063bb87fb0d8146de00f80bb00f146d630183f50b0546ce2a691b189ca14228d7c4e7040214228d6c605093546ae14e81b08f771f643dd417382e605a40d851a98c0a160a8d3c4c3234b153426c46958d2a1f542c151a38b5a044413e47518ea21f9c39c51a1897a00a41fb8314a33f0e0418d519d87ca033c07b519b8b5a044420d46bb8f8a1aea3f1c6c70f421f8a8ccc5ed08a9143e02e80888a170c1c8cc449b8a1e126c285519989f601a41b65197824a16fc48651959f4e09847dc46eb84c209547d24007800e0014375519381aa034c0d851918e0e1f9c3e8518d898a46348c4c4db0dc74624371463b8a820e9a18bc303062d18e631c86510c751bae2ad823e8d371a6c375518f8dd21d363cf874c8e8b1f9c3a8468b8d161d128c6c007000213140ec518b8e8a46263f387aaa30f0c0c18d46ed8fce1bb23d6c6f10ea51c7634d871c8edf1a543b7475989860c8a3a3c37f06351a3e34787ac8e171a5438546f18d1e1d1a18cc30306311a661a786990de11b963f486e48d331a643ac51858cde171a8c1c7e70dc5460626284daa2ff042c087801ca2fb0434084801ca2f704fc22a4199833206442f182970c221c7c3fd87ea85e30b64178517980e202fa8bbc19f034a060a0b8c16702e206c28bac1a1034e060a8b9c3f107b6433a8b8c3bb117d45be32b8651027a0aaa8b6d0a10a9a428a8b5c3770635) (ReplayFast.packedGroup 6 0x359c6dd825f1b0e00941308dbf04aa36ac6d684b50b7a4d941f783f71b6e36c418c833d1a7a36d408f92089b77359c6d682e3034606a417282e11b5e36ec9b482651b0e05f40a88a6d14de29c414182b7243e163454153699b5e36fc6b38dbb1b5a195c3308db90ba216f49b489da9b77080c0fe8dbaa6d30b941708b23968a0a045914dbb9b7636a49b3c2e305ce4a329b2c55b019a4d8c11f870d0e0e1af43e880f5050e16029b1c28305024d8607a91250b014d7e3e0807ca6bb013c03e535b80ba07ca9acc37f062d4d5e261803306494d5626191fea6a715549a8c2e705c208ca9a7c407241d4d3632b86610ba14d2e2ad8580a64f109c993534985b6178c37047118e221caa9a3c7350c9d4d161e3841ea6871a0c92c53418ca6107299fc6890d6e03d299ec1a508b14cee031805907154ce604381c103054cde0188023008e473c1875335863a0d0a999c1490bf21152998c67f0ba54cbe04f80a10039124e33f8492a55f19e4957532d8266178c14a51e38396478a249c1c509254cae0e48496a653166c0838274a5270b140ef9292a64f04142c98402a4e30af4938532584920aaa991c2850206165413a5321a642437c2df9168a64316ec2e090e2a63f044420f531d8b26171a98dc103020a2c7206ec0e101ba06c28f8c5e108ba47c298cc2e3027a06c298bc47109294c5609e82aca62725ec66183ad19514c460e0808701420312987c13f06b6115a962c1f70a724b12986c541015e0ea2978c10725e14c2e15981df24d94c2614b82f1260f1c84396530580ba4c0a967d2cf06214c0e27881f6a5c3179c97053018e2a09ca97fc03103b54bf627c81f8a5f7178430846cf8d9e058a971d2e302b94be60848278a5ef044420e419983be066297ac309060e114a970c1df23c24b8414b52f3827a0602978c59b04e54bbe1ae814708ad4bb61aa92ea8d871b0c0ac52eb8ca2195422b81a7074d4ba62f185e118894b9e3f591f0a5cb49bc0af52e38da61c9a970c7210dfd49c609985e324e2057a34ec6c50d394b7e01884c50db94b76937860ea5b70b6c38f8697052a03fc11a827ca5b304d421f52d7834e115a96ac68f09454b4e03c92d18d661d0a967c4db259b1a3c39d52cb838a4a3a94ec2e325394b2619383a2a1d744347e183f721d54b1e362872f05e54b1627d83a6a587133419c52b38cee145c95952c186560e9295fc6cd02bd4af628b8554a57704fc2388182a5730524155527583ee07cc27d9274a56f08bc28f52b5845a147a959c6372563196c2aa52af88f21252956c0ed02b54aae0e2847b251d4aa6178815f254f1b4c399456b8ad616ba349c70b0d254a460999290827704e409d801ca5230af494852a5820604aa951c565241d4a8632986590c6d1f0635987c0a53f1694332529d8be60aac2b58664a53714b410a52998bee0ab294bc5ed08de18da94ac133056a057a932c2c324c94a4e09992918bc60a5a947c68309294a3627881f4a51719b4944c2f10c224a1e3e2872ca50b077c14b52638cf2498a941c0ed1e214a0633c847924b149fe17791f5025549f68be827ea4f717e422c527981da04a293bc59b020e1012128c5f30282094415746cf8d9e1b1409452758292115a939c6cd0db149c6308926f8daa1fda936c1370bce0a5a126c24d04f149ae0fa81f32402144c042838ca4d314dc2aa524ba4960bc2933c1050255499633682f0a4c7071423e8494a3d707148f55261827e115a92fc1a70189497609a846108831784220525b8e521fd292cc1c90929477e3e386fd0e3e477c10a41998bc618440cc87eb0dfa085292bc1490bf2115a92ac0ed02b9494e19383a90cbe1072928c1270d921e52927c1b9249b19cc178524b8d6a1cca924c2f1041648c637c8730a45b017c04652278bda115a3e7c7350f9d1b0e36686c2a3eb1b1c39951df83220a5a8edc1350bc247661dd843ea3ab14b410b51cd8ede1cfa8dec5e1087d46ee3e287a6a36b1f14308517980c201a41d346dd801e1b72401c19b0f49200625e92428fff14d42aa47fd864e10723fdc60f09721842138c1cd04e11fe60e891d88fdf3e2491347ed804247523f4c4b923691f9e0db91788fc3120c91847d985ce48b23eac02323e91f362f591bc8d33015c34c431b860e0c6a263c2df098d1e8616c91de862b0bec18a479f85f647323c9c20123b51d6617e87588e6f00a48dd46eb84be1baa11dc1d104750bce16c82f2842b0b7c10a41e7839e079a1a9c2ff06a50c7e17e831e864b0bf4192427585ba09d20edc1cd03b507660e681d883af07340eb421785be085a1a7c2ff069d0a4e16d829284270b7c109424183a2090211ec1d104790bbe16c82ee85db0b6417642eb85b20baa188c2fb06210c3617d830c86430bf4190432385fa0c8a1dfc301077d110624184408daf1cdc36b40378e6e00da39ac7370e691c1639b87048d931cdc364419b8f42066a369c7a10da51d6e3d0875a8e531e843c946b58f421ad2363c7a10d8d1ace39486b28d531ca4354470f8e521c3a007c79f001d1e763cf879c8f171e7c3c547658f3e1d92358c79f0d611f2e3e687ca8e031f3438046f98f9a1be23b9c7e10ee51dee3f0877a8f8b1fbc3f6478f8fde1e3a3b8c7ef0ee11c863f787208deb1fbc37a46e18ff61b8234bc7fb0d2d1e363fd878c8eef1fec3bb471f8ff6)) (q (ReplayFast.packedGroup 6 0xcf418c54318446143aa17c01701f950b60fe942b82ae01f2a14d2cd23fd509e1c99418a7274e4c39d51a589664692a12caed00e22652a11c4c509b1508627881f8a83f4dec993541ba83601daa0ec4f10a3107a614781e8a837503c0225419806a132419146918d22505e3aa93d6a6bb08049ae46958d2a1cfa9b2d3650e85505603484fb06e1026e0088088812f025c04d8688a8274a1c3065411813a4a6a3c2c7850e75503e35686a2a81b19cc176540ba50e183aa04c0d907954aa62ad80cd06261ce43a1873f0e0e1afc95454078e761a3c3a186a90e721a2c9bf54058a3e14642778388a80717e40a482aca8030b0c15e8a08a51319b42f09288a7ff0b3c90653fd8cfa175a9fdd2cd09b14fe606e920aa4bf067492f53f78cfe49629fac03503b14f0602893c0a7e712841e046af8d761aba9f8c65f0aa94fbe21a91faa7db16ec21553eb8bda11429f4c4f10a354f9e2d484b0a7cb13bc1b653e389f60dba9f0c05100f14f7e373870b04814f7633c8632a7b7131401881d8a7af01449eb53d9898600cc19153d789ca0d3a9dfc4c3277d4f562f78632a7a7131497f53d18986136a9d1c6e50d194d9635f80f4a6c7019c03482aca63f16b498f52a98f86090439b82bd0b054916338921b85de372c2e352138d2e1caa892c1b9255138e60dc8673255138ce1358dea9c5f4dc43d24dfb8242011a6f3c4ef0a39372e39a87e49b8b0dec9b24dab8ce236962e387e50e6a0bca6d0c67105e5365e1618b349b1b036407e4d898956163a6bcc28f13e9358e34d87429727127c11f4b27a48a03da0f2c2bd1835074e0f2825b27a636ac12a8da103a637946c58de71b4a378a0e9cda104aa079412e825b27a636ac69e81cd03a635c47028d8f1be236c41808559164e371c3e884e70dbe131470641d39a7a073417d81d31b2e358c6c6855907c236c43028d890b06139c3e886df098a36720e9c2fb0cae13fc32e863305ca198401483f71af238bc2ac80cf1b8a36c42e88dd11bf207fc3028b2717261f445c381d305062c926e2cd6f1b4b36945934b9385ca0b9c1708bab26c62e4a6bcc65709fe197431986610b7a17446e285591af237dc6d886051b9607fc5c34dc587ee16046d2c7d70e8246826d0c25d04b64f4c6d58da083cb097412d93d31b5607946d0d3d11b4a38e49d183e31bda490c6af41e584b64f4c6d582e30cae1984170857527aa07946d08e3300520fdc06785591bd609546fd85d1224a392a0f2d3d303c9353e2de921e83cb4d9c2ba8dab05c6195c33082e104b609540f28d891b96370c6e280291a9e46742e88dd10b7a484a6a7c6bb0e7e46820f2cd4f1b16379c01483f70ab2033c17d8d3d039a37a46a184c50faa00c439c91830d121b7c0f281d89a9f486c6c68df707ee033c6fc8d4f244144962de92130b02449407b521b8aea195c33085d1243638bc6ce8d5707c6033c921c11f2441486e17182e10b7a486c6a78d971a7215641f080232485353e2de802907ee047c6a7855924854f562ba82e30cae1984170825b04aa363c6f88de51c1a17446a385bd023e486a9e9d3d3096a12f470653d3a7a212dc12e8e4ca7a3097470953cf802e022a9e6c01101154e8e06393a2a797005c04653c9850a0a1c5ed51a980624e7a021c031023e010a593c3e50ab246a20e9cd3d039a0b8c17282e1162e2c9c0e981e30dbd4f1e141828713bd4f161f08de6a78716f42c051c386fa470a9e0c43b06a14efe01993b4a77b01149ddd11d09b14ee636b8781264d4ede2e084daa76b0e4c19153b3824603d29d8c7ab09b14ebe9d78023003e35c29d7cd47004e34d29a9c6630cae4d4a9d6c4c309b11eb63d6834ea6ff00cc261937ea757159490553a9850224a29d3cbd5050a31629d2c4ab03f54e8e06782e305ca36ac12985671c714e8602780511b8e4df4700539f80460c4c8e78044a73b03346c5539b80461d0c39d86a90d1e011c14291fea7331aa40235397850a0a1c58b5395894a14729c9c68f09ad4e46252851aa71f041498e938d8fc604a29c5c4ab0a394e26314858ea70f1f0c2c0536fa6de1eca9c2c443079140ce1fb9032a70700cc02353818066047c023537f8eb201141d684d8a6fb0b8c17384fb00d207ea9bdc77f0f494b5696a84daa6f313a41a7537794824dd65fb8281050a319a9b9c0cd1b7244943f6476b8d1e1daa6dcc4b51b714dc6243809d033523e647c828311f936e62ad8db8a38713bc8e1536f8e820c429b6d2a702b94dae0928046a6d3130c18f53658886470a6dfc05709d20d426ddc2b5058630f26dcc5bb07de160238ac2bd164d1b1e38a86c7025136de5c5828513c536d61c191869b5f0b545384dad8aca163a6d5c2e305ca36a6071857104a5361e1428a249acf0e0c18b4c8d991a0a145ef4d3d9ace36c46d48dad05c6195c172866105c236e469e8d8704ca096c12f8dbf0ba236ac6d785bd051e2f4c60f8281243534f66b38db11b5236b417182e505c236d46db825d04c236ac6d7828f1a7a047c4fa89c905060b0490d858d142936de6dc8d671b6236a46d682e30cae19841738dbf0ba216f469e811f13e2276c0ef8a129b6b359c6d88da91b5a0b8c17382e11a7a047c50489e303be272a6d8c2e305ce4d6a6b3cdad0cae19841708dbb04be09846c38dbf1ace36e42e885bd1a7a047c5114d679b72) (ReplayFast.packedGroup 6 0x56fe33882eeab730c14adc55bd856e2a8aaddc4cb067556e618395672b6f02941d255b5814200f2ad9c4c92289323650182831441303e6078c8cab6300cc0189034ab5f315c6618287146156b62658332ab5700448be803cab53323c55e82bd18392fa6082810317d1569e25b94a0ab4b04d40998c44ab4712eca5055678952559aad0c4f306d9567e02d80590361567601c833689eb13d40fb559b80ca06c2accc255055d565e008808cab2b50bc0465581850a5602ac9c46f268556461439586ab1f0a1c2149574a96f145ca5b558d86124ccc475558b89ea07d2a8ec28701da54745fa55898efe1ccaac3c2bf01da117ca6d469b8d364f6a9c6d38d0b9156162308c62ab0731440768ab4ab0319a40da842901da15f4ab9557f836a49e2aaed55d04815276166949caafb0f0c2398454a93b092ca4e557b8b1615ca3d0c1b905861e84abccdcb2a8511f623e82d50c6d150e25384ab0a85536e0da94db05dd55de0cf8494aa3b06f4338865b0caa040cab9945d0aea5472abac0ed037a0b0c23187a129b71cbc39986c50da6536aab9c1030b2a5462ab8c1dd055d55be0cf841aa573092c95c556d82661a5aa42c2a9290a0aaaab5c14503ed558eab1827c9c5f040c2ca8e2eaa43118ca9055698cbe09faab3c4ad0a85559621a932aaac70694157556187724c9aaafc0ed2a31557602286a70e19556e2758518aab304f416682430555555e27a9438a9b7536c094555588524c9c3b8c3fb0ee21de2aa9d3490bc60af4aa8c7eb0c1d553e24291db0bc255363c787a682cf198c0b3932f0361552e231932d057a04cc971554989d6146aa2bc53d28ad551e12582aaaa8b29fc1618b84aa8719a42be85c6aa830a04592553f88f64962a9ed19301f954ee2c493308fc71f8ca2e551daa3a18caa9cc021094617640225537848e09eaa9ac6550cbe16242e855338836105c0878336aa632cdc1408b18a72f0c24182841696474e5c591552f850601faa96c2b70bc654ae2be860eaa5302c40d8552788e6115aa92d20b08b1548e2f081352a43183c9aad26f02b91b8e87c911521e240b49fa86e326a949fe082927ea377120c8dd92faaa3f1c8436c42938bc60a4aa8ec6c505621cbc177551b81da058223bc47724c154669c685c685330a640fa51fb885e47eaa8bc243234554560e592aeaa27041c20155118c5e478aa87c57d271d5436a1b8044a96352c49fa550b833a1152a84c3bb0805541e66184291961303e1438281181d541612193feaa07069413e4273820609caa80c0450d1b176434654ff88ae11440a1920aa9fb164c20254fb820604a2361c1b50d8604a2a7cc46f08ad09d63898274a9ef00cca5293aca9eb464c08954f3854206c2a78c595050a172258ec59516391a7634e8128a9df037c0d854ed814a016c02f945f297e0e92a75c6090c0a4372a74c14902820f3aa73c11104fd539621885d6a7eb13249fa54e3833e1072a70c19f092d537e0dc82c30f4153763c7872ca5cb03741e74163826a4b9497d416182c206240b154db831e0572a6cc7eb0c19535e5138c4d050e3272a6acc5717da0a04518527f837a49faa69c381062d52ce02d94b2a9a3141463454cf8a0a327aa66c4730c61532e0a482aea39f473c02554c99b960bbaa63c0312941531626293db29871b8c26c47118ce206f438854c19b961722a5fc03b081e0ce2a5ecc7b190e117464754bb8d3e0112a5bc65b0caa52daa5ccfd71fee3ff2a5bc4790c6152d62ca8103100552ce0b48088a9631ba43a686a0a95f109c93354ad96aa0a1c59b4711a6461c4417754ab96e60a1c59e54a98506271a14ec29d03f1529e0bd808ea94b447402251658b7a4592a51c01701111b3e0da86ce80ff16542e4407b80fe000c03d54a180460114a4fd1cf0f3d527609e82aaa9371d04a3e549980ba022aa4bcb6316560adc59c5495855a4c540a2808ca927008c01893db292350f4022548f838205f2a46c55b019a0902a45d3fb0621358e6b193daa9130334a2554878dc21f6c2e3548580ca07da967c4b7259d490e25b9242a71f109c9c754758b4a51d29e1c4b5278550b6027942ca907009c18951a78966469a8d9c4b3236536be1698daea6e30b7c9b851db88be476aa40c10d04fd51fe15f924ea68b16949a2532d857a4cb298bc1c5262d4c3e23a930ea4cb06e493252bb838a4aea3ecc5f70fb11f5617d87d4a8fb12dc3cf547b86ee48b2a3cc4bd062551de221836ea8eb12bc8bf801d065e1072a39c35901520e9297bc5ad25ed09ce2ca8272a8e311c4965546f838a1242a36c03b066951ae0d2819f02fd51a62798370a8cf11d41e7546589960cdaa31c03903613fde1f883f71fed518626281d8a8bf02940d8545d837a04a2413c8270961516e0dc81bf037a23ca3b6c7990ed951661dd845f1fd5515e29c84b0a5db11b41aa92ed092a06740d084570cb60e9aa2ac5670b1d514e02e81f8a8a3195432d8630a89f19d42e7544d83860be294ac1b92529512e2ad823e87a70f4c685462b89e218aa9f9d31d0eee1f6a9e0c43b27e64f029c0c0212701512605d80768c5718ac28c53b3819e0f649d9544787ca1602a22c02906261ce438380cd047e4c8c91054438bb21ae2a20c73d287f1eec283543da3061a7aa1dc03109b61b8c0ec543980ba07daa1bc6a90e9d50d63d584d4a867))) (q (q (ReplayFast.packedGroup 6 0x199298ec1bf0ce24c74179566d836e0b14038815eacd7178422e860aacd306fcb33c2c105e1599607d8fe8acc706fc15982f0acc30aac07285f90be60f228eac09d23a91b06076842502521b04201565f8b3e1674258565d89e2514ab2dc681289d40be33e902f0b3a161c2e856598b26109c2e447fd864e1ff4b2bc1ab0751595608285930ce20bcc39786c50ef61f7ca2e932707ca171aa7ec105084e53f2b29c42f064e0d12b21c233015e1504b21544f85a251328fad1f52c0510f629682df09061cbc399872b0ef64dc4370843d080501ee24d87c100f5012e2c3944e8093168420e4001809600040245651859a4c52b27c67f086a123ab26c4a509560f3c0098336ac9713bc1b85649899a1992b23d64506e213bc18c838eac8b0c641c456438c76480410f564180720cd2b1fd1e3046558f60df82f0ac7711741dd915aac73194c8f5524b837e492c05f56379b121462b1ac307060612b428c8386ac6715941e456318a521b82b17c57d168d4906920913aac5b11eca37562b90ae0072b14c5e30315589e2528518a98353041795625836e0b140388162ac4713b428c530985a647920c5c2b303be19cc2949623042a062c0c89308ac471bfc37e87210e560a5c0c4924c81f319fc24b40f381f200140795621856e2bf2021c0210085587e0bc8d8ca8cb17bca3255d38376574aa7cc5ed29f154de2d3953684e70a1413952b98bf24ae2ab2c67f2ac952762f9949c88ef17b423b561d8b5a539a9a2c10b26894c3e2fa930ea45b0dec91652479672491c53a52f7864e4bdab0dc7ef1f120fb41ea8feeac3304ac8fa82eaac2f3d541f08f5c9ebf0f947af5241a2ba0f8c7fe400d801a01da2c2c4bd00520fdc9208584ac27584cb01561589ca139c82754db81da536ab09c7cf2be9584605180c4a6f3015c9bc560fa9da2d0a36ec0350db95836027815300ed3ebe7d48fb907c23ebab05c3810c61582606783e32441581e3459426a19f581c1fb83e3219d581e85883e5214d3b6e2ac855b1d5139de76d8e771cf20f847404edb9db60fdc1f18ef29db73b841f28eda88fb0ad423e5605992a326464e8ac31692313451386712b0d569e14189faa38b0e6c8e251cf8f3e008c8e75147a262451c8b095a71ded57f60198031206d200601483f71001573e2b895ce82cf4a040b355fb8d161eac8d355b9992a289c2148c9ca5cb4b9455a8b3705723052ab4c65b0caa55a431955a19646272aab4c58b28ad059eafe8166a5cb4b9415f82b516514b9653982b3154511f6099912482cf08bc11195b908fa069c0d081ab01824b9416a917502fa03ec0b352e588fa069c0d5809f014202949728655265610bcab44bd9850a2f62a54cb232952276aab4d5bb2a3b461c1a15465859e0ab2972d465044608bc2a195a1045657ec32d86550cbe4caca7c8421086e107cae793ff189a5784ab492e52a3a4934395871f1692308c5d6930b193157ae09a8133185157966338c5f156e28646328bd70cde03b40da95df850a55ca972cac3057e2d224e0d2e51381555e39287012821491e15a82bf16552a5e3318111248e4c7a23eca972bf619540e4932b085e11f406284952b2e11bcaef9556aaf70ae460b5557aaae55ecadd919f068555eea2b82552af5577e331958381ba0f2aaabd5970cb61954319858b233e515cadd8342a9db57ac53f82b3155d4b9614395c294070a0c1438a02952f2a5c5ea529583be50425eac1c9018911f632d865508f92a5e1119557018601b4117822b2bf6195432f92632656125421b842108b611bcacb95830c5a162c97294ed28ca107c98f80ff034a481454b8c5918a2305459b8a17156a2f5415c80ed2c092a5eaf0951d0ce64a54af0921f2bbe0bcca568283057e2a5aaefc72b0e3e2d2415f95e4ab07498cacb8655092a11bc22d932b084210dc036865b0cbe18cc15894ed0a865194972841f263e03fcaef8bd518b2285c55a95832c0b0a1436755df8cb6195431982cf0562578494ad4d725294b9633192e4a95b52b44e6551d998632c4565951d14614a5617587330e561b4caef871f0ce257948929295026a30a2a76c6630a7a53b40464fd59fd60f847ea55a78066569aabdc65b0cbe55eab01c67305e55806141828713f157fe1fb939e824f06f409340d781ae03f2afec6550cbe57c2afdd28109d657e6117851aabef07248e852ad836a4ab23e5c7cb0a9d57d6339854eabe704847d355f18b1a1742af7c58d0ba557b6339854f0f9e4932af5c2bf056a2cc2af4c08322f955ae917956b2419579e0cf81ab018957965648aa3150e4c2c53955e3939a03b45a655e1837a06e44da4341860a0c0c1a04a9d8bc604cc54e53558bc204d4230843e953b4d5430849c1953a0a044e055df8da62b64ad2815eabbb118497d4a1394260a045e955db94d20a0460955d988f20e3a92ac03503b525562319254922b245448b82bd12a9575e81d84b0abab11c49305585ab0a31a248ac2b70586245298ecdcb2639574e0de81b5122d57463e2860aab9f038c1e7550388de18c2a71c6e10bfe170a4a8c2432a060aaa4a4d4e3092d23e64a888f9050e0a144a4495192da24341408950ab9b067424a55cb8ce219bc4b555c9838a125a4a7c593129d571e195803cab8b0b0c0b155c393660a0c4d755c194120a0c4fa54ef81b653ba177c67305dd) (ReplayFast.packedGroup 6 0xd4c2438483090a35746c183770632389c19e8e1f1b0a1d243aa834b076a13846e98dbd28720834a584d5dad1239046ae848701760ec43ae868b1b0a50cc70f568986a60f4c24396892d5a0f9c723838106e6360c7138d070ea61d7cb4d83b0ad5b0d4cb4483d3090e120c9f687830f0e1d143b08799076202ccb4d8d8306ee0e047138e47076a119c6e996a1829a143ab4dc0bb1ab95a261c1837f06ea0f4c243968907ce35fc7128d070ea61d7c1d880bb1aa95a261e9848727da1e0c3c387450ec21e641d883af0a8a5a2468380bb1a995a2624384831afe35dc232834b0bfa138428c56478cfe123aaeac7610f0d4da671e8e2d27da2b8e57183be9b330f9c1fa8d98a59313bc2584df38ec21d22285c0bb07610d4e8c383d3096a120c24283530a164b2401387851b4e393c1888e411c4e38d439c8df30d16391c6c284431c3e101c66d52c986a6142c1e984b52592393c0118d5ca593360c25a8e350f0a39046f98e472d4a0fdcb564df3896a1e14241845b07e20c34b4a969b0786334a6e2c3491c6a391c6e28443095648549b48da29b4f009c683875106212ece1f583f707c22eca5acc5510cc9142e1e98487090a2d642858da707620ebc05985450a36552427084ab09de498c0478df300e247e456892c915a937ce25a8785090e120c6bb834b0ea61d1437887391b0a4684b44830c9b4f12d43c2848709061d743af868b0e8a1cec6c283110f3e46841868003004e0fc41f0834d1766146c6988d3700be369a698cd771c4a591c7104bb3895613bc7108e171c464d3c6ca450b87a612d43c284870906147428f84e1095613bc2a283af0eba1d7c34587450e7636141a591a1061a385c7118d9507c24d3c71043539c222ecc1a98d7307a6564c3ae87630d161d143cd8d851bfe0c146a480bb1a6212145ac8d071c0613bc28d851d2baa37cc0fe8dc927c6142cb5e917904522602aeac5fd0906097c3178d911c160fd42325593ad52121c1d843b5890e120cb50435387a6121c24184852b26138425284ed09d613bc2788e031b92015c1a987530de21d7c6c28dff076a071493195d50a3e47348fd93ef1a4215f468f43b5890e023cacb80b323ce0ed419d8545085e147cb5fc6792655564e2438483090a146c28e868324c6023c9959343085e11bc67b91c30a6a479a5d9ce112b2635cc5d9851b0a3a498c117808e9767121c24184e1094a13b427584ef09e2380c6e4805706a61d4c3788d851bfe5afcaea9651194a2d44614863b03be2ecab5fc08f2b2e479c19b56bd8a36147429a86770bda19942d293e6ab27121c241959309da13ac2778c931932479caea91f8ab27120c28d851d24c63264ac991f8ad7719e42474e15890e38541d7875f0ea55ae633e8554ad6f16842e756b5890e0ddc1d78e230eba1d1470a56b38e921d841d755fbabf63612b58c7650f66137ab57c01301f95aae24196aaad5b587c6d153ed890a4fb2b55c3e708cd39462618d850b761a2ca1a4b59890e12145ae8b491ca22d628d6c20323595aa605d8d48ad4f0f741fa8e07269e3642b52d695085e3252b51c6f11b0a37fab50c05706995a7e1be969d80be022ab4dc7390e761a2c3af8d851c86391c71a8e1f07e2390420383c92d33121c2429695070e5a5e1aa8cee9c87121c7215695890a3342b47c40707915a363a4868b0eaa1ce41a6800306211e1624283eb0b760c343c2842aad130f84a855647ac3e3652aebc42f23a5341e24384831a0d542e6bd8d651aea4d3c6be536987ee47362438483090a32bc6788d0b1ca30c9c217833e9bdf120c6f74e4f87c20c4c8e683be9b8b391c6c18e271b8a38d21dfc483090a15641df473d890e0ec439e830c8edb120c242855907ba393c3b683be9c9f120c30183dd08c93926009920a9bdf180c2324dc187e20fdc70e961f1b25369e117808a9ac302ecb404ae38ed21e0a1e9cd611c9e37bc1e98da7023e008457187670d52011c0188dc09c53016402f83a69c2b121c24184e506952b8eb448e15090e0ebc1d8854d01762b8a6c2c487090a4da2683c05106990f4e72796891c2a0f4c7148d070eba121c6c28e511c8715341d74d85ad1238541e98e291a0e1d742438db51b0a0ec405d8d609c770e0c0474d07890e120c3a2834b069a13940288ae39ca236d46c243d3ad12385418d96891c2a461cb4683d306aa2b8a682c3032bad2b8e7288e491c9e153471d842123c6039c3268487031a065c3218ae3259647ac6388a4b0cfe3414143951895c7363407e80d508aa4664328865b0aaa2b8c67984631a0d38ee247946f092219446c6950a87a7392424184852c8e390c247946f0922194c6c6819f1c76106c1e95647ad1238541bb968d1ca2121c24184851c9e1534b478cf719fe10bc955942f2c8d5a3eb468e511c9e153424184852d2a5a3c68e5695ad123854b49c42f06315a46341848ead1f1a0c3ff568dad123854b45c375230d5a266b08e4f1bde51f49cd8dc0ad0f157c11f56858b82137ab41c4e506a15a0600f8044a737131401887392736460c97f51798a6a45e4981567f88de478ab3ec2e50b4619929f1c06927c559ee16a8638acf316842e852fd8b521072971c29f25f94a4609992e3252159de2b685690cc959d62d286650ada107a8c5d18b275959ce0da81b7120159c61db873d8ec21cf2b37c5630ac2)) (q (ReplayFast.packedGroup 6 0x6c403194770906142e217843108f211de6578cc10afa32fa1a9c467069a0f4c1a98483085e32ba233c3b50886112c2338363091612241a68d33060e45fc0d8839d073e107cb3a93e688cf0f4c236846688d311a41b98e0e876b0f4c1da835b06c2119a234c34d085e0c5c7074467890e11bc2188cc90857333c2be8ccc876b0f4c21584f309ee0ed421783168857121c2418357086211e467883bf9a0215f468143b5869a0f4c24184891a66383c332840919a60d4e1f08e30869b0ed41e9834d06a6153424383af0eca1ecc8d284c51b650ed61df943307690efe1e9834d06a6153424383bf08ee37fa1dfc34d0a9a38541df83d3090e120c1d7875d0ec61a2c3cd8d851c3a385c3018def07ea45ac2348d931aea055c12f8df4877f0f4c1a683530a9a385423395fb06990ed61e9834d06a6153424383b51c2a10ac1df846708ef5acc6c244679bfe0c6c70b442b8a9a121c1d7875d0ec61a2c3cd8d851bde0f9c70d43bf896a38f47288e1c876b0f4c1a683530a9a121c24283b508ee0efc233876d1c5616ec1f383af2baa10aa23bc4851c12381c2dd83d715c610aa1dfc3b5069a153470a83bf0636388a1dfc34d0a9a38541e983bf07ae0c6c71043bf87a616ec1a6854d096a0efc9f644679c7a38b41eb9368876b0f4c1a6854d096a121c1da85bb2d620eba1dfc7890f62137a1dac3b507a60d341a98e0908ce35f41df919f1c790efe1e9834d0a9a121c1df87970ebe0eba233c3b51aa60f4c1a683531c1215342858e150ec6388c3cd83bf063638f21dfcd991bdd0ed61e9834d06a63824182854d090e121406c91870632354c70a83af2d6a388c3b38d7d0d661e4c05d8dcd09f601a400e832f065607dc111898c86a7153425a8e431c2a1e143ae875f0d161cec6c291a1061a47743cf83f107c2009c69b8d311aa60c341f0879f06a6354418683f10f3e101c6aa8483090a0dec2218cda86a70f846e08e18869b0f4c25a83530d360d3470887851c820ed41f883f707c2391c6d18e35077e101c70f8d850d161d2c39c8e270622009c6e243bf81b20f2c221961f07150ed625a8e110f0a390418687390d161da46c283bf1c3e38d420383b108da5a621d8c483090a342a1a6c353069a0e1434d874f0e7a382c1be8e0307a6121c241846707621384255834b2d4e5a8c3a943b18d360d4c3a7834d0e7a0f4c1c28e0b08ce0f7470383f51b2203641be8e03090e360c6e483b50ea61bc43af8d8507620ebc6ff80b30a8a5a9c20385190ada0f2c23b878688cf0d4c34d834d0e9e1cf41be838507a6119c7058e03090e120c6c18dc9076a1d5c3a9879b0ebe3532233c3851c160df470184870906138425584ed06961d5c3a9876f0f361bc43af83bf08ce36141d88e07029a37fc059840717651cf61be838507a612d424384830ea20c3439e87390e7e1cec059868b0ed21e6c3af8d85077e0ebc2a287831c4a385c710846708ca101c0a685fd0a32588c2558bb387921e1e97780888f07121c1e984b50ea20c3439d875f075e151439f879b0e721d14241834b076a13846c185191b9e17f42324751896a0fc41fb83e11c4a366c716874b1b0a38749a784ab1b0635546e7879f0ea20ed23a5c48709065a321a6c74f0d360d4c1e984b5090e120c3a583891a0e1e1c5d987831b0a1d2434587550e720c440018027069a35da5d9c3d3096a0f846a48421090e0c742038bb30a8a0ebc3af873b06221e7c0138d3697670f4c25a83e11a920fdc5d98da71aca542c06c84ab079611cc28c4bb387a60fdc5d98d950a32036423983ca9a9335ec6d38e209a0f1a6c3a5878706a61a6c3a5838907a612d42438483061a1ce439d87450ebe0ebc2a28d071aee0d2c27091cd08de1462683c30d0e761d7c39c87451b791e0e6ba8da71c2d1d2e3a7869b06a60f4c3c1874b07a612d4186873b0ebe0de46e9848707a612d4186873b0ebe0ebc2a2873f0f3613bc2418d4b08c91d2e1e983530d361d3c3c1837909de121c2428d731c161d2c6ff8d490a161d743b483bf1c0e101cb4b91cc8e97121c2418d850e961d243cd87611a991e0e1bc87831c160f7470383f51b2203646b98487090a5aa41d8875d0d1636146ff8407269e0f2c2538355131a0724062803906751e0e25a83f11afe009c188873b0ebe374a3a7c69b06a60f4c3c1874f06f235746838e0907e238f2683c4b50f0a0f9c705474f896a1d3c3c287879ae6380c68387530ebe564a3c1c4b5070a0df43c387851c160f9c3c14787896a121c2418e091c4638f41f891cd061a495c39c8745069a0ed402694211b991e0e25a84870f0a4fb47018e0b0f061e1c3a287610f320ed41d896ab1b9202ccb504d5d8d360f4c25a8d5d1c1235f439e80bb1aa535761a9837909de1a6c1e984b5090e120c3c293ed1c161e1c3b087991a9b0ebc23285451a9717f428c474f9c1235f46d38e228d370d4cb448d5d07060dd434d8d7d1c46341c3a9875f0a16354a34dc69b0eba1a2c3a28d4b1a0e1d3a6a5c4851a9a4d5ca198e168d371a6c3a986f10e9e142c18c833d1b0a352a3a7c4851a6e4d5ca198d748d37121c2418dbd1aee34dc1a683b5009a35ac18c833d1aea3614981874f041a1a6c6b44dd39afe142c6aa4dbd8a16341c6a6450b890e142a6c1c48709061214a29943924ae18ec67bccf7085e32926aed6891c82) (q (ReplayFast.packedGroup 6 0xea40d6832706620c641df84ff0aaa123cae48c9908f2474c2418a2f18aa2b2465e8cc101da1534ac78d9f197e48543a943bf860e4b247088e4107da0f546d192151c690d9e18392c8835b59bc2b281ac869b0d341d48331074e0d84183804906ce12c43c481ad8ac206b420d43678886123a1a6c049069a15941a9c65f272e515a1a6c65f08b20efa024c3d3069a0d4c0248367091e11b41e1918708ed0f0e1e2835306ce125c0d181a1033e0124247846d07ae22f423487890cbe515c1e1841a8f1317d433283a70b4a10ae1b084b0878b01241a98367091e11b42438cc906a60d9c024848f08de11b41eb83d3090e5adc215436787ae01241a986530ca24e5c3c483c5092206740cf845708aa40ec20e832f06cd0f1602483c5090e11b4664804908da0f1433c867f07a6121c215478986a60f141a683d3090e0c6423b8ca0878b0d4c1eb83c50edf195432987fc88d3129c1988468878b012497683d3069a0d4c1eb8655192a0f141d18327062e11da1ebc049090e12141eb876f0cfe33ec3c3d2ed19bd1dbe0248353091e11b42428cd106a60124247846d2b92474c3b78783832a06342428c6115aa28ec1619265254e25523b7c3530092123c237846d0d37121467043d780920d4c1e98487090a1a6c3b7857d07ae123c24b846f034233f41e283a687af0f4c3b7857d0092121c242867919fa4bb467043c5878a0f5a3b7c487090a33bc0248751a5da5a5234dc5b100920d4c1e984850caa123c236846f0ea10f161aa91868287050c00e4367878a0f0c258836700390f5e34d83eb07ce0f5c70584431c0d1a6e70483e107e238ac2218e3c88ef1e0c71f4469a8ae0e8c1d4836103564bf425844598cb60e6c99e841a882f069c1ce8458877f106420b81ab0cbe0ea2024c3530906121423480490fc63482024c4690f120d4c1a683d308ee01243a983bf064e1a6a3a9c0f90b4255ba23bc46906a61e241e987530836105c0cf80f909061e1c19384768ea70d4c24384830ca6197c24b81a10ea60e9c678475386a61e243298497033e1064182848f2b9216a42d085a508d20f4c3c3876f090111a61a991d30f120d341e9848324c619e4247849708f2067c234919b0092106c2d08753064e32623a9c487090631bc6788ae114922fec68080ed050210a43a9478986a6120c2428789131a348433c848f15c711e466d498d86a6121424187890fc70f4c3cb867f1a3e15f46854797a3a612142418c812b922bc416187970d9a1cb493247978906121452c8195031a2554685478986a61e241a683d300920c9c208879726621e1a3cbc483090e1e241e9834d06a601241938679091e1d8e23c8cca8093474c24384830f2e067c0d081c5083a012432f83a919e231bc6808a4915c203b421487628f2f03e424b86530caa19e420e96570f0d1e262418c9906a60f4c2418797091e19fc3c4479795c60d4c3f18797092e068c18484870906121465b8ca50b422634a9d945695c711e41e9848308ed2636184967707520e9c1e483310edd1f8e23c83d3090619fc23b479786a60f4c24181a101f2125c3c4c67908ed1e1e2438483077e33c23c2c48319311e0e1f58e0e8edf0d5c258469b9c620f8434d476d87460e9432f874b8356107a233c3a3074a196c96b43b1829249ea1a9c48508ce0d4c21a8cad06a610d41a683d30762122c3a543b186a619fc24a8353086a0ec423684670e7b121464b43b186a610d423383b486a7119c210834d07a6120c24283531a3e0ec452c857d1a42498c33c8af101da1d4c1438c8103960b4c17c435388ce0d4c1e984850ece1cf497687508e7b121c242873c8ecf19e43b3475199be33842be8cd088cf0f4c1a6842f0862119c3a8876d09061d2c2368476877f121c24183be8edb11e43a5476788de5734a7c4751885e119c3a8834d07a6120c3a5846f19311d46217846708620f4c64e857d193d119e217848308ce32bc2368c948beb17c42fa84b088cf0d34210842f0862478c3a8435386a6119c3b3842f0ed91d46659864d031a190c515875118a11db61a683d30e9632523b3c4850ece32b43b38353069a1d2c1e9476786a6478c2338421069a0f4c242843518c25a5466f8a3b050e1d4c1fa8e448eaf121424384351945119e1a9834d07a6121c242846706aa1d5c3b38cfb086a1d2c677476786a60d34722846706aa12143ab848723c631b421083d319de121424383f5148e1d8e14387528eaf119c1aa8353069a0f4c243842f0e9632823a9c64d031a065c321938c8ea30a1ca60446786a6119c217834d07a6120c3a58cae8e9f02941d4474b9c8a0fc434dc3191c1d142eb3b83c888cf121424191e3190210841a683d308ce347c6858483090a19340cb86430afa34849318a5915e203b414387e30b91119e24184850a150d4e1e98483090a0d4c233846d08f2342c690857d1a3e142e21a8cb688cf0d341e984670a16110c34d473d99de33ec2be8cfc8d37547419e8d591c1e38c401184bd1c9d142e1a984698906121466d446786a6120c2428cb708860d4c18b834d07a612147188e0f07c232b21dac483090a32da1a9c34d08d2119c1da83d30906122c1a980670a160dba1a9c467076a0f4c243848306a6102c34d837106d233c4031847b07ee363469781b08d370d4c203869b035e198c1d4469b88ce0d4c20583b507a6) (ReplayFast.packedGroup 6 0xed4523442b98ba333c51b83b51991105e0e280a5090e2b421d0c46f23310d9e24b849101f2188c2c7414788e64bba0a1c14702850d8e07684292a310d3612e82aa830f17d41b38456814b105c02481870ca2195c1a683a10cfe19e43438489091a4bac1b180a5085e108497685750c9a06343218c9d189a535c6d240a5a5da121466f8cd1085611a409f917b25464fe40bf80a5011510ae2428476882f0e8497681870d0e19e4341848508561a6c66e8c6119c21e0c238841719a11e0e02485750c920634321848528de28ec56a839f850e0b0c1cf94132b7d1a6e21583a125da061c33f848519bd10ae02481870cf20e84976876f0d0e15d43248195031a190c34d946f08551a6e02485750c9206540c6864308e210ae5618c4d193e289c1da8c94873f01242ba864d031a190c2a6839e8743061c33c83a10b620d342c780488743061c1d08483090a19fc68f43a1830e120c33f83a10ede32fa1e9c1c909210e860c3867f090610bc65f434d830e195432980490aea120c2b38565074219fc33c868707a6108434d834d064e32fc1e980490aea061c2b383a10cfe19e434384210d36120c21591a30ea31d44143828314011d4650f828517b910ae0c386790cfe01241e985750ace0e8434384210d36194c32a8565069a0c9c241842b18a91a6e3268483031a190c2428d211902347c3a8879724350f4e0c386870cfe0e841e9869a8ea3120c24282b105860adc578916f187d1d2e30792872b7d1a6e24284831a3e320452c8797090a120c34d84291a151a6e024842b8aea19340c686431b490f4e0c386790d0619fc1d080490aca1954329834d064e106c8cd819f0922116c02485750c9a19242418643195e32fc65e8cc117d628bc14284290b8e38fc3ee854d2ba10e860c386510caa01242b283d306aa0e848bd8455033a069c1d486530cfe1a0c33c8687092210ac1938ac30856539c21080490aea063432195e50d3633645218ced17f203b414395728d3701242ba8649032a063432182c30d361d2c66b83d714811d2e210864d0f0e5a9234dcbf317ee563c4fc442b890a334466f841788ee2b521e9c3a3082e0e9a1d0d2ed030e01243118687074211c4b4a84850f0633821d0c1870092188c2b286550ca2194c1a68327082e0e9c1aa8489233619fc23883a119290d363a583a8830f0d341e98497033e06849298187090632bc9768c9487a710bc0c38483195e4bb4b52434d830e120c2428d0b0ea2061e0c3869b24c611a40c3834d0d361e24024857507a6196c215849523c606743d092f508aa1594a2b47a18c9a120c0c681970c8612143cb955f14b110ae1e9869b030e0124241848508de18a431688e32ad10f4e34d834d030e01241e9842b08de18b48f2879688570f4c0c3834d0b620124247849523c606840d183a7075259bc21b8307065210ac3cbc483090a32041438a5887a71a6c0c38483090a0f4c8f1967f15c50f4e34d81870092120c24287971902227c237876707a60d8424a85610962068426683a88f2f19341a68643009215d40c3869b0f12171c3f28735031a0bca3c4c483090a1084214848f08de29623c3c2830f411a6e0c38483090a1a6c8f5931719b51a6e0c384690d364bb41a68187090a33842428477009215d43248195031a190c242878514751a6e024834d030e15d43248483032a063432184851a421a6c6408a590f0b0f5c39ec2b123c91a6eac78a5888ef3184670958f147511a6241848515e24bb456a44598ac615948bd441d829217e415543bf8fee1cd4178434d830e01242ba8649090606540c68643090a0d341df91d3091e572420e84590f2e16346904459830e1214976846f0d3628ec0c380490c9206540c68643090a2b542ba83d705860b1459f441d9a3e29746428af508de0ed469343bf8906121421a87871a3d0d360c383bf06990f4e2f6846f0cca0f160d18494877f4bb439e43b585860f5a1a6c187076906b61bc8de6830f120c0d681a1030e0d3424b842f086232fa1a9d3890aa90d360d681a1092e10842178187009215d43268483031a065c3218a2f069a54640768ac923d61e120c3c1ad034201242ba8649032a0634321835325da125c98b842f0862125423783bf074610340c38458877f0e74221931f0743327c5f28a271586560464e439f85e6372c2e24353835a06ac32f83a1083a10c4976865f035a06ac1d08049083a0e7c0d081a70aea19240ca818d0c864c5c21794f9144e32745618c9f2b1e0f5c62682b105f106b60d68049078a10bc1a9931725da15d43248195031a190c1df83a5080e0ec422c43c38456246a1dfc1ad00920f141e1835325da10bc98b84210aea19240ca818d0c860f4c1d483bf08b10f5e23183d688b3327c5618a271846118c15e83d7a5ba25521e9c04925da15d4326818d032e190c1cd8c9f1586289c076958f2a32313414291e303962a5c5f243c5878601241a992ed035a10bc2189317084215d4326818d032e190cb3f94d71586557c51343c3835a0d4c976842f086232721dfc40d0736061a1a9c1ad085e01240d68421090610c465f8a2f06a60d361a6828718aa072c12c82f886a7120c65f80490aea19340c681970c860d4a198c53d06620ea21a9d51901da2b248f58c98869b0a148d18bea835b01240d6865f06a61594a70841a835b0d340248483074e))))) (q (q (q (ReplayFast.packedGroup 6 0x1e343fa843f0c2603f41f283e11e153666955801906060c1c04483889b2b201c1d5889b075a228a6c9c4711af5364621a8cfa9b1f16842189396875715041d54d85911217841d888a087570c1418380af0755360e1818309215643241f090dc9aff06940cf81809afb573497a4d7b827e4bd26bbc305060e148429383ab119135d629a83a29ae74aacb1a48d5860a0c2408181051103220498f88d49ae33efc7e2843b1f8135ae2f091db0cd215f43c69550827304e407d81809ad315b41e44d658c4a186c3324d5d9f6a42b41f190ca9ab3072407c4d5589d613b43324d53857e249a624d5a91aa62abc1618c489aa70ad4b104d5182f251ba6a6d1a301c6466a6a5c67f2b91352632f86550bad0d9605483648b0f161c2584d47a2ca458269bd0eb1a6e3eec1f58fca9a6f0fb41f790f09a6719ec9ea43d587aa3db41f08f769a6307dc0f98d2f89f20aaa693c4cd0b420cea690c0270621347e0148310878f0c14196810b078d342e25e84b721c1341e2ad8240878f106c1e384b09a07009c67fc4b7098a522a67dc67908f2123a67cc26504c23f0a50eca2b14390d961b283a699ef14d4add4cef8cfe10c4995448d8ab6123266ed42928f932de2fb82ae995b13149db4ca380624daa640c06909f607da636d677079d30fe15a924e82c711840b14c3785024a92592c60516492fee028942a97d70fc4a414787850e1e1a0eac707039a156c06686df0d120754a25429182660a425eec559019e4d825edc41506752f4e6078a6497670b7408186d6971706941554b898cda04d4230912495c71bd437f4a51886a474a515ca5114aa474c21a8a2a94a329440e592af147129464e98a570cd22b8c1158905014a26e428283ad147229149768b012c4a2942595c5f32a8d2c0622d91e295eb00c4578c4b7273d2b8e1168a5295c307cc56fc0612b3508f62ad828f04792b262c685d4952f168c2eb4a599f6e0f8c8574a49a19e3eba500c89900392086410801c931b06f496348778b5a10da429c0d12d0d1c3e38787b48ffb3df42de8f808fc716f47b347a1a9ea06c23cbc02706224b4403b47898712592c1c74787850a2f6c2be8be28f0b1e145b182b716551e1616082b3186d192632495a08f0712ec25b84bd22d10f561ea83eb1ee11d8e25b84bd22c51d5e85490c707c63ec236ec6dd0eae337c2128a408eaf108c2148a3a8dbb28e4668842719ad0f061e091188d37168c13e4245848a09e211cc13b02f907669d181d8801f34f436e8dd71c1a351c6f284c5006209ac0ed86e70e16003c11d823d019a156c6c782651c25003e0078db11b8e34f470684c50dba375c6f2826b1a8e00c40ed86e70e1608e41478df104c2512c709400f9a7a383426286dd1bae37941358d470062076c374869b039a0b946b893af27421d5c11c800f05fe214c70081df26fa371a11ccd3d1c1a1b746eb8de5047203346c782651c2616f425a848c8eaf35c49d093af1a7a383426286dd1bae37941358d470062076c37481cd05c6195c172866110ee003c0668d8f04ca384c2e885bd17a51b7636e8de48d3734f417282e705c2379434d86dd1bae09ac5c58b01056637c412f8d471bca0b941738d8f023e277a36ecd3d05c60b946d481d304ba096c70293a11c26363c18080cf07ca00946a386af839a00c408f933e8d37379417182e505ce0b845c48b950502278203ec02502a201f2326c28113b1075e8c181d68c930ba4a54448d898a09ac26d87ab23061c1c0ed800b047d11ce35780f488d3073436e445987261d62215d2d30f3d0f068a483e122810ed606783e50ab20f021cfc60d0c8e153a1b3c13f038a11c40c0436388ba1f82177c45f25b1065e31f863d0776100c21f81958f1e1de20c6c2e70a7e1992052c2d123c901261b38485090602942438cf706ce108405280490aea1934243818d032e190c242819508da478c1cf842f086a33bc6368cfb148e0a1c1b195190b8e2b7c07387e5038a51c409f81810e6a33e415882ee873f121c052819508da478c6278367073e10c40ca846d009210ac052848708b211a41da8ac488b302942438a28876b0d9c1cf8431009202942ba864d090e06340cb864308e632a21cfc0a5090e12146514195832a0e7c02483b50857498c22c858e876b06541cf91e3014a01242ba864d090e06340cb864315a228dc6648c5d08e633321cfc367014a10c43ab419580921214321818d032a121c3248575014a0d9c238846f073e2b1423783b5085511ce143836288d302942438ca0876b0124321818d032a121c3248575014a28dc6648785199d0e7e2178cfd15be33bc5238785076a31b21b3d1d3014a01242ba8649090e120c0ca818d0c860d9c637839f08d2340c678847308f62b841da8a4888e702942438483199511a6052848709061d8a1cfc487014a120c8e98c6f009215d4324818d0c8651bc2478a4915c219fc34186791a0233fc1cf8d028857029402485750c92121c0ca818d0c8611b4215436788ee105c8e980a5009219242438195031a190c242836708e631b42348ade88ef11c4a37446999fa33bc2ba846888e701242b085650ac6105c8e980a50aea19242438195031a190c20d81a508aa11c4236842b15a10d9e1b384178cf211bc24743678c8606340ca84870c920124052836723a615d42c7867f091e11b4215841688d3) (ReplayFast.packedGroup 6 0xe2a42cc76d11a51fde45b87f70bc6231a3fbc8b70fee231c23188bc8fef22dc41788c7117a19a415e857d0c1e1fac3fb871f0e6a499441488692526216245bcd95116d1a36346804691d3164c472d54d0fc123160de9602916f22dc9318881118a478c472815a91bf19c446f48e5905e19c46cd801b002a006445e88431042117c15a88df850e536a462d263110222dc09b85e7105e116c46288c31086371445d88df10d2216415c81df2aae0a5a46fd2631102210c41482290ce20ad44058b8b10b1231644088c5117921ce4178305061221ca462c88124c6210c45b882f118a20a4337845b110204dc2f3848305b6006c00a8019060a0c1c184889d10d2234439487e1117e4c7c3b6882110fa22ec0da8e2e91a319bc1828309113a1e942c985951b7a22fa462c2b508b6220400d80150032493c39986d3247203b441048b791822206181830708f2375c1c448798776544a439c5930b2a2202430c5270a5a21ca427c393109d20be2578861118a229c23c846d0b1e23a443c882f11c9229e9a18d9890f3218446292ab11be366c00d80fd10f210bc45b484f86060c147f183e11f9920be43088c52556213c46f8dc511a20eec45388ed01da20ba476c305060e0c247f283931fb9229e43088c52556229a430c8c51bca11e46d388f110c20b146f2847911e211b44748dd31b4e23b42568303060e218428c8505071601b40b181b5105d37be27f928a9bcb0c0c18388c5071258d46ebc01924c64a040444805836a06ec402484d860a0c242c9884c9ba719ac33488ec9b9f0b3497948e3890a120c4714dcda68658d26e5c28729bd206e183830910353726163824304cd221616382850eae2212465c2bd246d21fe182830910fe4c7c4654807860a0c240828103100d21362ca8806906f213c41b884b109a36c416f85e12c6136c618283090b2616546d84dc79b360c14184938f2ae6238c98f88849b6706e433995c497130b0c5c44d9b9b3636cc40f8425115d36ce21083409b37366c21083411161369e427847b1189368e9b6963c9b3f006c00a8019102e11ec4104d9b88424e5c329830506121066a708418919f14a4467415d837204d40ae4d858bc219b43074231846254a26bed30726592e2e0389124914f006c07e48a58b4609ea450c26b10a61c243728888913f04f41534763870a023222cc3b109010f560d08496878322841e0826908b20c1c1ea90bd22a2280481c43d584d20f5422c4757848609ec13c865917150f5618280232b621d8c3748757207a0f5481a47638e9a1d043cf947d09324ed48a24757a7a656cc97f4459860a0c1c7718eeb1dea3a34261803503b61ba43a6845887830d0443d83c11d7e0d0418183091d1a09ac755825b04ba39dc45743c186820f0443d43d5896e501ca3e43c191420c14ad8889f06820c0c1828309114a0f041328757103e047c1428ff11fbe130c66e43c19156008c181830506120f043b1879f29421ce43a1873b01761a2c354868f07aa4dfc1c28db2914b0d04457489f914a0c14ad888a1113e229a500d39b28f9229e18183052b46451a44fc341116a227c1d583ad115922961a088a1060a1514116815b103e0a0486990b5096e51f496693ac91430c0c85483030682006c00a8019095a2284414815b10ce58ac0fb906503be222c451c2c723c922861a088a305020a1c43d88a1116d228e1a0881e9143006400d80152c5612b418185a3112e4ff445c8519116a1414898489f8166474c119489d8a52149c43483ab1175226ea4f80469133196432885d2912f19d4af748898992495243cc30306123e2489988659fea0f8c8ac485584c209940c2483b8ba2207632c8632900f221c98f88e688ff08b40ad43ff860a0c1cadb415b87fe056c453928111310ffe414823302b6229c00d801500320c0c1838a010a2e0e2c0ad88a7002a006c00c8a0107fe11fc04443ff82b6229c00a801b0032280428b83fe8f2b1084b0d4791857606620adc15b107617f444c869988f635ca1ffc303060e0e1a0adc7911052219416f889902b622946d186690d320ffc3ca87a70e424a4c42a47958906121c45092ed11350ffe1ff81b510390ffe3c88309060e22241d888a1026a056c45286691b4620a443282df0d32120c32783ff0dae1e5444f954f11391e561828309263e21e4081881c8f230c1c18485e31b091a664148865060a0c1c290852d0746226a1ffc82910ca0c141838093013a369c403415b9132056c4518d8f113e227434c88a107fe225c40346998cfe11b46be43ff826a120c0db882910ca024c294866b05be0c14183830923b60eecaa787910f1e1e5436c8701057a0ffc8f083ad227e0b1434c415b913220a443282df06060c1418383091b8a226c40e8487013a06d444b88071b32116c2368d9b11420e2c44e813500da03b40ad86cb0f1a1a5c8ed81031b3d225eab288969b8b0c141838d749b4f56dc44d4d9588de369a414c2231b29206e41483b110353706183830911160ec44594dbda63e21f26d9c3030612457c8ab83db225d36561108d949b6320e498f88489b4f0c1c18493ea9b4b025429382db0bce04dca5a47958f2a1b544aa881c9b470c1418485950b26367e43c931f113d36561128d949b3711e4453846d11421784955883b026a227422d801b060613fc1c28855058a01c4b3686cb0da6)) (q (ReplayFast.packedGroup 6 0x8c61818305068508a6257858f105e182c233855d04621db422c869907c611b43bf83930fee12a43378669045112a60cb882f060a0c1c25488cd1126212c475881b2b6e563c4028dc7110a056a254c01b01fa12bc2c78197105e12b425483bb11ce224442488272b1e56040ad8dc911051dfe1f1801b060a03f47f14699905e1a6423383050eda12bc2c783092286182c1c9855d046211643fb877e88b3065c183830908b11dfe184801b01fa3fbc014882f0cd20c148a183931c6e116c0cb830308da201c2f0877f087e1e343f5966b23ba1ce434594191f0d201e42580ed10351dfe3348049060a0c1c09a85e1108a205c6d8884907464c9c290937a8d330c143b684af0b1e0c248a1860b072615740cb882f060e225442883b111d604d434c476d8aba20bc2be885106120c1c0cb8895076223ac09a846707ee0f8400d869901fa23b234cc85100920c1418387f711a6239c1d595b7074a21d440a809105be06dc4188807277108c62ae8467095e163c00d830306121a643b683db04611db600d830922b60fcc07e8fee8d33006c18483f107c20fdc07e8fea8abb119c30584af0b1e0c1418383090aba1a640e292cb092a19541d1876d0726450c1ed914a8edb58d445d46998d3215760a6855d08f6182c02484af0b1e20bc6cd8305060e0c2446388c10cd215f42f0877f077622fc98f876d10fa22ec6cf82dd0b2a0a141ca94868eff01244178305060e0c248a18e37072622ec6e2876d118622fc6cf88d10efe4c9a2aec197060e0c2441b4467832e0c1c1848467101e20dc4078467105e15742be847b118d15764078467095e163c1818305060e0c242ae912d10460eec41c88bb0eda22fa41cc46708f6203a411c47b1181203e233860b095e163c1818305060e0c246bd8699226e1574896843b118223346e296348d3320bc2be8d73118d119e30584af0b1e20bc1818305060e0c2434c8467101e208c2be88512b1a117c893911b07760e4c42c88e690470c0c1849137225a10ec42584632b19203e257858f032e20bc1818895112615f422e913688cf12bc2c78197105e0c0c182830706120ec42338895111e15f42ae4699832e0c1c184869908b311644464699895e163c417801b06060c2434c912d0afa214407e883101da3f4234cc303095e163c34c8307060a15740cb882f003611b43fb88230776212c07e880f1035208e18184af003612b4254884901fa209c407c0ed1fb51fde182830706120ff43b6887f11a62114ac088228d33182c257858f032e20bc00d8305060e0c242be83e5112a0ec447583bb11ce1db446980fd109d182e257858f105e006c181830706121a6488f91230afa0f741f288c70c163f3c23d80fc8d3312bc2c78197060e0c2434c87f7229e0f6c305880f106f11d41d8888c901f12bc2c78309060e1fdc8a783db0c16366c8a9869908f6230445583bb085e22fa3fbc699095e163c417857d07e2231c23d860a8d33006c18383090d320f841fb80fd1fc91a66257858f00360c1c18486988fbb22c41dd8dc08d33453c1f180fd1fcd182e1818307061244848a683e122a911fe2ca82830b8d0d8e32c8634846303f49124197905e08c433485e3095e22dc2c782db1b360c1418487f71b261a6445e88c10afa120c22e8197263e22fc2c9963b07760d8c8ac878d0e5212243f588d10f4a182c461852109fe15520cbc699117a08c43fb8d931182117425788b7032e163c417801b002a006443e847f10420a146c1447f9b36364c460887d0b2a117424186690bc60b6c6cf82852a861f6c3ee86e10f8a2274a96847f11851a6645b86990fef20bc1188669032e366c42188471b621fdc0ad82b7102e0a1c0de94c92a851fde00d80fd032e211c25788b70b1e20bc1818309102e1fdc41c828514911fde0cb884705d220a4118882f0afa19a42f1830506124c7c42491e5090a0ac48f1845b08da08b430788370fd51a7643088cf10d5190e43c819506c508c60cb88b710a21a64463422991a637144774197905e0b6c45b87f7101e238442e8133029a0a346cd801b00320c14184884d0452190c337867111de20a40ad8dc5114e21d40e588d308da02740a588eb032e239c98f888710620a1440381b501da1a720cbc2e11b36005400c819701fe08c2426c3070612176c2f388eb08da1142114c82f05b622dc3fb880f11c221744268305060e0c2411488d307563714976887511de1db447188eb0a5223944734229905e22dc3fb880f11c22174426813310e223bc453846d11d621cc43a882904520ad440a8b8b10c521ce243813305b60c14184852d013a193c3d287290fc2239c98f8887106206d45d94871890e20bc16d88b70fee203c470885d109a366c18283090a4e193c3d286c90e5221c440a8dcd08da23ac3f088e7263e221c4188285100e55fa438c487105e22dc407884d05b6149c09981b7012a200c403883090bb0c1c184845b08be2174475480f860e0c24407845b08c2118c46b885da5ea11440ce88258ca21252407c8f1104a23c443982bd105e19a42f1813305b6217446a8871075620a44648dcb1716121c395880f0dc2028c6bb822911b9235646a81b502664a4c39386d326e259b446483ff101d23c615e882f0fee053425788b70b1e0a3400d8303061215f407e921d05ae00642568303060e08b428c822b0112) (q (ReplayFast.packedGroup 6 0x36626e2c57d08c6184a6e0c87b1b63214410f45d99f923b5c87b93810d521d0c6d890ef0bb236f61a283189b6351f476b45d99dae36c435c85d906320cf49c090f69b63008408f8319067a444c87b803327021a7c351868b0d5a1d641c990ff22d60c6c7ad91110176054c006c00d01e1369e25a91809b3f444c6cf8da70f661ed4353871d21463b5c0928289205600c4135889120fe096c7e44da7a146367c6d39117096a136c262902a9b4f367c132825d1f9241fc0918da70e361a9c76b8021194640aa6d3c28904d640aa6cfc5c121451cde1fb873723de51e21edcd9f07b63fbc1f88fd087b70f6c1ee8fda9b3f3f547fc4d9b885249e22ebcb49299e326a219c5a10866175a6ccc6692a55365607684292bbd364e31d92c49b1f19fcb3c4d83804202ecb064d7b9902495a24ec49d069d35de250849f069e00241914d738a9a46ba349c0510d252faea138393282e1d225eec4bd20652f6e2ad826b291246449e14b59965612c254ed39b0fa91da63a28769278127068d087390e0e03342ad9489097a4684476873f050a4e1a4aac26b10a523c6091922091df0cd418148d391a62b3a476d1a100524d92475c2d9012a206c0df921291cf0cf426748e5aa3e4a12471c4ab0a3523866f78554892711ec24948dd8b364bc446784050abe4f7c9fa48d7812a4a6a46ac46f24b1234eade8ab491a350044d882b7136511663fa87290fe21dec22c48cf8b36544a466c55316b1232628984b0918f1454445434d84c20d32461c58909612306014830e917f047c5ee48bd86f6529a45dcb9303b522e610a8647250922de2f694cc916b109c93f48b383be555c94948b18afa03b474048af8d0e47aa456c03b28c522ae2309624914f05242fc9333079a0aaa44ec13b02fd226e32892b0912b02b400e48938cbe19542e844df8106031226ec4df09321372448c0211bf5223e26596488b0f463c9fa4195832a1a6200ac0150b0d061e00a81868beb00542fa4143802a050a11cc015047104ee00a813a911b0054817488b802a597a443c0152cc9221600a95e891070054ad54881802a49f243fc01528ad21f600a932e90f700548fe4879802a48aa43ac015238d21ce00a917c90e300548bf401d802a0072258c015096121ae943861290d306f4b0c4867804e0c3a432c1a90cc9218e0df82f2901319b44044861899a2f6a42ec5ed2a4d216625e8bea848b0424122475388621d4a42bc385294d012e2ce804a8a73017497143658a720d92428c0151fd1213ea6b9604909b0b74a5a484b857a2a72424c4612a45211e17489c0908b06d44aa48438cda54b241ec56527f120e628b95d8906f02b4ae345f18be255f2388c2810e2120c6338952e84eb09d4397482f826e4b82414c679252d209e1068232852b071423d882283c70a540f18296904719fc24a47558eaa4de2410c80f06d9207e0ef906284e311b48f141e383c609c240dc66d2cd119de33b92bc8f9f57d43e7940c902f06fcb01481588f645d2407c46d06e1202e0d5821e90130adcb1e4195832a1f82321c59b0c85201607694588fdf4aac11947dd8bda18d23cac26b1e6d1a7633585050c19185629d821e8c27185431e86128993077c29491df0a9d12b609b85e7052e082437c872488d313e4a1c43ff802a19f47e943c18b9617343324341893a5102184c3f307c64322181c59f099d08c67c487ef0f2a21920fdc66d28160bb20adcedb1d66157c779401b899211a200cd45b05d50056118815b0036005400c962a8333497c0be4197837a47d4a2e415b8782065c21a8019095a0c0c41481f702b606640fd819706122024433965b011220f40388d8f1e863cb445781df0fb90c0e40281fb04620d040de96030e5e1cb436287c5100a19cc0fd81971b360c0c1848d8f116222bc082945d219e03b42ba858d107a22e46c985052cd622ca0ccc231044608ac0ad8199250222aa0ccc8ab100a15141ff869d0ce658d440f88671172116c0de8505058206649448dc0900b08c445a88af045a056c40f880511550f066cd83c0900f19f42e7480583f6366c44092ab117255d441e47f781fa292234cc59b10f107ee0fd83418462207a114c6290a3907ee0fd8341032e5594114434183f6065c115815b05020ffcab2867f0682006c00a80190a8a222c43d82232ace219cb3e85db031658aa19fc67d0ba10c162d1877e83f707ec1818305067e07ec21a8196895f097445243ab8cea57c20fdc1fb075620244568225075a22d220cc65b0c6907ee0cb81fb0b46229412e85d10d0219f411941fb9012219c1a0841902b621ec0cb801b095e094c00c84ad03f6222cb2d883d0112215c0ef80711e5609ac78c4419850221ea1a0c197083210d41a0441988320a0434c887a8eff19fc21a85d68edb0b340e0808724051a660cb860b848622922eec5a304fd157604992732cd912a6164944c8833228c0ad43078046226a114c22f1169065e1828309032e08a433c8307085e1062183c229110222aa0cbc2291102498c25481971176210c45e801b002a006441080fd01da23b20cbc2291102065c9318843026a12a445f8d9511c620bc00d801500320c1418383ab2b6e0e94434880b01220b7c0db8821020a4ee2254c8bd22e2065a233c5df0bba128a0cbc197060e0c2444683b1118111661dd8403031e46f2114c229115e) (ReplayFast.packedGroup 6 0x1f048d852d184920a9a966c871083548d615a8c2ea44b21e48915033a44a40cc91a83daa59321c4203803ca58f03746364ff19fe219924e4c9c913954a8e95189caa5872a041618b869b2f0ad46cb443d837a19c417981052caa164c21e8b6ea57b196c31b4d9b836a366a4e4c9dd056e2722958ca7b05862dea952c0fb00394a8e4ee82c313554a7e99c808724bd4a6e5ab82c314e5238629088e0a52f0fdc1f290e8a50b19c4176527f910a09fa8b1c13b22c549f629885331186224a93dd333079a442a908d21116e549e65ab89cd166e29ccaba8b4c96a32d5c59b8a7317122d426f3c3751bcd49ce25a8e04a4b73b2484a811f1f754956705914303823906a478e41263103de1ef80f685470a8c9465253834a01ac43947a182761e8291cc2b3057e2a92152ce290675037e15280df04a548de28885531116391430b88cca45717e4a92522185ca21cc00e81b101be09f290dd09d1e8a07f482851fd810e47d692f907ea3df12dc9b784d490d3040c43450cba4be47248e890caa3bf19c423e4885910a579a8bcd1792606004419d5191acde163a186c4b727260c322d4d19126950cb625885a90659419617285530aa2144483251db8966131489f51cd8cae198c2aa51c7898a530c9e951bf804238128d7c65327e146ae252833aa3330b5c12182aea30350dca13517f803e38128bed6711a4145c61009060a2df0b0492451659c1604f48a1416982d20a6c16b51639bde0b5a8b0cf2d03fe3cea8afc4a70b1d456e1b8844b071d22fe01088be8767509c1c983b2a2b3030c64688ad10c1452e80d90b921861eb6274805707261eb4a13514789f207d2550d14722962a8415d8ac0a2af3a5c1008e5c80370bf400d515583e625a45705153840607fc7975151a2a2080c0fe9056a2a3428c100904aa29f0954885514d84aa09f28a5c2b305822aca8a4c8d113851e163c28c17057631a28a3c2bf058a0ae46105145807a04ea8a1d14318b60aec60a514385820acc6174bef97de28cc4fb8283142d450630e84ed0a392fbe9d38281050e2fba89fd3bb000144de51a8a17136a2e245175133a6ee2fdcb008a1897ef2fdc9ba513189de0e9a7e8c5ab04f91b1e08186c7264539967328fd0a25f566416b429d80ca0a7276ec11f07ee0fd476e4ee1823e3bec1f98ee0a24f0e3c2369414a24713f425843c7a8ea0f1c9a245c98cde17227f2c2af0be63f92890c65f0caa174a88fc2e30cca3fce8df8ff2a2231964888511b819a156c3f491911a0d44668d58ae08b9f222c2e751179aaa146214fc4f9053d444627e85aaa21717e4a6550ff84aa37bc1574e1589863852878d59f0119036e0a081b101b60aba875c05d059a07ca4b4c01112d1432e456833a853f0a7c0fa50c7acee482a1acc359074d3dde7b985bd1eed42d6b13959ca0ff07040bf50658c3a418e2d58664a07b22b419a50398b460eaa81ac3f307b540ce1ed83f7244940be2768ff38be612c27f8d29f0b5212c27f7c6691155361e6c38c90865b0cb42674feba87a011a7f4d38509f9094612882af1fcb17dc2584fdf84a20abc2fc83c89e1f0b9c44791ca9c5b38b473f81231ded351e9908d469ccb3c3c72981231cc93f767b185bd1ec13f561f183f71ee13f4eb3b93f89e173c2c78b83e11e193f467878e5a9f9f3d142dd8f4897ef2fdc1428bd69f9b4c34a0a4fc19e9a3c1c1fa8f469f5f03c4a2180009f133e247cbcf9707e60fd48584f97a1560fdc86e4f89a32a3ea47b6c3f11f653d4e7d990dd07ca43222d5c5ab0b4e12c27a8c5f50287050c22b49ff8b2a27fa795c4292a853c6627884b092d3005c0894805922e25a440289669dd70b9c31385152cee12c2771c40d0b5d3b6e1628a249c4f389c712c1251c4938fe0b3955a882b00ec20a4c1d957a0ae460e4b919c7e2e4488a85bf22112e462de85c1221927c65c8828113e13a362de90f09ca314742f484b09c9f50fc3d745d98bb2428a723c67d1186391644585d09c8701c455a4e4181f621f271fd0a5214216ec84e448d8b7a12d42464e3d8686103c1a34e378b5e359271ac2ad0bee2d62718cf97023e4132717c6330cb20eaa70bc05b0111361e6c38be29aa7354c70b4e2d824a047c7f94e2b823e39da713ce7502463b4267cc125023e33e2712c11f1f85388e75a95f3213917662ec91129b3f367c88546338b1a19d43194e21a1c6436c1fa8fb69c3f07b45ac4e1d834e06840c04e1b8cb219442e84e0b9c36382c55a4e1b85820afc567417582ea05ac0d84e199c320b0415f8aee9aa70b046a94e1998fe0b1455d4e17922e0b144b74e1580523822709c281189937ce56582bf18ad0ece6f983b29c2313148104e0f8c4259ba706c3fd0d41382e1628c5a9c1312dca454e07896e4fec6904e05806213149de4e039ea60e4c7a84ba3974627941438bb69c03222c9fe4c8d818603040d84c73925a24a4141893a88a317d422847f982461fe2607c0db02252f4e6078c8d17a52ff6639828117f937fe2d095329bf70a1c5144865989e0eb462b44f789ee0dc2227c44f10c937d6304849a8ff309ac3fc47698bea115a07bc0cf02a600943b486b701ed37c645b814a88e7009423993e09bdf05146f2c1410039105620a92c29baf1244247819f26812fde140828717ed374e43e80c49b9b02ec76c4dc9a5f6496c8de4dc788c6)))) (q (q (ReplayFast.packedGroup 6 0x714045805b1f2e1a0c6268b49193a4c5c93192cb192a326464f845b0afa178416081fa9f2f1a0c1a3842f239a481a67bccf70d06155429887ff255608bc2a2822d1f2e203c893944d1a0650bc874892e9f2f1a0c2aa8531239a226c93492ab045e151403694390112017c1c3846d08f2034c5a8943f1f2d33de34185550a621ffc955822f068e0d0c2178cf70022026c40752b388f24acaa67ce3f130153360e294cb886e125a602cc05050231f2a64c98712c60a1c4804e09801e34f47048df8a9873df4a60cf811e4e123479b4e439c862582a5cc3a71bca02b419c54b593ba55045a354b198d22fe41408a42a95726ac1408a6ca7534ea447a54a996720a0458d4e1189863842303d4eb21c6181c86d549f98b628d41408bf0a9370b044e1543da4fa5ae29d4d3a912594136a9889cc9c27384c5f24f97a85250f40ff904c8b0f161ca0c4f6d9f2e3ea47b68fb8a92f25ec14388fea91701c4423c847152a26cc1428abea90f340c4b8544da89a3d22929c27b04f216ac0d584ef24a551de54e96171e9d51d616282bf1b0d0a960458011054938265008d44861b382418680290b7a3f2a99bced5205243b47e3811f266d515e496893b050e23d2703ceb70062403a681d4571a065132578d47528ee2bc475b900f2162007c9394af19c0e2bc42628e86a8ef3b0c8568d0b294151d67a48e5b15e23cf2a31c553053e223c8bc4d0381763adc6818e869dc714749c593950f0a35543ab8ee2a8b308bc2a28d5328ae5164a26ce5b1e7a008ca265459817607f474a544da89a3c72a2bcec301763d22a26c4c51e92382479e5443a156436476093df202d51065d281df182d455e69e800f1bd2340c6b650ffa1fe0b5a874d43d0402413218ad0e9153a455c100801f20c2400c82d939b0629447e267911ea6c74d94133515ba26609ec12388789c7b0d0c8e6822f240e22b471e915b036144b61c59363225a0ab2607cc0f29e550fea59850f225d50aea5589d28f0b1e14a4b50e9a22643bc357ced7140240aa180d0e91f763b2480f8301019e1aba826d055209a50ac800543da1be42bc80d942ba77a33faa14d0a11d6a425480693df804633fa903c555068622b467b434186220d0470450cda23e196498a47db8fb6170a52cca5921992a767a78f591e3e2a7472e4a09a7be289415d8a08a293481c26c4a15ac9a37fa468c8d12292289415a8a1484eb09d44625417939a2d3c2128b4ca53b0eb44e85217a42e4a749005413947e502e48083ad146d501e569807112fd50060e49610a4d31a0c93453fd82f2023a9fdc385011d4fd617b829f0cc93c3e197803c83df07bc10f46159e1e1852227c44f03610fae1f58fa907de42c29f8c68f0a9a13729f6d61d066651b4266827ea7d74f6ca4d86e8a7cf4e6c3cf53e18a824f8220ac27b082a09e29f0c0af043d4e360f6938ca7bf0b041598a14a7ab199444785aea78716ac13d53c1896e12ec86f53bd804600a473943eb87d60fb47dc51618a0a29a28a8d15122c23d2a069c0fd285e03540698c8d01114eee518850514694ee6a688c6484a753bc12953b7829622b29dac05d011939961018e64a75f0b043e753a7a88603ca9ccc5050cd622aa187c30f0e86002c9cc4fcf9f9e3d3227ac21b09e94e9643f91e6a7433b043018ec4a73f028c91d46858d0a51326f2c87f074536ee15482ab03d63792554c4ab0a3107966dd8aa903ca31fa9bdd37b0671449e893838a9b7736ec554539790f6087a9c9c963075a31729c6c8510c2930060818c0086bb0d7400e538798c228642138c668f331e643e94f959f2a3e147de87ad1f7d4e0670c8b75167a0b0c53c537f999225fc1d68cd4a6f747a444753778a8256ea9bad3e30c754dbe3348162a6db154c8c845fb8a2617ec46652fd834a4bf29b5c67f29a61252128c14104a14da6b2882528d830eec36051118cbe44429b2d4ef00393076a768c1d2c1d4d8698f851ea06b14cc2675033887a2db21edd03307b60fd481a4a978cfe2a5a9abcd550c2e1462227c44f258d4d3e33a85d0a26b11b49fb4ff7a9723fdc89a534b88860f2a8b3c2e50b4635527fbd4b91fee0fcc8b353458cea391294dd29b166d418e17290628463482c11849c187ee27029a1c2a1274a094a9a0c25504f101ee304815700f54cfe4619120901f203c1c7533d88da47a299cc2c318292aa65548aef056e2aea998c87f07511136226844507114cbe2c9954ea26b44ec1fa9134909706d4076846310954c7e3108d550a3522d633888b4a60f16ac44045a784f6169c2c752fd833e05f26cac1b51b2935ce2598d7291d7121c47548bf87ca22fa45ac2871169116622e84589c7f06f497e46c1836a1b02460c22f1c7d1cde014873688ff19c423f482187e6230226fc09f09bd093627d88208213042412648d58cf2235206fc56f01bd218601d88608abb06dc2ae4da3836e368a357c0210d5d07660e681d887af06d41eb442b804610aa97ec4232ca94bd60a096608d8304143604db388c236ca5c5c2bf1715237e21488de9ad7117c6b55291857a4a42979cc6718d215f462f52eb898a4042970d2c316894ac69588b3ea2b74cec058430f80524d94187480f901e0e2a410c069104144b68ad838aa06b0f7c81a912c8e9719a43a552dd8b5609fa96cccc7146a0a1c62d52d7850e0a0c50352d3a7c2) (ReplayFast.packedGroup 6 0x142a681d18f11112d4632c865f0cc23fc2592cb6b16760adc5964a9da48244a47f683e11fad24567858fd51ebe3d8a477d2392af62ada468c1f5190207cc25580172a49219e0a4841d049248aa430c031098a45222b3d37b0022004c9db44bfa642080c5c8444d8b7e17047bf43b186c216aa152c26b16490a8e01480231ce909365f28c4d050632720b6d10b19020ec202dc68302da0a94151824d09fe016c11784bf089a0ac42b393172596116c11682610ba2168ca4f8971144e313464c81bb2511159e126816d054a12fc2268683045a0b5c28e825509e232dc88588d0897f1a0c2888e45246e08a41e2444d8d0605b402d824d05460a948f2851d22ce384c513430d8b425392152c16d049a1a0c2898e4504c205b412686830a26391428b82a505ca22942ee8567033e232443c84950606223c3ab933c854b09340b682a32556144c1178e010862016c28b888b0d0639141528551061a0994112857509fe391c12e844d097e12541c481b3033a068c64088cd054e176c972949f209a390c336860d250e599a25fc2a32556145c289888b08b612fc705904c897f13fc1178e09293e41344668e430bb6516c945444da556145c112868310c212541c4819d0346320446682a723d2113497284be90c311b4b1984bf1c162d422fdc5fb293626ca2fdc2bf1db512fe90c8a9c861b08bc044809b1c8e38a447742a58a2e0b848f291e3119a11b42b182c70bf50a8e21a834682db093402d8683045a05b4151830d0a3a0a9427684f1097e2454ae444bfa1fe2fbc18ac10d26810c360b6824d0aa208b402d86830a22349c5f742a5854605b41268551045a016c341822f054a2fbc3ab94cd06290a960b6822d10ce016a151c16d049a08b402d86830a262fbcb0e85ab04fe067ca65416d849a15441a3842f06860a8c68181c524c64b2c9ca851d09de34dc17282a502da22b419d83a703564d02152c22f0d06016c116824d0aa20d1c21783430546340ca38926325964e549c59389079214742768d3705ca2334152822522f2433427781c51ade0e9c25f88611ed61514a648ee301763b247448ed51cee131418644bf8f0a12fa6b7c1a7035605f412d82789a6f0a8c116913300b5340e151824d06860d1c2178225045a016c681914122660b94832946321fe095401d82789a070a8c1268551045a016c34191331a061444693d0630b56186cabb827e9a071a0c02d824d045a0d1c2178343054644cc2a88225045e4e5428e917909da0c54a0182ad11a31204ae6431585ca464404783151a060b9412290c701fa2342681cb39139e29d45b18b5b2b1e2d82468d4071cee02eca64431585ca46441728245218e03f4a3b81e5062a2342530c285179912fe6b78d02854709341a18347085e1544112822d09fe016c341822f2556145c28982a305620b5c12f825504c20b8ca31910b0a164f0c47c8649108e01c40db820b0df61be436986b50e620c0422d83db21d2206c92486711a350c060db816102be064409a80bf0ea2047c53042a3849a144c28b8551044a08b402d868306020b9483185ab26da09ec13f948104b60a8c0d2819f035612541c2837900d64d8a180c51725560d0c1a3842f0aa21a0c11788f90c92211c03894751c124db469383011e9e3c7c7ac8a011cb90c06704822f0a8a0224069809b009a005c71490c706760f6c18084bf061a4cda693ce09070a11b4681c50b28ed215e20693d4862b38ac785424da87a0934116805b0d0615548d7915a849b0894116885700b61a0c955838b1072226c2aa87ff235e0e3c1268531101e0044033942f21fe44b46818bef295a2454972827b062a097469b4d038d061ffc1a3848b1c792bc619a8d2729c9245621b8867ac3a2fba42bc6830aaa46bc02d822d10ae49f48ad48578d06155429892690ffe46bc2998857287208b48e6889b00da016c11792ab0136022419b805f070e11b423c80d316a244dca1f8e0b0bb2496c7ca84bb1a3e047c39d8ed51d961a3c8d3485780b608bc1a38435085e0d0c19d8011110208b4899875fa556022206ad143166e2ca415b8b5680b7016c42b822f0a8a340c116890112e2258c1a38435085e3e5c4c3405b90ae016c27f8683045e151495585170a26340c1db875f0e7608b406a892f11fe24644be89611c16574c17594290e5a09843e28e4510ce37144bd40d58a8a215c68183b70ebe1cec8ab805b0aa2145c3418347086a10bc1a1936d10ce0354524850b2cee113444788c881ab215c11792ab00b6145c2a28d03044a08b4289825b285e097c07e81f7285203541539459122a24f2433d44d10ce381c578485780b61a0c11785451c32023c93192cb272a215ca1491e50f0a52642a890cc9c33016c34185452556145c2898385091e478c2108e191c8a10d493c8e0b04c250a270cc68300b60e142478421092a068c0ce81b30a8a510c8f1822f255608940448551002e38a48198e189f13382c94d4e198aa20e1428b806d09fe034c9b692791c163e2470c8c50a0671544210837d070a145c955806d09fe1a0c21780d326da431c524845321d238645b98b0913a640cc5b24e199c32082c91882eaa1d32aec63c846118fd33de48e899108c2265a02dd43d19ee016c874822f0a8a521a874c22d19ee08bc2a28347085e340c4b1898712023e5ea67897e80b708b467b822f011e)) (q (ReplayFast.packedGroup 6 0x195432f842f12914d0eab28a51046535f66be92648c9b2d0c117864d16414af63368610a4ab195495e48e585b6024c47243d1acee3fc41e8440f881e49529a0cc9b12e20eb4649533d833a115a785c0211e151c464a9896f13521c4448753399962328665083ad12e945c68b89112a66f011488e93d0a663021c06944f989f207da97ad42f1a61060e19b834282e307040c180fb02e14b0eab2936aa5830e0c1c08638a5370e0cb05524180ba4b12817d627283a40ba197c32f248106660e08198a0a74a6c2fd8429157f414c64882c5157d4a6e970842925450cde19b842f06754a2eb13941d1fc947161f78a548997132c8e25287959a316465f8b89198d49e662b8acb197a2e246625269867a0f4a92ac03b0225491e2a68e049af7005c1249420983335ec8854b2d99da14146744ab9aa8a2d0a553cb2d18322a9c1598ab898330ae415f8c1890bb2174b138768a48321c4ada5239804249ca91bc40b27f148d606682fc8e2b1c545a342fd85fa00cca8049f7a9224f4a083cbe9145a041c4fb4569898a076a1d8c3b12221104620884cd0ad216ba43ed4a509b505c643e81709c6f238c9c88e36a45719142e24d2fa47634bc57052218a9a3dca90cc0311d69481e12492f4a1673eac85d83e5216547a602896829c9f12cc2a68e4f234d473630b862127a9426e84d90a507c242528d5d3c51bd9420e85583091f6540c6841913d227240c424690aea31f395472c848d1cd945e67448ed91d6a1234751517580ce0db28b3c25f0c712cb659d8a77056a2cb220fcb51083d44ee3c19167227612e489c5167896612d489e5159a5ca48347c45149a25a5072886c1f303ea00448d55103843e4f84ad64695897a1a5287dc03d22c5416632c865126ad414e96182c1057e2bfa7f7c15308d53f7ea1b93d880cb06c4a7780649a1f1dec99a94fc929f16544a749ff8c8a1d2a378c59313fd1ae637886b898f3346c52b94fd1a1d2aee63e8c7f12ca31e47f78aba9faf01c457f40fda94603f27a8c933122224a449e893b2b0223d242bc4ed10ae3552770d45b13653b76ad38a1a9c8f0f7c8534015802a222c0c643a5867a0e9271fc6531c8d248622e89208beb199426785f49c3f443488183e51f85382e031933097fb291452983ad12092f665ec8bfc90d319c4434406580ca4d0a070c3cd01c137361438e3e815b02b4960430d8cfe0c32699c66d2ccd07be05381ee98930b2c699443d850e10f246ec10711b9078e32281e2964b19a4a714a47856249522aec2df0ab924ae76e8ee091e3387c71a48e787da23c2434c4292b21198633091588a4b0a0443440e181c23f7a125c24b1b75148e29185250dbd0d8e05591d3220e0d8c0558cfb092206848a4432b86560d621b1c0ab220e0dfc1a340ab8156441c33c84790c6a21d420c92af0fba06841b191e324c6239c11983430652087ca0a850f0711202ea3a8846848f091c2d5827f10f6202a321cec707ba3af2055c42f220e108427f91e5283a556c28c82332c4e2aa48a48db121f64f8427781a70342472c055824506fe0e0c7a88e35092a04e41e48667148e27ec5d48643154241641ee909a8c872c944958929126a24f43218936964b373462483ad16492ea685f90b720a61eb480b49fb93f62ea2523c1e5148e33dc8134dcd9b9a291e705912719e222ac71549fb91f22f4c3a883ad17b257044fd8a47148a190c5274bd9850e2f625d4c8f917a60eb45fe8a4c93e327c45d4432b86563f5a7bdc4192ab53dbe8a2815702aa3c1a6e6cf5507ba3732788cf111ef60f947b74d37849634da8adc359067541667a690a503fa41628a4d1490465455e405827ea2935074aad821ea28b3e9c84f81531e7542c68b990b0a283461c1a348ef91de491a746ce8d21d944b6278956b2519449e8938932a2534dd49f0512796ca0eb45b85107a30e0d1c8c391e527224fa4aa4842f21f70d0c67582328fbb19e423787dca1e745d48bb9145030543a62de8da696a3194c5a84837821a20da817d02f0559433621a8d4a9ed7192c3e74f559d9e02ec7aa4f5787460e9432a8f6a9da73d5c05d8ed299d7472c10f4ccf99d60eb466750c7a726319282fd585156d348e69483bb1a45409e87990fb20be1eb48134dcd9b9a3d7283fc3a7074a14f419c4ee3886a3b8c1d3506592322b2c1d68ac4a07b0f641f79106a067109c2c9810527e61012673c45f19cd35bea04813f1add33361d68ccc889f102c204844e9faf02a41d44f9788f641fa1acc01d01520d622b5c4cd0ad53e560e2817c9c13517c81e4d098cf249624d0c8ad1c11266e69683ad1a111b064d0899b124a1b044864f6b83421252058c883244100e601c80b09ebf21c40b84f0ba74e011a2e7c67f0b9d3b8e0d080f89adf483ca0484a70ed133c66788991075a3442469c8d31ade4ce414682bd11a53b6e62b8cc505862b2a3d2c5290f4922561cd8342815302a444a44198caa1062723c655099d0d8e32983629c7b259448e82b512b507ee15b81fa9c572bac48e83ad15b938a6203850a9ad317b46b44e1982a23de2709c97d198a0eb46554e0b9a3233d41d6899699c70eb463a4ccb9996338c1d689829c1310d421883349c0f59dc9074dc1ab1253f26b7d23518b515b6a0195cf05520a9c2b694e888a704fc2294d3784923702693c38907361e222a1c3c90a86) (q (ReplayFast.packedGroup 6 0x9ac06688ba8d0b3e6480280b300861aa43da900521d241aa313c15103cd14761ba851a87a3049400042b58b464d3a13ac0bb0f26503cb404075a1223acc03a909304ea3ce4805829f803e12cc05d924684eb09d414f86ea84eb402c13a8075210208bc059909320f608ac8488eb309661314500854d234a421489f87ab233e460c846863927a618241408c8e84eb09d47d2829f80ea0a7a13ac27500ea424c15a82332122402c1068eb3061f13149ed91830f56469215ac25f23c909d603a82751f4a0a7e849907b1d66008408f9091201613140188047223a469214ed18700b509d603a825f210209d404793fd29321a14b3d889f0f0909d612f908100ea424c6ef827502ca05bc0bc80fb010a423400e8609115a421c02d837721121394727909084eb08b403a909304be4204287904903fe079c70b82a700ea424c12f908103fe09d48cf92c1211a182441982b5168d09d603a9093210207fc2738545210a12ec84885090f7e1d04a3e8eb280eb01d479c907b20163acc8488a011b6a421207bc3f300420c3c4104075a0f603dc824807503fa42043758eb3023e02ec84880010d461aa435687431b0642343a3947d21090766317837f0a3d01d683d827500ea3acc848900b1402421414e86eb03b208cc10693db0dd21a9c05d804283b30b4c168851f03ce0dfc0ec429da0f609d4759909120162804842807501ee42041338747211a3dec0ab81e701f636c4107d1e5046501d613a80f7209201b483d8de11bba08ac1118eb32122402c03a8267041e079c0e080fb1ba5083e8408157211a1d1c500908480eb00c400f80b3009e073c15886eb023e010c40c89d91396271434f86a3041e1a2435680c9019601d40dc9213249d09d613a80f700da494a13ac22d045e0a7433e85511d6609d405d8930853b08bc83d8c7301763aca0ecc153211903de27888c321020a7407b9303284208949ff941c81ef3acc80580312122131446190810dd613c414e801f1bbe013400b806921120bfc07b820d044a086c9f581d90a36507484280cf06fe189c30e922707a103de0349089002e230c84086eb09e20a746ef928d053e4ffc28c851d00b6154c2a8837f211a115c07b83d187a2422a461ceb309e241ec15890912786230c02688c9229244b4117822d0aa6154428e8275122302ec47c48c9a0163acc00f820d044a4f6c9f5851b0dd242141bf86b1211a055ca2448c3856213c49819421044a146ca0e920d033a4aba432c377062d1936117864c906b139c272906c906713fc304863916692076329881c817f06fc05f4807a72e08ca3d1d2370361106632f866308324c7c92a478f969624bc1d68b528e9719f413a46ef832202dc0af463f95da346c9cc8d128bef0b1c0a545999c623a62243c88b0efd106e09a91d887ab14dcaad435390ca2582193c445258d079e4d58a7307aa0ba42fb81e714d60c9c53d848714a20d4c3a58a8086a71a1c170966f06a6478a1eaca7314e21e3c1938a7b0bee15d43b78a810dde244433f8487086a0f5440b886314fe19b4b4885550c522a0a1eac32714f617dc2ba8a710ede2a0421a841b07aa0414397877b080a0c741a243d58f1e079c535832714f617dc2ba876f15021bbc4888093037a0b7c0828485106a20cc31f864b0b32166c431872f0e661cac362819b0dfa131c10a805507aa06f4082945d24ce032c01f804127464bfa3c7c32714f617dc2ba876f150252ac2d1877f14e51dbe0de84270b260a1c6d545f7864e29ec2fb8a8114f2079c5358dcd14e208b43a5ca7f0a5236ba377d56514e517de5398533886a175213ac5d10aaa16742cf88c883cf0c9c53d822114e2079c6e68a7883cf29cc54084350a66088c4888221064e29ec3bf85d5152e16442cf8a6d150229c410681050b1a230c53c84e1084a434c75f803f0bee0a340f6905103ce1bbc372868f28c209d426e45f7950629c453782d7056e4272299ca73044229c414394ab060a2a0220dc32714f60f562128a78864f0c9c54084870862168433f80f9034647cc332432787aa29fc3418a73085e4cac48881bb090e0c9c8e98497091e29c40cf81a308b619c414382f30e5e1cb43ef87c514ea33ec236853314f22a0c53e8591108615f420d866514de59acb3b8c6d0bee13fc00b94a31a0a203a299d1d314e20a1c3c743d58a6629d2193c42f064e1dbc1ea83a88a671d2c53685950a6629c414388c50e5e1f7c539842f0f1f33ec5418f2b14f11d2e539842f0b5a4bdc088919b14ee0eb448883d314ea11b4ae7827c8a67575c539448794e619544d5853314f2121c488932b085e4dac53d41938b2617841dd93270ef21dec3c787a3032646f2243c48725ce29fa243ca7914ea201c2368a7d08f226ac403845b0a6610a429b8a6b05be252453b84870a422a0c334857d0bc21d2c53881cb23f629ec2c983bb283d1d2e541822f122206ec29b85310cb60a1c6d5874b0b2a0ac415b8a6d14de090ca4248078a6626ac32a91e3091e29c42178dcd14f514ce32f8a81268610d429885331186201a9a1ca7f1502559448892e792920eb453b4949929226ac29a8a7f14f64b9c9a18a80a6d737349b553438a4229e46e68daea5cf14d42a0934292930c9c4a44daf8b2612143378a7123c6116c53c91e5056236bc1638a8314de15f42f1934925cd4dae1158a709293) (ReplayFast.packedGroup 6 0x3d543608c8307be35c41d68c6e8d8349149088d23075a19cc6808a4d2b0e2b920c6c575084220142c584b1031a164492286c0980f3c44603828b07be3dc2603c3dd07ea3c3253bceef1cf60a2c1ee8e78895b33c47159127095a0064395872d0e3e1bd4936820900e2256a321c6350562508400b83cb285e480427881f50c76597453d81dd09fe086c8318be1180e190c10392310031190e0f391271ea6190c53b845f017624da603c4ad1ea6190c53b80bb100b201447e44ad99e238ac8938c1b12ca01c42564be18c922f4c42388f9040e01c437b86fb0de61be43bd86d30d6a1c7c3988301249a2a043a8845f24da0eb461c4a81990a322463e869917c10e2633c936707120dd46408343111e3c64540821b2ced2a069b3867907120dd41a1888f06fa01a4957819d08f20e8469382cf242d0e2623c91e314f608cc593847914f6301c1c4833d255e06840cf81eb1502303601e801c95034abc0ce8a80980f498c2874bfb8bde59749009644964f33eca0e4adf8bde0b3c1a686349503005c6bd93ff284129ee1118a7a94ff565c19b4a7d9ede45147a381511f6529ee98284f124762f52539d51123c9298e33a8015268925c68f2822b256a2d244b882b10596308c110822d175a326c417967f1931282653f851e8f2319ac3c8475f90ea3fc22fbc2d10bed1d361588185270110f65b289d3167a2c245b9843d16d91c6614081968dd71e4450646aba8a6480442e838c885712dc215428b85163f6c7408ffd1f2228047dc428b9d023ff45048f1714c63ffc7dc801f0ebe14747f38f9100a200c4355874d1fea17040928ca30d3e1a9435191830e321ab49e993db051609ac10682e90dd608cc7e580b3057e01da3a6d4331fc61ba6028801f0176114ca5d46ab94123c5c5318fff1f223ff47dc86ab1fc61d343a3833d1ff23c5c00f86e90dd63f2c0c2815714e51d367fe8ff50baa170409289da8dd309ac9e986e90d4e50cc6518ff48d573e443af851d1fce1aac7e586eb04d64f4c374874d284d1aae3af851d1fce3e44b03801f0d562fec3a38ff894c73ff42598a091e2e007c05d854d1c0a3e42474c8e9195928265318a091ff9298e7fe8fb91f22461c262838306ee0e047ff8fe71ff212cc8d284e50f561ebc8c187bb27a6141c135860914f510aea50800908551d7e02d8e810ebe3c5c5408f9d14fa3ffc2a2822519023f9c7fe8f911f7212cc53182031f961bac541c26b238d1d7e5408f9d045e01743af949895033e44740803115023c5c53e8fff0a8a3ff47dc84b328461eac3d791830f764f4c13586eb1f9607fc8d9916b1fcd2a0653e8fff04ea3a0253eca8114fa3c5a540cffd1d02007c117854501763e4401884c5008a1a7c35491830f6a076c26e822d04d216c447c8fb894ff498c0474a7b8dd63f2a53cc26b00e9298e0288a630d6646da531cf91098a1ed48d24a098a9a36d47ff49fb8176531a4e4cfb5004a3d2226cc4b509ba13649d685bd25d5221e05d92728fdf00f46f747a1834e06840bf449d830a079a229c7450d1600cc1c9849d0645102e9f09641220505e632d917b28d103f607e8d5104be47940bc42ab94f2298a0bcc2ab011605e43f743c5a296415a086c10d04f10aae12f91e502f208cc042829c82f3059412d825f04ca0f14045888723da0aac0bc840b1126087c900965d08a5197632e90b121b9197632e90c907c242aa32ed17307ba429a29bcc07050231fa229c387086a0c62205c1e502ca05bc07d83c5003a089412d825f04ca022c44381b110e247b415588ad10e603fc106842102f2039c21b836324c647948f5930d0686199c8b58d6f08a627ec3038049081614dc32e87639412272232ec197192230844b78c8b18ea2f8c0dd8da48a6f34646478a671a5a3734692440b9d6a429485090a3201a45b425c94c4878b221c02e83c50cb6087a1e2c05d110e087c02e801102de07940b288870362096c132865f0caa14dca27827b0f42102c2b9880683cb0f1454081e5285e1d8a0f2c3c52c3e2a0453f825f001e099432e82e305ca0b849ee8a7b154207948d5934d0c9129ee1e2961f14fe097c00782651bfa37dc1f08a7a878b195c1e24a818cae068c0bc849494f729fc00784bd02f229ec13282e305c24d349a880b31502355c6a28d4f1a852a068d48d3c94ff195c0d1849502f20e04aca4a7d9b6a016a53dc22f26a6068c32b822f092a05e49fd46078c0e429484f8603214529e66958285181929de7a183dd1e9929d68c493d294e300a45934a6f845e4eec4e64a6da36201449af4a6b8632016a4d5c3c901c212ac91d4949a25644f41f28fd88cf706940d49118838f19ec0e348c9a43240322dcc4bd0b05071e0e382f88a9f45544648def181e34c228ec4ef0a3913269be806926c90aee02485050cde14a415d85e30a9e16e426447918a5214143c847c7903207ac121865f0cb6558a2a7c5e30cde4d243e387eb0a9e16f43064931896221ec0f748e9a23a328a464c96915bd230e2ac944689070b6c22f85e7090623a245dd6530db920ce08281b508be106c076925089db05e406942298c5208a49c5939509d64e2427683c09043316c62a936f156913b62768e509033005c0f58db08d0b3a6c8028685209e096c822826520da12348354685a09e3e6480280310166010c34f91830e0e1a14836825d208a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2a8a4fbc071159526364a08071150d23b64ba8cb1184e32bc4178bb08e2b2a8438a48e9837a30da38ac1e71b2e1c5243ec53b267d213632c8ff28f4b06d4a7d478b846a15d41334737850e56fa34ac1b914311a462c584b08c87003c203883c885b0ddcb4e40038c863eec8c38fc70c7a3f243218fbb1cea1a44001833d1f7a00cc8d387ab0f661a2c35393bf1f7e0ddc6b08f08800718f47e4854d0c863eec7d38e7509663f0c71285c12d0a1eac3d987af0e8a1a9c3c587bb000202ec784837707023e147df8fc511d213940018507085a11741a846918c860c647dd467787e20a2a239c4731f76190e3218e7488e719dc73a80b30c7a3f247d38fc71f0a12cc2a691db284611cc71287ab1e120cf43458fbd277e45ac7df4677845e18f47e48fc70a9a326c518822b18ae3e9c14394d51986198e44285dc8c7b18f473a4657872625cc5a58071158918f631e8f091b6a3eec321cfc71f4e28047c2463d9f8e3e14239c0311f4e007c05d80450d3e1aa48c187b527a643a4135828b04ba3e7a220c3ad26f110fea5b867685cb11842f0813503721ccc39686d30e521f140ae815f088210fc95e80cf0a0a11ca171c63d0c190b86a038b5a851f0b7c3d241ff83fe4f244fe8283143907fe6028a5483cb16f414541e1931a51720e9c54d284506be17f80510d21068e5ec8edd1499003e0078657034612543a386570cc615540d18657092a003c0d79351233e2f520d4c03104e905f632195d31dc1003e0d48d57035205f40078d4304be34e469e826104aa357c6a083f717b506a602d81a926a201b48e441a982fa016c9a8800f03a606a46c08dd91bd207941308d9d1c9a047c5ee41a9816634f401880230c9a011434f86a923061d0c9e98d3d04c2097c0d48a791bd906a68d085bd1b1505f60be800f1a7a0b8c17282e126ce016c9a880b3035207846ab8d451a8634fc25b84c503fa074c69a8d4103ca09ac1478d39179a27d4066828704761c3c26d41e1801e05f402d9351016606a49b382fb1a7a0734011803103fe37a46e18de3292607f40f0804503a635b434f8dd503ca4e7434441ff801e05f49b3805b26a202cc69e81a9140237e46e881fd03a636040f281fe8c9b00c401184b7098a21f20ffcd3d05c60b946fc864d1ba106a69b38d3d05c60b9417081a903fe37e46e88de90c924d34132825d0c9b36746ec811f04d635e20ffc7371a7906a669e82e305ca0b846a28d431a7e19249a6825d1a8209ac1478b1482fb068c0d482e505c2213402d9351016607fc4768d451a861924326934d00da09940be86271a71193617082e511da350c326800f03a6153434a48ed816634f40078737896e531a34acd3d098a12dc17282e11ab637ac34a86490b6229d20ffc00f1a7a1cdc0e981ff1ab61a5401182e7806227da0ffc4b71a7a0b8c17394c71a6a35149ad81ff1a7d1cde25b8d3d0e6e080ca638d4490f312dc690484d9c96003c69e805b1aae4d443f6c0310166568a39bcd3d1ab628046f546959a7a38cc6ed45bb819a03c22c0ce0110f20f02297c407275503ee00980fb1139138e08f88ec852f00c444885bb052d130601885bb2d020a5e88e8da684230fdc25e92a8805b12e42ad80210d2a468440086010bfe1ce43a1873b0d7e00b2029c3130e761a3c39f87c30b02127c8ff402d8e6e2f740da8707291a04cca44855b019a07441fb802905f61fb4108829709ce1b7c0168bb309822132016c02d00a61a22108c59505ba040c06681d100520bec39187270e421c4c3ef819b0f4e5114a7880970982151c27182110a5d1f062a680bb25a5143619e90f680fb080c27280510a1a1f0403e4c739df60dcc7764c6f98de05540a98f5898df38648874c01820a300261cd29724392ece5d987e529e130860dc8da08d2b1a54a3c4c1d80664cda60dc4b70fa9303e9008c81083a3f325fdccf7124e117c4d147d58b0648fc3ea4be19cfe3ac478087371dbd2d469318ac28f13562c3c44ae3a8222b8c1044b27826a4ab2572c2e50b5a1f3231ec63d24551ba601986e8954f12c443a8d550c6d291e00892c8878f12ac1e3467b834e19ea276c1e509d9106e22f841a81b70b8c06d48dd83924b0a27cc4f924e912b633c84ac8283050496841ef8a7607ba468c8dd26510d06259834090ff21fca5c4867a2ca291a402d14711a11e2617093f48d8f0a1436346c1a572219a069c1e501a517ee2fd92a280f7080c03d462b9a065062256c5ed2a050e262d1888086df17844bb4369a23a2242107c36f1c160da20c6c66f0cd6331a00aca7b09e212b43158617002a47940c640158cf20054107418d831a2c9c53d8233043610dc33c936709e20e247f846aba9461e22321c1b5036e06e447e44ad89e24d14593818d09e212b45a88436895b29ec23c91e30cf206341c4823326ce086c332438988f22fea0c6c679164e4d9c53d8435031a19649ab861d01550636957819f033a06cc23c91e30cf22c9c217843524c6108453d84f103ba13fc1c481f524021aac31d8643031a201436084ac900b38f460e83ad154d06363159421002e0f2c931942f240213c40fa863b2cba478c33c842126ce29ec27f818d183a2a9c1d69263243e15d4278880525ba23e44a78daa831b48040fa863b08420634360c1f503ba086c8318be0831b15d431d8421031a086c33285911da6) (ReplayFast.packedGroup 6 0x145444784b09287556c1e09636915711c409f81c502fd111e142862a82df111c0b74445907a322c90a8409088a1992029c4bd00a521be01391dc90db19fca9f46efa0ce080489c4685809e0144342445380a2114a2f4c003207a387a2efc5ab1199121644d91b8859304f41648180887f4c3411940d9872603621ffc3ff176227ac21f8485174e0a041828b8e890b294421f43ff87fe2e9c21f8a5117610ffe5d8838d128627ac0dd83ff05d61ccc394843f086a177c54584852c8e1d4c5dd846d077236445e09355178d12161c6894313d606ec1ff82eb0e661b4c39582d90909177e21f8295177512164f58bbf020a121421f8435071a250c0dd8d4b2c8e2a2c22d86ef0d2e04d45e0846d17750ffe2ef8b088097012c1ff443f887e21b42f4838d128606fc5e28671131610fc5d882f30e5e1f7c3bd86c513d615145de9653177e109c3b794fd2cb2499c25a918b27b117a60248a7709fe0e345d8843f1612177c4a181bf178a19c44c582f30e5a1bd4395872f13d60b6404a8bbb255621bc5458bc700e217a445582092d222f040ee842f24f62efc5cd81052ad929de1c68bb1087e2c244a181bf178a19c44c582f30e5e1dec4f5889b17764aac4378a8b178e01c45c48bc108da4a3cb48819d085e1154ab08bbe931710fc5e289eb050e21b221fc43f071a08ca437cbb1178a006467d842f1a1e2efa21fcbc310de10fc5de486f871a0eb44a1486d845a2e9a2efc2c1057e2f1c9318a8a887f1a1c1c68943289e479454582d316122f1c9cc8bc125da2eea1c6c22307190d062a68340871b0e34ab28bb0871b08bc5e18bc517620e3426984d117762c2421f822f178619cc4f581bd050e0bcc397886d10de02cc0e49281178e141416085e924b2124432a842f177e121468785df067a149c3a78bbc8bd3116c23692891781177e0de828705e61cbc3bd86c50e560b6421385930ede041493394fd0dc215dca2e80330bbe54e21c6cbbb176227ac21f8bc5050e08bc5e18673037a0bcc39787df2cb20e349408527178e08bc5e1843f161214149d7443f8456088c5d3438d871a594c1118bbc871b088c5df40d9a7b200cca8640ab885e4caa00cc01908f219e4130858b06324abc24781a125660cf405592a124aa133c55340abaa2a4a0400a880680334a0493184792a2a19e400c80d906323644957848f033a067c0d0843f067a2b7c1c68a77015614541ba838325ba301c29c8f530bd60fd445b43018dd23d1a085ca3114520eb447f40d98cf2042c1ba876701b211e424796930795036608584790cf2145c00c848f002a0dd43b395cf092a067c210838309fe498ca8a928101b20c641338d91085e0cf4158850b0cbe45342f483010a7217ac45b83f5217e1ba485b48b79f561ba47d645eba18a1ba485d43019f82192447c884717a6082c37b86fb0df21dec36986b50e620c04a3f845f0ea22a022f4c5eb0a7239542f48e568bd73b1c76083f51ce517a672f87ad1cc1042e23c8679116e18c4a2885eb0bd235a458a810b063210bc682494da1c63edc83c8ec521be4dcc86a45398c92522c47c401988f2006429c85e7a4460eaa29cc01903f3231c1d54019a50219e4a8a847924c610fc24a81a100324a6c28785e9100d006623c8679092a067456f81a1087e4a04a8a8019015718e431885eb0bd207e44034019a50219e4a8a847924c610fc2478495033a2b7c0d08d3106ea00543b3831903fe0cf421780ab074a01241588e2b224e33c400c80711e3a3d0479687ad1e7d00660ff898b131e256c4b2894d132a264cae585270b360b6c2f3934700310e3612f916706c60c620fcc1f90a7201a41c64d2b9a5608ca698c4790cf212540cf8d310cf211e424a819f1a5d34c6911827e9a5f145496e4d2b8a7e087a693c4f707191d7e48d8ad1075a2b5a007c00f0ebd2a9e0078aa68b03003c2c04253801e094a2a7c00f0a9d0c9e00783269343003c4d04229801e08a2691c00f266105c600781709a37003ca9e4d13801e34ba681c00f1c6d150e00785429a03003c8e64857801e215a032c00f00c932be00791548beb003c2fa4cad801e3822227c00f089d32360078f5e9917003c7034c89801e38a2285c00f0a15159e007856682eb003c0ba4c85801e4d8a641c00f29dd31b60079116986f003c82c4c05801e4fe20b9c00f02e52f76007936097b7003c7f84bd9801e46425e6c00f21e12ece0078e0e9697003c64648ad801e22b2447c00f111d233600788cc8783003c1e04b15801e31b2570c00f1ac92b160078ae094eb003cac14a15801e567a41ec00f2ced1fbe007883c81bb003c06e47cd801e1f323d1c00f2325199600786648363003c0d84719801e3f4a2c4c975169a01c45634107820e326c6268be50e32289a0b7c00f0f4505960078165254a05bc45644f5958a13d41a3825d04c2162450a805d044603040f98d31034a1fba50ac4f514ea143c24994988b1329d427a91f3158a016c12e858904c2017458a850f2cb629e40fc9643094a0ccca4c930f14292c5602e8223018250e40f98d31258a1294a748dff066513d6007805d09ea29d41e085cd08d2088c28791eb29312b1653a919f2c9e0c6253cc13d069929d602e915f1b12514c0fb826116b204f4a184a4d9a22346463d8b8915d50be612f82f88cef0fcc33b49f793ee2d4a4fecb2900e2)) (q (ReplayFast.packedGroup 6 0x363c23c86750baa224c15a82590842142c64a90cf020d08de0468969179902f628f85a317ba0ad203ccebf21a6405403c80bd21aa08dc23484a31b6a42a467f947d075a1ce48c1874527b64de4106930520a111a60118468894700c403c8045046e02f486a86a90e8651f4234cdb5215108de03c80bd21aa00c47a2801f0176014402286a30d521ab43a1807710f242a411b874721a108de0a981570592097c84e4079a17a00c403c89eb1e8a007c05d80450d521d0c43c968b215101e685e84c521aa469414f87b31e8a1d0403c947d215101e6216807910c902f627284c5006246943d986a7017a35847a240bd898a46943d9874128fa42a4259854d0f5e1eec28384ff017a0084164919f04ca076612f8606817b13140ec91a50f661d04a3e90a9096615343d787bb0a0e1a9ca62820d0f56471c27f8031039a381402380b3017a040c07e82c9046e013402b808b011241441c090eb08d24d6c53c8606846f1d142cb82ff0d120d3c11b80cb26e24c020ecc2ff096613140e684a30d1e469203cc0791e8a0d1c8698ebf045e02cc1159015098a36d486a84b30a9a469470287ab000a008438382c904b6467c132825f20ea181c86b8639213a341c5c282b3191d01e61a390d31d7e08bc059806d003e405401884c5008a1a8c35486ad0f6a469486a8a7b0a3a1a1403c80772436097c0ec82c902a64342184d0830612391a502c3ad148927c668881351715124e218849293a311d460c49b78ce219b46964921a67a4a3a48dd0df110e3b120b9c08110e605ca470cb2522ba0fd47f644838cde120a462ceed07263ba23b4c1cd25bd13c655f92e080d70d141a3806b2d220dfc14e43d5804a008472e406ba3a62314119806b07aa0064aa4406b918a14748e9823311c213c40ec848f092251bc6da86530ca219e40ce81a1283a589c16b876900d633ac15795cf2599238646291d30466173ca0e96272c6e0c3467545cf8cf218a424744f1918a0d8c33f85cf1b1e226444784f119d52316b5f834707a60dfc95b48b98a3e18bc883432d8a1620f419648b799ee2fec23189208f930eb467a475f8f921d7a446cd8d079a099a426d11104f52106041805d00b234aa3aad4a30a1e36c2378c69f0b37460c3838b9325fd13063788a050b362972220c38b00950b262208f0705923ea46da8fb51f6e12cc2a684411e0e0b247d48f8328461ebc3dd84c106ee0e047d68fb309ca141c30186092329130616491871f5111067398fb508823edc1648fa90176007c7c18755110e13042a28fb10a3a50cc45b475585923ea47c180bb00625a0434f918327b6083435186ad08823edc00f806d051646543a382611f6629f4a1680771f26013498144418176007c2a684b31c0a3e0a164ce731f6a12dc1648f0701762132164cfb5096e1d547db8e730f3e1ce43a29183059221044f5884d1f2611047d6484da98e3e0a420ce73260a08349ed8f828eab0b242a68fb4859339cc7da802319fe3e0a0e1c1c305911d269df83930eaa1d220f8ca7d0095051638a8145165612c40f89298907f2da44e8828716751f2e0df81bb13951f26ae0828714c11d7e5098c1e8e0b0b0415982871895192e9a782591039171616a813d11e1160608295088a074fa4403450182d602044398b4a886727c49e38db6878704cc0ef88b881f3012c4e78a190cda1a5428282c5249201c448089cf0a0a012c50c82c5073e499439687c50c26072451c857d148203e421a8a26873f118c51c424fa57e1b62025c39f156e26dc025824f15aa3734569439f83ce0f0c1cf804b049e2b542c9866f23ca08841638a89154a14a404981df042a1c1416982df0c9e178c56d439f845a2b5a127cac32bae10bc21991fb033e40ec0ce8683156e0e7ca2d804b0ce226dc14382f30e561bf439787132ca62b4448d82251512079c46b81dd03be2a94426804b055e0ab411a82731532466c6a69199049e105c1e744338a020e7e025822f15ae26dc2d8842f01565afc3438adb073e2ada12cc88d0a22129c2c0934480972b642198ac3086a5a4412c804b0a2215444458ae084b308bc48d82251512024c0f393ef03962adc21a969108b626dc0dd867f15b634cc160872b09021bf412c82150c8e238212cc1e703ba077c5529403221609642ea4501aca61d7a219cad915ae2b0c21a89b717362adc33f883f108217542198a9715aa2a6414088c50e5e1dec38992f10b1a2b6c28f8501084a2b4a280d0d3119e49dc86a84c30abe140c28092d4873f2b0c0de8ad9050e580c39787df0bfa2b4c2be84291b9a11fc56a8a99085e466c6d690d685c719ac1cf87df05c617143f9864b0f950e7e33587c90fe20e7a5cdca51158529562ea8a54894312e430184d70f621ebc3e187bb0a0e12842bf4b8f9a4a347422e8d0c953708bc54d89bf05022af203cc0b30d0a01e20bac17524592c961ee83df051511462038450962b08640f9428f89fa2f6a024c049051d00b6024802c832701240c948e580922392401c04910051576024855c961301245924adf8092554a553c04926912a2e02492da8db3012436c46db80921b6a0cdc04903351a5e02486968daf012436b464f8092193a3d3c0490f4d1b8602486e09503436c2a690d88b03185c2c048cd833e4a3a2b1c563119929de2e88e1b0b464da24f5c4ef2d3e0df4afc498b8c42) (ReplayFast.packedGroup 6 0x1eac3d787bb0a0e142414b8f4119020dcc8a8858504c23d3214bc68b055a07342628f4b09660bfc9df86df1e7e155ca19858f00f23d3414b855b0592096c798483589ca139c7a08c811e591f8e156883905391d267278f3e8b4b16f441a8e4e890b1f8c7b242ad853a4aac116822f1c2e143c1568485225e016c71d889a890b0ab4130822f011e145c242805a855b08bc04792b3045e022402f94a3011e385c28780fd00b638ec1c08225235e226c97782ad0e2a000cb488319067a50f48139035244a1a0c24a842f0956067c1e592dd0b0207fc21986490ebe0f7c0ef905c8b033ad484c904b21421d2484b44858702121224ec06d093914d6212858086b314d41ac410f821e3c3a193c651064d0f1e2d283c680c3018458a4695836a1a5239bc1bd0e6d19ee0ce867a9073006441c456f84be0984145413da62a04f42b782a6909f56e4427400f8a2a003a443c9ab0795064e22e819290af344c0d848339766340238bc2b122b11bae25588568dbb007c4434699848609ea193c65b064d17ce212883282e305c4a47424b8be6092a227c44f0e31192e33f8af08b8723e40d183ad17a5158e04a8cf28ac3090c13c44c1ac6e163c2b0856284a70b5c440825304cd0e9e1d3865b24c10e7e5968b60844f012c3258ce719b1063e93282c3254e211207cc22723ca0ca402580f92ce6063c14e8901073e28fc521866b139e14140389271058e2832113c18f053a0ca42608a4281f30ca40c78a43053a28fc07c818f073e0a7451f8a430cd6479411389cf058e1bac4f3439f831e290c194839f0095130607c8a3e8653289c1948a190d0e28e40c78a43219a478c8e995d7262e290422d8421147628f42c985e108b21cf46cc4329944e0a7451f818f148619ac17489cf0982240440d83ad0e5e28dc3ef9653219a28ec36e8a411472164caa183290e2d13060c78a43139e0b0414e81c5144e28fcab2822313ce58a4506813d0982579c1668e40898328e452082e9031e290c14e8a3f01022d2c4398871098244cc36e957928190b2e94481891b91063e51389cf053a28fc1658a190ce6498c33c804b057e51fc39787330ef61ca40c781c92d7e02ac46a8495084228ec51e8a3908b604d434c87e1224a27e4506806d24be54120c7c9cf0596286414e8a3f24c6012ca3f87330da61cbc3ef877b057e1a545098a410ce6240403894131176594c51d8a390b260ca42e18a45171605840c783e5080529161fa83dd02b2063c20142cb853a273c1158901147e479415882cb044228344f3882f2cfe28f2509d2632aca284c50685ef009619d414e8a3f1202163420284ad0c62312451e845b1432273c09a86731715284e202858d095a28f40259565120204cc14e8a3f1472117c9848a190ce62e2c4e749b781fa000a413c57d077d1716a6e9264880b10d403543298166273c50c854528161534194804b28fe1cb437a896903ba4f8411943298166151451390cd1482209c51f854d139e289c05994132ca628ec2c985b11432279c9868541015e0c741948ceb2252590c0ee840528fe206c02585c5148510160a4872f0e5a1dec37a840501fe25a40d881c5009525a615f80710411101636e840491c710bc03548c796722d845ae8b5b1b9a273a43bc7d5256d1fde00b805d1b611f7603c83ed05911f560e38d088ee30eb4527471b837e06ec5104717850e170c521857d14711b8e294932e8d0b0bc492689b68c97118c2308cd28c7b30545058281179d18be23192908c4b12949e143eb87d601e230dc675118e19922efc6fd0e3e0f0a28dc4ef053a146a033d33b00ce06c22e6c9690361100608283bb0ee210022c2cf4b0c063d1a288c6710cde2d0a1dfc66d077e3612285d62d230d06060e2847b03011276073845b02a61272281c3571bc9128e2e686231b5911a6383918304d6512c0058568800f04942df826b05121c5c38d87070d4e001c65140538b7a014a222c6db0e0208521f0c1851cce012a12cc211088a11e431786250c52096407383e10c9659e42ea842123ca041a1f0d1e517dd09661f08211088a11a412c8bee88d3084422286250c5211a4b3c8bee88d3071c93193fb088a11e4317862908d216c49ac8233041a238c93185fd27d2140c20581a7240a47e4972863d0dc616147a7446988f2552468144458c36111428885de888b11e40e383e127d2552411982451b610f8631791e4838f11e43148625056a5afc108862f038e0f845f79679045e10845a88c95144e03b408343e182ce2b8415a96bf045e02f443b42b580d61894055847924c657e425284ab09de4e94a8e81c914fe432a108c4790c5208442ea9263056a0f848fc93fb1f9e32721f0c2112d7d0ad60358211a4c6461c31482b50d0a3d347a485fd1e7a08447a1855907c212d43ea8e5a84231a1415a8f3d0a1611a431786250c520844883842f0945084679d8f4d112659e422283cd05923cc401482108d0b18bc314808f0a16565c6da846927221f748e1834302ce479c19b450ba6b20ad423488e30c5e18a43ee91e5192a142c79d8b490096165e15f8c4c8a174f2c1e787f6856b1084234862f0c4a18a415a967924c6142c0e385970fba213a2cbc42f056b165c21a82b48b2f01b4234862f24c6128c285d10723f1128e2349391086e122c865951c88d3145c14e42b5a6b218bc8f286290fba))) (q (q (ReplayFast.packedGroup 6 0x10a42bd8b21050a1684362872f18424c245a1457b822215ec13f45a1850a1e922bdc1e70b5a16845908b8302060a149848b4318421cbc3628d9b16e115760f38b8508c62d0c3368ab903722cc416b85e311964cb430780e70f15135e11a8243265a2cc2068d2f1119e034446844c980e22d7a250ca6522c2276a24ec28b0b7a3bf408f8ffa85170a2c08f8f00893708841ff44699ec639b47bf8f4d27ce3ca220dc1350ab90f6605c88b487a34994a6e925c86b3106c3228534867f0eb463542ad8ca612520fbc22d067e15bc006918703ee1d1c28982a5055a0dd414b8d7507a2008408f83591efe3d9c3d48fdf27050f4646281a286b308bc488433fa30e07dc00687470a260a941568375052e145c116833f1eba3b6487c86e922010cfe32494752556211a152c8cd25b90a5e7a685eb1d8d07de449874a82b712347584097a642351c03c400d855a1514116805b044a1f8c14b800d02b6025c12f826104aa07dc8c7426d891a39620fbc359096609b41e885bd091a3c0c08f802126e6482479194331e41025e0ad82ad0a8a50f404b8e6b1caa397425994230f561c1c0fb82a51cd907de12e8dad1cb225547314097867e0d64259809707b2471c0fb811f050a0a0414580030c0a32420fbc4b310c2008414581f700050f667948f1f1e0616f4302811f14d1025e12e83d115063c7c781811f012e17ea1e8cf1b1e0a047c010886086b33c54793811f004200c402388610d3e12d48c18f810ad209743ca433f84ca096ca6084b304da0a9478f848d1e650a962de860503ee2e1c648870505021d5c609426d9e522a0c03a41f78b7a1814534415b855a15147be8e691e4a00c40ad8f59287a46bc1368f3504f609ac0fb82651efe18146098787140d07de7ac8e691e26099c152811f012e457c6c49153028a07da136c25b04ba3c4c7bf811f004212e430280470d461eec24d850722a613946408f6882b700c412f82551e263cd408f8021019a09ac2cd869f008d025e3b1949d0b1d00de1018626801b0a5c3f1822500b608b411791af287a00dc0068097003e00c405d80450d3e460c9e9826911f1025e04b82ad0a8a056c1368359067e3c0473f825d1b5a00940a88eb11de209ac2af88a123ae3b9c1ec94331ded0cfe2a284b3067e461a1acc0031db2009412e8dad1d463b3c13588a110a63b2c38694330d7a4ecc768433f84060a9412e828b004a054424e8a6d18e50a9613d864884db099412d8ed91e0209ec136415b898a16f425a84d70f561ebc23487bb02b6096c75191ad1d61056e25a84d70f5e1eec3d887c30aea099c0ad88c3054a3bc476b857101c613c40c29467230d0a9625a84d70f5e1eec3d58745235a35cc7678e970ae2038c64083cf1d9a10e48f4415b9cfe46b40014097898a151412f826104aa09ec04b815b0ade39c42de84b5047711a4a1a415b8a8a0a9403a8f01019a09ac2599187284601d43d587af0e0e1eec11f823b1ae6155c0ad828d1d3e0b5c0f9926b002e519a152c4c5039a15142de84b509ae1eac3d784690f763ac42508ead06363a9c17f84e525aa141c2bd81fe812f007c01880bb0dba0a2c03a82a500890036116805b044a0a5c01b943d235e08bc04b8efd01760034889825f04aa3fec8478043054b033413586f0801b00347fd825b04f623e2006c01f023e054402186a50d461aec356800c812f08b402d82250fc60a5c01b943d235e0ab404b833f1daa080c152922903ce4bf413f8648854b099412d8eff04f60a94757433f84be098412a8e7d1dfe3abc01280cd0ab61fe41358ef5047e1c24372888928663b9204bc05b230e08b41128297006e50f411780bb012e23e20e8c0cd04d6166a04bd43d235e08bcb0e824504f6520413f824306b2515c12a819f0356080c8b884c9221a43f45f590f4806f50f48d7822f006e3a3c82080bb012e09eca2b8255040640a204bce8f017650f40e84037a87a46bc01b8097045e0cfc74980bb11f2515c13d820304aa40b219fc26104ba09ec0e880bb1d1209b6101864883a308bc47c4097a0863a44130825d04ca007c05d902b20123e3c0a880cd023e3eba01bd1af045e15142ba85bd096a0cfc01b8e91003e02ec4bd94f709ba40dc3d9833d0d4e0f4481f4037896a16f42a284dd0f561ecc3d887af0e0e1d143b287c30f7635cc8d6870f1d123a0c69d825f04aa32047378e851d1600940e880cd0ab6512c17f805127ae15fc137826d0d12025c1ca83930c0217fc01b864e8e1f151405d83b6852f1f8c1178545052e1c3c132825f0b0a240441a901b1d0e20e480e4901a1c2437c76188398406181405d893c906b20d4871829f1d8d20d625a86dd28463b143d787bb23591c3e2a2829700b608b411287e305920094a1e88351202142425c891b0b0a095438790191d0e401c05d937329ee01e4a1990108e1f151414b805b045a08943f182c9004a50f441a89010a1212e448d858504aa1c3c146883905ad1c3e012870f1d8641dc01880bb135703342ad955c8a13142480e470f8dba508c75080cd0ab61c3c12048399072016a284c5091d8d246e1648151040620e40f34901a1c6246c80d4839a556461a41ad1871136098412e8d89290a161495587148b0b40348508eb5053e428a284d0e3053e438214bc2ad044a3d2c41a8f490966396c78e87e300b615148c3943d2846) (ReplayFast.packedGroup 6 0xcc21e438d885e594cb16937e856722bc1b041018152264c0df8da10e5e1f7c3bd86c50ce24c9c08294fd0ede596409484b5076a1dac9d640a986c20266115810124c604040e08087013211d41c680ab14a631ec0de8d191a661cac37e82b318764a5407d8cf301520d541d342b388ea0e3410689d126660f342338cb0820302640558a5318f606f41c6820d15d64a0468c8d330e561c7c9498c3b020206be640846d24ad040604c838d01562bac9408d1918f6294c0de8d330e561c7c9498c3b029217e439787132806442c8cc8235180609cc89a8d1681330acc9408d1115d604d463d80ab057e0e3452981bd05be236468c8a4d1a660f4423080730e661cac94486d30dfa0804919941101d206bc080809903350ace68880ab18f611ec159876d18750ace52981bd071a0acc985871f0e564a04436868488cf11b421783d2817f31ec52680bf25da158a12cc2590c6910f633682d92cb253f43b78593096a4eb426185770f561a3c34586df08ce1d64295864e86fb0df404742eb82fa4e04175843c8b7724ec47a8dcd12690bae1ff8abb0b760bac395872d0dfa1bd446b896915b916fe28b91868b7722dc55d89912512265a2d0d5e303cd166e1e8935508764a2211ec407047915ee50b8d7d1415157626292ce8a9301ac21a83628a3b4a2c16b443f8cea20ea1b0cc9506c2147462f843f086a2a5c03c8bf3050203e221fc51d19ae10fc07c451d853a33545ad91e323ca116c16982c704423364618879107fd10fe218829d192a25fc66a83ad1992594c6688c5f050e114418e843e86c31084218897f053a33541d68cc9192a14746a58ac91a92593c771848706c2120228ec431053a32544bf8cd5075a22ec66444318862335c07c8c950456317c143851d19a2114418e951c8a3b325421791408863559464a43ed8a9217fc32740f38862591a078d14f05ad002e01486bf01e2002c07983ed07ee16ec354851d0aba011c77c455d808e0974755451d8d521afc07980290b7603c4005855d018e0f8c12e857b275614bc1fe80471d5e1474752457b808e3aa22aec3e307ee00a403a855d008e3bca2aec029079a0ff420380471dfe3ba428ec4b709860c9434587391a3d135e23180712a35132607388aa88a306f46e08da0878f1d1c006434b98b20b0c566433388da123a197c65b0ca22f62190c1330bc6200a15ace271c45094eb11912e829708ac11782b515520ccc2029637064236d41a3834309ae0df40a592572d1e0c742108083010e01b4b138a7b09fe588c9d2822304a606740d38def1a360cbc1ed843d2702496410586670ca61bdc37c88810ef61cc40ff82ed143a31f4a7e8c7684a744bc71a414b86660ad411784052c6e0c846da8343068e0df455496272c464e94228808705ae020c06080c31a46099c1298c8302961982190c2b5045e589c26483330456497c26b82b5045e29ecb11832106964c44897432186660ad411784d70a3a0dd4190822b2c4e4a7c38a83c709ae0ccc94f82b5080a29ec81381c924b2137c32988810b02211c0ff845f08c60aaa28ed25f056a08bc9458255205d135e15a822f2c4e0ccc1bf838509930f1c1a144518686132422894fe899311b419943c791c60724865434ba1fe097c8fe4335878e3412199c22f0a3e0ad615a8d08864308bc6da851d06fe497c42e42418392374a11ec333066a129c724419599860a1c62b41239e920654789826504b6097c7bf8f351eb2048c7b994331eca3c9413588890c561b9c1c9870b1ed208f46078f2e832b3d2407384d71e6a06547b9812309923dfa0cace6909ae3cd412082611efe3d2408f8319067a06540198f64832b008421080cd008e1a9435d80f507ea50cc7bc81951ec9090621084d71e6a3d247ac94331cd23d94010811f00664e0c35286bb0b7631bc0aa81958e8e0c6c7be8f6909ca0e4c066869f0d4a1a2c38387450d760c846bb834b01ea09040ca823e89af3d2412e8f7f02463dcc7348f250042047c01884d706320c6c19e8f69008e46047b244d784aa09747bf8e691e4a00c47a4811f1ef231bc1fa8f0a89933c4c06684211cd23c94018826b0b361a7c26441239e9216fc210857509ae3c4c1f7812314a9135e12d8f351e9239a40038f2489933dcc13288911e250d661668756815702ac5af41fb8bc607ea055cb5309ae2e140558b83052a2944b2781e715722d0c236835916f902ae26b8b8513b202ac5bb84c916861a1c8f191eb08b611b45b881e716fa03b41dd857d2aa913260558b770992276226bcb5313b202ac5bb8d912a2a2e0c5a184c99b9a2dc21acc66d13b206d417887330e521cbc3bd80ab16ee0d645b840ab81562762263c287020620c423f88e9264648e4a2e40ab81562d7cb16842f16a502ae0f3857b170a131c5a18ab924ca1ccc36984d716420a045b8958f2aea2e0c210867f16a602ac49c846303ce03b4a8d815d16fa1324236964689af15ec5c281e7098e2d0c932872d0f8a1cac38f87330da62dc4a8b855c898f15ec5c281e723ca0ac41638b310266131c59084d70e4e1b4c4228b70898f079c8f282c7166204cc2bd8b850bc60ac40da85a11706363c5b8822b0aea098c07688452a9624e4a9082c90d9609ac32082210dfa131c58745a18af62e140f3958116e1135e26b91a28af715ec2c68d8e8af72dc45c181e701da)) (q (ReplayFast.packedGroup 6 0x88c5188ba30a52045c5059517048628b4a568a6f0b260b041a595e12ab21944a66434b8ce20a1c16c82f12bda1cac39685bd0dc21f1430985e108b630645174117850e08bc5188223174658a4a5640b7865a331c05b897b29ae2fbc1118ba3045e330c3368a33037a045c1a58acd05e21ccc3958729078e30b412194ad0a0a166c65f846d0bf24bbc27c43c78e3e4a4c5aa411784462e8c1178cc30392021c23d85eb295a58a461640b7865a331c05b82c116a902de51994d701660cb4663866d037a2fbc178872b0e3e29ac98992ed197e178405b91eb23da194c32a9559185a49b409b81dd1516455c0498ba2816f32fc663866d037a0bc439582d9159a4a1c09a8461016e368c08b8696865b2fbc19694972d7e0f06b0e8436865b29ac19694d717de11e400c92af033e34bc5f7838706ae4b72196c0b326260a1c51883ad1451093619685cf049a145430b86290c420004684963f14c610dc5ed849510f6067c2b2841e865b0cb41a1436f802e1aaa196c14b060300041c1424d8c525aec931804b0c2e15d400084212a922f741e085912a3a32744b884370d2a3134b0e824d1b550a761b7897c8477131411d405b812602545d7400194d60a74000805a83ef3d6487e8ed50dd243d2000c37f0a2e379c035814b07064b2c00041a398ea2ffc1408a4e8003052c1c185bf02960e0c2028747251e067c116833d0002068c152918703ee144c17592dd0a710bae3308eb8854b101426041f78002068c0a584050e8e0e0c116833d0a8a461c28983af0eca1ecc2a281f7054a14e426c8ec28347052c1c184050e8e4a3c0cf822d067a35d46da8e611cb6397c1c991870346144c96e40018e8e052c1c18001067a0c048c38513080a0a9411288b7017636d4091928f033a238c11686831aea10842a284ff098215440fb832d09b21ecc3b283af078e447c32c82eb04b60954603874d1c050bae157948503ba097c60381ff05d50f1e38a82d71c050c060a583830d06248432c865b0be900060a58383045a0c0416b925700010c060a58db5070608b4202833d230e144c152830111f2192442394751da500060a58383251e067c202822d067a36d48c3825504c2097c2898fd1060207fc29c884725060e0c8c38513078e36d42a28001017615442a9832d180d000600086410d450c0685b8301217d0e0e0d383638032461a0d3c3190a3e0dfc1c181a700d610140e2833d2c6e0d8c12f946b0f4200f444e41a78a3e0dfca0e8aa92c4610148f196370a9244bc0d388068cc30e4c75d46418ec20eda319c88b07561462313c1330335149661c8002820f58741e692f92415014e1fb805280ab57dc6498c4d01f206f41178c9b249a1cac37e8bd501462eb4a0881dd0356069c04881c90e5e1f7c389877b0e660b6445480b30c4e32b464b8105033601543198d59084217745f28107050214949789277004248d2319cc4d045e326c33980f9193a535cb2c854d0789189e62680f9037a08bc64d924d17aa069c0e4872d0f8a33bc64e83610c6612546848651193e115c313463381f206f41178c9b249a1cb43e2845b11be11045a88471193e189e64c861b8afa47c227cc4f92215183e28280a88c0b03e4076804a8c0321bc3cf8e5a871b19d41c645ff83ba08222f5c2cd2405174e12a826120622f8489d85d32bfa45a4aff8ffa8ba744ec81880230c9a307481b45a784ca44ea2bdc22f29aa1414a4f4577995237ec6274563896a30720b7c16f079d1446339851116890406115810088ff4a1439787df08fd14ae0a5836289870e140e392b6893712cca62448f85022a7a23acc37128508f619e823c817f19d405f44678af628d221ec1a5034e43ea0a3c5ed028d104e02f808887b3069c0d0882508a90c2618482c887a3315c1d68960876b51542d343a7a3c618b48f242b3a3c20ffa05ac0b502b10406080868123d60d82080d309015247941638101132e24cc4ad91e308b61e4424d4101a61204045288cb4820304048f282c7056601c41d38a51184d0e9e054810105d228740da82b30a0a19ac5809270856729445a6410194a22b1a05fd1210ba6226430d922281530acc57580a9132602ac03880bf0cfe04046588435159229341998360871b16342f782cf04b218ca080c0bf14a232c205fca5305662bac0558101058a17f468b80a9132601c446c88db071a31ec526881b050e1cbc39987350ef61f7c36983a7187617e405f803f076a32c421e81611a1a0d8422d842f25de4ccc92b8dd708260d6c19a8346817f02a44c98c7b10361ccc35a85fd05662bac03880bf06c10ed652980ab02020e34054899318f6206c39787df0ef61cd468b828711b2236c01f8121196210f4686842f00f10e9e054899318f6206c39986b50da60acc57580710bfa293416281b7026605641b080bf25da04544758cf2871b040452982b315d602ac16280a9132601c40db91e5058e088461d83ff0266178c949809311ca1c9c36986b502b204543f341019a32345c5298101261231ea080cd190cf202ac338838d091e02ac33882b315d60afc05489932c7a1ccc14382d9036e1084658842f1a1a04141ec819b026a04021c6c2b315d602a44c9845b08de27c2159d2631a320acc0548a531962433468b838d1a1a31ec14380a90cda264c0df88d911b6218c39787350d8a1dec3ef8451295e) (q (ReplayFast.packedGroup 6 0x406478e854d22f9008e1118043029605a401484b700460544101854d1cb64f7c78e415181663b14a63901a80530c2c05980291dfa41047be94c703fa1e0c8388265190206647fd8151088100a605984bb04063c94a638e688047010c0a58169004600a472a82031d2100a61118043029605a4011802904ca096c0e8815b1e01074625b830b040609b42344029861606640e8820301ea00a472941d19cfe39ac0fe81511d3a32042204023896e02cc01181d101ea193417389fb04d61ff412e8f3683a312dc18580b30f3e473ca50873f0e76047c00487c30d1e075c13281d10b7a337426e849f0a9a15fc79382c50f2d075e7c782031e050746821820308d105a618580b308ae053c25b81d11402473c0b4811f0b7a11cc132902c83a33b5c7448e5d0363009c07a4169896e28043cf902b27e21cea021c30b24be579c11781b108ae12dc0e8809d00861774a6a854d0d5d010e185809d0b62115c25b822f02d2010ca6a863d0c6612ac27793a5039221dc6ac89a110461454708845b293e4b3c66e8791231a3a220e8ceb51e7627ec80641b1a4be579c0d8816902e21f5455041b1abce06c48a881d110ce02741c692e483a3497caf381708363088c185925f2bce32041c581b100960704a47825b10ad06c61c5859682d308bc53d9205205d053e2c28f3a80ef08bc03b925f0a3904960e480c501424744af38343068e0cdc25292dc81ef29642a68d5c81eb153467f40eb8532466205ec5a10591020e0a58318808f034c691808102ca5472021c22f0cc602f2017c245010e020c4428881036209e42b086531be205a2003c00d005e03d418091131daa011c7ac90290062010c12d800706320cf413a81f7181e4182003c04304ca445412d907d1daa40a485080072211010e0178ed52052011c7ac80bb2142000c021869f0d16074483e825d222a03ac88280f7221217548cb40f781ea50cc1e68e0d21e9011e07a8ed5214200bc07e8003023e10b481491e5046618ec0238329011d011e10691e501fa000c08f802107020c64018964f008e170c34f826903ad03d607a91131daa000487690a1005e04947ac80fd0006047c07b8a09070a443a092d0290062428405d89fb2d02126425e869f222a460c1c181da81eb43b48508ed5097600bc814803113f60c1c7ac811f136d03ae07a80eb1da903d601784bd097243b4180911281d70f9406780eb21da138c85040eb81d60dd488940eba30e15d407590a100420f940678559023e03d435b86bd0fae1fa4887837306320e0487e833d1eb2114c87a40eba1422e4445f402f88ae03ac017831881d7461c22b402f88ae00bc7ac8ed501660ddc1c090fd2142348c814800300861a7c345942724d243d203bc14b1acd00be8508ed5003e02cc1538003024a418453d90290446444c0e680310086320434f86a321fa1d1435682ff09ca4f5c028835100ee00bc3448395072e04d40a780eb07a20ffa092c12501f2115c153800321423b54059902900861a8c35687931b06444c1bf910e854f0494036925f2bce119c83090a124be579c12d8223205241f413c82a704d627d44e381df13bd119e12d822302e24bd2092c45700da428476a811f024a000c8848319067a052c87a9113006609d40fb906104b6303a22bd0ed1daa40a4018802301664284a638045093212f434f911523064bfc1c1c26b04ba41f2127c105049d0dd61ba8db51eb10dd603680010706052c8c383751182479c0fb8019216a2f52222c67d000249f42aa441fa11e080482343c79f363c4c1008ffa8673000444d42a185621c542fd895110162c8a148cf6d27560c22109c68300021ffa064c2a1158900be01780c90d11050e0a1926101350036000800c8317000428f41178002501205bc0010a3102760538bef174652b40ca8529022e062c96c9263078e0d2c05b8269142e2ad40da8c1503be04cc04e823505221c8c392877b0e02084ca08862b2c3a53f4629409d83be468c0868c53020a027462783d1012625840b3874f0672133413d43d185be111204ec2df013a4a5438086da8317065405394ad022e19bc5d1852905be062c5f785fd0576141405b8c152a2e090caac8c53156a3e242c983d118aa178423091b50f4d0f460a4910b1902115c23694d68317029c5f786590d32062a0caca6b2b5d062e5d182df295a176c5358bef07a20d2c0c58195050e14a43378c1503be0aec96c85ed18aa49b439087a70b265874629418b98b2330c5db818b18590f4650b8a310316282a1a5d2e524c6450a08bc0b718b1029e5f79537022e21ec0539306822f2fbc12281ef022e0cb600e825b0219045e5f781ef0a760914440801d062a36c49c6810d2842097440e81168527096c9e14117865a0a4c1118117016e285a08bca6b032a4b645f78757295a045c2828003023e0d2c2bb93e128423b5a1a5ca6b07a20eb4a4b432d97de09141498315862a0072149cbef2a6e21ec053cbef0f8e09146d8920103de029c00895372c3a16ac49884cf20fe4fb208bc2b10eae450a05bc2d917de0cb405b82870ce228d408b88ff078e282c15b85e310121cac38f841f13ca58741a58a2d046a164c23391c105262a9c4da8a2f03ba148498b865322ad107e5f78a6b146214a437085932c3a28b21e3cbef2a2e090c1a5c27904f6067c32994ca822f0a1c51a8bef045e) (ReplayFast.packedGroup 6 0x2a6cae18847137626bc3bd85050baa108493b88dd063a174a0a8c0d9226a192208ec1dd00da08bc10286f90e62499451085050446278c9208ae31435032e1178a25296a299c4e18a0728fe0a0c3968a690dea386cab88204800b043406381a5018201b4016822b045e0ac400294b5038e088c0da80cb03ba490410281a30de61be437e8731282207345d540cb845600b40e3825f04c201b415880f1225e070470d81d1026a0aaa063c1a5045622149da912f0cb209ea002c10d04be0984016822b00ee032c07893b5000a44d44234005816604740af8e2d051612740a88005018e03a42078ffb1cfe158c7f0415f8a0a44d45914151851612740e9811f01da06e208ec22f226a2f4a065c02d045608bc08e80cb153604d464382811811032e08e818904c201b4016822b00ee08bc158866b02a2047c06581e7035e057a065c0cb023e03b409a875102c606e20a8c11d0456097c01680770ade054409a81d302c714145a08281163d05460eb81e6823b08ac12f80c304c201b40168077056204740b1856e821b08ac16b825f01860984036802d00ee0ac45a5812d0292458c0a8810d023a15bc0e8816382c6079c54d81d78a0a074e7fd8fa3091a3e3a0b1c22f036a056436886cd0df21cb49328163162e2f7c282820a82c706d40ac86d10df21b2c3c686d50d9a08bc16e81030db2058c5e98c87112649741a4839723ce31c20b1c66b03a6082c0b18b4083a719ac16e83ed0a9a09bc7d041d1845e52d40e381b502b21b4436686f90e5a082c0e68c8f17c615347d0826b1f190736140924d1821047608e81c1038f123c56041c181da14da08ec11f045e04740af80e901da070424e81b8838308bc3078b3c83733ac477e8f011a0e12d42d4415f83ce2af454a85051d6209ac748411d823a0a04143866d02be079c54d81af8a0a49220afc66d05e21ccc3698b8902be116c4118c0a82a308bc0a88a2114ce26fc5c48a5e82a303641178151144a270c339912528fe06e422d872f2492208c24a83d30fbe15342508653084220c413e8a0682a319ac282820b0df21fcc39881511366577450f41518a0a19aca3f89bd25f6116c411810d108d03660f389d713962e244ee402d805a054412f82c904c201dc05981af28f603648718ec721c24074259854d237d06be043918681b3054401681c104aa097c130822b00ee0b5c146919f059202cc0e380d90a9a06ba06cc2c91d8a25348618021067a036485c41af845e02cc0d780a9067a0fd485b9017076642fa0e0c02d02a2097c164825500ee01b4115831710ca534c04382d7051a495c0e081c7a0ee437c88d90d8838302cc0e0901b1d8a41e4010803113550706117854d24f10546016822b00ee579c130825f04aa088c16481511902066416b828d035207340e381c10631071e16481231d8641dc4e49019038e43020e6cf4b20363b1483c90c3004a071e0e68031019a341c17f8692838308bc05984b30a9a06bc19e84d90f561c1ca468ea11e6245fc80341af80f20fbc05441a98a123d320ccc1c1059a2b120a8c02d04be08ac0a882d723ea05be23d918682d30c64059833d052e0f140b4854d09b21ecc3b283b682d3048c7619019035241520a8c02d04aa497c7f282af0cb2194432d84cf039250cc24b402d80ee00b4014c02901bb42bc79e8eb7201e0a7c856402d84aa01dc060822b0166030c111825f01ba00b485790df20362bd476240dd859209847b690cf07d605ec06e832702de12aca1c80f121fe291c1e5402d84be0b241178261056202a42a68ec320ee438401690ac81c30544857407782d2095413080e1045e1f54554814b04be29ec27f82b10392208c11582d704a603c403b925f29d201b41ed8b4d04161be46599137158e314465a87311b9505a6070822f0faa588c53d84c324be08ac89740e1845e1f5428f825f08f647f2033c15b24be579c0e48dd3226605a412f825501ca3e5c158822f17a644cc9408bef17aa027c0488223086614a4324925f2bce211c16b80e100ce10bc19a8cb703ba085437f86fd0dea1cac103947f0a0a361a070c0e1035e221a0b4c15b045e2f4c89992810392374c0638bef0296192400b925f2bce02cc0b8884728ea001c2a68ed71eb640ac877801f00de07346cf82fd0a19013e122801c802f08ac00b8023009e19240adc2450481013eaf385dd2aca413200bc22b002d00260118009002f0c2caf380170bba049404e40178616019c00b814b2aca07fc130804e802f2f5404f80a1039257dca0082b124be579c117809d04be095400e88230cfe039400b8543226a235428f805480cf58746778bef085e0d1a027c30b2276088c0b4825f02b6013cb0e8cef226657dc0e4925f2bce0e2c640844308f64a0403384f7225d05a6185838f01f224ac12f830b0cee3fdc7c58a011cf5056e185913b0562579c12f804f079a09e400b838b01f20154ab28bf6802f4e14221934b0956005cafb8370809f0c2c48a8f871cee2a749cd8d208013002401140439e9615347a44009a4be02cc014804f04c2342ca6390191e3a12dc12f82c914f608bc059887913f652843a1900100121acc3cb8d83029a010c80b404f84be0b2453d925f045e02cc7618e5b1d2a12dc0278797029a054c7608043838e094a014d3c102a2180439d868f00523b0c0e98e8680534f040a880b3298e))))) (q (q (q (ReplayFast.packedGroup 6 0x454201dc02f068600bc1a3814b2aca00148f281c90446030402380b1011a4a0401d825d076a190c27a832f05521c54003806722da15343248433103e1d7a033c005006a00bc0a5956523ca08bc04c8bd314b242543f6900c807707240178347008e02c404684df25020304111842f0296559400291e5045e44ec6428267111a22b401d80c9019615ac06f80c708da036406b806681b307fc1508524818f00bc0a5913b000a479411783db018e019a065c8810ca644441bd9258811b0304217802f029600148f281c9276a023411b805f109a038c3ab825d11de149421840b1805e0d1c02380c1039210bc0a59565000a4794043926301b20d9c53a80b1065e29e41948785086244cc92d8035201a1fb452c40b1805e0d1c21781c9000a0d9c53a8081010e3214456816b07b60d82033c0cb013100be033811d068a461c043928100ce51ec08e81c90446052cab2800523ca08bc8c384df0702011c24a80c10ca638fc058802f26b61c540868bd30b0100be0e484950ca210bc111814b2aca00148f2822f0d8229d406d8c0d034a0d345ac84e102a2001c08685d917a6181c01741518392125432886530296559400291e505424e048598e210c0e3d4c72788e081b7004c2a780da80cf04740a59565000a47940e495e724be374c1a2806702e2461c217814f25021c540a08467240d04760a59565000a47940e4833d2d7e4cac2858651023a497c6e98067029e4c9438a411da33e0f4a086c0070a9a1762072c60506c103660e4850101020362071d61d180a0f3425593c281b30ab444040d79a3629d452440cb829602cc070854d1d864064a6390ac818f07249fb849503fe194c93f40c585b6189a05fc94b075a2f9a029c505018500d601a8ec9000e02fc0298e8922f233fc13282a2806b00d40418ed6806b3ad400380bf00a63a8c25980351db216f411d8e88806b00d405f80071d6a3b442e084dd0f6a1c740298ea31d1209ac13282b50511030e006802c806b001c75a80531d4650cc76591a70f56460c744826b006a15a205fc0070a9a3b5c05f808381060c0205fc0531d46001c2a68ed71d6a3a2413584c5017e000c06685451d9212dc15188e7259e45e41888ed10b6230dc39c91830e0e222411f88531d96155c7678dad0a5e101c314898b08324be441940bf80a6001c132917880a7096c0298ed704ba3b6475a80070b7a02fc2a684b30006030c26a87ab0f621a2c3e188c31d9e15c407180c5230e50cc765920b079e0ff418f8325072600ac1ae8ecc818b3ad40038ed90b7a000c76882b50baa4712061c007098a3a2205fc0070a9a000c76482a31002127c8f740539d6a02fc12e8ed90106001c0018ec90546014a05fc3011d920a8c00380bf06023b242ae8e88817f001c75a85bd04ba3b62051c57d0b26108c92240918376285a03bd04d0582527a02ac001235d00b664d8055005a0a54565402d815601dc6628a310152053407681b5005a315c8f282c7185618bc0ef8221176900b603b8cc5005a28c203bc0ab00aa163433f8c9b08f201dc70d863480ef498c64d928112f227dc23c93091be628c456580a901da01542c682cf1b1e02fc6158cb9084204cc08286c32072535202accc300aa315c3388077159602a451881952a0e03b46e681e1059232e40818bed01ae468a02ac0552612331202ac07700aa28c203bc077014a065203bccc3015228c4a839263198a15f403c84370122479462b81bd1b5601dc2ca82b717da545c61540919462541c03c843724c6331466182b100ee0b4462b4077815215f423f961d17d9015666180a915962d4c16281b50cd215f40768849197a09c464d402d837a19b42fe82e91db60bc439986d3159600b405484632a3500b6565802d197a04d40c780a8805b01b40de866d0bfa0ba476d82f10e5e1b145658c9b005a11b4653805512f202ec03b8cc32c8e03cc21080a9197203b4082812680ef2b2cac780a880ab11b421c872b0dfa1ccc3ad872f0ef602cc5ea9401226a0edc04883d9176a330c3ae83b90a5a50448ea868b0e8a4c9c6df86a1073100b601685fd05d24bb493c402d872206f433685fd05d23b6c17887330e522b2c1d792ed0eba32f43a2925d27ae166a014c54d1d8500161118029018601dc016800502ce0b3c16a935b1a124a0433c922d0c3e0a3c11b4029839200a2017c54d1c9e42cc0544029a4be579c0028077018a028404f822b04be098412a8167059e007403080e5005e019c0148679005a001403b80550c3e342202ac6310cca0c6c20881691b7900be33a8e450bce386cb3c883d1fd100b6115815b00ee03040b980c304c2095401793b5011a017c4264005800a2f541308005005a08ac03b82b10142028c0338e1b018e43fc64080670196461cab2805481970e2cab28318818f001412f91f502de08ac00280a3005a579c12f809f014247d40cc82cd002e013c23d845b045e03e4a5894a90b3251041408bd1171a1e445fa400584aa08ac002828d05ae021c061817b018205cc01688232265001606180c1005a08ac002817b059a05cc411875e800b0984036802d045608bc15882d7021a0694063800501960474078912f01b2176c70d884717a619ac282820b0df21fcc398861124ca118450f411d84be01dc060826100da00b411580b3056207749da805d10e20544102811d0dee) (ReplayFast.packedGroup 6 0x12c34a81110b5a03b4a8b869b182e08d444b954b18d104260e28c4d2ca647ec18f406980d2319402a8c4d085e0d8407c877f18ce44cc214807880d315146269653063d007641b8541015e087c31d828900d2042400e42598b1a19d421f8e1b080a0962116c33f02d104061168100802b000400a446980023dea233c99b01bd115e2a2851088a30a1c2284453800231b2226c4051c5d10ce000852a812306fc048439780020e5a218c00127d110b60008554885700049c84419800230da200c0012c4d0b9616182e48787109420042b985720f0a0a2c2b10289091e12393c288270ae42ef441193fa07420c9c6690325103e27586ea87fb12ac281427380020b4412f827287eb0004a0e41a78002069a1f6c2c705ee0bd42b3439b87360caa128c0012c4e507469b851904a24e321eec001186e162c4c5824c87a30004a0e80f1261e14621dec8ad066d0dd67b6920f0cb90d16000801528390b767b08f351e9227047bf428380022aa2139c7a1069908ee7e7844d1eed08de0258b6100e2056a0f2c00107a104ae00084748253000428c955b226103861ba8b4c817f14fc43e407f850611fa011c669004501ce0f282c8808b0b7c04986d68037037c0dc807f01c206e402283ed017e037c1fa85950fca17240cc84d3230a19bc081878105ba0ac411080790456071c217852902de0204327857924ee233c16882c707ba0ef41f2809903a61b3c0da85e500de01cc00d86c6808b06e406f82370476038405f83ed00ee0ac41a287370e5e011403fc42902dd011638982730d8a040c0de86710fca165416e8129025601fc2e384c7019a00c401084c5096a156c022869f0e0e148c36f8d070bca193a1f6c0df05621cd41f680770e6e06e21fac22d018d0fb607080bf01be06e41688099020606e43648d9b02dd02fe06f82850371001600280be86a700141a9429d800a0a721f5c0051a550df6002837c86df00141b74143800a050a0d3c005034d042e002810a87b300142094039800a00e21ebc0050b750f4e002854887a3001450443cf800a170a1dbc0050b110ed60028bfc87670014a1243af800a1d521cbc00511710e560028538871b0014a094383800a195a1bfc00513190b8600282e086eb0014476417d800a05f21aec005268103f600280fc86a300143c7434d800a201a1a5c00526710d160028710866b0014650432f800a3d42193c005129d0c960029126863f00148634317800a38aa188c00520c90c060028e1285e3001466542e7800a33c216dc00523f10ade00294a2855f001472142ad800a515a154c005116d0a9e00293cc854700149d4409b800a026a044c00501110a86002850e853300146a94297800a5262147c00511790a2e00293ce85130014b214281800a574a13ec0052b9509d600288f884df0014a59426d800a529a135c005262509a600291f681170014045408f800a023a119c0050465094e0028904849300144854241800a24fa11fc005101908ee0028812846f0014408422f800a24ca115c0051279088e00288f483ff001449641f7800a24ea0edc0051251075e002895c83a700144af41d1800a255a0e6c00511f507260028912838f00144a341c1800a240a0dcc005121d06be0028974834700144b04199800a25f20cac00511fd063e002892e831300144bb4175800a25ca0b9c005128105c6002891c82df00144cb416b800a26520b4c00512c9059e002895a82cb00144c74163800a26620afc00512d5056e002898682a300144c0414b800a24da0a0c00512f504f600288f6824b00144a2411d800a24d2086c005120d038e002890c81c300144a940df800a26a206ec005122d036e002892281b3001447940d7800a2492065c0051231032600289a4818f00144d340c1800a2612059c00511f902c60028966814300144b6409f800a247a04cc005124d02360028958810f00144b14081800a267203bc00512dd019e002898880cb00144d14047800a267a017c005121100b60028982804715f41eb401790d65032004d0c10a9a430a002c02f0632011c00291e5005e002400b802d10ee2d2401180dc805b2f5494088151f11005e0048047000a47945ea809f0142497caf3802f013a17748268171003a0d2c1248716801300bc117802d008e00148f281c917aa0284afb80070a9a002400b809d21de407c411864b14f621dc1bc90e520b61eb48734009800a00d48f28047000e02cc79d9095001210aa023c0050166011c060806500ce001c01a9095096e2324a504067805e00148f281c900ce021c931808101aa059498c807706ce21c4a3693e31b250196023802f045e00b400291e5039201948b68067010e498c2eb90df215e12dc0704077805e00140e4889f2ca24c6409e814104ba19444388a77086e4caa033cf8925ca4abc2f793b529290196017800523ca130c53d887713d634240438f890b01011e017800523ca072404e85b11046130c01d904d1c5e15ec023825d09ea01947c4889f2285019600280b3000e00d4815864d21dd011e017800523ca02746ac81c91046130c01d84ed018238bc111867f045e00b42e88e1b11263914133859f008e52fc0868f8900ee021c626404780ca05d427e403b8cfe168c25785d0805f00ec5ea809f014257dc017814b2aca00148f28343068e04942178337094a203c9cf88c72266)) (q (ReplayFast.packedGroup 6 0x32600680c8818f003406340c1801a0302112c00d151d08560068a5e842700344154211801a34a20fec00d105907a60068a2083cb003457941d5801a2bf20e7c00d15f506c60068ce8835b00346194193801a299a0c2c00d191d055e0068d2482ab00346964047801a011a0a9c00d15ed05263e4816e8253003418040df970e3f5c06f4117898a00c41b484da822321d489140f590e609e2074c077168e01c4560407d80420bf4074807c81d741cc1009168819f122c68d4087811647ac044407d803e506a02bc07900a304840124039a732329201bc221177100ae03180388053054c8554027999a056a012c0011d6e020c7628ec30a9a12cc012802700563b0412f825504c20b247508ec70ab603349d087e90fa21f4c38387bb1a0e141c14684e50221009674a8027004a097c1644025804e00ac0008eb7010600949d08050804b00ac76080011d6e020c76280371d7600a43df86b1004a45ac72d402582a600949ae40298052009a01bc027006e00a6014805184c23b1a014c0011d6e020c76284e7097200a428340378692009c0158ec100023adc3db87bd0e8a1f0c9bc8dbf07220bac21d8ebd047a01e413082551d8e3b0c6dc8ea0804f000475b80831d8a009c75d84e500563b0401a86091d8612cc2a680870a0d009e01a80011d6e00dc164802706ee396c761805104ca3b1a028c0011d6e020c762820300563b042a68df50f721a3c3df879d0966055c304805100f20c6419e93ad1d7101461f3846a806f00d401580e700023adc0418ec500a20ddc01b8e5a80a345ac1f0402b80023adc0418ec5233e396c761802b01d600d2015c261005603f40c28e5b00023adc0418ec501d63b0a015c02b00023adc1c0802680570b240008eb701063b147638e5b004a009c1b98ebb05fe1394028807d006a095475080011d6e020c76284b91d0e3b0c0ea84c50a9a4ec2013c001230e3ada000c0f51d8a045c10881491d8e12f400082fb07ea06b474a8ebb039e13a402b8155070a11b472d80270252238c1e98d2104be0a0c200873905920f243a28ebd069e033c1c882eb0d1200ac19d412981ea3b140a48ec7022e055423d83851cb608442008193050604a40d68ebb07ea00041a6959d07063ae20c9d1e504be0b241fb83b6825303d47628117042206b409491d323ca0bdc141840108a621fc2068de482ab03d476281170422062a08bc0f51d8a05540c9818b02923b1c76083f100020c2c8f181b111c60f4c1e8811705060b9c8e183c91d7610ec75e41b181ea3b148f1819302aa00041fa82330506100405b834d041a13bcace8e871d720bac2c3419382aa03d476291e30253000411980af025105560a48ec71d820fc42fe81551cb6216439f879b08d63fbc0ab82c9030b097c01a415581ea3b1493185fd02923b1c76083f1097a000407e82a1277a02248f1805906261cfc3e1834d0aae160a0a4c14901ea3b14132826105921f7401a91e507c60fcc75e8ec10aca128c1088229271247ac1fa84050ada234a0a4cec3096e03d476281491d8208440d68ebb02aa396ca4187390dda0fd474a826104ba00d475081fd03d105560a48ec101ea3b141c281e482933b0c25b814901fa0984164825d006a055453880cd1d4105b61a2843082933b0c25b8e5b29061cfc3cd830b08b603d4762826505923fbc2fe81168223480475d40f586163a1c7618eb7022203f49de80f482233a1c7618e5b03623ada075c203096615348c383731d7646cc043c7b90d1e508c743407b8966007c043820300f60a7c3e0831b202501ee04380bb053e153403d9016806f061401b40879e7613fc2c240698ce6368a02acc4d01d6498c025806918c2044463380f9020a05243c086c900aa1a54043816d06c2366c899801d174a011409681332a0a305a0b6c055063d05260888c6700d2318407c80eb0b264c9c1dc81490742318c29a836082930d840ce806918c203e40888c6701d619e42c9853518c611bc24a405581f203ac0348c610222319c2c9821300aa0d843e68149264e14d41dc8c630ece45d41d04149810e01a463080f90426317459c80eb044a2e942968093020a498c02586950ef21df43c087210e02011415c8215025a305c0ee946481d7064c0258235042631743418225174a04446338c6900d2318402a842d067203e459c8531020a22cc60b826302920d8497984632b0203b4aaa8bd707722544075816c84c7012c634808718c6417c20d4193846a08945d2821318ba14b4634811118ce01a4630832928e20d840c98c62846b3134131823500960ca40888069270e31946338c690cd231842c98361087e318c222845906ce03f495d445998d20ac41668b39182e4ee42f18aa729b111161948c650222319c0348c610a4e14a462e8ba5261a0c74819801d226510fe33485930a6a064c22c966b0eee151c3ed433f88e2229a131c11125e508d6088818b06c24bcc07c80ed029a31a40438b39011e4ee416280711eb63e041318f14822304442228232822331341128c65167210d4202806918c2021c6a580f90096023c0388361084a48847ba406980d23132084c8b106c101a607c80692ca63174088808702120eb46328ae525b9042611a8c6706c210a4084804b01da01a4217919b07721a5463492f308c60fec3ba86d51196545c60b423586c201a407c842f0212) (q (ReplayFast.packedGroup 6 0x9c0f380ab08ae0d8407c88c716c2545c6ca8b1a804f1634119863b00960d8407c8055057e237c013408d8b1a0562016c01901e6116c0a1814727ba0ac416782d324c605f4025836100aa05646c785331692056c0608151011a00b492694dd0fc1056e03880c32bd638e20acc36100d203e20a3c0f30c3e09642f7801924c6116c0a1836101f24794034c04b01da015447788df0362056cad2806881e75aec8f180190286498c0a380f3085e213a0a3d1e30cf212540d08159028e0064931819d0286057ca28821f0465057ea32857506c2012c02a8185036208dc6728c350ce6117c23e4159828e0064931867923c6050c9f1815902c6057a0c2c05501f2012c463876f10d2336a0b1c575011e461c220834300aa03e44638361063a03b4119863b05e2117c43483c319bd057e04786390c624b8c6b4942f02be301c1b0415f85c2461c1ed4159828e10dcb5d41478b1a179a0a2cb6d08a2274a00cc01908f20e1c1c7926307b1050e33c92632cfe11bc3b38495033a06840a2805f02860b3c900837d011e12b41ad83b70d2105160a2882904c212b20a2c145028d05262a08232828f146c3b341458cf211bc24a819d074206840cf967f0ece10e42fe814700324bb41ad8143071e0b3c1ee814925ba4d146d483911e8e3d347988f3d028a11942ad87990b7105262378019071e19e43b38495033a06840a381432cfe0b3ca1083dd06b60e840cf9263029208cc1db92dd1dd6197c12f81588193032412481631b9a057a0accf6d07560e520a4c14728424bb43b3835b2cfe19e4237849503420524158819d07420ee40cf926302fa105c21083b725ba02a4258924d064a0cd41b383170be21cbc038964f18021dec0b58165064e100a0a4d67f045a02a20a2cf471e9a0fc479e41438bda18d431b858b030e0f749f2853d111e0ea209dcd8725ae576a096c1cf00e20322088c255048a0c541af93c281ff20fc1d682ac810f0de48f14077953a15344a4405d8afa2b7a013c0270361004619b83bd0022004c2fb405981364ddc1d7400980120c62023c3ad16d1002619e918706ee0e046da800900b20174a398ba9008e095442691e302050166004833d01fd011e0049187067a0ddc1c0801923c603fc1b4805d010a05148134009a30e0cf41bb8381001204b402e8059010a51cc02391e3086a0da41a581452a6e0e442c0404786ee0e046da92c1254249542c584cf022100268c3833d06ee0e047ab91870702478c8c3825504c209bc07e83811b6a08cc00482a1075e196ca28912e80130ac419e918706ee0e046da842100da021416a80f5020610d421780870cce194403b8143008e02ac004813b1c4242e41c98b648277180c2a690e0808f04ec176872d0dea011c105413b85f600242828e2121720e4c635412d811203f48c3833d070204b207fc08901fa461c1c0812d01120e046da82d104aa0b34119828901ea08340818025202e436c86c8a810935011e07f85050c0611741ae821105f64c74023412d9c3a35fc01e813b0301049e1c896391101040eb27839081ff02a4073c5050291002e3a1800b239d031605a80710189002e038800a818b270c2828234816b06e4282824880a7014c01b405194ae14140544037946a01444518051006e4b64305949e80a300dc0cc81bb018630bc0288acf01ce316ca4f88d3187e1cbc39986c5196a58740768cbb020a109405a812680a330bc0cc80c300a21a1c8f282b116ae08845dc882f262e3302028cc2f006e06640618c5b25b2527c339867f0b462d5c06a82332cc6031413f95370e5a06ac43d86f5043e47ac02840c580da168c64f827f114a11ec8bb825728d5014618085fe806f00dc21091d3006e1084028962d193d014656781990186316c40b87330da61cac01b81bb16ae01c41d68cab046603fc081819100a20312081c2d90d2e04d431d8c9f06aa330201bc0370049039e1108103177100de01b80e718b6040e0cc80c323ca2d5c15882c7185e20bc66091e308da327a073c03705d202e61068232806f06645dc803718b604a405c863b193e0d5466081990186205c395867305b206ec07f81e10d2e039c0968135026e2b3c61782cd030103fe07f8103020a2fc465d85ad04fd03165678f8902b102d63698133016a031203bc33900ee05240ab81930ee206e20a4c149015101de0c28ce300ed055e6e6808102ae0eb467e406799da0154033832901f2594c6708dcd06c1038623c846f0c32188c2c580e10d22223c10740e184ba0e9c23c846f27c618b49178233051207bc1b5400d801a038200ec00d00390d4e0068352876f00341f5410b801a042a1dac00d07a502a600680a8873f00341cf4391801a0f3a055c00d01550e36006871a870700345964369801a21021b3c00d07690d760068b8e86a300341c6434f801a0d721a6c00d06a10d2e006834c868b00341a54325801a0c9219cc00d08cd0ca60068cce863f00342654317801a0c5a188c00d06210bc600682f0861700345e94301801a175a144c00d05110bf60068a0284fb003413e42fb801a52f2135c00d04d508ce00682328493003412442f7801a2aba175c00d14210b9e0068c4685730034621429f801a27ba146c00d149509e60068a6484c700346204163801a058a0afc00d02bd036e00680da847b003452d4235801a26fa114c00d1791) (ReplayFast.packedGroup 6 0x104c3794039810e023404a80050506005443d867f07ea0044002817d031613fc9f0821f03421254094835306223e2422d837908da4a2401c807103110256002829503150236043801102da4f841354087800a00440c58233002a021c976826a810f08cc8f2800505a2005403a8011000a08cc8e9812b034e062c8f18069a3ca097c00c4011800a10040c582a500d60ed40d380690396478c236808700220d0a043c0050506238c0c58069010e1a1c2028401015a114c05b85af06ca013a03ac0a90c7e05aa034c005034e0d0c03486550466238c002840102da33aa034c233000a0a941da818b23d6094416b400b84aa002c2de83c700d20b744e0841e801744ec12a856f00ea03340468095001639b47ee9243089e3f52005d13b04021274780913d001651f204ad0691d3e047cb04844f20dd02360758f7e8073030c11980050c76014c01b8039031236cc0d1403981860eb401c40778c760e42034c6ef05b9017602f808a80570e7401540418156005c05480050326010402e823500e20b1403482150bc22e2409a81e92cda005436982790fea371a034c0c3002e03e4976828d012a11b400281930156017411a82c500e206dc02080a9042607f4b2791e304f207a433491df1a66449492582eb0e661cb4097813124ae1b4c3ad87c5069205846e380ef0c8e1a34019839880bb03e445780f9008200140c980a90156005c1c681e91a660b0439787330e561cb43b987df0eb61f1402e82150bc2366414a827880bb0b0416c80f908f602a400b92ed051a025414a82790afa210c6cc861305d61914323933324ae0ee41a483992c5a108458483fb1c2a0fe2020c005032602a407c8463046a0a5400281930152118c11a845d042a04fc22d80ab01f2005c13c80c32c5a47ac8f1842f0ca619441c681e9047a115416080a3079a09ec17e402f8eae192200bc069000a06e402e80b3002e01dc020802f01b204d42e291bc80d3094c0348041005e0ee41dd8753021901a602e8069049202cc00b8041005e036404682e524c9023600b80d901660b0c020802f01c605f403b882680bb01741114077808200bc00b80d908c201a600281b880bb005c06c8041005e04d41248005037202d433582c508c2372412983bb021a575c0ca404181f211b48f180f9002e0364111800503720b1405a80b302fa34cc39680410f8a038c6e28252808311b4b278194802f029400281b90082178c00b4041800a06e4052805d00d201dc249804080ef00140dc80a504ea58740204069849201dc0e08527014a02cc111800503720b0405a867305b250343e7872b0e5a01a437087c501c601fe2d9869c80ef017405280b3044600140dc82c10466092497691ed0c7647ac2a0802f0ca619fc0718077281a1cb43e2861b04a501de13a95592402455a00bc1cd002e094a02ec07723ca001402e81b880ef00140dc82d100b90106020825280bb094c02081952ca60d42020c5fd008202d41114041821a01a400b81cd0bc6017405982d9049219ac071857d0b2618343f887eb0fbe1b8401885270a5209d40ca81c1003a04f200bc01708ba00bc02082cd067d010600b845b038a06542178490802f005c186805d0466005c33f81c5021a0104017847124ae49ec99984fb247a086c38c40418446092428283bb0081005e12482230a0a017405980e30afa005c1ac827480d343340ca405d81660b041114041849219ac16580b28063164c2119542805b06fc179872f0fbe1dec3628427020a52bcb2c876f08a24c9c0cb80330082134419186b9233900a64ff9244804f06dc1904019802a474c21b8005006e11ec34391e5058e095400c8027080e00a401885a1005a014c89c40318ade3fec2be805316a900b62d083f700a645a2014c0c30a9a00b40148e7f1dbe0fdc780402d859242bc1fb90e2805344ecafe903114020c1c08f8f8e8033030c0c6845b070a114c05b8591081a10241fe8a9d122a09ac188854b00ba104200ac00523ca0c348f191d3086a0c64080825f002a197c2ce85cb003213fc0c5838506f211b423d82c707da0e8c1e481291cee245406183110cd6104405d884b032900668e980150b9616748f191e504be040421a8319061a006423683c9004f292473b8a9d01863e1c50080768033474c8f191e504be10d4002826d0602596c16d80e51e2900568f2868704c21742007d3db00623faa002c027255e068400c83dd0a2a11e453983630286498c119800511c60ed430e8015076e12c410f82330cbe15041b783cb04aa15ca002c027255e067c00c851514e600b496e8233034206cc67d842107ba11e41b184ff0cf2498c2fe806917de003c290846910f61504158855704d60c441a986710186584c002807f004a097c7b682c92492306c014400f94e600541db800f086d01a600c81f9004d00b601392af0342006467d8a730cf200b41a6806904b20b3c1444069886e0d3453983310292003a016c027255e067c00c83dd0a2a11e453983630286498c471964f005a0dbc19283cb0cba4b74324402d87ba0ed41678a730511009e00c8679004e00b400c8a730466050c894402da4c6012c00c8a7302860d3c17883972c9e0ed41b080f9059e117c034402794e608cc21584190b1a173c3488431049a1854b0e840e803300640798143005a03842c6862d0aea498c22d91e5011a)))) (q (q (ReplayFast.packedGroup 6 0xb0494482f080df4c3419e838e806716ac267401f803e00cc0388016806708cc029801f000a10d421789c304d205f44dc89b313760174051401f811601bc038823300a6007c012842100fe0234054823f086a10bc1d98165020a11440cb803300f90236036800101da0b24132825f1b1a428c003807b213501fe0458071003e08cc029842100fe05a2045c01f004a02ec00f823300a610840b8807f800a10d4217807e805b0eb4016407f850201fc06e809901ae028c04f407f81920a04076807f014203a4058827d2a1d01fe0769575032e0414040401f8466001402e400380b208340008007006a01fc00f808b2056000c007408b806a0164003807f003e0834259808b011a4fac008800f1d1a099492d408d81160164003803500fe007c02e85fd0682407a045c00700b200d403f8201003e017412c820d0006003c801808b0a9a04b2045c035000e17042de9025205a50cc12e9021181e1ba4811400380b2001c01a807f00ba096408f8003072901fe10680011eb60c3c78f405f8a9a5312001c0770005017602e808d00ba01dc0298305012a001c02f800280ef091414981ef0659017e01a8059041a00041ea811f001e017c815405d80b2014c000805d04c209542998395061604ec28294c280bb0164029820d000201742998435090e099412e87d90e2a001c01a8cf900060f540078d9f00bf031478f405d80020e54185813b012a14147ad40138026086c29d854110f6091ca9a83908027001410d80590002454410e865b0cbe014c89780f121fe0b5c1308013021e0a6c43d83cb0ae50166029807700b2017403b800900a600042178343070e024202ec07f01fa014c02f83d900ba0dec8f191eb038a194c4408dcf0512040a03fc07700fe014c02cc08b00a610bc02c847b0121022e004834280ff01dc0048053068601fc32a85410116101c02c91eb0121022e00080fd06120d841c3805f02f20f6203fc0770012014c1a1831d01fa0b24012802100021fdc1d7808b070e498c04e9201038613d47b680a900fe14140b78c7f102e1cbc3bd8435085e31e204ec3af01fa0b24012802100ee00249f0821f1c3a09847b680a901ce01fa048c28b052e0a9c9bb8db080ff00941068001215e406c86f84b71ac60c4a03bc053068e03f403b8079004a0b2409080f9002e0104000916b070218ec54083e9140901de07e807f0122027403b85d5159202fc8cf84f5075e387410f4077a2d6088403b40adac5a03e204ec09122d60884a9b824510f621446d887f7075e0a5c6c98389024d02461a3805280ff014c03f8346811b0954034407f84c208848b5825500d2175403b4069848a0c540f793c280a7088402980690582029a034c00500a6023403f80c31f120244b16912900d1024623b8f8880a70274046809100a601fc00683530c76001402a83552c5a0abc410409d813a029e0028036813b003404680c30b62029c40b872d0dea014c1d6809100fe19bc04e820703ba4f84649962d06210276038916e811b014c03f800d0b62029c06181a3000a00dc1608079011a0b8c2be81ae811b4a1439687c50e6a001401b82d9018619bc2db854b0c9e0a7423b80cb1b8a06ba029c00500a501fe00685b1014e1084046809d001a16c40538421011a0d4c0028037001a030c16092850e5e1cb43ef87c500fe550c1a2409d86a6030c006800500a600dc160809c811b4f840618289015a068c0028055006e4bb462a9399156a0b3404640ad801a16c405380c30cde023415882ed0e5a1bd404682b103ba0b3c029820680ff191403f409d8cde0bb439787df1ed61722046c00d0b6200040028221013a014c851808d1f12459407e8181052d025638a8757101502360028219001a16c48a18f8922ca07ac7ca81c52406323421b408394460b04534400d8186001401b800d002a1a1c04184a9185a08845db808796021e42041c00d002a0504002803701862b349cc83ad193a32fc9768ca880d30eb4627400d8466001401b800d05623e2416080d522ca071462c949d11e20c3433f887b094a0c0c722840b115a099427a8238801b00140298001001a00d4003902b002212dc18c90ee801b030c00280370cd6014c00680690282316404880bb249101a60068233000a014c000867f04be09847228319227600e402d811f021603e41ab863a80b7000480d801121bd003600280530002009477e8e9104be09840064039800239fc7fd8f8f002308cc10684c52875003600080531cfe3c0487487b30e82468418c8ede80030034110801100b600148a1800105ae00340c5847b07ea4f8408580390b62029c061818d050613fc12f802504e60b2408d806d24920d4a000c01100b600148a180390b6200340538083041a4254003900d27d6000202dc00d000a0942006c233000a00440c5805b23c6474c09592ed034e479415882c700d2003202dc233000a0044343944f23ca0b1c01b805b019605d40b988b303a1016e0468011012a08cc8f282b10d0e513c16384ff00b60eb41888baf010e309204ac233012a02b40598071000a0044343944f23ca0b1c01b8411116605d2059c0ad012a01c40468233000a0044343944f23ca0b1c0c592ed055200dc3c88410815b08cc0088687289e0dfa04ac233000a0044343944f23a6062c095808323c601a4563408d8022030a043c1df0412) (ReplayFast.packedGroup 6 0x74192801d002602ac0048435085e108400f822101fd007e05580050442115c00f80210052272c0ff8b47167e1f2c2be8003271e13245a04029804202ac1eb88170e5e0eb43ef8b6b00622d9a010c0ab008e07da00fc22103ce007c4ed8b872aea2d1200fc22102fa079c00f8077059203b4010401f82fa02ac22b801f0b262c7200fc1e7003e00862fd89cb13ba028c4ea401f815603b498d9519032e58ba00ec005002610bc21a802d261a0c7431d82210042007419e801f054a0a0c1bc8374803f004c21a8009005a4c34057854125da088400e842f063a008419e80ab00de1224245847b1912007a010cb3d028a2dca00fcd1b01ed006e055822b0042005a004c435044210bc00988c7000a007c21a915f003600242178343239600a415b809b26ee456a00ec01d0c9100a60048343000a10d46c480b7085e07148f5847b010a1fbc3288387027245ec1cd8370803f088400d8009086a10bc0028013086600a40e2802d23d611ec0428653003e00ac440864880573db4303802b13ba2d1c0ab8b86805b10d4110842f0026231a014c08f086a006c110800900da10bc002801301a602ac0f38029167a2dd41178b89075a2dbc9768b648053001413383cd01560f6c292837b0bf61c5427892b10c76090c6e68b3b075a0cba010c11d03ee000c0a5401b8442008400d8009086a10bc009808f056e034c0558029005a0a3c236863b079603fc524402d8052008404780d301360adc00d8009085e0f6c1e5920b25da129c0c140298042023c069809b056e001400d8009086a10bc009915f06860cec31d801d06f61924148402184c2004c21a8009003605ec0bb83db1eda1924a9b8106803f0534054942b16e62db459e89d3045e115c016401b801210d4217801316e62db459e89d3266a1142009c00100a5000e2be843e8003002c119820d00b200a4001800500ba0094000801f01760a62000c0011e923c747a58f4d096a017a008cf491e3a3d3425a801080070014014800b04c2000c38a823300ba0164000915103da08640098021086a457c2c78bd916b2092c24481a5007a0cf400d4029801608cc02c80288043002c1198059004200a601c8028805702bc2a087a306550086005823300b2004c12d825f0006001402e8715103200ac010841d001608cc00096af044e36ec0378d26805708cc12f8059000201748a88219019d000e00f823300b2000c79d400f800200947a68f491e3a003c25c8f4a804300047a390db0406007a007c233041a0044007802100e5006e000838f03e1002e21780a523ca019c8f288a3000a029413082b10396005401a8221085e000400581dd190207cc03081f50f1219ec4028ac5195e0134a178a7509c209dc00d802b040a1bec37986d30dfa012c02a8915067a0e9409183390ffa393c2424055856602a2025c099002e05bc03282a9164d00ae06f802b018e026404081c703a605bc03285290905006e01282c9003600ac04c8017011a05ba015c07100962be200dc0211e923cc47a08f431e3a3d3425a80cd0abe0bfc3b4400ba3ca228c00280a504c20ac400a803504420004005833d23c609548c3831b04e2213400d802b004a0f1405d96150e92048a015c001055600ac0258071024612142d287fc80972a4c0ea882f156500ae5e58155105e312a005c005014a479400a80350002095412f800b01f200ac4268bf901ca33b414282c88057002c8f28255039610bc015865f09e6225413d836d22ea018c2e6402b814a002c02591e504be001405282610d0e072c00a80350002478c1a184810892110c225888f0cca22b419b83b1003601c448a8360801747944518005014a097c13082b10d0e072c00a8035044210bc000827107160d0c088831f0056006c38c800b00e2245405483ff187a20bc68a400b84be000457f81d515de002c07b4035806a088421780a5002a1cf402a8aed01520ffc57386690a0a0b7c2948593009609c48f18ae908b617848dd4055802a10bc052842100ea479416389b115620bdc555857d087e015455640758e7a0054110842f014a4794130807500fe021c548407f8a0a178c000857d0d3a438c82187f105761dec0e48a8d135a0eb422394fc80eb178c21780a5046a079406d8225020a06ec472813702a60156138804a806b088421782c5002a01f401a80a9008203b48f282c700aa04cc31785e303be008c1144055802a0b1417382631ad60ae413881ac806b2c0403e8015058a17f405280010cd6141403f8071273249c401a91e5058e098402a8271011e30d42be8f8080ab283c02a8c44806b005421780a506c2478c236803500e901fe8f28015044201fc0928791058e075a03fd1e5044201fc1ff87911146059a03fc0170afa03b42b7407d836e06d400b4035814a000401a80671e9609843fe406785ea0884000809b056e228c9ad808907b2285412a884d022500d600080351eb640ac8518007001228048774055858a371493784d6807302941198053000a00040e2847b071e0cf4879843d04be05fa014c0a50466014c0028001005203e403e81c5085e461c02a806706c2215407d913b00fe2fdc143892b00ee0e0c01c407f80020764148407d814a08cc21a8052805302941198053086a116c052823300a60014210847101f244a402a836100ce06f4160807d07060a1c2be802880fb)) (q (ReplayFast.packedGroup 5 0x2ac00980b9001201ac0038023001e0074132803f007245b200ec009003a00fc07e9141005b002403c806b000a58b4018814e803b00244ed80391721003e00980b9001201ac0118005000e1924017961d2a6e0914026801d04ba50ac08382310bd200d48c34001800200fc007801f0406025c041401d8c4a011c07a4007802602e42d884050046113400e80250a6610d4243826504ba01e4016803f05921d8c00390a3007a403200ec013080a008c22680b90a6610d4243826504ba00b40198051000602b400e8e2c80670c1421a84050046113405c80ab05460d1c8c382952c9e0dcc0258715056a4a7200ece650569004e009801d000a00cc3248b57139a2c645aa80130b2a02ac59b818f102e1cbc3ef8f2b169900ce05c803327da105412182888067091402095370092220c02780430066011a00ec01300aa0c3400e941700f1007600980ab00aa00145ab866b061a00ec05c8421166e273458c8b4f003a2d340de96030e5e1dec38988cf01a20f7c1f281fa80ab004c01d904c80a7178c0998028803f0094003801f1e7601ec851400380b2000a028c05d0005013603b8002801b083400640098012000a025c63b0005012643d8002808f24c4001404383de000a020c851000500b63ec8002803f009400390a3212a232400f4023800a08cc004834704be09842ea823304aa01a40168022807f015c164402da2d60164324802500f20b24090802c80470954130825f230e58b4011805d004a01e44a681a9059204841f78050804702ac3248023065d00f625981168073001407c962d0bf500d6b168714805b18ec0164031a0a64e02016c017253a0102015c1b505be08bc5978b6d012604cc1274029857a024c29482df0cd600fc01487030e4e1fd402482170ff6078a014c6d3033604544654023804a02ec021401184760042010c22100050036014800301f21a1c00a800523a609c48f5842f14560b7c05589dd13ae276c0f389d50cde1b8a001c2331146000c4e28005014a000c4f98017053e03e44d6939913da0eb497689e88007000c0028b13005200da001c02100060054114873d0bc6029411283ff0266008a001c01500062c44014800c800700ac2828b070006575c582400387fe10a4585800304e22c32015c3ff0cd6008442591d3014a079c0058a868043008454280a5046500864f08005174200ac5ca8021173e563c1ff402b972e2c0c014c00b23a5008600280150cfe2e840108a8523d62e62010cb9704822e545cc867f037e10d41998b9d07fe499439987290da60b0c23185e1077e05741f282ee803f12cc183401d966e27345f481e08027014c11940098026) (q (ReplayFast.packedGroup 4 0x4001800b000a00dc0008003001600848f282d11146002406180011146001c0e89399075a30a461192ed1849002655180c3000f021c00040038002479416881e700fa108401086870396228c00a800505f20984001842f001a00240038b6300020b445b0836101ca15f42b74007800200348f282d103ce01f4055852911460054002827123c6116c0038011001d001e0008015000a001a008c00105a2079c0558011002603b4597885b00a5004e00082d103ce0ac42b7857d017600aa008c0ab10be2ccc97495a500510026000842f03ce0054002800904e2000400a800516c604245b04009815614a4004800f970e2cd45ba8b7b09062e02004c0ab0a520b7c335800911622cbc5b685e30266164c082822f008a193a004cb7316f22dfc97485f28007000401080a723ca09840e5868705f20b4445180150012000c00091e505a2072c34382f90179000e00180ab0a520b7c04989cd000202ac33582d103ce046408f8b55165215bc2da80268013079c5a489cd0002029c18c8b4d08c603b400c8e7a800f006c117400383ee005c14283c103b5000600e800f002602e4004806b000e008c001800104ca00fc01c801e8003000c0048079004a01ac0028001002212fc0169187073e169c02d401d801e004c05c8009000a0144b169140801f) (ReplayFast.packedGroup 0 0x123a6)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok33502 : (runProg 6 (evenMask 217) (s33502,get4 s33502 0) p33502).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H3_R1_H1_R1_H3_R1_H3_R1_H3_R1.H3 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z113 := (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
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
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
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
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z371 := (m.upC 7 0 [3, 15, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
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
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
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
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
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
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z733 := (m.upC 14 0 [12, 30] (by decide))
  have Z734 := (m.upC 14 0 [12, 46] (by decide))
  have Z737 := (m.upC 14 0 [10, 46] (by decide))
  have Z738 := (m.upC 14 0 [6, 30] (by decide))
  have Z741 := (m.lowC 14 0 [15, 12, 10, 6, 30, 46] (by decide))
  have Z742 := (m.upC 14 1 [15, 12] (by decide))
  have Z743 := (m.upC 14 1 [15, 10] (by decide))
  have Z744 := (m.upC 14 1 [15, 6] (by decide))
  have Z745 := (m.upC 14 1 [15, 30] (by decide))
  have Z747 := (m.upC 14 1 [12, 10] (by decide))
  have Z748 := (m.upC 14 1 [12, 6] (by decide))
  have Z749 := (m.upC 14 1 [12, 30] (by decide))
  have Z751 := (m.upC 14 1 [10, 6] (by decide))
  have Z752 := (m.upC 14 1 [10, 30] (by decide))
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
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1026 := (m.upC 20 0 [21, 22, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1045 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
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
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1096 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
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
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1321 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1333 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1345 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1383 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1492 := (m.upC 28 1 [24, 12, 60] (by decide))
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
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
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
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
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
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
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
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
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
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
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
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1980 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2087 := (m.upC 40 0 [41, 42, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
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
  have Z2148 := (m.upC 41 0 [43, 45, 57] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2153 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2155 := (m.upC 41 0 [45, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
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
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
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
  have Z2399 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2492 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
  have Z2518 := (m.upC 48 0 [52, 56] (by decide))
  have Z2524 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2530 := (m.upC 48 1 [50, 52] (by decide))
  have Z2531 := (m.upC 48 1 [50, 56] (by decide))
  have Z2532 := (m.upC 48 1 [50, 32] (by decide))
  have Z2534 := (m.upC 48 1 [52, 56] (by decide))
  have Z2535 := (m.upC 48 1 [52, 32] (by decide))
  have Z2537 := (m.upC 48 1 [56, 32] (by decide))
  have Z2540 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2543 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2546 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2549 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2609 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2634 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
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
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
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
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2927 := (m.upC 56 0 [58, 48, 24] (by decide))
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
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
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
  have Z3068 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3073 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3075 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3079 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3080 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3100 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3109 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3126 := (m.upC 60 0 [61, 62, 52] (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3139 := (m.upC 60 0 [62, 52, 28] (by decide))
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
  have Z3188 := (m.upC 61 0 [63, 57, 53] (by decide))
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
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3213 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3217 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3218 := (m.upC 61 1 [63, 53, 29] (by decide))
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
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3349 := (m.bitC 2 5 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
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
  have Z3686 := (m.bitC 38 4 (by decide))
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
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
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
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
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
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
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
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4021 := (m.poolC true [7, 41] [16] 0 0 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4045 := (m.poolC true [7, 61] [16] 0 0 (by decide))
  have Z4047 := (m.poolC true [7, 61] [32] 0 0 (by decide))
  have Z4048 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4059 := (m.poolC true [11, 21] [32] 0 0 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4109 := (m.poolC true [11, 55] [16] 0 0 (by decide))
  have Z4111 := (m.poolC true [11, 55] [32] 0 0 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4125 := (m.poolC true [13, 21] [16] 0 0 (by decide))
  have Z4127 := (m.poolC true [13, 21] [32] 0 0 (by decide))
  have Z4132 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4153 := (m.poolC true [13, 37] [16] 0 0 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4263 := (m.poolC true [21, 26] [32] 0 0 (by decide))
  have Z4272 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4276 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4287 := (m.poolC true [21, 41] [32] 0 0 (by decide))
  have Z4288 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4307 := (m.poolC true [21, 59] [32] 0 0 (by decide))
  have Z4308 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4312 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4328 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4336 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4341 := (m.poolC true [22, 41] [16] 0 0 (by decide))
  have Z4343 := (m.poolC true [22, 41] [32] 0 0 (by decide))
  have Z4344 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4368 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4423 := (m.poolC true [26, 28] [32] 0 0 (by decide))
  have Z4428 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [31, 44] [32] 0 1 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4552 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4553 := (m.poolC true [35, 37] [16] 0 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 44] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [37, 44] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4661 := (m.poolC true [41, 55] [16] 0 0 (by decide))
  have Z4663 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4664 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 21, 44] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 44] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 44] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 44] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 44, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 44, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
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
  have Z4949 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 22, 44] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 44] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [21, 22, 44] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [22, 28, 35] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [22, 35, 44] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [26, 38, 44] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [28, 35, 38] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 44] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 44, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 44] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 44, 61] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5883 := (m.poolC false [9] [30, 46] 1 0 (by decide))
  have Z5915 := (m.poolC false [33] [30, 46] 1 0 (by decide))
  have Z5943 := (m.poolC false [51] [30, 46] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [30] 1 0 (by decide))
  have Z5965 := (m.poolC false [3, 18] [30] 0 0 (by decide))
  have Z5966 := (m.poolC false [3, 18] [30] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 29] [30] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5995 := (m.poolC false [3, 34] [46] 0 0 (by decide))
  have Z5999 := (m.poolC false [3, 36] [46] 0 0 (by decide))
  have Z6006 := (m.poolC false [3, 40] [30] 1 0 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6011 := (m.poolC false [3, 43] [46] 0 0 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6027 := (m.poolC false [3, 57] [46] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6038 := (m.poolC false [5, 18] [30] 1 0 (by decide))
  have Z6039 := (m.poolC false [5, 18] [46] 0 0 (by decide))
  have Z6043 := (m.poolC false [5, 20] [46] 0 0 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 29] [30] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6078 := (m.poolC false [5, 40] [30] 1 0 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6083 := (m.poolC false [5, 43] [46] 0 0 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6099 := (m.poolC false [5, 57] [46] 0 0 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 27] [30] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 29] [30] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6146 := (m.poolC false [9, 40] [30] 1 0 (by decide))
  have Z6151 := (m.poolC false [9, 43] [46] 0 0 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6158 := (m.poolC false [9, 51] [30] 1 0 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6162 := (m.poolC false [9, 53] [30] 1 0 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6167 := (m.poolC false [9, 57] [46] 0 0 (by decide))
  have Z6234 := (m.poolC false [18, 20] [30] 1 0 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6250 := (m.poolC false [18, 29] [30] 1 0 (by decide))
  have Z6254 := (m.poolC false [18, 33] [30] 1 0 (by decide))
  have Z6255 := (m.poolC false [18, 33] [46] 0 0 (by decide))
  have Z6258 := (m.poolC false [18, 34] [30] 1 0 (by decide))
  have Z6274 := (m.poolC false [18, 43] [30] 1 0 (by decide))
  have Z6282 := (m.poolC false [18, 51] [30] 1 0 (by decide))
  have Z6286 := (m.poolC false [18, 53] [30] 1 0 (by decide))
  have Z6287 := (m.poolC false [18, 53] [46] 0 0 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6291 := (m.poolC false [18, 57] [46] 0 0 (by decide))
  have Z6302 := (m.poolC false [20, 27] [30] 1 0 (by decide))
  have Z6306 := (m.poolC false [20, 29] [30] 1 0 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6326 := (m.poolC false [20, 40] [30] 1 0 (by decide))
  have Z6331 := (m.poolC false [20, 43] [46] 0 0 (by decide))
  have Z6335 := (m.poolC false [20, 45] [46] 0 0 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6343 := (m.poolC false [20, 53] [46] 0 0 (by decide))
  have Z6402 := (m.poolC false [24, 27] [30] 1 0 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6442 := (m.poolC false [24, 53] [30] 1 0 (by decide))
  have Z6445 := (m.poolC false [24, 57] [30] 0 0 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6447 := (m.poolC false [24, 57] [46] 0 0 (by decide))
  have Z6450 := (m.poolC false [27, 29] [30] 1 0 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6470 := (m.poolC false [27, 40] [30] 1 0 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6486 := (m.poolC false [27, 53] [30] 1 0 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6491 := (m.poolC false [27, 57] [46] 0 0 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6499 := (m.poolC false [29, 34] [46] 0 0 (by decide))
  have Z6510 := (m.poolC false [29, 40] [30] 1 0 (by decide))
  have Z6522 := (m.poolC false [29, 51] [30] 1 0 (by decide))
  have Z6526 := (m.poolC false [29, 53] [30] 1 0 (by decide))
  have Z6530 := (m.poolC false [29, 57] [30] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6546 := (m.poolC false [33, 40] [30] 1 0 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6551 := (m.poolC false [33, 43] [46] 0 0 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6567 := (m.poolC false [33, 57] [46] 0 0 (by decide))
  have Z6571 := (m.poolC false [34, 36] [46] 0 0 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6583 := (m.poolC false [34, 43] [46] 0 0 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6611 := (m.poolC false [36, 43] [46] 0 0 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6627 := (m.poolC false [36, 57] [46] 0 0 (by decide))
  have Z6655 := (m.poolC false [40, 43] [46] 0 0 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6662 := (m.poolC false [40, 51] [30] 1 0 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6666 := (m.poolC false [40, 53] [30] 1 0 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6669 := (m.poolC false [40, 57] [30] 0 0 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6671 := (m.poolC false [40, 57] [46] 0 0 (by decide))
  have Z6675 := (m.poolC false [43, 45] [46] 0 0 (by decide))
  have Z6679 := (m.poolC false [43, 51] [46] 0 0 (by decide))
  have Z6683 := (m.poolC false [43, 53] [46] 0 0 (by decide))
  have Z6687 := (m.poolC false [43, 57] [46] 0 0 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6699 := (m.poolC false [45, 57] [46] 0 0 (by decide))
  have Z6702 := (m.poolC false [51, 53] [30] 1 0 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6707 := (m.poolC false [51, 57] [46] 0 0 (by decide))
  have Z6711 := (m.poolC false [53, 57] [46] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 24, 27] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 24, 36] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 24, 43] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 24, 45] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 27, 40] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 29, 36] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 40] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 40, 45] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 40, 53] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 27, 40] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 29, 36] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 40] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 40, 43] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 40, 45] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 45, 57] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 18, 45] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 29, 36] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 29, 40] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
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
  have Z7139 := (m.poolC false [9, 34, 40] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 40, 43] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [18, 24, 27] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [18, 29, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [18, 29, 36] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [18, 29, 43] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [18, 36, 43] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [20, 24, 36] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [20, 24, 51] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [20, 27, 45] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [20, 29, 40] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [20, 29, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [20, 36, 57] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [20, 40, 57] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [20, 51, 57] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [24, 27, 43] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [24, 27, 51] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [27, 29, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [27, 29, 36] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [27, 29, 40] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [27, 34, 40] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [27, 34, 45] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [27, 36, 45] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [27, 36, 57] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [27, 40, 43] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [27, 40, 45] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [27, 40, 51] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [27, 40, 53] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 40] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [29, 34, 57] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 36, 45] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 36, 51] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 36, 53] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [29, 36, 57] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [29, 40, 43] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 40, 51] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [29, 40, 57] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [29, 43, 53] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 40, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 40, 43] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 45, 57] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [36, 40, 45] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 43, 57] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 45, 57] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [40, 43, 51] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [40, 43, 57] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h36 h38 h40 h76 h82 h84 h86 h88 h90 h104 h106 h112 h116
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u40 := posOk (f:=f) (i:=40) ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mpr h40)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := posOk (f:=f) (i:=82) ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mpr h82)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u18 := (R u82 Z864 82)
  have u66 := (R u90 (R u84 (R u82 Z904 82) 84) 90)
  have u114 := (R u90 (R u84 (R u82 Z905 82) 84) 90)
  have u20 := (R u84 Z970 84)
  have u83 := (R u88 (R u84 (R u82 Z997 82) 84) 88)
  have u92 := (R u88 (R u84 (R u82 Z1007 82) 84) 88)
  have u68 := (R u88 (R u84 (R u82 Z1008 82) 84) 88)
  have u24 := (R u88 Z1182 88)
  have u26 := (R u90 Z1288 90)
  have u48 := (R u112 Z2454 112)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u81 := (R u113 (R u82 (R u65 Z847 65) 82) 113)
  have u111 := (R u127 (R u112 (R u79 Z2437 79) 112) 127)
  have good : Claims4 f s33502 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3885,(R (R Z7295 u83 83) u92 92),(R u1 Z3 1)⟩,⟨Z1086,(R Z4986 u76 76),Z1086,Z1086⟩,⟨Z2211,(R Z5632 u106 106),Z2211,Z2211⟩,⟨Z3188,Z6538,Z3188,Z3188⟩⟩,⟨⟨Z275,(R Z4444 u106 106),Z7587,Z275⟩,⟨Z1400,(R Z5086 u86 86),Z1400,Z1400⟩,⟨(R Z2399 u106 106),Z5738,(R Z2399 u106 106),(R Z2399 u106 106)⟩,⟨(R u127 Z3297 127),(R Z6747 u68 68),(R u127 Z3297 127),(R u127 Z3297 127)⟩⟩,⟨⟨(R u15 Z517 15),(R (R Z4742 u38 38) u76 76),Z7711,(R u15 Z517 15)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z5314 u86 86),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨Z2755,Z5830,Z2755,Z2755⟩,⟨Z3540,(R Z6883 u68 68),Z3540,Z3540⟩⟩,⟨⟨Z720,(R Z4870 u38 38),Z720,Z720⟩,⟨Z1968,(R Z5411 u86 86),Z1968,Z1968⟩,⟨(R Z2989 u26 26),(R Z6090 u116 116),(R Z2989 u26 26),(R Z2989 u26 26)⟩,⟨Z3724,Z7036,Z3724,Z3724⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R Z4088 u38 38) u76 76),(R Z7344 u83 83),(R u1 Z37 1)⟩,⟨(R u88 (R u84 Z1213 84) 88),(R Z5009 u76 76),(R u88 (R u84 Z1213 84) 88),(R u88 (R u84 Z1213 84) 88)⟩,⟨Z2242,Z5662,Z2242,Z2242⟩,⟨Z3214,Z6607,Z3214,Z3214⟩⟩,⟨⟨(R u79 Z331 79),Z4536,(R (R Z7640 u92 92) u116 116),(R u79 Z331 79)⟩,⟨Z1490,Z5127,Z1490,Z1490⟩,⟨(R u49 Z2518 49),(R (R Z5761 u36 36) u106 106),(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨Z3352,(R (R Z6806 u68 68) u92 92),Z3352,Z3352⟩⟩,⟨⟨Z580,Z4763,Z7744,Z580⟩,⟨(R Z1787 u36 36),(R Z5349 u86 86),(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨Z2806,Z5856,Z2806,Z2806⟩,⟨Z3591,(R Z6923 u83 83),Z3591,Z3591⟩⟩,⟨⟨(R u79 Z744 79),Z4896,(R u79 Z744 79),(R u79 Z744 79)⟩,⟨Z2022,Z5453,Z2022,Z2022⟩,⟨(R u127 Z3050 127),Z6162,(R u127 Z3050 127),(R u127 Z3050 127)⟩,⟨Z3763,(R Z7104 u116 116),Z3763,Z3763⟩⟩⟩,⟨⟨⟨Z152,(R Z4155 u38 38),(R (R Z7395 u83 83) u116 116),Z152⟩,⟨(R Z1260 u26 26),(R (R Z5027 u38 38) u76 76),(R Z1260 u26 26),(R Z1260 u26 26)⟩,⟨Z2319,Z5695,Z2319,Z2319⟩,⟨(R u63 Z3234 63),Z6683,(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨(R u88 Z382 88),(R Z4604 u38 38),(R (R Z7664 u92 92) u116 116),(R u88 Z382 88)⟩,⟨Z1515,Z5147,Z1515,Z1515⟩,⟨(R u49 Z2595 49),(R Z5782 u36 36),(R u49 Z2595 49),(R u49 Z2595 49)⟩,⟨Z3432,(R (R Z6825 u68 68) u92 92),Z3432,Z3432⟩⟩,⟨⟨(R u79 Z656 79),(R Z4803 u36 36),Z7782,(R u79 Z656 79)⟩,⟨(R (R Z1866 u68 68) u104 104),(R Z5368 u86 86),(R (R Z1866 u68 68) u104 104),(R (R Z1866 u68 68) u104 104)⟩,⟨(R u127 Z2852 127),(R Z5978 u68 68),(R u127 Z2852 127),(R u127 Z2852 127)⟩,⟨Z3639,(R Z6974 u92 92),Z3639,Z3639⟩⟩,⟨⟨(R u79 Z786 79),(R Z4919 u76 76),(R u79 Z786 79),(R u79 Z786 79)⟩,⟨Z2108,(R Z5489 u106 106),Z2108,Z2108⟩,⟨Z3091,(R Z6291 u83 83),Z3091,Z3091⟩,⟨Z3817,Z7122,Z3817,Z3817⟩⟩⟩,⟨⟨⟨(R u65 Z232 65),(R Z4308 u86 86),(R Z7441 u116 116),(R u65 Z232 65)⟩,⟨(R u90 (R u82 Z1332 82) 90),(R Z5049 u76 76),(R u90 (R u82 Z1332 82) 90),(R u90 (R u82 Z1332 82) 90)⟩,⟨Z2358,(R Z5719 u38 38),Z2358,Z2358⟩,⟨(R u127 Z3259 127),(R Z6723 u68 68),(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨(R u65 Z450 65),(R Z4672 u106 106),(R (R Z7686 u92 92) u116 116),(R u65 Z450 65)⟩,⟨(R u127 (R u79 Z1589 79) 127),Z5167,(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨Z2700,(R Z5806 u38 38),Z2700,Z2700⟩,⟨Z3467,(R Z6847 u68 68),Z3467,Z3467⟩⟩,⟨⟨Z696,(R Z4849 u36 36),(R Z7846 u116 116),Z696⟩,⟨Z1911,(R (R Z5388 u38 38) u86 86),Z1911,Z1911⟩,⟨(R u113 Z2940 113),(R Z6027 u68 68),(R u113 Z2940 113),(R u113 Z2940 113)⟩,⟨Z3691,(R Z6998 u116 116),Z3691,Z3691⟩⟩,⟨⟨Z1026,(R Z4954 u76 76),Z1026,Z1026⟩,⟨Z2144,Z5606,Z2144,Z2144⟩,⟨(R u63 Z3127 63),Z6447,(R u63 Z3127 63),(R u63 Z3127 63)⟩,⟨Z3861,Z7143,Z3861,Z3861⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),(R Z4012 u36 36),(R Z7330 u83 83),(R u1 Z8 1)⟩,⟨(R Z1100 u24 24),(R Z4991 u76 76),(R Z1100 u24 24),(R Z1100 u24 24)⟩,⟨Z2218,Z5644,Z2218,Z2218⟩,⟨Z3197,Z6551,Z3197,Z3197⟩⟩,⟨⟨(R (R Z294 u66 66) u86 86),Z4472,Z7611,(R (R Z294 u66 66) u86 86)⟩,⟨(R (R Z1418 u20 20) u26 26),(R Z5093 u38 38),(R (R Z1418 u20 20) u26 26),(R (R Z1418 u20 20) u26 26)⟩,⟨(R u112 Z2492 112),Z5745,(R u112 Z2492 112),(R u112 Z2492 112)⟩,⟨Z3317,(R (R Z6768 u68 68) u83 83),Z3317,Z3317⟩⟩,⟨⟨(R u79 Z550 79),(R Z4746 u76 76),(R Z7724 u116 116),(R u79 Z550 79)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R Z5320 u86 86) u106 106),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R Z2776 u38 38),Z5837,(R Z2776 u38 38),(R Z2776 u38 38)⟩,⟨Z3555,Z6890,Z3555,Z3555⟩⟩,⟨⟨(R u15 Z726 15),(R Z4875 u38 38),(R u15 Z726 15),(R u15 Z726 15)⟩,⟨(R Z1972 u104 104),Z5431,(R Z1972 u104 104),(R Z1972 u104 104)⟩,⟨(R u90 Z2995 90),Z6110,(R u90 Z2995 90),(R u90 Z2995 90)⟩,⟨Z3729,(R Z7062 u83 83),Z3729,Z3729⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4104 u76 76),(R (R Z7350 u83 83) u116 116),(R u1 Z44 1)⟩,⟨(R u88 Z1218 88),(R (R Z5013 u36 36) u76 76),(R u88 Z1218 88),(R u88 Z1218 88)⟩,⟨Z2258,(R Z5667 u36 36),Z2258,Z2258⟩,⟨Z3220,Z6627,Z3220,Z3220⟩⟩,⟨⟨(R u79 Z341 79),(R (R Z4553 u36 36) u38 38),(R Z7647 u92 92),(R u79 Z341 79)⟩,⟨Z1495,(R Z5131 u106 106),Z1495,Z1495⟩,⟨(R u113 Z2532 113),(R Z5766 u36 36),(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨Z3359,(R Z6812 u68 68),Z3359,Z3359⟩⟩,⟨⟨Z588,(R Z4786 u86 86),(R Z7756 u116 116),Z588⟩,⟨Z1797,(R (R Z5353 u36 36) u86 86),Z1797,Z1797⟩,⟨(R u63 Z2815 63),Z5866,(R u63 Z2815 63),(R u63 Z2815 63)⟩,⟨Z3613,(R Z6931 u83 83),Z3613,Z3613⟩⟩,⟨⟨(R u79 Z749 79),Z4903,(R u79 Z749 79),(R u79 Z749 79)⟩,⟨(R (R Z2028 u104 104) u111 111),Z5462,(R (R Z2028 u104 104) u111 111),(R (R Z2028 u104 104) u111 111)⟩,⟨(R u127 Z3061 127),(R Z6234 u83 83),(R u127 Z3061 127),(R u127 Z3061 127)⟩,⟨Z3774,(R Z7108 u92 92),Z3774,Z3774⟩⟩⟩,⟨⟨⟨(R (R Z166 u20 20) u36 36),Z4168,Z7422,(R (R Z166 u20 20) u36 36)⟩,⟨(R u90 Z1267 90),(R Z5031 u76 76),(R u90 Z1267 90),(R u90 Z1267 90)⟩,⟨Z2329,Z5706,Z2329,Z2329⟩,⟨(R u63 Z3239 63),Z6699,(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩,⟨⟨(R u1 Z408 1),(R Z4624 u106 106),(R Z7674 u92 92),(R u1 Z408 1)⟩,⟨Z1529,(R Z5152 u36 36),Z1529,Z1529⟩,⟨(R u49 Z2610 49),(R (R Z5789 u38 38) u106 106),(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3439,(R Z6829 u68 68),Z3439,Z3439⟩⟩,⟨⟨(R u79 Z660 79),Z4827,Z7790,(R u79 Z660 79)⟩,⟨Z1871,(R (R (R Z5373 u36 36) u38 38) u86 86),Z1871,Z1871⟩,⟨(R u40 Z2862 40),(R Z5991 u68 68),(R u40 Z2862 40),(R u40 Z2862 40)⟩,⟨Z3645,(R (R Z6979 u92 92) u116 116),Z3645,Z3645⟩⟩,⟨⟨(R u112 (R u79 Z793 79) 112),(R (R Z4940 u76 76) u86 86),(R u112 (R u79 Z793 79) 112),(R u112 (R u79 Z793 79) 112)⟩,⟨(R Z2130 u106 106),Z5506,(R Z2130 u106 106),(R Z2130 u106 106)⟩,⟨Z3096,Z6311,Z3096,Z3096⟩,⟨Z3828,Z7126,Z3828,Z3828⟩⟩⟩,⟨⟨⟨(R u65 Z239 65),(R Z4336 u38 38),Z7452,(R u65 Z239 65)⟩,⟨Z1341,(R Z5056 u76 76),Z1341,Z1341⟩,⟨(R (R Z2372 u38 38) u48 48),(R Z5724 u38 38),(R (R Z2372 u38 38) u48 48),(R (R Z2372 u38 38) u48 48)⟩,⟨(R u63 Z3265 63),(R (R Z6728 u68 68) u116 116),(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨Z460,Z4704,Z7691,Z460⟩,⟨Z1606,(R Z5173 u106 106),Z1606,Z1606⟩,⟨(R u49 Z2719 49),(R Z5814 u38 38),(R u49 Z2719 49),(R u49 Z2719 49)⟩,⟨Z3505,(R Z6855 u68 68),Z3505,Z3505⟩⟩,⟨⟨Z705,Z4854,(R Z7852 u116 116),Z705⟩,⟨Z1918,(R Z5395 u86 86),Z1918,Z1918⟩,⟨(R u113 Z2952 113),(R Z6039 u83 83),(R u113 Z2952 113),(R u113 Z2952 113)⟩,⟨Z3697,(R Z7013 u116 116),Z3697,Z3697⟩⟩,⟨⟨Z1048,(R Z4958 u76 76),Z1048,Z1048⟩,⟨Z2149,(R Z5611 u36 36),Z2149,Z2149⟩,⟨(R u127 Z3151 127),(R (R Z6482 u92 92) u116 116),(R u127 Z3151 127),(R u127 Z3151 127)⟩,⟨Z3868,Z7158,Z3868,Z3868⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4045,(R (R Z7334 u83 83) u92 92),(R u65 Z24 65)⟩,⟨Z1148,(R Z4999 u76 76),Z1148,Z1148⟩,⟨Z2229,Z5651,Z2229,Z2229⟩,⟨Z3201,Z6563,Z3201,Z3201⟩⟩,⟨⟨Z300,Z4492,(R Z7631 u116 116),Z300⟩,⟨Z1468,Z5100,Z1468,Z1468⟩,⟨(R u112 (R (R Z2502 u104 104) u111 111) 112),Z5752,(R u112 (R (R Z2502 u104 104) u111 111) 112),(R u112 (R (R Z2502 u104 104) u111 111) 112)⟩,⟨Z3321,(R (R Z6777 u68 68) u83 83),Z3321,Z3321⟩⟩,⟨⟨(R u79 Z557 79),(R Z4752 u86 86),Z7728,(R u79 Z557 79)⟩,⟨(R (R Z1735 u36 36) u38 38),(R Z5325 u86 86),(R (R Z1735 u36 36) u38 38),(R (R Z1735 u36 36) u38 38)⟩,⟨Z2781,(R Z5844 u106 106),Z2781,Z2781⟩,⟨Z3572,Z6897,Z3572,Z3572⟩⟩,⟨⟨(R u15 Z732 15),(R Z4884 u106 106),(R u15 Z732 15),(R u15 Z732 15)⟩,⟨Z1977,Z5441,Z1977,Z1977⟩,⟨Z3018,Z6131,Z3018,Z3018⟩,⟨Z3738,(R Z7067 u83 83),Z3738,Z3738⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z4120 u76 76),(R Z7360 u83 83),(R u1 Z91 1)⟩,⟨(R u88 Z1228 88),(R (R Z5018 u36 36) u76 76),(R u88 Z1228 88),(R u88 Z1228 88)⟩,⟨(R u112 Z2274 112),(R (R Z5673 u38 38) u106 106),(R u112 Z2274 112),(R u112 Z2274 112)⟩,⟨Z3224,(R Z6663 u116 116),Z3224,Z3224⟩⟩,⟨⟨Z349,(R Z4568 u36 36),(R Z7651 u92 92),Z349⟩,⟨Z1500,Z5136,Z1500,Z1500⟩,⟨(R (R u113 (R Z2540 u81 81) 113) u114 114),(R (R Z5771 u36 36) u106 106),(R (R u113 (R Z2540 u81 81) 113) u114 114),(R (R u113 (R Z2540 u81 81) 113) u114 114)⟩,⟨Z3378,(R Z6816 u68 68),Z3378,Z3378⟩⟩,⟨⟨(R u15 Z620 15),(R (R Z4790 u38 38) u86 86),Z7761,(R u15 Z620 15)⟩,⟨Z1808,(R Z5360 u86 86),Z1808,Z1808⟩,⟨(R u127 Z2834 127),Z5915,(R u127 Z2834 127),(R u127 Z2834 127)⟩,⟨Z3617,(R Z6959 u92 92),Z3617,Z3617⟩⟩,⟨⟨(R (R u79 Z757 79) u111 111),(R Z4909 u76 76),(R (R u79 Z757 79) u111 111),(R (R u79 Z757 79) u111 111)⟩,⟨(R (R u40 (R (R Z2052 u36 36) u38 38) 40) u48 48),(R (R Z5466 u36 36) u106 106),(R (R u40 (R (R Z2052 u36 36) u38 38) 40) u48 48),(R (R u40 (R (R Z2052 u36 36) u38 38) 40) u48 48)⟩,⟨Z3071,(R Z6254 u83 83),Z3071,Z3071⟩,⟨Z3797,(R Z7113 u92 92),Z3797,Z3797⟩⟩⟩,⟨⟨⟨(R u1 Z201 1),Z4188,(R Z7429 u92 92),(R u1 Z201 1)⟩,⟨Z1280,(R (R Z5037 u76 76) u106 106),Z1280,Z1280⟩,⟨(R Z2342 u111 111),(R (R Z5710 u36 36) u106 106),(R Z2342 u111 111),(R Z2342 u111 111)⟩,⟨(R u127 Z3248 127),Z6711,(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨(R u1 Z426 1),Z4644,(R Z7678 u92 92),(R u1 Z426 1)⟩,⟨(R u90 Z1538 90),(R Z5157 u38 38),(R u90 Z1538 90),(R u90 Z1538 90)⟩,⟨Z2652,(R (R Z5796 u38 38) u106 106),Z2652,Z2652⟩,⟨Z3455,(R Z6834 u68 68),Z3455,Z3455⟩⟩,⟨⟨Z688,Z4836,(R Z7809 u116 116),Z688⟩,⟨(R Z1896 u38 38),(R (R Z5377 u36 36) u86 86),(R Z1896 u38 38),(R Z1896 u38 38)⟩,⟨(R u88 Z2889 88),(R Z6007 u68 68),(R u88 Z2889 88),(R u88 Z2889 88)⟩,⟨Z3661,Z6983,Z3661,Z3661⟩⟩,⟨⟨(R u49 (R u1 Z831 1) 49),(R (R Z4944 u76 76) u86 86),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨Z2135,(R Z5589 u38 38),Z2135,Z2135⟩,⟨(R (R Z3119 u92 92) u116 116),(R Z6338 u116 116),(R (R Z3119 u92 92) u116 116),(R (R Z3119 u92 92) u116 116)⟩,⟨Z3842,Z7131,Z3842,Z3842⟩⟩⟩,⟨⟨⟨Z261,(R Z4344 u106 106),(R Z7486 u116 116),Z261⟩,⟨Z1356,(R Z5077 u86 86),Z1356,Z1356⟩,⟨(R u112 Z2378 112),Z5729,(R u112 Z2378 112),(R u112 Z2378 112)⟩,⟨(R u63 Z3271 63),(R Z6735 u68 68),(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩,⟨⟨(R Z480 u26 26),Z4732,Z7696,(R Z480 u26 26)⟩,⟨(R Z1630 u24 24),Z5178,(R Z1630 u24 24),(R Z1630 u24 24)⟩,⟨(R u113 Z2733 113),(R Z5818 u106 106),(R u113 Z2733 113),(R u113 Z2733 113)⟩,⟨Z3524,(R Z6872 u68 68),Z3524,Z3524⟩⟩,⟨⟨Z710,(R (R Z4859 u36 36) u38 38),Z710,Z710⟩,⟨Z1923,(R (R Z5400 u86 86) u106 106),Z1923,Z1923⟩,⟨(R u113 Z2958 113),Z6062,(R u113 Z2958 113),(R u113 Z2958 113)⟩,⟨Z3708,Z7026,Z3708,Z3708⟩⟩,⟨⟨Z1069,(R Z4964 u76 76),Z1069,Z1069⟩,⟨Z2153,(R Z5616 u36 36),Z2153,Z2153⟩,⟨(R u127 Z3162 127),Z6494,(R u127 Z3162 127),(R u127 Z3162 127)⟩,⟨Z3876,(R Z7164 u116 116),Z3876,Z3876⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R (R Z4059 u76 76) u86 86),(R (R (R Z7340 u83 83) u92 92) u116 116),(R u65 Z30 65)⟩,⟨(R u88 Z1158 88),(R (R Z5003 u38 38) u76 76),(R u88 Z1158 88),(R u88 Z1158 88)⟩,⟨(R Z2237 u111 111),Z5655,(R Z2237 u111 111),(R Z2237 u111 111)⟩,⟨Z3209,Z6579,Z3209,Z3209⟩⟩,⟨⟨(R u15 Z317 15),(R Z4520 u38 38),(R Z7635 u92 92),(R u15 Z317 15)⟩,⟨Z1478,(R Z5118 u38 38),Z1478,Z1478⟩,⟨(R u49 Z2509 49),(R (R Z5756 u36 36) u38 38),(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨Z3326,(R Z6783 u68 68),Z3326,Z3326⟩⟩,⟨⟨Z573,(R Z4758 u36 36),Z7736,Z573⟩,⟨(R (R (R Z1762 u66 66) u106 106) u114 114),(R (R Z5342 u36 36) u86 86),(R (R (R Z1762 u66 66) u106 106) u114 114),(R (R (R Z1762 u66 66) u106 106) u114 114)⟩,⟨(R (R Z2801 u86 86) u114 114),(R Z5851 u106 106),(R (R Z2801 u86 86) u114 114),(R (R Z2801 u86 86) u114 114)⟩,⟨Z3585,(R Z6917 u83 83),Z3585,Z3585⟩⟩,⟨⟨(R u15 Z738 15),Z4891,(R u15 Z738 15),(R u15 Z738 15)⟩,⟨Z2003,(R Z5445 u38 38),Z2003,Z2003⟩,⟨(R u63 Z3035 63),Z6151,(R u63 Z3035 63),(R u63 Z3035 63)⟩,⟨Z3745,Z7074,Z3745,Z3745⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4140,(R Z7372 u83 83),(R u65 Z127 65)⟩,⟨Z1254,(R (R (R Z5022 u38 38) u76 76) u106 106),Z1254,Z1254⟩,⟨Z2295,(R Z5680 u106 106),Z2295,Z2295⟩,⟨Z3228,Z6670,Z3228,Z3228⟩⟩,⟨⟨(R u40 Z360 40),(R Z4588 u36 36),(R Z7658 u92 92),(R u40 Z360 40)⟩,⟨Z1508,Z5140,Z1508,Z1508⟩,⟨(R u49 Z2546 49),(R Z5776 u36 36),(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨Z3413,(R (R Z6820 u68 68) u92 92),Z3413,Z3413⟩⟩,⟨⟨(R u79 Z645 79),(R Z4796 u86 86),(R Z7766 u116 116),(R u79 Z645 79)⟩,⟨Z1815,(R (R Z5364 u38 38) u86 86),Z1815,Z1815⟩,⟨(R u127 Z2846 127),(R Z5958 u68 68),(R u127 Z2846 127),(R u127 Z2846 127)⟩,⟨Z3632,Z6970,Z3632,Z3632⟩⟩,⟨⟨(R u15 Z761 15),(R (R Z4914 u76 76) u106 106),(R u15 Z761 15),(R u15 Z761 15)⟩,⟨Z2083,(R Z5472 u36 36),Z2083,Z2083⟩,⟨Z3080,(R (R Z6282 u83 83) u116 116),Z3080,Z3080⟩,⟨Z3811,(R Z7117 u92 92),Z3811,Z3811⟩⟩⟩,⟨⟨⟨(R u65 Z221 65),(R (R Z4280 u38 38) u86 86),(R Z7433 u92 92),(R u65 Z221 65)⟩,⟨(R u90 Z1321 90),(R Z5042 u76 76),(R u90 Z1321 90),(R u90 Z1321 90)⟩,⟨(R Z2347 u111 111),(R Z5715 u36 36),(R Z2347 u111 111),(R Z2347 u111 111)⟩,⟨(R u127 Z3253 127),(R Z6718 u68 68),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R u65 Z441 65),(R Z4661 u106 106),(R (R Z7682 u92 92) u116 116),(R u65 Z441 65)⟩,⟨(R u63 (R u15 Z1563 15) 63),(R Z5163 u38 38),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R (R Z2670 u20 20) u36 36),(R (R Z5801 u38 38) u106 106),(R (R Z2670 u20 20) u36 36),(R (R Z2670 u20 20) u36 36)⟩,⟨Z3462,(R Z6838 u68 68),Z3462,Z3462⟩⟩,⟨⟨Z692,(R Z4840 u38 38),Z7836,Z692⟩,⟨Z1901,(R (R Z5382 u38 38) u86 86),Z1901,Z1901⟩,⟨(R u49 Z2920 49),(R (R Z6019 u68 68) u116 116),(R u49 Z2920 49),(R u49 Z2920 49)⟩,⟨Z3668,(R Z6989 u116 116),Z3668,Z3668⟩⟩,⟨⟨(R Z940 u20 20),(R (R Z4949 u76 76) u86 86),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z2140,Z5600,Z2140,Z2140⟩,⟨(R (R Z3123 u92 92) u116 116),(R Z6438 u116 116),(R (R Z3123 u92 92) u116 116),(R (R Z3123 u92 92) u116 116)⟩,⟨Z3854,Z7135,Z3854,Z3854⟩⟩⟩,⟨⟨⟨(R Z270 u38 38),Z4428,(R Z7576 u92 92),(R Z270 u38 38)⟩,⟨(R (R Z1388 u83 83) u92 92),(R (R Z5081 u86 86) u106 106),(R (R Z1388 u83 83) u92 92),(R (R Z1388 u83 83) u92 92)⟩,⟨(R u112 Z2388 112),(R Z5733 u106 106),(R u112 Z2388 112),(R u112 Z2388 112)⟩,⟨(R u127 (R u112 Z3293 112) 127),(R Z6742 u68 68),(R u127 (R u112 Z3293 112) 127),(R u127 (R u112 Z3293 112) 127)⟩⟩,⟨⟨(R Z485 u26 26),(R Z4738 u76 76),Z7704,(R Z485 u26 26)⟩,⟨(R Z1655 u92 92),Z5186,(R Z1655 u92 92),(R Z1655 u92 92)⟩,⟨(R u113 Z2744 113),Z5825,(R u113 Z2744 113),(R u113 Z2744 113)⟩,⟨Z3531,(R Z6877 u68 68),Z3531,Z3531⟩⟩,⟨⟨Z715,(R Z4865 u36 36),Z715,Z715⟩,⟨Z1958,(R Z5406 u86 86),Z1958,Z1958⟩,⟨Z2968,Z6078,Z2968,Z2968⟩,⟨Z3718,(R Z7031 u116 116),Z3718,Z3718⟩⟩,⟨⟨(R (R Z1074 u81 81) u86 86),(R (R Z4982 u38 38) u76 76),(R (R Z1074 u81 81) u86 86),(R (R Z1074 u81 81) u86 86)⟩,⟨Z2157,(R Z5624 u38 38),Z2157,Z2157⟩,⟨(R u127 Z3166 127),(R Z6522 u116 116),(R u127 Z3166 127),(R u127 Z3166 127)⟩,⟨Z3880,Z7169,Z3880,Z3880⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3886,(R Z7296 u83 83),(R u1 Z4 1)⟩,⟨Z1096,(R Z4988 u76 76),Z1096,Z1096⟩,⟨Z2212,(R Z5635 u106 106),Z2212,Z2212⟩,⟨Z3194,Z6539,Z3194,Z3194⟩⟩,⟨⟨Z277,Z4448,Z7595,Z277⟩,⟨Z1401,(R Z5087 u86 86),Z1401,Z1401⟩,⟨(R u63 (R u15 Z2417 15) 63),Z5740,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨(R u127 (R u112 Z3298 112) 127),(R (R Z6764 u68 68) u83 83),(R u127 (R u112 Z3298 112) 127),(R u127 (R u112 Z3298 112) 127)⟩⟩,⟨⟨(R u15 Z518 15),(R Z4743 u76 76),Z7718,(R u15 Z518 15)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z5315 u86 86),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨Z2764,Z5831,Z2764,Z2764⟩,⟨Z3542,(R Z6885 u83 83),Z3542,Z3542⟩⟩,⟨⟨Z721,(R Z4871 u38 38),Z721,Z721⟩,⟨Z1969,(R Z5415 u86 86),Z1969,Z1969⟩,⟨(R Z2990 u26 26),Z6095,(R Z2990 u26 26),(R Z2990 u26 26)⟩,⟨Z3725,(R (R Z7056 u83 83) u92 92),Z3725,Z3725⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4092 u76 76),(R Z7345 u83 83),(R u1 Z39 1)⟩,⟨(R u88 (R u84 Z1214 84) 88),(R Z5010 u76 76),(R u88 (R u84 Z1214 84) 88),(R u88 (R u84 Z1214 84) 88)⟩,⟨Z2245,(R (R Z5663 u36 36) u38 38),Z2245,Z2245⟩,⟨Z3215,Z6611,Z3215,Z3215⟩⟩,⟨⟨(R u79 Z334 79),Z4544,(R Z7641 u92 92),(R u79 Z334 79)⟩,⟨Z1491,(R Z5128 u36 36),Z1491,Z1491⟩,⟨(R u49 Z2524 49),(R Z5762 u36 36),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3353,(R Z6807 u68 68),Z3353,Z3353⟩⟩,⟨⟨Z581,Z4765,Z7747,Z581⟩,⟨(R Z1788 u36 36),(R Z5350 u86 86),(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R u63 Z2808 63),Z5860,(R u63 Z2808 63),(R u63 Z2808 63)⟩,⟨Z3593,(R Z6927 u83 83),Z3593,Z3593⟩⟩,⟨⟨(R u79 Z745 79),Z4897,(R u79 Z745 79),(R u79 Z745 79)⟩,⟨(R (R Z2024 u104 104) u111 111),(R Z5454 u36 36),(R (R Z2024 u104 104) u111 111),(R (R Z2024 u104 104) u111 111)⟩,⟨(R u127 Z3051 127),Z6163,(R u127 Z3051 127),(R u127 Z3051 127)⟩,⟨Z3765,Z7105,Z3765,Z3765⟩⟩⟩,⟨⟨⟨(R Z162 u20 20),(R Z4156 u38 38),(R Z7397 u83 83),(R Z162 u20 20)⟩,⟨(R u90 Z1262 90),(R (R Z5028 u38 38) u76 76),(R u90 Z1262 90),(R u90 Z1262 90)⟩,⟨Z2326,Z5699,Z2326,Z2326⟩,⟨(R u63 Z3235 63),Z6687,(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨(R u88 Z393 88),(R Z4612 u38 38),(R Z7665 u92 92),(R u88 Z393 88)⟩,⟨Z1516,(R (R Z5148 u36 36) u38 38),Z1516,Z1516⟩,⟨(R u49 Z2597 49),(R Z5786 u36 36),(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3433,(R (R (R Z6826 u68 68) u92 92) u116 116),Z3433,Z3433⟩⟩,⟨⟨(R u79 Z657 79),(R Z4806 u106 106),Z7786,(R u79 Z657 79)⟩,⟨(R (R (R Z1867 u68 68) u104 104) u116 116),(R Z5370 u86 86),(R (R (R Z1867 u68 68) u104 104) u116 116),(R (R (R Z1867 u68 68) u104 104) u116 116)⟩,⟨Z2855,(R (R Z5982 u68 68) u92 92),Z2855,Z2855⟩,⟨Z3641,(R Z6976 u92 92),Z3641,Z3641⟩⟩,⟨⟨(R u79 Z787 79),(R Z4920 u76 76),(R u79 Z787 79),(R u79 Z787 79)⟩,⟨Z2121,(R Z5491 u106 106),Z2121,Z2121⟩,⟨Z3092,(R Z6302 u92 92),Z3092,Z3092⟩,⟨Z3820,Z7123,Z3820,Z3820⟩⟩⟩,⟨⟨⟨(R u65 Z233 65),(R Z4312 u86 86),Z7442,(R u65 Z233 65)⟩,⟨(R u90 Z1333 90),(R Z5050 u76 76),(R u90 Z1333 90),(R u90 Z1333 90)⟩,⟨Z2367,(R Z5720 u38 38),Z2367,Z2367⟩,⟨(R u127 Z3261 127),(R Z6725 u68 68),(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨(R u65 Z452 65),Z4676,(R Z7687 u92 92),(R u65 Z452 65)⟩,⟨(R u127 (R u79 Z1595 79) 127),Z5169,(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u49 Z2701 49),(R Z5808 u38 38),(R u49 Z2701 49),(R u49 Z2701 49)⟩,⟨Z3498,(R Z6851 u68 68),Z3498,Z3498⟩⟩,⟨⟨Z697,(R Z4850 u38 38),(R Z7847 u116 116),Z697⟩,⟨Z1912,(R (R Z5389 u38 38) u86 86),Z1912,Z1912⟩,⟨(R u113 Z2943 113),Z6030,(R u113 Z2943 113),(R u113 Z2943 113)⟩,⟨Z3692,Z7000,Z3692,Z3692⟩⟩,⟨⟨Z1038,(R Z4955 u76 76),Z1038,Z1038⟩,⟨Z2145,Z5607,Z2145,Z2145⟩,⟨(R u63 Z3128 63),(R Z6450 u92 92),(R u63 Z3128 63),(R u63 Z3128 63)⟩,⟨Z3863,Z7144,Z3863,Z3863⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R Z4016 u38 38),(R Z7331 u83 83),(R u1 Z9 1)⟩,⟨(R (R Z1102 u18 18) u24 24),(R (R Z4992 u36 36) u76 76),(R (R Z1102 u18 18) u24 24),(R (R Z1102 u18 18) u24 24)⟩,⟨Z2219,Z5645,Z2219,Z2219⟩,⟨Z3198,Z6555,Z3198,Z3198⟩⟩,⟨⟨(R (R Z296 u66 66) u86 86),(R Z4476 u36 36),Z7622,(R (R Z296 u66 66) u86 86)⟩,⟨(R (R Z1420 u20 20) u26 26),(R Z5095 u106 106),(R (R Z1420 u20 20) u26 26),(R (R Z1420 u20 20) u26 26)⟩,⟨(R u112 Z2493 112),Z5746,(R u112 Z2493 112),(R u112 Z2493 112)⟩,⟨Z3318,(R (R Z6771 u68 68) u83 83),Z3318,Z3318⟩⟩,⟨⟨(R u79 Z551 79),(R Z4748 u76 76),Z7725,(R u79 Z551 79)⟩,⟨Z1712,(R Z5321 u86 86),Z1712,Z1712⟩,⟨(R Z2777 u38 38),(R Z5838 u106 106),(R Z2777 u38 38),(R Z2777 u38 38)⟩,⟨Z3559,Z6891,Z3559,Z3559⟩⟩,⟨⟨(R u15 Z728 15),(R Z4876 u106 106),(R u15 Z728 15),(R u15 Z728 15)⟩,⟨(R Z1973 u104 104),Z5432,(R Z1973 u104 104),(R Z1973 u104 104)⟩,⟨(R u90 Z2998 90),(R Z6122 u92 92),(R u90 Z2998 90),(R u90 Z2998 90)⟩,⟨Z3730,(R Z7064 u83 83),Z3730,Z3730⟩⟩⟩,⟨⟨⟨Z88,(R Z4109 u76 76),(R Z7351 u83 83),Z88⟩,⟨(R u88 (R u84 Z1225 84) 88),(R (R (R Z5014 u36 36) u76 76) u106 106),(R u88 (R u84 Z1225 84) 88),(R u88 (R u84 Z1225 84) 88)⟩,⟨(R (R Z2263 u36 36) u48 48),(R Z5669 u36 36),(R (R Z2263 u36 36) u48 48),(R (R Z2263 u36 36) u48 48)⟩,⟨Z3221,Z6655,Z3221,Z3221⟩⟩,⟨⟨(R u79 Z343 79),(R (R Z4556 u36 36) u38 38),(R Z7648 u92 92),(R u79 Z343 79)⟩,⟨Z1496,Z5132,Z1496,Z1496⟩,⟨(R u113 Z2534 113),(R Z5767 u36 36),(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3372,(R Z6813 u68 68),Z3372,Z3372⟩⟩,⟨⟨Z590,(R Z4787 u86 86),Z7757,Z590⟩,⟨Z1798,(R (R Z5354 u38 38) u86 86),Z1798,Z1798⟩,⟨(R u63 Z2820 63),Z5868,(R u63 Z2820 63),(R u63 Z2820 63)⟩,⟨Z3614,Z6933,Z3614,Z3614⟩⟩,⟨⟨(R u79 Z751 79),(R (R Z4905 u76 76) u86 86),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R Z2029 u111 111),Z5463,(R Z2029 u111 111),(R Z2029 u111 111)⟩,⟨(R u127 Z3062 127),(R Z6242 u83 83),(R u127 Z3062 127),(R u127 Z3062 127)⟩,⟨Z3793,(R Z7109 u92 92),Z3793,Z3793⟩⟩⟩,⟨⟨⟨(R (R Z167 u20 20) u36 36),Z4172,(R Z7423 u92 92),(R (R Z167 u20 20) u36 36)⟩,⟨(R u90 Z1268 90),(R Z5033 u76 76),(R u90 Z1268 90),(R u90 Z1268 90)⟩,⟨Z2330,Z5707,Z2330,Z2330⟩,⟨(R u63 Z3241 63),(R Z6702 u116 116),(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨(R u1 Z411 1),Z4628,(R (R Z7675 u92 92) u116 116),(R u1 Z411 1)⟩,⟨Z1530,(R Z5154 u36 36),Z1530,Z1530⟩,⟨(R u113 Z2632 113),(R Z5791 u38 38),(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3451,(R Z6830 u68 68),Z3451,Z3451⟩⟩,⟨⟨Z669,(R Z4828 u36 36),Z7793,Z669⟩,⟨(R Z1892 u38 38),(R (R Z5374 u36 36) u86 86),(R Z1892 u38 38),(R Z1892 u38 38)⟩,⟨(R u40 Z2865 40),(R Z5995 u68 68),(R u40 Z2865 40),(R u40 Z2865 40)⟩,⟨Z3647,(R Z6980 u92 92),Z3647,Z3647⟩⟩,⟨⟨(R u112 (R u79 Z794 79) 112),(R (R Z4941 u76 76) u86 86),(R u112 (R u79 Z794 79) 112),(R u112 (R u79 Z794 79) 112)⟩,⟨(R Z2131 u106 106),Z5508,(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨Z3100,Z6326,Z3100,Z3100⟩,⟨Z3829,Z7127,Z3829,Z3829⟩⟩⟩,⟨⟨⟨Z244,Z4340,(R Z7465 u116 116),Z244⟩,⟨Z1343,(R Z5073 u86 86),Z1343,Z1343⟩,⟨(R (R Z2374 u38 38) u48 48),(R Z5725 u106 106),(R (R Z2374 u38 38) u48 48),(R (R Z2374 u38 38) u48 48)⟩,⟨(R u63 Z3266 63),(R Z6729 u68 68),(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨Z466,Z4708,Z7692,Z466⟩,⟨(R Z1627 u24 24),(R Z5175 u106 106),(R Z1627 u24 24),(R Z1627 u24 24)⟩,⟨(R u113 Z2727 113),(R Z5815 u38 38),(R u113 Z2727 113),(R u113 Z2727 113)⟩,⟨Z3506,(R Z6858 u68 68),Z3506,Z3506⟩⟩,⟨⟨Z706,Z4856,Z706,Z706⟩,⟨Z1919,(R Z5396 u86 86),Z1919,Z1919⟩,⟨(R u113 Z2953 113),Z6043,(R u113 Z2953 113),(R u113 Z2953 113)⟩,⟨Z3699,Z7015,Z3699,Z3699⟩⟩,⟨⟨Z1063,(R (R Z4959 u76 76) u106 106),Z1063,Z1063⟩,⟨Z2150,(R Z5612 u36 36),Z2150,Z2150⟩,⟨(R u127 Z3152 127),(R Z6486 u92 92),(R u127 Z3152 127),(R u127 Z3152 127)⟩,⟨Z3873,Z7159,Z3873,Z3873⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4047,(R (R Z7335 u83 83) u92 92),(R u65 Z25 65)⟩,⟨(R Z1151 u24 24),(R Z5000 u76 76),(R Z1151 u24 24),(R Z1151 u24 24)⟩,⟨Z2230,Z5652,Z2230,Z2230⟩,⟨Z3202,Z6566,Z3202,Z3202⟩⟩,⟨⟨(R u15 Z308 15),Z4496,Z7632,(R u15 Z308 15)⟩,⟨Z1469,Z5101,Z1469,Z1469⟩,⟨(R u112 (R Z2503 u111 111) 112),(R (R Z5753 u36 36) u38 38),(R u112 (R Z2503 u111 111) 112),(R u112 (R Z2503 u111 111) 112)⟩,⟨Z3323,(R (R Z6778 u68 68) u83 83),Z3323,Z3323⟩⟩,⟨⟨(R Z562 u76 76),Z4753,(R Z7730 u116 116),(R Z562 u76 76)⟩,⟨(R Z1736 u36 36),(R Z5326 u86 86),(R Z1736 u36 36),(R Z1736 u36 36)⟩,⟨Z2782,(R Z5845 u106 106),Z2782,Z2782⟩,⟨Z3575,(R Z6898 u116 116),Z3575,Z3575⟩⟩,⟨⟨(R u15 Z733 15),(R Z4886 u106 106),(R u15 Z733 15),(R u15 Z733 15)⟩,⟨(R u40 Z1978 40),Z5442,(R u40 Z1978 40),(R u40 Z1978 40)⟩,⟨(R u63 Z3024 63),Z6135,(R u63 Z3024 63),(R u63 Z3024 63)⟩,⟨Z3739,(R Z7070 u92 92),Z3739,Z3739⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),(R Z4125 u86 86),(R Z7361 u83 83),(R u1 Z92 1)⟩,⟨(R u88 (R Z1232 u86 86) 88),(R (R Z5019 u36 36) u76 76),(R u88 (R Z1232 u86 86) 88),(R u88 (R Z1232 u86 86) 88)⟩,⟨Z2276,(R Z5677 u38 38),Z2276,Z2276⟩,⟨Z3225,Z6666,Z3225,Z3225⟩⟩,⟨⟨Z353,(R Z4572 u36 36),(R Z7654 u92 92),Z353⟩,⟨Z1502,Z5137,Z1502,Z1502⟩,⟨(R u49 Z2542 49),(R (R Z5772 u36 36) u106 106),(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨Z3380,(R Z6817 u68 68),Z3380,Z3380⟩⟩,⟨⟨(R u15 Z621 15),(R (R Z4792 u86 86) u106 106),Z7762,(R u15 Z621 15)⟩,⟨Z1812,(R Z5361 u86 86),Z1812,Z1812⟩,⟨(R u127 Z2837 127),(R Z5943 u116 116),(R u127 Z2837 127),(R u127 Z2837 127)⟩,⟨Z3618,Z6960,Z3618,Z3618⟩⟩,⟨⟨Z758,(R Z4910 u76 76),Z758,Z758⟩,⟨(R u40 (R (R Z2053 u36 36) u38 38) 40),(R Z5468 u36 36),(R u40 (R (R Z2053 u36 36) u38 38) 40),(R u40 (R (R Z2053 u36 36) u38 38) 40)⟩,⟨Z3073,(R Z6255 u83 83),Z3073,Z3073⟩,⟨Z3799,(R Z7114 u92 92),Z3799,Z3799⟩⟩⟩,⟨⟨⟨(R u1 Z206 1),(R Z4263 u86 86),(R Z7430 u92 92),(R u1 Z206 1)⟩,⟨(R Z1287 u81 81),(R (R Z5039 u76 76) u106 106),(R Z1287 u81 81),(R Z1287 u81 81)⟩,⟨(R Z2343 u111 111),(R Z5711 u36 36),(R Z2343 u111 111),(R Z2343 u111 111)⟩,⟨(R u127 Z3249 127),(R Z6713 u68 68),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨(R u65 Z434 65),Z4648,(R (R Z7679 u92 92) u116 116),(R u65 Z434 65)⟩,⟨(R u90 Z1539 90),(R (R Z5158 u38 38) u106 106),(R u90 Z1539 90),(R u90 Z1539 90)⟩,⟨Z2658,(R (R Z5797 u38 38) u106 106),Z2658,Z2658⟩,⟨Z3456,(R Z6835 u68 68),Z3456,Z3456⟩⟩,⟨⟨Z689,Z4837,Z7811,Z689⟩,⟨Z1897,(R (R Z5379 u36 36) u86 86),Z1897,Z1897⟩,⟨(R u88 Z2900 88),(R Z6011 u68 68),(R u88 Z2900 88),(R u88 Z2900 88)⟩,⟨Z3663,Z6984,Z3663,Z3663⟩⟩,⟨⟨Z935,(R (R (R Z4945 u76 76) u86 86) u106 106),Z935,Z935⟩,⟨Z2137,Z5596,Z2137,Z2137⟩,⟨(R Z3120 u92 92),Z6343,(R Z3120 u92 92),(R Z3120 u92 92)⟩,⟨Z3845,Z7132,Z3845,Z3845⟩⟩⟩,⟨⟨⟨Z264,Z4360,(R Z7487 u116 116),Z264⟩,⟨Z1364,(R (R Z5078 u36 36) u86 86),Z1364,Z1364⟩,⟨Z2382,Z5730,Z2382,Z2382⟩,⟨(R u63 Z3273 63),(R (R Z6736 u68 68) u92 92),(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩,⟨⟨(R Z482 u26 26),(R Z4733 u76 76),Z7701,(R Z482 u26 26)⟩,⟨(R Z1631 u24 24),Z5180,(R Z1631 u24 24),(R Z1631 u24 24)⟩,⟨(R u113 Z2738 113),(R Z5820 u106 106),(R u113 Z2738 113),(R u113 Z2738 113)⟩,⟨Z3527,(R Z6873 u68 68),Z3527,Z3527⟩⟩,⟨⟨Z711,(R Z4860 u36 36),Z711,Z711⟩,⟨Z1955,(R (R Z5401 u86 86) u106 106),Z1955,Z1955⟩,⟨Z2961,Z6063,Z2961,Z2961⟩,⟨Z3710,(R Z7028 u116 116),Z3710,Z3710⟩⟩,⟨⟨(R (R Z1070 u81 81) u86 86),(R Z4965 u76 76),(R (R Z1070 u81 81) u86 86),(R (R Z1070 u81 81) u86 86)⟩,⟨Z2154,(R (R Z5618 u38 38) u106 106),Z2154,Z2154⟩,⟨(R u127 Z3163 127),Z6495,(R u127 Z3163 127),(R u127 Z3163 127)⟩,⟨Z3877,Z7165,Z3877,Z3877⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R Z4076 u76 76),(R (R Z7341 u83 83) u92 92),(R u65 Z32 65)⟩,⟨(R u88 Z1159 88),(R Z5004 u76 76),(R u88 Z1159 88),(R u88 Z1159 88)⟩,⟨(R Z2238 u111 111),(R Z5656 u106 106),(R Z2238 u111 111),(R Z2238 u111 111)⟩,⟨Z3211,Z6583,Z3211,Z3211⟩⟩,⟨⟨(R u15 Z318 15),Z4524,(R Z7637 u92 92),(R u15 Z318 15)⟩,⟨Z1479,Z5124,Z1479,Z1479⟩,⟨(R u49 Z2510 49),(R (R Z5758 u36 36) u38 38),(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨Z3328,(R Z6785 u68 68),Z3328,Z3328⟩⟩,⟨⟨Z576,(R Z4759 u38 38),Z7737,Z576⟩,⟨(R (R (R Z1763 u66 66) u106 106) u114 114),(R (R Z5343 u38 38) u86 86),(R (R (R Z1763 u66 66) u106 106) u114 114),(R (R (R Z1763 u66 66) u106 106) u114 114)⟩,⟨(R (R Z2802 u86 86) u114 114),(R Z5852 u106 106),(R (R Z2802 u86 86) u114 114),(R (R Z2802 u86 86) u114 114)⟩,⟨Z3586,(R Z6919 u83 83),Z3586,Z3586⟩⟩,⟨⟨(R u15 Z741 15),Z4892,(R u15 Z741 15),(R u15 Z741 15)⟩,⟨Z2015,(R Z5447 u106 106),Z2015,Z2015⟩,⟨(R u63 Z3037 63),Z6155,(R u63 Z3037 63),(R u63 Z3037 63)⟩,⟨Z3746,(R Z7079 u116 116),Z3746,Z3746⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4148,(R Z7387 u83 83),(R u65 Z129 65)⟩,⟨(R Z1256 u26 26),(R (R Z5023 u38 38) u76 76),(R Z1256 u26 26),(R Z1256 u26 26)⟩,⟨Z2300,(R Z5690 u106 106),Z2300,Z2300⟩,⟨Z3229,Z6671,Z3229,Z3229⟩⟩,⟨⟨(R u40 Z366 40),(R Z4592 u38 38),(R Z7659 u92 92),(R u40 Z366 40)⟩,⟨Z1509,(R Z5141 u106 106),Z1509,Z1509⟩,⟨(R u49 Z2547 49),(R Z5778 u36 36),(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3417,(R (R Z6821 u68 68) u92 92),Z3417,Z3417⟩⟩,⟨⟨(R u79 Z646 79),(R Z4797 u86 86),(R Z7767 u116 116),(R u79 Z646 79)⟩,⟨Z1817,(R Z5365 u86 86),Z1817,Z1817⟩,⟨(R u127 Z2847 127),(R (R Z5965 u68 68) u83 83),(R u127 Z2847 127),(R u127 Z2847 127)⟩,⟨Z3633,(R Z6971 u92 92),Z3633,Z3633⟩⟩,⟨⟨(R u15 Z763 15),(R Z4915 u76 76),(R u15 Z763 15),(R u15 Z763 15)⟩,⟨Z2084,(R (R Z5474 u38 38) u106 106),Z2084,Z2084⟩,⟨Z3085,(R Z6286 u83 83),Z3085,Z3085⟩,⟨Z3813,Z7118,Z3813,Z3813⟩⟩⟩,⟨⟨⟨(R u65 Z225 65),(R (R Z4287 u86 86) u106 106),Z7434,(R u65 Z225 65)⟩,⟨(R u90 (R u82 Z1322 82) 90),(R Z5044 u76 76),(R u90 (R u82 Z1322 82) 90),(R u90 (R u82 Z1322 82) 90)⟩,⟨Z2348,(R Z5716 u36 36),Z2348,Z2348⟩,⟨(R u127 Z3254 127),(R (R Z6719 u68 68) u92 92),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R u65 Z446 65),(R Z4663 u106 106),(R Z7683 u92 92),(R u65 Z446 65)⟩,⟨(R u63 (R u15 Z1569 15) 63),(R Z5164 u38 38),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R (R Z2671 u20 20) u36 36),(R Z5802 u38 38),(R (R Z2671 u20 20) u36 36),(R (R Z2671 u20 20) u36 36)⟩,⟨Z3463,(R Z6842 u68 68),Z3463,Z3463⟩⟩,⟨⟨Z693,(R Z4842 u106 106),Z7839,Z693⟩,⟨Z1905,(R (R (R Z5383 u38 38) u86 86) u106 106),Z1905,Z1905⟩,⟨(R u49 Z2921 49),(R Z6022 u68 68),(R u49 Z2921 49),(R u49 Z2921 49)⟩,⟨Z3686,Z6990,Z3686,Z3686⟩⟩,⟨⟨(R Z941 u20 20),(R (R Z4950 u76 76) u86 86),(R Z941 u20 20),(R Z941 u20 20)⟩,⟨Z2141,(R Z5601 u106 106),Z2141,Z2141⟩,⟨Z3124,Z6442,Z3124,Z3124⟩,⟨Z3858,Z7136,Z3858,Z3858⟩⟩⟩,⟨⟨⟨(R Z271 u38 38),(R Z4432 u36 36),(R Z7577 u92 92),(R Z271 u38 38)⟩,⟨(R (R Z1389 u83 83) u92 92),(R Z5082 u86 86),(R (R Z1389 u83 83) u92 92),(R (R Z1389 u83 83) u92 92)⟩,⟨(R u112 Z2389 112),(R Z5735 u106 106),(R u112 Z2389 112),(R u112 Z2389 112)⟩,⟨(R u127 Z3294 127),(R Z6744 u68 68),(R u127 Z3294 127),(R u127 Z3294 127)⟩⟩,⟨⟨(R u90 Z491 90),(R Z4739 u76 76),Z7708,(R u90 Z491 90)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5190,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2745 113),Z5826,(R u113 Z2745 113),(R u113 Z2745 113)⟩,⟨Z3533,(R Z6880 u68 68),Z3533,Z3533⟩⟩,⟨⟨Z717,(R Z4866 u36 36),Z717,Z717⟩,⟨Z1959,(R Z5407 u86 86),Z1959,Z1959⟩,⟨Z2971,Z6079,Z2971,Z2971⟩,⟨Z3719,Z7033,Z3719,Z3719⟩⟩,⟨⟨(R Z1075 u81 81),(R Z4983 u76 76),(R Z1075 u81 81),(R Z1075 u81 81)⟩,⟨Z2159,Z5627,Z2159,Z2159⟩,⟨Z3175,Z6526,Z3175,Z3175⟩,⟨Z3881,(R Z7170 u116 116),Z3881,Z3881⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3980,(R Z7299 u83 83),(R u1 Z5 1)⟩,⟨(R (R Z1097 u18 18) u24 24),(R Z4989 u76 76),(R (R Z1097 u18 18) u24 24),(R (R Z1097 u18 18) u24 24)⟩,⟨Z2214,(R Z5636 u106 106),Z2214,Z2214⟩,⟨Z3195,Z6546,Z3195,Z3195⟩⟩,⟨⟨Z282,Z4452,Z7596,Z282⟩,⟨Z1404,Z5090,Z1404,Z1404⟩,⟨(R u63 (R u15 Z2420 15) 63),Z5741,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨(R u127 Z3299 127),(R (R Z6766 u68 68) u83 83),(R u127 Z3299 127),(R u127 Z3299 127)⟩⟩,⟨⟨(R u15 Z519 15),(R (R Z4744 u76 76) u106 106),(R Z7720 u116 116),(R u15 Z519 15)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R Z5317 u36 36) u86 86),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨Z2768,Z5835,Z2768,Z2768⟩,⟨Z3543,Z6888,Z3543,Z3543⟩⟩,⟨⟨Z722,(R Z4873 u38 38),Z722,Z722⟩,⟨Z1970,(R Z5416 u86 86),Z1970,Z1970⟩,⟨(R Z2991 u26 26),Z6099,(R Z2991 u26 26),(R Z2991 u26 26)⟩,⟨Z3726,(R Z7057 u83 83),Z3726,Z3726⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R Z4096 u76 76) u106 106),(R Z7348 u83 83),(R u1 Z40 1)⟩,⟨(R u88 (R u84 Z1215 84) 88),(R Z5011 u76 76),(R u88 (R u84 Z1215 84) 88),(R u88 (R u84 Z1215 84) 88)⟩,⟨Z2246,(R Z5664 u36 36),Z2246,Z2246⟩,⟨Z3217,Z6615,Z3217,Z3217⟩⟩,⟨⟨(R u79 Z335 79),Z4548,(R Z7642 u92 92),(R u79 Z335 79)⟩,⟨Z1492,(R Z5129 u38 38),Z1492,Z1492⟩,⟨(R u113 Z2530 113),(R Z5763 u36 36),(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3355,(R Z6809 u68 68),Z3355,Z3355⟩⟩,⟨⟨Z585,Z4766,Z7754,Z585⟩,⟨(R Z1789 u36 36),(R Z5351 u86 86),(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨(R u63 Z2811 63),Z5861,(R u63 Z2811 63),(R u63 Z2811 63)⟩,⟨Z3594,(R (R Z6929 u83 83) u116 116),Z3594,Z3594⟩⟩,⟨⟨(R u79 Z747 79),Z4901,(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R (R Z2025 u104 104) u111 111),(R Z5455 u38 38),(R (R Z2025 u104 104) u111 111),(R (R Z2025 u104 104) u111 111)⟩,⟨(R u127 Z3056 127),Z6166,(R u127 Z3056 127),(R u127 Z3056 127)⟩,⟨Z3767,Z7106,Z3767,Z3767⟩⟩⟩,⟨⟨⟨(R (R Z164 u20 20) u36 36),Z4160,Z7415,(R (R Z164 u20 20) u36 36)⟩,⟨(R u90 Z1264 90),(R (R Z5029 u76 76) u106 106),(R u90 Z1264 90),(R u90 Z1264 90)⟩,⟨Z2327,Z5700,Z2327,Z2327⟩,⟨(R u63 Z3237 63),(R Z6691 u116 116),(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨(R (R Z401 u68 68) u104 104),(R Z4616 u38 38),(R Z7666 u92 92),(R (R Z401 u68 68) u104 104)⟩,⟨Z1520,(R Z5149 u36 36),Z1520,Z1520⟩,⟨(R u49 Z2598 49),(R Z5787 u36 36),(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3434,(R (R Z6827 u68 68) u92 92),Z3434,Z3434⟩⟩,⟨⟨(R u79 Z658 79),Z4811,(R Z7788 u116 116),(R u79 Z658 79)⟩,⟨(R (R (R Z1869 u68 68) u104 104) u116 116),(R Z5371 u86 86),(R (R (R Z1869 u68 68) u104 104) u116 116),(R (R (R Z1869 u68 68) u104 104) u116 116)⟩,⟨Z2859,(R Z5986 u68 68),Z2859,Z2859⟩,⟨Z3642,(R Z6977 u92 92),Z3642,Z3642⟩⟩,⟨⟨(R u112 (R u79 Z788 79) 112),(R (R Z4937 u76 76) u86 86),(R u112 (R u79 Z788 79) 112),(R u112 (R u79 Z788 79) 112)⟩,⟨Z2122,(R Z5492 u106 106),Z2122,Z2122⟩,⟨Z3093,Z6306,Z3093,Z3093⟩,⟨Z3823,Z7124,Z3823,Z3823⟩⟩⟩,⟨⟨⟨(R u65 Z237 65),Z4328,Z7448,(R u65 Z237 65)⟩,⟨(R u90 (R u82 Z1334 82) 90),(R Z5054 u76 76),(R u90 (R u82 Z1334 82) 90),(R u90 (R u82 Z1334 82) 90)⟩,⟨(R (R Z2369 u38 38) u48 48),(R Z5722 u38 38),(R (R Z2369 u38 38) u48 48),(R (R Z2369 u38 38) u48 48)⟩,⟨(R u127 (R Z3263 u111 111) 127),(R Z6726 u68 68),(R u127 (R Z3263 u111 111) 127),(R u127 (R Z3263 u111 111) 127)⟩⟩,⟨⟨Z455,Z4688,Z7688,Z455⟩,⟨(R u127 (R u79 Z1598 79) 127),Z5170,(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u49 Z2706 49),(R Z5809 u38 38),(R u49 Z2706 49),(R u49 Z2706 49)⟩,⟨Z3500,(R (R Z6853 u68 68) u116 116),Z3500,Z3500⟩⟩,⟨⟨Z702,(R Z4852 u106 106),Z7848,Z702⟩,⟨Z1913,(R (R Z5390 u86 86) u106 106),Z1913,Z1913⟩,⟨(R u113 Z2946 113),Z6031,(R u113 Z2946 113),(R u113 Z2946 113)⟩,⟨Z3694,(R Z7006 u116 116),Z3694,Z3694⟩⟩,⟨⟨Z1039,(R (R Z4956 u36 36) u76 76),Z1039,Z1039⟩,⟨Z2146,(R (R Z5608 u36 36) u38 38),Z2146,Z2146⟩,⟨(R u63 Z3139 63),(R Z6454 u92 92),(R u63 Z3139 63),(R u63 Z3139 63)⟩,⟨Z3864,Z7146,Z3864,Z3864⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R Z4021 u106 106),(R (R Z7332 u83 83) u92 92),(R u1 Z12 1)⟩,⟨Z1129,(R (R Z4993 u38 38) u76 76),Z1129,Z1129⟩,⟨Z2223,Z5646,Z2223,Z2223⟩,⟨Z3199,(R Z6558 u116 116),Z3199,Z3199⟩⟩,⟨⟨(R (R Z298 u66 66) u86 86),(R Z4480 u38 38),Z7629,(R (R Z298 u66 66) u86 86)⟩,⟨Z1447,Z5096,Z1447,Z1447⟩,⟨(R u112 Z2499 112),Z5750,(R u112 Z2499 112),(R u112 Z2499 112)⟩,⟨Z3319,(R (R Z6774 u68 68) u83 83),Z3319,Z3319⟩⟩,⟨⟨(R u79 Z555 79),(R Z4749 u76 76),Z7726,(R u79 Z555 79)⟩,⟨(R (R Z1733 u36 36) u38 38),(R Z5322 u86 86),(R (R Z1733 u36 36) u38 38),(R (R Z1733 u36 36) u38 38)⟩,⟨(R Z2778 u38 38),(R Z5840 u106 106),(R Z2778 u38 38),(R Z2778 u38 38)⟩,⟨Z3560,Z6895,Z3560,Z3560⟩⟩,⟨⟨(R u15 Z730 15),Z4877,(R u15 Z730 15),(R u15 Z730 15)⟩,⟨(R Z1974 u104 104),(R Z5434 u38 38),(R Z1974 u104 104),(R Z1974 u104 104)⟩,⟨(R u90 Z3004 90),Z6126,(R u90 Z3004 90),(R u90 Z3004 90)⟩,⟨Z3733,(R (R Z7065 u83 83) u116 116),Z3733,Z3733⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),(R Z4111 u76 76),(R Z7352 u83 83),(R u1 Z89 1)⟩,⟨(R u88 (R u84 Z1226 84) 88),(R (R Z5015 u36 36) u76 76),(R u88 (R u84 Z1226 84) 88),(R u88 (R u84 Z1226 84) 88)⟩,⟨(R (R Z2268 u36 36) u48 48),(R Z5670 u36 36),(R (R Z2268 u36 36) u48 48),(R (R Z2268 u36 36) u48 48)⟩,⟨Z3222,Z6659,Z3222,Z3222⟩⟩,⟨⟨(R u79 Z344 79),(R Z4560 u36 36),(R (R Z7649 u92 92) u116 116),(R u79 Z344 79)⟩,⟨Z1497,Z5133,Z1497,Z1497⟩,⟨(R u113 Z2535 113),(R (R Z5768 u36 36) u106 106),(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨Z3375,(R Z6814 u68 68),Z3375,Z3375⟩⟩,⟨⟨Z618,(R Z4788 u86 86),Z7758,Z618⟩,⟨Z1799,(R Z5355 u86 86),Z1799,Z1799⟩,⟨(R u63 Z2826 63),Z5872,(R u63 Z2826 63),(R u63 Z2826 63)⟩,⟨Z3615,(R Z6934 u92 92),Z3615,Z3615⟩⟩,⟨⟨(R u79 Z752 79),(R Z4906 u76 76),(R u79 Z752 79),(R u79 Z752 79)⟩,⟨(R u40 Z2040 40),(R (R Z5464 u36 36) u38 38),(R u40 Z2040 40),(R u40 Z2040 40)⟩,⟨(R u127 Z3063 127),(R (R Z6246 u83 83) u92 92),(R u127 Z3063 127),(R u127 Z3063 127)⟩,⟨Z3794,(R Z7110 u92 92),Z3794,Z3794⟩⟩⟩,⟨⟨⟨Z194,Z4180,(R Z7424 u92 92),Z194⟩,⟨Z1273,(R Z5034 u76 76),Z1273,Z1273⟩,⟨Z2338,(R (R Z5708 u36 36) u38 38),Z2338,Z2338⟩,⟨(R u63 Z3242 63),(R Z6706 u116 116),(R u63 Z3242 63),(R u63 Z3242 63)⟩⟩,⟨⟨(R u1 Z414 1),Z4632,(R Z7676 u92 92),(R u1 Z414 1)⟩,⟨(R u90 Z1532 90),(R Z5155 u36 36),(R u90 Z1532 90),(R u90 Z1532 90)⟩,⟨(R u113 Z2634 113),(R Z5794 u38 38),(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3452,(R Z6831 u68 68),Z3452,Z3452⟩⟩,⟨⟨Z671,(R Z4831 u106 106),Z7804,Z671⟩,⟨(R Z1893 u38 38),(R (R (R Z5375 u36 36) u86 86) u106 106),(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨(R u40 Z2871 40),(R Z5999 u68 68),(R u40 Z2871 40),(R u40 Z2871 40)⟩,⟨Z3649,(R Z6981 u92 92),Z3649,Z3649⟩⟩,⟨⟨(R u49 (R u1 Z827 1) 49),(R (R (R Z4942 u36 36) u76 76) u86 86),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨(R Z2133 u106 106),Z5587,(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨Z3109,Z6331,Z3109,Z3109⟩,⟨Z3830,Z7128,Z3830,Z3830⟩⟩⟩,⟨⟨⟨Z247,(R Z4341 u106 106),Z7467,Z247⟩,⟨Z1344,(R Z5075 u86 86),Z1344,Z1344⟩,⟨(R u112 Z2376 112),Z5726,(R u112 Z2376 112),(R u112 Z2376 112)⟩,⟨(R u63 Z3268 63),(R Z6730 u68 68),(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨Z472,Z4724,(R Z7694 u116 116),Z472⟩,⟨(R Z1628 u24 24),(R Z5176 u106 106),(R Z1628 u24 24),(R Z1628 u24 24)⟩,⟨(R u113 Z2731 113),(R Z5816 u38 38),(R u113 Z2731 113),(R u113 Z2731 113)⟩,⟨Z3517,(R Z6862 u68 68),Z3517,Z3517⟩⟩,⟨⟨Z707,Z4857,Z707,Z707⟩,⟨Z1920,(R (R Z5397 u86 86) u106 106),Z1920,Z1920⟩,⟨(R u113 Z2955 113),(R Z6054 u92 92),(R u113 Z2955 113),(R u113 Z2955 113)⟩,⟨Z3701,Z7022,Z3701,Z3701⟩⟩,⟨⟨Z1064,(R Z4961 u76 76),Z1064,Z1064⟩,⟨Z2151,(R Z5614 u36 36),Z2151,Z2151⟩,⟨(R u127 Z3153 127),(R Z6490 u92 92),(R u127 Z3153 127),(R u127 Z3153 127)⟩,⟨Z3874,(R Z7160 u116 116),Z3874,Z3874⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4048,(R (R Z7338 u83 83) u92 92),(R u65 Z27 65)⟩,⟨(R Z1153 u24 24),(R Z5001 u76 76),(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨Z2235,(R Z5653 u36 36),Z2235,Z2235⟩,⟨Z3203,Z6567,Z3203,Z3203⟩⟩,⟨⟨(R u15 Z309 15),Z4512,(R Z7633 u92 92),(R u15 Z309 15)⟩,⟨Z1470,Z5116,Z1470,Z1470⟩,⟨(R u112 (R (R Z2504 u104 104) u111 111) 112),(R (R (R Z5754 u36 36) u38 38) u106 106),(R u112 (R (R Z2504 u104 104) u111 111) 112),(R u112 (R (R Z2504 u104 104) u111 111) 112)⟩,⟨Z3324,(R (R Z6781 u68 68) u92 92),Z3324,Z3324⟩⟩,⟨⟨Z567,Z4756,(R Z7731 u116 116),Z567⟩,⟨(R Z1737 u38 38),(R Z5340 u86 86),(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨Z2787,(R Z5846 u106 106),Z2787,Z2787⟩,⟨Z3578,Z6899,Z3578,Z3578⟩⟩,⟨⟨(R u15 Z734 15),(R Z4887 u106 106),(R u15 Z734 15),(R u15 Z734 15)⟩,⟨(R u40 Z1980 40),Z5443,(R u40 Z1980 40),(R u40 Z1980 40)⟩,⟨(R u63 Z3025 63),Z6139,(R u63 Z3025 63),(R u63 Z3025 63)⟩,⟨Z3741,Z7071,Z3741,Z3741⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z4127 u86 86),(R Z7365 u83 83),(R u1 Z104 1)⟩,⟨Z1235,(R (R Z5020 u36 36) u76 76),Z1235,Z1235⟩,⟨(R u112 Z2285 112),(R Z5678 u38 38),(R u112 Z2285 112),(R u112 Z2285 112)⟩,⟨Z3226,Z6667,Z3226,Z3226⟩⟩,⟨⟨Z354,(R Z4580 u36 36),(R Z7655 u92 92),Z354⟩,⟨Z1503,(R Z5138 u36 36),Z1503,Z1503⟩,⟨(R u49 Z2543 49),(R (R Z5773 u36 36) u106 106),(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨Z3397,(R (R Z6818 u68 68) u92 92),Z3397,Z3397⟩⟩,⟨⟨(R u15 Z622 15),(R Z4793 u86 86),(R Z7763 u116 116),(R u15 Z622 15)⟩,⟨Z1813,(R Z5362 u86 86),Z1813,Z1813⟩,⟨(R u127 Z2840 127),(R Z5954 u68 68),(R u127 Z2840 127),(R u127 Z2840 127)⟩,⟨Z3619,(R Z6968 u116 116),Z3619,Z3619⟩⟩,⟨⟨(R u15 Z759 15),(R (R Z4911 u36 36) u76 76),(R u15 Z759 15),(R u15 Z759 15)⟩,⟨(R (R u40 (R Z2055 u36 36) 40) u48 48),(R Z5470 u36 36),(R (R u40 (R Z2055 u36 36) 40) u48 48),(R (R u40 (R Z2055 u36 36) 40) u48 48)⟩,⟨Z3075,(R Z6258 u83 83),Z3075,Z3075⟩,⟨Z3800,(R (R Z7115 u92 92) u116 116),Z3800,Z3800⟩⟩⟩,⟨⟨⟨(R u1 Z211 1),(R Z4272 u86 86),(R (R Z7431 u92 92) u116 116),(R u1 Z211 1)⟩,⟨(R u90 (R u82 Z1319 82) 90),(R (R Z5040 u76 76) u106 106),(R u90 (R u82 Z1319 82) 90),(R u90 (R u82 Z1319 82) 90)⟩,⟨(R Z2344 u111 111),(R Z5712 u36 36),(R Z2344 u111 111),(R Z2344 u111 111)⟩,⟨(R u127 Z3250 127),(R (R Z6715 u68 68) u83 83),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨(R u65 Z437 65),(R Z4652 u106 106),(R Z7680 u92 92),(R u65 Z437 65)⟩,⟨(R u90 Z1545 90),(R Z5159 u38 38),(R u90 Z1545 90),(R u90 Z1545 90)⟩,⟨(R Z2668 u36 36),(R (R Z5799 u38 38) u106 106),(R Z2668 u36 36),(R Z2668 u36 36)⟩,⟨Z3458,(R (R Z6836 u68 68) u116 116),Z3458,Z3458⟩⟩,⟨⟨Z690,Z4838,Z7814,Z690⟩,⟨Z1899,(R (R Z5380 u36 36) u86 86),Z1899,Z1899⟩,⟨(R (R Z2906 u104 104) u116 116),(R Z6015 u68 68),(R (R Z2906 u104 104) u116 116),(R (R Z2906 u104 104) u116 116)⟩,⟨Z3665,Z6986,Z3665,Z3665⟩⟩,⟨⟨Z937,(R (R Z4946 u76 76) u86 86),Z937,Z937⟩,⟨Z2138,(R Z5598 u36 36),Z2138,Z2138⟩,⟨(R (R Z3121 u92 92) u116 116),(R Z6402 u92 92),(R (R Z3121 u92 92) u116 116),(R (R Z3121 u92 92) u116 116)⟩,⟨Z3847,Z7133,Z3847,Z3847⟩⟩⟩,⟨⟨⟨Z268,Z4368,(R Z7573 u92 92),Z268⟩,⟨Z1366,(R (R Z5079 u38 38) u86 86),Z1366,Z1366⟩,⟨Z2383,Z5731,Z2383,Z2383⟩,⟨(R u127 Z3291 127),(R Z6737 u68 68),(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩,⟨⟨(R Z483 u26 26),(R (R Z4735 u76 76) u86 86),(R Z7702 u116 116),(R Z483 u26 26)⟩,⟨(R u88 Z1646 88),Z5181,(R u88 Z1646 88),(R u88 Z1646 88)⟩,⟨(R u113 Z2739 113),(R Z5822 u106 106),(R u113 Z2739 113),(R u113 Z2739 113)⟩,⟨Z3528,(R (R Z6875 u68 68) u116 116),Z3528,Z3528⟩⟩,⟨⟨Z712,(R (R Z4861 u36 36) u106 106),Z712,Z712⟩,⟨Z1956,(R (R Z5402 u86 86) u106 106),Z1956,Z1956⟩,⟨Z2965,Z6067,Z2965,Z2965⟩,⟨Z3715,Z7029,Z3715,Z3715⟩⟩,⟨⟨(R (R Z1071 u81 81) u86 86),(R Z4979 u76 76),(R (R Z1071 u81 81) u86 86),(R (R Z1071 u81 81) u86 86)⟩,⟨Z2155,(R Z5622 u38 38),Z2155,Z2155⟩,⟨(R u127 Z3164 127),Z6499,(R u127 Z3164 127),(R u127 Z3164 127)⟩,⟨Z3878,Z7166,Z3878,Z3878⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u81 81),(R Z4080 u76 76),(R (R Z7342 u83 83) u92 92),(R (R (R u65 Z34 65) u66 66) u81 81)⟩,⟨(R u88 Z1165 88),(R (R Z5005 u76 76) u106 106),(R u88 Z1165 88),(R u88 Z1165 88)⟩,⟨(R Z2240 u111 111),Z5660,(R Z2240 u111 111),(R Z2240 u111 111)⟩,⟨Z3212,Z6587,Z3212,Z3212⟩⟩,⟨⟨(R u15 Z320 15),(R Z4528 u106 106),(R Z7638 u92 92),(R u15 Z320 15)⟩,⟨Z1481,Z5125,Z1481,Z1481⟩,⟨(R u49 Z2514 49),(R (R Z5759 u36 36) u38 38),(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨Z3349,(R Z6791 u68 68),Z3349,Z3349⟩⟩,⟨⟨Z577,(R Z4761 u106 106),Z7740,Z577⟩,⟨Z1765,(R Z5346 u86 86),Z1765,Z1765⟩,⟨(R (R Z2804 u86 86) u114 114),Z5854,(R (R Z2804 u86 86) u114 114),(R (R Z2804 u86 86) u114 114)⟩,⟨Z3587,(R (R Z6920 u83 83) u92 92),Z3587,Z3587⟩⟩,⟨⟨(R u79 Z742 79),Z4893,(R u79 Z742 79),(R u79 Z742 79)⟩,⟨Z2016,Z5449,Z2016,Z2016⟩,⟨(R u127 Z3045 127),(R Z6158 u116 116),(R u127 Z3045 127),(R u127 Z3045 127)⟩,⟨Z3747,Z7081,Z3747,Z3747⟩⟩⟩,⟨⟨⟨(R (R Z139 u68 68) u83 83),(R Z4152 u36 36),(R (R Z7389 u83 83) u116 116),(R (R Z139 u68 68) u83 83)⟩,⟨(R Z1257 u26 26),(R (R Z5024 u38 38) u76 76),(R Z1257 u26 26),(R Z1257 u26 26)⟩,⟨Z2314,(R Z5692 u106 106),Z2314,Z2314⟩,⟨(R u63 Z3232 63),Z6675,(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨(R u40 Z371 40),(R (R Z4596 u38 38) u106 106),(R Z7662 u92 92),(R u40 Z371 40)⟩,⟨Z1510,Z5145,Z1510,Z1510⟩,⟨(R u49 Z2549 49),(R Z5780 u36 36),(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3418,(R (R Z6823 u68 68) u92 92),Z3418,Z3418⟩⟩,⟨⟨(R u79 Z647 79),(R Z4798 u86 86),Z7768,(R u79 Z647 79)⟩,⟨Z1846,(R (R Z5366 u86 86) u106 106),Z1846,Z1846⟩,⟨(R u127 Z2849 127),(R (R Z5966 u68 68) u83 83),(R u127 Z2849 127),(R u127 Z2849 127)⟩,⟨Z3635,(R Z6972 u92 92),Z3635,Z3635⟩⟩,⟨⟨(R u15 Z764 15),(R Z4916 u76 76),(R u15 Z764 15),(R u15 Z764 15)⟩,⟨Z2087,(R Z5481 u106 106),Z2087,Z2087⟩,⟨Z3086,(R Z6287 u83 83),Z3086,Z3086⟩,⟨Z3814,Z7119,Z3814,Z3814⟩⟩⟩,⟨⟨⟨(R u65 Z226 65),(R (R Z4288 u86 86) u106 106),Z7438,(R u65 Z226 65)⟩,⟨(R u90 (R u82 Z1323 82) 90),(R Z5045 u76 76),(R u90 (R u82 Z1323 82) 90),(R u90 (R u82 Z1323 82) 90)⟩,⟨Z2354,(R Z5717 u38 38),Z2354,Z2354⟩,⟨(R u127 Z3256 127),(R Z6720 u68 68),(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨(R u65 Z447 65),(R Z4664 u106 106),(R Z7684 u92 92),(R u65 Z447 65)⟩,⟨(R u63 (R u15 Z1572 15) 63),(R Z5165 u106 106),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R (R Z2672 u20 20) u36 36),(R Z5804 u38 38),(R (R Z2672 u20 20) u36 36),(R (R Z2672 u20 20) u36 36)⟩,⟨Z3464,(R Z6844 u68 68),Z3464,Z3464⟩⟩,⟨⟨Z694,Z4847,(R Z7841 u116 116),Z694⟩,⟨Z1906,(R (R Z5384 u38 38) u86 86),Z1906,Z1906⟩,⟨(R u49 Z2927 49),(R Z6023 u68 68),(R u49 Z2927 49),(R u49 Z2927 49)⟩,⟨Z3689,Z6991,Z3689,Z3689⟩⟩,⟨⟨Z1023,(R (R Z4951 u76 76) u86 86),Z1023,Z1023⟩,⟨Z2142,Z5603,Z2142,Z2142⟩,⟨(R u63 Z3125 63),Z6445,(R u63 Z3125 63),(R u63 Z3125 63)⟩,⟨Z3859,Z7139,Z3859,Z3859⟩⟩⟩,⟨⟨⟨(R Z272 u38 38),(R Z4436 u38 38),(R Z7585 u116 116),(R Z272 u38 38)⟩,⟨(R Z1390 u92 92),(R Z5083 u86 86),(R Z1390 u92 92),(R Z1390 u92 92)⟩,⟨(R u112 Z2390 112),(R Z5736 u106 106),(R u112 Z2390 112),(R u112 Z2390 112)⟩,⟨(R u127 Z3295 127),(R (R Z6745 u68 68) u116 116),(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩,⟨⟨(R (R (R Z507 u66 66) u76 76) u106 106),(R Z4740 u76 76),(R Z7709 u116 116),(R (R (R Z507 u66 66) u76 76) u106 106)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5191,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨Z2750,Z5827,Z2750,Z2750⟩,⟨Z3536,(R (R Z6881 u68 68) u116 116),Z3536,Z3536⟩⟩,⟨⟨Z718,(R Z4867 u36 36),Z718,Z718⟩,⟨Z1960,(R Z5409 u86 86),Z1960,Z1960⟩,⟨Z2977,Z6083,Z2977,Z2977⟩,⟨Z3721,(R Z7034 u116 116),Z3721,Z3721⟩⟩,⟨⟨Z1084,(R (R Z4984 u76 76) u106 106),Z1084,Z1084⟩,⟨Z2189,Z5630,Z2189,Z2189⟩,⟨Z3177,Z6530,Z3177,Z3177⟩,⟨Z3882,(R Z7171 u116 116),Z3882,Z3882⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z4008,(R (R Z7320 u83 83) u92 92),(R u1 Z6 1)⟩,⟨(R (R Z1098 u18 18) u24 24),(R Z4990 u76 76),(R (R Z1098 u18 18) u24 24),(R (R Z1098 u18 18) u24 24)⟩,⟨Z2217,(R Z5637 u106 106),Z2217,Z2217⟩,⟨Z3196,Z6547,Z3196,Z3196⟩⟩,⟨⟨Z288,Z4468,Z7604,Z288⟩,⟨Z1413,(R Z5092 u36 36),Z1413,Z1413⟩,⟨(R u63 (R u15 Z2421 15) 63),Z5744,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨(R u127 (R u112 Z3300 112) 127),(R (R (R Z6767 u68 68) u83 83) u92 92),(R u127 (R u112 Z3300 112) 127),(R u127 (R u112 Z3300 112) 127)⟩⟩,⟨⟨(R u15 Z531 15),(R Z4745 u76 76),Z7722,(R u15 Z531 15)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R Z5318 u38 38) u86 86),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R Z2774 u38 38),Z5836,(R Z2774 u38 38),(R Z2774 u38 38)⟩,⟨Z3553,(R Z6889 u92 92),Z3553,Z3553⟩⟩,⟨⟨Z723,(R Z4874 u38 38),Z723,Z723⟩,⟨(R Z1971 u104 104),(R Z5417 u86 86),(R Z1971 u104 104),(R Z1971 u104 104)⟩,⟨Z2992,(R Z6106 u83 83),Z2992,Z2992⟩,⟨Z3727,(R Z7058 u83 83),Z3727,Z3727⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4100 u76 76),(R Z7349 u83 83),(R u1 Z42 1)⟩,⟨(R u88 Z1216 88),(R (R (R Z5012 u36 36) u38 38) u76 76),(R u88 Z1216 88),(R u88 Z1216 88)⟩,⟨Z2252,(R (R Z5665 u36 36) u106 106),Z2252,Z2252⟩,⟨Z3218,Z6623,Z3218,Z3218⟩⟩,⟨⟨(R u79 Z340 79),Z4552,(R Z7646 u92 92),(R u79 Z340 79)⟩,⟨Z1494,Z5130,Z1494,Z1494⟩,⟨(R u113 Z2531 113),(R Z5765 u36 36),(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3357,(R Z6810 u68 68),Z3357,Z3357⟩⟩,⟨⟨Z587,Z4767,Z7755,Z587⟩,⟨Z1796,(R Z5352 u86 86),Z1796,Z1796⟩,⟨(R u63 Z2814 63),Z5862,(R u63 Z2814 63),(R u63 Z2814 63)⟩,⟨Z3595,(R Z6930 u83 83),Z3595,Z3595⟩⟩,⟨⟨(R u79 Z748 79),Z4902,(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R (R Z2027 u104 104) u111 111),(R Z5457 u106 106),(R (R Z2027 u104 104) u111 111),(R (R Z2027 u104 104) u111 111)⟩,⟨(R u127 Z3057 127),Z6167,(R u127 Z3057 127),(R u127 Z3057 127)⟩,⟨Z3773,(R Z7107 u92 92),Z3773,Z3773⟩⟩⟩,⟨⟨⟨(R (R Z165 u20 20) u36 36),(R Z4164 u106 106),(R Z7420 u116 116),(R (R Z165 u20 20) u36 36)⟩,⟨(R u90 Z1265 90),(R Z5030 u76 76),(R u90 Z1265 90),(R u90 Z1265 90)⟩,⟨Z2328,Z5705,Z2328,Z2328⟩,⟨(R u63 Z3238 63),Z6695,(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨Z406,(R Z4620 u38 38),(R Z7673 u92 92),Z406⟩,⟨(R u90 Z1527 90),(R (R Z5150 u36 36) u106 106),(R u90 Z1527 90),(R u90 Z1527 90)⟩,⟨(R u49 Z2609 49),(R Z5788 u36 36),(R u49 Z2609 49),(R u49 Z2609 49)⟩,⟨Z3437,(R (R Z6828 u68 68) u92 92),Z3437,Z3437⟩⟩,⟨⟨(R u79 Z659 79),Z4812,Z7789,(R u79 Z659 79)⟩,⟨(R (R (R Z1870 u68 68) u104 104) u116 116),(R Z5372 u86 86),(R (R (R Z1870 u68 68) u104 104) u116 116),(R (R (R Z1870 u68 68) u104 104) u116 116)⟩,⟨Z2860,(R Z5990 u68 68),Z2860,Z2860⟩,⟨Z3644,(R Z6978 u92 92),Z3644,Z3644⟩⟩,⟨⟨(R u79 Z792 79),(R (R Z4939 u76 76) u86 86),(R u79 Z792 79),(R u79 Z792 79)⟩,⟨Z2125,(R Z5493 u106 106),Z2125,Z2125⟩,⟨Z3094,Z6310,Z3094,Z3094⟩,⟨Z3826,(R Z7125 u116 116),Z3826,Z3826⟩⟩⟩,⟨⟨⟨(R u65 Z238 65),(R Z4332 u36 36),(R Z7450 u116 116),(R u65 Z238 65)⟩,⟨(R (R u90 Z1337 90) u92 92),(R Z5055 u76 76),(R (R u90 Z1337 90) u92 92),(R (R u90 Z1337 90) u92 92)⟩,⟨(R (R Z2370 u38 38) u48 48),(R Z5723 u38 38),(R (R Z2370 u38 38) u48 48),(R (R Z2370 u38 38) u48 48)⟩,⟨Z3264,(R Z6727 u68 68),Z3264,Z3264⟩⟩,⟨⟨Z459,Z4692,Z7689,Z459⟩,⟨(R u127 (R u79 Z1599 79) 127),(R Z5172 u106 106),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u49 Z2707 49),(R Z5810 u38 38),(R u49 Z2707 49),(R u49 Z2707 49)⟩,⟨Z3503,(R Z6854 u68 68),Z3503,Z3503⟩⟩,⟨⟨Z704,Z4853,(R Z7850 u116 116),Z704⟩,⟨Z1917,(R Z5391 u86 86),Z1917,Z1917⟩,⟨(R u113 Z2947 113),(R Z6038 u83 83),(R u113 Z2947 113),(R u113 Z2947 113)⟩,⟨Z3696,Z7008,Z3696,Z3696⟩⟩,⟨⟨Z1045,(R (R Z4957 u38 38) u76 76),Z1045,Z1045⟩,⟨Z2148,(R Z5609 u36 36),Z2148,Z2148⟩,⟨(R u63 Z3140 63),(R Z6470 u92 92),(R u63 Z3140 63),(R u63 Z3140 63)⟩,⟨Z3866,Z7151,Z3866,Z3866⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z4024 u106 106),(R (R Z7333 u83 83) u92 92),(R u1 Z18 1)⟩,⟨Z1141,(R Z4997 u76 76),Z1141,Z1141⟩,⟨Z2224,Z5650,Z2224,Z2224⟩,⟨Z3200,(R Z6559 u116 116),Z3200,Z3200⟩⟩,⟨⟨(R (R Z299 u66 66) u86 86),Z4484,(R Z7630 u116 116),(R (R Z299 u66 66) u86 86)⟩,⟨Z1452,Z5099,Z1452,Z1452⟩,⟨(R u112 (R (R Z2501 u104 104) u111 111) 112),Z5751,(R u112 (R (R Z2501 u104 104) u111 111) 112),(R u112 (R (R Z2501 u104 104) u111 111) 112)⟩,⟨Z3320,(R (R (R Z6776 u68 68) u83 83) u116 116),Z3320,Z3320⟩⟩,⟨⟨(R u79 Z556 79),(R Z4750 u76 76),(R Z7727 u116 116),(R u79 Z556 79)⟩,⟨(R (R Z1734 u36 36) u38 38),(R Z5324 u86 86),(R (R Z1734 u36 36) u38 38),(R (R Z1734 u36 36) u38 38)⟩,⟨(R Z2779 u38 38),(R Z5842 u106 106),(R Z2779 u38 38),(R Z2779 u38 38)⟩,⟨Z3561,Z6896,Z3561,Z3561⟩⟩,⟨⟨(R u15 Z731 15),(R Z4883 u106 106),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨(R Z1976 u104 104),(R Z5436 u106 106),(R Z1976 u104 104),(R Z1976 u104 104)⟩,⟨(R (R Z3012 u106 106) u114 114),Z6130,(R (R Z3012 u106 106) u114 114),(R (R Z3012 u106 106) u114 114)⟩,⟨Z3735,(R Z7066 u83 83),Z3735,Z3735⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),(R Z4116 u76 76),(R Z7356 u83 83),(R u1 Z90 1)⟩,⟨(R u88 (R u84 Z1227 84) 88),(R (R Z5016 u36 36) u76 76),(R u88 (R u84 Z1227 84) 88),(R u88 (R u84 Z1227 84) 88)⟩,⟨(R u112 Z2273 112),(R Z5671 u36 36),(R u112 Z2273 112),(R u112 Z2273 112)⟩,⟨Z3223,(R Z6662 u116 116),Z3223,Z3223⟩⟩,⟨⟨(R u79 Z346 79),(R (R Z4564 u36 36) u106 106),(R Z7650 u92 92),(R u79 Z346 79)⟩,⟨Z1499,Z5135,Z1499,Z1499⟩,⟨(R u113 Z2537 113),(R (R Z5769 u36 36) u106 106),(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3376,(R (R Z6815 u68 68) u116 116),Z3376,Z3376⟩⟩,⟨⟨(R u15 Z619 15),(R (R Z4789 u36 36) u86 86),(R Z7760 u116 116),(R u15 Z619 15)⟩,⟨Z1800,(R (R Z5356 u86 86) u106 106),Z1800,Z1800⟩,⟨Z2829,Z5883,Z2829,Z2829⟩,⟨Z3616,(R Z6943 u116 116),Z3616,Z3616⟩⟩,⟨⟨(R u79 Z754 79),(R Z4908 u76 76),(R u79 Z754 79),(R u79 Z754 79)⟩,⟨(R (R u40 (R (R Z2051 u36 36) u38 38) 40) u48 48),(R Z5465 u36 36),(R (R u40 (R (R Z2051 u36 36) u38 38) 40) u48 48),(R (R u40 (R (R Z2051 u36 36) u38 38) 40) u48 48)⟩,⟨Z3068,(R Z6250 u83 83),Z3068,Z3068⟩,⟨Z3795,(R Z7112 u92 92),Z3795,Z3795⟩⟩⟩,⟨⟨⟨(R u1 Z200 1),Z4184,(R Z7426 u92 92),(R u1 Z200 1)⟩,⟨Z1274,(R Z5035 u76 76),Z1274,Z1274⟩,⟨Z2340,(R Z5709 u36 36),Z2340,Z2340⟩,⟨(R u63 Z3247 63),(R Z6707 u116 116),(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨(R u1 Z415 1),Z4640,(R Z7677 u92 92),(R u1 Z415 1)⟩,⟨(R u90 Z1533 90),(R Z5156 u36 36),(R u90 Z1533 90),(R u90 Z1533 90)⟩,⟨(R (R Z2645 u83 83) u116 116),(R Z5795 u38 38),(R (R Z2645 u83 83) u116 116),(R (R Z2645 u83 83) u116 116)⟩,⟨Z3454,(R Z6833 u68 68),Z3454,Z3454⟩⟩,⟨⟨Z682,Z4832,Z7807,Z682⟩,⟨(R Z1894 u38 38),(R (R Z5376 u36 36) u86 86),(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨(R Z2881 u24 24),(R Z6006 u68 68),(R Z2881 u24 24),(R Z2881 u24 24)⟩,⟨Z3651,Z6982,Z3651,Z3651⟩⟩,⟨⟨(R u49 (R u1 Z830 1) 49),(R (R (R Z4943 u38 38) u76 76) u86 86),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨(R Z2134 u106 106),(R Z5588 u36 36),(R Z2134 u106 106),(R Z2134 u106 106)⟩,⟨(R Z3118 u116 116),Z6335,(R Z3118 u116 116),(R Z3118 u116 116)⟩,⟨Z3832,Z7129,Z3832,Z3832⟩⟩⟩,⟨⟨⟨Z255,(R Z4343 u106 106),Z7478,Z255⟩,⟨Z1345,(R Z5076 u86 86),Z1345,Z1345⟩,⟨(R u112 Z2377 112),Z5727,(R u112 Z2377 112),(R u112 Z2377 112)⟩,⟨(R u63 Z3269 63),(R (R Z6732 u68 68) u83 83),(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨Z477,Z4728,Z7695,Z477⟩,⟨Z1629,(R Z5177 u106 106),Z1629,Z1629⟩,⟨(R u113 Z2732 113),(R Z5817 u106 106),(R u113 Z2732 113),(R u113 Z2732 113)⟩,⟨Z3519,(R Z6870 u68 68),Z3519,Z3519⟩⟩,⟨⟨Z708,Z4858,Z708,Z708⟩,⟨Z1922,(R (R Z5398 u86 86) u106 106),Z1922,Z1922⟩,⟨(R u113 Z2956 113),Z6058,(R u113 Z2956 113),(R u113 Z2956 113)⟩,⟨Z3703,Z7023,Z3703,Z3703⟩⟩,⟨⟨Z1065,(R Z4963 u76 76),Z1065,Z1065⟩,⟨Z2152,(R Z5615 u36 36),Z2152,Z2152⟩,⟨(R u127 Z3154 127),(R Z6491 u92 92),(R u127 Z3154 127),(R u127 Z3154 127)⟩,⟨Z3875,Z7162,Z3875,Z3875⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z4052 u76 76),(R (R Z7339 u83 83) u92 92),(R u65 Z28 65)⟩,⟨(R Z1154 u24 24),(R (R Z5002 u36 36) u76 76),(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨(R Z2236 u111 111),(R Z5654 u38 38),(R Z2236 u111 111),(R Z2236 u111 111)⟩,⟨Z3208,Z6571,Z3208,Z3208⟩⟩,⟨⟨(R u15 Z315 15),(R Z4516 u36 36),(R Z7634 u92 92),(R u15 Z315 15)⟩,⟨Z1471,(R Z5117 u36 36),Z1471,Z1471⟩,⟨(R u112 (R (R Z2505 u104 104) u111 111) 112),(R (R Z5755 u36 36) u38 38),(R u112 (R (R Z2505 u104 104) u111 111) 112),(R u112 (R (R Z2505 u104 104) u111 111) 112)⟩,⟨Z3325,(R Z6782 u68 68),Z3325,Z3325⟩⟩,⟨⟨Z568,Z4757,Z7732,Z568⟩,⟨(R (R Z1760 u66 66) u106 106),(R Z5341 u86 86),(R (R Z1760 u66 66) u106 106),(R (R Z1760 u66 66) u106 106)⟩,⟨Z2793,(R Z5850 u106 106),Z2793,Z2793⟩,⟨Z3581,Z6900,Z3581,Z3581⟩⟩,⟨⟨(R u15 Z737 15),(R Z4888 u106 106),(R u15 Z737 15),(R u15 Z737 15)⟩,⟨(R u40 Z1981 40),(R Z5444 u36 36),(R u40 Z1981 40),(R u40 Z1981 40)⟩,⟨(R u63 Z3031 63),Z6146,(R u63 Z3031 63),(R u63 Z3031 63)⟩,⟨Z3743,Z7072,Z3743,Z3743⟩⟩⟩,⟨⟨⟨Z113,Z4132,(R Z7368 u83 83),Z113⟩,⟨Z1251,(R (R Z5021 u38 38) u76 76),Z1251,Z1251⟩,⟨(R (R Z2292 u76 76) u106 106),(R Z5679 u38 38),(R (R Z2292 u76 76) u106 106),(R (R Z2292 u76 76) u106 106)⟩,⟨Z3227,Z6669,Z3227,Z3227⟩⟩,⟨⟨(R u40 Z357 40),(R Z4584 u36 36),(R Z7656 u92 92),(R u40 Z357 40)⟩,⟨Z1504,(R Z5139 u38 38),Z1504,Z1504⟩,⟨(R u49 Z2544 49),(R Z5774 u36 36),(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨Z3412,(R (R Z6819 u68 68) u92 92),Z3412,Z3412⟩⟩,⟨⟨(R u15 Z634 15),(R Z4794 u86 86),Z7765,(R u15 Z634 15)⟩,⟨Z1814,(R (R Z5363 u36 36) u86 86),Z1814,Z1814⟩,⟨(R u127 Z2841 127),(R Z5955 u68 68),(R u127 Z2841 127),(R u127 Z2841 127)⟩,⟨Z3620,Z6969,Z3620,Z3620⟩⟩,⟨⟨(R u15 Z760 15),(R (R Z4912 u38 38) u76 76),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨(R (R u40 (R (R Z2056 u36 36) u38 38) 40) u48 48),(R Z5471 u36 36),(R (R u40 (R (R Z2056 u36 36) u38 38) 40) u48 48),(R (R u40 (R (R Z2056 u36 36) u38 38) 40) u48 48)⟩,⟨Z3079,(R Z6274 u83 83),Z3079,Z3079⟩,⟨Z3810,(R Z7116 u92 92),Z3810,Z3810⟩⟩⟩,⟨⟨⟨(R u1 Z213 1),(R (R Z4276 u36 36) u86 86),(R Z7432 u92 92),(R u1 Z213 1)⟩,⟨(R u90 Z1320 90),(R (R Z5041 u76 76) u106 106),(R u90 Z1320 90),(R u90 Z1320 90)⟩,⟨(R Z2345 u111 111),(R Z5714 u36 36),(R Z2345 u111 111),(R Z2345 u111 111)⟩,⟨(R u127 Z3252 127),(R Z6716 u68 68),(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨(R u65 Z440 65),(R Z4656 u106 106),(R Z7681 u92 92),(R u65 Z440 65)⟩,⟨(R Z1550 u86 86),(R Z5162 u38 38),(R Z1550 u86 86),(R Z1550 u86 86)⟩,⟨(R Z2669 u20 20),(R (R Z5800 u38 38) u106 106),(R Z2669 u20 20),(R Z2669 u20 20)⟩,⟨Z3460,(R Z6837 u68 68),Z3460,Z3460⟩⟩,⟨⟨Z691,(R Z4839 u36 36),(R Z7834 u116 116),Z691⟩,⟨Z1900,(R (R Z5381 u36 36) u86 86),Z1900,Z1900⟩,⟨Z2912,(R (R Z6018 u68 68) u116 116),Z2912,Z2912⟩,⟨Z3666,Z6988,Z3666,Z3666⟩⟩,⟨⟨(R Z938 u20 20),(R (R Z4947 u76 76) u86 86),(R Z938 u20 20),(R Z938 u20 20)⟩,⟨Z2139,(R Z5599 u38 38),Z2139,Z2139⟩,⟨(R (R Z3122 u92 92) u116 116),Z6410,(R (R Z3122 u92 92) u116 116),(R (R Z3122 u92 92) u116 116)⟩,⟨Z3848,(R Z7134 u116 116),Z3848,Z3848⟩⟩⟩,⟨⟨⟨(R Z269 u38 38),Z4423,(R (R Z7575 u92 92) u116 116),(R Z269 u38 38)⟩,⟨Z1383,(R Z5080 u86 86),Z1383,Z1383⟩,⟨Z2384,(R Z5732 u106 106),Z2384,Z2384⟩,⟨(R u127 Z3292 127),(R Z6738 u68 68),(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩,⟨⟨(R Z484 u26 26),(R Z4736 u76 76),Z7703,(R Z484 u26 26)⟩,⟨(R u88 Z1647 88),Z5184,(R u88 Z1647 88),(R u88 Z1647 88)⟩,⟨(R u113 Z2743 113),Z5823,(R u113 Z2743 113),(R u113 Z2743 113)⟩,⟨Z3530,(R Z6876 u68 68),Z3530,Z3530⟩⟩,⟨⟨Z714,(R Z4863 u36 36),Z714,Z714⟩,⟨Z1957,(R Z5405 u86 86),Z1957,Z1957⟩,⟨Z2966,Z6071,Z2966,Z2966⟩,⟨Z3716,Z7030,Z3716,Z3716⟩⟩,⟨⟨(R (R Z1072 u81 81) u86 86),(R (R Z4981 u36 36) u76 76),(R (R Z1072 u81 81) u86 86),(R (R Z1072 u81 81) u86 86)⟩,⟨Z2156,(R Z5623 u38 38),Z2156,Z2156⟩,⟨(R u127 Z3165 127),Z6510,(R u127 Z3165 127),(R u127 Z3165 127)⟩,⟨Z3879,(R Z7167 u116 116),Z3879,Z3879⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),(R (R Z4084 u36 36) u76 76),(R Z7343 u83 83),(R u1 Z36 1)⟩,⟨(R Z1181 u83 83),(R Z5007 u76 76),(R Z1181 u83 83),(R Z1181 u83 83)⟩,⟨(R Z2241 u111 111),Z5661,(R Z2241 u111 111),(R Z2241 u111 111)⟩,⟨Z3213,Z6595,Z3213,Z3213⟩⟩,⟨⟨(R u79 Z328 79),Z4532,(R Z7639 u92 92),(R u79 Z328 79)⟩,⟨Z1482,Z5126,Z1482,Z1482⟩,⟨(R u49 Z2515 49),(R (R Z5760 u36 36) u38 38),(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨Z3351,(R Z6792 u68 68),Z3351,Z3351⟩⟩,⟨⟨Z579,Z4762,Z7742,Z579⟩,⟨(R Z1786 u36 36),(R Z5347 u86 86),(R Z1786 u36 36),(R Z1786 u36 36)⟩,⟨(R (R Z2805 u86 86) u114 114),Z5855,(R (R Z2805 u86 86) u114 114),(R (R Z2805 u86 86) u114 114)⟩,⟨Z3589,(R Z6921 u83 83),Z3589,Z3589⟩⟩,⟨⟨(R u79 Z743 79),Z4895,(R u79 Z743 79),(R u79 Z743 79)⟩,⟨Z2019,Z5452,Z2019,Z2019⟩,⟨(R u127 Z3049 127),(R Z6159 u116 116),(R u127 Z3049 127),(R u127 Z3049 127)⟩,⟨Z3756,Z7096,Z3756,Z3756⟩⟩⟩,⟨⟨⟨Z146,(R Z4153 u38 38),(R Z7390 u83 83),Z146⟩,⟨(R Z1259 u26 26),(R (R Z5026 u38 38) u76 76),(R Z1259 u26 26),(R Z1259 u26 26)⟩,⟨Z2318,Z5693,Z2318,Z2318⟩,⟨(R u63 Z3233 63),(R Z6679 u116 116),(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨(R Z374 u24 24),(R Z4600 u38 38),(R Z7663 u92 92),(R Z374 u24 24)⟩,⟨Z1514,Z5146,Z1514,Z1514⟩,⟨Z2594,(R Z5781 u36 36),Z2594,Z2594⟩,⟨Z3420,(R (R Z6824 u68 68) u92 92),Z3420,Z3420⟩⟩,⟨⟨(R u79 Z648 79),Z4801,Z7770,(R u79 Z648 79)⟩,⟨(R (R Z1865 u104 104) u116 116),(R Z5367 u86 86),(R (R Z1865 u104 104) u116 116),(R (R Z1865 u104 104) u116 116)⟩,⟨(R u127 Z2850 127),(R Z5970 u68 68),(R u127 Z2850 127),(R u127 Z2850 127)⟩,⟨Z3637,(R Z6973 u92 92),Z3637,Z3637⟩⟩,⟨⟨(R u15 Z766 15),(R Z4918 u76 76),(R u15 Z766 15),(R u15 Z766 15)⟩,⟨Z2104,(R Z5488 u106 106),Z2104,Z2104⟩,⟨Z3087,(R Z6290 u83 83),Z3087,Z3087⟩,⟨Z3816,Z7120,Z3816,Z3816⟩⟩⟩,⟨⟨⟨(R u65 Z227 65),(R Z4307 u86 86),Z7440,(R u65 Z227 65)⟩,⟨(R u90 (R u82 Z1331 82) 90),(R Z5048 u76 76),(R u90 (R u82 Z1331 82) 90),(R u90 (R u82 Z1331 82) 90)⟩,⟨Z2355,(R (R Z5718 u38 38) u106 106),Z2355,Z2355⟩,⟨(R u127 Z3257 127),(R Z6722 u68 68),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R u65 Z449 65),(R Z4668 u106 106),(R (R Z7685 u92 92) u116 116),(R u65 Z449 65)⟩,⟨(R u63 (R u15 Z1573 15) 63),Z5166,(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R (R Z2673 u20 20) u36 36),(R Z5805 u38 38),(R (R Z2673 u20 20) u36 36),(R (R Z2673 u20 20) u36 36)⟩,⟨Z3465,(R Z6846 u68 68),Z3465,Z3465⟩⟩,⟨⟨Z695,Z4848,(R Z7843 u116 116),Z695⟩,⟨Z1907,(R (R Z5387 u38 38) u86 86),Z1907,Z1907⟩,⟨(R u49 Z2932 49),(R Z6026 u68 68),(R u49 Z2932 49),(R u49 Z2932 49)⟩,⟨Z3690,Z6995,Z3690,Z3690⟩⟩,⟨⟨Z1025,(R Z4953 u76 76),Z1025,Z1025⟩,⟨Z2143,Z5605,Z2143,Z2143⟩,⟨(R u63 Z3126 63),Z6446,(R u63 Z3126 63),(R u63 Z3126 63)⟩,⟨Z3860,Z7140,Z3860,Z3860⟩⟩⟩,⟨⟨⟨(R Z273 u38 38),Z4440,Z7586,(R Z273 u38 38)⟩,⟨(R (R Z1392 u83 83) u92 92),(R Z5085 u86 86),(R (R Z1392 u83 83) u92 92),(R (R Z1392 u83 83) u92 92)⟩,⟨Z2394,(R Z5737 u106 106),Z2394,Z2394⟩,⟨(R u127 (R u112 Z3296 112) 127),(R Z6746 u68 68),(R u127 (R u112 Z3296 112) 127),(R u127 (R u112 Z3296 112) 127)⟩⟩,⟨⟨Z512,(R (R Z4741 u36 36) u76 76),Z7710,Z512⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5192,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨Z2753,Z5829,Z2753,Z2753⟩,⟨Z3538,(R (R Z6882 u68 68) u116 116),Z3538,Z3538⟩⟩,⟨⟨Z719,(R (R Z4869 u38 38) u106 106),Z719,Z719⟩,⟨Z1967,(R Z5410 u86 86),Z1967,Z1967⟩,⟨(R Z2987 u26 26),Z6087,(R Z2987 u26 26),(R Z2987 u26 26)⟩,⟨Z3722,(R Z7035 u116 116),Z3722,Z3722⟩⟩,⟨⟨Z1085,(R Z4985 u76 76),Z1085,Z1085⟩,⟨Z2209,Z5631,Z2209,Z2209⟩,⟨Z3182,Z6535,Z3182,Z3182⟩,⟨Z3883,Z7172,Z3883,Z3883⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p33502 ok33502)
