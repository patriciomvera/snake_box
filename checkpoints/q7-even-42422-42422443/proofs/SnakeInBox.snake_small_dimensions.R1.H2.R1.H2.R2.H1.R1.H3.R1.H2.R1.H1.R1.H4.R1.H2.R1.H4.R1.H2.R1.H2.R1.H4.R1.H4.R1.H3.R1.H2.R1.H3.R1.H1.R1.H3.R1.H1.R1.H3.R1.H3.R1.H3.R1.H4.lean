import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H1_R1_H3_R1_H1_R1_H3_R1_H3_R1_H3_R1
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
private def s25454 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 131954482479188) (lf 57349) (lf 57349)) (node (lf 1581231) (lf 900815588623450158) (lf 1581231) (lf 1581231)) (node (lf 64327135158341) (lf 122609640030288) (lf 64327135158341) (lf 64327135158341)) (node (lf 1153060609606975708) (lf 882796790993469478) (lf 1153060609606975708) (lf 1153060609606975708))) (node (node (lf 1206980094371930122) (lf 837748701165731856) (lf 1206980094371930122) (lf 1206980094371930122)) (node (lf 31339772813337) (lf 1080976072969682998) (lf 31339772813337) (lf 31339772813337)) (node (lf 6241820701) (lf 882803388063301640) (lf 6241820701) (lf 6241820701)) (node (lf 3277077) (lf 882803390747803698) (lf 3277077) (lf 3277077))) (node (node (lf 85771907383428) (lf 927840484519739416) (lf 85771907383428) (lf 85771907383428)) (node (lf 125907840344261) (lf 1080977173957705806) (lf 125907840344261) (lf 125907840344261)) (node (lf 7584161895) (lf 91264834125836) (lf 7584161895) (lf 7584161895)) (node (lf 3539279) (lf 972885278900027460) (lf 3539279) (lf 3539279))) (node (node (lf 1319067) (lf 7379508363183486566428) (lf 1319067) (lf 1319067)) (node (lf 129206509478091) (lf 122605479493652) (lf 129206509478091) (lf 129206509478091)) (node (lf 16309182643) (lf 7748380189865518874644) (lf 16309182643) (lf 16309182643)) (lf 878301992559493136))) (node (node (node (lf 1597575) (lf 1080943082922508304) (lf 1597575) (lf 1597575)) (node (lf 133602945179827) (lf 7379535397975390371892) (lf 133602945179827) (lf 133602945179827)) (node (lf 65426781003847) (lf 1099000919389798492) (lf 65426781003847) (lf 65426781003847)) (node (lf 2105567) (lf 91266445082662) (lf 2105567) (lf 2105567))) (node (node (lf 11745222795) (lf 9298059812248247402512) (lf 11745222795) (lf 11745222795)) (node (lf 8254873651) (lf 9298023806540972556346) (lf 8254873651) (lf 8254873651)) (node (lf 6241853521) (lf 891820483057057800) (lf 6241853521) (lf 6241853521)) (node (lf 3506473) (lf 1098976173398753330) (lf 3506473) (lf 3506473))) (node (node (lf 13745439023113) (lf 102260219002904) (lf 13745439023113) (lf 13745439023113)) (node (lf 127007486189767) (lf 1135024762163740756) (lf 127007486189767) (lf 127007486189767)) (node (lf 68727060930661) (lf 909824986230177804) (lf 68727060930661) (lf 68727060930661)) (node (lf 3440993) (lf 972888576092667978) (lf 3440993) (lf 3440993))) (node (node (lf 2214830097) (lf 837755298235498524) (lf 2214830097) (lf 2214830097)) (node (lf 14765629636) (lf 122608700391466) (lf 14765629636) (lf 14765629636)) (node (lf 7986896983) (lf 801722102901522452) (lf 7986896983) (lf 7986896983)) (lf 878297595318222876))) (node (node (node (lf 4764803079) (lf 6715398548333900709904) (lf 4764803079) (lf 4764803079)) (node (lf 7852204085) (lf 8855337974269622157364) (lf 7852204085) (lf 7852204085)) (node (lf 48934106603545) (lf 6979420168) (lf 48934106603545) (lf 48934106603545)) (node (lf 1056881) (lf 972878680487821354) (lf 1056881) (lf 1056881))) (node (node (lf 1812111379) (lf 8855401004873196158992) (lf 1812111379) (lf 1812111379)) (node (lf 8389042205) (lf 981896881838440512) (lf 8389042205) (lf 8389042205)) (node (lf 1925349) (lf 1098989367538040840) (lf 1925349) (lf 1925349)) (node (lf 3178813) (lf 101162318168120) (lf 3178813) (lf 3178813))) (node (node (lf 10537361555) (lf 963880277192015896) (lf 10537361555) (lf 10537361555)) (node (lf 44535120453641) (lf 122609103093768) (lf 44535120453641) (lf 44535120453641)) (node (lf 16175194319) (lf 972885277557686284) (lf 16175194319) (lf 16175194319)) (node (lf 3309933) (lf 1098999263142838352) (lf 3309933) (lf 3309933))) (node (node (lf 1876149) (lf 8855337961075482624028) (lf 1876149) (lf 1876149)) (node (lf 44535523123217) (lf 1099000916571226162) (lf 44535523123217) (lf 44535523123217)) (node (lf 17248985273) (lf 7748515297854340235284) (lf 17248985273) (lf 17248985273)) (lf 107214463991860))) (node (node (node (lf 4899086345) (lf 7600869285471334072336) (lf 4899086345) (lf 4899086345)) (node (lf 93696104730989123407855638) (lf 9298140896832749518900) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 138003542139083) (lf 882796790993436680) (lf 138003542139083) (lf 138003542139083)) (node (lf 3318163) (lf 115454224498730) (lf 3318163) (lf 3318163))) (node (node (lf 46730922074131) (lf 810743593928343576) (lf 46730922074131) (lf 46730922074131)) (node (lf 1153027620231119008) (lf 112163608494152) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 7852564549) (lf 1098999263142838280) (lf 7852564549) (lf 7852564549)) (node (lf 3293509) (lf 891820485338775620) (lf 3293509) (lf 3293509))) (node (node (lf 121506572230805) (lf 131948912214040) (lf 121506572230805) (lf 121506572230805)) (node (lf 99135754527527676485861384) (lf 122609640030220) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 17181843694) (lf 7248412684) (lf 17181843694) (lf 17181843694)) (node (lf 3187075) (lf 1098999263142936668) (lf 3187075) (lf 3187075))) (node (node (lf 7046897673) (lf 9298140883638609985564) (lf 7046897673) (lf 7046897673)) (node (lf 63227757748243) (lf 1099000917779185732) (lf 63227757748243) (lf 63227757748243)) (node (lf 16980598971) (lf 7969939277134040809492) (lf 16980598971) (lf 16980598971)) (lf 981890277923356707)))) (node (node (node (node (lf 548869) (lf 702640708586242064) (lf 548869) (lf 548869)) (node (lf 16174669969) (lf 1135019267961356334) (lf 16174669969) (lf 16174669969)) (node (lf 51133264076821) (lf 14966161488) (lf 51133264076821) (lf 51133264076821)) (node (lf 139105000128732) (lf 7748434242956652068902) (lf 139105000128732) (lf 139105000128732))) (node (node (lf 1140973579) (lf 918839886764048400) (lf 1140973579) (lf 1140973579)) (node (lf 4362543157) (lf 981884780365381686) (lf 4362543157) (lf 4362543157)) (node (lf 139103053766861) (lf 97863514603528) (lf 139103053766861) (lf 139103053766861)) (node (lf 3424537) (lf 909824988243640370) (lf 3424537) (lf 3424537))) (node (node (lf 98966516703364) (lf 1135006070465789976) (lf 98966516703364) (lf 98966516703364)) (node (lf 1026930679425286276) (lf 138552156323924) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 7584161865) (lf 101158828195852) (lf 7584161865) (lf 7584161865)) (node (lf 3408215) (lf 9003002007648207601732) (lf 3408215) (lf 3408215))) (node (node (lf 1826977) (lf 8043591149838238384156) (lf 1826977) (lf 1826977)) (node (lf 129206375243915) (lf 1004403883113906214) (lf 129206375243915) (lf 129206375243915)) (node (lf 13724936101522781798484) (lf 9002758786880050085908) (lf 13724936101522781798484) (lf 13724936101522781798484)) (lf 900827137522073616))) (node (node (node (lf 1089541) (lf 6715317483540607893520) (lf 1089541) (lf 1089541)) (node (lf 133603213631667) (lf 8855274923874838855732) (lf 133603213631667) (lf 133603213631667)) (node (lf 12618104419557713690646) (lf 134155384815724) (lf 12618104419557713690646) (lf 12618104419557713690646)) (node (lf 2056415) (lf 972868785957175334) (lf 2056415) (lf 2056415))) (node (node (lf 7600842263877932630150) (lf 981896878617214992) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 137451705688242) (lf 1080966172667183162) (lf 137451705688242) (lf 137451705688242)) (node (lf 1585337443753328672) (lf 972885277557686280) (lf 1585337443753328672) (lf 1585337443753328672)) (node (lf 3309867) (lf 7969876246530466807864) (lf 3309867) (lf 3309867))) (node (node (lf 48929945329673) (lf 1135009369000722456) (lf 48929945329673) (lf 48929945329673)) (node (lf 8486466157489772093634) (lf 9298239994716249522262) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 1639378441600868458) (lf 97863514603532) (lf 1639378441600868458) (lf 1639378441600868458)) (node (lf 3539297) (lf 972888577166475338) (lf 3539297) (lf 3539297))) (node (node (lf 270361) (lf 7379562406379015110684) (lf 270361) (lf 270361)) (node (lf 44535523106831) (lf 122609640030250) (lf 44535523106831) (lf 44535523106831)) (node (lf 2023655) (lf 801722104512135188) (lf 2023655) (lf 2023655)) (lf 900827138327379996))) (node (node (node (lf 13355835527) (lf 918829991159250960) (lf 13355835527) (lf 13355835527)) (node (lf 134702591025331) (lf 981896881033134132) (lf 134702591025331) (lf 134702591025331)) (node (lf 5973385289) (lf 81366679191560) (lf 5973385289) (lf 5973385289)) (node (lf 17249050865) (lf 891820483057057834) (lf 17249050865) (lf 17249050865))) (node (node (lf 5570256915) (lf 810733698323546136) (lf 5570256915) (lf 5570256915)) (node (lf 532543) (lf 8855365002464456196160) (lf 532543) (lf 532543)) (node (lf 1990887) (lf 6979977224) (lf 1990887) (lf 1990887)) (node (lf 3326269) (lf 9002956965054864048184) (lf 3326269) (lf 3326269))) (node (node (lf 12550627475) (lf 13690896408) (lf 12550627475) (lf 12550627475)) (node (lf 48933703852101) (lf 122610311200776) (lf 48933703852101) (lf 48933703852101)) (node (lf 16040911055) (lf 1098986069003108364) (lf 16040911055) (lf 16040911055)) (node (lf 3457393) (lf 8117540285406610391122) (lf 3457393) (lf 3457393))) (node (node (lf 3691307015) (lf 963882480913006620) (lf 3691307015) (lf 3691307015)) (node (lf 7583965257) (lf 1004421476508172344) (lf 7583965257) (lf 7583965257)) (node (lf 140753999134904) (lf 882786898073387028) (lf 140753999134904) (lf 140753999134904)) (lf 878304194132918326))) (node (node (node (lf 1006739467) (lf 8855247882485865283600) (lf 1006739467) (lf 1006739467)) (node (lf 135802102669491) (lf 8855274924974350483510) (lf 135802102669491) (lf 135802102669491)) (node (lf 8191345281055680184474) (lf 990883183660941320) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 3244301) (lf 134148203872298) (lf 3244301) (lf 3244301))) (node (node (lf 46730922074117) (lf 900815587817930776) (lf 46730922074117) (lf 46730922074117)) (node (lf 614467) (lf 8043708267617806041160) (lf 614467) (lf 614467)) (node (lf 1892455) (lf 81366679191564) (lf 1892455) (lf 1892455)) (node (lf 3293511) (lf 972885277557784644) (lf 3293511) (lf 3293511))) (node (node (lf 990879889489084564) (lf 1135026961187029016) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 13490503876) (lf 14966161420) (lf 13490503876) (lf 13490503876)) (node (lf 7852679219) (lf 990910671452045324) (lf 7852679219) (lf 7852679219)) (lf 3473789)) (node (node (lf 1333122668064718856) (lf 8855247898978539700270) (lf 1333122668064718856) (lf 1333122668064718856)) (node (lf 1089990970954113218) (lf 1004421477447696454) (lf 1089990970954113218) (lf 1089990970954113218)) (node (lf 16846119099) (lf 9002956945263654748180) (lf 16846119099) (lf 16846119099)) (lf 1135014321366990912)))) (node (node (node (node (lf 286739) (lf 837748699420622864) (lf 286739) (lf 286739)) (node (lf 16174817425) (lf 1080959575597416494) (lf 16174817425) (lf 16174817425)) (node (lf 64327672045637) (lf 122609640210514) (lf 64327672045637) (lf 64327672045637)) (node (lf 1056879) (lf 7969822193439333613606) (lf 1056879) (lf 1056879))) (node (node (lf 3154239499) (lf 8043645186436697161744) (lf 3154239499) (lf 3154239499)) (node (lf 106115288719541) (lf 8855419040162426601526) (lf 106115288719541) (lf 106115288719541)) (node (lf 138553297944780) (lf 891813885987192840) (lf 138553297944780) (lf 138553297944780)) (node (lf 3359007) (lf 97863783284786) (lf 3359007) (lf 3359007))) (node (node (lf 5838659603) (lf 112162400288792) (lf 5838659603) (lf 5838659603)) (node (lf 56630687948871) (lf 1135026966556016730) (lf 56630687948871) (lf 56630687948871)) (node (lf 7315742795) (lf 5369053196) (lf 7315742795) (lf 7315742795)) (node (lf 3391835) (lf 909835983628353606) (lf 3391835) (lf 3391835))) (node (node (lf 1826971) (lf 7084369465202851627036) (lf 1826971) (lf 1826971)) (node (lf 8634004080183119200394) (lf 122606687223846) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 112434676543674628493180980) (lf 81369229508628) (lf 112434676543674628493180980) (lf 112434676543674628493180980)) (lf 95662008287256))) (node (node (node (lf 1409392645) (lf 918820095554453520) (lf 1409392645) (lf 1409392645)) (node (lf 1089973376486105234) (lf 7600923348458071916596) (lf 1089973376486105234) (lf 1089973376486105234)) (node (lf 9076798002144061571270) (lf 101158827950088) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 2023615) (lf 1098969576328986662) (lf 2023615) (lf 2023615))) (node (node (lf 44531361882121) (lf 7896134284241535614992) (lf 44531361882121) (lf 44531361882121)) (node (lf 4362559517) (lf 918844288031850560) (lf 4362559517) (lf 4362559517)) (node (lf 876645) (lf 1098986069003108360) (lf 876645) (lf 876645)) (node (lf 3162419) (lf 9002893914660080746552) (lf 3162419) (lf 3162419))) (node (node (lf 84628054252200188107210772) (lf 105558753935384) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 8486466157489704943750) (lf 14966128703) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 7584211051) (lf 101160438923276) (lf 7584211051) (lf 7584211051)) (node (lf 3260771) (lf 990907372917112912) (lf 3260771) (lf 3260771))) (node (node (lf 10805813393) (lf 7896071240443822080028) (lf 10805813393) (lf 10805813393)) (node (lf 131405532717255) (lf 134155384815658) (lf 131405532717255) (lf 131405532717255)) (node (lf 16577880247) (lf 828743700665794580) (lf 16577880247) (lf 16577880247)) (lf 1080971123422527516))) (node (node (node (lf 891803995751956615) (lf 8043564121643404345360) (lf 891803995751956615) (lf 891803995751956615)) (node (lf 12416622741) (lf 8855364995867386429492) (lf 12416622741) (lf 12416622741)) (node (lf 14564384969) (lf 81369229328392) (lf 14564384969) (lf 14564384969)) (node (lf 3162371) (lf 972885277557686314) (lf 3162371) (lf 3162371))) (node (node (lf 12013707411) (lf 900805692213133336) (lf 12013707411) (lf 12013707411)) (node (lf 1581247) (lf 1080969471202066496) (lf 1581247) (lf 1581247)) (node (lf 1990851) (lf 990907372917112840) (lf 1990851) (lf 1990851)) (node (lf 3473729) (lf 990893080071340088) (lf 3473729) (lf 3473729))) (node (node (lf 14698373275) (lf 138552156323864) (lf 14698373275) (lf 14698373275)) (node (lf 48933166948361) (lf 122605478772748) (lf 48933166948361) (lf 48933166948361)) (node (lf 1974385) (lf 111056043720716) (lf 1974385) (lf 1974385)) (node (lf 3178869) (lf 9003002015344788996178) (lf 3178869) (lf 3178869))) (node (node (lf 100067236438150) (lf 927827290783072284) (lf 100067236438150) (lf 100067236438150)) (node (lf 1728595) (lf 1004413780731969604) (lf 1728595) (lf 1728595)) (node (lf 2056315) (lf 7969903248337021779988) (lf 2056315) (lf 2056315)) (lf 1080971125167358006))) (node (node (node (lf 5033517067) (lf 7379517363785671557136) (lf 5033517067) (lf 5033517067)) (node (lf 7010591510958326464662) (lf 864791189650931766) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1810525) (lf 101158828195848) (lf 1810525) (lf 1810525)) (node (lf 3375377) (lf 1098999263142838314) (lf 3375377) (lf 3375377))) (node (node (lf 83418980732527781374738436) (lf 963865983540641816) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 1663171) (lf 981894675970031688) (lf 1663171) (lf 1663171)) (node (lf 7047274535) (lf 81369229328396) (lf 7047274535) (lf 7047274535)) (node (lf 3162443) (lf 1098986069003206724) (lf 3162443) (lf 3162443))) (node (node (lf 270363) (lf 7084333436405832597532) (lf 270363) (lf 270363)) (node (lf 1663051) (lf 1004400583371014164) (lf 1663051) (lf 1663051)) (node (lf 16577896691) (lf 120953527566348) (lf 16577896691) (lf 16577896691)) (lf 3441023)) (node (node (lf 10994736881380117200906) (lf 9297978763947629002798) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 8929206034056095482002) (lf 1099000917913403462) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 8389615725) (lf 9002983966861419020308) (lf 8389615725) (lf 8389615725)) (lf 1080973874818842696)))) (node (node (node (node (lf 1204357) (lf 927820693310210064) (lf 1204357) (lf 1204357)) (node (lf 92487031319406406334308386) (lf 918834391621746740) (lf 92487031319406406334308386) (lf 92487031319406406334308386)) (node (lf 102762974726248130400632852) (lf 122610042863704) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 14093889000144529899582) (lf 7748515307749944885286) (lf 14093889000144529899582) (lf 14093889000144529899582))) (node (node (lf 9731956875) (lf 7600959357463881646096) (lf 9731956875) (lf 9731956875)) (node (lf 105565532897460) (lf 7600923351756606799930) (lf 105565532897460) (lf 105565532897460)) (node (lf 138553297830044) (lf 990893079265738760) (lf 138553297830044) (lf 138553297830044)) (node (lf 3522847) (lf 972875383295377458) (lf 3522847) (lf 3522847))) (node (node (lf 12282159239) (lf 1135007169977434136) (lf 12282159239) (lf 12282159239)) (node (lf 98531217785703672605851654) (lf 1080977167783460942) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 16040943819) (lf 7248101388) (lf 16040943819) (lf 16040943819)) (node (lf 3244381) (lf 990900776921169990) (lf 3244381) (lf 3244381))) (node (node (lf 1826959) (lf 9297978754052024352796) (lf 1826959) (lf 1826959)) (node (lf 120960038027460) (lf 122606687420454) (lf 120960038027460) (lf 120960038027460)) (node (lf 16980549861) (lf 6789203541226405904404) (lf 16980549861) (lf 16980549861)) (lf 113262784528408))) (node (node (node (lf 13221666949) (lf 8043483056850111528976) (lf 13221666949) (lf 13221666949)) (node (lf 3557187605) (lf 8855301945472603127860) (lf 3557187605) (lf 3557187605)) (node (lf 9076798001593970114710) (lf 5368807432) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 2105473) (lf 1098976173398310954) (lf 2105473) (lf 2105473))) (node (node (lf 10035389081661512712200) (lf 963849490866536464) (lf 10035389081661512712200) (lf 10035389081661512712200)) (node (lf 8389091357) (lf 8855337980866691924032) (lf 8389091357) (lf 8389091357)) (node (lf 942187) (lf 108858899480584) (lf 942187) (lf 942187)) (node (lf 3359031) (lf 945857082321141816) (lf 3359031) (lf 3359031))) (node (node (lf 3959660571) (lf 1135012667535654936) (lf 3959660571) (lf 3959660571)) (node (lf 57729259987013) (lf 122607492284424) (lf 57729259987013) (lf 57729259987013)) (node (lf 7449960527) (lf 101162317971468) (lf 7449960527) (lf 7449960527)) (node (lf 3178861) (lf 118754235842640) (lf 3178861) (lf 3178861))) (node (node (lf 319523) (lf 918844285615931420) (lf 319523) (lf 319523)) (node (lf 1071978770998050958) (lf 1004418177570586674) (lf 1071978770998050958) (lf 1071978770998050958)) (node (lf 16577896665) (lf 828743702544842772) (lf 16577896665) (lf 16577896665)) (lf 900827139535339566))) (node (node (node (lf 1140924421) (lf 6862999522521609830416) (lf 1140924421) (lf 1140924421)) (node (lf 1098979476296319124) (lf 1080962874132299828) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 12765696388745191374922) (lf 81370839941128) (lf 12765696388745191374922) (lf 12765696388745191374922)) (node (lf 3227907) (lf 1098986069003108394) (lf 3227907) (lf 3227907))) (node (node (lf 12013756563) (lf 963856087935844376) (lf 12013756563) (lf 12013756563)) (node (lf 1581121) (lf 8855419045659984740416) (lf 1581121) (lf 1581121)) (node (lf 7852597349) (lf 118754504278024) (lf 7852597349) (lf 7852597349)) (node (lf 3178821) (lf 1098979471933636664) (lf 3178821) (lf 3178821))) (node (node (lf 51129237020685) (lf 1080977167783411736) (lf 51129237020685) (lf 51129237020685)) (node (lf 57729796874249) (lf 122608700391436) (lf 57729796874249) (lf 57729796874249)) (node (lf 13577312605488510992464) (lf 115454224498700) (lf 13577312605488510992464) (lf 13577312605488510992464)) (node (lf 3309941) (lf 118754504409176) (lf 3309941) (lf 3309941))) (node (node (lf 1035927981531652230) (lf 981870486714220572) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 63228026200147) (lf 1004423676336767044) (lf 63228026200147) (lf 63228026200147)) (node (lf 8255135803) (lf 990873288056635412) (lf 8255135803) (lf 8255135803)) (lf 112163071483968))) (node (node (node (lf 15944059559941) (lf 9297978747454954586128) (lf 15944059559941) (lf 15944059559941)) (node (lf 9076653868811560468630) (lf 900819986669961270) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 68725718605909) (lf 6979665928) (lf 68725718605909) (lf 68725718605909)) (node (lf 3522833) (lf 9002839868166017318962) (lf 3522833) (lf 3522833))) (node (node (lf 83418980840616371656237060) (lf 837768490630152216) (lf 83418980840616371656237060) (lf 83418980840616371656237060)) (node (lf 11953868501719538221060) (lf 9298239987019668127816) (lf 11953868501719538221060) (lf 11953868501719538221060)) (node (lf 16577781927) (lf 81371108376588) (lf 16577781927) (lf 16577781927)) (node (lf 3293515) (lf 945863681135755332) (lf 3293515) (lf 3293515))) (node (node (lf 221199) (lf 9297942725255005323292) (lf 221199) (lf 221199)) (node (lf 12175256455500754599946) (lf 122605479264276) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 16577880275) (lf 134148204101644) (lf 16577880275) (lf 16577880275)) (lf 107212047581200)) (node (node (lf 11142328850567594819598) (lf 864786791604420654) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 48933972369429) (lf 1004423676739420234) (lf 48933972369429) (lf 48933972369429)) (node (lf 8389566557) (lf 81371109064724) (lf 8389566557) (lf 8389566557)) (lf 1080977173353726030))))) (node (node (node (node (node (lf 90117) (lf 138551552344148) (lf 90117) (lf 90117)) (node (lf 1433745) (lf 8855337970971087274030) (lf 1433745) (lf 1433745)) (node (lf 46734814781461) (lf 122610042732624) (lf 46734814781461) (lf 46734814781461)) (node (lf 140754468946164) (lf 91264834158630) (lf 140754468946164) (lf 140754468946164))) (node (node (lf 1206980094170578948) (lf 8855274904083629555728) (lf 1206980094170578948) (lf 1206980094170578948)) (node (lf 4362543159) (lf 927841584434233398) (lf 4362543159) (lf 4362543159)) (node (lf 8389369885) (lf 909824986230177800) (lf 8389369885) (lf 8389369885)) (node (lf 3293461) (lf 9002893911361545863218) (lf 3293461) (lf 3293461))) (node (node (lf 98966516703378) (lf 98961684070424) (lf 98966516703378) (lf 98966516703378)) (node (lf 112713432342661) (lf 117661435084884) (lf 112713432342661) (lf 112713432342661)) (node (lf 7047274569) (lf 972868784883023884) (lf 7047274569) (lf 7047274569)) (node (lf 3162451) (lf 9002983993249698086980) (lf 3162451) (lf 3162451))) (node (node (lf 1319063) (lf 918833290499489820) (lf 1319063) (lf 1319063)) (node (lf 113813212455051) (lf 1099000914557960212) (lf 113813212455051) (lf 113813212455051)) (node (lf 9224480056519836713138) (lf 7969741118750436147220) (lf 9224480056519836713138) (lf 9224480056519836713138)) (lf 864770297587589136))) (node (node (node (lf 1204363) (lf 1134986279256260624) (lf 1204363) (lf 1204363)) (node (lf 102816485367955) (lf 918836590645035060) (lf 102816485367955) (lf 102816485367955)) (node (lf 12618104419557713788998) (lf 14966161512) (lf 12618104419557713788998) (lf 12618104419557713788998)) (node (lf 2105535) (lf 91266713518118) (lf 2105535) (lf 2105535))) (node (node (lf 11745222791) (lf 927853683088670736) (lf 11745222791) (lf 11745222791)) (node (lf 3959775259) (lf 8855337977568157040698) (lf 3959775259) (lf 3959775259)) (node (lf 8657805393) (lf 909834881834975240) (lf 8657805393) (lf 8657805393)) (node (lf 3162411) (lf 1098976173398786098) (lf 3162411) (lf 3162411))) (node (node (lf 48929945346069) (lf 963872580610506776) (lf 48929945346069) (lf 48929945346069)) (node (lf 127008023060679) (lf 1080983764853276756) (lf 127008023060679) (lf 127008023060679)) (node (lf 13429788193594314408036) (lf 97861903990796) (lf 13429788193594314408036) (lf 13429788193594314408036)) (node (lf 3473761) (lf 990902974870585418) (lf 3473761) (lf 3473761))) (node (node (lf 270365) (lf 7896044218846057807900) (lf 270365) (lf 270365)) (node (lf 1695823) (lf 122608834625578) (lf 1695823) (lf 1695823)) (node (lf 7986798647) (lf 7748434233061047418900) (lf 7986798647) (lf 7986798647)) (lf 878300893853155356))) (node (node (node (lf 4764852231) (lf 6862972500923845558288) (lf 4764852231) (lf 4764852231)) (node (lf 7852171285) (lf 9298059832039456702516) (lf 7852171285) (lf 7852171285)) (node (lf 5973401673) (lf 7247855624) (lf 5973401673) (lf 5973401673)) (node (lf 8657969217) (lf 101162049536042) (lf 8657969217) (lf 8657969217))) (node (node (lf 3422724115) (lf 8855419019271705673744) (lf 3422724115) (lf 3422724115)) (node (lf 1423172670513905692) (lf 1080976073640771648) (lf 1423172670513905692) (lf 1423172670513905692)) (node (lf 1990885) (lf 115454224498696) (lf 1990885) (lf 1990885)) (node (lf 3244349) (lf 1098979471933440056) (lf 3244349) (lf 3244349))) (node (node (lf 10537361547) (lf 1080973869248479256) (lf 10537361547) (lf 10537361547)) (node (lf 57730333745223) (lf 14965932040) (lf 57730333745223) (lf 57730333745223)) (node (lf 16175194287) (lf 990899676335603724) (lf 16175194287) (lf 16175194287)) (node (lf 3342701) (lf 7248609360) (lf 3342701) (lf 3342701))) (node (node (lf 15302295684) (lf 9298059818845317169180) (lf 15302295684) (lf 15302295684)) (node (lf 7583965263) (lf 1004410481391730744) (lf 7583965263) (lf 7583965263)) (node (lf 16443449529) (lf 7969876226739257507860) (lf 16443449529) (lf 16443449529)) (lf 963877534721294388))) (node (node (node (lf 4899151881) (lf 810727103401459728) (lf 4899151881) (lf 4899151881)) (node (lf 93696104730989123407757334) (lf 9298239976024551850036) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 121510733373595) (lf 891803990382395400) (lf 121510733373595) (lf 121510733373595)) (node (lf 3326211) (lf 120952453726250) (lf 3326211) (lf 3326211))) (node (node (lf 29139004497941) (lf 819750793317302296) (lf 29139004497941) (lf 29139004497941)) (node (lf 1597507) (lf 1080976074177642568) (lf 1597507) (lf 1597507)) (node (lf 16443547845) (lf 7248609288) (lf 16443547845) (lf 16443547845)) (node (lf 3342661) (lf 891820485607211076) (lf 3342661) (lf 3342661))) (node (node (lf 121506840682645) (lf 138546787287064) (lf 121506840682645) (lf 121506840682645)) (node (lf 119310502125765) (lf 122610042732556) (lf 119310502125765) (lf 119310502125765)) (node (lf 1990771) (lf 134148203872268) (lf 1990771) (lf 1990771)) (node (lf 3219847) (lf 1098999263142969436) (lf 3219847) (lf 3219847))) (node (node (lf 162731479318536) (lf 9298239962830412316700) (lf 162731479318536) (lf 162731479318536)) (node (lf 102158438020456222141603906) (lf 1004413780866187334) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 16846315707) (lf 8117513229723985657876) (lf 16846315707) (lf 16846315707)) (lf 981890277923381312)))) (node (node (node (node (lf 90119) (lf 783705503086870544) (lf 90119) (lf 90119)) (node (lf 1581201) (lf 927837186387722286) (lf 1581201) (lf 1581201)) (node (lf 64327403610181) (lf 134155384815696) (lf 64327403610181) (lf 64327403610181)) (node (lf 140754468896988) (lf 801732000385220646) (lf 140754468896988) (lf 140754468896988))) (node (node (lf 1140973575) (lf 7600923328666862616592) (lf 1140973575) (lf 1140973575)) (node (lf 35737953542169) (lf 1080963973643927606) (lf 35737953542169) (lf 35737953542169)) (node (lf 121510733389981) (lf 97863783038984) (lf 121510733389981) (lf 121510733389981)) (node (lf 3473689) (lf 909824988512075826) (lf 3473689) (lf 3473689))) (node (node (lf 1237015) (lf 837769590141796376) (lf 1237015) (lf 1237015)) (node (lf 1026932878448541828) (lf 981902380201885782) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 13282160193960349040712) (lf 107756703268876) (lf 13282160193960349040712) (lf 13282160193960349040712)) (node (lf 3424599) (lf 107759388131396) (lf 3424599) (lf 3424599))) (node (node (lf 1269911) (lf 8855247889082935050268) (lf 1269911) (lf 1269911)) (node (lf 129207314768011) (lf 1004410480183771174) (lf 129207314768011) (lf 129207314768011)) (node (lf 13724936101522781798452) (lf 801722100888190996) (lf 13724936101522781798452) (lf 13724936101522781798452)) (lf 1080971122617221136))) (node (node (node (lf 872488965) (lf 6862891436130552741904) (lf 872488965) (lf 872488965)) (node (lf 837769598330101906) (lf 9297996781644673400884) (lf 837769598330101906) (lf 837769598330101906)) (node (lf 119311441748167) (lf 81365202731016) (lf 119311441748167) (lf 119311441748167)) (node (lf 2056383) (lf 9002983976757023670310) (lf 2056383) (lf 2056383))) (node (node (lf 1187857) (lf 1080976070419546128) (lf 1187857) (lf 1187857)) (node (lf 1126004372998078618) (lf 1135009369000935482) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 1585337443753263136) (lf 990899676335603720) (lf 1585337443753263136) (lf 1585337443753263136)) (node (lf 3326251) (lf 8117450199120411656248) (lf 3326251) (lf 3326251))) (node (node (lf 48932092846089) (lf 900825483422728216) (lf 48932092846089) (lf 48932092846089)) (node (lf 7896134315035445444742) (lf 9298239996915272777818) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 1639378441399517284) (lf 97863783038988) (lf 1639378441399517284) (lf 1639378441399517284)) (node (lf 3162467) (lf 972888577434910794) (lf 3162467) (lf 3162467))) (node (node (lf 4362346513) (lf 918839887569354780) (lf 4362346513) (lf 4362346513)) (node (lf 12322920481182758551622) (lf 122610311200810) (lf 12322920481182758551622) (lf 12322920481182758551622)) (node (lf 2023639) (lf 801722104780570644) (lf 2023639) (lf 2023639)) (lf 107212853379100))) (node (node (node (lf 11208417415) (lf 7600842263873569800208) (lf 11208417415) (lf 11208417415)) (node (lf 12148170901) (lf 1080976072835465268) (lf 12148170901) (lf 12148170901)) (node (lf 5973385241) (lf 801722100888010760) (lf 5973385241) (lf 5973385241)) (node (lf 17249050817) (lf 909834881834975274) (lf 17249050817) (lf 17249050817))) (node (node (lf 5570453523) (lf 819740897712504856) (lf 5570453523) (lf 5570453523)) (node (lf 516155) (lf 9298086860234290741312) (lf 516155) (lf 516155)) (node (lf 1892547) (lf 7248412680) (lf 1892547) (lf 1892547)) (node (lf 3350935) (lf 8117540271112959230008) (lf 3350935) (lf 3350935))) (node (node (lf 14698111123) (lf 117661435084824) (lf 14698111123) (lf 14698111123)) (node (lf 57729796874309) (lf 14966128648) (lf 57729796874309) (lf 57729796874309)) (node (lf 16040911023) (lf 990900775847247884) (lf 16040911023) (lf 16040911023)) (node (lf 3482023) (lf 972892975481421906) (lf 3482023) (lf 3482023))) (node (node (lf 6912663591) (lf 981896879422521372) (lf 6912663591) (lf 6912663591)) (node (lf 5436416017) (lf 1004423675531460664) (lf 5436416017) (lf 5436416017)) (node (lf 135256306548920) (lf 9002893894868871446548) (lf 135256306548920) (lf 135256306548920)) (lf 900827140072210486))) (node (node (node (lf 1812045835) (lf 9297969740255699828752) (lf 1812045835) (lf 1812045835)) (node (lf 101717107859607) (lf 7379562420672666271798) (lf 101717107859607) (lf 101717107859607)) (node (lf 9224371956933029675162) (lf 91266444738568) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 3260685) (lf 118754235842602) (lf 3260685) (lf 3260685))) (node (node (lf 46732801155093) (lf 112161863352344) (lf 46732801155093) (lf 46732801155093)) (node (lf 680003) (lf 8855365006862502707272) (lf 680003) (lf 680003)) (node (lf 7449944167) (lf 801722100888010764) (lf 7449944167) (lf 7449944167)) (node (lf 3342663) (lf 990899676335702084) (lf 3342663) (lf 3342663))) (node (node (lf 120957017759898) (lf 1135039055815114776) (lf 120957017759898) (lf 120957017759898)) (node (lf 118760746303684) (lf 134155384815628) (lf 118760746303684) (lf 118760746303684)) (node (lf 7986896979) (lf 118754235842572) (lf 7986896979) (lf 7986896979)) (lf 3506557)) (node (node (lf 162734700691464) (lf 918834391219093550) (lf 162734700691464) (lf 162734700691464)) (node (lf 981902380672499858) (lf 1004423676470984774) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 9298289549712696230074) (lf 8117540251321749930004) (lf 9298289549712696230074) (lf 9298289549712696230074)) (lf 927851487487967304)))) (node (node (node (node (lf 77978150488493595035746308) (lf 864770297587499024) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 131954281660560) (lf 1135002771931168814) (lf 131954281660560) (lf 131954281660560)) (node (lf 51132995510293) (lf 122609640243282) (lf 51132995510293) (lf 51132995510293)) (node (lf 1007735) (lf 8117396146029278461990) (lf 1007735) (lf 1007735))) (node (node (lf 5301723147) (lf 8855301925681393827856) (lf 5301723147) (lf 5301723147)) (node (lf 12416639157) (lf 9298239977124063477814) (lf 12416639157) (lf 12416639157)) (node (lf 121510666272924) (lf 909828284765110280) (lf 121510666272924) (lf 121510666272924)) (node (lf 3408159) (lf 1098976173398556722) (lf 3408159) (lf 3408159))) (node (node (lf 5838921751) (lf 927841584031383576) (lf 5838921751) (lf 5838921751)) (node (lf 47834057990151) (lf 1135039061183922288) (lf 47834057990151) (lf 47834057990151)) (node (lf 7315742763) (lf 118753161723916) (lf 7315742763) (lf 7315742763)) (node (lf 3440987) (lf 108858631127110) (lf 3440987) (lf 3440987))) (node (node (lf 1237135) (lf 7600878299267658596380) (lf 1237135) (lf 1237135)) (node (lf 8634058123378647646346) (lf 1004418176765280294) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 13724936101521842143284) (lf 81370840121364) (lf 13724936101521842143284) (lf 13724936101521842143284)) (lf 105557411520536))) (node (node (node (lf 4630618117) (lf 7600761199080276983824) (lf 4630618117) (lf 4630618117)) (node (lf 1089973376620322962) (lf 864790090139303988) (lf 1089973376620322962) (lf 1089973376620322962)) (node (lf 8191327264458147414166) (lf 107756703023112) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 1958111) (lf 1098969576329019430) (lf 1958111) (lf 1958111))) (node (node (lf 10035389073414974177288) (lf 8043708236831480463376) (lf 10035389073414974177288) (lf 10035389073414974177288)) (node (lf 8389140539) (lf 7600959383852160712768) (lf 8389140539) (lf 8389140539)) (node (lf 942181) (lf 108857020432392) (lf 942181) (lf 942181)) (node (lf 3227955) (lf 7969885253729721565240) (lf 3227955) (lf 3227955))) (node (node (lf 84628054252196339615170568) (lf 963875879145439256) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (node (lf 1646665) (lf 14965374984) (lf 1646665) (lf 1646665)) (node (lf 7584211047) (lf 972878680487821324) (lf 7584211047) (lf 7584211047)) (node (lf 3309923) (lf 115455700910160) (lf 3309923) (lf 3309923))) (node (node (lf 12953329821) (lf 8043645193033766928412) (lf 12953329821) (lf 12953329821)) (node (lf 113813078204559) (lf 1004410480989077554) (lf 113813078204559) (lf 113813078204559)) (node (lf 16577781975) (lf 7748461254658811691028) (lf 16577781975) (lf 16577781975)) (lf 1135014318951071772))) (node (node (node (lf 13745036271623) (lf 8855220860888101011472) (lf 13745036271623) (lf 13745036271623)) (node (lf 16443187381) (lf 9298086853637220974644) (lf 16443187381) (lf 16443187381)) (node (lf 14564376776) (lf 945837291111350280) (lf 14564376776) (lf 14564376776)) (node (lf 3187075) (lf 990899676335603754) (lf 3187075) (lf 3187075))) (node (node (lf 14161191059) (lf 112160655245336) (lf 14161191059) (lf 14161191059)) (node (lf 1564859) (lf 1135012667535818816) (lf 1564859) (lf 1564859)) (node (lf 1089999768121016514) (lf 115455969345544) (lf 1089999768121016514) (lf 1089999768121016514)) (node (lf 3506497) (lf 990893080339775544) (lf 3506497) (lf 3506497))) (node (node (lf 1286173) (lf 113255335444504) (lf 1286173) (lf 1286173)) (node (lf 57729259970569) (lf 122606686879756) (lf 57729259970569) (lf 57729259970569)) (node (lf 62129856946281) (lf 111057654333452) (lf 62129856946281) (lf 62129856946281)) (node (lf 3195253) (lf 1098993765584797778) (lf 3195253) (lf 3195253))) (node (node (lf 126456052433063) (lf 8855364982673246896156) (lf 126456052433063) (lf 126456052433063)) (node (lf 50033618231379) (lf 122608700489796) (lf 50033618231379) (lf 50033618231379)) (node (lf 8389615707) (lf 909808495569223700) (lf 8389615707) (lf 8389615707)) (lf 1135014320695902262))) (node (node (node (lf 13624270987) (lf 918834389205827600) (lf 13624270987) (lf 13624270987)) (node (lf 9076653869361651925158) (lf 8855301946572114755638) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 6241869909) (lf 107756703268872) (lf 6241869909) (lf 6241869909)) (node (lf 3440913) (lf 134148204068906) (lf 3440913) (lf 3440913))) (node (node (lf 83418980840616371656237074) (lf 1080959575597105176) (lf 83418980840616371656237074) (lf 83418980840616371656237074)) (node (lf 1728707) (lf 1080973869248577608) (lf 1728707) (lf 1728707)) (node (lf 16040911047) (lf 945837291111350284) (lf 16040911047) (lf 16040911047)) (node (lf 3195211) (lf 7969939303522319876164) (lf 3195211) (lf 3195211))) (node (node (lf 270359) (lf 918829991964557340) (lf 270359) (lf 270359)) (node (lf 58829979639883) (lf 1004410478975811604) (lf 58829979639883) (lf 58829979639883)) (node (lf 16846332147) (lf 1098999263142838284) (lf 16846332147) (lf 16846332147)) (lf 3506559)) (node (node (lf 1433647) (lf 837765193840148526) (lf 1433647) (lf 1433647)) (node (lf 51133264076883) (lf 122609103142986) (lf 51133264076883) (lf 51133264076883)) (node (lf 70926889558109) (lf 990873288862040084) (lf 70926889558109) (lf 70926889558109)) (lf 13690896419)))) (node (node (node (node (lf 1597573) (lf 79170474541072) (lf 1597573) (lf 1597573)) (node (lf 92487031301390908245950482) (lf 819754093865517108) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 102762974726248130400518164) (lf 122610042896472) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 2105595) (lf 7969876236634862157862) (lf 2105595) (lf 2105595))) (node (node (lf 9731956871) (lf 900799095949033488) (lf 9731956871) (lf 9731956871)) (node (lf 1531963) (lf 864793388674187322) (lf 1531963) (lf 1531963)) (node (lf 1827035) (lf 101162049536008) (lf 1827035) (lf 1827035)) (node (lf 3375401) (lf 990889781536456754) (lf 3375401) (lf 3375401))) (node (node (lf 14429642887) (lf 864793387331960856) (lf 14429642887) (lf 14429642887)) (node (lf 98531217821732469624815622) (lf 9298239990318203011150) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 16846250187) (lf 134148203560972) (lf 16846250187) (lf 16846250187)) (node (lf 3318163) (lf 108858899759174) (lf 3318163) (lf 3318163))) (node (node (lf 8191210140627507527822) (lf 7084387479601361141788) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 13758972100) (lf 122606687453222) (lf 13758972100) (lf 13758972100)) (node (lf 16980549813) (lf 7231925398996240449556) (lf 16980549813) (lf 16980549813)) (lf 13086916632))) (node (node (node (lf 1613957) (lf 8855139796094808195088) (lf 1613957) (lf 1613957)) (node (lf 7852171315) (lf 9298023803242437673012) (lf 7852171315) (lf 7852171315)) (node (lf 1777753) (lf 115454223941640) (lf 1777753) (lf 1777753)) (node (lf 8658067569) (lf 882806686598234154) (lf 8658067569) (lf 8658067569))) (node (node (lf 10738606222) (lf 981863889644453904) (lf 10738606222) (lf 10738606222)) (node (lf 4362510365) (lf 9298059838636526469184) (lf 4362510365) (lf 4362510365)) (node (lf 942115) (lf 111056043720712) (lf 942115) (lf 942115)) (node (lf 3424567) (lf 972878680488017976) (lf 3424567) (lf 3424567))) (node (node (lf 6107144219) (lf 112163608395800) (lf 6107144219) (lf 6107144219)) (node (lf 40136939708425) (lf 122607894986760) (lf 40136939708425) (lf 40136939708425)) (node (lf 7449731119) (lf 891820483057057804) (lf 7449731119) (lf 7449731119)) (node (lf 3195245) (lf 118754504278096) (lf 3195245) (lf 3195245))) (node (node (lf 352291) (lf 7600959364060951412764) (lf 352291) (lf 352291)) (node (lf 1071978770998018190) (lf 122607492726834) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 16577896633) (lf 9002839851673342902292) (lf 16577896633) (lf 16577896633)) (lf 1080971124630487086))) (node (node (node (lf 1677795333) (lf 7084360451406527102992) (lf 1677795333) (lf 1677795333)) (node (lf 1499191) (lf 1135006070466052148) (lf 1499191) (lf 1499191)) (node (lf 12765696388745191374874) (lf 81371108376584) (lf 12765696388745191374874) (lf 12765696388745191374874)) (node (lf 3260675) (lf 972888576092618794) (lf 3260675) (lf 3260675))) (node (node (lf 14161240211) (lf 981870486713761816) (lf 14161240211) (lf 14161240211)) (node (lf 11806492703664705568800) (lf 9298140903429819285568) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 7047258181) (lf 1098997064119549960) (lf 7047258181) (lf 7047258181)) (node (lf 3195205) (lf 1098979471933669432) (lf 3195205) (lf 3195205))) (node (node (lf 6241361941) (lf 1135020364117164056) (lf 6241361941) (lf 6241361941)) (node (lf 57730333745161) (lf 122608834625548) (lf 57730333745161) (lf 57730333745161)) (node (lf 13577380161132323242064) (lf 118753162035212) (lf 13577380161132323242064) (lf 13577380161132323242064)) (node (lf 3342709) (lf 1098997064119681112) (lf 3342709) (lf 3342709))) (node (node (lf 3825524745) (lf 1080949679992766492) (lf 3825524745) (lf 3825524745)) (node (lf 50033483997203) (lf 122608700686404) (lf 50033483997203) (lf 50033483997203)) (node (lf 16980599027) (lf 81370840432660) (lf 16980599027) (lf 16980599027)) (lf 112163273834560))) (node (node (node (lf 9887580933094851559428) (lf 7084387473004291375120) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 1515577) (lf 8855337975369133785142) (lf 1515577) (lf 1515577)) (node (lf 51133398294557) (lf 7248101384) (lf 51133398294557) (lf 51133398294557)) (node (lf 3178773) (lf 882803388868755506) (lf 3178773) (lf 3178773))) (node (node (lf 99516339626131) (lf 864790088797028376) (lf 99516339626131) (lf 99516339626131)) (node (lf 11953940559313576148996) (lf 113263388557390) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 15503777959) (lf 1098959680723648524) (lf 15503777959) (lf 15503777959)) (node (lf 3359055) (lf 9002956971651933814852) (lf 3359055) (lf 3359055))) (node (node (lf 188431) (lf 6715425576528734748700) (lf 188431) (lf 188431)) (node (lf 12175328513094792527882) (lf 1004418175557320724) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 16577880243) (lf 6567788569145960087572) (lf 16577880243) (lf 16577880243)) (lf 878287698908119056)) (node (node (lf 11745419407) (lf 8855301942174068244526) (lf 11745419407) (lf 11745419407)) (node (lf 51132995625029) (lf 122609103339594) (lf 51132995625029) (lf 51132995625029)) (node (lf 8389501021) (lf 1098959680724336660) (lf 8389501021) (lf 8389501021)) (lf 117660831105108))))) (node (node (node (node (node (lf 155653) (lf 1080981571400237142) (lf 155653) (lf 155653)) (node (lf 1974447) (lf 112161863663662) (lf 1974447) (lf 1974447)) (node (lf 64327135158293) (lf 122610311200848) (lf 64327135158293) (lf 64327135158293)) (node (lf 1153060609606975708) (lf 91266713206822) (lf 1153060609606975708) (lf 1153060609606975708))) (node (node (lf 1206980094371930116) (lf 9297996761853464100880) (lf 1206980094371930116) (lf 1206980094371930116)) (node (lf 35737953558553) (lf 8855364996966898057270) (lf 35737953558553) (lf 35737953558553)) (node (lf 68725718556701) (lf 97861903990792) (lf 68725718556701) (lf 68725718556701)) (node (lf 3326229) (lf 891810590002561074) (lf 3326229) (lf 3326229))) (node (node (lf 98966046916740) (lf 963869282075574296) (lf 98966046916740) (lf 98966046916740)) (node (lf 1026932878649893058) (lf 119860458373204) (lf 1026932878649893058) (lf 1026932878649893058)) (node (lf 7584161893) (lf 91266444738572) (lf 7584161893) (lf 7584161893)) (node (lf 3391829) (lf 990899677141106756) (lf 3391829) (lf 3391829))) (node (node (lf 1319055) (lf 810733700471226396) (lf 1319055) (lf 1319055)) (node (lf 129207314784459) (lf 122606686912550) (lf 129207314784459) (lf 129207314784459)) (node (lf 2007157) (lf 8117315071340380995604) (lf 2007157) (lf 2007157)) (lf 864770297789153296))) (node (node (node (lf 1597587) (lf 6420169578360718196752) (lf 1597587) (lf 1597587)) (node (lf 133603213615283) (lf 837768492375031860) (lf 133603213615283) (lf 133603213615283)) (node (lf 12617969311018801217558) (lf 134155384815720) (lf 12617969311018801217558) (lf 12617969311018801217558)) (node (lf 2056439) (lf 1098969576328790054) (lf 2056439) (lf 2056439))) (node (node (lf 13892706439) (lf 112159850397712) (lf 13892706439) (lf 13892706439)) (node (lf 138001260109979) (lf 9298059835337991585850) (lf 138001260109979) (lf 138001260109979)) (node (lf 1585337443753328720) (lf 107757508788232) (lf 1585337443753328720) (lf 1585337443753328720)) (node (lf 3244331) (lf 882806687403638840) (lf 3244331) (lf 3244331))) (node (node (lf 18143619751945) (lf 981886979388424216) (lf 18143619751945) (lf 18143619751945)) (node (lf 127008023109831) (lf 1135026961187029076) (lf 127008023109831) (lf 127008023109831)) (node (lf 13429788193594314408036) (lf 972875381952888844) (lf 13429788193594314408036) (lf 13429788193594314408036)) (node (lf 3490145) (lf 111057654382666) (lf 3490145) (lf 3490145))) (node (node (lf 2214797329) (lf 8855274910680699322396) (lf 2214797329) (lf 2214797329)) (node (lf 44535523139655) (lf 122609103093802) (lf 44535523139655) (lf 44535523139655)) (node (lf 7986667575) (lf 7969795161945964691476) (lf 7986667575) (lf 7986667575)) (lf 878301993364799516))) (node (node (node (lf 4764917767) (lf 7084333429808762830864) (lf 4764917767) (lf 4764917767)) (node (lf 12416622771) (lf 927853685504589876) (lf 12416622771) (lf 12416622771)) (node (lf 5973401625) (lf 134148203315208) (lf 5973401625) (lf 5973401625)) (node (lf 1056833) (lf 101162317971498) (lf 1056833) (lf 1056833))) (node (node (lf 5570207763) (lf 9298239956233342550032) (lf 5570207763) (lf 5570207763)) (node (lf 1423205655862738972) (lf 1135019269169315904) (lf 1423205655862738972) (lf 1423205655862738972)) (node (lf 1876163) (lf 118753162035208) (lf 1876163) (lf 1876163)) (node (lf 3277117) (lf 7969939296925250109496) (lf 3277117) (lf 3277117))) (node (node (lf 12550643867) (lf 1135017065582231576) (lf 12550643867) (lf 12550643867)) (node (lf 48933166964745) (lf 122609640030216) (lf 48933166964745) (lf 48933166964745)) (node (lf 16040943823) (lf 107759119400972) (lf 16040943823) (lf 16040943823)) (node (lf 3285391) (lf 134148204068944) (lf 3285391) (lf 3285391))) (node (node (lf 1368103) (lf 927853683893977116) (lf 1368103) (lf 1368103)) (node (lf 5436465169) (lf 1004411580903374904) (lf 5436465169) (lf 5436465169)) (node (lf 17248755897) (lf 8117450179329202356244) (lf 17248755897) (lf 17248755897)) (lf 981891933230809140))) (node (node (node (lf 79791760533807327459983364) (lf 7896017190651223769104) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 101717107957927) (lf 7084387493895012302902) (lf 101717107957927) (lf 101717107957927)) (node (lf 138003542139035) (lf 91264834125832) (lf 138003542139035) (lf 138003542139035)) (node (lf 3211529) (lf 6979977258) (lf 3211529) (lf 3211529))) (node (node (lf 46731190542357) (lf 837765192095219736) (lf 46731190542357) (lf 46731190542357)) (node (lf 565315) (lf 1135019269706186824) (lf 565315) (lf 565315)) (node (lf 2007269) (lf 134148204068872) (lf 2007269) (lf 2007269)) (node (lf 3162439) (lf 909834884116725828) (lf 3162439) (lf 3162439))) (node (node (lf 87971467575444) (lf 1080981565829988376) (lf 87971467575444) (lf 87971467575444)) (node (lf 118760746303684) (lf 122610311200780) (lf 118760746303684) (lf 118760746303684)) (node (lf 7986913395) (lf 115455700910092) (lf 7986913395) (lf 7986913395)) (node (lf 3391869) (lf 134148204101736) (lf 3391869) (lf 3391869))) (node (node (lf 162734700691494) (lf 7084360467899201519662) (lf 162734700691494) (lf 162734700691494)) (node (lf 102158438002440724053245970) (lf 122608834707526) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 16846250203) (lf 945837292588253204) (lf 16846250203) (lf 16846250203)) (lf 981891934036115520)))) (node (node (node (node (lf 155659) (lf 810727101253746704) (lf 155659) (lf 155659)) (node (lf 1974465) (lf 963865983540953134) (lf 1974465) (lf 1974465)) (node (lf 48933972254741) (lf 1004421478253002834) (lf 48933972254741) (lf 48933972254741)) (node (lf 1056891) (lf 7231952430489609371686) (lf 1056891) (lf 1056891))) (node (node (lf 3154255887) (lf 864770298930003984) (lf 3154255887) (lf 3154255887)) (node (lf 3825639449) (lf 1135007169977679926) (lf 3825639449) (lf 3825639449)) (node (lf 139103053766813) (lf 1098976173398310920) (lf 139103053766813) (lf 139103053766813)) (node (lf 3490073) (lf 990889780731052082) (lf 3490073) (lf 3490073))) (node (node (lf 3691192343) (lf 864791188308672536) (lf 3691192343) (lf 3691192343)) (node (lf 1630279) (lf 1080981572004216918) (lf 1630279) (lf 1630279)) (node (lf 1925227) (lf 108856349114380) (lf 1925227) (lf 1925227)) (node (lf 3490135) (lf 1098986069003403332) (lf 3490135) (lf 3490135))) (node (node (lf 1269903) (lf 9297969746852769595420) (lf 1269903) (lf 1269903)) (node (lf 8634058124478226456770) (lf 1004411579695415334) (lf 8634058124478226456770) (lf 8634058124478226456770)) (node (lf 13724936101522781667380) (lf 828743699055067156) (lf 13724936101522781667380) (lf 13724936101522781667380)) (lf 107212852920344))) (node (node (node (lf 1409359877) (lf 7084252365015470014480) (lf 1409359877) (lf 1409359877)) (node (lf 1089973376620331187) (lf 7379562419573154644020) (lf 1089973376620331187) (lf 1089973376620331187)) (node (lf 119311441748119) (lf 91262015340552) (lf 119311441748119) (lf 119311441748119)) (node (lf 2023663) (lf 990883184466690086) (lf 2023663) (lf 2023663))) (node (node (lf 9346855575561) (lf 1135019265948090384) (lf 9346855575561) (lf 9346855575561)) (node (lf 137451705688218) (lf 9298140900131284402234) (lf 137451705688218) (lf 137451705688218)) (node (lf 1585337443484827680) (lf 107759119400968) (lf 1585337443484827680) (lf 1585337443484827680)) (node (lf 3359023) (lf 882806689014251576) (lf 3359023) (lf 3359023))) (node (node (lf 84626873552489231146975240) (lf 112163071459352) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (node (lf 8486430125394151096454) (lf 122608700391487) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 1639378441600868452) (lf 1098976173398310924) (lf 1639378441600868452) (lf 1639378441600868452)) (node (lf 3195235) (lf 111057923014730) (lf 3195235) (lf 3195235))) (node (node (lf 270353) (lf 7600923335263932383260) (lf 270353) (lf 270353)) (node (lf 12322920481182758551566) (lf 14966128682) (lf 12322920481182758551566) (lf 12322920481182758551566)) (node (lf 2023607) (lf 9002812830075578630164) (lf 2023607) (lf 2023607)) (lf 963877533110681628))) (node (node (node (lf 13355901063) (lf 783705505637187600) (lf 13355901063) (lf 13355901063)) (node (lf 16443154611) (lf 1135019268364009524) (lf 16443154611) (lf 16443154611)) (node (lf 48933972287513) (lf 828743699054886920) (lf 48933972287513) (lf 48933972287513)) (node (lf 2105585) (lf 107757508788266) (lf 2105585) (lf 2105585))) (node (node (lf 10134659219) (lf 837755296490422296) (lf 10134659219) (lf 10134659219)) (node (lf 516151) (lf 963875879145603136) (lf 516151) (lf 516151)) (node (lf 1990891) (lf 134148203872264) (lf 1990891) (lf 1990891)) (node (lf 3375425) (lf 972878681561825336) (lf 3375425) (lf 3375425))) (node (node (lf 12550627467) (lf 119860458373144) (lf 12550627467) (lf 12550627467)) (node (lf 44535120437257) (lf 14966161416) (lf 44535120437257) (lf 44535120437257)) (node (lf 16040714415) (lf 108858631045132) (lf 16040714415) (lf 16040714415)) (node (lf 3506545) (lf 9002984000946279481426) (lf 3506545) (lf 3506545))) (node (node (lf 100617059360903) (lf 1080976071224852508) (lf 100617059360903) (lf 100617059360903)) (node (lf 62127843385361) (lf 122607895380024) (lf 62127843385361) (lf 62127843385361)) (node (lf 140753998905528) (lf 891794097328144404) (lf 140753998905528) (lf 140753998905528)) (lf 107214598209590))) (node (node (node (lf 2885787659) (lf 6863008529720864587792) (lf 2885787659) (lf 2885787659)) (node (lf 135802102669479) (lf 918839889314185270) (lf 135802102669479) (lf 135802102669479)) (node (lf 9224371956933029609626) (lf 91266713174024) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 3293453) (lf 120953259130922) (lf 3293453) (lf 3293453))) (node (node (lf 46732801187861) (lf 927837185984806936) (lf 46732801187861) (lf 46732801187861)) (node (lf 1614019) (lf 9298086864632337252424) (lf 1614019) (lf 1614019)) (node (lf 7986815079) (lf 828743699054886924) (lf 7986815079) (lf 7986815079)) (node (lf 3424585) (lf 107759119499332) (lf 3424585) (lf 3424585))) (node (node (lf 120956816408724) (lf 6641611578635998052380) (lf 120956816408724) (lf 120956816408724)) (node (lf 14497161414) (lf 1004393986301149204) (lf 14497161414) (lf 14497161414)) (node (lf 8255332435) (lf 118754504278028) (lf 8255332435) (lf 8255332435)) (lf 3359103)) (node (node (lf 10994520702000933650442) (lf 819750795330633774) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 1089988771729391762) (lf 122608834904134) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 2072701) (lf 972858890352525332) (lf 2072701) (lf 2072701)) (lf 109964249694280)))) (node (node (node (node (lf 1106053) (lf 900799095143333904) (lf 1106053) (lf 1106053)) (node (lf 32439284441139) (lf 9298239972726016966702) (lf 32439284441139) (lf 32439284441139)) (node (lf 64327672045589) (lf 1099000918718709842) (lf 64327672045589) (lf 64327672045589)) (node (lf 1007727) (lf 828753598149492774) (lf 1007727) (lf 1007727))) (node (node (lf 5301723143) (lf 9298023783451228373008) (lf 5301723143) (lf 5301723143)) (node (lf 12953526455) (lf 7379562422871689527354) (lf 12953526455) (lf 12953526455)) (node (lf 138553297944732) (lf 101160438923272) (lf 138553297944732) (lf 138553297944732)) (node (lf 3440927) (lf 945853785531105330) (lf 3440927) (lf 3440927))) (node (node (lf 12282159251) (lf 100061195714584) (lf 12282159251) (lf 12282159251)) (node (lf 56630687883271) (lf 963883575726997582) (lf 56630687883271) (lf 56630687883271)) (node (lf 7449960491) (lf 120952453414924) (lf 7449960491) (lf 7449960491)) (node (lf 3490139) (lf 108858899562566) (lf 3490139) (lf 3490139))) (node (node (lf 1826967) (lf 819740899725983772) (lf 1826967) (lf 1826967)) (node (lf 8634058124478159274122) (lf 1004421475300212774) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 16980549875) (lf 81371108556820) (lf 16980549875) (lf 16980549875)) (lf 107215269134360))) (node (node (node (lf 4630683653) (lf 702640712344371216) (lf 4630683653) (lf 4630683653)) (node (lf 1482805) (lf 7896071253637961613364) (lf 1482805) (lf 1482805)) (node (lf 9076798002144061571222) (lf 108856348868616) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 1958079) (lf 882803388063301674) (lf 1958079) (lf 1958079))) (node (node (lf 10035389081661512728588) (lf 8855364976076177129488) (lf 10035389081661512728588) (lf 10035389081661512728588)) (node (lf 3959857181) (lf 900825484228100160) (lf 3959857181) (lf 3959857181)) (node (lf 876647) (lf 972886377069330440) (lf 876647) (lf 876647)) (node (lf 3277107) (lf 909828285167910968) (lf 3277107) (lf 3277107))) (node (node (lf 84628054252200188107210760) (lf 981890277923356696) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 44535120453701) (lf 122605478772744) (lf 44535120453701) (lf 44535120453701)) (node (lf 7584211023) (lf 990893079265738764) (lf 7584211023) (lf 7584211023)) (node (lf 3342691) (lf 115455969345616) (lf 3342691) (lf 3342691))) (node (node (lf 12953329809) (lf 8855301932278463594524) (lf 12953329809) (lf 12953329809)) (node (lf 1071978770998051014) (lf 1004411580500721714) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 16577781943) (lf 8117396136133673811988) (lf 16577781943) (lf 16577781943)) (lf 878301994572759086))) (node (node (node (lf 1140924423) (lf 9297942718657935556624) (lf 1140924423) (lf 1140924423)) (node (lf 134702591025301) (lf 963869282075836468) (lf 134702591025301) (lf 134702591025301)) (node (lf 1794139) (lf 972858889278226440) (lf 1794139) (lf 1794139)) (node (lf 3195139) (lf 107759119401002) (lf 3195139) (lf 3195139))) (node (node (lf 12013723795) (lf 927827290380009496) (lf 12013723795) (lf 12013723795)) (node (lf 1564855) (lf 8855401031261475225664) (lf 1564855) (lf 1564855)) (node (lf 1876069) (lf 1098993765584617480) (lf 1876069) (lf 1876069)) (node (lf 3522881) (lf 9003002001051137835064) (lf 3522881) (lf 3522881))) (node (node (lf 51129505521677) (lf 963883575726948376) (lf 51129505521677) (lf 51129505521677)) (node (lf 57730333810761) (lf 14965620748) (lf 57730333810761) (lf 57730333810761)) (node (lf 70926084186217) (lf 111057922768908) (lf 70926084186217) (lf 70926084186217)) (node (lf 3228021) (lf 1098993765584830546) (lf 3228021) (lf 3228021))) (node (node (lf 126455515504774) (lf 9298086840443081441308) (lf 126455515504774) (lf 126455515504774)) (node (lf 63227757764691) (lf 1004418178778546244) (lf 63227757764691) (lf 63227757764691)) (node (lf 8389615675) (lf 909808495837659156) (lf 8389615675) (lf 8389615675)) (lf 900827140743299136))) (node (node (node (lf 13624369291) (lf 819734302656217104) (lf 13624369291) (lf 13624369291)) (node (lf 9076653869361651925142) (lf 9298023804341949300790) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 8389369947) (lf 5369053192) (lf 8389369947) (lf 8389369947)) (node (lf 3457297) (lf 134148204101674) (lf 3457297) (lf 3457297))) (node (node (lf 83418980840614172431630340) (lf 1135002771930857496) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 1613893) (lf 1135017065582329928) (lf 1613893) (lf 1613893)) (node (lf 16040911015) (lf 972858889278226444) (lf 16040911015) (lf 16040911015)) (node (lf 3244363) (lf 8117513256112264724548) (lf 3244363) (lf 3244363))) (node (node (lf 270351) (lf 783712102706954268) (lf 270351) (lf 270351)) (node (lf 50033081278475) (lf 1004411578487455764) (lf 50033081278475) (lf 50033081278475)) (node (lf 16443662547) (lf 7248609292) (lf 16443662547) (lf 16443662547)) (lf 3539327)) (node (node (lf 11142328850567594852390) (lf 8043618181331607306286) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 48933972369477) (lf 1004418179181199434) (lf 48933972369477) (lf 48933972369477)) (node (lf 68727329366109) (lf 990873289130475540) (lf 68727329366109) (lf 68727329366109)) (lf 119860458373155)))) (node (node (node (node (lf 1138823) (lf 963849490866044944) (lf 1138823) (lf 1138823)) (node (lf 92487031319405306755432466) (lf 8855256909476329340980) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 1761367) (lf 122610311299164) (lf 1761367) (lf 1761367)) (node (lf 2105591) (lf 882796793678037030) (lf 2105591) (lf 2105591))) (node (node (lf 11745239183) (lf 8043681215233716191248) (lf 11745239183) (lf 11745239183)) (node (lf 3959840811) (lf 7896071256936496496698) (lf 3959840811) (lf 3959840811)) (node (lf 1827031) (lf 101162317971464) (lf 1827031) (lf 1827031)) (node (lf 3424553) (lf 990889781804892210) (lf 3424553) (lf 3424553))) (node (node (lf 14429905047) (lf 900822184887795736) (lf 14429905047) (lf 14429905047)) (node (lf 98531217821735768159698950) (lf 981902372551442516) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 137454927306954) (lf 882803388063301644) (lf 137454927306954) (lf 137454927306954)) (node (lf 3375457) (lf 1098987168515063878) (lf 3375457) (lf 3375457))) (node (node (lf 1318945) (lf 7379535384781250838556) (lf 1318945) (lf 1318945)) (node (lf 14765629642) (lf 1099000915765919782) (lf 14765629642) (lf 14765629642)) (node (lf 16443547829) (lf 7305712375291212873748) (lf 16443547829) (lf 16443547829)) (lf 117660831105048))) (node (node (node (lf 1105927) (lf 9297861653864642740240) (lf 1105927) (lf 1105927)) (node (lf 64324987412501) (lf 7600959377255090946100) (lf 64324987412501) (lf 64324987412501)) (node (lf 5973401685) (lf 118753161478152) (lf 5973401685) (lf 5973401685)) (node (lf 1056893) (lf 909828284765110314) (lf 1056893) (lf 1056893))) (node (node (lf 1204243) (lf 1080943082922999824) (lf 1204243) (lf 1204243)) (node (lf 8389140533) (lf 927853686309896256) (lf 8389140533) (lf 8389140533)) (node (lf 106994141370981130044981282) (lf 945866977925742600) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3506487) (lf 990893079265935416) (lf 3506487) (lf 3506487))) (node (node (lf 6107127827) (lf 927851479636181016) (lf 6107127827) (lf 6107127827)) (node (lf 48933703852103) (lf 122608700391432) (lf 48933703852103) (lf 48933703852103)) (node (lf 16175194347) (lf 107757508788236) (lf 16175194347) (lf 16175194347)) (node (lf 3244397) (lf 120953259130960) (lf 3244397) (lf 3244397))) (node (node (lf 417827) (lf 900805693018800156) (lf 417827) (lf 417827)) (node (lf 8781650092016033906830) (lf 97863783145522) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 16577667257) (lf 7453367392674450538516) (lf 16577667257) (lf 16577667257)) (lf 878301994975412276))) (node (node (node (lf 1677860873) (lf 7379508356586416799760) (lf 1677860873) (lf 1677860873)) (node (lf 31339772796967) (lf 8855401024664405458996) (lf 31339772796967) (lf 31339772796967)) (node (lf 12765696388745191309338) (lf 1098959680723648520) (lf 12765696388745191309338) (lf 12765696388745191309338)) (node (lf 3285391) (lf 111057922768938) (lf 3285391) (lf 3285391))) (node (node (lf 14161436819) (lf 1080949679992307736) (lf 14161436819) (lf 14161436819)) (node (lf 12953526433) (lf 9298239982621621616704) (lf 12953526433) (lf 12953526433)) (node (lf 7852630117) (lf 120953259130888) (lf 7852630117) (lf 7852630117)) (node (lf 3227973) (lf 891820483728162884) (lf 3227973) (lf 3227973))) (node (node (lf 6241361933) (lf 117653516222488) (lf 6241361933) (lf 6241361933)) (node (lf 99135164195684672269221896) (lf 122609103093772) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 13577380161132323209296) (lf 120952453726220) (lf 13577380161132323209296) (lf 13577380161132323209296)) (node (lf 3252619) (lf 1098997064119713880) (lf 3252619) (lf 3252619))) (node (node (lf 7046897703) (lf 1134992876326518812) (lf 7046897703) (lf 7046897703)) (node (lf 63228026216531) (lf 107759387836479) (lf 63228026216531) (lf 63228026216531)) (node (lf 16980599019) (lf 81371108868116) (lf 16980599019) (lf 16980599019)) (lf 927848738507571264))) (node (node (node (lf 9887580933094851559428) (lf 918836588229115920) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 35737953558581) (lf 112162400534582) (lf 35737953558581) (lf 35737953558581)) (node (lf 68725718605853) (lf 134148203560968) (lf 68725718605853) (lf 68725718605853)) (node (lf 3195157) (lf 8117450195821876772914) (lf 3195157) (lf 3195157))) (node (node (lf 99516339626117) (lf 900818886352863256) (lf 99516339626117) (lf 99516339626117)) (node (lf 97926681115941660810297348) (lf 963883583645859918) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1108016365720617126) (lf 828753594659684364) (lf 1108016365720617126) (lf 1108016365720617126)) (node (lf 3457359) (lf 8117540277710028996676) (lf 3457359) (lf 3457359))) (node (node (lf 516119) (lf 6862999529118679597084) (lf 516119) (lf 516119)) (node (lf 12175328519691862294538) (lf 1004423673115541524) (lf 12175328519691862294538) (lf 12175328519691862294538)) (node (lf 16846315731) (lf 7231871355800711905300) (lf 16846315731) (lf 16846315731)) (lf 878297594512916496)) (node (node (lf 16040452263) (lf 9298023799943902789678) (lf 16040452263) (lf 16040452263)) (node (lf 64327672045651) (lf 122609103372362) (lf 64327672045651) (lf 64327672045651)) (node (lf 114852675792889672658419804) (lf 1098959680724369428) (lf 114852675792889672658419804) (lf 114852675792889672658419804)) (lf 119852807913507))))) (node (node (node (node (node (lf 286725) (lf 1080983770423492698) (lf 286725) (lf 286725)) (node (lf 12953444497) (lf 1080976072432812078) (lf 12953444497) (lf 12953444497)) (node (lf 51133264076869) (lf 14966128720) (lf 51133264076869) (lf 51133264076869)) (node (lf 140754468946140) (lf 801731998506172454) (lf 140754468946140) (lf 140754468946140))) (node (node (lf 1171471) (lf 7379562399781945344016) (lf 1171471) (lf 1171471)) (node (lf 3825655833) (lf 963870381587464246) (lf 3825655833) (lf 3825655833)) (node (lf 12839492372788973043740) (lf 990889780730806280) (lf 12839492372788973043740) (lf 12839492372788973043740)) (node (lf 3375385) (lf 909824986633027634) (lf 3375385) (lf 3375385))) (node (node (lf 810733704834072708) (lf 1080962874132037656) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 8412634141899923931268) (lf 131955086458964) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 7047258185) (lf 91266713174028) (lf 7047258185) (lf 7047258185)) (node (lf 3424597) (lf 990899677409542212) (lf 3424597) (lf 3424597))) (node (node (lf 1564833) (lf 7896017197248293535772) (lf 1564833) (lf 1564833)) (node (lf 120410282221707) (lf 1004400584578973734) (lf 120410282221707) (lf 120410282221707)) (node (lf 68727329169461) (lf 747678909252026388) (lf 68727329169461) (lf 68727329169461)) (lf 878307490117713936))) (node (node (node (lf 873778601320824964) (lf 6641530507245635469328) (lf 873778601320824964) (lf 873778601320824964)) (node (lf 102816619585683) (lf 7896044232040197341236) (lf 102816619585683) (lf 102816619585683)) (node (lf 12618104419557713788950) (lf 134153237332076) (lf 12618104419557713788950) (lf 12618104419557713788950)) (node (lf 2056431) (lf 9002956955159259398182) (lf 2056431) (lf 2056431))) (node (node (lf 13892968591) (lf 963882480107700240) (lf 13892968591) (lf 13892968591)) (node (lf 104466155454618) (lf 1135019268766662714) (lf 104466155454618) (lf 104466155454618)) (node (lf 1585317652275527712) (lf 945863679390810120) (lf 1585317652275527712) (lf 1585317652275527712)) (node (lf 3260715) (lf 7748515317645549535288) (lf 3260715) (lf 3260715))) (node (node (lf 31337759285257) (lf 1080966172666970136) (lf 31337759285257) (lf 31337759285257)) (node (lf 127008023044231) (lf 1135039055815114836) (lf 127008023044231) (lf 127008023044231)) (node (lf 1639371844329750628) (lf 990889780730806284) (lf 1639371844329750628) (lf 1639371844329750628)) (node (lf 3514795) (lf 111057922818122) (lf 3514795) (lf 3514795))) (node (node (lf 4362346521) (lf 9297996768450533867548) (lf 4362346521) (lf 4362346521)) (node (lf 61028331806791) (lf 14965932074) (lf 61028331806791) (lf 61028331806791)) (node (lf 2023667) (lf 8117369114535909539860) (lf 2023667) (lf 2023667)) (lf 864776894657355804))) (node (node (node (lf 11208351879) (lf 7379481334988652527632) (lf 11208351879) (lf 11208351879)) (node (lf 101716973740181) (lf 112162266316852) (lf 101716973740181) (lf 101716973740181)) (node (lf 48934106505241) (lf 747678904554258440) (lf 48934106505241) (lf 48934106505241)) (node (lf 2105597) (lf 1098979471933243434) (lf 2105597) (lf 2105597))) (node (node (lf 5570224147) (lf 783712100156669976) (lf 5570224147) (lf 5570224147)) (node (lf 1423205656265392156) (lf 927847081992372288) (lf 1423205656265392156) (lf 1423205656265392156)) (node (lf 1925351) (lf 120952453726216) (lf 1925351) (lf 1925351)) (node (lf 3309885) (lf 8117513249515194957880) (lf 3309885) (lf 3309885))) (node (node (lf 14698127515) (lf 113263388508184) (lf 14698127515) (lf 14698127515)) (node (lf 57729259986953) (lf 122610042732552) (lf 57729259986953) (lf 57729259986953)) (node (lf 16040943791) (lf 107759387836428) (lf 16040943791) (lf 16040943791)) (node (lf 3441009) (lf 134148204101712) (lf 3441009) (lf 3441009))) (node (node (lf 3691372583) (lf 112160655704092) (lf 3691372583) (lf 3691372583)) (node (lf 62127843434513) (lf 1004418177973239864) (lf 62127843434513) (lf 62127843434513)) (node (lf 140753999134936) (lf 882786897804951572) (lf 140753999134936) (lf 140753999134936)) (lf 1135014320561684532))) (node (node (node (lf 1138699) (lf 8043591143241168617488) (lf 1138699) (lf 1138699)) (node (lf 101717107957911) (lf 837769591886659638) (lf 101717107957911) (lf 101717107957911)) (node (lf 9224371956933029675210) (lf 972868784883023880) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 3178765) (lf 7248412714) (lf 3178765) (lf 3178765))) (node (node (lf 29138736029701) (lf 864786790262095896) (lf 29138736029701) (lf 29138736029701)) (node (lf 581699) (lf 927851480038883400) (lf 581699) (lf 581699)) (node (lf 1876165) (lf 134148204101640) (lf 1876165) (lf 1876165)) (node (lf 3211591) (lf 945863679390908484) (lf 3211591) (lf 3211591))) (node (node (lf 990879889489084564) (lf 1080983764853276696) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 118760746303684) (lf 14966128652) (lf 118760746303684) (lf 118760746303684)) (node (lf 7852679251) (lf 1098993765584617484) (lf 7852679251) (lf 7852679251)) (lf 3416479)) (node (node (lf 162734700544008) (lf 810743596075876398) (lf 162734700544008) (lf 162734700544008)) (node (lf 102158438020455122562727954) (lf 1004418178912763974) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 16846250171) (lf 945837292856688660) (lf 16846250171) (lf 16846250171)) (lf 1080971125838446656)))) (node (node (node (node (lf 548875) (lf 819734300642705424) (lf 548875) (lf 548875)) (node (lf 1974417) (lf 981880382318870574) (lf 1974417) (lf 1974417)) (node (lf 64327403610133) (lf 1004423677276291154) (lf 64327403610133) (lf 64327403610133)) (node (lf 1056887) (lf 828753596270444582) (lf 1056887) (lf 1056887))) (node (node (lf 5301739535) (lf 7896071233846752313360) (lf 5301739535) (lf 5301739535)) (node (lf 4362543129) (lf 8855401025763917086774) (lf 4362543129) (lf 4362543129)) (node (lf 139103053652125) (lf 882806686598234120) (lf 139103053652125) (lf 139103053652125)) (node (lf 3391773) (lf 97863514849330) (lf 3391773) (lf 3391773))) (node (node (lf 5838675991) (lf 900819985864507416) (lf 5838675991) (lf 5838675991)) (node (lf 47834058006599) (lf 1080983771027472474) (lf 47834058006599) (lf 47834058006599)) (node (lf 7449976939) (lf 111055640805388) (lf 7449976939) (lf 7449976939)) (node (lf 3359067) (lf 1098986069003436100) (lf 3359067) (lf 3359067))) (node (node (lf 1564827) (lf 6863008536317934354460) (lf 1564827) (lf 1564827)) (node (lf 8043708269824413548682) (lf 1004413778718703654) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 13724904574675183108148) (lf 909808493555695636) (lf 13724904574675183108148) (lf 13724904574675183108148)) (lf 95660598911000))) (node (node (node (lf 4630585349) (lf 7379400270195359711248) (lf 4630585349) (lf 4630585349)) (node (lf 1089971177462849682) (lf 918839889179967540) (lf 1089971177462849682) (lf 1089971177462849682)) (node (lf 119311441649815) (lf 97859890413576) (lf 119311441649815) (lf 119311441649815)) (node (lf 2023647) (lf 91266713714726) (lf 2023647) (lf 2023647))) (node (node (lf 18143082815497) (lf 927820693713305616) (lf 18143082815497) (lf 18143082815497)) (node (lf 4362559541) (lf 9298239979323086733370) (lf 4362559541) (lf 4362559541)) (node (lf 843877) (lf 107759387836424) (lf 843877) (lf 843877)) (node (lf 3506479) (lf 882806689282687032) (lf 3506479) (lf 3506479))) (node (node (lf 84628054144109948558278664) (lf 927847081589604376) (lf 84628054144109948558278664) (lf 84628054144109948558278664)) (node (lf 8486466154191170060422) (lf 122609103093823) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 1957999) (lf 882806686598234124) (lf 1957999) (lf 1957999)) (node (lf 3228003) (lf 1098989367538319434) (lf 3228003) (lf 3228003))) (node (node (lf 532513) (lf 864776895999770652) (lf 532513) (lf 532513)) (node (lf 12322920481182758518798) (lf 14966161450) (lf 12322920481182758518798) (lf 12322920481182758518798)) (node (lf 16577880279) (lf 7231952420594004721684) (lf 16577880279) (lf 16577880279)) (lf 981891931620196380))) (node (node (node (lf 13356032135) (lf 7895990169053459496976) (lf 13356032135) (lf 13356032135)) (node (lf 134702322573461) (lf 927840484922605620) (lf 134702322573461) (lf 134702322573461)) (node (lf 5973286937) (lf 882786895388639240) (lf 5973286937) (lf 5973286937)) (node (lf 2105537) (lf 945863679390810154) (lf 2105537) (lf 2105537))) (node (node (lf 10403094675) (lf 864776894657298456) (lf 10403094675) (lf 10403094675)) (node (lf 516143) (lf 981890277923520576) (lf 516143) (lf 516143)) (node (lf 1925315) (lf 972892974139195400) (lf 1925315) (lf 1925315)) (node (lf 3440961) (lf 972878681830260792) (lf 3440961) (lf 3440961))) (node (node (lf 14698111115) (lf 131955086458904) (lf 14698111115) (lf 14698111115)) (node (lf 57730333745221) (lf 134155384815624) (lf 57730333745221) (lf 57730333745221)) (node (lf 8855513644349823500462) (lf 108858899480588) (lf 8855513644349823500462) (lf 8855513644349823500462)) (node (lf 3539313) (lf 990907373722501202) (lf 3539313) (lf 3539313))) (node (node (lf 127005875364007) (lf 1135019266753396764) (lf 127005875364007) (lf 127005875364007)) (node (lf 7583965201) (lf 1004411581708681284) (lf 7583965201) (lf 7583965201)) (node (lf 140753864687800) (lf 909808493958610964) (lf 140753864687800) (lf 140753864687800)) (lf 963877534855512118))) (node (node (node (lf 5033271307) (lf 7084369458605781860368) (lf 5033271307) (lf 5033271307)) (node (lf 100617327796375) (lf 7600923349557583544374) (lf 100617327796375) (lf 100617327796375)) (node (lf 9224371956382669815962) (lf 97859890659336) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 3326221) (lf 120953527566378) (lf 3326221) (lf 3326221))) (node (node (lf 83417800140907063963435012) (lf 95663149137944) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 1630403) (lf 963880277192114248) (lf 1630403) (lf 1630403)) (node (lf 7047274567) (lf 882786895388639244) (lf 7047274567) (lf 7047274567)) (node (lf 3457353) (lf 107759387934788) (lf 3457353) (lf 3457353))) (node (node (lf 120957017759892) (lf 6715398554930970476572) (lf 120957017759892) (lf 120957017759892)) (node (lf 14497161412) (lf 122605478952980) (lf 14497161412) (lf 14497161412)) (node (lf 7718199347) (lf 120953259130892) (lf 7718199347) (lf 7718199347)) (lf 3383707)) (node (node (lf 10994736874783047434250) (lf 8855256906177794457646) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 1089990970752647314) (lf 122608834936902) (lf 1089990970752647314) (lf 1089990970752647314)) (node (lf 68727732084829) (lf 972858890620960788) (lf 68727732084829) (lf 68727732084829)) (lf 963880284506996808)))) (node (node (node (node (lf 1138821) (lf 112159849906192) (lf 1138821) (lf 1138821)) (node (lf 92484965266054652776169490) (lf 7084369478396991160372) (lf 92484965266054652776169490) (lf 92484965266054652776169490)) (node (lf 64327135043605) (lf 1004423677678944344) (lf 64327135043605) (lf 64327135043605)) (node (lf 974959) (lf 7453367402570055188518) (lf 974959) (lf 974959))) (node (node (lf 5301985295) (lf 918844284810625040) (lf 5301985295) (lf 5301985295)) (node (lf 12953526453) (lf 918839889582620730) (lf 12953526453) (lf 12953526453)) (node (lf 1135028616763637916) (lf 972878680487821320) (lf 1135028616763637916) (lf 1135028616763637916)) (node (lf 3490079) (lf 9002956961756329164850) (lf 3490079) (lf 3490079))) (node (node (lf 14429642899) (lf 1080963973643681816) (lf 14429642899) (lf 14429642899)) (node (lf 98531217821735768226848834) (lf 981897974504915022) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 7181262891) (lf 6979665932) (lf 7181262891) (lf 7181262891)) (node (lf 3539291) (lf 972886378143219782) (lf 3539291) (lf 3539291))) (node (node (lf 1564815) (lf 8855256896282189807644) (lf 1564815) (lf 1564815)) (node (lf 121509793849541) (lf 1004423674323501094) (lf 121509793849541) (lf 121509793849541)) (node (lf 16443662517) (lf 1098959680723828756) (lf 16443662517) (lf 16443662517)) (lf 109964249595928))) (node (node (node (lf 1220741) (lf 7895909104260166680592) (lf 1220741) (lf 1220741)) (node (lf 3825639475) (lf 8043645206227906461748) (lf 3825639475) (lf 3825639475)) (node (lf 9076798002144061472918) (lf 111055640559624) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 9445859000902036996286) (lf 97861903990826) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 10035389081661512728584) (lf 9298086833846011674640) (lf 10035389081661512728584) (lf 10035389081661512728584)) (node (lf 8389091381) (lf 8043681241621995257920) (lf 8389091381) (lf 8389091381)) (node (lf 942183) (lf 108858631045128) (lf 942183) (lf 942183)) (node (lf 3309875) (lf 7969903268128231079992) (lf 3309875) (lf 3309875))) (node (node (lf 84628054252200188107194376) (lf 1080969471201902616) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 48933166964805) (lf 122606686879752) (lf 48933166964805) (lf 48933166964805)) (node (lf 7584210991) (lf 101162049536012) (lf 7584210991) (lf 7584210991)) (node (lf 3211625) (lf 1098993765584617552) (lf 3211625) (lf 3211625))) (node (node (lf 105563922071696) (lf 9298023790048298139676) (lf 105563922071696) (lf 105563922071696)) (node (lf 999912930287337614) (lf 122607492530226) (lf 999912930287337614) (lf 999912930287337614)) (node (lf 16577650871) (lf 828743702276407316) (lf 16577650871) (lf 16577650871)) (lf 878304193596047406))) (node (node (node (lf 1677795335) (lf 6715425569931664982032) (lf 1677795335) (lf 1677795335)) (node (lf 16443154581) (lf 981883680853753908) (lf 16443154581) (lf 16443154581)) (node (lf 51133398278219) (lf 990873288056143880) (lf 51133398278219) (lf 51133398278219)) (node (lf 3219847) (lf 107759387836458) (lf 3219847) (lf 3219847))) (node (node (lf 14161207443) (lf 85767544340504) (lf 14161207443) (lf 14161207443)) (node (lf 1564847) (lf 9298122889031309770816) (lf 1564847) (lf 1564847)) (node (lf 7315726437) (lf 118754235842568) (lf 7315726437) (lf 7315726437)) (node (lf 3547567) (lf 101162318364728) (lf 3547567) (lf 3547567))) (node (node (lf 1946329101) (lf 981897974504865816) (lf 1946329101) (lf 1946329101)) (node (lf 48933703852041) (lf 122607492284428) (lf 48933703852041) (lf 48933703852041)) (node (lf 62129722695761) (lf 1098989367538040844) (lf 62129722695761) (lf 62129722695761)) (node (lf 3277173) (lf 990910672525819992) (lf 3277173) (lf 3277173))) (node (node (lf 126456052375686) (lf 963856087936303132) (lf 126456052375686) (lf 126456052375686)) (node (lf 47834460741651) (lf 1004421477313478724) (lf 47834460741651) (lf 47834460741651)) (node (lf 8255266907) (lf 945837291111841812) (lf 8255266907) (lf 8255266907)) (lf 112163071459363))) (node (node (node (lf 111061010333835) (lf 8855256889685120040976) (lf 111061010333835) (lf 111061010333835)) (node (lf 9076653869361651826838) (lf 918844287360761910) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 6241869853) (lf 118753161723912) (lf 6241869853) (lf 6241869853)) (node (lf 3490065) (lf 828760193340211250) (lf 3490065) (lf 3490065))) (node (node (lf 83418980840616371454885892) (lf 819754091852234776) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 11953940565910847266882) (lf 8855401035659521736776) (lf 11953940565910847266882) (lf 11953940565910847266882)) (node (lf 16577781959) (lf 81370839941132) (lf 16577781959) (lf 16577781959)) (node (lf 3260747) (lf 945863680867319876) (lf 3260747) (lf 3260747))) (node (node (lf 221207) (lf 8855220867485170778140) (lf 221207) (lf 221207)) (node (lf 58829979607051) (lf 1004413777510744084) (lf 58829979607051) (lf 58829979607051)) (node (lf 16443662515) (lf 134148204068876) (lf 16443662515) (lf 16443662515)) (lf 109964249595939)) (node (node (lf 11142328850567594852366) (lf 8855274920576303972398) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 64327403610195) (lf 1004421477716131914) (lf 64327403610195) (lf 64327403610195)) (node (lf 8389566573) (lf 9003001981259928535060) (lf 8389566573) (lf 8389566573)) (lf 113255335444515)))) (node (node (node (node (lf 1204359) (lf 981863889643962384) (lf 1204359) (lf 1204359)) (node (lf 102816619602099) (lf 7084387492795500675124) (lf 102816619602099) (lf 102816619602099)) (node (lf 48934106587207) (lf 122610311331932) (lf 48934106587207) (lf 48934106587207)) (node (lf 2105583) (lf 9002893904764476096550) (lf 2105583) (lf 2105583))) (node (node (lf 13892722831) (lf 8855337954478412857360) (lf 13892722831) (lf 13892722831)) (node (lf 3959840795) (lf 8855301948771138011194) (lf 3959840795) (lf 3959840795)) (node (lf 1827023) (lf 1098979471933243400) (lf 1827023) (lf 1827023)) (node (lf 3457321) (lf 97863783481394) (lf 3457321) (lf 3457321))) (node (node (lf 963870385950048390) (lf 112162668757016) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 118211393167559) (lf 1080981565829988436) (lf 118211393167559) (lf 118211393167559)) (node (lf 68727060930667) (lf 891810587452260364) (lf 68727060930667) (lf 68727060930667)) (node (lf 3408225) (lf 945866977925791818) (lf 3408225) (lf 3408225))) (node (node (lf 2214830105) (lf 918836589034422300) (lf 2214830105) (lf 2214830105)) (node (lf 120960038027460) (lf 122607492284458) (lf 120960038027460) (lf 120960038027460)) (node (lf 1135041812513980596) (lf 7453286327881157722132) (lf 1135041812513980596) (lf 1135041812513980596)) (lf 131954482479128))) (node (node (node (lf 2617319431) (lf 6641611572038928285712) (lf 2617319431) (lf 2617319431)) (node (lf 3825639445) (lf 900818887158333492) (lf 3825639445) (lf 3825639445)) (node (lf 48934106603593) (lf 120952453169160) (lf 48934106603593) (lf 48934106603593)) (node (lf 8658067521) (lf 101160438923306) (lf 8658067521) (lf 8658067521))) (node (node (lf 1543675923) (lf 1134986279256752144) (lf 1543675923) (lf 1543675923)) (node (lf 8389140509) (lf 112163071623232) (lf 8389140509) (lf 8389140509)) (node (lf 1892581) (lf 111057922768904) (lf 1892581) (lf 1892581)) (node (lf 3522871) (lf 101162049732664) (lf 3522871) (lf 3522871))) (node (node (lf 6107389979) (lf 109956800512024) (lf 6107389979) (lf 6107389979)) (node (lf 57729796874311) (lf 122608834625544) (lf 57729796874311) (lf 57729796874311)) (node (lf 16175194343) (lf 945863679390810124) (lf 16175194343) (lf 16175194343)) (node (lf 3260781) (lf 120953527566416) (lf 3260781) (lf 3260781))) (node (node (lf 1482885) (lf 8043681221830785957916) (lf 1482885) (lf 1482885)) (node (lf 5436465225) (lf 122607492759602) (lf 5436465225) (lf 5436465225)) (node (lf 17248985305) (lf 882786896194338836) (lf 17248985305) (lf 17248985305)) (lf 837768491234181172))) (node (node (node (lf 40133852274697) (lf 918833289694183440) (lf 40133852274697) (lf 40133852274697)) (node (lf 65424633258007) (lf 8855419039062914973748) (lf 65424633258007) (lf 65424633258007)) (node (lf 121510733439179) (lf 828753594659684360) (lf 121510733439179) (lf 121510733439179)) (node (lf 3293443) (lf 1098989367538040874) (lf 3293443) (lf 3293443))) (node (node (lf 1220629) (lf 1134992876326060056) (lf 1220629) (lf 1220629)) (node (lf 17248559289) (lf 927853686846767176) (lf 17248559289) (lf 17248559289)) (node (lf 7315693637) (lf 120953527566344) (lf 7315693637) (lf 7315693637)) (node (lf 3260741) (lf 7969885260326791331908) (lf 3260741) (lf 3260741))) (node (node (lf 85837127537679366701088780) (lf 119852807913496) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 99135754527527676485877768) (lf 14965932044) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 13577380161132188991568) (lf 6979977228) (lf 13577380161132188991568) (lf 13577380161132188991568)) (node (lf 3449251) (lf 120953527664732) (lf 3449251) (lf 3449251))) (node (node (lf 7046750217) (lf 8855419025868775440412) (lf 7046750217) (lf 7046750217)) (node (lf 50033618214931) (lf 122608700719172) (lf 50033618214931) (lf 50033618214931)) (node (lf 16980599003) (lf 1098959680724140052) (lf 16980599003) (lf 16980599003)) (lf 107215269298240))) (node (node (node (lf 1206973497100812292) (lf 7600896307069098344464) (lf 1206973497100812292) (lf 1206973497100812292)) (node (lf 3825655861) (lf 963882482657837110) (lf 3825655861) (lf 3825655861)) (node (lf 8389369941) (lf 828760191729549320) (lf 8389369941) (lf 8389369941)) (node (lf 3227925) (lf 882803390479368242) (lf 3227925) (lf 3227925))) (node (node (lf 810733704834072708) (lf 112162266054680) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 11953940565910645915652) (lf 981897982155374670) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 62129454243913) (lf 882796790993436684) (lf 62129454243913) (lf 62129454243913)) (node (lf 3490127) (lf 972885278631592004) (lf 3490127) (lf 3490127))) (node (node (lf 10551816850932691550222) (lf 7084360458003596869660) (lf 10551816850932691550222) (lf 10551816850932691550222)) (node (lf 120410416455883) (lf 122605479460884) (lf 120410416455883) (lf 120410416455883)) (node (lf 16846315699) (lf 747678907372978196) (lf 16846315699) (lf 16846315699)) (lf 810727101253836816)) (node (node (lf 1071961176664227982) (lf 918844286823890990) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 51132995624981) (lf 1099000918181838922) (lf 51132995624981) (lf 51132995624981)) (node (lf 139105067245789) (lf 828753594659717158) (lf 139105067245789) (lf 139105067245789)) (lf 119859854393428))))))
set_option maxRecDepth 524288 in
private def p25454 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x5fa331c69102fd004e33180128cbf197c009465b8cb6004a32cc6590025195632a80128ca31944009505b80721b921bcc2e906f10df6174837c87cf0bac1f34407881a101a70cc1af1c3140de169903685c30b44170502985da40a2810c2d32041409e17990269fef06b47fb50598c8a3ee2802c51720093f461788fd09fb716047ed4f9d85ca3e720ffc2d703fd0ef624f83bc860f0bb418344678936119a182c2ed06090e561788394871f0bc41c7438d85e20e321dbc49f076d0ed624f83b48777127c1dd427385aa09ca13bc2d504ed09e616a827887d30bcc1f4505785a60aa2153c2d3054d0fc617983f087d70bcc1f5432f85de0cba21cc49d087110de24e8436886b127421a427185aa09c213ac2d504e90cc61778330865b0bbc196432985de0ca2195c2ef06550e46178839087270bc41c943ef85e60fba218c49d086110ce24e843288df126c237446b893611aa234c49b08d111b624d846c81470bbc051502585e640927fac4e51fe91a4e24e86929f430b547d0505580723dea829c13120a31c84344c75f0d11413e01a82fca09b03dc825cffb05f91a763af869c8e1b1af4393870c8d771d7c35d5049828a0592823c1d103a60054822c4bf0385410e2c782fd1b131b843ac4d7d9afa362234dc1970d35410634187588147013c27d83308143028c050802685fb0b9417e503f899600840ea4e198c8a12a26c0d0350ac129ae53583f7081e102c6e04a6b94d610142008dc294d7378420b8ef2921f29ac147890e8c0b177c246860494d724ac1438a6a87db0bcc1f64d7d9afa360420b8e189afb10142008d7ca07b101477a503b882e101477b45d9827e176481cc3d308b540de2f082a89a07360c0ab8d02a06b14fc29e84d2a067068c24084a89ea33d4456850319882055c62c4f5195aa0f4c56c4c2b9ea2056c0ae8c2a9ea3315c0ab8c3e9e1337dc78484031ea103d6172803501ea3fec17e43ed8b020fb2713c14302c9387e32486029b13362471384031c3d40be5c18c1508062f821f6c0dd07d940b6265802103ad0aae16982aa8d571b2c355430b872e0c2a815cc4702ae30b2814c03b0615409e06983eea04b126c24e83e889f313e427a8636843706f410d502385e6034c1f650218bc20aaa80fc51303763eba170c64b05c1407617983ec921f243c141892aa03702340fc42ad85a60ab280cc2d30bc20ab280bc14502d540568078f168a97152c2a384d285f30b9417c4f17837601b40f84edf9e2e3bfc1a38ede9e2f0d4c19d8f16a0270d4c26d82fca023144c0dd806d1fe207c4807cf8d0ccd403601b80fea017189430d85cc9f0b0ba428b8f85200940260199002a00f0b4c2b98577055140160dd807103e1400e26f82fea003137c28982e5037601b401981f10d460bfa370c71b0dc13ffe2738ffd8076070a341c71b0d053fee37186858d961a12670ccd119c2100465545eb898e13242f54f7189f63dc2315c62b0c4e18940e78279032607fa7fcc64b0c0d3fde32083cf09553fd612b8fe09fe70b9426f82fa9fe301b47d94fef89ba17dc2954fed8d6219ea7f5cfcd0c8e18da7f4c2ef093e12741984fe78252103c07a4fe580e207ba358c7610d613f8e1288fe1806e070a7efc09f01753f767ee8eef09c23d1a7eec4dd09be3bc27edc0dd07e1098616682609fb310f422289489f730b247dc4fd7805e0bea7eac2ef0092029c1984fd3887a11144b14fd1828e050c1c74fcf879e0f0c45146ad859219047de8fc30d9a065e3b786ac830f061c0cb80ba8d1f1d9c3474fcd8bba176c2694fcb8a32153a7e4c2d105c13f1e2ef848d0c0d3f1629b855c9f8714dc0e381f88773127c05383b89f8306bc7dc84ab1f7f1b4c392c7270e493ef616682831f713eee32785db0b2a180a7dcc1af05b505be2c080dd045d05b60b6818102dd3ebe25e8faf0a5529b611e8417018603da3b1c28f050e29b2332c7630cc9125e0a984550bda125a2e7c5e10c6d172e2e7861d0b953ede32486009f6b17d42954fb3805602c403f4fb1897a3ebe39c87610e553eb62ab8fab8a22149a7d4c5130a4d3e9e2fb84b09f4b0bec2958fa38dba1cf63ae873c9f3f17dc2c846a39f3e1a8a32ec65d0eae16427d0c5b7023a09d2378c6f11f3f1d8436c4f9d89c200d420b82fe9f37101406280f68d2716dc08e84348d03068c0bf84a90d221dbc38e452d8e8a1a02294c45d02fe1c443b3869282131bc43b086668207042400c8102896314b425885289f3314442954f97819e03340cd4f958d621d843a843b98a9a0ee2305c49f0a9a0ef2304c6090c36182a7c4c00900063e227c9c49f07711ba638d86e89f231d8437846e585da0c2a329c6530dc93e3e17684e706153dee1768f7a9f1b1d843514f878dce1bca39bc5131f0d0006004800109de0c6232bc6570e6d1ad632e86b49f1700ac0178d3c8dcf195c3734f898a220dea184c2ed06113e1e39c852a9f0b0dec7c1c6610d513e062958f7f8de21d8439c4f7d89ce3c2a7bdc4e306151be606881068cc3198437c46b38d661a963ae86a49ef302e47bbc7230ceb1d2c33a4f75822e046c0134115823204540134f73811a02da7b8c04f03ad3dbe068822e9edb060c0c5816a9ed73dac73b823b1d853dae12082371d253da60c2818d02d532d619c8353069e32d27b3c3cf112d101e1fa84071bc5) (q (ReplayFast.packedGroup 6 0x409e0a682a69f6b117c81341cb843a1c5415c8590839306e40e481cb1f69459e006821ca2cb144c2954aad955a11dc4d351638e8a1cfa8b0c6b10d81457e29686df05fd457615c8a9aa2b7194433d5155a2aa1d0429551598ea2162a8abc75922ab1b847ce515385fe3e8c29351518a2614ac15c90049f3f10142b38f9e8ecf144c3b3514f88ae0df28a4c04122914536041847d1f31452e1b68308a2930e9418c4f8980de0dea000c3a51f123e1c00051478e8219b48964623a22a0b5e354866d222d061e31a86230ac20b5c16881868d5b025c3564187830e084a8a2c6570a15450e0ab9116a28315d480e46e98dd21a5a355c5170d56401289fc6a305f544f67fa85c89217246c141890aa2770d4c3a5513988be0fa289bc66700f544d601982fb219e445a899c015003e0412898c2d305aa0b5c0e8801f046613240e9512f845a08ac264801f03b144b6036807ea257144c395476da23a41043b6511d89b208f488e51298dce195288ec56922392476159891ca24f155c293512580e2145c1be512380de3eca890c06f0105447e15882bf15554476207858ea2371d142c551198e7a1492515c2b11455445e0368082a22b0a74889c5131e2d1c3638690f4a22325fc4be82b31319443e1a384ef221b010418d510b81a60412884c5690b1d441e00c81c2a20b06140c6816495d72bac51682b314412bae15b82bd1529226657583cf07862262575c89f078a2baa881c98114860ae4510457b8afe15ea880c537079a1572852c097214943760d6808f21ba12b287fc1b102d543f60a885e908d542ce0d4805f079642ca87dc0990136009a836d06d05b543e631e8475095542f60d683c5217943de0d683cb095943d62d2811304c543ce29a855a99eb056c0ae8cf4a1e3047421c50938352424a877c47511bd05060d4813481b705040b240d781b6035c0cd50ed8a120d7a53fc10d021e29fa875c145055942e602f90b8a1d3153405383baa1cf138417d8d890b1143960a29020a1c718ec0d683cf08fe42a2870c1a1079e190424090a89eef023c0d083c5213a3ddc05a4123835a02dc33886750cc61c8c09184ac9f7b11140878fbd0959437e348868902591a3634686bca1bb0eb437ec6fd0e45436608990d8a1b7047421b50d98596169410a82610d7f1afc30c50d785e60bc423447018d2a1c0286ac1c50ebd434e344869088db063423650d180fe433e33786e2a19b3da405d50cb889638622f3c5e70559432634486cf05b542c60d1844b01ca42c481950c79f2e04120afc0e502bd4316388871ea18741b482c50c1834a42fe02e80b6a17b023c05a50bb8282050c01350b9821a04d285bc14702d5404e2848061202542d60a29018a16712b4858d051026d42be29590ad8cde1d0a855c16d1fea1822854d09b1fed429e2f086068b5f16bc31b50a58a760eb22bdc57b0c6d428e29d81f6a1431b4c39284aca13f00cc041509d890618f4255509b8e461d2433a871d032e023429b8fc50ebe077c05b473389c60c22214c7330e1610a284cc05f016d425e832855aa12b06b402f844f212712b4848d0510269423e7bb84aca11b065c338508b812e0eba844c5e908dd421e2d28113085141a629a9068a10b023c1d783470ab9420e0878134a103051c236507f8a6a0eb2197c4fb065d41f60c680baa0f704ec23e90798ba6117283bc37f077141d61bf907382a217a42365071863e0eda2afc31f077618b421b45598abe18442ac506f834612aa836c6770da541ae39286aea0d3023c1d650678ca21b62832d05d0959418e34686d2a0c304ec2e99038a0bf12ac82ec7250e99406e29d81f8a02702dc33c855ca007174c22d4fe79fee3f967bb80b69faf1b8434b46ab8d561a627e0c3a107360dfc24a4fbd8cc61c727dac65f0d2d3de61e78f791fed1d3e0bf87348cf319e43a74fa58a820eea7c2c4e1208512f63a284bc9ee715042b04a6d863e10da3bac08f016d1dce31e848309511dc606e858104611dbe1728fa48edb00b47f3476789ba3ed2164c2c91f811d9601790128ec301c47c2430b85e20c2a3afc2cf20350aa616b82a88ebb0b94801474b85ca3f5a393c5171fc91c6e3228fbc8e2b00d45364217837a085a16dc2c905b507de16781f683e306ec0f841ef837607ba36bc1ab1ee50c5e173831686370b9c18d4263859a098a0fcc2cf03f10dee174837a83eb0b3c0fa41ed837607b210ec1bd043908660de821885f70b9417d42f785ca0bda17fc2e505fd0f9617583e486330b9c18c431d85ce0c721f1c2eb07c51a5636b86948dab1b5c36a46bf8dae1afa33cc6d70cf105fe393817e8dff1c9c37f46cb8e4e1c5233bc7270ced1a36393868c80271b2c00946c98d961b22337c6cb0cdd197e38d865e8cdb1c6c33647498e961d2237ec74b0df91bbe3a586ee8d3f1d2c34f47078ebe1c1a385c75f0e151bb63af86ec8eaf1d9c3b247118ece1c42382c7670e091cc63b787308cc71dbc331470f8ede1c3a37dc76f0df51ae63b786b88e8b1d143ab46c58e8a1b1238cc75d0e311bd63ae86f48d871d7436146698eba19a2395c7610e5519463b086508e071d8438146198eea186239ac7730c311cce3b886188e631db430c44bd8e6212f2397c72f09791cb639684bc8e571cac25e46998e6a12f234bc733097905fe34b817e8d2b1a640bf46918d2a) (ReplayFast.packedGroup 6 0x46745be8b7716f62e0426b8511229e3e4439c85fb1f3105fe2748fe917d504fe14e900481d315dc068824f04610256037914c808b445c867875c808703a47fa8b6700863064074919d1822025424e818903222dfc0b2815707f20112049c44b1629010e074804317b6138c8ce8c11033212740c4849f08a60d8c0498b4b180e2fb45bf8039027e30741858b6701762fec05883a5116222ba09fc471180e03a45a5919d1822066424e81890322126c5b3816b017602c40ae883710720f4c41a409381d202545a585c3024e2f32021c0e9008646a45bf803704ae041408180d102a62eec5b38c230066188c5d6404381264794021409389be308a022c44513ad010e074919d1822010c0628ff516fd010e8e08c2505fa1b645cc8bed01d2127421d8703233a3044175849b093e010c58b87fd163a0f9c04983130ada194409f804501d24674608849b093a2c742108095021e127c58b81a916621a5460383a70946186209fc0950936127458e810f093e2c5c0d48b31008a1a5439484a71c320f141e18acf11760844591404580d62d9a021d1c1184a0bf436c8b9917da010c09f91b5012a06a4381865301d2467460882eb16622eb40dd809302fe0f9425b85630ade0c6c5dd83110ada0114294431181d21274238847508ee2c844eb859b216a08c406891b082ff0bac1ee83108087470461282fd0db22e645f680e9233a3044175849f0fee301c0218651175a01b45b3404381d24674608849f093a2c5421083dd012a043c3fb81a905d62cc402183150e5604fc34a817f0e2e14542888c228a2b175c598845d09462eb428a8734973303a424e85c3179a127c0518b9903b62d2a188c49b093e0c4c18886510e56019c1ba850d072a2fea8e0cc2505fa3064371866f012a127424d8445163a47045908475183a12540a991e0a3830254222849d01d2166c52a91c116fe038c4eb849d031206440b4848f160547067fa80e8984b127419991c108a6306232cc56723763e6a074c65916962d9c8e18bdb01d206640c48c07017602c431986210786158445e46f5893a126c1f59025003e13247f4465996962d9c8e18bdb01d206640c4849f180e02ec05888ae81d30bb46128095093a126c8e78b7f01d21014207841501c2304460c8c1d1fb640941f584531776130c00c8363184606f41858b67180e2fb45a58bfb05ce010403783a50cb21bd48b851cf984a066424e8189233e30441fe83f7183a3064229836316ce301c05d8bed169602c445883a523922fea458c49d0936127c45883d31165470e61291c3239e47960198b66a3c7090c2c7413f827e2eb4611900116cd47865d6911716cd477e06880370209473e61291cf0ace138417f86df0e8a16242fb8c22a3bb054c08151cf984a138417f86df0e8a127424d8c1105e63f6c5dd91cf0ad2138411e858ea3b71c2c34851d9821e06a4222863d23af414c25451d58bf614aa8e1c4170802470c5bf465d8cba1b7a8e9c0b1074a22ca8e8c1530105473e8cf8b7ea39b126c4ee84771649472e2bb8230a3930e5c37251c7816220d28d7c5ed092902568d781990312126c04a8c1116ce301c05d8b4b0162207c1e9881aa36b0e9460349578936127c4ab83d312a502565b3849b204a133424f849d07d6008c1ca8bfb05d2132400f8fe917da467c5bf8575184a0fb45dd823d037a02f48da80950bda12540a9803100de03bc33d865100822d2a8e2c43b2345470e8cf8c10a3830d445a551b98786259a04ac095236a46bc3148621093612444a6894907a6304481285750c051b9624d849f071e0e3400b84c10dc925a61e1894e812b46d43198621093e25a45bf8095091e301c2b0895b23522f6c1cb8b6717f646e40ab88d4a3730e945f691af087a0f0c1df8c1906c6250a4adc49f12a60f0c4b04095980e127c4ad86330c420f0c2b0896a8127024c04a865092d346bc24d919f182246e44b483d312c546e68da848f0206166c31486210c0546d68da8c1d093611d48dc51b5983a126c8db91b512d146fe24e849b233146f624e849b093e0ca419584c7003a0e528ddd0410b2146de31486210c0d236e46d8477090625a2492c49b236e24d449282b312d146e623f895ea36f11d48dac47312c546ce2bb859ea36306240c88168a147025c85151af8c6618842b08c0712ab127424f8955078625928d6c1a32357417425540f19ff603c28d4c417080630948ce8c10a34f19041e78ff720bb41742ae51a58cd219628d1c6210c5e171a8d0c49d0936158c2b38b6101a60fc28cfc49d0936466a806c0d1201946762ba9024a337034c1f5519985e63f6a8cbcb5b01462d4a8cac9dd13b311d44ec51938bd205441565153857e0ae448d50ef89be454a197c04f065d236e87788daa32319342e645cf8c92173a7f6cfed043941f60c0907ca29f01bc8a7518f843a1acc889518d81ee14b4335518b89ba45ba8c4c64d0b8e18b42b051879f62449a8c0c3d108e246028c2c24302ae3e6a8c1c5df08cd46062338457160945fe2d58430a2fb19342b0405380a601ea8bdc0b10109002e005807aa2f301bc03f51778922051c24c51758b56114a8b8c06f22e145ce277834700820c628b8c51106f545262778347229145be1218f9f02ae1d643418f9aa2db09940eb516b8bc2180a8b4c265045d43c62db90f09f0301bc2888f8106f5))) (q (q (ReplayFast.packedGroup 6 0x2eac5d385f507fa155c59344ed80862e0427684d90bad13b602180011702467c6098baf09da14e424d849f0ada0e3428686e517be00cc29486d905fa10042ebcff5185114a60dd85288adb00045c0856d0066175a2b6c04300022e04276856d05f6175e5ef8397183e2ebc31486210312064424d8ff51ffe30a4300824b055a05ac5df829d0bf22ab22b6cb81233e304c36f87450ada0e5c60f8ff51ffe30a411a856707fa163a2b6cb8117be1b648cf8c1305d62ebc0dd84ed0a72126c24f8ff51852159c200872b0a1a0e54011856d046a410a2b6c6e30cde00dc07f4539893a127c27884ef085114a61758f8d0e563c5c2b7856705362efc0748c2889db0ccc8de8bef067e302226ac6e30cde44b207fd11702a603fa1efc15d01050c4624e849b09a90326065821c807b0bfc008d0cf0105002624d8528800f0ccc2ab850a800300f402183df09ae467c7fa800117ea03242764001802200f41ef851100de467c00380090002010c26b849b062214a637186dd0cde1cf4041852b02a646ba004c04309ae2f442108bd505d23fd45f085670011145614e918e801300245d044ed85d63fd45ff8ba50ace00262fb901e800f00041ef919f008618cc0cc8621093a062424d85610176001c0048bf517e6155c05884d5917a230c1e988c08013135c3148621093601bc288800909aa14ac3a0866d0106054c24a8fff04ae180a26ac4e7093617b424a81530bee302c12b859f0aee2e9c3118bb6801301bc26b8fad215a3eca003c4d716822d0c7d687390e823e443369171078a45e2000c02b168200ac01983df0a220024003804309ae467c000842117aa3fd45f085670bee3eba000c0290086188431784e71fc60c245a18001167e0d8c2e643df87be13540198fff17bd13565a684ed17fa0f7c03782e909aa1b64371866f006e14548e881068a2b02f40688651037a2efa26ac3df006e3fd40e18fff09aa0c445ef43df84a20f7a276c49d093e010401f842997de028c5cd43df84ae0e66310862f0b91000619f800086e70bec1a9834b16850c46310849d0c5e0bec2e3833308a505560d7864505b63efc70c40c7a19e0bea01ecb77007a010c0aa8b79074a0cfc5c084d70aae45c48a286f2812b0d4c59a403d8086127c24e83108023010c24e849f007a00445be8b77012a031c188cb7501462db40ef8b34818f2e0c5be8b730822136401982ff0db23e4403780c706f20e945bc40c78822136401982ff0dbe1d1424e849b08ae2dec1798fdb018e2dc20aac49d093e13c42778b6d01462dd2063c56907bd025602186210c5e171c04a8b7b08ae06640c4849b16f2055459a80bb06b2031a0aacb790332062424d849f06c62dd459a80bb23a50256176806f05d2127424d8fdb16e240941f581bd099202f400f8fe9166a2dd45bc802b074a010432a86e722e5004601e81990312126c24f83110022467c04a91a307320d8c05d815518022f9c5a283a5016222bc23988b282ab00f41888011012a468c1cc815507fa0dca1ccc49d08a50dce605819903120d8c5f880bb169e0e9405888b082ab00f4188809508ae06640c4849b093e2c5c4af80bb11760f1402e8b42818f02c444e4095a33e2fd45ff83fd0c5218843008bfd073a17d45844011862200f40218373233e004417284db0066031c04a8bf517fe0fec2b382ff0db2032439581bb1749032624e849f09e213bc5c780a317c50256019804309b60b948cf806f02aa305406484110eca1b6437186dd1f2219bc39e837d012a304a0aac03307f6453c37882fe8193467c5a240c7862200f41b980110086467c0638bf5182a01bc5a2919f019202c460040c9882200cc26d82ff0dc619bc0ae807c818f12e4188803d06e60044019804309b6127424f83fb05fe1b6437187030cde10a45978bff16820d4c28a83e7001a031c06484ed0a72077c5c780a30732055429480ad00fd14a638083ac82ab00cc0aa80af00f90e660cc818901620e6405d8369112d13b624d849f09d9145601984db07f60bfc36f8745097211d42c444ffa1a604ba276c39915fd10a601e8511085230a2251c3c5011e06b484780b6885300f4188837300220fec25c80330086136c17f86df0e8a0f7a008c01117a1108624e849f09e213bc1f1cb8b01462f3a008cbe1233e2f54021843b09b20ff422b856705d22cb421083e307ce004408884a3229e1bdc33087450d2e162427584ed09de17bc2f98428894714445ef44218e061d441efc5f90b110dce01e91a2862b127424f8b9501462fa2189c49d093e2e740518bf086230e748cf8c0f008618cc310849d0936307c60285610aae2c3c58683d3160d05fe24e849f09e213bc5cb80a317d500f60218311062a128c2108bd9073200cc02184db233a303c03782e9093a126c24f84ff16062c1457d87f305fe0f741ef83730db21944395803d062605fa27fc03300864674607806f0c66188424e8c1f09fe0f4c28a8561161914562ab8c0489ff144426d82e9093a126c3fa8b0b06fa0f547c886610db21ce434b82fb09fe149a210c4a300de467431483990a2a136c0198529084230041a582fb0dc619bc24080828a530fec8c04515a33a18a40c4819109362f5422b9181090205ac4e544a3a33a2fd45fc8bd107f60e64210c1890322126c582847702d6271a1d3c4a118010c561ce90548623) (ReplayFast.packedGroup 6 0x126c24f82f307a23f6c13c8b91233a40941f58399099a008c13d8395171e0e9458a8a830b4a044c38684268baf127424d80c501862e4c8cc8b868adb00d404a453996a62e6c0008373062612748e2919d1726198420f8b910aae2c7a1b9c3730a7215b406f849d09360e642f78417205e175c5ce45ef893a126c5c58bd50baf0fac8128019003e13242618767038515b629c8373233a2f542b68bc703c22d122b6d19d081a170c606453986e60c4c20183f917ae1456186849d08530da4229437386e6467406f818903221bdc7ff859b07e205a42148bcb03c22d22214c49b07fe236c5a28127178d0fc60c483e38322126c0b2849486e70c4c1b983e3080a10a46078b97204a0fc41cc442981be18a431081890322126c0b284218c0612521f1c633033218840c4849f169e30848e48b6b01762ffc6148561181602c41d2855711690dce310862f082a0ffc5ce8c15204a13243f985c886270c4c26b8428862b090c3974313812a0dcc18a83130de20f8a189c095171a15b4310862f09362f9433083130a2a049c4aa85c9233a175c1e991b912ad0c4e7ff8253062610142eb902507e313243f9431586e602542b6831509da19845f282ed07e2256c09385150b860c4c7ff8539048609142c785ef08421d42276c4e70076452a18ac373012a15b41f1835309da0c541b58129127d13b62b68353012a00b4310862f0d2e0c4c2e484ed046a091482185690bdd13b612190430f8214e21b9c095093a127c276831309ca0dcc2f9801500760cac19986f48be70254276831309ca0dcc2b685f307c60d4c37ac6970de91c0612981c28d2f1a5c2b646f58ada0c54094836f127d17ce24f849d014615b4319862106120d8c18a8b91025215844ad43738dea175c2f98403062a0dcc1f144ed8dea175c2b68095005a10a48b784ec8dcb139c1b9c03b06e510a624e849f08510f8e24e849f07c51a5e2e1870087e3031406183f10bae16042f745f3881e0fe434b43f1893a126c05e80c507e2175a29cc49d0936159c2b485d71fb617ba210c6b1043a0a745d143e589e213bc2b683e5046a13a4210843b0be60d6c04a8fff025214e47f4836b127d14e6310862f002a070c27285c6895f0994117801f22d9108604a84ef09e21c5c18986e508420d4c01784af096a105c17e86dd0e7a140429385388ebb015c32845ef893a127c2f7471789de13c418a85c309de13c4380c1e10a291b961f28589846a3ffa1f2c4ef09e215b404a802d09de13c4380831309d20f9418a86e508421d745c685890fe6175c38b87410d06461427647f39ffe127424d83eb003e1d9e14981d68e2f1c0438b475d893a127c1b183288e5f056c2fc86588e2f13bc2788313096a3fbc29c470189de13c41f283150b86162237bc2531ffd1b9627784f1012a1b94378c41708061a5e34b83128dcb162427784f107ca0c5437285c306251b9604a8035095e12dc281904287cb18bc21d86210b8e13bc27883e50d2f46742eb43e58d2e0f942718ffc8d2f094c2c446618c6618842b043e588420d3c2f983e5012917d688c86dc87cb12bc25b80c5006a03d417e86d90e0611141f245f389de13c42fa85f3062517d620780948be713bc278919d0bae0fe400084ec8bdf2ed40518b868b1313c427785890a29175e24e849f1726028c5f3458983c215b624e849f167e028c59b4515893a127c5e280a3171113b624e849f232d0c4625f8fe282ff0d0c19c8bd6812b00045a8817f008602545ad84ef16d2135c5b48b6b0bee46848cf8b6105d6407c5aa417f8a520c4204ac31116d2010c04a849f093a028c5a984d7233e2d841758037234213b428a875102fd145627880e916a913b620083f716b22d8c273837386c60c22188c6210c5e44f207fc1ad1ef103a60dd84d7225502562948b6a8013034412582310986070a000c001008613b407480ff16de135c8e48b730066025400482fa81ff03a45b784ed16fa03fc5c187670e8219b45bc8ff1166903fe02184ed01d218cc0cc8621031246745bd856116f22cd405d855701620c42074c04309da000428a80ff233e15b4074858906e62ea22c4c5671fea0dcc5d840e9a33e18a40c88bd50ace15bc5f08bb3055a03a22b6d19f09ae15b45d0842117aa06ec28982eb230e2f4a2b6c56d06e700cc26b83730013144c0368033001115b626b856d233e2ea4172840120121b7c3a2817f8bee162207fc5150086135c07f8bab17420b948cf8ba907f6402436f87450ada159c0bf456d9fea2ec20bfc5f50b1103fe28a8043233e15b407f8ff517c103fe0218515233e15b42eb851309ae0b9401980ff02fe158c2f78c1507f615bc8008bc10536034412582308bdf139412b91b70b3d175e02184f109de3fd4189417f80660b9428981bb0e5e1cac7d786690db2445c242900881ff06ec01b80430936127c0bf8c2109ca095c8db859f0ac6133439783950cd2008c07f456d8a2606ec26b85d705ca15b40bf8c0f0802159c7eb90088baf144c0dd84d717aa10845ec82eb0bea159c7d7456d85ca10443b38fa3201114a62728fe28a2b3fd48cf80430c6618a431081890322126c8e486010ac23ffc11a824b055a05ac28a85290376144c2b68c0f177217dc14e8aac8adb135c17585671fde17dc39f8faf0e8a05fc1fe85908a2b2ec460a8bc10ade032c28a45299752)) (q (ReplayFast.packedGroup 6 0x262c1588a2897b70aec15789a497b30aec15e89e297ab14641c84bd380920cb25e8c33106d92f3e0c58274979b0d4c61e4bcb804604025e4c44b09022e42340c47702761a025e3c3c312792f160e390f4976f18f45db4bc3835a0f14256454f899213342a74bbfa2c20b125ddc27504e604640ea4bb9821a2e8a5dbc1a9089603ac23f91d6976b41442544baf863e10c22a4c21f05550f962a483e4975b120407284a720a204ba5d4cde707ea372259fc10d03520a0459f411b886a10c408d832c974f0bcc1778430974b0bd41cd4ba3889606a4072905320652e7e7ba843696fb10dc5be84308fe704343f94b9d81d603944b64b9b835204345c84b9989ce13947874b97a34a020a5cac7210e0e10625c9c023003e02a25c8d053094d2e3e10f8fa0971b39941a98e4c9717047413c4b898226109a5c3cb89170e262a5c4c0e301ca29625c3c0eb13b52e1614a85c8970730e46af83531a791afe16685a50d7e43d25c0c63d08fe12a25bfc3d3084d2df608b83ee96f704348494b798c8212b25bbc36908a2028a5a1cedf16852dd62228b1e96e33e5c08f4b418c8a2d025b7c5fb0bee3b525b6c15102920fba5b3c11d04ed2d7e2008e6096af113c87b4b5381c604b209bc10d025904ce09b817302652d4652883c510d12d363b88278969712243004b49809e07525a3c3bf15912d161e28ac8951f043c0868a8e9687335c65a8ca89683113c8494b3f81c62cde82984ac826303ac0984b319aee33dc11e8d288e4f3e343934085887612b2040c08500060202597d15b01ed2cb60d88164963b15a4061821c801b03dc0068082962f030c0ac43f1879a0fc232cc4050cb11aae17486aa962b06a47de476f89be1dba3f9c44f0fe506662398198862b0ffc18a43df80da0f7a587c2431f3d2c2e015917a95ff135c8934aad889e42ca541c3c521b9272e0d290b88d2f0f2c84a46618d2e19822ebc1a30bad173e16985ce930f00c48c2495b80660bfa4abc4df1f31255626b8fac924b11ec83048db859e3f0a461c1a3213922ee17290088ecb0b943b2472783761c9a45ac0df012922ce04f8fa49163136c89d48a380da144c0f7489d88be0e4a44cc47321951ff60d890cc8fef16dc86d47f589561bf41d7472f8e5e22623f9c063050e05023e0c04d0655059e0c5818302cd1e7628c83948e5f0f2c1e483bf11691c5e279832c8e1b01240cd470187960efc45146f587960f2445546eb8dd61124227881a8de3112422789528dd72054225889a868f0d1c57a844b12890d1e224844f12c50d060d8809b03350cfe375833f0d2e0d1c1a0433f8dd61984652833f19591bae37886970dd60d02378c66119411bae34b83591db90d061a08eec8d2f0d341a9833b1e250d061ac83411dc119863308cc9067232ca330c34b066a32da319c57b046117ce0d381308bdf0bbc27d8fcc8baf11dc254456d8f3a134a2a2c44b090237aa29cc5390a8a28cc07189308a8b03b407288fa8a73233c4bf80eb135d128615782b1130d0fc629a808f0da61b4433b86ff0e92421405b43e58a8a134a164c64505910e9e04783c70a6a0eba03ac07508c60e4a1ccc6470b8d0dce0d88fde868706cc7e4421b8a6a469a0ccc43d0bb24314253417f8e521b5482c416989ce40a20acc569043500061898189032205a40bf819916c6000406f83730686059c0008c1702b218cc310849f13a2300c2b083c313b50d0e3198621093e47245fb8c1b0ac20e64601419982fe467418986330c42127c0cc834316c2303c00091c906e62fd4609856118020e661d2855716310d0e18981690686107c186849d012a0dcc1b68aee83330c4c1cc83f3083e11c424e8189032206644eb816701be00042508b5e833311dc0cc4399a33a0e9a0ccc49d0936107c1f98b1c82ff05fc04a4195818a030c5dc417f832a0dcc0b4831302fe136c01a82fd0dc619bc34286d9061a12741b58399233a06642228aee833305a45a38c0d024e2f241b9819907ba094c00c85390aee45a21ccc16906260c341b5837302fe24fa0cac195233a2f520cac095062605a45eb841f06e605fc24e8aef06260c341b2416987ca06643148189032202547fa837302d22cf40f08bc304a60e640b28b5917660aac0ab823917420a744be41699fea025431481950c4206240c8862f1ffe1bdc1268fc904ea0aac2cd83f102d215b40f08b49124a056c14389948adb126c5e5815b232914e635880c5006a14e42b78239043a03dc14e815716a914e601a8b5722862e7a28ac577055a08c21f2c31305ea14521eec4e50e010e661248629032215dc13282ad04590dde58c83c51179066604a85d703322e2c26d837306260ce41bb80f507ba2e7429c8b95032a18bc2e18b8904ee09fc48a437787322e4c1bb856f170e0f745ce83730a722e540ca862f07ca170c5c48277050e093450d43e587ba2e7429c8b950b860a345c4437786e60c4c0cc8b8b067215b426d82fd06ee1b621eec373062606645c583390ada136c17e86df0e8a0e645c9856723c50dde18982e707ca2e140748b9a83330e645c985d706e60c4c59b8b91005a06645c7837709ae2e6a0cccb91166e037c0cc8189032247245cb816716a602ec0ac91c686ef010417383e5093a126c24f83a50fee2c5458b917307ba1bac373801306ee1cb21ccc3730a720c4c0ca849d0c5e) (ReplayFast.packedGroup 6 0x258c31d83cf035a3fdc901d09b040223ba80bd19f120647f44b181b3202e0adc49052018c9e0d0a8f5c64f23d547fe105881aa3fb42ac4a4508d838e023429b875f211a02da10cc569053a08628fdc2950b5a1732758c44f095936be7588daea3f3304c87851f7826643260d390c896e32dc40cd40c78696031a867d0cf010147d626f84db09c23d928f9c0331fe5031e06380809e971fdc5a48b66983f16b413a43078076139c1834c058062055c0414bab85722a5a5d4cba91bde3c042018f4a97532ea420683f91df12d964e3848316112bfe04a8043180a307c5d58b6502ae144c0188aff23e342b488b51ef837601b4328430980760c228f6c6dd0e7a3ea27dfd0d10e953a5e20f910e87cf159c1f347118e2236b42008da28e23105c2018e968e13456c7df8fa488f311e42ec414f8e221c220a5c14f029547ae14a834288670c7c21951e782a242241f691e6a3d305448f3c5e9055529b62d5845114d90c1627183048297052c0134433886610c40c9862d077547962d58434a3c7187c2e3446d876a0edc313846ca113054484451e1813e0eea5e5c0171795475e215845f113a13341f451d384062d228e8c54122f9473e32685ab0b8d472600f810097a70ecc5e951c7896a142a8e2c7391f31470e39c8feea383091c08151bd891e18221bec51106f9429632084aa8a4b17dc26e85249823025c8524adf98220f1456f51b98b2a16641f244fb85aa16b431b404f809e13ea8dac5ab0b9146c647e805d10b913ee27d832ca35f018c030880ca35b15ec116489780ba23422bcc57d0af218da2b9c93b00ba225a2b8c5730ae218da8d5c4e50b3d46a62e984790bf9468e07d80fd0141406e04b901a9ef3190c0d783c91ef146862d485a709a5418e1479062a33f193c14b8342a32f14d41e3855aa0db06ac836518b8b560c7c53681930775461e0d5805d20db41b405b506380ba05048319058a30b0c7c1b65065a0ca3f128c0d0631f490c8e2ef85db0c4a11441cc859916fa0c8c7e6517b8c960a5c789413780ba04da8adc64122b545be3238600a2c30c7c874515b835a0f3c256514f896242b4040514d8b2a0e6238cc5ab086d121e20a8f9d0e32121a8a5c4e10e2a15a48dd51458a6e0234809514389ee18da89ec4c1072944ae575912a8613139c1844f5387f610447a9513b856e0af454d512b95760abc55250a58a76429407c81f8a24f3c141ff8ef6a10b42147864bfd830a06345968bfd01fa43ea88cc51b071943de313861b0ac12d3608e87f70d262d245a650dd8b36182207cc6ff0d5d03ce0008042800b03e400280f2a1b719048d650b385de42ca54cc9ad15320ae456550d38566278a866c6410c7a2b724efc48108e6277a865c5090ab12c3e26e8b0ea17300c48c5500d84964032845c53b21152d9e2db8b66969313ec5a45013879a404a855c48f21553ece7d98b78a16713cc26942f79f460bda26ac4d505f542be0f4869d0d9d428628c838ca13b0f241df8b008d3f1a7c3455097863e1fda38cc7190db942562028d3ea10b3d4c2018dfaa0c319bc3a184b0a0a7189c30f905289eb13d40e94b7596ea258421e896496eb112c5ba505f94e60a1c49b505d8c82417c2ad505582ae188a829c59b0c0538f628885131c7938be62081dd185931b67178ce303ba31b2717c1e103b638ba5e4c1a301ca2f225c8c1a91721414661883531a5d410e5e389429f3f3e7c5714cd588220fec66a5033836a0b826d9cb0707862bea6d7cdaf1b7610046d95029818a100c07a4ec989ea0752758ceb1082e100c7644eb19d6210147535025a04a313c629840118b94096812841708063352812ccb1080a329a804c5670b21400657983c315cd3afe495844b1569388632091aa9c1f383c0f081db1c41383e75f81df1c1d3ff675f8e0f03be32527f4cea5192a0d4c75f4f759b8e0d3462c4b8d971a31cc63c834b18e92e365c683591ee93f6e26b84df1dfd1c5e1d88fca87eb0fd42058cd482371c5c08d801f07dd3f0e01a84171f09304e2c08c129f7b144c03690af00fd3ece320905c9f5b2c1c24089cc9bc7271c22588d2823718b4279811b17d92d1e6f184011b892ace5a38ab315712d1e1e48b469f4b190c16d4f9f87862b7a7bcd0a120b13dd61a68e5495670f0c5594f398c82425a2a2c0e50a89057e0cf815e9e2f1c2c2124f138b361722770c183032602ea76fc2ef05da0d9a76ac5d3027611f422d4e61984222526f3c2b7152d32de43083bf10b932d61e28ab298532254160885a984b1dc48784c19857a3062610cc21105a0ae443d4c23856a0adc4db4c2185660afc4154c1d88ea26ca60dc1af0959306615b8a9e8eaf1d5c2fe4c1781d6161c20c4c1381ba0fba608c701112d303e313862d179f087c5e782aa98170f3c5614c0998120af415f8826981320f415d886a980f189c30f860298070efc45b4c01856e26725ffc2210b0503262b480c897fb03ec0b24bc787922f1a5fdc2b515292fe6159899e81a7034c0804bf7856626725fac4f306612f6e04f83b681372f6c51c8a9f056a26d2028c09b00a12fce0d781a30352233a5f8cadd058226d2578c47709022bc25f7ccc51dd20d4c79c4bed89e60ca25f5c2391cf12fa656e8be7936a0ae454f4be5936e11dc56d4b9f974e2e7a4d3c2af05760af44d34be395860f0c55e4bdb97b6)))) (q (q (ReplayFast.packedGroup 6 0x46d422985ca804b009410587a0804b10fc01280e88f1b191c789402584f600943c687a1851e1f6a3c6c2d909ff193c233878c8273060c7e4402584f60a3c23387db240200943db87a108a210fc3fd82870f921f3c3c087cd0f6a1e94087805d011a04e407284fe8f47023c1e28fe517851e863d0903f04f60a3c3ed864f041a0a1c1a18fc90ff6060c3bd87b50f9641943e847a1851e119a012c28f00491e367e48183207e1dea012c27b08ce1f6c3278343004a3f240c18287207e1f343bdc5ad04ed115e1e588a283b318f4254402584f6314c3ed864f08ce0bcc1789089004a008417684cb003604043d18fc9174e12540c1845701ca371477e923303b207746c24457887e009400d810118a60bcc17890890fb6125422b864f1f9206d40ce84670f661e843d7878d0ef62e0422887210e3a1eb4385819707a6043c21386170b4a1d7c3d281c504e11e8e13d8c5305e60bc484482ef0f7a43c414687c70f461f147a487c28f7b134413d8c53098a167c012801b0202119c01082ed09960bcc11781d91afa1ef4140825d0f461c440728d9a8f7b09ec62987d30f4a0b043de4c538fb6193c2f08fc903020ab25d3c47309021eba3c6c025003604043c64b37834e3e92515cd3d14563562535c3d3171116862d0910e945710046b1417f82fe306a4d3c1a9166d1eae1e187aa91471e241e283cf0fd62e9c3f847f9877e0f243fc47b785960b3c3db47fb833e06943bd47ed835a3f923cdc50907923f1209ec13d20051d5e3ab871e8f0f09fc5e2456f87f23bd21f9c3f31b81111e17782f107862f6c3f5421d8ade087221fc7870ff6111c3cb843f0f35111e22084470fd91fee21d8ede8f0f10ec3c387fb0876134426284cf099615b42268edf0fdd200e02e908c8f53064431b445785da0bcc22b8c5307fe104c779445785da0bc41798dc31ba237846f5845707f61ea23ffc5ad04e50876065829d043a1acc80247d5828a0a9a3d4c7ff0faa435c3d488028eef28ac4d347278c7a1a02171c3cf213503a617682ef168603a2138c21f04e609c4312901681d348d47a68edf01d240b417187271c52076c735472783c2077c5358e1085c73b7c6338cd703ba29ac64b40e9a46a03a41718cd709b60774633903f03e630f466c8c77006644fc45142e39e9a0a4c64b40e99dbe48d47a6802f0eee0b8c17782f30e4e39ac5358ec51d6634cc7678e4109de01b445886d907c203a2535c4c51fc6094c53587ec9cd73b643f6472785da0bc40f081db1cd63ca47ac8e291fb61d2c81f86d903e61c9a91acf4d1dbe0bb465492351d52078477f52358f2e01743c48293246948e610787f0a46b0bb43e5902d1c36071c10187b89e9b131400d81c29e07137c3a54df1834e0a3c7d24a6b85da0bcc5358f031be2100c7a651838c4a180a05ac1ad01691f6e3ed82ed05e20e6a862c1ad079e41727a4c483034618f421e8925218a12a25d3c2ef05e248d2233c20308cd1fa61e1905c8fcf114c8ba84388fcb043c22290928fbf06047e447dd83660b82233c20108cd1f5617882f323051eae29a8f388f53120c23f87aa8f1b1eac3c687a88f2b11443c3c5ab174d119e1028466822304441eb842688cf48dc3ee87e70a6a1e1c04782ed05de119c3f4863b0f2a404c1b487d488cf1e1c7a487e7246e1f741e3808f08cd1e560d2879488cf119c3f281ad016e19d43918ff708e61f7a233c2f105e6177c23384890fb548de2a682ef05e2029c1de4f498f0e01743ca4efd9e9e100c6f94cd185de32ae176833e98af0bbc17885410779314e17682f31e923bf42018dea8f1b1e34176877b00be314c6688cab0806315a668c3ff07f6313a629c2ed05e6314c6688413194d435e0a390d6a46b15041da460b814e182a919c21f183d48c62be83e8a39f11448e7522f821e1a2438585f307fe1092515c2bf12b5269e4ad89a7145548b61498b8ea457177c1f74f379bbe100c79b52298c8e114c2e652278aea167a41cc3cf107148965c388dd01da241a911c9db15a20afc59352218b5a434e32385cc97d3117c24a4aaf97d2434c4d282bf155d434e15890d2a43f1cf4258521d822e479290dc57507dd4866316861f0b99485e2ca859909a547ee32791faa42b24e415b891a95430b045504defa42a37bc2058dfca42b103420b8f5ca42700cc17d50d1917600cc86843318662131c1ca52118972087217bc2f70961483e0ab80809db33b64908920f04a63b342068db6a423102c20b8deca41f37ec2068f5a9db3094412b8ed8a41b00d417d4ed99d9a102c76c495f83e62d22498c95f1261459e14e916703e1482e1e28958a41315045fa52078c8e180c3128398a1db0f245bc87210dda43b2832c5090c820f242279064a1db0f24876504ba09600125c5c5b717150b5e16b911287c3010417586530ca20f8488752038a3611841c951ff8af20fba888c343042530962ba845f07dd266e6128fa092b744444d38c23133516be208895a8abf12742d7417583f6075205cc09f1dc2157a059c0b302ea02e234ac2cd021a1a524b4c969128d405e0c582aa8e0b12a420d87050e3d117625590c508b9257e8ff820b10360f3c80b88d70342257c85286412405257e327901711ae120c4b1847108ee257c2ef8606a40b17847fc5017a02e47fe1068960a3fb12fc264859ea02f405c23891ff23fa) (q (ReplayFast.packedGroup 6 0x15e228ac0010ae113ee00084fa868300041a044f98002173a25ac0010af5035e00080d6893f000427c449d80021ec224dc0011f2d10860008636833700040cd43e3887a24ca1bdc001009a0cb2198c4b506f50cae25c85908627155c7d442f9841e1e7a0cac20f10b906464988963056624820c4c43d0896250204acaef088a24fa021c43b0b99000631080950c5e1724000804281e710f448240018002077c04a800103ba2cea04ac095116a170c2104095916a062453580950086188431785c704a646741ee8015002e00641958191032a145418980f3093a126c24f82f911660f8c36c81570662194c5998b5b16c63a5c5b0451597662f7c5ac905517410f8e07984db05f222cc36c86dd02ae3e3439e8b6916aa45445ae41918c52064428a432b8086127424f83330f8e0cac5a14189916a18a431086f70c06062440083e315fd10860c4819102ca200457f86290c42126c21047c7869e269a189c40d160903ce5888b3501e646748df8bc081e72cd45888313178203cc59c43138c5206441568b35046a2cf47ff80950062010c45a87c7182a2ec45a78be1205e0bac06281bb00da0c4c8338764967b18a40c882ad166a2dac3e3c23509ca1f1a59ac24301292b7e56f81c2962308e404a40f38086077c0794b058806303256fc01503a929ae5358035005e2cd2535cb73005a2cf24ecc28d051224aa4d3cbd706b62cf246dc035209522ce01a80f71ff60be2451c0b11f7d201e2c884b91fdd201611e914a8fdf1fbc4e14801900211c48db48019002201c40291cc900f11cc24d848108fe2782402c8010936120c4ec480188e206240c8816a8ff73f644a5844b16051fc63f8847f08e62c423fcc10f134d1fc6584847516090c4e01f804106251a5e31e86968fdf2fdc4d447eba2a6233415988ce855716945c4413985220aac5e782750c3604e23f4c64f0272307a300c59b0c8e177c3004093888a0f0c04947df8b3a165c269424f81a2093c08247db8ad213742fb85130b221d447c686b122cd1f4e6f584071b891cde320855c8e1b02343e745e9a24a3e4439b404d809a1c322a4c64120dd05460a885e90a911f465a483b9009d1f3e1e781ad1fcd1ba637483188f9b177c30147cb8c5a187c2e447c98072442a3e3d10723951f162799142829f053c3d1401b8036485a0a5c01b02951f0e00d90ba8f7b006c5fe432380360c8a3ddc01b23411ee600d91a28f6f006c8dc43e580360f923dac01b21f5152e00d854a8f67006c81a47b180363faa3d7c01b1f99045600d8114804f006c01344d38036134a098c44b02611eb632485608ef31de41cd47a98b5611448c8418f831e1ea23c0c44b0f011dde16c87768f4b06a47584219847608623d0c1a920c91c260d787088f3f1c0456f479988a2462a3cbc29324651e563228c1a8b5f13842d7478b8b4e45323c4c6452199028600d80a08f03067c5d646ab83761aaa3bec2af18451de61d0848b07291c6e2ef8ff88daf051c24590fe8d3740147c691c48bb300cc88b45b9836642da0f4c1c711b61a6c0f4456d835e1fa2012c1ab0c8600922a3c1ab1f4914ee0c981fe89ff0a3c8c3414f829e176227ec1a500ba04b2268c54703fd133e0d4844b09590aae312861d0fbe0aaa265c0e501d6260a262c42b065d119e00d864d1b01115e2dc85bf0c6d111e20984031d8d10fe1e78862867b18b48f143398b5213f2078c035018a03c417e433796860cf419c8349066e32ca1f8c2bd139d0d160ef8d7c867b0ce4650833d19490ce61a2835706a23b7219ac5f705e7144c178c02f0edd0bbe15c8a3a85db0bb415e82bb13b90bb652d82bf1309082683e8164804b0fc47d2401b8f420824012801b08ce1f6c81f8f4d052e3ff200dc7a1003500860d391810be5006e00d8025087e3de401083348423138417e42098412008400d42098792006a010c4471145006e3d0845700360bcc178802119a20bbc3e58789116608243f587b9012e14ec0e381f9032e1b3438d40218fb60084108878880431f6c23380210996075c17682ef04221e043be81c718c631ac19c8c6088af115c3f8801b0f160bc43e882f30f3e043426286d70fb5131600d820b0f15115e17887d105e6009421f8795100a1e7c2d2811302821a1c34486b90d9e098c0e387bb0e36119a00dc7a105e2006c66887ca8037008417982f10996075c0128cd10fe2006c62f81c7040a1ee200dc01b098a115c3ed82970385115e0558456866b009421f817e85e71e84179430fa0d6129a179c2f319a248e2179c33509a21e5a178c2f1098a006c14981c282ff19140bf42f185de0bcc8788025087e13fc178879f100a043c400864502aa2e8c23884730f62435c40342f189fe083c187877b207e48dc17782f321e21e8417884cf00c613460308778899f009417682ef0f4a323a178c7970fde043c178430f85de0bcc878802509a2131426784cb0216064c62b87a105e215b43bc87990f2e018418742f1834e0bc419ac06300ba1e22178c025087e0bb417782f1191e324464981350d1619d419a87eb074a1dd43c446d7804a0bbc17886d716810c3e1878c908f4b0cd464844ff89fe1f6a19ac33519291e8e2d28a6a804b0bbc65580248daf2f6c3fc44578f1206ac21f84570c8a12b43d187230fd619d491b86d70f71009601287970f430bb4177836881d3) (ReplayFast.packedGroup 6 0x16ac8298647064610827f4c4510fed3f9e563844b125d2bf62228b0d07862bf219cc339093904ce22581329fa703b407588d29e9b48242b043f187e228bc4c182bf149922be1e188ae87e30fc456282c113550fc615d83f096433f4c5904edf86420e04269446f83163b7a0a5c14b08dd39ae7a683cf24151476316851c980723141e28b1a8f8b00d482640d581aa39aa2d9c5b30f8a10546014fd98b5a171a7e7c44514190ce60e783389f3f3e7c7e74f7995423de27e7c8ff051e28ba650c0d901aa328411645198a320e4a486c28d051209fc4864fcd8c8e17227e2ca331f7f0a3c4814a3f927e28fc07189bc9f6324bc1e1893688d712641f6846a9f3f0a34144892c9f2f167c5e7c54f0a29146628c8bce9efb0f245704bc7a0862f1c1df89589ec70e5c7bd4e9787ca47825dac1551465146e28c851b17650fae22f83ea96b3144c5ac4b019f9e22ac1e28b00949742747cf4a45948a0f0c5254b5196a20f3c1e18860826704cc0d48bb493b3276474b8a2c9e9b20841e188189e531a2427e4f1385120a3449848af879e22ba6f5c817079e253a6ecca4b079e217a6b4cd5d02ae37625eac28f050624622f2cbd507220e3c2f285c0984b35a40ab8dea891b12340b64bd78bf605748a74aa1889e2a8221bc6250c36171a08bc4370862045c612400d82ae0032538cbd70741245648a8a71050e24c254ac2bf15293c2645283cf160d3bee4d089dd056626ba46bc9d7088a235a4e9c9d3078a20ea77ac3e50775135601984d49de727341e189c49dbf060c0b248a3869a228a189c4d706251fe622287f88fb708ec3ed40f1880603c2098c1a902613b762ed922a95df113c5774801806a2002402c0990175178e20b8804808b00cc0224009806e0022112c5e304491dce0d187728fd30a543f44ed9878e41a2119c57f04652d360178fbe8977110491743e189760f822b6c5350ad9031e26d80c68b6f16dc5a64ec787722d22762c14905593ace57d83c5114937468c991988ec71d8c6e84eb18892062274bc28f11f9300e1ff8c031df539b656982c1135d39ae06c819a943f0a3c3f58a1e844b089482b4e0da2f242b47d54dd1925a0a0c4884aa18892252248ac28f0506245224dc49b1271287e1478dd11251088e11182a6892718243e6849285df0bbc50f477d8efa2a826fbc2b1154937a60d4892c9bc3113c22489308b673c242d9903d0f892d964c08a2d057e290a310c0d70c4124f649e8b649ba30ac462b493d88fe12044e746f18c7a1d5c255454588761bc449e8ae70a8a26ea2afc55f0841150e2a184f49b8b25040ea4dc396920da26e0c28f02fd009e07d80fd004d36160d880ba9b033b843bd4d7da28e3ea2063c033018d1f7e29e853f0fbe1f2a6b3c1d3093f061c24f4cf3a312334e2cc846699a315847b9879c996b38340ef8c8e9967089411482989957062c03b81148f871f0c2e74233854a03641194b17855a052458b905694eb0b5408a80270336036413c449b850e29d2080c49b020129de0e3901a93ff29dc4ff4ca185a6066a578caf106b20d4c7774c918036180a1bdc00118360dea578cf43069a3df24dfc9bf15e2270a63bcd931ce6105473649e188e62782635cfe918c7318c1ac834d1d59318e647834b193531866578ce70802334a53bc1c714ed317e0aa8a2e96c711d45b14c578fd6237a629c2c9157d2ac60bf8ab0973b2e7446380ed11c11476312851c983b120c60e451d8a3a16d208fc01d023d0cbe7d0832e970f2e1c91289608f63193c3d84c239282074260dc36906de11445fa4c158b5a0a4c3c641d7893e075a136c26d084130365e68f629807104c3e245b38f8a105c784455f8abe16cc2694bfda36a114a1f1c3e3126211145664bf7878a2af21f1c44b07c52fa6239847f15b52f860d4881297bf100c20b8d6697b733bc67d840119e52f5e24c8be9073516d62da85b109a52f3e28d84208b8316ec2e08420979b105c20a8f06823f008c08f4bc181d604ca5d9c5bd0b8a10825d8d1bb01ed2eb657889bc8f771eec2e44ba79ad62f346a04ba1a0a234da5c4cb850c4a1e325c2c59b16e7191c3014b71877e222a5b5c6250c3617225b4cf7106d12d86068802688471c8438e870b0e1e108c212861316c12d8e2e981d90e421c74385870f084a2d860bb845a96bb138c9134b5b96b62d7440680ed10112d7607280eb104d2d6e40d886301c620d25acd0152259003601886830cda00325aac5fb0bf23d1a5a7c6c50cd51cb6286872c968f44b48f78666968700c48c68080962f12d411741b9837206ec7014a51962e0efc58b83c914a12d0628d8394967b17ec2584b3b9d7a17ec7604b39996a221a59ac3cb18052cce28882e909ba159c7d88faa870f052c1c38076962f29041e18a3c937f120c23a89be962305240134b0587921e5257fc44f079605fa577c1a900c643b2535c1770f0104e610f8138934f0d8c2624963814207fa4a0c04b008e066a451c02f11452416270904e916b08f458b4801882e1c547fd82108f8f008c08247c58f8a1f1c6f484111b811f1e1fd83fd1b951f165a38df68f6316b45c2479f811e14d4809463783664122319c391071e146c235404d8b5611442e6400180020132317c0010f89115e00084568c5300048d64621800247fa2e7c00116e115ee00090c68af3000431945718002))) (q (q (ReplayFast.packedGroup 6 0x12b260ec89108ea22525f2cc1d17c93af66b081571bb93ae61c284d2979f395c0368d46968b2f3c1e78b449d6b11d45f48ace97c306b45f04ea78476090c6bd4e0782aa216a634c15718710d16812834518d10ffe1ff8ea69bef3af475283fb1d7132462d68c56886b3db421a4b11854e409c5884b2b9c0e32140ef8e8e949b291c23f8a4c958313dc02e88848023004490943fd87fa3c120e7c1cf0ffd0c861908ef4953b017409749b193620ad454e4a6189ee112c45b4a5788e611fc595479b94c2295a1f9c43b07e518d6320879a86f718d41bd42e38c820b8a374c2e70dd11806244860093c3191c64849d395822afa2dac9e1232914ee29885330e5509de11085b504ee152c29d49a590560f3c4d2485d93a60f3c42e49df82ba056c676485d90ba274a41cc9df090211cc41c4d69a04a078463441ef80da445c80781ee843b38fc75a8eb9043a39da2bfcdf71ad108ae0688f6f0afe08aa62bcc5704e908b660983e907de2e2c0fd80d681b308bc11680d920312eee26485b117753b165268a2f0566288a2afc61d0abd0046019801099c306b442d4cd599aa3382730cc33187610046224c21845e3b1411640d581aa08aa442ce6118422214158883c81473f5405181fe8287190c16d84ff0d9e05ec7944077828601da605cc0b11110d5681a8355148102961dc8b490149289e1f28f928943289c2508a34a07f11fc382503d803245a4264916ca077055c6af503587920f2c4344bcfa06a224a494cbcf12520d2c1a68ce4819f033c0b64e259b7e376c1a98c50809301240544df782b605746784ccf99b610046674c018f7244125f7c61520b92a9e41383cf13152a6e7128f4503be33324e7caa7139d1f0e07e87c2952b005c0e141ed853a07b2067c105019e05aa510c265225d16ce5108a2d056226021adc9e7055e27ca1a7ca3315360ad44d740a5876e0ed40528ec886930d246d082431d250d2611c823b1bbd0a9620482ef0afa16ca134cbef069209a41a7835b194909a61a48eed06a233220c7c26704d20a940c7819a92b7440c4ad8c011385256e16082b515491fbe3f78df7152a0a6c15c87ee925332c41ac8f0c8efb485415782bd12510bbe177895b0eee1df25f8cbf1147140d61e183cf11152bb657c83c315d90bbe3bb82ef12b5273e4e782b7133d40be29b8734954f0b0415a8aa6952f28bc4d582b5152d3d9e157899c8deb1bd47b38ae2979f3d147788353199921761e1883285a30b441008bce86af06944014355879e2172079c44b01e50d261ab834906aa32b280ac2d503f609ac454c16302c2066a43ecb8b093e1a4a3e3c0170f8d21ce439887d1152053c4534f6183623d4e3de80ba969b01b45a640c78162031a799ceed1e6610047a2457f8afe43aa560c47315810a960cd82a520293d3e2ef92309e63055c6b74ef7814e084a4b1c96304250ff67a98ef707fa3c326fbcdf715753c167b08f0508023d3a66accd5194e0ff46584a5794b611d452b4aab9e6244ec56982af15553cc65198a250566296a530c47308fe298249fc93f00ba226a5b6c8f912120acc47d457da326304c82b82a70afa2db2775cf311e8210047754b2b879e2caa119d131046518a62f086289dcf01748fb463187fa3b9a24fc49f1825189684d915a893f464c3b8423383a6308c119849e801b055c006455f8c4a18b4318855e994332841174fe5a1d23dc40534f4d9316298c15c8a2899570f3c21e844b1039149e655852698d3421481d8de50802371a5efcd7b03ba36a25edc1dd03c231a23d7cbdb17be42546a446038f5e180a5afce4d16be39a2635c48102a92e9e068857883132e9c0c48c41069e30ca0c4c35106b63512000cc6b0c9a38bc3bd81831f9204640c58b6705aa06247a68001067e2762635c1891c5e083447b418998d60622769c05f035a3f943d24b6f96de3b6c2fc8ed294cb2bb41e288a08eaf18f43ab81d89217242c147828714c940b68f484909c5f1f7c8be4bed88562fb270ad11b0e7d30a60d681d898133024614882c96cb101c5b24d998a2643ba67ec073072532ae7d182fa831315440c48593196a33f426f91ed2425315e0c98caa97ab387c3e691188fd708ec1218d98800315841b48001241117d626f85f51fe51f061028b488313327470a81df1dad02560c4809489ef1fac62b8939056224a224dcbd509350ca60278b6706521f0427b8276814f15340534bef97de38bc66b834b195138be1ac834d1dfd029e05381fe8b27164c71781e103b6341265accb51d593b1e00a91c884e716d41394dff89b6137c76b4cfd9c8631c40ef8dfe8b2734dc61881df19f916362c984b30b19285e76380a2921b138c1b548f7921a285c47d828311ed285e1478287142d244e1e18912a02f0f2486d501581aa08c2736c22f02de48726f3d0fd02de47a2363c3e50769003600686c705852786240847f13c11f4e6f38ac48adf0abc15e8aa688130bb47368a32880f405455d82c113510ce62d6833887e7101c2b7840907e515be203856f0fa50ce62a5833896830e841cd846116813bee5538ac50562273a45bc8b71df645745695015857a0aec4e1501395ba11d456c4ffb957611d455b4ab595e62ad47fd8ae69807055455a4aeb95d644ac5214a718ef229c245bd11f1df522be60183c3079e22da1bbc8af06ed3fee1e182c89fd7) (ReplayFast.packedGroup 6 0x94c12886f709ba17dc122856919d614ac3a086e10ace368c2b18007006616bc20582fb1b4e369489c842b06763672003c25304a21bdc2fb84dd048a001c25b84b90ad214ac6758d9f1b361d040378f81006619b4370807f05f60f046d0433b8676312a25bc25104a61bdc12282350e7612dc6cf473b8e76094412986f70bee137411a8e1512ad1cee12882530dee17dc00384dd19de36f46df8f990e8219b48918c4e800f094c12886f70bee137411a80071bfa1cec2888c4919d214ac3a0866d2246364239dc23504a6094437b8007096f37f46c7400784a209146cf82530dee13742fb85111ba6094412282530dee13742fb852b0e76195c39f8745046a391425b84dd0612001c6d04e458bee13742c54dfd8bee137428991650e72372e7c686b11b95374e6d48dd31b2637ee14e869a9bbf0d343a54dcb8ad2459a3b2c5911b121d926cbcc5b1916339c4008cae82ef05dc38f868f02bd333e53d8139154519f67fe8f710ccb3ffc1b4406585261dea005c02b01de19fc33e86690cca002c0324bff803245a25eac129000908be90e8693045d2c5e2fb858c95e3137c7d54697834e419223dc47b0d2d16c62d88bfe86f7139c578422388fe365a0bac04702e9046613d811882930524111433989e60dea171c1ad05c50b5616a8338845b0b54116452789be149a169c2d3162d19263248bd4870f00741c34a1f85b2287a1fac3f5199d36ee26c858a85a308341684db58ba611d422c456f8ade3b1251ec48b0b71065651e8a51078a06526cbc1a908960762537c3c314dd277e4ef8d3502ae36d262fcf9f182a1d8a576c43b18bd0efe57683bf07922c6a33cc0b70cf21cda67dcc590696313a65bc2970425317640a83cf128502d60d6908f01692e861e78ab88c7f2e84321863f16252e86561863b15891bde6fe86f71b96377c26f8ba118ba1d2c371866f19f63fc46cb46f798ba37f46fd8cfb0dee07846dd46f78dee365c14e8cb69afb137c6be4e43a15a3ea265bd0111bbd2e861a58dfa891b12345d04b6d808244a4887477d8efa2db2198c3cb196d0c667c8865300820e94198831885ff0d4c66140038e721d047c686e1209a000c17f46f79ffe1bdc12283129c7b092c8ef403d806600f271dc4131c7300d48af80f69c4f137c8ea4dff800a4104884422b828a08ac1534dad9df23c3c2028dc89a7313842c84ca1806a34e468d8d771942358a69cc0350bee105c1088f290dbe1b743a2873d0b2212e42b485250aae348a25acf671b91063e25a818e9a5f3fd42e54d2d80da00c4061815723de44da684c41d07d932862898b049777083c7d8422184422eea5d5c5f70bb1260e4c18bab14463bea54bc063034e190c28490af20c9288e2cd899f8c8e124a4c1ca971446267c157898294470ac415d8a2297f343545b34bab97562fe44d54bab857e2eaa482c417120932361498c1e97430bec35286dc820f02f408343139d42323418981e11cf1236e094840d06a2236a189cea31d42135c1898e831c7234b42898033160a3a4a189cea11ffe09446d68d2d1c7200c40ab91170cde1d0c1898e928d4b01b435286690e7a444c04182b922c9176688a829d0d4e1b14162448d806a00cc67d42f38c3a04641798eaf1a7200cc0a9848d0dc619bc2ec8e44891b046430e82f31d5e37fc76b82fb06963b02179c2f30232187475684d70bda054c6978e3b176200ac64742f3823237fc2f6815305e634dc0198bb11c850bce08c8dff194218742f6848d18622e841798d08891b17b40a98033091a14ac3b7874106a619b42ec8c70891b054c2868e3d0a2631c41a9801100ce3fd4246904b07250bde26f834b0aae0bda650c53d1f992fae0378957215a427a3f5c7eb17d636ea194c7c71c4d046608c8b890fba23da08cc6470b5a172408c826f8bfe3fd40b641198c8e16b42e485950b323f1c91082d5171218743038421091e152c1f290a1065248a408c90b504de307c8e5801f1d9109be1378c57006e11ba08cc77b0232306a194c451197a2fb4194461d8c3a412c0b4461d9fea46f40b4453d8c3a460a18ec6530639006e3d68c070a7a14fc00d4329865243c25d8d117215a45920c7c18f194112be26184bf095d2c162ab834b0a4d2ab62278b048d2f04ec81c41238c7a1a5c0918aac82fb15a40618bb0824705ec0bb817d0245419614782daa0ab1144828c2951e95413e0aa8ab883ab41140ea4b4196820e6c7e5842095432a845704be3841e25a41478be284e31d8c1388f9ea09b144c0f84141851a05026f4c1af1bd12c7611e8b1ca097123c0b65043836205ac07d80fd0f6933d68078c851d1e0d4c73d4c2599ea3092314c647180e18a45b9502d87922732104c1b104111c5e27987169ecf055c6a34eaba1ca40b23dac7b51151329e2e590d30b3d2fee5b290210b6716cc5fd82bb1ecd0fde1fb8ca69c5b17845b94cc180de0df265ed1f91f4129d66608401197901460288a7499bb3b04601cccb03c23d0a5edceab088e36d20edcbdb19ba076c7164bad975a300a136c1fd04d93c368fa90431e1a1374785504389ae13647875035a06a37225fdcbfb135140d61218f0ea04f13748aa500fa01e32241a58c80a01f0d641a68e7e97c3083c5f04b4d89be2d3232ec4e10cb93ca668b8d770fb634a25f0cfdf14951f4e0d78be08adf15bc3e94f058c7a)) (q (ReplayFast.packedGroup 6 0xe6c1b4842b07d644e40ef801f09921d9c67f41cb800e02fc0298333048a094c12882350396365c7838e810736030c44b8f0d06de0da477780b1072a17b41958b4287631ac458e432b830e36b422f842b24620fa41f584cd00460cac5384395830e196477c845f085648c41f483eb099a008c1ca832b87622eca0e5c0bf048a08d41958cad03963bb2213c51100de3fbc8568c048657094c7868007112e02fc2fb8bb10bea31ca05fc007048a094c18980bf005a109c1958f0f098b35240ab84c4865708d41298007048a0c4c0de80c3017e109c78680530666483437185650cde0b94016832b02ae004c0368e7516161042195d20d0db6195c0168d790656358a2b2c66f1aee055c5858f44884f094c2138d7904a6109c7a3800704a6109c0ab80bf048a0c4c0618053066608d4058800b02523d741b18f1d05ce01046968e74884f001c129842702ae1aac6bb839704a6355c6b182450626255439c8f8d00e2346a213c427000e02fc016824504a60c4c2b283971ae6188c73845658d2215942138007017e00b412282530626104438a80b10c4639cc72f84d71c191c566bb8d1b1176135c7d483970e72355c7c680708d23159400380bf005a09141298313046a104425887410e8619b43648b0b058a0a7468d4565800e02fc016824504a60c4c20885570aca35da213c007017e00b412282530626030c128823508e217ec304869102da277421385571aee188c63b4427805a278c258820f0e8220f434184268d23094c00380bf005a091418984119ac6188c73440bf84a6339c1228313000e311401881570d21014e1298053082202fc622825319ce001c122831300621a463118c7c8acb188c73940bf8612104405f82531e1e001c01682450626014c6a484c58c463962208c3090821109e02e80ee882313142fb8007082200b421384d9017e014c122825304a208d41d084710bea347469e817d06b2103c2b289c30412228402e89448beb00b426c85f7176239342a1c55720c22c2a208c4c5084e02fc0298007048a094c1848ca5190217dc2ab84b10e721ac458e829d0821131618480bf195e109c777835900a6094426289bd0412226c0588d46898b02fc65784271dde0d6426285ed000e094c128840f1b5a150c14b857d0fdd150e05f8caf1dde094410482970a861cbc10982931fc9150e780818721ee0a4c5d985430b1f077c70e44c5884e136405f8053000e0914129823506123bbc6578e8106b200b432c84c51df1159613d91bd052e05544d444c59cae15f414e899d237a2a92213c0bf084e0c247854427817e109c1848cac884f02fc0298245046a0c247768d45039739fc2b485f709ba2c2c060d11b0cd502fe0298007048a08d40e584171f3a1b8c36f86850e8a1c5405f8b171d3d02fe12280070396014c7ce86e30d0a1c5420b8235006a03dc06080bf000a3e6c36f87450db2194c12991f50bea3a446458bbd1d2a236c0928e9903be382c2628e85221e45cc1d486910e16109c2b2858e8beb001c0e58f9d06971b7439e86df0e8a105c11a865c8397001c12282530626030c01a823500a647d417a8929241a1b8c33786d90ca61f142018e3b037a0b9412881cb06963d1c6cb8c27169e37bc7aa85f51e3a01048a491730ca23cbc1d1806708be146c1ca45f5898a077c719434b85ea001c12991f512524834371866f0396001c1228253062600d490686db0cae1b647c6832b1ac64454734432b8aae471c58241cb80a6094c6728f45161635da038c29d00e24132029c30900a608d41288253048a001c01a8f0d19d231a41a5920d0db21b8c36f86dd0d621a143a2873d02ae072c1898d790186155c25882b924222c120e5c34b006a105c0e58c4f0aae17dc19585f498d331a445886df0e8a1b8c34286d90d62055c6b18cdb1a4533a6818903b1e1a377c36c86e30dbe1ac4342874502ae34a46bb8cdb882e072a637c15b02ae35c22c8c5f70ad2164490f8754900f030c3b6405384a6014c6a48053048a347412884b500a608d44034c5b837a3eba029c157000d004e342866f01de014c0094c4f82ae34aa624c15b1e6130366928129185d225e0188896975702c48674b4f981a22cc783495799b617dc66c48bb9ae217dc6b948a3a2c6163244bc02d006a30ca403cdfd1a15123626f848c900307fc1094165836605923b2cee31c922eac69d473b82ae34f2355c15b02ae35ca32ec5f709ba201a03fc07f0972409a2d7c1570062030c2b4829d1fda03da0e5c4e1018615a40e544b789be00f2208cc73171a31f44008c6e8423197410843df912e20ba003c293000e094c12886f7048a08d46d58df918b615a426c8411096e33e46ca802b053a05a41ef86ab1bea0e5c6ea44b789de13c46e68f711b0d104612982510dee001c6e48df909b2316c2088cf88817136420543df8bf205741ef8b4f058910466ca806d11463772205c5f908221d921e0ce251eea38941ac8cfa86773854258407f89ba16446c488ba800f001c12982510dee091411a85f700fe12c439f8745067636ec6c9433b8e7e1d142fb8dfd1b7636a203fc07f1bfa36a42ab8da080ff36442ab8d92800f094c12886f70bee137411a84b90a561cfc3a2858d0972094c12886f709ba17dc122856919d614ac3a0866d000e01fc6cd803b09ce0c2c6d38da102ba2c2c625407f8972) (ReplayFast.packedGroup 6 0x48627782e716da443c03386e70e5a0e4a029c42b00a5031e003800f000a094c09081691eca35e40ab8f0f018e3d1a090c0af000e003c016800b04a613141298007001e00b4005812102ae10441a68bab1fe504861228253000e003c11a84df1ac60d3465040f79e061a8c03840838186105c71c400f84a6001c002800b010603dc0908307196231f400780350c463112007c121001d056626f869a82430c1c11a85690bee048420b91571a7104862b480c318e60a748c78c3281ef31ec1298ce7000e00140418307195e105c270800b046a0a7458e86b10ea24422041c00b000a001c12983330106339c63d829d163a1adc370890502d232ba041c333001600140038235010615a42fb80c102d230cc0ab85d918e5030601a8417042102fe14e814e81070ccc002825304a231140b48cb1091a31f2034c03102ae05f2007c1571889002e1228253062600140038235001e1824005806902d20c4c73e84150bf22c22034c4dd00d2020a005ce9f19163a4474e84d9005a0d642fc815b062a3a540b48e8100162b92007c245000a003c05f81691d0102fe007824504a60c4c00281691cfe320473d855702d238d428985250e8219b47f88d1c817b301c3d640af807600147c7406985ea403c0348e8e801f003c12282530626001c20b8005015e2b84034c2f500d102be7478c89069a2b82034c353201e3212007c24504a60c4c003841723ea00d400282350666241436c86e30dbe1c0c3428745001e031480483e7092e3e6a007c007048a094c1898333120a1b6432982f506d20dbc002800f1d3e322c74a806900a6285c0ef8e0a80a70fac01191d6801f001c122825306260ccc1a58904800b08d40038053066602fc002825323ea003c041c417241a1b7c3a286dd0e7a1972007c0530666094c00291f5000e483436f87450dc61a1436c86b1017e091411a8cdb1916313c199920d0dbe1d1437186850db21ac466d8417006a22cc46d8f9b017a3a6474a800f1f8501a620e842b221e3a12007c56308a24072005c417066622cc05e85f90816002c243400584a600142388609017e001c20a82510bf2056c0b689dc801711542b183ee800b00140058007189202fc12281571a8a34a40078d748017001405f8053000e0914128823509b2002c0ab85f700d2020c1cb80af1a4630bc69085570a22148c39c873f0ca61d148a48d1f06c63494207858c815f001c0ab80bf09b2014c11a80af06c637f46888d13081e155c2c840af800e02fc2b485f702ae136411a8dfd1a1a0b9c2778c5b0a22343a041c5f702ae13646ae8d270aae15a42c8840f184a1b946a582e709de407c68a4069800e055c619805303be0da467f82931ee1004e2ab832a801702fc1228007189e15a406181bd18de1364029833304a208d425a8157072e35846218d55072a353c1b1876d1ad900160e580bf048a00140058d291aea35bc007c4dd0bee0e5c6a98dfb1a2d002e0298333000e091411a8031001e338c7a18f5f1d3e02c41cb80c300163cb4094806f1eb201f41b1866706323c6a007c007017e091411a8427001e004c041866b0e8a01a2041c0bf0bee1374003803117622c2c63c406989ba17dc2b4858a80273a6c1cb8e88801f3c941cb8f3c800b02fc0298333000e091411a827b09b2001401880130bee109c041854301ee06f40618569029e0a7c15082cb0182003c0348317015e0b1c090825f0b163e540ac42c789b2155419d425f8bee053c165829f0ad2030c26c85a304be198c2c586cd0eb21d6c3a986830d92195c07782c7166e142a057c125015e002a090c0310e9e048430c80ef0daa19fc36182db058d0c5e275850f1f5d030611a8007017e17dc2b484d90182301207bce8d072e3a1a041c4270bee00c426c80f70ad2020c2c5414f977e2c72041c7590eb61d5433686c90e7a020c04082c7096201a4321855720d903de64383971905004e0038031017e014c12282350026322c66f80c3072e32fc03785170cce19ac32986b11f221d142968b1d116a03dc0a7911d06c633620a7cccb06660db465c843b09de0e9418b814f06f1145e00380310105004e0038031017e13640298245046a15947488f3f037a030c2b483971e4e0ba403780130eb6447479d83631e2a13bc34c85171ccd15960038031017e014c1998245046a02c42b28e9d072e3a2c037807d0cce19ac18c852d1d0a0d8c74c840f17a9159605880070062014c19982350186002c09485650bea0e5c7ab83631e320b9c0208b471cdd17d60588f2b06c63c441738041168e39722b2c0c3037a00c4174806f00fa1d743334005817e13640298333000e091411a80051a56310c6b88d61037a15a41cb8d55072a353c1b18d6d081e04a46ff4395808213bc1d286e90a2e3462002c245000a0e5c6938d5d072a30fa002c0bf0bee13640038245000a30e461b8c2f0aae0ba428881bd0ad2148c39c873f0e561d1427884ef223a2c3c6168c35187a269c61d4005817e17dc26c8245000a348c6a88dfb1a21001605f85f709b2014c0038245046a155c1ca8d210a22148c39c87410ca61a0c8a48d1f06c63494606840f00090e5600380bf046a09ec01685f709b205f4207855709621d0c3648155058d0cae0588e0c8397001c44b82531e1a02fc0298245046a072c68e8d451866351c6a185f70cb205f469f840f1a82))))) (q (q (q (ReplayFast.packedGroup 6 0x4d602f81a50e421c8c3448675026a05ec0f84137845e27e40ec884d11de069409b843b08a228341f584a70e421a2402e908287d7281422b83eb12e904de2138975082208bc4fc81d9109a23bc0d2847709561c843448487052e0a544f389ed01c604da243c8ef045e27e43278ebb088a01345064477884e25d411789f908af11c4241847714261c6c5074427940a08bc4fc842707d742ac51e83ea884f076442688ef034a104425587230cea1c84344822f13f247ac4f6810d00ba1f94506812d0eea037c21344118c8218f450884111425109e505842188de29b220ac5410f310d6e0ec884d079e0f1450891d1141508be0ec884d11de069482c86d30e4a10544f3835b05760af44ba8a13028a191c87285e105e6179c5b98fc7214e15dc60989e10b860c642388645045e14fc7fb8b750951105620a8a110c86416436887490da61c940ec884d11de06941e78ff708e2437450982b321f217ec4f98a0f140a465c83a8a0a882b23bc0ec884d0c8a4744505808f078a13fa208c78b19e50fae5098475141d076610783eb040623bc508828f166e1b4c39281d9155a28020ecc20303b2279c1f5820f142223bc1478415082205fa20ac203082a0fac16c81d9053223bc147820f14221114506842114160f0c33e44219dc229b220ac20308422d241f5820f11de0a3c5088b370da61c9432181a7082a3fa47e784ac884307641f5820f040623bc1478a11166e1b4c37f87250c86069c20a84ad059210ec2228471141a425c5c58fe90b6e1a4c505830d182614d41d5837120e5105610181d913ce083c50883eb08230f0c5058373057625d20ecc3eb041e080c477828f14222cdc36986ff0e4a2ab45008a051dc2076421d8445141a1c6405c830d141614d41e183ab05920dc4238839c83b3080c1f5820f11de0a3c5088b370da61c940d38411142641f415f81d912ea11c487f441184060fac10788ef051e284459b86d30e4a2ab4500859b06962834222815508e21822205c2b1155110161448fbe87fb053c4e343eb8416080c4fc41878a5645942888e5a8203061c08043e9830e2d021f3c18720850ec60c38628831f061c0c743a9830e1ed2136c18704d903560c380d4872b061c6e24393830e1f0a1bcc18711510d660c38ba6869b061c28c434b830e3faa1a0c1870a350cee0c385e48657061c31041d7830e075a18cc1870b810c5e0c38c22862b061c4a042fd830e18ba17cc18708ad0bae0c385ce85d3061c2bd42db830e15e2163c1870a290aae0c3834081af061c06b42a1830e127214fc1870841066e0c3819a84bf0ff44948cd506b20d4c3188eea84a7094c5b88b3884a70f2c59c42518b6a11dc24084831649091680e8211830e153c2b841f1834a426206cc0d9206d072e5a48ec923c106f611c823b0ded062602e892c82fb0be4525414f82a6053c4a48fd311fd053e07180e5148d04960c38f9682433b7c513407f848617dc03f4113800a12bc0e140ef800a0962065c0331af90326063828f018e032416c844b081103263bb91930f360552063c909057e2322062c2cf205d030670090051c2d02fe0d9829880fb43242f9407b856a21ea034c0c301dd015e228836c80a700147ff403f800a3c2c0298069007e1f5431b8299195e09942c7403f9a8e395c002805300d202fc02b8e810ee202bc7878ef91b92054c0dd806d0062261c01f867f0cd201ec02a8cae80af02fc72b8005053a1efc72b829d00d2054c0298dc91a8e01f4657805d00ae34b203ec0c31a8e01b401880ef0cf63e34358921103e101a603480bf00f902be00280ae817f014c6e48005047240d474080af87ba00648e5407d995e01a40028e5700a63c2c25a897d01060a740ef8e811c3a080c510406980a637247858005195e12d403488c9047240d40ef8e8107ba401c5ff8e1c80d3014c25a8dc9195e00140948f0100fa170c12180691309020e464805d104d01f62e18f0e80d315f46d64053800a040c03480051fc22e6401b8e570376014c74087d5053a351c5e787bf11f2442c77c80cb01921adc657802b00ae197a029c0051fc2014c7854069800a3f845cc8f0b04763a04029c4af1c3a077c657403f9df236b417580c5165d003e2b9806100c6205a005cdcb22b1001e2fb80be800b002c0638007001e094c11a80af1e1a01a40608083000a16bc72b400580d208d400380050016003c06380af04a63c340418f0b100e3c040608157005a030c0de8251179a36b45e781131dc6014c2158ee505d23bbc50b80b11c3a01f401f91a4822708d478680c101062f3c2028f0b100e2f740ab802d018606f4173804116da197c32a865b0d6e1b9c29688b5163a45cc0778eef0556044c14f83a9024a476a041c0c102ae020a060c569005a030c6ba8d47082e0d4c3e282fd02fa1b6415c83b080d3094c0578f0d0016031c2b4800f000e08d42fb812100d206240608d41100e3512034c5f702ae01a42ec85e3081e3942090c0c70bee02bc007800b000e08d4090814f02ae17642f18e54829f17dc2b48d4501820d345c14121818e17dc12980af1e1a002c2b4800f000a001c11a812102fa342c14e85131b96053c39c85250aae1cea0bec353018104862fb802d0186055c85c80690bb2178c20a8e4f1ca604842138e4a824315a40de845f00a61d94090841d07d60fa401184cd0725) (q (ReplayFast.packedGroup 6 0x1bd42a087ad04920f2c572847f15c10926456847f114905de2408bc902ee129a0cad1af2361053e0a78195060a132c4964195829e2544124827103620d0c182892d032a253c2b68fdf128d09c6182892d029e25440ca8deb06a20b2415e827111fd0d460a784d8868706544a7814f12a20d0c4a389690a6a0d4440b808f04920c146f4892d032a253c1648e2103c21f3a1a8c195068625a40a78951060a24b40ba824905910d0e1b9814f12a20654182892d1bd60af415985fb11fe247c1648145054e087c3b143058416053c4a88195102e253c10088eb21c62522138c763029e254415982bf123e00840f4c145043e0a9a0a7c1e904e23e7c0a782f30333008408184b4829f09c40ca894f033224ec2848343017e170c18280210206053c6e38ded06a231621a1c1e904e223fc4968b730bc20abc48f4271833224ec0f4892d032a253c138827b1ef109c65c285e103d20bcc4c141e9832a253c0f48509033224ea0f4c27104f606544a78199052a082c0078911102e0804475808d03d109c63ee8021032a253c4a49033082a205a0ccc271216a066448f4271804209c44cf859b11fe082c1a1427184e2008440b8195129e166c47f8949057624b420ac20121c223aa138c199123e42d44cf419984e202fc08c8647129206648cf892d0c0a2534239815506961fea0ccc271033223fc10582af125909c60108271133d0d0e15d892c84e3166c15a88fe8333205c32381951f8e02fc6f5894d16e606b419189490332252a0cac20d082a09ec262820f102e24b40d58949068613844a88b810e3a0acc0cb891f040a09c447591d1038a0652270cc5f082b24b4322820f102e41643698725082a2f0c4a385410f5a24b420a84d902a9105621d892d20b21b4c39287fb098a24b4322820f102e06ac27084d909560f1420a894689c316ac8e7864d06461e2c2cc87b3053d13661248950898b05a426244cb80420afc4a844c5840a24ec107833f04d2003c5a480010c9a170c49485611ee62fb43808cc3194a10044a444bb82520a8224ec4ab093a25a225ac14f054112c61e4887687ef32a41fb8cb0893f0f2c55c432f865e1ffa08fc30106c901d603a834d19fa047c0cd449d95fa3862108c21107dd035e5c980d687772d2427a83ba892f208c03188a0891b147462b448790ba0394735438187021b1a23bc037000a442a22bc16d1856008221fca59087e218c1ab8a1a8203060c0c98f6d0201111e3bd88f68887040c1508187830e28fa21ac1030a720a821ffc2e322b50cde120823f0ded004e64b8ecd086a0cdc76784d703be384475d836f06da155c699802b0162004c75b83ff0f8222aa21ac43506123aa221acecf09ae00bc45886dd1a661a9472043ff872e2f5c7654337992e3b341b682031692077c70840659dc20192198cbdb088e0ffa195c3cf16250c9e0d68678864b47c47d442a19b6231346db83251b72135c1508e431b190c962ab8db8854333b47f88d8c84c7161c37b423d838e1d7c30b8262831b15a411e8fc2830f061c0c688d084df3cfc2fb8f4084cf043c5bf424988fe25220cad01b128d00860108249139a099c1e7819484cf234c0d48de3004209244e6864116f2082c1008831213625ca010cde311a626ac1338dc11356234c12489cd1de60f3c81689b9106211444e389c9021e190434b828f0d9e055401084bb127a132c186905323c1099e1248267205a26e40b4836e84cf26ac6f18dc111a50926106824923a22712124c20f1062023c1e289ab0c8a13fc4694195841620c20c6c0e501da23f20c3c0e501d626020a6d17f0aea2df208dcfd10c6503062e48b6b0b5a359a028c331032900a610582490b32441c124849f0aee16642dd829904ca170c43e82670236191c05f827b0bda472c14d85e1055a464c14f8607030206340a683e508e201442868103041e070c00a802906de2fd419b8095156a2ea43b78ca904de386a028c3e50f3a11c443e85ed21660dac19b80510052025419b836b0206083c55a8ba91fb6061c39c87411f1a1b8417d8ca9018209be0ef8efe823709247ff40bfa16a0bcc7fa861d017e170c3238fc70b2a16642f6815302da412c2ff83190f6e1ecc850820916023cec6ad8f2117d63ba205fc26f0c8e02fc303848f0ff502fe2e185bb0c8e3f1c2ca80bf0f6e2df408d861d06dd02fe2e185950c8e3f1c2dd8b7d0b36166422180bf05320a7c15085ff064a0c9c1058201065202a4195843488872df408e85b70d26152c609829f0bde09e2214caeb0faa2d92213c109224110468b88f7f15e10fae100904686b7307c47b43438f521fea0bac1b102ea082c7a988f682eb082c7b08f9f1ec216b41a18203169206c413d86d7041202ec77087c7226605d465e827516c212fc26480390852329a1a1c27b1b010986227844312b908be4a2828f15750856107905f041e0a3c141891683e343dc7db41378c4e480c7c9407b905a01ec42d413591de04d409b813511de07c4789828713ce30544f641f18c9e04d413d8343142623bc4ba8f13050e279c4f68139057227ca09bc28f13f104d61ad81d9109a23bc09b8a0100be113c662813703b2280442688ef00be048c509822f13f2113c09a915b14221e9430781a522ea07c44f6810d13961a1c34586b90cea09843ba8a0b0a8213e44f9917b042a279a0f8c2951929) (ReplayFast.packedGroup 6 0x190410091eb026a3c4c43a85370f42226c20581f1017e45ac5b984511102174486c88b88817050c0d991eb233e218c45f82b7110208ac824414385b224c409d840b040204d4046920104f647ac1e78641034a01741ab909b0fca1f3c5438471028616e454690f91511102e09d82d91262102c1e7820123d604d41ab8a7888170b644988641034a102a247c3bb016d102e8a2846c86b327740718a5a864f20d4160886284930a544ca8a8d0582286a09dc48f0c9e04ec2058a5906b222f412489db0342258478983cd00ba0a5424e8a8b164e1f3408685df06322d4c3db868b0cea0c9a09dc24913b62c8c09d848f081629641ac88bd034225845c38f13079a017414a8a8b021a0b3486f808d08d912762058a5904920b044ed446d840204d2205c40b15a20a5c2368b89164d11b64b08359117a12741e58af306ee18f42058ad1052e193c12489db04023f2409a8183059e02345368b1f16ea043c15c846d0d022aa48f38b22893b102c5688359117a09244ed81a111861c8c1008675026a0d9c4b0424984922582247c40b15a1092605c8359117a0694124840b15a242ac5938a3d164643e43918675040204d41b3c08d217d09261ac836704922b421b3c359117a0d9c1e58af286cf080409a848f164e0d641bb80b9147a2c8c4b0849d08762dd490082970b5629b418f8baf08de1f241b3449d86b222f4259871d032e1c8435d8359117a47ac9008a8b04f6043411e448fa15602e2236c72701720dfc591440b86b20922187c30f21450ff6346878686b30d6405c43cd82062e1c15043598416258456881a706b22c8c1e68b270c8a0ff485589db0bae1ca436a906487fb2b441e68b2706b210ec5ba8ee123ca07c483e8c1313b6408420543cd8bda0f347b09222879b2b4415e8a5886b31b5c91183590c0229621acc6d713b60aec568434b863e0dfc236424992c222f402e828f03560b6412490590da619dc193834b20c60a3c45e82490356017482c86d30cee0c9c16c810f163e4584109434b842645845ba4327917a2c641bb8774860f183430a855c84932bfc579424784263b243d64233848e0d620ecc265046506e616e81b6830b241c1438a1c817b02f40ec80bf0c8e3f1c6038b730c1246f42ed843716d600141248213030a09ec21d845303720a620c2c00504f611c40c2816303fe044c1a48aec83730ca4116920321e21f440078ab10372332c6668cc91976330c28485031665092605f8b7316d600148de83070c1207640a985ed05ba0ca4901800f199630e46528beb197507c605f9206817b02fc05e41d9817e0764124848f03e109260be85410f5907668de86f482cf040c5ad82a082870c8c05f916e817302e40a18abf029e0a3c550817f049205520a1c20b114a080409a808d01722b841068b07079a14240308537064d02e60a780b91e2606a40a18167114a01741068201160e3c2409a8641211a1f9453e90551605059e105814381723c4c55f8143041e07640b38373057600820b3cb0720b21b4c37f8afb1b661ab4845817f14fa0c3421d87f70ff5050e05c8f13157e41643698677029e06a411a88a506960174238850f093a2c1c784870902861fec06f816707f912760a781a901723c4c55f90590da619dc452805d0a2d02e60a78a470172082c1068201114a2c1c28a8135011a01743e7919f127902e6523814f157e069c14790590da619dc05c88a500ba143c1a5847121ba24f48e88b071e121c240a187fb01be059e0b38a6c8697053c55f81a7051e41643698677114a017428787250c8a12ac8e88f088173053c55f828f20b21b4c3928645034e291c10780b921ba288c1a5847106e6127205ccabf0172146c62940b9841e36cc28d8155087602e43fd451b88e21ff449e4519878e1dd228bd1d10a1d14568cf8a228a1f229457d8eb30ee90eee49f806300c2206a023c1d1008e0eea286c4890041142e0b7877116ce374227fc4e5049a46ca274cb0d079e229a273c2dd031d12ce23a8c28891b169c2c1440f8a6a190454143a587960f2441042c58c9e46d212ec47f13a903762738d171aea144c12e8d77098a13742fb8fef1a521ce439f86530e8a3ffc20784ff1ad633dc5878d650dca05a4184858101ba40746098d4d0666310420e8455221a17a42748eb91aa509767ff8d751a2e144c02984e7007608d412b824d19ee34a4061829d04ba35bc62485fb058a1b043628f8d0d621cfc8b384b30a55097668b8d29053a34dc1858d53091a357c09f87610d4e0e9435a8d4d042e3dc412e8d04881f13fc67b840f046a345c6ba85130bee228c7f744ff9a2e35d412b824b1aee13146944113800a044c00a903c8423122c83a412182423bd206bc0d7042113e65ce813489d70f3c3c0817b0f9d13860bd878084cf11ec3098266899317fc24a41f1817e07c2032c36f099201947ff44c9a3a60db21fbcc1909910fd61fa83f689b31f2c8be44cb89961bdc11d8da8899708e41218312899328e41598a28898b08ec6fe4143851e050a133c44104cd12d61478a96882b0cdc3f54321897e0c821c3c017070d104e1008b4887cf0b9c5b641238796048a1a8c4db1609050e0d3814286870f9c596432189920c82182c37f014909c61388df31b8e0fec6f24271a24e104c77e4249849209c41b9817c84e3092410780211f5a12047be424982fa))) (q (q (ReplayFast.packedGroup 6 0x357c26d802f1ac6000c7f7402f80160bd46b08d5f09b600bc7fa83dd18722e0c678801905e2486c6ac9029058203c2004c00b1abe136c01782f50012358c7fa80af170633c469180c3047203d2004cd610a2606ec002800b1abe136c17287db1a46044c3b880091a02356467884f10ace12f4587402f801630e401782f5024e358c1b68d611abe2e0c0948cf108ee356451585670bee439a094c00b031a348c0ef81131a01049e61c81291a62049c1becff519e104a609485c31ab504a61be8d63070e34c461c81290a5233c21c3c12b18710df6005858508760bd46b08c3900ba0dbc016843716e617dc24b43358cc2002a193c3a518b90b0e1e584b0853b2cd4532415d8ade1f541f8413da1d2011a065c4170802375a055c1bd0e22092201ac929082e0f02016c0350612032c10580350156001c1c6813d1f163b8483e82fb0dc61b74337873d071e0a740ae8d110a2645947f785ed1ac63fd41048b65000a00b20aec0ab09aa020400f815302ae05740028d911cc603445fd429d9abe1354732413d9f16001c1a98b8d17063d0c5ac8fbd053a17b409e84ff19e9032e00580ab187231d4665838d1992135428480ca806b002c01a82c281a300dc80680d107510b0e1c6833301560c9c7fa82c309aa358461c83351ac50b0e1c683330156399c6888e6923e600cc2fb86e30dbe1dbc3378745097202040a9900d1c6e08ec2c54035871a0ccc055837d241a09ec00286e30cde0e1c01a838d06664834371866f071e1b7439e80df0412082c2898e2705850e3e0558d61225a399a1c6c4df09b63d0a1bec00b066602ac90686e30cde0df41c3d20f1a210df60058333241a1b8c3378035015644b41b6c02d1abd0c9e19980ab1bba33c46c88b4d18a10b9e5f786f085af112c19340c9841e2f6406442c3859214e2142c38d071e130454a426f889624e2120c49b0566242a10ec44b209d07be5f48ad2829b112c05c413f8b56053209ec5f71e89010628884ef05ce135c395804105ce3e4432883e1027a0df2071cb5504dd01a614c8ee104f1002e005800700a6012e7ff82570496007c02580e3180613147a281e11999012e7608ec3098a39da005c0070016014c034804b19b901a66288ddb03c20a82025c053003e144c02581f30062055c0f7404b80a60374016cd3103c230e200fc2411c7d002e003800b02d200b410b804b03a2007c27a80471ffe093411a8b49038a00ec271873306da38bc17c85bf171211448a08069061608740718241050a132422a813f1e4a078465d428582ea4442120ce6503c231d209fd1251f0604fa071cc8503c23a3a034c16d0afe0e741b88069048230444c980e313a909064b7897901c70a1c59d404b9ffe09345a4803b09da3dec646818b0306064c0258115054e0e547648387171217ac17c4069918e304446a402d99ba090414284d703c20a8471f8ec31a62038c0168068850b376c7328f4501ba00b40ab84dd00d109066648c5118ea333461c84d70062055c03442179c1e3ff463281dd1991002e02980079a7a3bbc726800b1b7e00c439d80071de23f74034c5f71761001e0038e7b049a15dc272800b1b7e1cec69e80311c9a3bbc16b829b220e08c2003c00b1b7e1cec69e80311c9a3bbc11c9115053a001c06185d90d521a9c778918f0bda1a0c35a86c509ca158c2cf8069042e0b0c00282851d49002e7fa8ef1006e3bbc72685131a7a002c7528005020e39ec004829b22263e348e141078bee08ec14e85690bb2463c0a9810680173bbc7fa8ef10bee3f7472685130482102c73d85690015102e7fa827b006e092c0048b6b21d61be2120c241047e3bc47fa8dbe80ff105c03f43599db21bf47fb4331851e2dba193c47f0b0e2e54111426381d6098a140cf131f8909260de83130486366a0b3c16712fe2324142897a82cf059c467827d1195059e14582811321050e0a7828d050e2862071c1571a6102d619882a0810b023c1e280b48087021414b816705b224c4327813b01c611b42d581a9008602341e7915b0e4619d4026848e81c702140b382d91262050c0d4813b040204d407183cf0c82235c31240e3852e0f3c320909b1186456c5c48b20810b059c16c8931028604ec04280e3130a275c46b810f22b61c8434481f180ba0502071c14305b224c40d48167010a04ec08181f101c62954222915b079e190484d846c83e304ec1e7864105b224c40f8827b052a1fe4543835708d907c616c8931054207c42228f1314a907c61e782d91262456c39087230d1219d4860817b153902160b382d91262050c0d4813b010a11b41e7864f03e21e8402689bc83e30a544018994810b050c081816705b224c40d4813b03e2080409a808504920a5415a808d079e017484687cf14ce11c49024085840204d40b3813b079e190416c8931035210fc84d808520a1092616c893101c63c4c15041f18286059c16c8931035204ec23683cf0c8207c484d88c283e3040c16c893106b2296c02e8f13211a092415041678286059c45f832702ce22fc0a1883505b224c4100813503e222e422287730e421aec15c8881027221d41438bc483e304ec16c8931040204d43d0889b0c9e0a5c026416783e217845c281f10286218c7898167052a3eec06c41f1828607c414b8b8883e3220441a82b510c5050e16c89310c9e04ec8cf814310c6) (ReplayFast.packedGroup 6 0x2acc85583bf01e20af4528406980ca00a40d88be100590196032802906e606c4402809300d21de41cd834101e901a6029809280cb019401481b11dc241f405d82ab013201a407a82090052009c3e4905b23ca12fc5e84069805206c405d8099013a3b8483e82ab012616f404f802700a63da40688dc3041601a204fc209005101961b980298126014c01480f50b86024a014c093000a00a483e809300ca027c14c8265054e0bba04fc093036a081c14a831680cb027c014820b0192036c04982991dc216b413c8203041e0bbc1138065020610242e28451048a014c1a2409f8416024c14c8ee10b5a09e404f80290416032406d832120fa024c17785e71966134c09483f0819300b41e480c881eb0dbc13480da8053191c090820b012603c414c80f5005209943b88609180e2dcc238823300a610dc21d809304f60d140aa834e81eb024c10580f1053216b4770827923a6024c02980f4824341f4090809281eb0cfc1b480db8126083c07a80da8193083c0648bf081eb024c105827b005a083c07a8bc71566069c7d286d30e4a0f0c016817d041e05ac1df90ab04162acc5e3817515d2226457341759376024c13d84890c022b9c081854518d505ae107802d178e088c80040f586e641f407880f482bb0dc46da40f58126082c5b28bfb01ea16ca090d02101eb00a471640f1800a024e105809301e20ccc18440f18416024c07880f5005a0f2410a40f18416024c631802c812705ac04981211dc241f4101817501e200b4107819906e629144b48db301d60a840e580d102b9072e0b5809302423b8483e820302ea03c43fe819881e300b447b8be306b6111c53685ad01e20dcc05281cb23c2007430f862708d60d320bac2031dc204840b58175088e3ffc6e1417582423ffc1cd8175024209740d882090dae0ca489e8fe084bb05ac1d0847102420dbc21d824782aa10d20bac12101260dcc7ff8fc082530c047e04121a0fa3b840908129012605d4009900b055a0d0c53041758876091c6c2907d024e00b41078174848f41f4016820f024e1ef40bac8b7155e0f0c54c8c6b04ba0552090c129012605ac0ba8373013e080c0238121127a1264110cc991c26077c7684129812605ac094824702eb08840788174848f04a404f876306e604867e083010242165c2e587cb06c647820bace9723c216743e541299dc205d414d82470f2e04a214dc29b0f2e0b9214dc28f05060a6c01642e582ea287a094ca99005a083c1e18be702510a6e48982148443080c110409382d6024c5c488f701e21992049c2f302d60a6c5c484350c8e0b94026809285cb10ec0aa84711ffe0e82049c1030542083c1e6802d0786004c172809312022354076895285cb027c2e585950b32048214dc2f3171206620b5d07d02d60bcc80c8b890b6505ae83e8ee102d61fbc0938b6482d706c4104834302d60344214421d9042039441d41d985ca3f5c8f94139834a24aa074c0e901b604ec4a1844b002645d409c81d9079a08743c68af8843b036c0748943027207641e689c1027618f45d182b9021a333a0ecc0db240104e607480db0276250c225801315720874635847f13822be432380bf17f903a64a181d91286036c327813915f20a34520859b01d104e64a1829b13820ae455182f1148204e41438a7a85e30a344a1429b81b648044a181d9851e2ae206dc1d915f2250c06d827b02760a5c2cd82f083b3250c06d827b0276112c23f8297209d036e06d89430b86076455c82fb148107660ec89c1148209ec09d820b128602f457c91eb14f604345db40db9482250c06d829b15720bee17d82bd15f10bee13d813b05e31824238821c8537036c09d8a41128607644e0820b113e0a6c21b833d0c9e0a7c02e85a70b560c2481183f4853704ec13180bd15f1036e4a182f11572082c44f81d9138206cc09d8a4101d60bec0b280db08de051c90d829b00ba315217dc1d913820bc455c82fb21562b8a17dca4103b2270457c82b723d608ac55142f1948207644e082bd017e2be20ecca4105762ae416e82011406082c44f82c115f2192c09d80ed02a60bc40ec91c11286017462381c7052a29ea178ca4105822be415a903715450a6e09d844123ca2bda130c3a106c643a2123c02d177608541438a6e83770a341504129805a083c1e18adc824f0ab4153824d16d5044e020866681eb0cfc078d1d31b01032e0608216818723dc80584fa815f06b48618774812b3ac4130809480ff05f400a402f802a3dcc0be401f81963cda00ac07f002a08142a88009005e3ffc003800100662d2419f85270a26007a03fc01519b900be717801580120054733806d21ee00bc70f820d1e86014c003838d000a332c1a9801103be054c71182ef0226415a017c0151e86014c003838d00123fd475e8ccb1cce0d4c89a401580a6001c1c68009006608141078551005e3fd41ee820d002a01fc0368fa90a261d04293866d180a0f0203fc0051cca2e3463a81df1c06044c6e18247085100be0048053000e0e3401980050aa200bc03f8b8d1cd20bec7d18fa680ff00cc8ee8324805f002402980070066154401785131b3200d4293402f9b2201fc734400986da000e0058003001200bc6b1841708ee33c2017c00b1fea170c678840d1ab5002600582f51ab228ac201837c80073444004919300120a6c6b085130016)) (q (ReplayFast.packedGroup 6 0xaec2ca859901861ecc1f284db00ae166c05f81030a9614bc23880f30c82128c8d381df03c20a842e1829509ea340a041c5950b32030c3d9854b0356166c05f80f70b2a166406187b30a96166c05f810b131625b42cd80bf040e11c4041410b80ae166c2ca859901861ecc2a583e50a5e18b423881ab0b0a03940cf8237042a089c1b682cf012e126c25386410e421c743fa870b0e0e1c3c186841907a2082424480690d02099c0858439079908de0cf80570b2a166406187b30a960f94238859b093608dc4f484a7011a1c8c33a90be846f06ac238816780ba13aa02bc1ab0896015c2cc85950186166c3d9854b035602fc07bc8c9077e241c87088e081e7036c47380d78c8242a202bc0570b2a166406187b3093d015e2ca859901861ecc02b83e5017e10ec2a5859b0c5a329c32382dd01e6143406b40f38b2a1664061854b0b3618b421d8ca70f6647ec27a80bf00ae06ac0b38e6d07ca040c2ff864708620bf407b823901d60fe45ce88cb038e382202bc43b0b3602fc08180f30b3616548fd8e6d035603b406185990a9618b465384f50f660f94323805701ef3f2c31683dd00a6005c1f4849d04d2373c6c88b2b18a2001c07b8ddc80af16548fd85990a9618b427a87b307ca13cc5be8489093a002c02b866113fe35fa079c2b5035610ec8fd85950b36036421e844b1245030e2ff81ab0b3602fc323829f06320be42d581030186004c15080f301da059e21e844b11b1030e2cd80bf0186040c32385ff053e16ac2d482f909f616540b3823f046e308410081d317bd059e2cd80bf0206083423881ab0402074c0798167091e2e7491282650107020c3864265891e2e74870922482cf37b40ee8d82818717fc323859b05a6059c2ff8647053e16ac17c83190356166c05f84a1087a030c00941678bfe191c14f85ab05f20c6427d81ab0b3602fc0b382af05760b4c4d1898f04fa004c220837a82cf17fc323829f0b560be418c84fb035616542cd80bf05a630844d88103086a14e411b81671b4a0ad4220891a8357166c05f864708ee133415881ab04ca0b4c1a7426585a60e020d5c4cd0c8e15542ca85990f6604ec2a5813507ca11dc05f82e304ca26bc4e881ab0c860f1c85442e388ee16542cc854b0f6604ec09a83e505620aec12e8ac7078e0b8a158c4cd08ee16542cc859b017e191c4c28a3305622894169860708e21522169c4fb05a5152620483e50a961ecc24d813502760b8e17185488aab11c430345518b2a334a266c4770b3602fc2f084cd130a28941588a32899b178423b859b017e0f0223bc20d00850f061a78381855e0aec4d0437b855e0aec466432b91920ac447c4177889605da16bc0eb05ad04e60d5813884ef00541094219898208620bbc1a302ed09ce13b827281270cac049435b84f60d6a0c4c1890139096e1478ee68247017c0914219899a0e020f6c92904860f02036c009199600ac0368ff51e8e00140298fe3000e130c1bd8f6f1d2215a411d8f85080211dc79a406d9c7a0024733806d04b63fd47a380151d221ec410981f304321acc0f6454f85c63fda17fc00712523ccc20082fe8a5b0f24296454587a603422a1c28f054115067f2846a8a7f0f3c3f6915a8a5b0f2c0cc452b97420bc209ecf710279127e2a5821288bf007c003442d893e08ca136c94500ba0b9210ec45f1f6a466c266842d113a33f41bc8bca83fb07f410941d784da075a014c029043914a60148ef6864f00a4193429d80520a72243c029090d149e0148838809300a4024419580520652021c029008513a601484e8837300a40dc40bd805202f206bc02901ad0b0e01482c280a300a4028407b805201ea1ddc0290775094e01482528a4b00a440040838052020a1efc02907bd148e0148cb68a3b00a44b1451b8052307228bc0290fa514560148e068a2300a4560450f80522692281c029168913c60148ce089df00a460544ed80522a9a1aac02906a9138e01486f489bf00a46ec44dd805221ca26dc0291cd513260148caa897b00a4604400f8052003a25cc029110912c601488ae893b00a4580449b80522d4224bc02910b90dde0148376891f00a45ad446d80521baa235c0290e5d02a601480a8842700a4109444780521dfa0dbc029036d10fe014881a885300a441044178052210a206c0290f09102e0148782881300a44314403805221621fac02910d50fc6014885a87c300a442b43cd805221921dfc02910190ea60148882874b00a44364395805221ea1c7c02910210e1e014885086fb00a44124373805221021b6c029107d0d4e0148854869b00a442443438052211219ec02910fd0ca6014884a864300a440c43178052222a17dc02910450bc6014888685cb00a445042ad80522052155c02910e10a6e014884684cb00a441a425d80522232122c029118108ce0148892844f00a44304215805221a2107c029109d082e014880a841300a442f42078052209a101c0291039072e014880e836b00a443c41b1805221ba0d3c02910590666014883a82fb00a44154175805220220b5c029105104a6014882e824300a443b40f580522312078c02910a5036e014881281a300a444740c9805220da05dc0291065027e014883c813b00a4444409980522252049c029115901a6014886680cb00a440f402d912200a6032820b005200b4107806906e6) (ReplayFast.packedGroup 6 0x7423385970385007602984d8802b0004007801d002a0c041818e2f0385007602980158002003c1d0848b07364744326917d19a2007460d400f841a45f400780050fbd003e00191d1002a014412982bd05390006326800f00a6000421d836f005d008e1638003235500061068035001e09ec00090f7000605542388072801f003c0b4804306de47445bb400f801e0052000d1d10001005e03180da801f08340078035029e0a3c018400180020014011820500fe0e4400b801d03a901fe26384c115bd008e1068001000a008c00b83910532193419d83411fb1008e0008005050a0f740e184c109860e44011820d2326192414c82310b5a09e43e3846f05dd00060b480010f820da403f408b811602da04dc1d703fd020e238815480eb242402e83f480e724f484087f080e301cc024406d8abe2e7a01ccc95006301b464c8071191e327401882a1007230c464d8557167a1ce47c68075193e093c63f911518e101d664e8e3d18fe13146384031993601b464c815b193a135c2ab8c3100620c94638406d986201c46478c9d00da326a038cc9d05ea30c4647803318e2144c64d8351192901b60b48397192601bc4aa87390e823e343368c05054238f463f807118e1019e209836880bf19cc33886bb032e08f2021c169000100d60c4814f013a06b401a8043157a1dd433a8723029a027401a81ad16f23c142538ac3158a11c42a88fb70bbe274a021c09d029e47445618035031206b40218b790a7e1c84391817b011602243448675025e02cc018809d006a1f5c3ec80b901c21e045cb4043829a053a01acbf723a213ba00fca3311f60fc400f8a39006a0f1c0478641099e1c8c33a90c0806b007c51c83f1079e28c413b84f1006a007c51c854d11f628bc3cc907721d228d451b830d021e11145bc87210e1610941e98a32806b28b400f8a390a120fc451688fb003e28e40018a3b0c7600d43778749220227941f8805f21d20c34519844d06bd00d61f88a2d003e28e40018a3b0c761c8c5ab401f802a0fc41e283cf1462474451c401b834e0f141e789ad23a226d200cc03b0c8e2d2a001c00317120014001c03b00062dcc0298b6a80070064106801b008600ec5b98b6b05ba1ec41918f4f0a7a177430486470f9a000c03a91bd02062da41a240038076000c1cd899e8007007c01d801b00321ec41d8820d00862dcc1918f4f16d646f426f845f2266137c02187b10402074401b800316be01b454d81071655007e00d803b1e1a00643d883b1041a010c5b98b6b05ba0c8c7a7853d073210ec30484710bc2191c3e685ed0156040c89987c702c20bac8de92030402053c26e80a9074601747308c611f0229d4651401980762dcc87b803b00362dcc5b5853d07320a641918f4f0c12301c2f68019237a187400f8369097e3c340a9821304f610ec23883331faa028c2928137095e4054033808306920924008803481072ed426f845e803f00ec1098b7316d60a642f08c070c8e180c315910705b50066109803b00362dcc5b5853d07320a642ed899f00320d8c18082d4803300ec00d8b7316d606e410983230bc2301c3238369003e063c16d8fd50032411200fc01b00762dcc5b5853d0732040c1918f4f04f610ec30484710bc20ccc2f6801f176a1454812805d065623ea00fcf0d0692092401a803324261b8c337801f204a0f0201ac2490f5e2cc40de82f71a55007e058848f225a1bdc11d8d8a803700ec5b98437061200ec00f87b1076202f400d81030f62010c0418355032a001c6428c51199a00d40c6408383da0fac0c381bd189636a40ef8d7a803f006c109864700761f345b985db017a18245b581b9053208b413d8103087611c42f083090b66007c0f68354803f001c041801f1759020e19f81ed01360b241868aef11f501ee24b849b0576140a01dc5990b3600ec0e140578742053a01dc64700ae165400c803b006e01ec2e181ab0c0e177c1f780b504e2020c0f084568107015c01d83a080f7015c0d580bf0c8e181c76e83f3184a0e840104057810603b402b859b017e040c03d81ab01d60a3402e82a10b86315203dc0ed0106015c2ca859901861ecc2a583e50a5e11c40d5859b017e161405d807b034e125c14582c880f706a407582bb0466140c03d8343062e19042538b3f012e1c8438e81b10fea1c1c37d830d08320eb41e88371211243c406cc545005902ee04185950b32030c1f280bf01e602ec15a80d9067903ce07680bf0352020c0d580eb00ae166c08185950b32030c3d9854b07ca14bc23880d901ee0b2c15a849703320df407984a7012e190415187290fea2c5434a830d019205ac14a899a81ef05f41d4864107862cfc1d28295037503ce0d48497061e0df206cc5950b36036480c829503020b82076c08300ae16542cc80c30f66152c1f2852f08e206ac2cd80bf0b0a17b4076848f02ea082c1908429056a025c26d81a3094e190479c871d0e0a065c37d90a302b20eb2076c0570b2a166406187b30a960f9423880bf09b603b446e88c7035a129c320909a81db015c2ca859901861ecc2a583e501da23b41ff895881db068404182b5035603b42ca859901861ecc1f284db00ae166c05f81030a9614bc23885850bda023c07988f3094e1c8438e87230e0e065c37d86750836428c80d83ad016e05640ef8df881e7068404181ab01da)))) (q (q (q (ReplayFast.packedGroup 6 0x1d403dc00305f501d621f801f00ca01d403d85d3015e0834320864f040248048f5820b04f6072c29b81c70d7e080c2d584510b8e04fc186831f064229dc04b80f9075d01ee10685ed015e01ec00a82650aae10fc2c3801f0402480406b91eb0416072c0e380c5008e38c2062d1fd03a616ec2e18e2909920cac18f811680eb019403a843f04ca11d42e980af041a190403d80150b0e46a43b586cb02ba080c26483d30eae05c4801407580ca01ec00a80750b0e10fa03ac4750ba602bc10686410bfa1bc43b5876902e21c943658749094a400c21d83d1018a080c2198074818b10f421f40af815e02f417d40af815e1d3439282f7041a190423684a508fe10fa057c0af055a08341008635041502be03d801501b602f415e82fa80f7053c05782fb237a01ec82540af887e467c00f4075a1e60c8200fc0db057a0acc00a838f08fe007c13282c904f601a60a28126803f036c159838f057a005400781e91fc9006678b8712802b00642048015001e006423b40158402007c00a8075003201a4001840512060174057829d149d01d600a8ff70e521b54100801f0a8e000c00c8075018e0bb203acaab0033031403a801f00320054034800301da0fd416482b3018e100a076c019002a01a403a801f035e429439486d50a8e031400180c7051e1df2063c27b21d6186c313802316d5031600c801500d201d400f81af214a1ca436a80031be2031a03ac0c500ea03b4100896c81db080400c80c5002a0db44708ff708961c8c33a80150c8201a402e90c102f6480413d909281af06cc0b680cf806e033a00cc0d708e611fc03a80ed131a262401085df003103b600a8003149a0fd43cd814706e20dfc2078a52818b01d4062847108e609b40768ff90bbe2924855898881db09b4062847f00ea29344c68a3d0f35035e225847f00062422062c1f3001e005403a864100d203141039201077e47ac13d84cf08960f845bd87210e3a071c5cd81950d76065c87a901b01be0f342108226818b00543208069035a42a203ac003090201d400a8537034601a485287230e921c7c34787210e0e1c940a9864101ae111c1fa83bf091e1cdc2ad844b0f421414280851f0be217dc06284190e0a15ac0ec817702be078453540d7890201d400a81a300d2035a045c1a302ae3fbc81f40758116000c100801f002a12040a980ed057e031c03a84ea81db007c15f83f481170db4045805d11c1022e00a848106da13ac470405580aa022a00ac015003e061c0c4819900ba000c07681ad040a0614086813b03a3088c2259090830f000c8f587e90f62094c11491aa802b000c076819903a208fc142826705b20afc16d82090422062400a813b1132112c38e870f02ba061c087906283a30cf400f8199067e023410081d0867f000c076863d031206640d690bf0cea1c8c267813a80bf043402f433d83120cee09d844b1b810ce61e98422853b293483b879a828f122c0a3829d02d90b96240813a853b11a43e4839e80d30f3c204806900060fd2034c2e500d20a14133823f06fe0a74195ca6d032641c214ec26705ca01a411f837f06560b940348267047e0dfc19c8a3d05720a7219cc01f05660cae8f3840285cb08fc2e9828505ca088c22587210e3a1c2c387832b02ba0f3423d87a3053a47ac1f0415d88a229b4219831f03260f440ae83b686570b9411187290daa37c400f4327832a0b041ef4325858208ba191c0df02d9061614681848633192c3ee8492861f43a413b43098bf617e467342eb8772003a11bc2eb046d0b961df83cf031109b60f9800e845f09b4117894501d20b941e781ad068e2de429f872102f61a240978af501ca03ac4e1919f148508be11782e501d20f3c55d834702fd0bce83b800e80f709541794001800201ea0fec00103f90c06000852a85fb00042a040e9800203a2014c00100510be6000852885ef000419342eb8002121a171c0010a4d0616000818485c30004274413b800204ea16dc00107ed0b0e00082c285ab000421640938002024a092c00102490b4e0008524859f000431f42c78002148a15ac0010a390ac6000850e855f000428142a38002295a14fc00109dd0a7600084ec850b00041aa427d800214b213cc0010e2d09c600084e284cf000426f42658002136a129c0011e99093e00090128493000425842458002127211fc001093508ee0008bd88473000424b423780020dda119c0010f1108c60008b74845b00045474215800211aa109c0011ea108360008428841300044c54205800228720ffc0010751075e000892683ab00044fd41d1800227a20e1c00111e506ee0008ac8836f000454241ab800225620d0c0010489067e00082328333000410a418f800206620c6c001136906260008906830f000452e417d800229ca0adc001153d05660008964829b000448b413780022372090c00115b1042e000812081eb000407a40f1800203c2083c001150103de0008a6881e700044fb40ed8002298a070c00112ed030e0008996817f00044b340bb800227ba05ac001152102ae00089368153000456a40a38002278a04ec001140d01fe000896a80e7000456e405180022ca2021c001163500be0008a92803b000450a40158002297a007c2130003000c1068001001e00741d0839b002a47448be8495036e118c19c8368803b000400783010606) (ReplayFast.packedGroup 6 0xb400c84731fee1c8c3a486750e3a1c3c37d844b079e06b4119815307c624e402a8793018a3f9c1d38359043642f43ba807b232d00b600b80190036000c00b83cf006a01cc0168079159e122c1f18055007a0d2c3388fe70df602cc76c4079802e000c016801b079e06b4119847f00f212aa039c003002e00b400d807300f31c8c33a803d802e00f402a4073879e3fdc461847f135d01566f08ebe807b005c1f1801b079e03147f3808f0a6a4304498847f218a006c0d683cf000608cc255871d0df6015400b83e3083a0ccc0628fe71db242f410d83a7198214047c3831a805b09bc569401b8036005a015c2cd0b4a1cd200dc25d0896007a00cc13b089602aa00bc003005a006c119801917e600ac5f284a90e4619d400b89b715a600f449c4017803200ac1198bf317ca12a43918675003600b400b89b3159e00f449a4017805a006c119801917e600ac5f284a90e461d2433a871d0e1e1bec00b818d0f4e01e41b88073135a42f4251919704360e9c03dc37500b2021a03cc5d308ba05e486088ce80e72fcc254818d21360ee44b84017846600645f9802b17ca12a4016801b0e4619d43908689002e04ec498805d218203fc0bd8157025d005e119801917e600ac5f284a90e3a1c3c83d83711daa00b400d87230cea1bec49283db007a02ac3c9909b00e624cc49788e70c160c3418f892b002e43b2039d0bd0946086c1d3837500f20f9a01ec05d09c242fa016c23300322fcc0158be509521c743878099005a069c76a825d0582036400a801f097248b405782870361006e119801917e600ac5f284a90e3a1c3c157801b007a0f3c04c80c7005900f61578019003608cc5f9802b17ca12a438e870f00e6031c0904019805600f403d82af003206b41e780730242093c05584b30ba6017409d87210e3a1a2438587070e1e057405482130846036c23c908308b2305c186817d02b609ec1b88015181e0ed200cc3a30466067c04c802d0a36174c12e8019068614dc28b84a90e3a065c387815d01a2036423c845920061d840bc81f6803300b42e983b921d245841b8830d01a203645b1845902e6006203dc03d02a600ac119807b013200b428d84a50e3a1c3c01a808101670dc45d2800a815b0ee413b40818ba60ccc83c817100d501ee015807b15b602048ad803d03de02b4565830f018a2b4c186833915ad02b68ad87230cea023c860893880f700ac75a808122b61c8c3a4807b007a0ccc0a9802b015a02cc044800b00220022059d15b0e4619d48608934815b08cc01e85d3035a0ccc0a9806a810f044c8904081807a0ccc0a9802b0466067c0398121049e06b4042403d815a035c0a9802b007a093c28d8be922b6142403087210e4614fc37686750e9202241b08087096e432a01ec0ad01ae054c0158233094a1c8439186ed0e1619d43a4808102422b6c01687e10fc6142403d81ad00c21e7c02a80871f6614fc87683610c2e14cc0448033007a427c5cb866702220c72040c51701ae02b40a9808101ae0022043c0610165020611984a50e4619d438e870f0e421bb4040819f00e601842e98775016e06ec0438179011a022422e845b03aa0dc42a683bd061a0d7c1ae8507082200f420086f0810308cc25287230e921c74387850921963ecc29a80ed081a102c04c808100f6199c7c8853b22e236d41ec825c81db14247d985310a6a12943918749060e1c8437680610a7e0d840bc808908ba427c0848f88815b035c0a9802b04660bc409c822f1ff62adc042c5d300d501ee28285210ab101ae0058009071a0044035806f08b900ae076802b00f602b404281a7001e145c01a9193072a067c2459077055e0c5c29a8fb303c2097423f82b71a6a03be0028014810b003c076805d005608cc042813e815b02b4076407b81da01ec056c09900ba24e203dc00f005603e47bb807b02a603ba015c00f00f600ac5f980ed08aa08cc15784ad0e3a1bec08b805d015a233c49c80ab125e41fc24187ab074e0dc4660821b05721bcc48d86e723d24224684910e822f03e40d3402b81da115411981530056145c206840b033e02648c983950596175401a907701020abc18b8667095a14d43d586531f221c747d987310a42147c66086fb0a021cac2d083aa8057054c0158455046601740558117027f01ec4974117835a14d454187ab084e3302076c233022e128c00780ed00f606ea076c0ed022e003c09f8233094606b48ad853f0e4205ec3448035091641dc4978323025d04fe11984a300f626b208bc0ed0132069c0078035091641dc157825d08fe331a076c0ed01f3026415c9193072903b607682af05e60a7a076c2330946068c2568723006a19d405b808d01da2b2c83b89fc81db09dc11980ed006903be8c98a9881db128c83b81bb09062b1c275892e81b710f43d140d786020f2416a401780c2005a063d07b06e20baa062c31f061d02be12e81a7177206c204bc2df09cd01ee83b803480e3105403840758f6209343f4407181de005201dc03b093101961d98070803f01d404b8065087e000c17d801f02ea3d241608203002a0804106820b0a6e01ec00f81750c9e0b1c02682ad0a12405a03dc09700ca007c0ba847d00f501d6001807505f5025e00182fb003e05d415c9193071d01d600f8175057e036a00fc00305f601d400f843e80eb01d451e814e80eb)) (q (ReplayFast.packedGroup 6 0x1c3c37d800d0a42147c31d878f010a23b485e840f04360e9c03780410cce1b6439c91210e96022a042c04f0066015447481c300f6003c09a847f1fee1c8438583cf004201b400588f105ea0da41868b49210e085c14a88e28067013c0e1807b001e04d423f8ff70e4619d4039863b001a008400182d901fe14644768077006609ec90088c70bee055c81f82f51f8100ce00782d90042013c03981c300f604d423f8ff70e4619d428c88ed00ee00e414b82dd002a0adc472803301be412427c4077826a10f46f088f100da23a2019c039001e0a5c00a8587010a013c14a88e300e6070c03d847f1fee1c8c33a851911da1f3c04480ff0e421c1c35d800d0a42147c31d8791207e106401983d100ee23c487a83d507ae0722042c5c3000e1bda03bc1c3086623a42848cd6809f01ec007805d009e00e414b8015026a03ac31e847f0265013e03d805d001e09ec143828d2402005402380bb00ee25ba023c075001d0036007807b008e0174006829500720a3403a8014801b021403d804700ba18f400680bb01c20a1c8588134801b021403d8047034a0174007864f05b20f3c027848311860ae427582e701fe1f3c390858502f61a24160800d002a13f416380c118d9013e4b7810d050e013a042c07b008e0694010800f02a648048cf8a3d04f60a5400a8087056e03cc4fa863b079e048c23a8084808f003c02388c72402467c14a8015010e0adc472404780f6070c00783cf00e6120c173905d0b0a14d43d888ed0582005402382c7042d021e115863680f7003c0018353004201ec241847506fa28f41c3407b803e003c039807b004203c432080930792021c14d804909521c84344806d041e043c04e908280db1144195838300d9024e00f807300f603c432084ab0e421a240498e210a120a6c02480f1001e190404c820f021e1f9404ec141050e005403a8372813303c4320864f08a201348fd827b16f60dca049c07b199603c42a98cc8811f0a5c00a407b8042015414d800f00e6007c001807d011e0e1c51e807b0572464c20b408f8092003c23a80f10c82193c25487210d12023c1078451009a47ec13d829706e6005408681310269023e09a8f4907a60df416b919f0029021e1e183cf065101b618f83650432047c181806c8103014c1b7407d86a6017447a407b86fa01744634073835a06a400f4021813a0d340a7805d00e600840018a0900ef120c275813480e70d34007814f00ba0694001919f23d628240a189eb021a013e0e881348037112400d4049889604d201ec265046e150a01dc24904ca0c2c1984035825612ea013c919057e232a00bc003045d0046013801104f6005c01a811900760c6201ac017002209ec01392010931005e00880270876005c62f849123260904013801104f6001c62f849902c645dc00787b9033603f4248811500ee3fd471e81c1043a0e2c23085b1039e134a008c007002211c421d80348023009c238843b000612649008010806f00bc54681b521c227c2013c007038238f47fa80370092009c21d80df1d8e034c5888003092a2dac0a583850f7618e4327803c80930014003402788e210ec0278017004e09ec0aa4027809e0124245816102c6001c0e08e3d1fea03ec07e800f014211443e58b6b23360b4c24683150726009c0e78c910712134a027d19f000d012603d800f00e6001c02487b906f2114c08e842f0cc20bf4005404980f6003c03980030092126424a9077042a0cd4027821680f7001c024807a80e70124003807300f7114c12b82c480e7012423880070876114c039824b1f4101ce00b890f02a901262388007087609ec01ac2970023055400b40078022040c0b18007006e0ba2003c0070022040c3e3847100f601cc21d80df032600d40248201002e38f41ad8154806b11c421d83b3063e0e6c0a7800300fa48048f5827b14fe00d417091d9012500d65c8814e800f0044081807308a610bc1bc842b226601ec01a85c3000e0c4419640079e1a054c1d9839b04e202e4003800905fe44d45af40358022040c0398453085e0de405e807b240238f400a803507662f4c10a91fd1ed500d61cd8eab0add004608180730022114c215807b002a0e8413880b9017a00d42e180e304be08ba01ac3a10172053c13892011bee0a2c01a4011866601ec1d0815300e61f1c05c8081063e10ac122811b000e00241c6801100de3c8c1fd8f1e810310ec06f800300fa06cc067407d829e00d41678f9f00fa043c170817e80f71b940394079a4022762039c0372216199408280cd0fcd01ae327800e80c3095c00a405580c2018c00f403d803212e412d84f6805b007c22281a0803704ec2368019087602541dd8003068e006c238802d007200f414c816d04aa0c2201ec293057a0052016c27b122a05b43fb8e3d065d006e1e78019059209ec140891505662e3c14789208033005c0018233003600b400c803d15a611d42e9807300aa0f3c0d6833300d501ce00d8017000600b400c83cf035a00f456990f90e3a1c3c37d843b1daa0f440398acd22fe0154186831f074e3f9a039c01b002e000c0168019079e06b401e8ad321f21c74387907b06e23b5437d841f074e02b4563403d807a006c00b8003005a00642398ff70e3a1c3c37d844b079e10ec1f1893900aa233c0628ed51fce0f441d3830d22fd00f600d80170006) (ReplayFast.packedGroup 6 0xb47fa800582da05940029176805b171c2d58477012a161c4ab8f5b03be38aa015c003004a080400680ef046a000411780e9005611c4018402b804a080400680ef046a0a54000822f01d2256c1608de7025226fc2a7402581de08d40158007004a014c2e181ec805700940298268804b03bc0008025017a08bc014c2bd00310096077823504f6000c00c8029097a0aec15e823b11be009425a89d5038a0be2014c0030002101c077400f9ee20b4a000c0810b8600a400080ef046a0204003800f05ba441431b802b23d60352014c029001d008e001859e801f03bc11a8081000e10ec000827b02da020c00c40018102170c029800101de08d40408007004600ac14a847702de0d12000c0ef046a020421d802304f6006400780a7000205fa015c4cb037a0c4c1218ea703be312a011c0ef0046020401481b9046a07f4007829903f609ac0e6819b0006171424a84650135008e011802980a6019a011c05301de08d404080070b86000c15240218a22287c01c400983ae0acc03f4005801a004c01087a100e60e84238802b001200a400285050aae077c01f8c7b09aa310a002c00f001a004c01087a100e60e84238802b0052071c016839b000a005416f836f06d2001c0328279012e008c265402d852a0aaa014c009074211c413d80130c8201cc01481e50d421c94254843b00e6003400983a108e200ac1b7846c805301cc0068013005600843d0800f0a0a155c01f80291a0e13547024029800a0a541f54009805a0e8423880730026429438e800d0a6e38840158029001100b60028015074211c40398013214a1c740cb87210d12003429b8e210a0a417401580210f4209ec0ef8009005a00bc0fb8c7301224342017c4d5001500b62258bc0805719041e790a8805300340098537032e07d40fc817b00421e8413d80730a0a001426a8015007e00a402d80e703c61a7c0964029801a14dc0cb81f51f7a0adc5ac40218026007c1e7800d0c8201cc84d8ff708e2014c02b4013801e004c010800d005209ec00182970b860a5400a8007008208b409d8263026201441fe802e805300840019201005a00e409d802b00ba068407a818f005212148ec402d808e00ae900800300fe04dc16080428027003c01680130056005413f91fb029900ae13d802a8027003c0108049002a0a5c1188012809300b4007800300fe0084006804124020b0409b4041800601fc0ac8295029a1e1c35e8725046201cc5c0813a805b003c0108041005a0684001804d021e03d4009829700920052020c00f00420034039805d0006013401c8297052a0054116805f046207c43438689032e1ae4390823d005e041c0208c28809b09ec023c28d008700ac00a4021808e0084021833b0031010e0218021008e0034039800320a201640278297002a013402fc3670cea1c8c02f802f21f2230c05a80c3147a041a02cc64f0b5609ec2e640438042011c00680730876114409d80e900c6370400c800300860164143810b005e023431e8ed280b3000c0068039052e170c00a800704c603d4017805f06cd010e039804700421144074804300c6000c14a80f516ce00e49008b49051a063c15c8cbd002a05440ff4043887600341b3808d1b823b4c33880190c22065c14a8bf88043011c0218451027609c410a80e90796003c00180f504461c8434487f30216047414a877b16920082021c047001a010c10a80e900c6113c0079051058604f40e38c668087010c8c282448087010c027827b008e003c163800320a20054026c0f5009a042a027c5ab00d61732021c06d008e01741e2804300723d2c14381b680870f14023806d04f6003c163800320a2005402181b7009b0434024cbb70275011e02382f704ca01b40a7404784ee013407480490356114400680730006414403f814d14ee1abc39290f9118602fc023814e809b003400f808d00e6015405b86750e46003c16c800300fe378478240498b561144536831f0866060c00780030c9e3f242e3829716ba0daa023ca3d026d010602390ab147a0102023c471008e0b9411c80c305220054001907501460adc158404785c604ea020c2a3027500de10f879703160a9a019c201001900c616083270e1a04a2015c47700064804100864f1f9206040938047001a01d40158031006e007c17b82650066010409e902b03ba40c2018c2570b960304008848103b60882015c049056209f4015805d00620a1c1e780c28057063c0b5809f0252088c31e85370baa0134392802b0191011e3278fc9033a003403a8477008e012402782230e421c8c35d867506ce063c0b587a1038e0a1c87a8129009a0322027c09f13320d5c0514049826e237c871801e808f11dc327800d00ea011c01b8257019500de07282a1050e00dc15c8485074a059c07b4047803e438403f82b903ad010605881e10b2608045a480dd06d100ce3278039016208042c980c100ba2d247fa826506d2277c052816906063d8a010c305197900760d6801e801b003c001800d00f600741e7864111ea01f40108039052a27c40248b7a8043000c00688f5050e0a344f8804700290036007804f03860084001864f00f60b6409a847f1fee1c7437d803300aa23a4006843b087a01dc47888ed0b5601341d385c7052e0c344868124801b013c019805500f601640e1813508fe3fdc39186750e3a))) (q (q (ReplayFast.packedGroup 4 0x3e2379105000600142e5921906d613fc60f800e8023002c0018005002210ec027919304a2017c19b9007008d00460058003000a172c0239007009d00362c4800b80060014018802d003209b40058061007a172c3e580110202307c010802f056a3dc41b4801102d2012c006803b07390086136800b007a00140308b6b008200640018020801709b400c802d00620014001802500ce05b4237847100160dbc21d845102aa0a3c1208191006a16b401f8274806b01341f68d68801705b4238800505ea0c2c005803704ca0a3c01c803502a900961368019005a00c40028003004a00840248057002a01645b482b4804b09b400c80050006008400a805b0049008e11a8022801b09840064007846a001a01bc3b90019005601b801480d308d403c406780d20052032c4d10019018e11a844280bf08d4123405d846a142a02dcfe5001901662a5800c80af052400a4053801a09cc00a4051801a300400a404f846a0bba026c259002901261128014808f08d48d540418552003201fc24d002900f612580148063070400a402f81f60052016c1bf002900ae1448018804b0bd401e800a800b0014012827b00aa004c28481eb0d3a1d1c10086350019004e1008012800b000c077823500020094015805305be080414a83eb005a001c002402d845e) (ReplayFast.packedGroup 3 0xc19288d0801300040038017000e00040078019121e0a3c00a891c800f001c015828d0066004c00f801d0c824512003c00f00aa000c0028001003209b4141828f000e0bdc03380510482002c0e2801b0f2a1c8434e81e70a120022005c031000a01940294007800613dc00a80268003002c0068007000234ba007c08f0085002e005800124020034005800f0b1200442728023200e193c00182d11f82273a008c0010b261624038833700ba0a8465a8daf02ae090c76d80451c8d003e005803312be00342c48368801b002c000804280170014005800d000e34ba006c00b001a0044007843b02da11c400c802b02a9)) (q (ReplayFast.packedGroup 1 0x8bc014920100c500260008005000e00e402a800f0032000c11780e90c763ee43698725057e0f7c03383bb04462472003c0050002001c004828d00d2) (ReplayFast.packedGroup 0 0x280070072000402a80030012))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok25454 : (runProg 6 (evenMask 217) (s25454,get4 s25454 0) p25454).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H1_R1_H3_R1_H1_R1_H3_R1_H3_R1_H3_R1.H4 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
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
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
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
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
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
  have Z671 := (m.sepC 13 (by decide))
  have Z686 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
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
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
  have Z736 := (m.upC 14 0 [10, 30] (by decide))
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
  have Z753 := (m.upC 14 1 [10, 46] (by decide))
  have Z754 := (m.upC 14 1 [6, 30] (by decide))
  have Z755 := (m.upC 14 1 [6, 46] (by decide))
  have Z757 := (m.lowC 14 1 [15, 12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z763 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z766 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z767 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z925 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z979 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z990 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z993 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1257 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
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
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1295 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1298 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1301 := (m.upC 25 0 [27, 29, 57] (by decide))
  have Z1307 := (m.upC 25 0 [29, 9, 57] (by decide))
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
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1357 := (m.upC 26 0 [24, 10, 58] (by decide))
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
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1454 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1492 := (m.upC 28 1 [24, 12, 60] (by decide))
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
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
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
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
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
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1891 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2037 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2087 := (m.upC 40 0 [41, 42, 8] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2090 := (m.upC 40 0 [41, 44, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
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
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2153 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2155 := (m.upC 41 0 [45, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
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
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2331 := (m.upC 44 1 [45, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2349 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2355 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2361 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2373 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2399 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2400 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2468 := (m.upC 47 0 [45, 39, 63] (by decide))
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
  have Z2522 := (m.upC 48 0 [56, 16] (by decide))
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
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2543 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2546 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2549 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2576 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2596 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2634 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2635 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2743 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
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
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2926 := (m.upC 56 0 [58, 48, 40] (by decide))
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
  have Z2984 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2988 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z3002 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3006 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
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
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3138 := (m.upC 60 0 [62, 52, 44] (by decide))
  have Z3140 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3152 := (m.upC 60 1 [61, 62, 52] (by decide))
  have Z3153 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3154 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3163 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3164 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3165 := (m.upC 60 1 [62, 52, 28] (by decide))
  have Z3166 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3175 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3183 := (m.upC 61 0 [60, 57, 45] (by decide))
  have Z3186 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3189 := (m.upC 61 0 [63, 57, 45] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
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
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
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
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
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
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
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
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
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
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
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
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3934 := (m.poolC true [35] [16, 32] 0 1 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3992 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3993 := (m.poolC true [7, 25] [16] 0 0 (by decide))
  have Z4000 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4005 := (m.poolC true [7, 31] [16] 0 0 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4061 := (m.poolC true [11, 22] [16] 0 0 (by decide))
  have Z4063 := (m.poolC true [11, 22] [32] 0 0 (by decide))
  have Z4077 := (m.poolC true [11, 31] [16] 0 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4132 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4136 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4145 := (m.poolC true [13, 31] [16] 0 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4320 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4324 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4372 := (m.poolC true [25, 26] [32] 0 1 (by decide))
  have Z4375 := (m.poolC true [25, 28] [32] 0 0 (by decide))
  have Z4396 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [25, 44] [32] 0 1 (by decide))
  have Z4420 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4424 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4517 := (m.poolC true [31, 37] [16] 0 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4533 := (m.poolC true [31, 44] [16] 0 0 (by decide))
  have Z4535 := (m.poolC true [31, 44] [32] 0 0 (by decide))
  have Z4536 := (m.poolC true [31, 44] [32] 0 1 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4552 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4593 := (m.poolC true [37, 41] [16] 0 0 (by decide))
  have Z4601 := (m.poolC true [37, 44] [16] 0 0 (by decide))
  have Z4621 := (m.poolC true [38, 41] [16] 0 0 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4653 := (m.poolC true [41, 44] [16] 0 0 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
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
  have Z4750 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 22, 44] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 25, 44] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 26, 28] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 28, 38] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 44] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 44] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 44] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 44, 55] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 44] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 44, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 44] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5914 := (m.poolC false [33] [30, 46] 0 1 (by decide))
  have Z5922 := (m.poolC false [36] [30, 46] 0 1 (by decide))
  have Z5942 := (m.poolC false [51] [30, 46] 0 1 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 43] [46] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 20] [46] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 36] [46] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 39] [46] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 43] [46] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6144 := (m.poolC false [9, 39] [46] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6160 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6236 := (m.poolC false [18, 20] [46] 0 1 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6268 := (m.poolC false [18, 39] [46] 0 1 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6276 := (m.poolC false [18, 43] [46] 0 1 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6284 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6300 := (m.poolC false [20, 24] [46] 0 1 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6316 := (m.poolC false [20, 34] [46] 0 1 (by decide))
  have Z6320 := (m.poolC false [20, 36] [46] 0 1 (by decide))
  have Z6324 := (m.poolC false [20, 39] [46] 0 1 (by decide))
  have Z6328 := (m.poolC false [20, 40] [46] 0 1 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6340 := (m.poolC false [20, 51] [46] 0 1 (by decide))
  have Z6344 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6348 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6424 := (m.poolC false [24, 39] [46] 0 1 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6440 := (m.poolC false [24, 51] [46] 0 1 (by decide))
  have Z6441 := (m.poolC false [24, 53] [30] 0 0 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6476 := (m.poolC false [27, 43] [46] 0 1 (by decide))
  have Z6480 := (m.poolC false [27, 45] [46] 0 1 (by decide))
  have Z6484 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6544 := (m.poolC false [33, 39] [46] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 43] [46] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 51] [46] 0 1 (by decide))
  have Z6561 := (m.poolC false [33, 53] [30] 0 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6576 := (m.poolC false [34, 39] [46] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 51] [46] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6604 := (m.poolC false [36, 39] [46] 0 1 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6612 := (m.poolC false [36, 43] [46] 0 1 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6632 := (m.poolC false [39, 40] [46] 0 1 (by decide))
  have Z6636 := (m.poolC false [39, 43] [46] 0 1 (by decide))
  have Z6640 := (m.poolC false [39, 45] [46] 0 1 (by decide))
  have Z6644 := (m.poolC false [39, 51] [46] 0 1 (by decide))
  have Z6648 := (m.poolC false [39, 53] [46] 0 1 (by decide))
  have Z6652 := (m.poolC false [39, 57] [46] 0 1 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6664 := (m.poolC false [40, 51] [46] 0 1 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6676 := (m.poolC false [43, 45] [46] 0 1 (by decide))
  have Z6680 := (m.poolC false [43, 51] [46] 0 1 (by decide))
  have Z6684 := (m.poolC false [43, 53] [46] 0 1 (by decide))
  have Z6692 := (m.poolC false [45, 51] [46] 0 1 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6704 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6708 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6710 := (m.poolC false [53, 57] [30] 1 0 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 18, 45] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 20, 24] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 24, 27] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 24, 36] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 24, 45] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 36, 40] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 39, 40] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 40, 43] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 40, 45] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 40, 53] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 20, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 24, 34] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 24, 36] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 24, 39] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 24, 43] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 24, 45] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 39, 40] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 45, 57] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 18, 45] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 24, 36] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 24, 43] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 24, 45] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 39, 40] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 40, 43] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [18, 20, 39] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [18, 24, 39] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [18, 24, 40] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [18, 43, 57] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [18, 45, 51] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [20, 24, 33] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [20, 24, 39] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [20, 33, 40] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [20, 33, 45] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [20, 36, 53] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [20, 36, 57] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [20, 39, 40] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [20, 39, 45] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [20, 39, 57] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [20, 45, 51] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [20, 45, 53] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [20, 45, 57] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [20, 51, 57] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [24, 33, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [24, 33, 45] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [24, 34, 53] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [24, 36, 39] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [24, 36, 51] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [24, 36, 53] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [24, 39, 45] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [24, 39, 51] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [24, 39, 53] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [24, 40, 53] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [24, 43, 53] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [24, 45, 51] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [24, 45, 53] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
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
  have Z7680 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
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
  have Z7774 := (m.poolC false [34, 36, 53] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [36, 39, 40] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 39, 45] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 39, 53] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [36, 43, 53] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [39, 40, 45] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [39, 40, 51] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [39, 40, 53] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [39, 40, 57] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [39, 45, 57] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [40, 43, 45] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [40, 43, 53] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [40, 43, 57] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [40, 45, 51] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 53] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 53, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h20 h30 h38 h48 h68 h76 h82 h84 h86 h88 h94 h104 h106 h112 h116 h124
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := posOk (f:=f) (i:=82) ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mpr h82)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u18 := (R u82 Z864 82)
  have u22 := (R u86 Z1076 86)
  have u85 := (R u88 (R u86 (R u82 Z1103 82) 86) 88)
  have u70 := (R u88 (R u86 (R u82 Z1114 82) 86) 88)
  have u118 := (R u88 (R u86 (R u82 Z1115 82) 86) 88)
  have u24 := (R u88 Z1182 88)
  have u49 := Z2507
  have u113 := Z2508
  have u60 := (R u124 Z3071 124)
  have u63 := Z3230
  have u127 := Z3231
  have u81 := (R u113 (R u82 (R u65 Z847 65) 82) 113)
  have u47 := (R u63 (R u48 (R u15 Z2411 15) 48) 63)
  have good : Claims4 f s25454 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R Z4664 u106 106),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u88 (R u86 Z1210 86) 88),(R Z5466 u106 106),(R u88 (R u86 Z1210 86) 88),(R u88 (R u86 Z1210 86) 88)⟩,⟨Z2144,(R Z6632 u104 104),Z2144,Z2144⟩,⟨(R Z3224 u118 118),(R Z7297 u85 85),(R Z3224 u118 118),(R Z3224 u118 118)⟩⟩,⟨⟨(R (R Z271 u22 22) u38 38),(R Z4842 u106 106),(R (R Z271 u22 22) u38 38),(R (R Z271 u22 22) u38 38)⟩,⟨Z1397,(R Z5622 u38 38),Z1397,Z1397⟩,⟨(R u48 Z2361 48),(R Z6808 u68 68),(R u48 Z2361 48),(R u48 Z2361 48)⟩,⟨Z3417,(R Z7595 u118 118),Z3417,Z3417⟩⟩,⟨⟨(R (R Z507 u76 76) u106 106),(R Z4971 u76 76),(R (R Z507 u76 76) u106 106),(R (R Z507 u76 76) u106 106)⟩,⟨Z1750,(R Z5793 u38 38),Z1750,Z1750⟩,⟨(R u20 Z2654 20),(R (R Z6925 u70 70) u104 104),(R u20 Z2654 20),(R u20 Z2654 20)⟩,⟨Z3688,(R Z7761 u118 118),Z3688,Z3688⟩⟩,⟨⟨(R u79 Z742 79),Z5105,(R u79 Z742 79),(R u79 Z742 79)⟩,⟨Z1900,(R Z6164 u118 118),Z1900,Z1900⟩,⟨(R u113 Z2958 113),Z7062,(R u113 Z2958 113),(R u113 Z2958 113)⟩,Z4000⟩⟩,⟨⟨⟨(R u65 Z27 65),(R Z4748 u76 76),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1265,Z5522,Z1265,Z1265⟩,⟨Z2203,Z6700,Z2203,Z2203⟩,⟨(R u127 Z3251 127),(R (R Z7380 u104 104) u116 116),(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨(R u79 Z340 79),Z4867,(R u79 Z340 79),(R u79 Z340 79)⟩,⟨(R u30 Z1454 30),Z5662,(R u30 Z1454 30),(R u30 Z1454 30)⟩,⟨(R u48 Z2465 48),(R Z6839 u68 68),(R u48 Z2465 48),(R u48 Z2465 48)⟩,⟨Z3514,(R Z7631 u116 116),Z3514,Z3514⟩⟩,⟨⟨Z567,(R (R Z4995 u76 76) u106 106),Z567,Z567⟩,⟨Z1797,(R Z5842 u106 106),Z1797,Z1797⟩,⟨Z2764,(R Z6963 u70 70),Z2764,Z2764⟩,⟨Z3760,(R Z7798 u104 104),Z3760,Z3760⟩⟩,⟨⟨(R u15 Z760 15),(R Z5131 u106 106),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨(R (R (R Z1976 u70 70) u104 104) u118 118),(R Z6312 u85 85),(R (R (R Z1976 u70 70) u104 104) u118 118),(R (R (R Z1976 u70 70) u104 104) u118 118)⟩,⟨(R u63 Z3030 63),(R Z7100 u104 104),(R u63 Z3030 63),(R u63 Z3030 63)⟩,Z4132⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4800,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u30 Z1301 30),Z5548,(R u30 Z1301 30),(R u30 Z1301 30)⟩,⟨Z2246,(R (R (R Z6728 u68 68) u70 70) u116 116),Z2246,Z2246⟩,⟨(R u63 (R u48 Z3272 48) 63),(R Z7429 u85 85),(R u63 (R u48 Z3272 48) 63),(R u63 (R u48 Z3272 48) 63)⟩⟩,⟨⟨(R u1 Z411 1),Z4891,(R u1 Z411 1),(R u1 Z411 1)⟩,⟨(R u30 Z1519 30),(R Z5720 u38 38),(R u30 Z1519 30),(R u30 Z1519 30)⟩,⟨(R u113 Z2526 113),(R Z6862 u68 68),(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨Z3598,(R (R Z7671 u104 104) u118 118),Z3598,Z3598⟩⟩,⟨⟨(R u79 Z645 79),(R Z5015 u76 76),(R u79 Z645 79),(R u79 Z645 79)⟩,⟨Z1825,(R Z6000 u68 68),Z1825,Z1825⟩,⟨(R u127 Z2840 127),(R Z6996 u70 70),(R u127 Z2840 127),(R u127 Z2840 127)⟩,⟨Z3816,(R Z7829 u104 104),Z3816,Z3816⟩⟩,⟨⟨(R u86 (R u82 Z908 82) 86),Z5154,(R u86 (R u82 Z908 82) 86),(R u86 (R u82 Z908 82) 86)⟩,⟨Z2037,Z6448,Z2037,Z2037⟩,⟨(R u124 Z3110 124),Z7131,(R u124 Z3110 124),(R u124 Z3110 124)⟩,(R Z4396 u106 106)⟩⟩,⟨⟨⟨(R u20 Z160 20),Z4818,(R u20 Z160 20),(R u20 Z160 20)⟩,⟨Z1364,Z5580,Z1364,Z1364⟩,⟨Z2329,(R Z6769 u68 68),Z2329,Z2329⟩,⟨Z3326,(R (R Z7468 u85 85) u104 104),Z3326,Z3326⟩⟩,⟨⟨Z463,(R Z4952 u76 76),Z463,Z463⟩,⟨(R Z1655 u94 94),(R (R Z5754 u38 38) u106 106),(R Z1655 u94 94),(R Z1655 u94 94)⟩,⟨(R u49 Z2549 49),(R Z6880 u68 68),(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3639,(R Z7738 u116 116),Z3639,Z3639⟩⟩,⟨⟨Z704,(R (R Z5039 u76 76) u106 106),Z704,Z704⟩,⟨Z1844,(R Z6080 u70 70),Z1844,Z1844⟩,⟨(R (R (R Z2906 u104 104) u116 116) u118 118),(R (R (R Z7020 u70 70) u104 104) u118 118),(R (R (R Z2906 u104 104) u116 116) u118 118),(R (R (R Z2906 u104 104) u116 116) u118 118)⟩,⟨Z3866,(R Z7850 u116 116),Z3866,Z3866⟩⟩,⟨⟨(R u20 Z990 20),Z5186,(R u20 Z990 20),(R u20 Z990 20)⟩,⟨Z2099,Z6568,Z2099,Z2099⟩,⟨(R u127 Z3154 127),Z7158,(R u127 Z3154 127),(R u127 Z3154 127)⟩,Z4533⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),(R Z4733 u76 76),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u88 Z1218 88),(R Z5480 u38 38),(R u88 Z1218 88),(R u88 Z1218 88)⟩,⟨Z2149,(R (R Z6648 u104 104) u118 118),Z2149,Z2149⟩,⟨(R (R Z3228 u94 94) u118 118),Z7326,(R (R Z3228 u94 94) u118 118),(R (R Z3228 u94 94) u118 118)⟩⟩,⟨⟨(R u15 Z302 15),(R Z4850 u38 38),(R u15 Z302 15),(R u15 Z302 15)⟩,⟨(R u20 Z1405 20),(R Z5633 u106 106),(R u20 Z1405 20),(R u20 Z1405 20)⟩,⟨Z2382,(R (R Z6815 u68 68) u116 116),Z2382,Z2382⟩,⟨Z3434,(R Z7609 u116 116),Z3434,Z3434⟩⟩,⟨⟨(R (R Z511 u76 76) u106 106),(R Z4978 u76 76),(R (R Z511 u76 76) u106 106),(R (R Z511 u76 76) u106 106)⟩,⟨(R Z1762 u106 106),(R (R Z5801 u38 38) u106 106),(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨(R u20 Z2666 20),(R (R Z6934 u70 70) u85 85),(R u20 Z2666 20),(R u20 Z2666 20)⟩,⟨Z3718,Z7765,Z3718,Z3718⟩⟩,⟨⟨(R u79 Z746 79),Z5110,(R u79 Z746 79),(R u79 Z746 79)⟩,⟨Z1907,Z6248,Z1907,Z1907⟩,⟨(R Z2986 u60 60),Z7067,(R Z2986 u60 60),(R Z2986 u60 60)⟩,Z4012⟩⟩,⟨⟨⟨Z35,Z4755,Z35,Z35⟩,⟨Z1274,Z5529,Z1274,Z1274⟩,⟨(R Z2214 u47 47),(R Z6712 u118 118),(R Z2214 u47 47),(R Z2214 u47 47)⟩,⟨(R u127 Z3255 127),(R Z7389 u116 116),(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨Z349,(R Z4871 u38 38),Z349,Z349⟩,⟨(R (R Z1495 u85 85) u94 94),(R Z5690 u106 106),(R (R Z1495 u85 85) u94 94),(R (R Z1495 u85 85) u94 94)⟩,⟨(R u48 (R Z2477 u47 47) 48),(R Z6843 u68 68),(R u48 (R Z2477 u47 47) 48),(R u48 (R Z2477 u47 47) 48)⟩,⟨Z3524,Z7647,Z3524,Z3524⟩⟩,⟨⟨Z580,(R Z5001 u76 76),Z580,Z580⟩,⟨Z1812,Z5861,Z1812,Z1812⟩,⟨(R (R Z2777 u22 22) u38 38),(R (R Z6968 u70 70) u116 116),(R (R Z2777 u22 22) u38 38),(R (R Z2777 u22 22) u38 38)⟩,⟨Z3764,(R Z7809 u116 116),Z3764,Z3764⟩⟩,⟨⟨(R u48 (R u15 Z765 15) 48),Z5138,(R u48 (R u15 Z765 15) 48),(R u48 (R u15 Z765 15) 48)⟩,⟨Z1984,(R Z6328 u85 85),Z1984,Z1984⟩,⟨(R u127 (R u124 Z3049 124) 127),(R Z7104 u116 116),(R u127 (R u124 Z3049 124) 127),(R u127 (R u124 Z3049 124) 127)⟩,Z4152⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z4804 u38 38),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1318,(R Z5554 u38 38),Z1318,Z1318⟩,⟨(R u48 Z2253 48),(R (R Z6733 u68 68) u85 85),(R u48 Z2253 48),(R u48 Z2253 48)⟩,⟨(R u127 Z3292 127),(R Z7444 u85 85),(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩,⟨⟨(R u1 Z424 1),(R Z4907 u76 76),(R u1 Z424 1),(R u1 Z424 1)⟩,⟨(R u63 (R u15 Z1563 15) 63),Z5729,(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u113 Z2531 113),(R (R (R Z6866 u68 68) u104 104) u116 116),(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3604,Z7677,Z3604,Z3604⟩⟩,⟨⟨(R u79 Z656 79),(R (R (R Z5022 u38 38) u76 76) u106 106),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨Z1829,(R Z6016 u68 68),Z1829,Z1829⟩,⟨(R u127 Z2849 127),(R Z7000 u70 70),(R u127 Z2849 127),(R u127 Z2849 127)⟩,⟨Z3829,Z7833,Z3829,Z3829⟩⟩,⟨⟨(R u20 Z925 20),(R Z5159 u38 38),(R u20 Z925 20),(R u20 Z925 20)⟩,⟨(R u48 Z2047 48),Z6476,(R u48 Z2047 48),(R u48 Z2047 48)⟩,⟨(R u124 (R Z3119 u116 116) 124),(R Z7135 u118 118),(R u124 (R Z3119 u116 116) 124),(R u124 (R Z3119 u116 116) 124)⟩,Z4424⟩⟩,⟨⟨⟨(R u1 Z195 1),Z4823,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1371,Z5595,Z1371,Z1371⟩,⟨Z2343,(R Z6775 u68 68),Z2343,Z2343⟩,⟨Z3375,(R (R Z7473 u85 85) u104 104),Z3375,Z3375⟩⟩,⟨⟨Z474,(R Z4956 u76 76),Z474,Z474⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5763,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨Z2594,(R (R Z6886 u70 70) u85 85),Z2594,Z2594⟩,⟨Z3649,(R Z7749 u104 104),Z3649,Z3649⟩⟩,⟨⟨(R Z720 u94 94),(R Z5050 u76 76),(R Z720 u94 94),(R Z720 u94 94)⟩,⟨(R (R (R Z1867 u68 68) u104 104) u116 116),(R (R Z6096 u70 70) u118 118),(R (R (R Z1867 u68 68) u104 104) u116 116),(R (R (R Z1867 u68 68) u104 104) u116 116)⟩,⟨(R u49 Z2921 49),(R Z7027 u70 70),(R u49 Z2921 49),(R u49 Z2921 49)⟩,Z3877⟩,⟨⟨(R (R u20 Z995 20) u24 24),Z5428,(R (R u20 Z995 20) u24 24),(R (R u20 Z995 20) u24 24)⟩,⟨(R Z2130 u106 106),Z6584,(R Z2130 u106 106),(R Z2130 u106 106)⟩,⟨(R u127 Z3166 127),Z7162,(R u127 Z3166 127),(R u127 Z3166 127)⟩,Z4552⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z4739 u76 76),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u88 Z1228 88),(R Z5491 u106 106),(R u88 Z1228 88),(R u88 Z1228 88)⟩,⟨Z2153,(R Z6664 u116 116),Z2153,Z2153⟩,⟨(R u63 Z3234 63),Z7338,(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨(R u15 Z314 15),Z4854,(R u15 Z314 15),(R u15 Z314 15)⟩,⟨Z1421,Z5644,Z1421,Z1421⟩,⟨(R (R Z2395 u106 106) u112 112),(R Z6820 u68 68),(R (R Z2395 u106 106) u112 112),(R (R Z2395 u106 106) u112 112)⟩,⟨Z3460,(R (R Z7616 u104 104) u118 118),Z3460,Z3460⟩⟩,⟨⟨(R u15 Z525 15),(R (R Z4982 u38 38) u76 76),(R u15 Z525 15),(R u15 Z525 15)⟩,⟨Z1782,(R Z5810 u38 38),Z1782,Z1782⟩,⟨(R u49 Z2706 49),(R (R (R Z6939 u70 70) u85 85) u104 104),(R u49 Z2706 49),(R u49 Z2706 49)⟩,⟨Z3735,(R Z7774 u118 118),Z3735,Z3735⟩⟩,⟨⟨(R u79 Z750 79),Z5116,(R u79 Z750 79),(R u79 Z750 79)⟩,⟨Z1920,(R Z6268 u104 104),Z1920,Z1920⟩,⟨Z2990,(R (R Z7075 u85 85) u104 104),Z2990,Z2990⟩,(R Z4063 u76 76)⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4759 u38 38),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R Z1286 u81 81),Z5534,(R Z1286 u81 81),(R Z1286 u81 81)⟩,⟨Z2236,(R (R Z6719 u68 68) u70 70),Z2236,Z2236⟩,⟨(R u127 Z3259 127),(R Z7396 u116 116),(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨Z366,Z4877,Z366,Z366⟩,⟨(R u30 Z1503 30),(R Z5708 u38 38),(R u30 Z1503 30),(R u30 Z1503 30)⟩,⟨(R u49 Z2510 49),(R Z6847 u68 68),(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨Z3553,Z7651,Z3553,Z3553⟩⟩,⟨⟨Z588,(R (R Z5005 u76 76) u106 106),Z588,Z588⟩,⟨Z1817,(R Z5942 u116 116),Z1817,Z1817⟩,⟨(R u63 Z2808 63),(R (R Z6975 u70 70) u104 104),(R u63 Z2808 63),(R u63 Z2808 63)⟩,⟨Z3771,(R Z7819 u104 104),Z3771,Z3771⟩⟩,⟨⟨(R u79 Z786 79),Z5142,(R u79 Z786 79),(R u79 Z786 79)⟩,⟨Z2015,(R Z6348 u85 85),Z2015,Z2015⟩,⟨(R u127 Z3057 127),(R Z7111 u104 104),(R u127 Z3057 127),(R u127 Z3057 127)⟩,Z4180⟩⟩,⟨⟨⟨(R Z139 u68 68),Z4808,(R Z139 u68 68),(R Z139 u68 68)⟩,⟨(R u82 Z1328 82),Z5563,(R u82 Z1328 82),(R u82 Z1328 82)⟩,⟨(R u124 Z2276 124),(R (R Z6741 u68 68) u104 104),(R u124 Z2276 124),(R u124 Z2276 124)⟩,⟨Z3317,(R Z7448 u85 85),Z3317,Z3317⟩⟩,⟨⟨(R u65 Z440 65),(R Z4911 u76 76),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u127 (R u79 Z1589 79) 127),(R Z5735 u106 106),(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R u113 Z2537 113),(R Z6870 u68 68),(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3617,(R Z7682 u116 116),Z3617,Z3617⟩⟩,⟨⟨(R u79 Z660 79),(R (R Z5028 u38 38) u76 76),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨Z1833,(R Z6032 u70 70),Z1833,Z1833⟩,⟨Z2859,(R (R Z7009 u70 70) u104 104),Z2859,Z2859⟩,⟨Z3842,Z7839,Z3842,Z3842⟩⟩,⟨⟨(R (R Z964 u81 81) u84 84),(R Z5165 u106 106),(R (R Z964 u81 81) u84 84),(R (R Z964 u81 81) u84 84)⟩,⟨Z2083,Z6540,Z2083,Z2083⟩,⟨Z3124,Z7147,Z3124,Z3124⟩,Z4460⟩⟩,⟨⟨⟨(R u1 Z213 1),Z4828,(R u1 Z213 1),(R u1 Z213 1)⟩,⟨Z1388,(R Z5601 u106 106),Z1388,Z1388⟩,⟨Z2348,(R (R Z6781 u68 68) u85 85),Z2348,Z2348⟩,⟨Z3392,(R Z7485 u85 85),Z3392,Z3392⟩⟩,⟨⟨Z481,(R Z4960 u76 76),Z481,Z481⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z5769 u106 106),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u49 Z2598 49),(R (R Z6894 u70 70) u104 104),(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3661,(R Z7753 u104 104),Z3661,Z3661⟩⟩,⟨⟨(R u15 Z726 15),Z5091,(R u15 Z726 15),(R u15 Z726 15)⟩,⟨Z1871,Z6120,Z1871,Z1871⟩,⟨(R u113 Z2940 113),(R (R Z7032 u70 70) u118 118),(R u113 Z2940 113),(R u113 Z2940 113)⟩,Z3883⟩,⟨⟨(R Z1048 u22 22),Z5442,(R Z1048 u22 22),(R Z1048 u22 22)⟩,⟨Z2135,Z6600,Z2135,Z2135⟩,⟨(R u30 Z3186 30),Z7166,(R u30 Z3186 30),(R u30 Z3186 30)⟩,Z4580⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4743 u76 76),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1257,(R Z5512 u38 38),Z1257,Z1257⟩,⟨Z2159,(R Z6680 u116 116),Z2159,Z2159⟩,⟨(R u63 (R Z3247 u47 47) 63),Z7356,(R u63 (R Z3247 u47 47) 63),(R u63 (R Z3247 u47 47) 63)⟩⟩,⟨⟨(R u79 Z328 79),Z4860,(R u79 Z328 79),(R u79 Z328 79)⟩,⟨(R (R Z1441 u76 76) u84 84),Z5655,(R (R Z1441 u76 76) u84 84),(R (R Z1441 u76 76) u84 84)⟩,⟨(R (R Z2400 u106 106) u112 112),(R Z6825 u68 68),(R (R Z2400 u106 106) u112 112),(R (R Z2400 u106 106) u112 112)⟩,⟨Z3467,(R Z7625 u118 118),Z3467,Z3467⟩⟩,⟨⟨(R u79 Z555 79),(R Z4990 u76 76),(R u79 Z555 79),(R u79 Z555 79)⟩,⟨Z1788,(R Z5820 u106 106),Z1788,Z1788⟩,⟨(R u113 Z2738 113),(R (R (R Z6944 u70 70) u85 85) u118 118),(R u113 Z2738 113),(R u113 Z2738 113)⟩,⟨Z3745,(R Z7792 u118 118),Z3745,Z3745⟩⟩,⟨⟨(R u79 Z755 79),Z5126,(R u79 Z755 79),(R u79 Z755 79)⟩,⟨(R (R Z1972 u70 70) u104 104),(R Z6284 u116 116),(R (R Z1972 u70 70) u104 104),(R (R Z1972 u70 70) u104 104)⟩,⟨(R u124 Z3002 124),Z7095,(R u124 Z3002 124),(R u124 Z3002 124)⟩,(R Z4092 u76 76)⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4763,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u30 Z1294 30),Z5539,(R u30 Z1294 30),(R u30 Z1294 30)⟩,⟨Z2241,(R (R (R Z6724 u68 68) u70 70) u104 104),Z2241,Z2241⟩,⟨Z3264,(R Z7422 u85 85),Z3264,Z3264⟩⟩,⟨⟨(R Z379 u24 24),(R Z4883 u106 106),(R Z379 u24 24),(R Z379 u24 24)⟩,⟨(R u30 Z1510 30),Z5714,(R u30 Z1510 30),(R u30 Z1510 30)⟩,⟨(R u49 Z2518 49),(R (R Z6854 u68 68) u118 118),(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨Z3572,(R Z7667 u104 104),Z3572,Z3572⟩⟩,⟨⟨(R u15 Z621 15),(R Z5011 u76 76),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨Z1821,(R Z5980 u68 68),Z1821,Z1821⟩,⟨(R u63 Z2820 63),(R (R Z6980 u70 70) u118 118),(R u63 Z2820 63),(R u63 Z2820 63)⟩,⟨Z3810,(R (R Z7824 u104 104) u116 116),Z3810,Z3810⟩⟩,⟨⟨(R u49 (R u1 Z827 1) 49),(R Z5148 u38 38),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨(R Z2027 u104 104),Z6428,(R Z2027 u104 104),(R Z2027 u104 104)⟩,⟨(R u124 Z3100 124),(R Z7116 u118 118),(R u124 Z3100 124),(R u124 Z3100 124)⟩,Z4332⟩⟩,⟨⟨⟨(R u20 Z153 20),Z4814,(R u20 Z153 20),(R u20 Z153 20)⟩,⟨(R Z1337 u94 94),(R Z5569 u106 106),(R Z1337 u94 94),(R Z1337 u94 94)⟩,⟨(R Z2316 u47 47),(R (R Z6745 u68 68) u116 116),(R Z2316 u47 47),(R Z2316 u47 47)⟩,⟨Z3321,(R Z7452 u85 85),Z3321,Z3321⟩⟩,⟨⟨(R u65 Z449 65),(R Z4915 u76 76),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1606,Z5744,Z1606,Z1606⟩,⟨(R u49 Z2543 49),(R (R Z6876 u68 68) u118 118),(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨Z3632,(R Z7686 u116 116),Z3632,Z3632⟩⟩,⟨⟨Z689,(R Z5033 u76 76),Z689,Z689⟩,⟨Z1837,(R Z6064 u70 70),Z1837,Z1837⟩,⟨(R Z2882 u24 24),(R (R Z7016 u70 70) u104 104),(R Z2882 u24 24),(R Z2882 u24 24)⟩,⟨Z3848,(R (R Z7846 u116 116) u118 118),Z3848,Z3848⟩⟩,⟨⟨(R Z969 u81 81),(R Z5173 u106 106),(R Z969 u81 81),(R Z969 u81 81)⟩,⟨Z2089,Z6556,Z2089,Z2089⟩,⟨(R u63 Z3140 63),(R Z7154 u104 104),(R u63 Z3140 63),(R u63 Z3140 63)⟩,(R Z4519 u38 38)⟩⟩,⟨⟨⟨Z258,Z4837,Z258,Z258⟩,⟨Z1393,(R Z5610 u106 106),Z1393,Z1393⟩,⟨Z2354,(R (R (R Z6790 u68 68) u85 85) u116 116),Z2354,Z2354⟩,⟨Z3399,Z7577,Z3399,Z3399⟩⟩,⟨⟨Z485,(R Z4967 u76 76),Z485,Z485⟩,⟨(R Z1734 u38 38),Z5787,(R Z1734 u38 38),(R Z1734 u38 38)⟩,⟨(R u113 Z2635 113),(R (R Z6899 u70 70) u118 118),(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3668,(R Z7757 u118 118),Z3668,Z3668⟩⟩,⟨⟨(R u15 Z732 15),Z5101,(R u15 Z732 15),(R u15 Z732 15)⟩,⟨(R Z1893 u38 38),(R Z6144 u104 104),(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨(R u113 Z2952 113),(R (R Z7036 u70 70) u118 118),(R u113 Z2952 113),(R u113 Z2952 113)⟩,(R Z3976 u76 76)⟩,⟨⟨(R Z1154 u24 24),(R Z5457 u106 106),(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨Z2140,Z6616,Z2140,Z2140⟩,⟨(R u30 Z3196 30),(R (R Z7170 u116 116) u118 118),(R u30 Z3196 30),(R u30 Z3196 30)⟩,Z4640⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z4672 u106 106),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u88 (R u86 Z1211 86) 88),Z5470,(R u88 (R u86 Z1211 86) 88),(R u88 (R u86 Z1211 86) 88)⟩,⟨Z2145,(R Z6636 u104 104),Z2145,Z2145⟩,⟨(R (R Z3225 u94 94) u118 118),(R (R Z7300 u85 85) u104 104),(R (R Z3225 u94 94) u118 118),(R (R Z3225 u94 94) u118 118)⟩⟩,⟨⟨(R (R Z272 u22 22) u38 38),Z4846,(R (R Z272 u22 22) u38 38),(R (R Z272 u22 22) u38 38)⟩,⟨(R u20 Z1399 20),(R Z5625 u106 106),(R u20 Z1399 20),(R u20 Z1399 20)⟩,⟨(R u48 Z2364 48),(R Z6810 u68 68),(R u48 Z2364 48),(R u48 Z2364 48)⟩,⟨Z3418,Z7596,Z3418,Z3418⟩⟩,⟨⟨(R (R Z508 u76 76) u106 106),(R (R Z4972 u76 76) u106 106),(R (R Z508 u76 76) u106 106),(R (R Z508 u76 76) u106 106)⟩,⟨Z1751,(R (R Z5796 u38 38) u106 106),Z1751,Z1751⟩,⟨(R u20 Z2657 20),(R Z6927 u70 70),(R u20 Z2657 20),(R u20 Z2657 20)⟩,⟨Z3697,Z7762,Z3697,Z3697⟩⟩,⟨⟨(R u79 Z743 79),(R Z5106 u38 38),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨Z1901,Z6168,Z1901,Z1901⟩,⟨Z2961,Z7063,Z2961,Z2961⟩,Z4005⟩⟩,⟨⟨⟨(R u65 Z28 65),(R Z4750 u76 76),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1267,(R Z5523 u38 38),Z1267,Z1267⟩,⟨(R Z2210 u47 47),(R (R Z6704 u116 116) u118 118),(R Z2210 u47 47),(R Z2210 u47 47)⟩,⟨(R u127 Z3252 127),(R (R Z7381 u104 104) u118 118),(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨(R u79 Z343 79),(R Z4868 u38 38),(R u79 Z343 79),(R u79 Z343 79)⟩,⟨(R u30 Z1455 30),Z5669,(R u30 Z1455 30),(R u30 Z1455 30)⟩,⟨(R u48 Z2468 48),(R Z6840 u68 68),(R u48 Z2468 48),(R u48 Z2468 48)⟩,⟨Z3517,(R Z7632 u118 118),Z3517,Z3517⟩⟩,⟨⟨Z569,(R Z4996 u76 76),Z569,Z569⟩,⟨Z1799,(R Z5844 u106 106),Z1799,Z1799⟩,⟨(R Z2774 u38 38),(R (R Z6964 u70 70) u104 104),(R Z2774 u38 38),(R Z2774 u38 38)⟩,⟨Z3761,(R Z7799 u104 104),Z3761,Z3761⟩⟩,⟨⟨(R u48 (R u15 Z762 15) 48),Z5132,(R u48 (R u15 Z762 15) 48),(R u48 (R u15 Z762 15) 48)⟩,⟨Z1977,(R Z6316 u85 85),Z1977,Z1977⟩,⟨(R u63 Z3036 63),Z7101,(R u63 Z3036 63),(R u63 Z3036 63)⟩,Z4136⟩⟩,⟨⟨⟨(R u1 Z101 1),Z4801,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R u30 Z1307 30),Z5550,(R u30 Z1307 30),(R u30 Z1307 30)⟩,⟨(R u48 Z2247 48),(R (R (R Z6729 u68 68) u70 70) u118 118),(R u48 Z2247 48),(R u48 Z2247 48)⟩,⟨(R u63 Z3273 63),(R (R Z7431 u85 85) u116 116),(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩,⟨⟨(R u1 Z414 1),Z4895,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R u30 (R Z1521 u22 22) 30),(R Z5722 u38 38),(R u30 (R Z1521 u22 22) 30),(R u30 (R Z1521 u22 22) 30)⟩,⟨(R u113 Z2527 113),(R (R Z6863 u68 68) u104 104),(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨Z3601,(R Z7672 u104 104),Z3601,Z3601⟩⟩,⟨⟨(R u79 Z646 79),(R Z5018 u76 76),(R u79 Z646 79),(R u79 Z646 79)⟩,⟨Z1826,(R (R Z6004 u68 68) u104 104),Z1826,Z1826⟩,⟨(R u127 Z2841 127),(R Z6997 u70 70),(R u127 Z2841 127),(R u127 Z2841 127)⟩,⟨Z3817,(R (R (R Z7830 u104 104) u116 116) u118 118),Z3817,Z3817⟩⟩,⟨⟨(R (R u82 (R Z914 u81 81) 82) u84 84),Z5156,(R (R u82 (R Z914 u81 81) 82) u84 84),(R (R u82 (R Z914 u81 81) 82) u84 84)⟩,⟨(R u48 Z2038 48),Z6456,(R u48 Z2038 48),(R u48 Z2038 48)⟩,⟨(R u124 Z3113 124),Z7132,(R u124 Z3113 124),(R u124 Z3113 124)⟩,Z4400⟩⟩,⟨⟨⟨(R u20 Z161 20),(R Z4819 u106 106),(R u20 Z161 20),(R u20 Z161 20)⟩,⟨Z1366,Z5585,Z1366,Z1366⟩,⟨Z2330,(R Z6770 u68 68),Z2330,Z2330⟩,⟨Z3327,(R (R Z7470 u85 85) u104 104),Z3327,Z3327⟩⟩,⟨⟨Z471,(R Z4953 u76 76),Z471,Z471⟩,⟨Z1659,(R Z5758 u38 38),Z1659,Z1659⟩,⟨(R u113 Z2575 113),(R (R (R Z6881 u68 68) u116 116) u118 118),(R u113 Z2575 113),(R u113 Z2575 113)⟩,⟨Z3641,(R Z7739 u118 118),Z3641,Z3641⟩⟩,⟨⟨Z710,(R (R Z5041 u76 76) u106 106),Z710,Z710⟩,⟨Z1846,(R Z6084 u70 70),Z1846,Z1846⟩,⟨Z2912,(R (R Z7021 u70 70) u104 104),Z2912,Z2912⟩,⟨Z3868,(R Z7851 u118 118),Z3868,Z3868⟩⟩,⟨⟨(R (R u20 (R Z991 u18 18) 20) u24 24),Z5191,(R (R u20 (R Z991 u18 18) 20) u24 24),(R (R u20 (R Z991 u18 18) 20) u24 24)⟩,⟨Z2104,Z6572,Z2104,Z2104⟩,⟨(R u127 Z3163 127),Z7159,(R u127 Z3163 127),(R u127 Z3163 127)⟩,Z4535⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),(R Z4736 u76 76),(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R u88 (R u86 Z1222 86) 88),(R Z5481 u106 106),(R u88 (R u86 Z1222 86) 88),(R u88 (R u86 Z1222 86) 88)⟩,⟨Z2150,(R Z6652 u104 104),Z2150,Z2150⟩,⟨(R (R Z3229 u94 94) u118 118),(R Z7330 u118 118),(R (R Z3229 u94 94) u118 118),(R (R Z3229 u94 94) u118 118)⟩⟩,⟨⟨(R u15 Z305 15),Z4851,(R u15 Z305 15),(R u15 Z305 15)⟩,⟨Z1406,(R Z5635 u106 106),Z1406,Z1406⟩,⟨Z2383,(R (R Z6816 u68 68) u118 118),Z2383,Z2383⟩,⟨Z3436,(R Z7610 u118 118),Z3436,Z3436⟩⟩,⟨⟨Z512,(R Z4979 u76 76),Z512,Z512⟩,⟨(R Z1763 u106 106),(R Z5802 u38 38),(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨(R Z2668 u60 60),(R (R Z6936 u70 70) u85 85),(R Z2668 u60 60),(R Z2668 u60 60)⟩,⟨Z3719,(R (R Z7766 u116 116) u118 118),Z3719,Z3719⟩⟩,⟨⟨(R u79 Z747 79),Z5112,(R u79 Z747 79),(R u79 Z747 79)⟩,⟨Z1917,Z6256,Z1917,Z1917⟩,⟨(R Z2987 u60 60),(R Z7069 u85 85),(R Z2987 u60 60),(R Z2987 u60 60)⟩,Z4040⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4756,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R Z1282 u81 81),Z5531,(R Z1282 u81 81),(R Z1282 u81 81)⟩,⟨Z2217,(R (R Z6713 u68 68) u70 70),Z2217,Z2217⟩,⟨(R u127 Z3256 127),Z7391,(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨Z353,(R Z4873 u38 38),Z353,Z353⟩,⟨(R Z1496 u94 94),(R Z5692 u106 106),(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨(R u48 (R Z2478 u47 47) 48),(R Z6844 u68 68),(R u48 (R Z2478 u47 47) 48),(R u48 (R Z2478 u47 47) 48)⟩,⟨Z3525,Z7648,Z3525,Z3525⟩⟩,⟨⟨Z585,(R Z5002 u76 76),Z585,Z585⟩,⟨Z1813,Z5867,Z1813,Z1813⟩,⟨(R (R Z2778 u22 22) u38 38),(R (R Z6969 u70 70) u118 118),(R (R Z2778 u22 22) u38 38),(R (R Z2778 u22 22) u38 38)⟩,⟨Z3765,(R Z7810 u118 118),Z3765,Z3765⟩⟩,⟨⟨(R u15 Z766 15),(R Z5139 u38 38),(R u15 Z766 15),(R u15 Z766 15)⟩,⟨(R Z1998 u47 47),(R Z6336 u85 85),(R Z1998 u47 47),(R Z1998 u47 47)⟩,⟨(R u127 (R u124 Z3050 124) 127),(R Z7105 u118 118),(R u127 (R u124 Z3050 124) 127),(R u127 (R u124 Z3050 124) 127)⟩,(R Z4164 u106 106)⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4805,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u82 Z1322 82),(R Z5556 u38 38),(R u82 Z1322 82),(R u82 Z1322 82)⟩,⟨(R u48 Z2255 48),(R Z6735 u68 68),(R u48 Z2255 48),(R u48 Z2255 48)⟩,⟨(R u127 Z3294 127),(R Z7445 u85 85),(R u127 Z3294 127),(R u127 Z3294 127)⟩⟩,⟨⟨(R u1 Z426 1),(R Z4908 u76 76),(R u1 Z426 1),(R u1 Z426 1)⟩,⟨(R u63 (R u15 Z1569 15) 63),Z5731,(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u113 Z2532 113),(R (R (R Z6867 u68 68) u104 104) u118 118),(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨Z3613,Z7678,Z3613,Z3613⟩⟩,⟨⟨(R u79 Z657 79),(R (R Z5023 u38 38) u76 76),(R u79 Z657 79),(R u79 Z657 79)⟩,⟨Z1830,(R (R Z6020 u68 68) u116 116),Z1830,Z1830⟩,⟨(R u127 Z2850 127),(R Z7005 u70 70),(R u127 Z2850 127),(R u127 Z2850 127)⟩,⟨Z3830,(R Z7835 u118 118),Z3830,Z3830⟩⟩,⟨⟨(R u20 Z926 20),(R Z5160 u38 38),(R u20 Z926 20),(R u20 Z926 20)⟩,⟨(R u48 Z2048 48),Z6480,(R u48 Z2048 48),(R u48 Z2048 48)⟩,⟨(R u124 (R Z3121 u116 116) 124),Z7136,(R u124 (R Z3121 u116 116) 124),(R u124 (R Z3121 u116 116) 124)⟩,Z4432⟩⟩,⟨⟨⟨(R u1 Z199 1),Z4825,(R u1 Z199 1),(R u1 Z199 1)⟩,⟨Z1375,Z5598,Z1375,Z1375⟩,⟨Z2344,(R (R Z6776 u68 68) u116 116),Z2344,Z2344⟩,⟨Z3376,(R (R Z7480 u85 85) u116 116),Z3376,Z3376⟩⟩,⟨⟨Z475,(R (R Z4957 u38 38) u76 76),Z475,Z475⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5765,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u49 Z2595 49),(R Z6888 u70 70),(R u49 Z2595 49),(R u49 Z2595 49)⟩,⟨Z3651,(R Z7750 u104 104),Z3651,Z3651⟩⟩,⟨⟨(R (R Z721 u70 70) u94 94),(R Z5055 u76 76),(R (R Z721 u70 70) u94 94),(R (R Z721 u70 70) u94 94)⟩,⟨(R (R Z1868 u68 68) u116 116),(R Z6100 u70 70),(R (R Z1868 u68 68) u116 116),(R (R Z1868 u68 68) u116 116)⟩,⟨(R u49 Z2926 49),(R (R Z7028 u70 70) u116 116),(R u49 Z2926 49),(R u49 Z2926 49)⟩,Z3878⟩,⟨⟨(R (R u20 (R Z996 u18 18) 20) u24 24),(R Z5434 u38 38),(R (R u20 (R Z996 u18 18) 20) u24 24),(R (R u20 (R Z996 u18 18) 20) u24 24)⟩,⟨(R Z2131 u106 106),Z6588,(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨Z3175,Z7163,Z3175,Z3175⟩,Z4560⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z4740 u76 76),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u88 (R Z1233 u84 84) 88),(R Z5493 u106 106),(R u88 (R Z1233 u84 84) 88),(R u88 (R Z1233 u84 84) 88)⟩,⟨Z2154,(R Z6668 u118 118),Z2154,Z2154⟩,⟨(R u63 Z3237 63),Z7339,(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨(R u15 Z315 15),Z4856,(R u15 Z315 15),(R u15 Z315 15)⟩,⟨(R u124 Z1424 124),Z5651,(R u124 Z1424 124),(R u124 Z1424 124)⟩,⟨(R (R Z2396 u106 106) u112 112),(R Z6821 u68 68),(R (R Z2396 u106 106) u112 112),(R (R Z2396 u106 106) u112 112)⟩,⟨Z3462,(R Z7617 u104 104),Z3462,Z3462⟩⟩,⟨⟨(R u15 Z531 15),(R Z4983 u76 76),(R u15 Z531 15),(R u15 Z531 15)⟩,⟨Z1783,(R Z5815 u38 38),Z1783,Z1783⟩,⟨(R u49 Z2707 49),(R (R Z6941 u70 70) u85 85),(R u49 Z2707 49),(R u49 Z2707 49)⟩,⟨Z3737,(R (R Z7779 u104 104) u116 116),Z3737,Z3737⟩⟩,⟨⟨(R u79 Z751 79),Z5119,(R u79 Z751 79),(R u79 Z751 79)⟩,⟨Z1922,Z6272,Z1922,Z1922⟩,⟨(R Z2991 u60 60),(R (R Z7079 u85 85) u116 116),(R Z2991 u60 60),(R Z2991 u60 60)⟩,(R Z4077 u76 76)⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4760,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R Z1287 u81 81),(R Z5535 u106 106),(R Z1287 u81 81),(R Z1287 u81 81)⟩,⟨Z2237,(R (R Z6721 u68 68) u70 70),Z2237,Z2237⟩,⟨(R u127 Z3260 127),(R Z7397 u118 118),(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨(R Z376 u24 24),Z4878,(R Z376 u24 24),(R Z376 u24 24)⟩,⟨(R u30 Z1504 30),Z5709,(R u30 Z1504 30),(R u30 Z1504 30)⟩,⟨(R u49 Z2511 49),(R (R Z6849 u68 68) u104 104),(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨Z3557,Z7655,Z3557,Z3557⟩⟩,⟨⟨Z589,(R Z5006 u76 76),Z589,Z589⟩,⟨Z1818,(R (R Z5956 u68 68) u70 70),Z1818,Z1818⟩,⟨(R u63 Z2811 63),(R Z6977 u70 70),(R u63 Z2811 63),(R u63 Z2811 63)⟩,⟨Z3773,(R (R Z7820 u104 104) u116 116),Z3773,Z3773⟩⟩,⟨⟨(R u79 Z787 79),Z5143,(R u79 Z787 79),(R u79 Z787 79)⟩,⟨Z2016,Z6412,Z2016,Z2016⟩,⟨(R u127 Z3061 127),Z7112,(R u127 Z3061 127),(R u127 Z3061 127)⟩,Z4188⟩⟩,⟨⟨⟨Z146,Z4810,Z146,Z146⟩,⟨(R u82 Z1329 82),Z5565,(R u82 Z1329 82),(R u82 Z1329 82)⟩,⟨(R (R (R Z2290 u76 76) u106 106) u112 112),(R Z6742 u68 68),(R (R (R Z2290 u76 76) u106 106) u112 112),(R (R (R Z2290 u76 76) u106 106) u112 112)⟩,⟨Z3318,(R Z7449 u85 85),Z3318,Z3318⟩⟩,⟨⟨(R u65 Z441 65),(R (R Z4912 u38 38) u76 76),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u127 (R u79 Z1595 79) 127),(R Z5737 u106 106),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u113 (R Z2540 u81 81) 113),(R (R Z6872 u68 68) u118 118),(R u113 (R Z2540 u81 81) 113),(R u113 (R Z2540 u81 81) 113)⟩,⟨Z3618,(R Z7683 u118 118),Z3618,Z3618⟩⟩,⟨⟨Z671,(R (R Z5029 u76 76) u106 106),Z671,Z671⟩,⟨Z1834,(R Z6040 u70 70),Z1834,Z1834⟩,⟨Z2860,(R (R Z7013 u70 70) u116 116),Z2860,Z2860⟩,⟨Z3843,(R Z7841 u116 116),Z3843,Z3843⟩⟩,⟨⟨(R (R Z965 u81 81) u84 84),Z5169,(R (R Z965 u81 81) u84 84),(R (R Z965 u81 81) u84 84)⟩,⟨Z2084,(R Z6544 u104 104),Z2084,Z2084⟩,⟨(R u63 Z3127 63),(R Z7149 u116 116),(R u63 Z3127 63),(R u63 Z3127 63)⟩,Z4468⟩⟩,⟨⟨⟨(R u65 Z233 65),(R Z4829 u38 38),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1389,Z5605,Z1389,Z1389⟩,⟨(R u48 Z2349 48),(R (R Z6783 u68 68) u85 85),(R u48 Z2349 48),(R u48 Z2349 48)⟩,⟨Z3394,(R (R Z7487 u85 85) u116 116),Z3394,Z3394⟩⟩,⟨⟨Z482,(R Z4963 u76 76),Z482,Z482⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z5771 u106 106),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2632 113),(R Z6895 u70 70),(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3663,Z7754,Z3663,Z3663⟩⟩,⟨⟨(R u15 Z727 15),(R Z5093 u38 38),(R u15 Z727 15),(R u15 Z727 15)⟩,⟨Z1885,Z6132,Z1885,Z1885⟩,⟨(R u113 Z2943 113),(R Z7033 u70 70),(R u113 Z2943 113),(R u113 Z2943 113)⟩,Z3885⟩,⟨⟨Z1129,(R Z5447 u106 106),Z1129,Z1129⟩,⟨Z2137,(R Z6604 u104 104),Z2137,Z2137⟩,⟨Z3189,(R Z7167 u116 116),Z3189,Z3189⟩,(R (R Z4593 u38 38) u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z4744 u76 76) u106 106),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1259,(R Z5514 u106 106),Z1259,Z1259⟩,⟨Z2162,(R Z6684 u118 118),Z2162,Z2162⟩,⟨(R u127 Z3248 127),Z7357,(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨(R u79 Z331 79),(R Z4861 u106 106),(R u79 Z331 79),(R u79 Z331 79)⟩,⟨Z1447,(R Z5656 u106 106),Z1447,Z1447⟩,⟨(R u127 (R u79 Z2443 79) 127),(R (R Z6826 u68 68) u116 116),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨Z3508,(R Z7627 u116 116),Z3508,Z3508⟩⟩,⟨⟨(R u79 Z556 79),(R Z4991 u76 76),(R u79 Z556 79),(R u79 Z556 79)⟩,⟨Z1789,Z5836,Z1789,Z1789⟩,⟨(R u113 Z2743 113),(R (R Z6945 u70 70) u85 85),(R u113 Z2743 113),(R u113 Z2743 113)⟩,⟨Z3756,(R (R Z7794 u116 116) u118 118),Z3756,Z3756⟩⟩,⟨⟨(R u79 Z757 79),Z5127,(R u79 Z757 79),(R u79 Z757 79)⟩,⟨(R (R (R Z1973 u70 70) u104 104) u118 118),(R Z6288 u118 118),(R (R (R Z1973 u70 70) u104 104) u118 118),(R (R (R Z1973 u70 70) u104 104) u118 118)⟩,⟨(R u124 Z3004 124),Z7097,(R u124 Z3004 124),(R u124 Z3004 124)⟩,(R (R Z4096 u76 76) u106 106)⟩⟩,⟨⟨⟨(R u82 (R u65 Z71 65) 82),Z4765,(R u82 (R u65 Z71 65) 82),(R u82 (R u65 Z71 65) 82)⟩,⟨(R u30 Z1295 30),Z5541,(R u30 Z1295 30),(R u30 Z1295 30)⟩,⟨Z2242,(R (R Z6725 u68 68) u70 70),Z2242,Z2242⟩,⟨(R u63 Z3266 63),(R Z7424 u85 85),(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨(R (R (R Z401 u68 68) u70 70) u104 104),(R Z4884 u106 106),(R (R (R Z401 u68 68) u70 70) u104 104),(R (R (R Z401 u68 68) u70 70) u104 104)⟩,⟨(R u30 Z1512 30),Z5716,(R u30 Z1512 30),(R u30 Z1512 30)⟩,⟨(R u49 Z2522 49),(R (R Z6856 u68 68) u104 104),(R u49 Z2522 49),(R u49 Z2522 49)⟩,⟨Z3575,(R Z7668 u104 104),Z3575,Z3575⟩⟩,⟨⟨(R u15 Z622 15),(R (R Z5012 u38 38) u76 76),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨Z1822,(R Z5984 u68 68),Z1822,Z1822⟩,⟨(R u63 Z2826 63),(R Z6992 u70 70),(R u63 Z2826 63),(R u63 Z2826 63)⟩,⟨Z3811,(R (R Z7825 u104 104) u118 118),Z3811,Z3811⟩⟩,⟨⟨(R u49 (R u1 Z830 1) 49),Z5149,(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨(R Z2028 u104 104),(R Z6440 u116 116),(R Z2028 u104 104),(R Z2028 u104 104)⟩,⟨(R u124 Z3101 124),Z7117,(R u124 Z3101 124),(R u124 Z3101 124)⟩,Z4360⟩⟩,⟨⟨⟨(R u20 Z155 20),Z4815,(R u20 Z155 20),(R u20 Z155 20)⟩,⟨Z1341,(R Z5571 u106 106),Z1341,Z1341⟩,⟨(R Z2318 u47 47),(R (R Z6746 u68 68) u118 118),(R Z2318 u47 47),(R Z2318 u47 47)⟩,⟨Z3323,(R Z7463 u85 85),Z3323,Z3323⟩⟩,⟨⟨(R u65 Z450 65),(R Z4916 u76 76),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R Z1631 u24 24),Z5746,(R Z1631 u24 24),(R Z1631 u24 24)⟩,⟨(R u49 Z2544 49),(R Z6877 u68 68),(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨Z3633,(R Z7687 u118 118),Z3633,Z3633⟩⟩,⟨⟨(R u30 Z690 30),(R Z5035 u76 76),(R u30 Z690 30),(R u30 Z690 30)⟩,⟨Z1838,(R Z6068 u70 70),Z1838,Z1838⟩,⟨(R Z2883 u24 24),(R (R Z7017 u70 70) u104 104),(R Z2883 u24 24),(R Z2883 u24 24)⟩,⟨Z3849,(R Z7847 u116 116),Z3849,Z3849⟩⟩,⟨⟨(R u20 Z978 20),(R Z5175 u106 106),(R u20 Z978 20),(R u20 Z978 20)⟩,⟨Z2090,(R Z6560 u116 116),Z2090,Z2090⟩,⟨(R u127 Z3151 127),(R (R Z7155 u104 104) u116 116),(R u127 Z3151 127),(R u127 Z3151 127)⟩,(R Z4520 u38 38)⟩⟩,⟨⟨⟨(R Z268 u22 22),Z4838,(R Z268 u22 22),(R Z268 u22 22)⟩,⟨Z1394,Z5614,Z1394,Z1394⟩,⟨Z2355,(R (R (R Z6791 u68 68) u85 85) u118 118),Z2355,Z2355⟩,⟨Z3412,(R Z7590 u104 104),Z3412,Z3412⟩⟩,⟨⟨Z491,(R Z4968 u76 76),Z491,Z491⟩,⟨(R Z1735 u38 38),(R (R Z5789 u38 38) u106 106),(R Z1735 u38 38),(R Z1735 u38 38)⟩,⟨(R u113 Z2636 113),(R Z6900 u70 70),(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3680,Z7758,Z3680,Z3680⟩⟩,⟨⟨(R u15 Z735 15),Z5102,(R u15 Z735 15),(R u15 Z735 15)⟩,⟨(R Z1894 u38 38),Z6148,(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨(R u113 Z2953 113),Z7055,(R u113 Z2953 113),(R u113 Z2953 113)⟩,Z3980⟩,⟨⟨(R u88 Z1161 88),Z5461,(R u88 Z1161 88),(R u88 Z1161 88)⟩,⟨Z2141,(R Z6620 u116 116),Z2141,Z2141⟩,⟨(R u30 Z3197 30),(R Z7171 u116 116),(R u30 Z3197 30),(R u30 Z3197 30)⟩,(R Z4652 u106 106)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4684,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u88 (R u86 Z1212 86) 88),(R (R Z5474 u38 38) u106 106),(R u88 (R u86 Z1212 86) 88),(R u88 (R u86 Z1212 86) 88)⟩,⟨Z2146,(R Z6640 u104 104),Z2146,Z2146⟩,⟨(R Z3226 u94 94),(R (R Z7305 u85 85) u118 118),(R Z3226 u94 94),(R Z3226 u94 94)⟩⟩,⟨⟨(R (R Z273 u22 22) u38 38),Z4848,(R (R Z273 u22 22) u38 38),(R (R Z273 u22 22) u38 38)⟩,⟨Z1400,Z5629,Z1400,Z1400⟩,⟨Z2367,(R (R Z6811 u68 68) u104 104),Z2367,Z2367⟩,⟨Z3420,(R Z7603 u118 118),Z3420,Z3420⟩⟩,⟨⟨(R (R Z509 u76 76) u106 106),(R Z4973 u76 76),(R (R Z509 u76 76) u106 106),(R (R Z509 u76 76) u106 106)⟩,⟨(R Z1759 u106 106),(R (R Z5797 u38 38) u106 106),(R Z1759 u106 106),(R Z1759 u106 106)⟩,⟨(R u20 Z2660 20),(R (R Z6929 u70 70) u116 116),(R u20 Z2660 20),(R u20 Z2660 20)⟩,⟨Z3708,(R Z7763 u116 116),Z3708,Z3708⟩⟩,⟨⟨(R u79 Z744 79),(R Z5108 u106 106),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨Z1905,(R Z6236 u85 85),Z1905,Z1905⟩,⟨Z2965,Z7064,Z2965,Z2965⟩,Z4007⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4753,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1268,(R Z5525 u106 106),Z1268,Z1268⟩,⟨(R Z2211 u47 47),(R Z6708 u116 116),(R Z2211 u47 47),(R Z2211 u47 47)⟩,⟨(R u127 Z3253 127),(R Z7382 u104 104),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R u79 Z344 79),(R (R Z4869 u38 38) u106 106),(R u79 Z344 79),(R u79 Z344 79)⟩,⟨Z1492,Z5671,Z1492,Z1492⟩,⟨(R u48 (R Z2475 u47 47) 48),(R (R Z6841 u68 68) u104 104),(R u48 (R Z2475 u47 47) 48),(R u48 (R Z2475 u47 47) 48)⟩,⟨Z3521,(R Z7645 u104 104),Z3521,Z3521⟩⟩,⟨⟨Z576,(R Z4997 u76 76),Z576,Z576⟩,⟨Z1808,(R Z5846 u106 106),Z1808,Z1808⟩,⟨(R Z2775 u22 22),(R Z6966 u70 70),(R Z2775 u22 22),(R Z2775 u22 22)⟩,⟨Z3762,(R (R Z7800 u104 104) u116 116),Z3762,Z3762⟩⟩,⟨⟨(R u15 Z763 15),Z5135,(R u15 Z763 15),(R u15 Z763 15)⟩,⟨Z1978,(R Z6320 u85 85),Z1978,Z1978⟩,⟨(R u63 Z3037 63),Z7102,(R u63 Z3037 63),(R u63 Z3037 63)⟩,Z4140⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4802,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R u82 Z1316 82),(R Z5551 u38 38),(R u82 Z1316 82),(R u82 Z1316 82)⟩,⟨(R u48 Z2249 48),(R (R Z6730 u68 68) u70 70),(R u48 Z2249 48),(R u48 Z2249 48)⟩,⟨(R u63 (R u48 Z3274 48) 63),(R (R Z7432 u85 85) u118 118),(R u63 (R u48 Z3274 48) 63),(R u63 (R u48 Z3274 48) 63)⟩⟩,⟨⟨(R u1 Z415 1),Z4902,(R u1 Z415 1),(R u1 Z415 1)⟩,⟨(R u30 (R Z1525 u22 22) 30),(R Z5724 u38 38),(R u30 (R Z1525 u22 22) 30),(R u30 (R Z1525 u22 22) 30)⟩,⟨(R u113 Z2528 113),(R (R Z6864 u68 68) u104 104),(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨Z3602,Z7673,Z3602,Z3602⟩⟩,⟨⟨(R u79 Z647 79),(R Z5020 u76 76),(R u79 Z647 79),(R u79 Z647 79)⟩,⟨Z1827,(R Z6008 u68 68),Z1827,Z1827⟩,⟨(R u127 Z2846 127),(R (R Z6998 u70 70) u116 116),(R u127 Z2846 127),(R u127 Z2846 127)⟩,⟨Z3823,(R (R Z7831 u104 104) u116 116),Z3823,Z3823⟩⟩,⟨⟨Z917,(R Z5157 u38 38),Z917,Z917⟩,⟨(R u48 Z2039 48),Z6460,(R u48 Z2039 48),(R u48 Z2039 48)⟩,⟨(R u124 Z3116 124),Z7133,(R u124 Z3116 124),(R u124 Z3116 124)⟩,Z4404⟩⟩,⟨⟨⟨Z163,Z4820,Z163,Z163⟩,⟨Z1369,Z5587,Z1369,Z1369⟩,⟨Z2331,(R (R Z6772 u68 68) u104 104),Z2331,Z2331⟩,⟨Z3352,(R (R (R Z7471 u85 85) u104 104) u116 116),Z3352,Z3352⟩⟩,⟨⟨Z472,(R Z4954 u76 76),Z472,Z472⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z5760 u38 38),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 (R u82 Z2576 82) 113),(R (R Z6882 u68 68) u116 116),(R u113 (R u82 Z2576 82) 113),(R u113 (R u82 Z2576 82) 113)⟩,⟨Z3642,(R Z7746 u118 118),Z3642,Z3642⟩⟩,⟨⟨(R (R Z718 u70 70) u94 94),(R Z5044 u76 76),(R (R Z718 u70 70) u94 94),(R (R Z718 u70 70) u94 94)⟩,⟨(R (R Z1865 u104 104) u116 116),(R Z6088 u70 70),(R (R Z1865 u104 104) u116 116),(R (R Z1865 u104 104) u116 116)⟩,⟨(R u49 Z2914 49),(R (R Z7024 u70 70) u116 116),(R u49 Z2914 49),(R u49 Z2914 49)⟩,⟨Z3874,(R (R Z7852 u116 116) u118 118),Z3874,Z3874⟩⟩,⟨⟨(R (R u20 (R Z992 u18 18) 20) u24 24),Z5420,(R (R u20 (R Z992 u18 18) 20) u24 24),(R (R u20 (R Z992 u18 18) 20) u24 24)⟩,⟨Z2107,(R Z6576 u104 104),Z2107,Z2107⟩,⟨(R u127 Z3164 127),(R Z7160 u116 116),(R u127 Z3164 127),(R u127 Z3164 127)⟩,Z4536⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R Z4737 u76 76),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u88 (R u86 Z1223 86) 88),(R Z5488 u106 106),(R u88 (R u86 Z1223 86) 88),(R u88 (R u86 Z1223 86) 88)⟩,⟨Z2151,Z6656,Z2151,Z2151⟩,⟨(R u63 Z3232 63),Z7333,(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨(R u15 Z308 15),(R Z4852 u106 106),(R u15 Z308 15),(R u15 Z308 15)⟩,⟨(R u20 Z1408 20),(R Z5637 u106 106),(R u20 Z1408 20),(R u20 Z1408 20)⟩,⟨Z2384,(R Z6817 u68 68),Z2384,Z2384⟩,⟨Z3437,(R Z7614 u104 104),Z3437,Z3437⟩⟩,⟨⟨(R u15 Z518 15),(R Z4980 u76 76),(R u15 Z518 15),(R u15 Z518 15)⟩,⟨Z1765,(R Z5804 u38 38),Z1765,Z1765⟩,⟨Z2700,(R (R Z6937 u70 70) u85 85),Z2700,Z2700⟩,⟨Z3722,(R Z7767 u116 116),Z3722,Z3722⟩⟩,⟨⟨(R u79 Z748 79),Z5114,(R u79 Z748 79),(R u79 Z748 79)⟩,⟨Z1918,Z6260,Z1918,Z1918⟩,⟨(R Z2988 u60 60),(R Z7070 u85 85),(R Z2988 u60 60),(R Z2988 u60 60)⟩,(R Z4052 u76 76)⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4757,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R Z1283 u81 81),Z5532,(R Z1283 u81 81),(R Z1283 u81 81)⟩,⟨Z2219,(R (R Z6715 u68 68) u70 70),Z2219,Z2219⟩,⟨(R u127 Z3257 127),(R Z7392 u116 116),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨Z354,(R Z4875 u38 38),Z354,Z354⟩,⟨(R (R Z1497 u85 85) u94 94),Z5701,(R (R Z1497 u85 85) u94 94),(R (R Z1497 u85 85) u94 94)⟩,⟨(R u48 (R Z2479 u47 47) 48),(R (R Z6845 u68 68) u116 116),(R u48 (R Z2479 u47 47) 48),(R u48 (R Z2479 u47 47) 48)⟩,⟨Z3536,(R Z7649 u116 116),Z3536,Z3536⟩⟩,⟨⟨Z586,(R (R Z5003 u38 38) u76 76),Z586,Z586⟩,⟨Z1814,Z5914,Z1814,Z1814⟩,⟨(R (R Z2779 u22 22) u38 38),(R Z6970 u70 70),(R (R Z2779 u22 22) u38 38),(R (R Z2779 u22 22) u38 38)⟩,⟨Z3767,(R (R Z7815 u116 116) u118 118),Z3767,Z3767⟩⟩,⟨⟨(R u48 (R u15 Z767 15) 48),Z5140,(R u48 (R u15 Z767 15) 48),(R u48 (R u15 Z767 15) 48)⟩,⟨(R Z2001 u47 47),(R (R Z6340 u85 85) u116 116),(R Z2001 u47 47),(R Z2001 u47 47)⟩,⟨(R u127 (R u124 Z3051 124) 127),Z7106,(R u127 (R u124 Z3051 124) 127),(R u127 (R u124 Z3051 124) 127)⟩,Z4168⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z4806 u106 106),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u82 Z1323 82),(R Z5558 u38 38),(R u82 Z1323 82),(R u82 Z1323 82)⟩,⟨Z2257,(R Z6736 u68 68),Z2257,Z2257⟩,⟨(R u127 (R u124 Z3295 124) 127),(R (R Z7446 u85 85) u104 104),(R u127 (R u124 Z3295 124) 127),(R u127 (R u124 Z3295 124) 127)⟩⟩,⟨⟨(R u65 Z434 65),(R Z4909 u76 76),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u63 (R u15 Z1572 15) 63),(R Z5732 u106 106),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u113 Z2534 113),(R (R Z6868 u68 68) u104 104),(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3614,(R Z7679 u116 116),Z3614,Z3614⟩⟩,⟨⟨(R u79 Z658 79),(R (R Z5024 u38 38) u76 76),(R u79 Z658 79),(R u79 Z658 79)⟩,⟨Z1831,(R (R Z6024 u68 68) u118 118),Z1831,Z1831⟩,⟨(R u127 Z2852 127),(R (R Z7006 u70 70) u116 116),(R u127 Z2852 127),(R u127 Z2852 127)⟩,⟨Z3831,Z7836,Z3831,Z3831⟩⟩,⟨⟨Z960,(R Z5162 u38 38),Z960,Z960⟩,⟨Z2049,(R Z6484 u116 116),Z2049,Z2049⟩,⟨(R u124 (R Z3122 u116 116) 124),(R Z7143 u118 118),(R u124 (R Z3122 u116 116) 124),(R u124 (R Z3122 u116 116) 124)⟩,(R Z4444 u106 106)⟩⟩,⟨⟨⟨(R u1 Z200 1),Z4826,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1376,(R Z5599 u38 38),Z1376,Z1376⟩,⟨Z2345,(R (R Z6777 u68 68) u118 118),Z2345,Z2345⟩,⟨Z3378,(R (R Z7483 u85 85) u116 116),Z3378,Z3378⟩⟩,⟨⟨Z478,(R Z4958 u76 76),Z478,Z478⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5767,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u49 Z2596 49),(R Z6889 u70 70),(R u49 Z2596 49),(R u49 Z2596 49)⟩,⟨Z3654,(R (R Z7751 u104 104) u116 116),Z3654,Z3654⟩⟩,⟨⟨(R (R Z722 u70 70) u94 94),Z5088,(R (R Z722 u70 70) u94 94),(R (R Z722 u70 70) u94 94)⟩,⟨(R (R (R Z1869 u68 68) u104 104) u116 116),Z6108,(R (R (R Z1869 u68 68) u104 104) u116 116),(R (R (R Z1869 u68 68) u104 104) u116 116)⟩,⟨(R u49 Z2929 49),(R (R Z7029 u70 70) u118 118),(R u49 Z2929 49),(R u49 Z2929 49)⟩,Z3880⟩,⟨⟨(R Z1044 u22 22),(R Z5436 u106 106),(R Z1044 u22 22),(R Z1044 u22 22)⟩,⟨(R Z2133 u106 106),(R Z6592 u116 116),(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨Z3177,(R Z7164 u116 116),Z3177,Z3177⟩,(R Z4564 u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z4741 u76 76),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1236,Z5507,Z1236,Z1236⟩,⟨Z2155,Z6672,Z2155,Z2155⟩,⟨(R u63 Z3238 63),(R Z7341 u118 118),(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨(R u15 Z318 15),Z4858,(R u15 Z318 15),(R u15 Z318 15)⟩,⟨(R u124 Z1427 124),Z5653,(R u124 Z1427 124),(R u124 Z1427 124)⟩,⟨(R (R Z2397 u106 106) u112 112),(R (R Z6822 u68 68) u104 104),(R (R Z2397 u106 106) u112 112),(R (R Z2397 u106 106) u112 112)⟩,⟨Z3463,(R Z7621 u118 118),Z3463,Z3463⟩⟩,⟨⟨(R u79 Z550 79),(R (R Z4984 u76 76) u106 106),(R u79 Z550 79),(R u79 Z550 79)⟩,⟨Z1785,(R Z5817 u106 106),Z1785,Z1785⟩,⟨(R u49 Z2713 49),(R (R Z6942 u70 70) u85 85),(R u49 Z2713 49),(R u49 Z2713 49)⟩,⟨Z3739,(R (R Z7780 u104 104) u118 118),Z3739,Z3739⟩⟩,⟨⟨(R u79 Z753 79),(R Z5120 u106 106),(R u79 Z753 79),(R u79 Z753 79)⟩,⟨Z1923,Z6276,Z1923,Z1923⟩,⟨(R u124 Z2992 124),(R (R Z7080 u85 85) u118 118),(R u124 Z2992 124),(R u124 Z2992 124)⟩,(R Z4080 u76 76)⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4761 u106 106),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1288,Z5536,Z1288,Z1288⟩,⟨Z2238,(R (R Z6722 u68 68) u70 70),Z2238,Z2238⟩,⟨(R u127 Z3261 127),(R Z7413 u85 85),(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨(R Z377 u24 24),Z4880,(R Z377 u24 24),(R Z377 u24 24)⟩,⟨(R u30 Z1506 30),(R Z5710 u106 106),(R u30 Z1506 30),(R u30 Z1506 30)⟩,⟨(R u49 Z2514 49),(R Z6851 u68 68),(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨Z3559,(R Z7660 u104 104),Z3559,Z3559⟩⟩,⟨⟨Z590,(R Z5007 u76 76),Z590,Z590⟩,⟨Z1819,(R Z5960 u68 68),Z1819,Z1819⟩,⟨(R u63 Z2814 63),(R Z6978 u70 70),(R u63 Z2814 63),(R u63 Z2814 63)⟩,⟨Z3774,(R (R Z7821 u104 104) u118 118),Z3774,Z3774⟩⟩,⟨⟨(R u79 Z792 79),Z5145,(R u79 Z792 79),(R u79 Z792 79)⟩,⟨(R Z2024 u104 104),Z6416,(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨(R u127 Z3062 127),Z7114,(R u127 Z3062 127),(R u127 Z3062 127)⟩,Z4320⟩⟩,⟨⟨⟨(R u20 Z147 20),Z4812,(R u20 Z147 20),(R u20 Z147 20)⟩,⟨Z1330,(R Z5566 u106 106),Z1330,Z1330⟩,⟨Z2295,(R Z6743 u68 68),Z2295,Z2295⟩,⟨Z3319,(R (R Z7450 u85 85) u116 116),Z3319,Z3319⟩⟩,⟨⟨(R u65 Z446 65),(R Z4913 u76 76),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u127 (R u79 Z1598 79) 127),Z5740,(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨Z2541,(R Z6873 u68 68),Z2541,Z2541⟩,⟨Z3619,Z7684,Z3619,Z3619⟩⟩,⟨⟨Z686,(R Z5030 u76 76),Z686,Z686⟩,⟨Z1835,(R (R Z6044 u70 70) u85 85),Z1835,Z1835⟩,⟨Z2870,(R (R Z7014 u70 70) u118 118),Z2870,Z2870⟩,⟨Z3845,(R Z7842 u118 118),Z3845,Z3845⟩⟩,⟨⟨(R (R Z966 u81 81) u84 84),Z5171,(R (R Z966 u81 81) u84 84),(R (R Z966 u81 81) u84 84)⟩,⟨Z2086,Z6548,Z2086,Z2086⟩,⟨(R u63 Z3128 63),(R Z7150 u118 118),(R u63 Z3128 63),(R u63 Z3128 63)⟩,Z4516⟩⟩,⟨⟨⟨(R u65 Z238 65),(R Z4831 u106 106),(R u65 Z238 65),(R u65 Z238 65)⟩,⟨Z1390,Z5607,Z1390,Z1390⟩,⟨(R u48 Z2351 48),(R (R (R Z6786 u68 68) u85 85) u104 104),(R u48 Z2351 48),(R u48 Z2351 48)⟩,⟨Z3395,(R (R Z7488 u85 85) u118 118),Z3395,Z3395⟩⟩,⟨⟨Z483,(R Z4965 u76 76),Z483,Z483⟩,⟨Z1712,(R Z5773 u106 106),Z1712,Z1712⟩,⟨(R u113 Z2633 113),(R Z6896 u70 70),(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3665,Z7755,Z3665,Z3665⟩⟩,⟨⟨(R u15 Z728 15),(R Z5095 u106 106),(R u15 Z728 15),(R u15 Z728 15)⟩,⟨Z1886,Z6136,Z1886,Z1886⟩,⟨(R u113 Z2946 113),(R (R (R Z7034 u70 70) u116 116) u118 118),(R u113 Z2946 113),(R u113 Z2946 113)⟩,Z3886⟩,⟨⟨(R Z1151 u24 24),Z5449,(R Z1151 u24 24),(R Z1151 u24 24)⟩,⟨Z2138,Z6608,Z2138,Z2138⟩,⟨Z3194,(R Z7168 u118 118),Z3194,Z3194⟩,(R Z4601 u38 38)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z4745 u76 76),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1260,Z5518,Z1260,Z1260⟩,⟨Z2189,(R Z6692 u116 116),Z2189,Z2189⟩,⟨(R u127 Z3249 127),(R Z7360 u118 118),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨(R u79 Z334 79),Z4863,(R u79 Z334 79),(R u79 Z334 79)⟩,⟨(R u30 Z1452 30),Z5657,(R u30 Z1452 30),(R u30 Z1452 30)⟩,⟨(R u127 (R u79 Z2446 79) 127),(R (R Z6827 u68 68) u118 118),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨Z3510,(R Z7628 u118 118),Z3510,Z3510⟩⟩,⟨⟨(R u79 Z557 79),(R Z4992 u76 76),(R u79 Z557 79),(R u79 Z557 79)⟩,⟨Z1791,(R Z5838 u106 106),Z1791,Z1791⟩,⟨(R (R Z2750 u85 85) u118 118),(R Z6961 u70 70),(R (R Z2750 u85 85) u118 118),(R (R Z2750 u85 85) u118 118)⟩,⟨Z3758,(R Z7796 u118 118),Z3758,Z3758⟩⟩,⟨⟨Z758,Z5128,Z758,Z758⟩,⟨(R (R (R Z1974 u70 70) u104 104) u118 118),Z6292,(R (R (R Z1974 u70 70) u104 104) u118 118),(R (R (R Z1974 u70 70) u104 104) u118 118)⟩,⟨(R u124 Z3006 124),Z7098,(R u124 Z3006 124),(R u124 Z3006 124)⟩,(R Z4100 u76 76)⟩⟩,⟨⟨⟨Z88,Z4767,Z88,Z88⟩,⟨Z1298,Z5543,Z1298,Z1298⟩,⟨(R u48 Z2243 48),(R (R Z6726 u68 68) u70 70),(R u48 Z2243 48),(R u48 Z2243 48)⟩,⟨(R u63 (R u48 Z3267 48) 63),(R Z7426 u85 85),(R u63 (R u48 Z3267 48) 63),(R u63 (R u48 Z3267 48) 63)⟩⟩,⟨⟨Z406,(R Z4886 u106 106),Z406,Z406⟩,⟨(R u30 Z1513 30),(R Z5717 u38 38),(R u30 Z1513 30),(R u30 Z1513 30)⟩,⟨(R u49 Z2524 49),(R Z6857 u68 68),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3578,(R Z7669 u104 104),Z3578,Z3578⟩⟩,⟨⟨(R u15 Z631 15),(R Z5013 u76 76),(R u15 Z631 15),(R u15 Z631 15)⟩,⟨Z1823,(R Z5992 u68 68),Z1823,Z1823⟩,⟨(R u127 Z2834 127),(R (R Z6994 u70 70) u104 104),(R u127 Z2834 127),(R u127 Z2834 127)⟩,⟨Z3813,(R (R Z7827 u104 104) u116 116),Z3813,Z3813⟩⟩,⟨⟨(R u49 (R u1 Z831 1) 49),(R Z5150 u106 106),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨Z2029,(R Z6441 u118 118),Z2029,Z2029⟩,⟨(R u124 Z3107 124),Z7129,(R u124 Z3107 124),(R u124 Z3107 124)⟩,Z4372⟩⟩,⟨⟨⟨(R u20 Z158 20),Z4816,(R u20 Z158 20),(R u20 Z158 20)⟩,⟨Z1343,Z5574,Z1343,Z1343⟩,⟨(R Z2319 u47 47),(R Z6747 u68 68),(R Z2319 u47 47),(R Z2319 u47 47)⟩,⟨Z3324,(R (R Z7466 u85 85) u118 118),Z3324,Z3324⟩⟩,⟨⟨(R u65 Z452 65),(R Z4918 u76 76),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨(R u88 Z1649 88),Z5751,(R u88 Z1649 88),(R u88 Z1649 88)⟩,⟨(R u49 Z2546 49),(R (R Z6878 u68 68) u116 116),(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨Z3635,(R Z7734 u104 104),Z3635,Z3635⟩⟩,⟨⟨(R u30 Z691 30),(R (R Z5036 u76 76) u106 106),(R u30 Z691 30),(R u30 Z691 30)⟩,⟨Z1840,(R Z6072 u70 70),Z1840,Z1840⟩,⟨(R Z2884 u24 24),(R (R Z7018 u70 70) u104 104),(R Z2884 u24 24),(R Z2884 u24 24)⟩,⟨Z3854,(R Z7848 u118 118),Z3854,Z3854⟩⟩,⟨⟨(R u20 Z979 20),(R Z5177 u106 106),(R u20 Z979 20),(R u20 Z979 20)⟩,⟨Z2095,(R Z6561 u118 118),Z2095,Z2095⟩,⟨(R u127 Z3152 127),(R (R Z7156 u104 104) u118 118),(R u127 Z3152 127),(R u127 Z3152 127)⟩,Z4524⟩⟩,⟨⟨⟨(R Z269 u38 38),(R Z4840 u38 38),(R Z269 u38 38),(R Z269 u38 38)⟩,⟨Z1395,(R (R Z5618 u38 38) u106 106),Z1395,Z1395⟩,⟨Z2358,(R (R Z6792 u68 68) u85 85),Z2358,Z2358⟩,⟨Z3413,Z7593,Z3413,Z3413⟩⟩,⟨⟨Z502,(R Z4969 u76 76),Z502,Z502⟩,⟨Z1736,(R Z5790 u38 38),Z1736,Z1736⟩,⟨(R Z2645 u116 116),(R Z6920 u70 70),(R Z2645 u116 116),(R Z2645 u116 116)⟩,⟨Z3684,Z7759,Z3684,Z3684⟩⟩,⟨⟨(R u15 Z736 15),Z5103,(R u15 Z736 15),(R u15 Z736 15)⟩,⟨(R Z1896 u38 38),Z6156,(R Z1896 u38 38),(R Z1896 u38 38)⟩,⟨(R u113 Z2955 113),Z7058,(R u113 Z2955 113),(R u113 Z2955 113)⟩,Z3992⟩,⟨⟨(R u88 Z1162 88),Z5463,(R u88 Z1162 88),(R u88 Z1162 88)⟩,⟨Z2142,(R Z6624 u118 118),Z2142,Z2142⟩,⟨Z3198,(R Z7172 u118 118),Z3198,Z3198⟩,(R Z4653 u106 106)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z4700,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u88 Z1216 88),(R Z5478 u38 38),(R u88 Z1216 88),(R u88 Z1216 88)⟩,⟨Z2147,(R (R Z6644 u104 104) u116 116),Z2147,Z2147⟩,⟨(R (R Z3227 u94 94) u118 118),(R Z7325 u104 104),(R (R Z3227 u94 94) u118 118),(R (R Z3227 u94 94) u118 118)⟩⟩,⟨⟨Z300,Z4849,Z300,Z300⟩,⟨(R u20 Z1402 20),(R Z5632 u106 106),(R u20 Z1402 20),(R u20 Z1402 20)⟩,⟨(R Z2373 u38 38),(R Z6814 u68 68),(R Z2373 u38 38),(R Z2373 u38 38)⟩,⟨Z3432,(R Z7605 u104 104),Z3432,Z3432⟩⟩,⟨⟨(R Z510 u106 106),(R Z4976 u76 76),(R Z510 u106 106),(R Z510 u106 106)⟩,⟨Z1761,(R (R Z5799 u38 38) u106 106),Z1761,Z1761⟩,⟨(R u20 Z2663 20),(R (R Z6930 u70 70) u118 118),(R u20 Z2663 20),(R u20 Z2663 20)⟩,⟨Z3710,(R Z7764 u118 118),Z3710,Z3710⟩⟩,⟨⟨(R u79 Z745 79),Z5109,(R u79 Z745 79),(R u79 Z745 79)⟩,⟨Z1906,Z6244,Z1906,Z1906⟩,⟨Z2984,(R Z7066 u118 118),Z2984,Z2984⟩,Z4008⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u81 81),Z4754,(R (R u65 Z34 65) u81 81),(R (R u65 Z34 65) u81 81)⟩,⟨Z1273,Z5526,Z1273,Z1273⟩,⟨(R Z2212 u47 47),(R Z6710 u118 118),(R Z2212 u47 47),(R Z2212 u47 47)⟩,⟨(R u127 Z3254 127),Z7387,(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R u79 Z346 79),(R Z4870 u38 38),(R u79 Z346 79),(R u79 Z346 79)⟩,⟨(R (R Z1494 u85 85) u94 94),(R Z5679 u38 38),(R (R Z1494 u85 85) u94 94),(R (R Z1494 u85 85) u94 94)⟩,⟨(R u48 (R Z2476 u47 47) 48),(R Z6842 u68 68),(R u48 (R Z2476 u47 47) 48),(R u48 (R Z2476 u47 47) 48)⟩,⟨Z3522,Z7646,Z3522,Z3522⟩⟩,⟨⟨Z579,(R Z4999 u76 76),Z579,Z579⟩,⟨Z1811,(R Z5851 u106 106),Z1811,Z1811⟩,⟨(R (R Z2776 u22 22) u38 38),(R Z6967 u70 70),(R (R Z2776 u22 22) u38 38),(R (R Z2776 u22 22) u38 38)⟩,⟨Z3763,(R (R Z7801 u104 104) u118 118),Z3763,Z3763⟩⟩,⟨⟨(R u15 Z764 15),Z5137,(R u15 Z764 15),(R u15 Z764 15)⟩,⟨Z1983,(R (R Z6324 u85 85) u104 104),Z1983,Z1983⟩,⟨(R u127 (R u124 Z3045 124) 127),Z7103,(R u127 (R u124 Z3045 124) 127),(R u127 (R u124 Z3045 124) 127)⟩,Z4145⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4803,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1317,(R (R Z5552 u38 38) u106 106),Z1317,Z1317⟩,⟨Z2251,(R Z6732 u68 68),Z2251,Z2251⟩,⟨(R u127 (R u124 Z3291 124) 127),(R Z7433 u85 85),(R u127 (R u124 Z3291 124) 127),(R u127 (R u124 Z3291 124) 127)⟩⟩,⟨⟨(R u1 Z421 1),(R Z4906 u76 76),(R u1 Z421 1),(R u1 Z421 1)⟩,⟨(R u30 (R Z1526 u22 22) 30),(R Z5725 u106 106),(R u30 (R Z1526 u22 22) 30),(R u30 (R Z1526 u22 22) 30)⟩,⟨(R u113 Z2530 113),(R (R Z6865 u68 68) u104 104),(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3603,Z7674,Z3603,Z3603⟩⟩,⟨⟨(R u79 Z648 79),(R (R Z5021 u38 38) u76 76),(R u79 Z648 79),(R u79 Z648 79)⟩,⟨Z1828,(R Z6012 u68 68),Z1828,Z1828⟩,⟨(R u127 Z2847 127),(R (R Z6999 u70 70) u118 118),(R u127 Z2847 127),(R u127 Z2847 127)⟩,⟨Z3828,(R (R Z7832 u104 104) u118 118),Z3828,Z3828⟩⟩,⟨⟨(R u20 Z922 20),(R (R Z5158 u38 38) u106 106),(R u20 Z922 20),(R u20 Z922 20)⟩,⟨Z2040,Z6472,Z2040,Z2040⟩,⟨(R u124 (R Z3118 u116 116) 124),(R Z7134 u116 116),(R u124 (R Z3118 u116 116) 124),(R u124 (R Z3118 u116 116) 124)⟩,Z4420⟩⟩,⟨⟨⟨Z194,Z4821,Z194,Z194⟩,⟨Z1370,(R Z5591 u106 106),Z1370,Z1370⟩,⟨Z2342,(R Z6774 u68 68),Z2342,Z2342⟩,⟨Z3372,(R (R (R Z7472 u85 85) u104 104) u118 118),Z3372,Z3372⟩⟩,⟨⟨Z473,(R Z4955 u76 76),Z473,Z473⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z5761 u106 106),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 (R u82 Z2577 82) 113),(R (R Z6883 u68 68) u118 118),(R u113 (R u82 Z2577 82) 113),(R u113 (R u82 Z2577 82) 113)⟩,⟨Z3644,(R Z7748 u104 104),Z3644,Z3644⟩⟩,⟨⟨(R Z719 u70 70),(R Z5048 u76 76),(R Z719 u70 70),(R Z719 u70 70)⟩,⟨(R (R Z1866 u68 68) u104 104),(R (R Z6092 u70 70) u116 116),(R (R Z1866 u68 68) u104 104),(R (R Z1866 u68 68) u104 104)⟩,⟨(R u49 Z2920 49),(R Z7026 u70 70),(R u49 Z2920 49),(R u49 Z2920 49)⟩,Z3875⟩,⟨⟨(R (R u20 (R Z993 u18 18) 20) u24 24),(R Z5424 u106 106),(R (R u20 (R Z993 u18 18) 20) u24 24),(R (R u20 (R Z993 u18 18) 20) u24 24)⟩,⟨Z2108,Z6580,Z2108,Z2108⟩,⟨(R u127 Z3165 127),(R Z7161 u118 118),(R u127 Z3165 127),(R u127 Z3165 127)⟩,Z4544⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R Z4738 u76 76),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u88 (R u86 Z1224 86) 88),(R Z5489 u106 106),(R u88 (R u86 Z1224 86) 88),(R u88 (R u86 Z1224 86) 88)⟩,⟨Z2152,Z6660,Z2152,Z2152⟩,⟨(R u63 Z3233 63),(R Z7336 u104 104),(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨(R u15 Z309 15),Z4853,(R u15 Z309 15),(R u15 Z309 15)⟩,⟨(R u20 Z1411 20),Z5640,(R u20 Z1411 20),(R u20 Z1411 20)⟩,⟨Z2394,(R Z6819 u68 68),Z2394,Z2394⟩,⟨Z3452,(R (R Z7615 u104 104) u116 116),Z3452,Z3452⟩⟩,⟨⟨(R u15 Z519 15),(R Z4981 u76 76),(R u15 Z519 15),(R u15 Z519 15)⟩,⟨Z1770,(R Z5808 u38 38),Z1770,Z1770⟩,⟨(R u49 Z2701 49),(R (R Z6938 u70 70) u85 85),(R u49 Z2701 49),(R u49 Z2701 49)⟩,⟨Z3733,(R Z7768 u118 118),Z3733,Z3733⟩⟩,⟨⟨(R u79 Z749 79),Z5115,(R u79 Z749 79),(R u79 Z749 79)⟩,⟨Z1919,Z6264,Z1919,Z1919⟩,⟨(R Z2989 u60 60),(R Z7074 u85 85),(R Z2989 u60 60),(R Z2989 u60 60)⟩,(R Z4061 u76 76)⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4758,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R Z1285 u81 81),(R Z5533 u38 38),(R Z1285 u81 81),(R Z1285 u81 81)⟩,⟨Z2224,(R (R Z6718 u68 68) u70 70),Z2224,Z2224⟩,⟨(R u127 Z3258 127),(R (R Z7395 u116 116) u118 118),(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨Z364,(R Z4876 u106 106),Z364,Z364⟩,⟨(R u30 Z1501 30),Z5706,(R u30 Z1501 30),(R u30 Z1501 30)⟩,⟨(R u49 Z2509 49),(R (R Z6846 u68 68) u118 118),(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨Z3542,(R Z7650 u118 118),Z3542,Z3542⟩⟩,⟨⟨Z587,(R Z5004 u76 76),Z587,Z587⟩,⟨Z1815,Z5922,Z1815,Z1815⟩,⟨Z2806,(R Z6972 u70 70),Z2806,Z2806⟩,⟨Z3769,(R Z7817 u118 118),Z3769,Z3769⟩⟩,⟨⟨(R u48 (R u15 Z768 15) 48),(R Z5141 u106 106),(R u48 (R u15 Z768 15) 48),(R u48 (R u15 Z768 15) 48)⟩,⟨(R Z2002 u47 47),(R (R Z6344 u85 85) u118 118),(R Z2002 u47 47),(R Z2002 u47 47)⟩,⟨(R u127 Z3056 127),Z7108,(R u127 Z3056 127),(R u127 Z3056 127)⟩,Z4172⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4807,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1324,(R Z5559 u106 106),Z1324,Z1324⟩,⟨(R u48 Z2260 48),(R Z6738 u68 68),(R u48 Z2260 48),(R u48 Z2260 48)⟩,⟨(R u127 (R u124 Z3297 124) 127),(R Z7447 u85 85),(R u127 (R u124 Z3297 124) 127),(R u127 (R u124 Z3297 124) 127)⟩⟩,⟨⟨(R u65 Z437 65),(R Z4910 u76 76),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R u63 (R u15 Z1573 15) 63),(R Z5733 u106 106),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u113 Z2535 113),(R Z6869 u68 68),(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨Z3616,(R Z7680 u118 118),Z3616,Z3616⟩⟩,⟨⟨(R u79 Z659 79),(R (R Z5026 u38 38) u76 76),(R u79 Z659 79),(R u79 Z659 79)⟩,⟨Z1832,(R Z6028 u68 68),Z1832,Z1832⟩,⟨Z2855,(R (R Z7007 u70 70) u118 118),Z2855,Z2855⟩,⟨Z3832,(R Z7837 u116 116),Z3832,Z3832⟩⟩,⟨⟨Z961,(R Z5164 u38 38),Z961,Z961⟩,⟨(R u48 Z2050 48),Z6536,(R u48 Z2050 48),(R u48 Z2050 48)⟩,⟨(R u124 (R Z3123 u116 116) 124),(R Z7145 u104 104),(R u124 (R Z3123 u116 116) 124),(R u124 (R Z3123 u116 116) 124)⟩,Z4448⟩⟩,⟨⟨⟨(R u1 Z201 1),Z4827,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨Z1381,Z5600,Z1381,Z1381⟩,⟨Z2347,(R (R Z6780 u68 68) u85 85),Z2347,Z2347⟩,⟨Z3380,(R (R Z7484 u85 85) u118 118),Z3380,Z3380⟩⟩,⟨⟨Z480,(R (R Z4959 u76 76) u106 106),Z480,Z480⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z5768 u106 106),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u49 Z2597 49),(R Z6891 u70 70),(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3656,(R (R Z7752 u104 104) u118 118),Z3656,Z3656⟩⟩,⟨⟨(R (R Z723 u70 70) u94 94),Z5089,(R (R Z723 u70 70) u94 94),(R (R Z723 u70 70) u94 94)⟩,⟨(R (R (R Z1870 u68 68) u104 104) u116 116),(R Z6112 u85 85),(R (R (R Z1870 u68 68) u104 104) u116 116),(R (R (R Z1870 u68 68) u104 104) u116 116)⟩,⟨(R u49 Z2932 49),(R (R Z7031 u70 70) u116 116),(R u49 Z2932 49),(R u49 Z2932 49)⟩,Z3881⟩,⟨⟨(R Z1046 u22 22),Z5440,(R Z1046 u22 22),(R Z1046 u22 22)⟩,⟨(R Z2134 u106 106),(R Z6596 u118 118),(R Z2134 u106 106),(R Z2134 u106 106)⟩,⟨Z3183,(R Z7165 u118 118),Z3183,Z3183⟩,Z4568⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R Z4742 u38 38) u76 76),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1256,Z5510,Z1256,Z1256⟩,⟨Z2156,Z6676,Z2156,Z2156⟩,⟨(R u63 Z3241 63),Z7354,(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨(R u15 Z320 15),(R Z4859 u38 38),(R u15 Z320 15),(R u15 Z320 15)⟩,⟨(R u124 Z1433 124),(R Z5654 u38 38),(R u124 Z1433 124),(R u124 Z1433 124)⟩,⟨(R Z2399 u106 106),(R Z6824 u68 68),(R Z2399 u106 106),(R Z2399 u106 106)⟩,⟨Z3465,Z7622,Z3465,Z3465⟩⟩,⟨⟨(R u79 Z551 79),(R Z4988 u76 76),(R u79 Z551 79),(R u79 Z551 79)⟩,⟨Z1786,(R Z5818 u106 106),Z1786,Z1786⟩,⟨(R u49 Z2719 49),(R (R (R Z6943 u70 70) u85 85) u116 116),(R u49 Z2719 49),(R u49 Z2719 49)⟩,⟨Z3741,(R Z7788 u116 116),Z3741,Z3741⟩⟩,⟨⟨(R u79 Z754 79),Z5124,(R u79 Z754 79),(R u79 Z754 79)⟩,⟨Z1955,Z6280,Z1955,Z1955⟩,⟨(R u124 Z2995 124),(R Z7081 u85 85),(R u124 Z2995 124),(R u124 Z2995 124)⟩,(R Z4084 u76 76)⟩⟩,⟨⟨⟨(R u82 (R u65 Z69 65) 82),Z4762,(R u82 (R u65 Z69 65) 82),(R u82 (R u65 Z69 65) 82)⟩,⟨(R u30 Z1289 30),Z5537,(R u30 Z1289 30),(R u30 Z1289 30)⟩,⟨Z2240,(R (R Z6723 u68 68) u70 70),Z2240,Z2240⟩,⟨(R u127 Z3263 127),(R (R Z7416 u85 85) u104 104),(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨(R Z378 u24 24),Z4882,(R Z378 u24 24),(R Z378 u24 24)⟩,⟨(R u30 Z1507 30),Z5712,(R u30 Z1507 30),(R u30 Z1507 30)⟩,⟨(R u49 Z2515 49),(R (R Z6853 u68 68) u116 116),(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨Z3560,Z7662,Z3560,Z3560⟩⟩,⟨⟨Z591,(R Z5009 u76 76),Z591,Z591⟩,⟨Z1820,(R Z5968 u68 68),Z1820,Z1820⟩,⟨(R u63 Z2815 63),(R (R Z6979 u70 70) u116 116),(R u63 Z2815 63),(R u63 Z2815 63)⟩,⟨Z3794,(R Z7822 u104 104),Z3794,Z3794⟩⟩,⟨⟨(R (R Z810 u76 76) u112 112),Z5147,(R (R Z810 u76 76) u112 112),(R (R Z810 u76 76) u112 112)⟩,⟨(R Z2025 u104 104),(R Z6424 u104 104),(R Z2025 u104 104),(R Z2025 u104 104)⟩,⟨(R u127 Z3063 127),(R Z7115 u116 116),(R u127 Z3063 127),(R u127 Z3063 127)⟩,Z4324⟩⟩,⟨⟨⟨(R u20 Z149 20),Z4813,(R u20 Z149 20),(R u20 Z149 20)⟩,⟨(R u82 Z1334 82),(R Z5567 u106 106),(R u82 Z1334 82),(R u82 Z1334 82)⟩,⟨Z2300,(R Z6744 u68 68),Z2300,Z2300⟩,⟨Z3320,(R (R Z7451 u85 85) u118 118),Z3320,Z3320⟩⟩,⟨⟨(R u65 Z447 65),(R (R Z4914 u76 76) u106 106),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u127 (R u79 Z1599 79) 127),Z5742,(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u49 Z2542 49),(R (R Z6875 u68 68) u116 116),(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨Z3620,(R (R Z7685 u116 116) u118 118),Z3620,Z3620⟩⟩,⟨⟨(R u30 Z688 30),(R Z5031 u76 76),(R u30 Z688 30),(R u30 Z688 30)⟩,⟨Z1836,(R Z6052 u70 70),Z1836,Z1836⟩,⟨Z2871,(R Z7015 u70 70),Z2871,Z2871⟩,⟨Z3847,(R Z7844 u118 118),Z3847,Z3847⟩⟩,⟨⟨(R (R Z967 u81 81) u84 84),(R Z5172 u106 106),(R (R Z967 u81 81) u84 84),(R (R Z967 u81 81) u84 84)⟩,⟨Z2087,Z6552,Z2087,Z2087⟩,⟨(R u63 Z3138 63),(R Z7152 u104 104),(R u63 Z3138 63),(R u63 Z3138 63)⟩,(R Z4517 u38 38)⟩⟩,⟨⟨⟨(R (R Z244 u70 70) u85 85),Z4835,(R (R Z244 u70 70) u85 85),(R (R Z244 u70 70) u85 85)⟩,⟨Z1392,(R Z5608 u38 38),Z1392,Z1392⟩,⟨(R u48 Z2352 48),(R (R Z6788 u68 68) u85 85),(R u48 Z2352 48),(R u48 Z2352 48)⟩,⟨Z3397,(R Z7571 u104 104),Z3397,Z3397⟩⟩,⟨⟨Z484,(R Z4966 u76 76),Z484,Z484⟩,⟨(R Z1733 u38 38),Z5776,(R Z1733 u38 38),(R Z1733 u38 38)⟩,⟨(R u113 Z2634 113),(R (R Z6898 u70 70) u116 116),(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3666,(R Z7756 u116 116),Z3666,Z3666⟩⟩,⟨⟨(R u15 Z731 15),Z5099,(R u15 Z731 15),(R u15 Z731 15)⟩,⟨Z1891,Z6140,Z1891,Z1891⟩,⟨(R u113 Z2947 113),(R (R Z7035 u70 70) u116 116),(R u113 Z2947 113),(R u113 Z2947 113)⟩,Z3934⟩,⟨⟨(R Z1153 u24 24),Z5451,(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨Z2139,Z6612,Z2139,Z2139⟩,⟨(R u30 Z3195 30),Z7169,(R u30 Z3195 30),(R u30 Z3195 30)⟩,(R Z4621 u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4746 u76 76),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1262,Z5521,Z1262,Z1262⟩,⟨Z2191,(R Z6696 u118 118),Z2191,Z2191⟩,⟨(R u127 Z3250 127),Z7361,(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨(R u79 Z335 79),Z4865,(R u79 Z335 79),(R u79 Z335 79)⟩,⟨(R u30 Z1453 30),Z5660,(R u30 Z1453 30),(R u30 Z1453 30)⟩,⟨(R u127 (R u79 Z2447 79) 127),(R Z6828 u68 68),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨Z3512,(R (R Z7630 u116 116) u118 118),Z3512,Z3512⟩⟩,⟨⟨(R Z562 u76 76),(R (R Z4993 u38 38) u76 76),(R Z562 u76 76),(R Z562 u76 76)⟩,⟨Z1796,(R Z5840 u106 106),Z1796,Z1796⟩,⟨Z2755,(R Z6962 u70 70),Z2755,Z2755⟩,⟨Z3759,(R Z7797 u104 104),Z3759,Z3759⟩⟩,⟨⟨(R u15 Z759 15),(R Z5129 u38 38),(R u15 Z759 15),(R u15 Z759 15)⟩,⟨(R (R Z1975 u70 70) u118 118),(R Z6300 u85 85),(R (R Z1975 u70 70) u118 118),(R (R Z1975 u70 70) u118 118)⟩,⟨(R Z3016 u106 106),Z7099,(R Z3016 u106 106),(R Z3016 u106 106)⟩,(R Z4112 u76 76)⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4799,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u30 Z1300 30),(R Z5544 u106 106),(R u30 Z1300 30),(R u30 Z1300 30)⟩,⟨Z2244,(R (R Z6727 u68 68) u70 70),Z2244,Z2244⟩,⟨(R u63 Z3268 63),(R (R Z7427 u85 85) u104 104),(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨(R u1 Z408 1),(R Z4888 u106 106),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R u30 Z1516 30),(R (R Z5718 u38 38) u106 106),(R u30 Z1516 30),(R u30 Z1516 30)⟩,⟨(R u113 Z2525 113),(R (R Z6861 u68 68) u118 118),(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨Z3579,(R (R Z7670 u104 104) u116 116),Z3579,Z3579⟩⟩,⟨⟨(R u15 Z634 15),(R (R Z5014 u76 76) u106 106),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨Z1824,(R Z5996 u68 68),Z1824,Z1824⟩,⟨(R u127 Z2837 127),(R Z6995 u70 70),(R u127 Z2837 127),(R u127 Z2837 127)⟩,⟨Z3814,(R (R Z7828 u104 104) u118 118),Z3814,Z3814⟩⟩,⟨⟨(R u86 (R u82 Z907 82) 86),Z5152,(R u86 (R u82 Z907 82) 86),(R u86 (R u82 Z907 82) 86)⟩,⟨(R u48 Z2035 48),(R Z6444 u118 118),(R u48 Z2035 48),(R u48 Z2035 48)⟩,⟨(R u124 Z3109 124),(R Z7130 u104 104),(R u124 Z3109 124),(R u124 Z3109 124)⟩,Z4375⟩⟩,⟨⟨⟨Z159,(R Z4817 u38 38),Z159,Z159⟩,⟨Z1357,Z5578,Z1357,Z1357⟩,⟨Z2326,(R Z6767 u68 68),Z2326,Z2326⟩,⟨Z3325,(R Z7467 u85 85),Z3325,Z3325⟩⟩,⟨⟨Z459,(R Z4920 u76 76),Z459,Z459⟩,⟨(R u88 Z1650 88),(R Z5753 u38 38),(R u88 Z1650 88),(R u88 Z1650 88)⟩,⟨(R u49 Z2547 49),(R (R Z6879 u68 68) u118 118),(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3637,Z7736,Z3637,Z3637⟩⟩,⟨⟨Z693,(R (R Z5037 u76 76) u106 106),Z693,Z693⟩,⟨Z1843,(R (R Z6076 u70 70) u104 104),Z1843,Z1843⟩,⟨(R Z2885 u24 24),(R (R (R Z7019 u70 70) u104 104) u116 116),(R Z2885 u24 24),(R Z2885 u24 24)⟩,⟨Z3861,(R (R Z7849 u116 116) u118 118),Z3861,Z3861⟩⟩,⟨⟨(R u20 Z980 20),Z5184,(R u20 Z980 20),(R u20 Z980 20)⟩,⟨Z2096,(R Z6564 u118 118),Z2096,Z2096⟩,⟨(R u127 Z3153 127),(R Z7157 u104 104),(R u127 Z3153 127),(R u127 Z3153 127)⟩,(R Z4528 u106 106)⟩⟩,⟨⟨⟨(R (R Z270 u22 22) u38 38),Z4841,(R (R Z270 u22 22) u38 38),(R (R Z270 u22 22) u38 38)⟩,⟨(R u20 Z1396 20),(R Z5619 u38 38),(R u20 Z1396 20),(R u20 Z1396 20)⟩,⟨(R u48 Z2360 48),(R Z6806 u68 68),(R u48 Z2360 48),(R u48 Z2360 48)⟩,⟨Z3415,(R Z7594 u116 116),Z3415,Z3415⟩⟩,⟨⟨(R Z506 u76 76),(R (R Z4970 u38 38) u76 76),(R Z506 u76 76),(R Z506 u76 76)⟩,⟨(R Z1737 u38 38),(R Z5791 u38 38),(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨Z2653,(R Z6922 u70 70),Z2653,Z2653⟩,⟨Z3686,(R Z7760 u116 116),Z3686,Z3686⟩⟩,⟨⟨(R (R u15 Z741 15) u47 47),Z5104,(R (R u15 Z741 15) u47 47),(R (R u15 Z741 15) u47 47)⟩,⟨Z1899,(R Z6160 u116 116),Z1899,Z1899⟩,⟨(R u113 Z2956 113),(R Z7061 u104 104),(R u113 Z2956 113),(R u113 Z2956 113)⟩,Z3993⟩,⟨⟨(R Z1181 u85 85),(R Z5464 u38 38),(R Z1181 u85 85),(R Z1181 u85 85)⟩,⟨Z2143,Z6628,Z2143,Z2143⟩,⟨Z3209,(R Z7295 u85 85),Z3209,Z3209⟩,(R Z4656 u106 106)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p25454 ok25454)
