import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H3_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1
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
private def s30686 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3211625) (lf 57349) (lf 57349)) (node (lf 12953329821) (lf 8855274920576303972398) (lf 12953329821) (lf 12953329821)) (node (lf 7896134315035445444742) (lf 13557555274) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 13282160193960349040712) (lf 846766897684250660) (lf 13282160193960349040712) (lf 13282160193960349040712))) (node (node (lf 13624254603) (lf 138549404860460) (lf 13624254603) (lf 13624254603)) (node (lf 16040452267) (lf 138551351017536) (lf 16040452267) (lf 16040452267)) (node (lf 112713566560397) (lf 846777889042399240) (lf 112713566560397) (lf 112713566560397)) (node (lf 66528305946681) (lf 8117396152626348228658) (lf 66528305946681) (lf 66528305946681))) (node (node (lf 12013707411) (lf 8043708236831480463376) (lf 12013707411) (lf 12013707411)) (node (lf 9076653869361651925158) (lf 122606552645640) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 48933972254741) (lf 97865930522636) (lf 48933972254741) (lf 48933972254741)) (node (lf 8658067577) (lf 945859283626115132) (lf 8658067577) (lf 8658067577))) (node (node (lf 14698111115) (lf 7084369465202851627036) (lf 14698111115) (lf 14698111115)) (node (lf 139100906021021) (lf 1004423674189283364) (lf 139100906021021) (lf 139100906021021)) (node (lf 68725718605901) (lf 7748461254658811691028) (lf 68725718605901) (lf 68725718605901)) (lf 3359023))) (node (node (node (lf 1597587) (lf 3375485) (lf 1597587) (lf 1597587)) (node (lf 125355399856260) (lf 105565330604086) (lf 125355399856260) (lf 125355399856260)) (node (lf 4899512329) (lf 1564776) (lf 4899512329) (lf 4899512329)) (node (lf 7449731119) (lf 8117540260117842952228) (lf 7449731119) (lf 7449731119))) (node (node (lf 81000834017453136398098442) (lf 13423108168) (lf 81000834017453136398098442) (lf 81000834017453136398098442)) (node (lf 3959873587) (lf 138551887888456) (lf 3959873587) (lf 3959873587)) (node (lf 1071978770998051014) (lf 990899676335603720) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 8255135803) (lf 972875383026942002) (lf 8255135803) (lf 8255135803))) (node (node (lf 85771907383428) (lf 105557411594264) (lf 85771907383428) (lf 85771907383428)) (node (lf 12953526455) (lf 1004384090159480844) (lf 12953526455) (lf 12953526455)) (node (lf 119311441649815) (lf 108861046964236) (lf 119311441649815) (lf 119311441649815)) (node (lf 3219847) (lf 8117513256112264724548) (lf 3219847) (lf 3219847))) (node (node (lf 121506572230797) (lf 119857237147676) (lf 121506572230797) (lf 121506572230797)) (node (lf 11806208975238779568160) (lf 12819185706) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 1135028616763637916) (lf 891794097059708948) (lf 1135028616763637916) (lf 1135028616763637916)) (lf 3350935))) (node (node (node (lf 11074183301) (lf 864780748316999696) (lf 11074183301) (lf 11074183301)) (node (lf 1515685) (lf 9298276005921082507318) (lf 1515685) (lf 1515685)) (node (lf 58829174317131) (lf 801722100888010760) (lf 58829174317131) (lf 58829174317131)) (node (lf 7852679219) (lf 101166210285606) (lf 7852679219) (lf 7852679219))) (node (node (lf 3154255887) (lf 1135039058432458864) (lf 3154255887) (lf 3154255887)) (node (lf 4094058517) (lf 9298276018015710412876) (lf 4094058517) (lf 4094058517)) (node (lf 1513252360850833424) (lf 14764703752) (lf 1513252360850833424) (lf 1513252360850833424)) (node (lf 14020102025499227422780) (lf 7748515317645549535288) (lf 14020102025499227422780) (lf 14020102025499227422780))) (node (node (lf 14429642899) (lf 12482723864) (lf 14429642899) (lf 14429642899)) (node (lf 138001394393243) (lf 122604942688268) (lf 138001394393243) (lf 138001394393243)) (node (lf 66526426865737) (lf 6789140490831622602772) (lf 66526426865737) (lf 66526426865737)) (node (lf 3490065) (lf 945864781184254022) (lf 3490065) (lf 3490065))) (node (node (lf 8117414155484147122316) (lf 1135009369000722476) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 680003) (lf 1004413779926663224) (lf 680003) (lf 680003)) (node (lf 1990885) (lf 9932963860) (lf 1990885) (lf 1990885)) (lf 3293511))) (node (node (node (lf 13745036271623) (lf 10940022812) (lf 13745036271623) (lf 13745036271623)) (node (lf 24741897609229) (lf 138550948364346) (lf 24741897609229) (lf 24741897609229)) (node (lf 8043708269824413548682) (lf 90166933094408) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 7986667575) (lf 6936777505910978658346) (lf 7986667575) (lf 7986667575))) (node (node (lf 9346855575561) (lf 7084369458605781860368) (lf 9346855575561) (lf 9346855575561)) (node (lf 11363716799950966112276) (lf 119861129461846) (lf 11363716799950966112276) (lf 11363716799950966112276)) (node (lf 1089990970752647314) (lf 7231862344203410636812) (lf 1089990970752647314) (lf 1089990970752647314)) (node (lf 2105595) (lf 990893080876646456) (lf 2105595) (lf 2105595))) (node (node (lf 1269787) (lf 688152) (lf 1269787) (lf 1269787)) (node (lf 8389107771) (lf 1004423673115541524) (lf 8389107771) (lf 8389107771)) (node (lf 50033349713947) (lf 91269397528596) (lf 50033349713947) (lf 50033349713947)) (node (lf 3473695) (lf 990907374527807570) (lf 3473695) (lf 3473695))) (node (node (lf 1269903) (lf 1117004865827602476) (lf 1269903) (lf 1269903)) (node (lf 918844288368394372) (lf 105015977869372) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 6778560549) (lf 7969795170742057713700) (lf 6778560549) (lf 6778560549)) (lf 3408215)))) (node (node (node (node (lf 155655) (lf 3285391) (lf 155655) (lf 155655)) (node (lf 303139) (lf 112161863598126) (lf 303139) (lf 303139)) (node (lf 1646665) (lf 122609103437898) (lf 1646665) (lf 1646665)) (node (lf 1925227) (lf 107763145932836) (lf 1925227) (lf 1925227))) (node (node (lf 13624369291) (lf 12215148598) (lf 13624369291) (lf 13624369291)) (node (lf 96218744414351) (lf 927851480038883400) (lf 96218744414351) (lf 96218744414351)) (node (lf 990904631520952460) (lf 101162049536008) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 136905775325369) (lf 8117414167024857743410) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 12013756563) (lf 119856431841296) (lf 12013756563) (lf 12013756563)) (node (lf 1515577) (lf 105015977410568) (lf 1515577) (lf 1515577)) (node (lf 64327672045589) (lf 7453313345080875483148) (lf 64327672045589) (lf 64327672045589)) (node (lf 8658034753) (lf 972880881390387260) (lf 8658034753) (lf 8658034753))) (node (node (lf 51129237069837) (lf 9150422815860589019164) (lf 51129237069837) (lf 51129237069837)) (node (lf 1135012671898730652) (lf 14966620196) (lf 1135012671898730652) (lf 1135012671898730652)) (node (lf 51132995575837) (lf 7231970434992514236436) (lf 51132995575837) (lf 51132995575837)) (lf 3522863))) (node (node (node (lf 1409359877) (lf 3473789) (lf 1409359877) (lf 1409359877)) (node (lf 10847144907794593103878) (lf 109963377180726) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 7047159881) (lf 1564788) (lf 7047159881) (lf 7047159881)) (node (lf 16175194287) (lf 120957285662756) (lf 16175194287) (lf 16175194287))) (node (node (lf 112709673787531) (lf 13691543628) (lf 112709673787531) (lf 112709673787531)) (node (lf 133602945163411) (lf 963882476215369804) (lf 133602945163411) (lf 133602945163411)) (node (lf 8781650092016033906830) (lf 945864778902454280) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 16980598971) (lf 11946229810) (lf 16980598971) (lf 16980598971))) (node (node (lf 85771907383428) (lf 5637505048) (lf 85771907383428) (lf 85771907383428)) (node (lf 136352328261814) (lf 860285394758287372) (lf 136352328261814) (lf 136352328261814)) (node (lf 9076798002144061571270) (lf 945832895347048460) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 3350935) (lf 8117540277710028996676) (lf 3350935) (lf 3350935))) (node (node (lf 121506840682645) (lf 900815587817930796) (lf 121506840682645) (lf 121506840682645)) (node (lf 11806492703664705568800) (lf 860290894866645042) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 778327) (lf 909808496374530068) (lf 778327) (lf 778327)) (lf 3473729))) (node (node (node (lf 1105927) (lf 1116982327450206224) (lf 1105927) (lf 1105927)) (node (lf 25841543503883) (lf 9150449853951027707962) (lf 25841543503883) (lf 25841543503883)) (node (lf 99739700883462732043010058) (lf 891794094777597960) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 16846315731) (lf 7748515307749944885286) (lf 16846315731) (lf 16846315731))) (node (node (lf 5301985295) (lf 864770297587499024) (lf 5301985295) (lf 5301985295)) (node (lf 7852154901) (lf 119860592590926) (lf 7852154901) (lf 7852154901)) (node (lf 63227757764691) (lf 950280) (lf 63227757764691) (lf 63227757764691)) (node (lf 141304224522429) (lf 107764488110136) (lf 141304224522429) (lf 141304224522429))) (node (node (lf 963870385950048390) (lf 12885426200) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 7010609527555859234970) (lf 1004400583371014164) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 12691900403601495457864) (lf 7453223277486374420500) (lf 12691900403601495457864) (lf 12691900403601495457864)) (node (lf 3490073) (lf 990900777458040902) (lf 3490073) (lf 3490073))) (node (node (lf 270351) (lf 963875879145439276) (lf 270351) (lf 270351)) (node (lf 1728707) (lf 1004423675531460664) (lf 1728707) (lf 1728707)) (node (lf 1892515) (lf 6936723459416915230756) (lf 1892515) (lf 1892515)) (lf 3244363))) (node (node (node (lf 9740205143286557491204) (lf 102265520603180) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 1351112876580225060) (lf 9298059838636526469184) (lf 1351112876580225060) (lf 1351112876580225060)) (node (lf 1679437) (lf 846770192460890120) (lf 1679437) (lf 1679437)) (node (lf 16712130743) (lf 846770195413827626) (lf 16712130743) (lf 16712130743))) (node (node (lf 2214731785) (lf 105562780467216) (lf 2214731785) (lf 2214731785)) (node (lf 65424633258023) (lf 131956025983066) (lf 65424633258023) (lf 65424633258023)) (node (lf 64327403610195) (lf 8117306059743079727116) (lf 64327403610195) (lf 64327403610195)) (node (lf 2105535) (lf 7748515319844572790844) (lf 2105535) (lf 2105535))) (node (node (lf 6107144219) (lf 14630469656) (lf 6107144219) (lf 6107144219)) (node (lf 4362575917) (lf 14966489108) (lf 4362575917) (lf 4362575917)) (node (lf 138003542139083) (lf 93468420816916) (lf 138003542139083) (lf 138003542139083)) (node (lf 3309861) (lf 14496366680) (lf 3309861) (lf 3309861))) (node (node (lf 1564823) (lf 688172) (lf 1564823) (lf 1564823)) (node (lf 1630279) (lf 107759119622212) (lf 1630279) (lf 1630279)) (node (lf 7449944167) (lf 801730901410463780) (lf 7449944167) (lf 7449944167)) (lf 3178841)))) (node (node (node (node (lf 1204357) (lf 3277173) (lf 1204357) (lf 1204357)) (node (lf 1351843) (lf 131953073193006) (lf 1351843) (lf 1351843)) (node (lf 5973286983) (lf 122609640308818) (lf 5973286983) (lf 5973286983)) (node (lf 16040943819) (lf 108862657576996) (lf 16040943819) (lf 16040943819))) (node (node (lf 24740957888523) (lf 1116994973108994106) (lf 24740957888523) (lf 24740957888523)) (node (lf 1581231) (lf 1080973869248577608) (lf 1581231) (lf 1581231)) (node (lf 120960037978252) (lf 891816085010481160) (lf 120960037978252) (lf 120960037978252)) (node (lf 136905708208312) (lf 7305793456577180106802) (lf 136905708208312) (lf 136905708208312))) (node (node (lf 1220629) (lf 138548129792016) (lf 1220629) (lf 1220629)) (node (lf 35737953558553) (lf 12818645000) (lf 35737953558553) (lf 35737953558553)) (node (lf 48934106587207) (lf 101164465455116) (lf 48934106587207) (lf 48934106587207)) (node (lf 17249050817) (lf 103361878491196) (lf 17249050817) (lf 17249050817))) (node (node (lf 85837127663781805736280084) (lf 9298023790048298139676) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 516155) (lf 1004413778718703654) (lf 516155) (lf 516155)) (node (lf 105181121517887267174711324) (lf 846758101591228436) (lf 105181121517887267174711324) (lf 105181121517887267174711324)) (lf 3408183))) (node (node (node (lf 2483134469) (lf 3408255) (lf 2483134469) (lf 2483134469)) (node (lf 15503581351) (lf 9150503894947532996662) (lf 15503581351) (lf 15503581351)) (node (lf 119310502125765) (lf 738667307118723080) (lf 119310502125765) (lf 119310502125765)) (node (lf 16040714415) (lf 11006804004) (lf 16040714415) (lf 16040714415))) (node (node (lf 112710479126669) (lf 14631067738) (lf 112710479126669) (lf 112710479126669)) (node (lf 1089971177395601554) (lf 1117004865827668044) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 7583948873) (lf 108859436351496) (lf 7583948873) (lf 7583948873)) (node (lf 16846250171) (lf 7453331383668640809016) (lf 16846250171) (lf 16846250171))) (node (node (lf 1677910023) (lf 900815587817930776) (lf 1677910023) (lf 1677910023)) (node (lf 94905178124558541550665754) (lf 1004410478438940684) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 9076798001593970114710) (lf 990868890815528972) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 3293449) (lf 990899677141106756) (lf 3293449) (lf 3293449))) (node (node (lf 103914386137229) (lf 12214255660) (lf 103914386137229) (lf 103914386137229)) (node (lf 17248559293) (lf 990896933328093234) (lf 17248559293) (lf 17248559293)) (node (lf 1827023) (lf 115458653700116) (lf 1827023) (lf 1827023)) (lf 3178821))) (node (node (node (lf 4764803079) (lf 10939105304) (lf 4764803079) (lf 4764803079)) (node (lf 102816082649227) (lf 918836584202731578) (lf 102816082649227) (lf 102816082649227)) (node (lf 120410416455883) (lf 9932275720) (lf 120410416455883) (lf 120410416455883)) (node (lf 68727597867093) (lf 909818391979180070) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 13892722831) (lf 7084252365015470014480) (lf 13892722831) (lf 13892722831)) (node (lf 3825508373) (lf 14362001492) (lf 3825508373) (lf 3825508373)) (node (lf 102158438020455122562727954) (lf 7748299120674179547148) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 1153060609606779068) (lf 111063023042616) (lf 1153060609606779068) (lf 1153060609606779068))) (node (node (lf 48932092846101) (lf 963880277192015896) (lf 48932092846101) (lf 48932092846101)) (node (lf 9224227823600260169882) (lf 1004410478975811604) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 136354006221000) (lf 738671709728833556) (lf 136354006221000) (lf 136354006221000)) (node (lf 3391773) (lf 120959835799626) (lf 3391773) (lf 3391773))) (node (node (lf 516111) (lf 1135012667535654956) (lf 516111) (lf 516111)) (node (lf 97926681079912863791333380) (lf 14966784056) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1990819) (lf 6936741473815424745508) (lf 1990819) (lf 1990819)) (lf 3244369))) (node (node (node (lf 1812045835) (lf 117658683621420) (lf 1812045835) (lf 1812045835)) (node (lf 25841409253391) (lf 9298077853035035983936) (lf 25841409253391) (lf 25841409253391)) (node (lf 51132458688581) (lf 828760191729549320) (lf 51132458688581) (lf 51132458688581)) (node (lf 16577781943) (lf 107763548586026) (lf 16577781943) (lf 16577781943))) (node (node (lf 87970662170764) (lf 9150485859658302554128) (lf 87970662170764) (lf 87970662170764)) (node (lf 101717107957911) (lf 138554572243056) (lf 101717107957911) (lf 101717107957911)) (node (lf 51132995624981) (lf 6936723446222775697420) (lf 51132995624981) (lf 51132995624981)) (node (lf 2056383) (lf 107764756545596) (lf 2056383) (lf 2056383))) (node (node (lf 85232590957988797898440714) (lf 1117024657037197336) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (node (lf 68723839311917) (lf 860290893927120932) (lf 68723839311917) (lf 68723839311917)) (node (lf 8191345281055680184474) (lf 7231925398996240449556) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 3309863) (lf 120954064535644) (lf 3309863) (lf 3309863))) (node (node (lf 8191210140627507527822) (lf 14630469676) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 118211393167559) (lf 122608700784708) (lf 118211393167559) (lf 118211393167559)) (node (lf 16040911047) (lf 7969822192339821985828) (lf 16040911047) (lf 16040911047)) (lf 3391835)))) (node (node (node (node (lf 1335431) (lf 3506553) (lf 1335431) (lf 1335431)) (node (lf 1351717) (lf 9298239972726016966702) (lf 1351717) (lf 1351717)) (node (lf 48933166964745) (lf 14764728412) (lf 48933166964745) (lf 48933166964745)) (node (lf 15772246187) (lf 7969939285930133831716) (lf 15772246187) (lf 15772246187))) (node (node (lf 42334217805837) (lf 1080969474624847936) (lf 42334217805837) (lf 42334217805837)) (node (lf 1974465) (lf 9150548940839411433544) (lf 1974465) (lf 1974465)) (node (lf 100949364644899552838074382) (lf 103361878130696) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 8389615707) (lf 891810589734125618) (lf 8389615707) (lf 8389615707))) (node (node (lf 46731190542357) (lf 918820090991050776) (lf 46731190542357) (lf 46731190542357)) (node (lf 8120705081) (lf 1826824) (lf 8120705081) (lf 8120705081)) (node (lf 119311441748167) (lf 7748515293456293724172) (lf 119311441748167) (lf 119311441748167)) (node (lf 1157563659344281792) (lf 891820486144081988) (lf 1157563659344281792) (lf 1157563659344281792))) (node (node (lf 86322065875085) (lf 113260167282716) (lf 86322065875085) (lf 86322065875085)) (node (lf 1564859) (lf 11140849702) (lf 1564859) (lf 1564859)) (node (lf 139103053652125) (lf 8117450179329202356244) (lf 139103053652125) (lf 139103053652125)) (lf 3359035))) (node (node (node (lf 4630814725) (lf 3539327) (lf 4630814725) (lf 4630814725)) (node (lf 8486322024707295297670) (lf 1116992771199762486) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 14497161414) (lf 990868890009567240) (lf 14497161414) (lf 14497161414)) (node (lf 1657395039200723048) (lf 7231925408891845099558) (lf 1657395039200723048) (lf 1657395039200723048))) (node (node (lf 918820095555379338) (lf 16107462768) (lf 918820095555379338) (lf 918820095555379338)) (node (lf 3825623077) (lf 119860458373196) (lf 3825623077) (lf 3825623077)) (node (lf 5167980561) (lf 115456506216456) (lf 5167980561) (lf 5167980561)) (node (lf 68727329235005) (lf 846777891995222072) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 5838659603) (lf 918834384642424856) (lf 5838659603) (lf 5838659603)) (node (lf 103916399648923) (lf 105012756545548) (lf 103916399648923) (lf 103916399648923)) (node (lf 48934106603545) (lf 9396191244) (lf 48934106603545) (lf 48934106603545)) (node (lf 3244301) (lf 107759925002308) (lf 3244301) (lf 3244301))) (node (node (lf 6936696433977169445004) (lf 918836583665713196) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 9445602264933595545760) (lf 11946156082) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 876579) (lf 972858891157831700) (lf 876579) (lf 876579)) (lf 3342661))) (node (node (node (lf 11208417415) (lf 138549404860440) (lf 11208417415) (lf 11208417415)) (node (lf 1053937981793255562) (lf 113262180548666) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 120410282221707) (lf 882795691481792520) (lf 120410282221707) (lf 120410282221707)) (node (lf 8389566549) (lf 990883185271996454) (lf 8389566549) (lf 8389566549))) (node (node (lf 13892706439) (lf 900799095143497744) (lf 13892706439) (lf 13892706439)) (node (lf 7852236837) (lf 16107044948) (lf 7852236837) (lf 7852236837)) (node (lf 133605092909203) (lf 6125057699778824273932) (lf 133605092909203) (lf 133605092909203)) (node (lf 1007735) (lf 945857084602859576) (lf 1007735) (lf 1007735))) (node (node (lf 84628054252200188107210772) (lf 963882476215304216) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 35738222026781) (lf 945860935041040404) (lf 35738222026781) (lf 35738222026781)) (node (lf 51133398278219) (lf 6567788569145960087572) (lf 51133398278219) (lf 51133398278219)) (node (lf 3522845) (lf 118761349382226) (lf 3522845) (lf 3522845))) (node (node (lf 1319055) (lf 1135017065582231596) (lf 1319055) (lf 1319055)) (node (lf 112713432342661) (lf 1004418178241675324) (lf 112713432342661) (lf 112713432342661)) (node (lf 7047258181) (lf 6936777502612443775012) (lf 7047258181) (lf 7047258181)) (lf 3227987))) (node (node (node (lf 5033517067) (lf 1597484) (lf 5033517067) (lf 5033517067)) (node (lf 11142328850567594852366) (lf 117660629778496) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 5167947789) (lf 972875381952888840) (lf 5167947789) (lf 5167947789)) (node (lf 66528440295513) (lf 120957688315946) (lf 66528440295513) (lf 66528440295513))) (node (node (lf 5570256915) (lf 8043699229632225706000) (lf 5570256915) (lf 5570256915)) (node (lf 100617327796375) (lf 122609640030271) (lf 100617327796375) (lf 100617327796375)) (node (lf 51133264076869) (lf 6789203536828359393292) (lf 51133264076869) (lf 51133264076869)) (node (lf 1958111) (lf 8117477222917199183932) (lf 1958111) (lf 1958111))) (node (node (lf 14698127515) (lf 10469343260) (lf 14698127515) (lf 14698127515)) (node (lf 8389107741) (lf 909832139095752740) (lf 8389107741) (lf 8389107741)) (node (lf 1810525) (lf 97866467393556) (lf 1810525) (lf 1810525)) (lf 3391789)) (node (node (lf 2214797329) (lf 1135043453861691436) (lf 2214797329) (lf 2214797329)) (node (lf 118210990497927) (lf 13288333382) (lf 118210990497927) (lf 118210990497927)) (node (lf 15503777959) (lf 7231970443788607258660) (lf 15503777959) (lf 15503777959)) (lf 3162467))))) (node (node (node (node (node (lf 90117) (lf 3260777) (lf 90117) (lf 90117)) (node (lf 12953329809) (lf 105564793733166) (lf 12953329809) (lf 12953329809)) (node (lf 8486430125394151096454) (lf 13556768842) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 13282196222757368004680) (lf 7748515306650433257508) (lf 13282196222757368004680) (lf 13282196222757368004680))) (node (node (lf 11476787339) (lf 11678277678) (lf 11476787339) (lf 11476787339)) (node (lf 11745419407) (lf 918844280784126024) (lf 11745419407) (lf 11745419407)) (node (lf 121509793849485) (lf 882806686598234120) (lf 121509793849485) (lf 121509793849485)) (node (lf 66527500640313) (lf 101167015591986) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 14161191059) (lf 113259361976336) (lf 14161191059) (lf 14161191059)) (node (lf 9076653869361651925142) (lf 122606686879752) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 64327403610133) (lf 6936804511016068513804) (lf 64327403610133) (lf 64327403610133)) (node (lf 8658067569) (lf 8117540273311982485564) (lf 8658067569) (lf 8658067569))) (node (node (lf 14698373275) (lf 100066027552796) (lf 14698373275) (lf 14698373275)) (node (lf 139101174472861) (lf 105014367158308) (lf 139101174472861) (lf 139101174472861)) (node (lf 51133398229021) (lf 8117396136133673811988) (lf 51133398229021) (lf 51133398229021)) (lf 3408175))) (node (node (node (lf 7158066364012550996100) (lf 3391869) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 1368103) (lf 9150449851752004452406) (lf 1368103) (lf 1368103)) (node (lf 57730333745221) (lf 852063) (lf 57730333745221) (lf 57730333745221)) (node (lf 16175194347) (lf 972867686445547556) (lf 16175194347) (lf 16175194347))) (node (node (lf 81000834017453136196747268) (lf 13422362691) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (node (lf 32439284424723) (lf 9150666034429723279432) (lf 32439284424723) (lf 32439284424723)) (node (lf 999912930287337614) (lf 107759119400968) (lf 999912930287337614) (lf 999912930287337614)) (node (lf 16980599027) (lf 972875383832248370) (lf 16980599027) (lf 16980599027))) (node (node (lf 85771907383428) (lf 109955994976280) (lf 85771907383428) (lf 85771907383428)) (node (lf 136902151184567) (lf 860277698176778252) (lf 136902151184567) (lf 136902151184567)) (node (lf 135804116164807) (lf 891789699818504204) (lf 135804116164807) (lf 135804116164807)) (node (lf 3285391) (lf 945863680867319876) (lf 3285391) (lf 3285391))) (node (node (lf 121508719730843) (lf 131951865233436) (lf 121508719730843) (lf 121508719730843)) (node (lf 11806492703664705601592) (lf 11409285162) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 138553297830044) (lf 108861583835156) (lf 138553297830044) (lf 138553297830044)) (lf 3375425))) (node (node (node (lf 13221666949) (lf 927820693310300176) (lf 13221666949) (lf 13221666949)) (node (lf 12349391012) (lf 7527136375461634375738) (lf 12349391012) (lf 12349391012)) (node (lf 50033081278475) (lf 828743699054886920) (lf 50033081278475) (lf 50033081278475)) (node (lf 7718199347) (lf 7231970444888118886438) (lf 7718199347) (lf 7718199347))) (node (node (lf 5301739535) (lf 1135043456478969976) (lf 5301739535) (lf 5301739535)) (node (lf 7852236851) (lf 963883575726997582) (lf 7852236851) (lf 7852236851)) (node (lf 1513271052548505616) (lf 120954064437256) (lf 1513271052548505616) (lf 1513271052548505616)) (node (lf 14020088513050675216444) (lf 7969876246530466807864) (lf 14020088513050675216444) (lf 14020088513050675216444))) (node (node (lf 12282159239) (lf 900825483422728216) (lf 12282159239) (lf 12282159239)) (node (lf 102816351084699) (lf 1004392886789505044) (lf 102816351084699) (lf 102816351084699)) (node (lf 48933972287513) (lf 6936714443421567451156) (lf 48933972287513) (lf 48933972287513)) (node (lf 3178773) (lf 972886378143219782) (lf 3178773) (lf 3178773))) (node (node (lf 8117414157133615890572) (lf 900825483422728236) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 1614019) (lf 945860937456959544) (lf 1614019) (lf 1614019)) (node (lf 1876131) (lf 81371645935636) (lf 1876131) (lf 1876131)) (lf 3342663))) (node (node (node (lf 13745036271621) (lf 1116982328255512604) (lf 13745036271621) (lf 13745036271621)) (node (lf 33538124898317) (lf 7527172407557188288576) (lf 33538124898317) (lf 33538124898317)) (node (lf 8634004080183119200394) (lf 11006148616) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 16712130803) (lf 801734199945347114) (lf 16712130803) (lf 16712130803))) (node (node (lf 1140973577) (lf 100065222246416) (lf 1140973577) (lf 1140973577)) (node (lf 1499191) (lf 131955757547606) (lf 1499191) (lf 1499191)) (node (lf 8929206034056095482002) (lf 7453223273088327909388) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 2105591) (lf 12348883000) (lf 2105591) (lf 2105591))) (node (node (lf 1946378259) (lf 136347495596056) (lf 1946378259) (lf 1946378259)) (node (lf 33539064438813) (lf 105013293416468) (lf 33539064438813) (lf 33539064438813)) (node (lf 104576584825608357357961242) (lf 747678909788897300) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 3490079) (lf 115456506396754) (lf 3490079) (lf 3490079))) (node (node (lf 1564827) (lf 1135019264605519916) (lf 1564827) (lf 1564827)) (node (lf 8412634141899923931268) (lf 122608163913788) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 15369543845) (lf 8117369123332002562084) (lf 15369543845) (lf 15369543845)) (lf 3424599)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3441009) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 319523) (lf 113261375242286) (lf 319523) (lf 319523)) (node (lf 4899528773) (lf 1004421478253002834) (lf 4899528773) (lf 4899528773)) (node (lf 7449960523) (lf 882795694703280164) (lf 7449960523) (lf 7449960523))) (node (node (lf 13624500363) (lf 1135007172595253302) (lf 13624500363) (lf 13624500363)) (node (lf 131403384971431) (lf 113263120072776) (lf 131403384971431) (lf 131403384971431)) (node (lf 112713499443340) (lf 12348489736) (lf 112713499443340) (lf 112713499443340)) (node (lf 141303956054201) (lf 846774593460338738) (lf 141303956054201) (lf 141303956054201))) (node (node (lf 14161240211) (lf 9150566924451595370512) (lf 14161240211) (lf 14161240211)) (node (lf 4362543159) (lf 107758515421192) (lf 4362543159) (lf 4362543159)) (node (lf 64327135043605) (lf 7969822179145682452492) (lf 64327135043605) (lf 64327135043605)) (node (lf 8657969217) (lf 120958896275516) (lf 8657969217) (lf 8657969217))) (node (node (lf 51129505521677) (lf 7379562406379015110684) (lf 51129505521677) (lf 51129505521677)) (node (lf 138551150198940) (lf 105014367256612) (lf 138551150198940) (lf 138551150198940)) (node (lf 68725718556701) (lf 7969840197942238478356) (lf 68725718556701) (lf 68725718556701)) (lf 3391797))) (node (node (node (lf 2483101701) (lf 3539325) (lf 2483101701) (lf 2483101701)) (node (lf 10847144912192639614982) (lf 9150485880549023481910) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 5973286921) (lf 950367) (lf 5973286921) (lf 5973286921)) (node (lf 16040943823) (lf 990882085760368676) (lf 16040943823) (lf 16040943823))) (node (node (lf 112710479093899) (lf 1080976071694614604) (lf 112710479093899) (lf 112710479093899)) (node (lf 133603213598867) (lf 981896874993287244) (lf 133603213598867) (lf 133603213598867)) (node (lf 5302231113) (lf 972886377069330440) (lf 5302231113) (lf 5302231113)) (node (lf 16846315739) (lf 97864320352306) (lf 16846315739) (lf 16846315739))) (node (node (lf 10470203524) (lf 117653515894808) (lf 10470203524) (lf 10470203524)) (node (lf 1531963) (lf 1004400582834143244) (lf 1531963) (lf 1531963)) (node (lf 8191327264458147414166) (lf 972854492306014220) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 3178761) (lf 972885278631592004) (lf 3178761) (lf 3178761))) (node (node (lf 103914654638221) (lf 918829986595848236) (lf 103914654638221) (lf 103914654638221)) (node (lf 12953559225) (lf 1004406082942500914) (lf 12953559225) (lf 12953559225)) (node (lf 778319) (lf 7969939277134040809492) (lf 778319) (lf 778319)) (lf 3506497))) (node (node (node (lf 1006706695) (lf 1116999919636250640) (lf 1006706695) (lf 1006706695)) (node (lf 58827026571307) (lf 900822185693216826) (lf 58827026571307) (lf 58827026571307)) (node (lf 99740291179273090748661770) (lf 945837291111350280) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 16846315699) (lf 7969876236634862157862) (lf 16846315699) (lf 16846315699))) (node (node (lf 9731956875) (lf 79170474541072) (lf 9731956875) (lf 9731956875)) (node (lf 4094107685) (lf 131955220676686) (lf 4094107685) (lf 4094107685)) (node (lf 47834460741651) (lf 6051198665889813790732) (lf 47834460741651) (lf 47834460741651)) (node (lf 140754468946140) (lf 882806689819557944) (lf 140754468946140) (lf 140754468946140))) (node (node (lf 13745439023113) (lf 1116998268757737496) (lf 13745439023113) (lf 13745439023113)) (node (lf 9224227824150620029098) (lf 860288693830090772) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 136903762043081) (lf 7748371182666264117268) (lf 136903762043081) (lf 136903762043081)) (node (lf 3522841) (lf 13288407110) (lf 3522841) (lf 3522841))) (node (node (lf 221207) (lf 981890277923356716) (lf 221207) (lf 221207)) (node (lf 1613893) (lf 105015709335608) (lf 1613893) (lf 1613893)) (node (lf 1990891) (lf 91270471270436) (lf 1990891) (lf 1990891)) (lf 3490127))) (node (node (node (lf 9740205143287027277830) (lf 105564055535660) (lf 9740205143287027277830) (lf 9740205143287027277830)) (node (lf 1351112876580225036) (lf 918839882737614912) (lf 1351112876580225036) (lf 1351112876580225036)) (node (lf 5167996997) (lf 882798990016725000) (lf 5167996997) (lf 5167996997)) (node (lf 16577880279) (lf 103365502009386) (lf 16577880279) (lf 16577880279))) (node (node (lf 10035172900632860393480) (lf 9150449830861283524624) (lf 10035172900632860393480) (lf 10035172900632860393480)) (node (lf 93696104730989123407855638) (lf 136354072559706) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 48933972369429) (lf 738667311682322444) (lf 48933972369429) (lf 48933972369429)) (node (lf 2056439) (lf 7969876248729490063420) (lf 2056439) (lf 2056439))) (node (node (lf 3959644179) (lf 16107044888) (lf 3959644179) (lf 3959644179)) (node (lf 4362575901) (lf 105013293514772) (lf 4362575901) (lf 4362575901)) (node (lf 121510733373595) (lf 765693308298412052) (lf 121510733373595) (lf 121510733373595)) (node (lf 3326245) (lf 118755041280088) (lf 3326245) (lf 3326245))) (node (node (lf 1826967) (lf 136347495596076) (lf 1826967) (lf 1826967)) (node (lf 98531217821735768226848834) (lf 13154902084) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 7047274567) (lf 6936804524210208047140) (lf 7047274567) (lf 7047274567)) (lf 3211609)))) (node (node (node (node (lf 1335429) (lf 3252619) (lf 1335429) (lf 1335429)) (node (lf 1368227) (lf 136351119769646) (lf 1368227) (lf 1368227)) (node (lf 7047028807) (lf 1004423677678944344) (lf 7047028807) (lf 7047028807)) (node (lf 16040943787) (lf 891802893958037540) (lf 16040943787) (lf 16040943787))) (node (node (lf 24740957921293) (lf 1135009371618508858) (lf 24740957921293) (lf 24740957921293)) (node (lf 1433745) (lf 1117002666804412488) (lf 1433745) (lf 1433745)) (node (lf 1695823) (lf 972880879511109640) (lf 1695823) (lf 1695823)) (node (lf 1153058410315055288) (lf 882803390479368242) (lf 1153058410315055288) (lf 1153058410315055288))) (node (node (lf 1677893651) (lf 85764859985944) (lf 1677893651) (lf 1677893651)) (node (lf 66524816023607) (lf 6980100104) (lf 66524816023607) (lf 66524816023607)) (node (lf 65426781003847) (lf 828739305035202572) (lf 65426781003847) (lf 65426781003847)) (node (lf 17249018097) (lf 12617416764) (lf 17249018097) (lf 17249018097))) (node (node (lf 85837127663781805736280076) (lf 109961632350236) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 516151) (lf 1004418176765280294) (lf 516151) (lf 516151)) (node (lf 139103053766861) (lf 7305793440084505690132) (lf 139103053766861) (lf 139103053766861)) (lf 3424567))) (node (node (node (lf 4630618117) (lf 3441023) (lf 4630618117) (lf 4630618117)) (node (lf 12282290311) (lf 113261912113206) (lf 12282290311) (lf 12282290311)) (node (lf 118760746303684) (lf 828739301008310280) (lf 118760746303684) (lf 118760746303684)) (node (lf 8855513644349823500462) (lf 6936741474914936373286) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 112710479093893) (lf 1080983768276009050) (lf 112710479093893) (lf 112710479093893)) (node (lf 1089973376418857106) (lf 1135019264605585484) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 5302198289) (lf 13556596744) (lf 5302198289) (lf 5302198289)) (node (lf 16846119099) (lf 7748479288848530505784) (lf 16846119099) (lf 16846119099))) (node (node (lf 3691192343) (lf 11677319192) (lf 3691192343) (lf 3691192343)) (node (lf 94905178124558541550600218) (lf 1004411577950584844) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 1777753) (lf 120955675049996) (lf 1777753) (lf 1777753)) (node (lf 3326217) (lf 120959433146436) (lf 3326217) (lf 3326217))) (node (node (lf 121506572181645) (lf 1116992771199516716) (lf 121506572181645) (lf 121506572181645)) (node (lf 12953526433) (lf 1004423675128807474) (lf 12953526433) (lf 12953526433)) (node (lf 843877) (lf 945837293393559572) (lf 843877) (lf 843877)) (lf 3195205))) (node (node (node (lf 4765048839) (lf 13086588952) (lf 4765048839) (lf 4765048839)) (node (lf 129205167022219) (lf 7896125300132025040954) (lf 129205167022219) (lf 129205167022219)) (node (lf 129206509478091) (lf 81371645247496) (lf 129206509478091) (lf 129206509478091)) (node (lf 8389599349) (lf 945847188998209574) (lf 8389599349) (lf 8389599349))) (node (node (lf 11745222795) (lf 702640712344371216) (lf 11745222795) (lf 11745222795)) (node (lf 7852204069) (lf 1117010363385823316) (lf 7852204069) (lf 7852204069)) (node (lf 102158438020456222074355730) (lf 666609717644263436) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 139104999932092) (lf 7969939296925250109496) (lf 139104999932092) (lf 139104999932092))) (node (node (lf 48930482233353) (lf 13422362648) (lf 48930482233353) (lf 48930482233353)) (node (lf 1548349) (lf 1004411578487455764) (lf 1548349) (lf 1548349)) (node (lf 136354006221000) (lf 90169885884436) (lf 136354006221000) (lf 136354006221000)) (node (lf 3440925) (lf 13556842570) (lf 3440925) (lf 3440925))) (node (node (lf 86441664369572614215221262) (lf 109956800512044) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 97926681115941660810297348) (lf 105015709433912) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 8929278100447367282850) (lf 93469494558756) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3293521))) (node (node (node (lf 2885787659) (lf 119857706909740) (lf 2885787659) (lf 2885787659)) (node (lf 61026049810471) (lf 113262583201856) (lf 61026049810471) (lf 61026049810471)) (node (lf 42336231399437) (lf 846774590507466760) (lf 42336231399437) (lf 42336231399437)) (node (lf 16577650871) (lf 108863060230186) (lf 16577650871) (lf 16577650871))) (node (node (lf 1204243) (lf 7600977371862391160848) (lf 1204243) (lf 1204243)) (node (lf 135802102669491) (lf 138555109113976) (lf 135802102669491) (lf 135802102669491)) (node (lf 64327135158341) (lf 7305658327697637818380) (lf 64327135158341) (lf 64327135158341)) (node (lf 2023663) (lf 882808888842813500) (lf 2023663) (lf 2023663))) (node (node (lf 10537361555) (lf 900805692213264412) (lf 10537361555) (lf 10537361555)) (node (lf 68723839311901) (lf 1004406082002976804) (lf 68723839311901) (lf 68723839311901)) (node (lf 9224371956933029675162) (lf 7305712375291212873748) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 3326247) (lf 14764900444) (lf 3326247) (lf 3326247))) (node (node (lf 2214830105) (lf 16107044908) (lf 2214830105) (lf 2214830105)) (node (lf 127007486189767) (lf 945864786217418822) (lf 127007486189767) (lf 127007486189767)) (node (lf 16040911015) (lf 8117396144929766834212) (lf 16040911015) (lf 16040911015)) (lf 3244381)))) (node (node (node (node (lf 1204363) (lf 3539321) (lf 1204363) (lf 1204363)) (node (lf 3020201989) (lf 102266795671606) (lf 3020201989) (lf 3020201989)) (node (lf 57729259986953) (lf 14967079004) (lf 57729259986953) (lf 57729259986953)) (node (lf 1126030764498567338) (lf 8117513238520078680100) (lf 1126030764498567338) (lf 1126030764498567338))) (node (node (lf 80999653353768227677749252) (lf 1135012670153392192) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 1974417) (lf 119860189937736) (lf 1974417) (lf 1974417)) (node (lf 131405532717255) (lf 891820483057057800) (lf 131405532717255) (lf 131405532717255)) (node (lf 8389615675) (lf 891810590539431986) (lf 8389615675) (lf 8389615675))) (node (node (lf 5704458261) (lf 10469212184) (lf 5704458261) (lf 5704458261)) (node (lf 8120639513) (lf 12818743304) (lf 8120639513) (lf 8120639513)) (node (lf 135804250415315) (lf 107761535320076) (lf 135804250415315) (lf 135804250415315)) (node (lf 3162371) (lf 8117477227315245695044) (lf 3162371) (lf 3162371))) (node (node (lf 103914386186389) (lf 10469670940) (lf 103914386186389) (lf 103914386186389)) (node (lf 1564855) (lf 14966636582) (lf 1564855) (lf 1564855)) (node (lf 138553297944780) (lf 882786897804951572) (lf 138553297944780) (lf 138553297944780)) (lf 3391803))) (node (node (node (lf 10000375941) (lf 10939293740) (lf 10000375941) (lf 10000375941)) (node (lf 1368229) (lf 117659958689846) (lf 1368229) (lf 1368229)) (node (lf 14497161412) (lf 9395339272) (lf 14497161412) (lf 14497161412)) (node (lf 17181843694) (lf 97867675353126) (lf 17181843694) (lf 17181843694))) (node (node (lf 918820095354028164) (lf 16107044931) (lf 918820095354028164) (lf 918820095354028164)) (node (lf 3825623061) (lf 131955086458956) (lf 3825623061) (lf 3825623061)) (node (lf 7583932433) (lf 118754235842568) (lf 7583932433) (lf 7583932433)) (node (lf 14020102025499227619420) (lf 103366441533496) (lf 14020102025499227619420) (lf 14020102025499227619420))) (node (node (lf 5838659591) (lf 12214255640) (lf 5838659591) (lf 5838659591)) (node (lf 138001394393267) (lf 12818939916) (lf 138001394393267) (lf 138001394393267)) (node (lf 66526426882121) (lf 6125057704176870785044) (lf 66526426882121) (lf 66526426882121)) (node (lf 3293453) (lf 13154287684) (lf 3293453) (lf 3293453))) (node (node (lf 8117288054694580748428) (lf 102260219002924) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 565315) (lf 14966734898) (lf 565315) (lf 565315)) (node (lf 106994141370981130044981282) (lf 990873288862040084) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3162439))) (node (node (node (lf 13355901063) (lf 89620667007004) (lf 13355901063) (lf 13355901063)) (node (lf 1053944578863022218) (lf 12482936890) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 129207314800843) (lf 891802890870751240) (lf 129207314800843) (lf 129207314800843)) (node (lf 112434676557187077582389332) (lf 11140923430) (lf 112434676557187077582389332) (lf 112434676557187077582389332))) (node (node (lf 13892968591) (lf 918813493921415184) (lf 13892968591) (lf 13892968591)) (node (lf 7852236821) (lf 16643981396) (lf 7852236821) (lf 7852236821)) (node (lf 1089990970954113218) (lf 6567779557548658819084) (lf 1089990970954113218) (lf 1089990970954113218)) (node (lf 1007727) (lf 118759604551736) (lf 1007727) (lf 1007727))) (node (node (lf 84628054252196339615170568) (lf 13690830872) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (node (lf 68723839311931) (lf 1004418175557320724) (lf 68723839311931) (lf 68723839311931)) (node (lf 51133398278171) (lf 6936723450620822208532) (lf 51133398278171) (lf 51133398278171)) (node (lf 3359007) (lf 972892976018292818) (lf 3359007) (lf 3359007))) (node (node (lf 1564833) (lf 112155823800364) (lf 1564833) (lf 1564833)) (node (lf 125907571875973) (lf 12819333180) (lf 125907571875973) (lf 125907571875973)) (node (lf 7047258149) (lf 7231925407792333471780) (lf 7047258149) (lf 7047258149)) (lf 3277139))) (node (node (node (lf 9597722763) (lf 131952334995500) (lf 9597722763) (lf 9597722763)) (node (lf 11142328850567594819598) (lf 119859653066816) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 6241755149) (lf 97863514603528) (lf 6241755149) (lf 6241755149)) (node (lf 70926621122665) (lf 11409358890) (lf 70926621122665) (lf 70926621122665))) (node (node (lf 5570453523) (lf 112159850332176) (lf 5570453523) (lf 5570453523)) (node (lf 135801968418983) (lf 105013292728328) (lf 135801968418983) (lf 135801968418983)) (node (lf 64327672078421) (lf 6936777489418304241676) (lf 64327672078421) (lf 64327672078421)) (node (lf 1958079) (lf 111063291478076) (lf 1958079) (lf 1958079))) (node (node (lf 12550627475) (lf 1116978477548273692) (lf 12550627475) (lf 12550627475)) (node (lf 68723570745373) (lf 1004413778584485924) (lf 68723570745373) (lf 68723570745373)) (node (lf 51133398294605) (lf 801722105317441556) (lf 51133398294605) (lf 51133398294605)) (lf 3440941)) (node (node (lf 4362346521) (lf 100067235512366) (lf 4362346521) (lf 4362346521)) (node (lf 127008023109831) (lf 14966898758) (lf 127008023109831) (lf 127008023109831)) (node (lf 1108016365720617126) (lf 7969840206738331500580) (lf 1108016365720617126) (lf 1108016365720617126)) (lf 3195235))))) (node (node (node (node (node (lf 286725) (lf 3309929) (lf 286725) (lf 286725)) (node (lf 105563922071696) (lf 109962840309806) (lf 105563922071696) (lf 105563922071696)) (node (lf 8486466154191170060422) (lf 14966931530) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 13282196226605860044872) (lf 7969876235535350530084) (lf 13282196226605860044872) (lf 13282196226605860044872))) (node (node (lf 13624270987) (lf 837769597188259894) (lf 13624270987) (lf 13624270987)) (node (lf 16040452263) (lf 112163608428616) (lf 16040452263) (lf 16040452263)) (node (lf 121509793800333) (lf 891813885987192840) (lf 121509793800333) (lf 121509793800333)) (node (lf 113643749955258445950943288) (lf 828760195756130354) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 12013723795) (lf 9664364560) (lf 12013723795) (lf 12013723795)) (node (lf 9076653869361651826838) (lf 105015306240008) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 64327672045637) (lf 7231952416195958210572) (lf 64327672045637) (lf 64327672045637)) (node (lf 8658067521) (lf 972880880585080892) (lf 8658067521) (lf 8658067521))) (node (node (lf 8043618171440365453450) (lf 7379535384781250838556) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 105565801365660) (lf 12819136548) (lf 105565801365660) (lf 105565801365660)) (node (lf 68725718605853) (lf 101165002326036) (lf 68725718605853) (lf 68725718605853)) (lf 3440943))) (node (node (node (lf 1089541) (lf 3416479) (lf 1089541) (lf 1089541)) (node (lf 30239724199943) (lf 7527172402059630149686) (lf 30239724199943) (lf 30239724199943)) (node (lf 48933166948361) (lf 1826920) (lf 48933166948361) (lf 48933166948361)) (node (lf 16175194343) (lf 118758262374436) (lf 16175194343) (lf 16175194343))) (node (node (lf 81000834017453136398098436) (lf 13423370312) (lf 81000834017453136398098436) (lf 81000834017453136398098436)) (node (lf 102816619585683) (lf 9298276015816687157320) (lf 102816619585683) (lf 102816619585683)) (node (lf 1071978770998050958) (lf 13153894408) (lf 1071978770998050958) (lf 1071978770998050958)) (node (lf 16980599019) (lf 120958225186866) (lf 16980599019) (lf 16980599019))) (node (node (lf 10470203538) (lf 112155286667288) (lf 10470203538) (lf 10470203538)) (node (lf 16711622839) (lf 1004392886252634124) (lf 16711622839) (lf 16711622839)) (node (lf 118211661586583) (lf 111060070252556) (lf 118211661586583) (lf 118211661586583)) (node (lf 3293443) (lf 115461874925636) (lf 3293443) (lf 3293443))) (node (node (lf 88521223348365) (lf 136349911810076) (lf 88521223348365) (lf 88521223348365)) (node (lf 96718788228421268288241696) (lf 14966669354) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 1826911) (lf 891794097865015316) (lf 1826911) (lf 1826911)) (lf 3408193))) (node (node (node (lf 13221798021) (lf 9663963152) (lf 13221798021) (lf 13221798021)) (node (lf 1400875) (lf 864793388674187322) (lf 1400875) (lf 1400875)) (node (lf 58829174300683) (lf 846758097832804360) (lf 58829174300683) (lf 58829174300683)) (node (lf 16577880275) (lf 103365233573926) (lf 16577880275) (lf 16577880275))) (node (node (lf 3154239499) (lf 702640708586242064) (lf 3154239499) (lf 3154239499)) (node (lf 3422855189) (lf 13825114190) (lf 3422855189) (lf 3422855189)) (node (lf 1728595) (lf 851976) (lf 1728595) (lf 1728595)) (node (lf 14020102025498824769596) (lf 8117450199120411656248) (lf 14020102025498824769596) (lf 14020102025498824769596))) (node (node (lf 14429642887) (lf 918839882200645656) (lf 14429642887) (lf 14429642887)) (node (lf 138001260109995) (lf 1004393986301149204) (lf 138001260109995) (lf 138001260109995)) (node (lf 66526426865689) (lf 7231862348601457147924) (lf 66526426865689) (lf 66526426865689)) (node (lf 3424537) (lf 972886378948526150) (lf 3424537) (lf 3424537))) (node (node (lf 270363) (lf 918839882200645676) (lf 270363) (lf 270363)) (node (lf 1630403) (lf 1004418177973239864) (lf 1630403) (lf 1630403)) (node (lf 1925351) (lf 9933062164) (lf 1925351) (lf 1925351)) (lf 3162443))) (node (node (node (lf 9739988966106397196292) (lf 1134996726765027356) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 33538124849165) (lf 109964048269376) (lf 33538124849165) (lf 33538124849165)) (node (lf 8634058123378647646346) (lf 90167738400776) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 16712130791) (lf 6936804527508742930474) (lf 16712130791) (lf 16712130791))) (node (node (lf 18143082815497) (lf 102264245534736) (lf 18143082815497) (lf 18143082815497)) (node (lf 31339772796967) (lf 136353804124246) (lf 31339772796967) (lf 31339772796967)) (node (lf 51133264076883) (lf 7748371178268217606156) (lf 51133264076883) (lf 51133264076883)) (node (lf 2105583) (lf 12348981304) (lf 2105583) (lf 2105583))) (node (node (lf 1946378251) (lf 138546787287064) (lf 1946378251) (lf 1946378251)) (node (lf 68723570860077) (lf 12819005460) (lf 68723570860077) (lf 68723570860077)) (node (lf 121510733439179) (lf 6567806583544469602324) (lf 121510733439179) (lf 121510733439179)) (node (lf 3178789) (lf 14093811794) (lf 3178789) (lf 3178789))) (node (node (lf 1826971) (lf 13825065004) (lf 1826971) (lf 1826971)) (node (lf 1026930679425286276) (lf 1004421477313478724) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 15369535652) (lf 801730900605157412) (lf 15369535652) (lf 15369535652)) (lf 3473751)))) (node (node (node (node (lf 1106053) (lf 3457393) (lf 1106053) (lf 1106053)) (node (lf 352291) (lf 11677630510) (lf 352291) (lf 352291)) (node (lf 57729259987013) (lf 14093639762) (lf 57729259987013) (lf 57729259987013)) (node (lf 8255266891) (lf 7969885242734605287460) (lf 8255266891) (lf 8255266891))) (node (node (lf 7453250302387237781643) (lf 864793393975787578) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 131403384971407) (lf 963880277192114248) (lf 131403384971407) (lf 131403384971407)) (node (lf 120960038027404) (lf 101162854842376) (lf 120960038027404) (lf 120960038027404)) (node (lf 140754200477912) (lf 103366038880306) (lf 140754200477912) (lf 140754200477912))) (node (node (lf 14161436819) (lf 131951059927056) (lf 14161436819) (lf 14161436819)) (node (lf 3825655833) (lf 108864469516296) (lf 3825655833) (lf 3825655833)) (node (lf 102762974726248130400632900) (lf 8117396131735627300876) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 17249050873) (lf 990895279899902012) (lf 17249050873) (lf 17249050873))) (node (node (lf 51129237020685) (lf 105563585773596) (lf 51129237020685) (lf 51129237020685)) (node (lf 138551351550108) (lf 122606553301028) (lf 138551351550108) (lf 138551351550108)) (node (lf 68725718491165) (lf 8117414150532183326740) (lf 68725718491165) (lf 68725718491165)) (lf 3424565))) (node (node (node (lf 4630585349) (lf 3359103) (lf 4630585349) (lf 4630585349)) (node (lf 12282355879) (lf 7896125297933001785398) (lf 12282355879) (lf 12282355879)) (node (lf 7047028745) (lf 1826932) (lf 7047028745) (lf 7047028745)) (node (lf 16040911055) (lf 11006705700) (lf 16040911055) (lf 16040911055))) (node (node (lf 86321394720901) (lf 13825761358) (lf 86321394720901) (lf 86321394720901)) (node (lf 837769598262853778) (lf 13690896460) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 7583948877) (lf 108858631045128) (lf 7583948877) (lf 7583948877)) (node (lf 16846315707) (lf 11946328114) (lf 16846315707) (lf 16846315707))) (node (node (lf 1237015) (lf 360472) (lf 1237015) (lf 1237015)) (node (lf 94902964506261946789871642) (lf 1004403881369075724) (lf 94902964506261946789871642) (lf 94902964506261946789871642)) (node (lf 9076798002144061571222) (lf 118756651761676) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 3211529) (lf 118760409858116) (lf 3211529) (lf 3211529))) (node (node (lf 121506840682637) (lf 11677319212) (lf 121506840682637) (lf 121506840682637)) (node (lf 141300197728441) (lf 909832140035276850) (lf 141300197728441) (lf 141300197728441)) (node (lf 1827035) (lf 8117513229723985657876) (lf 1827035) (lf 1827035)) (lf 3522881))) (node (node (node (lf 1543577607) (lf 1134996725959720976) (lf 1543577607) (lf 1543577607)) (node (lf 58827831894059) (lf 109963645616186) (lf 58827831894059) (lf 58827831894059)) (node (lf 99740291233316286277107722) (lf 990873288056143880) (lf 99740291233316286277107722) (lf 99740291233316286277107722)) (node (lf 16309182643) (lf 107763280150566) (lf 16309182643) (lf 16309182643))) (node (node (lf 9731956871) (lf 9663873040) (lf 9731956871) (lf 9731956871)) (node (lf 4094107669) (lf 136353267253326) (lf 4094107669) (lf 4094107669)) (node (lf 102158438020456222141603906) (lf 6567707499954620760076) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 140754468946108) (lf 891813888269008952) (lf 140754468946108) (lf 140754468946108))) (node (node (lf 31337759285257) (lf 918844280247222296) (lf 31337759285257) (lf 31337759285257)) (node (lf 9224227824150620029082) (lf 1004403881905946644) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 14564376776) (lf 7969732111551181389844) (lf 14564376776) (lf 14564376776)) (node (lf 3277083) (lf 108859436630086) (lf 3277083) (lf 3277083))) (node (node (lf 221199) (lf 12885426220) (lf 221199) (lf 221199)) (node (lf 97926681115943860034904130) (lf 12819300408) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 1925283) (lf 747687705881919524) (lf 1925283) (lf 1925283)) (lf 3178833))) (node (node (node (lf 9740205143287027277828) (lf 112155286855724) (lf 9740205143287027277828) (lf 9740205143287027277828)) (node (lf 1351112876580175884) (lf 112163071557696) (lf 1351112876580175884) (lf 1351112876580175884)) (node (lf 6241755211) (lf 93465468026888) (lf 6241755211) (lf 6241755211)) (node (lf 16577880247) (lf 846770196219133994) (lf 16577880247) (lf 16577880247))) (node (node (lf 9731956877) (lf 8043681215233716191248) (lf 9731956877) (lf 9731956877)) (node (lf 93696104730989123407757334) (lf 138553095848026) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 51132995625029) (lf 90169349013516) (lf 51132995625029) (lf 51132995625029)) (node (lf 2056431) (lf 8117450201319434911804) (lf 2056431) (lf 2056431))) (node (node (lf 3959644171) (lf 16643981336) (lf 3959644171) (lf 3959644171)) (node (lf 8389140541) (lf 122605479559188) (lf 8389140541) (lf 8389140541)) (node (lf 138003407855771) (lf 6789203541226405904404) (lf 138003407855771) (lf 138003407855771)) (node (lf 3162407) (lf 14496464984) (lf 3162407) (lf 3162407))) (node (node (lf 1564815) (lf 138546787287084) (lf 1564815) (lf 1564815)) (node (lf 98531217785703672605851654) (lf 13154115652) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 7047274535) (lf 7231952429390097743908) (lf 7047274535) (lf 7047274535)) (lf 3227993)))) (node (node (node (node (lf 1138823) (lf 3424633) (lf 1138823) (lf 1138823)) (node (lf 1400995) (lf 138550143057966) (lf 1400995) (lf 1400995)) (node (lf 4899528713) (lf 14496292952) (lf 4899528713) (lf 4899528713)) (node (lf 16846250187) (lf 111061680865316) (lf 16846250187) (lf 16846250187))) (node (node (lf 42334217707533) (lf 981890282822516800) (lf 42334217707533) (lf 42334217707533)) (node (lf 1974447) (lf 1135017065582329928) (lf 1974447) (lf 1974447)) (node (lf 5302214727) (lf 103361072824328) (lf 5302214727) (lf 5302214727)) (node (lf 140754200232120) (lf 882803391284674610) (lf 140754200232120) (lf 140754200232120))) (node (node (lf 5704425491) (lf 864776894657298456) (lf 5704425491) (lf 5704425491)) (node (lf 66524279136281) (lf 1564680) (lf 66524279136281) (lf 66524279136281)) (node (lf 103367511432038939215151126) (lf 103363488743436) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 17249018049) (lf 7969885260326791331908) (lf 17249018049) (lf 17249018049))) (node (node (lf 85837127663780156267462668) (lf 9298059818845317169180) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 516143) (lf 1004423674323501094) (lf 516143) (lf 516143)) (node (lf 121510733389981) (lf 7748515297854340235284) (lf 121510733389981) (lf 121510733389981)) (lf 3506487))) (node (node (node (lf 2483200005) (lf 3473791) (lf 2483200005) (lf 2483200005)) (node (lf 15503646887) (lf 963870381587464246) (lf 15503646887) (lf 15503646887)) (node (lf 13490503876) (lf 846753699786227720) (lf 13490503876) (lf 13490503876)) (node (lf 1974385) (lf 93469628776486) (lf 1974385) (lf 1974385))) (node (node (lf 702640716170477700) (lf 1135026963804553306) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 8929061901273685835922) (lf 8043744298613848326220) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 7583948817) (lf 990907372917112840) (lf 7583948817) (lf 7583948817)) (node (lf 2072701) (lf 7969840217733447778360) (lf 2072701) (lf 2072701))) (node (node (lf 5838675991) (lf 864791188308672536) (lf 5838675991) (lf 5838675991)) (node (lf 94905178124557991190806554) (lf 1004418175020449804) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 48934106603593) (lf 9396092940) (lf 48934106603593) (lf 48934106603593)) (node (lf 3178765) (lf 990899677946413124) (lf 3178765) (lf 3178765))) (node (node (lf 121508719730837) (lf 864793387331960876) (lf 121508719730837) (lf 121508719730837)) (node (lf 17248559289) (lf 105015306682418) (lf 17248559289) (lf 17248559289)) (node (lf 876647) (lf 8117540251321749930004) (lf 876647) (lf 876647)) (lf 3260741))) (node (node (node (lf 11208351879) (lf 1335320) (lf 11208351879) (lf 11208351879)) (node (lf 837765199679471754) (lf 112162668904506) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 113813212455051) (lf 801730896981164040) (lf 113813212455051) (lf 113813212455051)) (node (lf 8121131093) (lf 118758396592166) (lf 8121131093) (lf 8121131093))) (node (node (lf 13892706443) (lf 85771570872336) (lf 13892706443) (lf 13892706443)) (node (lf 7852204053) (lf 14630469716) (lf 7852204053) (lf 7852204053)) (node (lf 133605361377491) (lf 81373255860236) (lf 133605361377491) (lf 133605361377491)) (node (lf 140754468700348) (lf 8117513249515194957880) (lf 140754468700348) (lf 140754468700348))) (node (node (lf 48932092846089) (lf 1117002666804314136) (lf 48932092846089) (lf 48932092846089)) (node (lf 4362575931) (lf 909832138022010900) (lf 4362575931) (lf 4362575931)) (node (lf 16644776136) (lf 738671710534139924) (lf 16644776136) (lf 16644776136)) (node (lf 3473693) (lf 13556940874) (lf 3473693) (lf 3473693))) (node (node (lf 1319067) (lf 13422362668) (lf 1319067) (lf 1319067)) (node (lf 97926681115943859833552900) (lf 122607895478328) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 1876069) (lf 765702104391434276) (lf 1876069) (lf 1876069)) (lf 3342673))) (node (node (node (lf 5033271307) (lf 1335340) (lf 5033271307) (lf 5033271307)) (node (lf 11142112669538808283150) (lf 12885590080) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 51132458688525) (lf 882803388063301640) (lf 51132458688525) (lf 51132458688525)) (node (lf 2039929) (lf 111062083518506) (lf 2039929) (lf 2039929))) (node (node (lf 3422724115) (lf 918813494458548240) (lf 3422724115) (lf 3422724115)) (node (lf 101717107859607) (lf 122605479125012) (lf 101717107859607) (lf 101717107859607)) (node (lf 46734814781461) (lf 91268860657676) (lf 46734814781461) (lf 46734814781461)) (node (lf 2023647) (lf 891816087292264508) (lf 2023647) (lf 2023647))) (node (node (lf 10537361547) (lf 918820090991181852) (lf 10537361547) (lf 10537361547)) (node (lf 4094009373) (lf 882810541331480612) (lf 4094009373) (lf 4094009373)) (node (lf 9224371956933029609626) (lf 7969795161945964691476) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 3162411) (lf 950376) (lf 3162411) (lf 3162411))) (node (node (lf 2214830097) (lf 16643981356) (lf 2214830097) (lf 2214830097)) (node (lf 113812943986823) (lf 1004418178912763974) (lf 113812943986823) (lf 113812943986823)) (node (lf 16577781959) (lf 101166076067876) (lf 16577781959) (lf 16577781959)) (lf 3318163)))) (node (node (node (node (lf 1335435) (lf 3187075) (lf 1335435) (lf 1335435)) (node (lf 6778363941) (lf 7379562420672666271798) (lf 6778363941) (lf 6778363941)) (node (lf 5973286981) (lf 120959097798748) (lf 5973286981) (lf 5973286981)) (node (lf 1957999) (lf 115459727441956) (lf 1957999) (lf 1957999))) (node (node (lf 81000833945388945089052676) (lf 109962102210632) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 131954281660560) (lf 131954818023496) (lf 131954281660560) (lf 131954281660560)) (node (lf 113813078204559) (lf 945863679390810120) (lf 113813078204559) (lf 113813078204559)) (node (lf 8255332411) (lf 111062620389426) (lf 8255332411) (lf 8255332411))) (node (node (lf 5704491029) (lf 1116978477548142616) (lf 5704491029) (lf 5704491029)) (node (lf 66524816023577) (lf 14966226952) (lf 66524816023577) (lf 66524816023577)) (node (lf 119311441748119) (lf 882782500563746828) (lf 119311441748119) (lf 119311441748119)) (node (lf 3187075) (lf 111063828348996) (lf 3187075) (lf 3187075))) (node (node (lf 121506572230805) (lf 1116978477548601372) (lf 121506572230805) (lf 121506572230805)) (node (lf 1564847) (lf 122606687518758) (lf 1564847) (lf 1564847)) (node (lf 121510666272924) (lf 107762072190996) (lf 121510666272924) (lf 121510666272924)) (lf 3440955))) (node (node (node (lf 11074117765) (lf 1335363) (lf 11074117765) (lf 11074117765)) (node (lf 12416508069) (lf 131953610063926) (lf 12416508069) (lf 12416508069)) (node (lf 1663051) (lf 76973598670856) (lf 1663051) (lf 1663051)) (node (lf 1990771) (lf 801732000922091558) (lf 1990771) (lf 1990771))) (node (node (lf 918820095555379332) (lf 16644333688) (lf 918820095555379332) (lf 918820095555379332)) (node (lf 7852204083) (lf 136353133035596) (lf 7852204083) (lf 7852204083)) (node (lf 7583899665) (lf 14496235528) (lf 7583899665) (lf 7583899665)) (node (lf 14020102025499227619388) (lf 846777892800528440) (lf 14020102025499227619388) (lf 14020102025499227619388))) (node (node (lf 5838921751) (lf 1116992771199516696) (lf 5838921751) (lf 5838921751)) (node (lf 103916399583387) (lf 9396019212) (lf 103916399583387) (lf 103916399583387)) (node (lf 48934106505241) (lf 6272631656766815633428) (lf 48934106505241) (lf 48934106505241)) (node (lf 3326221) (lf 111063962566726) (lf 3326221) (lf 3326221))) (node (node (lf 8117414157133615939732) (lf 12482723884) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 581699) (lf 122607492825138) (lf 581699) (lf 581699)) (node (lf 1892581) (lf 120956211920916) (lf 1892581) (lf 1892581)) (lf 3211591))) (node (node (node (lf 13356032135) (lf 819744752848519196) (lf 13356032135) (lf 13356032135)) (node (lf 8633913991695749628042) (lf 131953878499386) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 120410416439435) (lf 909817289648668680) (lf 120410416439435) (lf 120410416439435)) (node (lf 8121147479) (lf 91267250585638) (lf 8121147479) (lf 8121147479))) (node (node (lf 7600842263877932630150) (lf 9664036880) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 7852040213) (lf 16912449620) (lf 7852040213) (lf 7852040213)) (node (lf 981902380672499858) (lf 6789140486433576091660) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 974959) (lf 972878682367131704) (lf 974959) (lf 974959))) (node (node (lf 84628054252200188107210760) (lf 1117004865827602456) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 4094124077) (lf 972882532805312532) (lf 4094124077) (lf 4094124077)) (node (lf 67626206978123) (lf 7231871355800711905300) (lf 67626206978123) (lf 67626206978123)) (node (lf 3408159) (lf 990907373722501202) (lf 3408159) (lf 3408159))) (node (node (lf 1826977) (lf 13690830892) (lf 1826977) (lf 1826977)) (node (lf 125907840311429) (lf 12617244732) (lf 125907840311429) (lf 125907840311429)) (node (lf 7852564549) (lf 7305712384087305895972) (lf 7852564549) (lf 7852564549)) (lf 3342675))) (node (node (node (lf 10403029131) (lf 136350381572140) (lf 10403029131) (lf 10403029131)) (node (lf 11745452199) (lf 131954281152576) (lf 11745452199) (lf 11745452199)) (node (lf 51132458639373) (lf 11945787400) (lf 51132458639373) (lf 51132458639373)) (node (lf 66528306077785) (lf 11409457194) (lf 66528306077785) (lf 66528306077785))) (node (node (lf 10134659219) (lf 927820693713305616) (lf 10134659219) (lf 10134659219)) (node (lf 135801968320663) (lf 122605478772744) (lf 135801968320663) (lf 135801968320663)) (node (lf 51133264076821) (lf 7231925394598193938444) (lf 51133264076821) (lf 51133264076821)) (node (lf 9445859000902036996286) (lf 7969939299124273365052) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 14698111123) (lf 1134992876326191132) (lf 14698111123) (lf 14698111123)) (node (lf 106115557187741) (lf 1004418176631062564) (lf 106115557187741) (lf 106115557187741)) (node (lf 68725718605909) (lf 6936804515414115024916) (lf 68725718605909) (lf 68725718605909)) (lf 3457325)) (node (node (lf 4362346513) (lf 8855256906177794457646) (lf 4362346513) (lf 4362346513)) (node (lf 118211393151111) (lf 122608835002438) (lf 118211393151111) (lf 118211393151111)) (node (lf 66528037642313) (lf 8117414159328276348964) (lf 66528037642313) (lf 66528037642313)) (lf 3309923))))) (node (node (node (node (node (lf 90119) (lf 3342697) (lf 90119) (lf 90119)) (node (lf 1335331) (lf 918829987132964910) (lf 1335331) (lf 1335331)) (node (lf 8486466157489704943750) (lf 111063493148746) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 13282196226605860028488) (lf 882795693897973796) (lf 13282196226605860028488) (lf 13282196226605860028488))) (node (node (lf 11476885643) (lf 864791194952532022) (lf 11476885643) (lf 11476885643)) (node (lf 16040452239) (lf 9150503904843137646664) (lf 16040452239) (lf 16040452239)) (node (lf 120960038027460) (lf 990893079265738760) (lf 120960038027460) (lf 120960038027460)) (node (lf 113643749955258445950812216) (lf 7969840214434912895026) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 14161207443) (lf 117657408552976) (lf 14161207443) (lf 14161207443)) (node (lf 9076653868811560468630) (lf 105015708942344) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 51132995510293) (lf 7305739392490930634764) (lf 51132995510293) (lf 51132995510293)) (node (lf 8658034801) (lf 118759872987196) (lf 8658034801) (lf 8658034801))) (node (node (lf 1286173) (lf 102265050841116) (lf 1286173) (lf 1286173)) (node (lf 138551351550138) (lf 11006631972) (lf 138551351550138) (lf 138551351550138)) (node (lf 68725718556749) (lf 828743703081713684) (lf 68725718556749) (lf 68725718556749)) (lf 3457327))) (node (node (node (lf 872488965) (lf 3441021) (lf 872488965) (lf 872488965)) (node (lf 10847144912193109418018) (lf 900819986669961270) (lf 10847144912193109418018) (lf 10847144912193109418018)) (node (lf 57729259970569) (lf 12818743400) (lf 57729259970569) (lf 57729259970569)) (node (lf 16175194319) (lf 972867687250853924) (lf 16175194319) (lf 16175194319))) (node (node (lf 86321394720907) (lf 1080973872671359048) (lf 86321394720907) (lf 86321394720907)) (node (lf 133603213631667) (lf 113263388508236) (lf 133603213631667) (lf 133603213631667)) (node (lf 1071978770998018190) (lf 107759924707336) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 16980599003) (lf 990889782341763122) (lf 16980599003) (lf 16980599003))) (node (node (lf 10000416900) (lf 113254932512792) (lf 10000416900) (lf 10000416900)) (node (lf 16711688377) (lf 1004393985764278284) (lf 16711688377) (lf 16711688377)) (node (lf 135804116066455) (lf 909804098328018956) (lf 135804116066455) (lf 135804116066455)) (node (lf 3318163) (lf 945863681672626244) (lf 3318163) (lf 3318163))) (node (node (lf 103914654638229) (lf 138548935098396) (lf 103914654638229) (lf 103914654638229)) (node (lf 11806492703664705601568) (lf 105014769909802) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 778331) (lf 111060607123476) (lf 778331) (lf 778331)) (lf 3440961))) (node (node (node (lf 882795696851353733) (lf 10939924496) (lf 882795696851353733) (lf 882795696851353733)) (node (lf 32438747504683) (lf 105565599039546) (lf 32438747504683) (lf 32438747504683)) (node (lf 99740291233317385855918146) (lf 882786895388639240) (lf 99740291233317385855918146) (lf 99740291233317385855918146)) (node (lf 16577880243) (lf 846767997195878438) (lf 16577880243) (lf 16577880243))) (node (node (lf 3154239495) (lf 819734300642705424) (lf 3154239495) (lf 3154239495)) (node (lf 7852154917) (lf 117661569302606) (lf 7852154917) (lf 7852154917)) (node (lf 50033618231379) (lf 7785480200) (lf 50033618231379) (lf 50033618231379)) (node (lf 139105067049149) (lf 882806689014251576) (lf 139105067049149) (lf 139105067049149))) (node (node (lf 14429905047) (lf 105558753935384) (lf 14429905047) (lf 14429905047)) (node (lf 138001260109979) (lf 860285395295158292) (lf 138001260109979) (lf 138001260109979)) (node (lf 66526426767385) (lf 7305649324896429572116) (lf 66526426767385) (lf 66526426767385)) (node (lf 3473689) (lf 120959567364166) (lf 3473689) (lf 3473689))) (node (node (lf 270359) (lf 105558753935404) (lf 270359) (lf 270359)) (node (lf 1663171) (lf 990896933730746424) (lf 1663171) (lf 1663171)) (node (lf 1990887) (lf 6567788577942053109796) (lf 1990887) (lf 1990887)) (lf 3195211))) (node (node (node (lf 9740205138888510980100) (lf 100066497314860) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 11068316684945203691532) (lf 9150485886046581620800) (lf 11068316684945203691532) (lf 11068316684945203691532)) (node (lf 8634058124478159274122) (lf 11140382728) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 16712130775) (lf 101166478721066) (lf 16712130775) (lf 16712130775))) (node (node (lf 1140957193) (lf 9150422809263519252496) (lf 1140957193) (lf 1140957193)) (node (lf 30239992635415) (lf 138552827412566) (lf 30239992635415) (lf 30239992635415)) (node (lf 48933972369477) (lf 7969732107153134878732) (lf 48933972369477) (lf 48933972369477)) (node (lf 2105567) (lf 7453367414664683094076) (lf 2105567) (lf 2105567))) (node (node (lf 3959660571) (lf 14362001432) (lf 3959660571) (lf 3959660571)) (node (lf 68723570860061) (lf 9932890132) (lf 68723570860061) (lf 68723570860061)) (node (lf 138003542139091) (lf 765693307493105684) (lf 138003542139091) (lf 138003542139091)) (node (lf 3195173) (lf 990910673062690904) (lf 3195173) (lf 3195173))) (node (node (lf 1237135) (lf 117653516222508) (lf 1237135) (lf 1237135)) (node (lf 1026932878448541828) (lf 107764958167108) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 1892455) (lf 97867541135396) (lf 1892455) (lf 1892455)) (lf 3490135)))) (node (node (node (node (lf 1138821) (lf 3482023) (lf 1138821) (lf 1138821)) (node (lf 417827) (lf 117659421818926) (lf 417827) (lf 417827)) (node (lf 40136939708425) (lf 14966997074) (lf 40136939708425) (lf 40136939708425)) (node (lf 7181262891) (lf 891802893152731172) (lf 7181262891) (lf 7181262891))) (node (node (lf 1155085) (lf 12483584058) (lf 1155085) (lf 1155085)) (node (lf 8781505959233624260750) (lf 13422461000) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 990904631520952460) (lf 882808885621522440) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 140754200477880) (lf 846774594265645106) (lf 140754200477880) (lf 140754200477880))) (node (node (lf 7748434236364146507923) (lf 136349106503696) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 8120639543) (lf 122609640030216) (lf 8120639543) (lf 8120639543)) (node (lf 1761367) (lf 828739304229896204) (lf 1761367) (lf 1761367)) (node (lf 17249050865) (lf 12617318460) (lf 17249050865) (lf 17249050865))) (node (node (lf 85835946946058649289785356) (lf 9150449837458353291292) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 532543) (lf 1004410480183771174) (lf 532543) (lf 532543)) (node (lf 12839352759550854397980) (lf 103364025614356) (lf 12839352759550854397980) (lf 12839352759550854397980)) (lf 3359031))) (node (node (node (lf 1409392645) (lf 3383707) (lf 1409392645) (lf 1409392645)) (node (lf 11745419399) (lf 112162400469046) (lf 11745419399) (lf 11745419399)) (node (lf 57730333745161) (lf 666609712007053320) (lf 57730333745161) (lf 57730333745161)) (node (lf 16040911023) (lf 90167738957860) (lf 16040911023) (lf 16040911023))) (node (node (lf 112709673787525) (lf 1335380) (lf 112709673787525) (lf 112709673787525)) (node (lf 1089973376620322978) (lf 1080976068271833164) (lf 1089973376620322978) (lf 1089973376620322978)) (node (lf 5302231057) (lf 13288128520) (lf 5302231057) (lf 5302231057)) (node (lf 16846250203) (lf 7231970454783723536440) (lf 16846250203) (lf 16846250203))) (node (node (lf 1677910035) (lf 136347495268376) (lf 1677910035) (lf 1677910035)) (node (lf 94905178124558541550665770) (lf 1004406080392364044) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 9076798002144061472918) (lf 972854493111320588) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 3227913) (lf 972885279436898372) (lf 3227913) (lf 3227913))) (node (node (lf 121508719763613) (lf 864791188308672556) (lf 121508719763613) (lf 121508719763613)) (node (lf 12953559201) (lf 1004421476105519154) (lf 12953559201) (lf 12953559201)) (node (lf 1827031) (lf 945837292588253204) (lf 1827031) (lf 1827031)) (lf 3547567))) (node (node (node (lf 2617319431) (lf 89620666875928) (lf 2617319431) (lf 2617319431)) (node (lf 90068884532266470469812234) (lf 9298059835337991585850) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 99740291233317385788735498) (lf 81370839941128) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 1126035163082014898) (lf 882796794214907942) (lf 1126035163082014898) (lf 1126035163082014898))) (node (node (lf 11745239183) (lf 1116971880478343184) (lf 11745239183) (lf 11745239183)) (node (lf 7852236857) (lf 138552290541646) (lf 7852236857) (lf 7852236857)) (node (lf 102158438002440724053245970) (lf 7231790286609372577804) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 1153060609606779068) (lf 108863999754296) (lf 1153060609606779068) (lf 1153060609606779068))) (node (node (lf 48929945329673) (lf 109956800512024) (lf 48929945329673) (lf 48929945329673)) (node (lf 9224227824150619963546) (lf 1004406080929234964) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 16644776150) (lf 8117306064141126238228) (lf 16644776150) (lf 16644776150)) (node (lf 3375389) (lf 118760812511306) (lf 3375389) (lf 3375389))) (node (node (lf 188431) (lf 1116998268757737516) (lf 188431) (lf 188431)) (node (lf 97926090784102505085681668) (lf 12348809272) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 1990851) (lf 6567806592340562624548) (lf 1990851) (lf 1990851)) (lf 3211601))) (node (node (node (lf 1138699) (lf 10939433004) (lf 1138699) (lf 1138699)) (node (lf 1433647) (lf 9150503900445091135552) (lf 1433647) (lf 1433647)) (node (lf 5167996941) (lf 11408850952) (lf 5167996941) (lf 5167996941)) (node (lf 16577781975) (lf 882798992432857130) (lf 16577781975) (lf 16577781975))) (node (node (lf 10805715085) (lf 109960827043856) (lf 10805715085) (lf 10805715085)) (node (lf 101717107957927) (lf 136355548954736) (lf 101717107957927) (lf 101717107957927)) (node (lf 64327672045651) (lf 738667312487628812) (lf 64327672045651) (lf 64327672045651)) (node (lf 2056415) (lf 882808888037507132) (lf 2056415) (lf 2056415))) (node (node (lf 6107389979) (lf 16912449560) (lf 6107389979) (lf 6107389979)) (node (lf 35738221912093) (lf 1004400584444756004) (lf 35738221912093) (lf 35738221912093)) (node (lf 9224371956933029675210) (lf 6936777493816350752788) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 3211559) (lf 14764802140) (lf 3211559) (lf 3211559))) (node (node (lf 1826959) (lf 14362001452) (lf 1826959) (lf 1826959)) (node (lf 98531217821732469624815622) (lf 14966882372) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 6912794663) (lf 7748461263454904713252) (lf 6912794663) (lf 6912794663)) (lf 3277145)))) (node (node (node (node (lf 1204359) (lf 3449251) (lf 1204359) (lf 1204359)) (node (lf 1466531) (lf 9150666020136072118318) (lf 1466531) (lf 1466531)) (node (lf 57730333745223) (lf 122610042962008) (lf 57730333745223) (lf 57730333745223)) (node (lf 16846250155) (lf 909817292467552292) (lf 16846250155) (lf 16846250155))) (node (node (lf 24740957888517) (lf 12886237248) (lf 24740957888517) (lf 24740957888517)) (node (lf 1581201) (lf 117661166649416) (lf 1581201) (lf 1581201)) (node (lf 61028197556295) (lf 12616957960) (lf 61028197556295) (lf 61028197556295)) (node (lf 2056315) (lf 7969885250431186681906) (lf 2056315) (lf 2056315))) (node (node (lf 1946361877) (lf 900805692213133336) (lf 1946361877) (lf 1946361877)) (node (lf 4362543129) (lf 778248) (lf 4362543129) (lf 4362543129)) (node (lf 103367511432038939215052822) (lf 846753703544717324) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 17248952513) (lf 891820485338775620) (lf 17248952513) (lf 17248952513))) (node (node (lf 85837127663781805736230924) (lf 112160655638556) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 1581247) (lf 12819152934) (lf 1581247) (lf 1581247)) (node (lf 139103053766813) (lf 7969876226739257507860) (lf 139103053766813) (lf 139103053766813)) (lf 3326265))) (node (node (node (lf 4630683653) (lf 3506559) (lf 4630683653) (lf 4630683653)) (node (lf 100617059360903) (lf 12214501430) (lf 100617059360903) (lf 100617059360903)) (node (lf 118760746303684) (lf 882782497342062600) (lf 118760746303684) (lf 118760746303684)) (node (lf 7584211049) (lf 6936777503711955402790) (lf 7584211049) (lf 7584211049))) (node (node (lf 918813498284261508) (lf 16107044899) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 4094107699) (lf 117661435084876) (lf 4094107699) (lf 4094107699)) (node (lf 7583932489) (lf 115455700910088) (lf 7583932489) (lf 7583932489)) (node (lf 68727732084829) (lf 8117414170323392626744) (lf 68727732084829) (lf 68727732084829))) (node (node (lf 3691175955) (lf 900819985864507416) (lf 3691175955) (lf 3691175955)) (node (lf 103916399648939) (lf 1004421473555382284) (lf 103916399648939) (lf 103916399648939)) (node (lf 66526426882133) (lf 76973599424524) (lf 66526426882133) (lf 66526426882133)) (node (lf 3195149) (lf 13154189380) (lf 3195149) (lf 3195149))) (node (node (lf 121508719730829) (lf 900822184887795756) (lf 121508719730829) (lf 121508719730829)) (node (lf 17248559265) (lf 12819251250) (lf 17248559265) (lf 17248559265)) (node (lf 942183) (lf 118757188632596) (lf 942183) (lf 942183)) (lf 3293509))) (node (node (node (lf 13355835527) (lf 136350381572120) (lf 13355835527) (lf 13355835527)) (node (lf 1053944579064422562) (lf 9298077849736501100602) (lf 1053944579064422562) (lf 1053944579064422562)) (node (lf 129207314784459) (lf 828752495148040200) (lf 129207314784459) (lf 129207314784459)) (node (lf 68727329300565) (lf 120957419880486) (lf 68727329300565) (lf 68727329300565))) (node (node (lf 11745222791) (lf 864770297587662864) (lf 11745222791) (lf 11745222791)) (node (lf 4093943829) (lf 1117012562409111636) (lf 4093943829) (lf 4093943829)) (node (lf 120410953375891) (lf 666609718449569804) (lf 120410953375891) (lf 120410953375891)) (node (lf 1056891) (lf 115461069619256) (lf 1056891) (lf 1056891))) (node (node (lf 84628054144109948558278664) (lf 112155823800344) (lf 84628054144109948558278664) (lf 84628054144109948558278664)) (node (lf 35738222026797) (lf 1004413777510744084) (lf 35738222026797) (lf 35738222026797)) (node (lf 1794139) (lf 6272640663966070390804) (lf 1794139) (lf 1794139)) (node (lf 3490077) (lf 8117540285406610391122) (lf 3490077) (lf 3490077))) (node (node (lf 1319063) (lf 1117002666804314156) (lf 1319063) (lf 1319063)) (node (lf 125907840344261) (lf 945860937725395004) (lf 125907840344261) (lf 125907840344261)) (node (lf 7852597349) (lf 6789203550022498926628) (lf 7852597349) (lf 7852597349)) (lf 3162451))) (node (node (node (lf 2885902347) (lf 548908) (lf 2885902347) (lf 2885902347)) (node (lf 11142328850567594852390) (lf 1116998268757901376) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 6241755205) (lf 891810587452260360) (lf 6241755205) (lf 6241755205)) (node (lf 66528440393833) (lf 118758665027626) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 5570207763) (lf 7896125277042280857616) (lf 5570207763) (lf 5570207763)) (node (lf 135802102669463) (lf 122606552866852) (lf 135802102669463) (lf 135802102669463)) (node (lf 64327135158293) (lf 93467883945996) (lf 64327135158293) (lf 64327135158293)) (node (lf 2023615) (lf 108864268189756) (lf 2023615) (lf 2023615))) (node (node (lf 12550643867) (lf 85767544471580) (lf 12550643867) (lf 12550643867)) (node (lf 8389107757) (lf 1004410480049553444) (lf 8389107757) (lf 8389107757)) (node (lf 9224371956382669815962) (lf 801722104512135188) (lf 9224371956382669815962) (lf 9224371956382669815962)) (lf 3375405)) (node (node (lf 4362346525) (lf 16912449580) (lf 4362346525) (lf 4362346525)) (node (lf 127008023060679) (lf 13289119814) (lf 127008023060679) (lf 127008023060679)) (node (lf 16577781927) (lf 828752499174735908) (lf 16577781927) (lf 16577781927)) (lf 3514795)))) (node (node (node (node (lf 1335443) (lf 3219847) (lf 1335443) (lf 1335443)) (node (lf 10773348923200854310916) (lf 7527136373262611120182) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 7047028805) (lf 122610311397468) (lf 7047028805) (lf 7047028805)) (node (lf 7584210991) (lf 945846089486581796) (lf 7584210991) (lf 7584210991))) (node (node (lf 81000834017446539126980612) (lf 13422362659) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 1466419) (lf 136352864600136) (lf 1466419) (lf 1466419)) (node (lf 131405532684431) (lf 972885277557686280) (lf 131405532684431) (lf 131405532684431)) (node (lf 8255266875) (lf 8117540267814424346674) (lf 8255266875) (lf 8255266875))) (node (node (lf 83418980732527781374738436) (lf 100059182366744) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 11511308769138242404376) (lf 860268902083624972) (lf 11511308769138242404376) (lf 11511308769138242404376)) (node (lf 135804250415303) (lf 8117459182130410602508) (lf 135804250415303) (lf 135804250415303)) (node (lf 3195139) (lf 7969939303522319876164) (lf 3195139) (lf 3195139))) (node (node (lf 103914386186381) (lf 117658213859356) (lf 103914386186381) (lf 103914386186381)) (node (lf 1581121) (lf 891817740988891178) (lf 1581121) (lf 1581121)) (node (lf 138553297944732) (lf 882786898610257940) (lf 138553297944732) (lf 138553297944732)) (lf 3506491))) (node (node (node (lf 13221601413) (lf 89619861700624) (lf 13221601413) (lf 13221601413)) (node (lf 1515687) (lf 136351656640566) (lf 1515687) (lf 1515687)) (node (lf 50033081294923) (lf 738671705165299720) (lf 50033081294923) (lf 50033081294923)) (node (lf 7852679251) (lf 6936804525309719674918) (lf 7852679251) (lf 7852679251))) (node (node (lf 1171471) (lf 16644595832) (lf 1171471) (lf 1171471)) (node (lf 4094058533) (lf 138552156323916) (lf 4094058533) (lf 4094058533)) (node (lf 1513271052682756168) (lf 118755041148936) (lf 1513271052682756168) (lf 1513271052682756168)) (node (lf 114852675792889672658288700) (lf 7305793459875714990136) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 12282159251) (lf 900822184887795736) (lf 12282159251) (lf 12282159251)) (node (lf 138001394393259) (lf 14966423564) (lf 138001394393259) (lf 138001394393259)) (node (lf 66526426882073) (lf 6567779561946705330196) (lf 66526426882073) (lf 66526426882073)) (node (lf 3457297) (lf 945864780378947654) (lf 3457297) (lf 3457297))) (node (node (lf 8117414157133615939724) (lf 1116994970222805036) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 614467) (lf 891817741928415288) (lf 614467) (lf 614467)) (node (lf 1925349) (lf 990873289667346452) (lf 1925349) (lf 1925349)) (lf 3227975))) (node (node (node (lf 891803995751956615) (lf 864780749122306076) (lf 891803995751956615) (lf 891803995751956615)) (node (lf 33538124898341) (lf 136351925076026) (lf 33538124898341) (lf 33538124898341)) (node (lf 8634058124478226456770) (lf 972867685371379720) (lf 8634058124478226456770) (lf 8634058124478226456770)) (node (lf 8121147447) (lf 11141021734) (lf 8121147447) (lf 8121147447))) (node (node (lf 1187857) (lf 95667175669776) (lf 1187857) (lf 1187857)) (node (lf 11363464596172407341076) (lf 1135043453861691476) (lf 11363464596172407341076) (lf 11363464596172407341076)) (node (lf 1089988771729391762) (lf 6936714439023520940044) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 115457138689183988937637950) (lf 120958627840056) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 84628054252200188107194376) (lf 13825064984) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 4094124061) (lf 1004421474092253204) (lf 4094124061) (lf 4094124061)) (node (lf 51133398212635) (lf 7748380189865518874644) (lf 51133398212635) (lf 51133398212635)) (node (lf 3440927) (lf 120960372670546) (lf 3440927) (lf 3440927))) (node (node (lf 1269911) (lf 1080976068271767596) (lf 1269911) (lf 1269911)) (node (lf 1026932878649893058) (lf 14966816828) (lf 1026932878649893058) (lf 1026932878649893058)) (node (lf 7852564517) (lf 7453286336677250744356) (lf 7852564517) (lf 7852564517)) (lf 3490133))) (node (node (node (lf 11476770955) (lf 136352529055788) (lf 11476770955) (lf 11476770955)) (node (lf 11745452175) (lf 136352327729216) (lf 11745452175) (lf 11745452175)) (node (lf 121509793849541) (lf 97864319909896) (lf 121509793849541) (lf 121509793849541)) (node (lf 66528306077753) (lf 6936804531906789441586) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 10403094675) (lf 7896134284241535614992) (lf 10403094675) (lf 10403094675)) (node (lf 7010591510958326464662) (lf 105014366601224) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 64327403610181) (lf 7969795157547918180364) (lf 64327403610181) (lf 64327403610181)) (node (lf 2105473) (lf 115461338054716) (lf 2105473) (lf 2105473))) (node (node (lf 12550627467) (lf 95667980976156) (lf 12550627467) (lf 12550627467)) (node (lf 139101174472891) (lf 1004421475165995044) (lf 139101174472891) (lf 139101174472891)) (node (lf 51133398294557) (lf 7231952420594004721684) (lf 51133398294557) (lf 51133398294557)) (lf 3506477)) (node (node (lf 10805813393) (lf 102266258800686) (lf 10805813393) (lf 10805813393)) (node (lf 8486466157489772093634) (lf 1004418179181199434) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 108807751488355205487820872) (lf 103365099356196) (lf 108807751488355205487820872) (lf 108807751488355205487820872)) (lf 3178857))))))
set_option maxRecDepth 524288 in
private def p30686 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x4076058901ca0670f248194feb878e3faa7f6c3c71fd93fd63268ff49fc30f1c7f04fb7842e3eda7eec3911fb93f961e38fe49faf0ef47eb4fbb807e3eea511c59714450a3e1ce828e84ab085412a4259842a096212bc21504ad0f8e1e183e28adf16b42b743df87860f7a233c3c708cd11861e3846088bf0f1c22f494b842e252a251c5b1094512862d884a0894f16c4253430187360c02182c39b06090c1e1cd830689b70f2426d435187320d421a5c39906950d261cc83488473084c11c425b842a096a7cbc0831f2d0ab610b82ac8563085c15844e38792138a26ec3c909b910161e284048a6316bc298452f8b5e14ba296c5af0a590bfe1cd82fe86070e6c18142b5842e0ad2157c217055d0ace10b82b284bb085412e4407878a101a201c3c508050ffe1e283fe88030f142004463878e118a232c3c708c913861e484e08a5316bc294452b8b5e14aa1dcc397077115de2d685768ae716b42b945718b5a15c22bac5ad0ae93e461e38f909c930f14724502f879240ba80bc215202d3ed62d78fb48387085c0e14fbd87363ef2829c1b502491d1640b87448ebb1d740e95051806e0f4a3cac7950fcf1fdc3f34793902e1e4a81fc05503e1357e6af903ea09f09fc04182588bef17dc3474e4980ba17e420340d381ae034c01143d387760f4a6cbcd9709d2140c27f8d949b2f392427b84f31b2d39266d5850b1e3d137e1e484de9abf413c6af850b1c91413e27b84f31ab9413627b8f20a097142c27b8f228eb31ebc3ac456382de1a842638562a0931aa41a550478a8a14dc4b350458c4a188c2e94815902e2052821cd9f1e5e13ac7934a499b7e3cd427a8f6093131b8c37586ca89bf193426f497b9492263c4c4835712f541062d7866f07ee14ba81fcd631ca613d4727503d96da304427a8bf0a077364478084f51de5137e08684dea0730f1c30c85d2949329244e78359137d40de01d8fb09f7300fc7dc434d87320d321f3c47f07cd40d602283e6a067040c27050318b5e153a817c5ad0b5e136a816c5f70be61bf2524c36306de2922815c3c90206137a814c6a906993f6e3878fdaa04f1c441dc50258792137a811c5eb00a2180c810c0691a4f2014398c7f50e61348e69184951a4d407e060827aa03b07fc1c0859920310d3e1cc834ea0370e64354834ea03305dc0df50178c32022c12d50158e02194c35f50138bb2180a1e7c3bb079d3c568098f2b08363c52809c427081e3d0a808c547152d403e29f853d153d40366998d2508e2346a805c4270bb20f4a78dc47908de3c6a804c6eb0dc21a4a803c47508e63cca110c21104411ede3fa87b6844300f4110500588fa30ea65accb50a1213c465c4cb5996a13dc6615003823a0642800c7110da13ffe30f8395018209e27fec70507493fee351870d0df93fe61e285b10b5e101a7fbc0d101e13fd608684e285d70e4c1754ff38e5a1eca7f8c02d07a13fbe1e2805701b6101a154c0231f320aa41814fed810211827f5c17902ea11827f4c5af1f36008c0b981f09fcf1e8c3c0c82f0f01076e0ed81ed01e11d4641287508d471a9435185d2817b184431940b98172003c05e4fe58102118a7f1c6a70b2e1b42252c5b101b612927f0c08108c93f7e01d876d00453f76350816f06613f6e31186fc9fb316b41cc86b30df9070e326810d056107060e081d503853f5e2f7805307dd3f567c28fd380ce3f463b3872d903e1cb27e7c03b036204827e6c7b10ffe0f4c32a8602952b194c34ac65515291a4634a86e30d213f2e38786ca9f931a9c3654fc7808204a27e2c10100453f0e05a8199034a07c27e0c33d03e11c9e3db87271f7f1da47c24fbd8ce6051c18147c58f8a20743d8421f8066083413085e1043d3eee2e785c11f7312141f34fb78c961acc1594fb58ce6051c2964fb38e921fdc40c412b8d4e15ca092c12b002204927d8c07f01693eb61e38fac9f5f1db40904fad8c32022c23147db80fe09f412c476d81fe03f40f840058bda001430186d58fb61db2252c631094912a62d8863109510f861e183e08da71b4c37086d48ee716c425247298e521dca7d5c7710f831fd43e04fa9903a1f123ddc3c307cd1c7638e87ba800b001400085ed04513e9e3dd87db903a1ffa3bac81d0ee91e5e39487968e471c8c3ed48018bd60fb2390c721100116de30185b70cb51ef639087bc87cb0f0c1f2476f903e1dba7d2c10102513e8e40e876c9f4308441104f9f8bda180a7cec10302511cfe407873e9f3705040a280229f33050c09f802294471a9c0bc857283a307440e6869b06661b043cc882f10410e9e1c783a692970404158493d812603aa49ac93d12960c6c1878934929724f4511830d129524f618c830b062e24f27cbc213051209527cac35d14893e4e0eb81df037d3e460ba817908c93e3e0ec81e1037d3e3628284ed1db13e2e7c48eeb08523bba7c4c421083e32527c2c209043d3e0e10985c7054e08e27c0cf831f0a3e0266fccfb19be0b1c68b4f859f0a380415c8e8e9f073e0c16782b7059637a27c3c6e90dc205dc1a64f85857a0b4c6ec4f819f023e0e7c182c305b2375a7c1cdf7057e3a127c0cdeb1cfe0b1c75e4f7f89622a9a7bec4b90956240a7bdc4b7095a2a2a7bcc05500b207c27bbc03b025100be0178f77004e00ac6654f77805e30fc0188c2e805f00a401780351861) (ReplayFast.packedGroup 6 0x12940fe9057202e1e8c1478799045a437c51f484994be43dc09589f5066a442c4248631094a405c148828f14fe08fc1168357147e3aec188896c909343dc095910b2196422c5758a5f02de27d485c890f06ba43c219ad0b921ee04ac88590cb211627d40ec80d501b2036c509861f109222f445f8aeb1096419452f8383204e091c350816f06420cd41508a3e909707842cc8f8e9093078405f85991092212c48590fb11ce3e3e1c08f8f205143ee12386a102de09e43c1879b06ba0cca85cd0f715dd423e09e8661211e1e9a095d0f715de0a4c09580d121ee42f404780a7052e43ec80d901d84b218ac85c412b83fe22fc45e89f5159a12b42588abd153e1664058901d09220a4c52f80f107b2284c12380bf03c2032c0668297004642740dd8a7f02061e0c095879b220a2baa885caef121e12d456651098c62036c2535107921e2bbc25e8a9ea0cb29fc52f8aeb06ae05bc8784fc581aa41927c7c1d91f1e06f40598fc4a1ab04f486a510586ae41de1239076a207069c3b651018086049a87fc333074e43f63cd87a4a18343041e850fb94fe2bbc4fa8a1314be1ea630f8357048e09ac3bb877d0f021ea413c81c920ad43de14d90f6a1f33f9c13c501b8702406a845c593211543de14c82950e1e243c53f89f5142607f406090b5159a12bc55e85990c761bb436883530702297c123909d0f021e8c1d0831712d943d64878acd09662a7a865d0cb121d43ce0bb9028a1972bbc25d8abc866b3ffc8658334a00705a42bf9002a1a7434c0c1907b069d43c652f89f51426436635090d8a1c7438c0be82aca1df013c11550e38386438c15750ed8b820882875c61704b543a608b81f30321439e34c86c0a1cb41f40cb50e38c9615ca870c13f05fd437e1508fdca1bb040415650db828e14ba0e8c24703a143661238fff21960cca86bc2471ffd435633082eaa1a71164868c1810ae9433e22886e10dca15d40f08772a19b1d640c950cb8f361e0a864c2230fed431e01d80b4a18b07842ba50c38e7a1ee2860c603217f1c843d950bd83fe3fda84fc399213d42ee3a287a7075142e630c8772a16f17d420250b58e1e20d2859c3f5094542c63a88192a0f7096412a861920f542be352825aa15b1bb431d50ab874e064c854c7570f55429e0568fe8a14b05cc0ba8022a1470be4158501b82ee406a850c66b0df9427e356834d0c8f191c37e509d8c4209e280cc2012031426e0208fa0a1331c843b3506f86e641ba84bc705212b0e9c360909390121e92848c2470665423e3f18516a11b0104121508b8d4e419e0bc9066a11307fc0588ff6a10f00fc1f050859f320c12841c6b30aed4206330813d0a2d41fe2e082b085571ab40bd82ab06a141f63a9874502b141ee0c18574a0f31d443ae47598eb220aa83bc16f0d420cca83ac2a505fd41ce12a901701561232838c6290c7541be38283a6a0db05e42ba506b8bf21012834c1e101e1419e2288574a0cb1154046506388a212920e8c69b0d820744410878104f141860c186b30ae9417e1f884a2a0bb04640c8505b87e2129c379852ea0b307dc82bc70b074d410e3a087aaa0470e9c136901f8efa1ea2805c08101751d263a487aa9ffb188413d47238e461ed27f8c8090ff93f6e05881ba9f9b124424584510b3d3f0e09a8158927b002c3af483983a61fea41bc627094d20d6313863a90670fc42974831821a1934159482f8ef209a2412c00d002e04a2411c5dd1f99207e01d8fc285530e6c15445b78bae16da40ec41b2045205e0158fd49027365c821480f83ea24f22b1c5a70ac52006016900a87cf1a947ed43c7878e0f9a3fbc395203d1fd61c78ffc8fbf0eec7f847db877a20023d7c2150fb50ea61c783a884f30e5413c424f841a093a227c3bf089d0fae1de83ea87df0ef41f742ed87260bb2115c20b0455089e10582268453082c114427b872a09ea13ac39504e9112e1df844a865f0e441974277872a09da1d2c38f07490e8e1c783a287430e3c1d043d187760f421e6c3bb07990f561dd83d4899f0f0426743ed877a0fb2266c3c10999134e1e084d28f5b1ebc3d647898f5e1e223a5c7af0e95074e3fb81d28f971fdc3ef47578fee1d5a3d0c7f70f951d063fb87408e931fdc3a4476b8f421daa39ec7a10e791cce3d0873280171fd400547d38fea1f4a39dc7f50e752036407880c8f0f203c3c3477d901e1df23c6c8170f191f8e40b87e29013209441147f1904a1fc23cdc8250f351e2e412878a8ef320943bc4763905e1d8a392c82f0e491e6641787988f1f20bc3c74171901205c2408c80910211fbe40487ee8fe7204c3f947d190261f423e4c8130f911ce640987388fd7207c3f547cf903e1f3a3b0c81d0ec11c6e40e871a8faf20743eb46df906a1b7a416c8390dbd1ff641886de8ff720dc36f47f990661b7a3b1c82d0dbd16ee3fd85ba8ec31fe42dd475f8ffa16ea0e9c76303a51d6e3b081d28e9b1d7c0e947258eb6074a0b8c74d02e1002e392800a8e3f1c7c005471b8e36002a82ac0430f750cd61c88334865b0e44196433187220cc2199c391066514562d485148a2f16a428b44998b5612627bfc4b71efd11261df8448889b0efc2264447877e111a268c3c109a1413e10a904ea0930e64824412b8b5a04aa813c397204d3ee61e18fb8a06b0f0c81a5039842a40e2814c3992051)) (q (ReplayFast.packedGroup 6 0x34e28b3c5eb0836180a8b2c0f70b82009400883c11c62332410482d11dca0b1475682d705620acc78982e305de0cdc72f8e7d0bda013c039822b0ede1c7a8b1c42d1505458617782b0a2bf37047ba82dd1c5941963399064a2bb10ec1ff4c37806200ac61b4b6b80762dac094515b90361a1a5b2cb8515f62d92392c7250f4542ae0fb90aa96cb2d941628bb68c870b945e640fb81f6190a8acc5e100723e128abc72707a9190e32184d0a2ab053c034481b8f5a206a8a9c3290cea180a89bc483226d4546384868710361eb41d4514f8e120ea28a5c1b7070944fe0819126a26b1ca43dc4afb95f644d45c247438e361d0a89ac399073644ce15682af1fab0044614c5c11f4130067d1822892f719fc4bd4afb96962bec5b182dd184d2fde008801b016d2efe00a80b6973f00445b5c01b01752d660278421228d2d2e1cd839921b92bee1cc839b21ba2fac8998b9f16b22bec2798b6a95f70eec10f85ed07360e5c57d804f084e20043d887b31f461c841159013061e19d41948b4a973f0b746144b978ab2113210fc21f177e2e5a594c42707a11f6e21687da961b01448a748f5883644aa10fc21f11ea2ca42408b0d16292ca65949151229630842ed8b97227e2cec5fb8b9f16292e863b4873122692e7e20d805101ce3f52594d14b172e2f9c5948b3b04c22e82594c21f162a23d42408b0c9647019c6938600961b30848a585db172e44fc5fb8b23180217ac20d8051092a1c741f6421fa2a22fac5cb914b1842176c47a8469227e2c341e88b150f721dac5cb8be7229630842ed913f1652087c5cf5151a29600ac58a514f892a0fb28a6c49500ea112a88ec6fb0dd244728a5cb9704762e128a4c5eb0c011f6e02885eb0fb5299e0d880ba943b287418a8a6684bb172c12e5147805a0f4c7f9806691eb2e5c11d88f4a27700b43dc87b30e661c84034831520252f9e1cc839b073a2c7e12b913b04a923d647a8b1f16eb2f9c2ed85d916e92f9e5f385e117052c7e47a8b1f172d1d363c9874ca28b109c8095143836a048a7d9cfb302b144ae02880689fa3003400b8126963f2c7c5df4bf380a205340344bbf976e0e641cd839d175b0abc15685c716bb005c11c4b0d881a109c5864b1f963e30825a3c073013d2c7e58a913f17ee2e1458f8bea8fb71f6c03384b50c012c7e594841b163e1f7a594c02b0bd6106c028839d072e1ee43d987330e42019c30080df0c6a0a7258fcb1f0056106c0288ba116461c743ed821f0ed21cc42578066843f0e641cb821f058a0afc59d8b6522562f6a591c02b0bd6106c028839b072e1cac3ff80690c060c6c33a832917992c7e5298c0108e644b459d4a5387320e743fdc619011609723f3c7e70ff523d65cb839b073a23d42de85c10bc608e400b8c2907320e6c15a8bb7058e2e1247bc8f7156d23d647a8b97047e1ba437b8b070d1e0e6c1cb8934945b183c225495992ba23e65a38a3091ef2af429f895a91eb2e5c89f86fb03da0e6c1ce84a711ea1eec006800f0472171423148f5972e44fc0f686fb094e23dc2878b290de20e640f1839b073a40d43dd800d0022010c01f823903b6171c15a9025163e15dc5918a2d17e6039c47a84c711f123de4ac8b29172e44fc1cc86fb03da0e6c1ce8397206a1eec1ef800d001e0044021803f0472129c0ed85c50b8e118c15a8b1f164623dc2a5823f126a294a5a3c311062a29ba529c1ed0df6129c5df8a2d81ce125447948f781ce23da4accb290dee2e5c89f81e90a5e256451687bb1552010c08d8b5c945b2e5c1cc839b073a28b43dd800d002208e42e382b4945b0e6c59486f7172e44fc0f4852f145a0e645298959029e1eec02182a1168d2ca65948b9696f314fc4834b559fa23e12594d13f07321bec0f6839b073a129c81a87bb001a003c0088043007e08e42e285c708c60ad458f846f16472d545bc82c517592c7e58f8b29058a2c8a8a0cf7d151612bc477513f87360e7489ec5f900ba08e289dc5c5002a08e289cc6750aa90fae2f583eaa26f15947f0513581ce019a899c399073644c6086864d056944be01f87baa25b0e641ce9124a25706c41c251298bc60882893c1b31eed449603f8254a24719d41945121883617ac88fc05107dd447631d911b873a0e5c14e51198a3240aa88bc64301f6133a88ac103024d444e37486f70d1d428e29f90a2a2231e3c3d1510f953a2a2c25a88eea21b171c201910789b214c2323c64b0c8d4416042807b091543ee05881ff037d0f3e027802d00d23fcc1e750f783061acc2b950f181960334011480f901e410e82183a8a17319c418342ed8cc204f417650a3826a197428a479d8f261e727efc07f042a3f7a845c5850afe2b72808d0111dc61a047ba50118cfa1a0c772500f8a7e1514568453ba01e25b44a9853b12cd403e807901115c941960a38530a0531974343417382e606e278dcf1b2019041e085810703e13e3e0fd836d0e0a0c5c1d24eff921e12bc566490b8e0a1a642c0909491cf0e640bb81f0917f05dc1a748bd83fe02c406680f0909705e422b857490933e0c8514335845a0a3a095c33521ee04ac88590cb211616644fa9107117e2bac42486a9070205dc81486d120021b9453f84a707e22b947fa8adb06d2131c77f4849a1ee04ac85c890f2216432c8458aeb066a297c0b7884906a60e0c8788a7f0c62) (ReplayFast.packedGroup 6 0xac22dcc48900ea0efc10485db0e3603cc093804317de11cc59441898eca16e42448041048208ec5e88b9b0416049c079810100162eec3b881888b7310fc5c444898b5e16c4028804f08eb2fec7248b9a8097012c5b4905317be09945c48241185a0b3c5e843d5884e44ea1e7c0430317178c7d0418985ca45aa09bc5ed0c010396608867f1789012e61285af0b4a16c40258b6116ae2bd45b683bf00ea11d42eb818916a200cc28291a70f621ee43d98fa31f521ccc39e8721031614cc1ea83cf089a16e4305860d09122d4c7248b4515fa013c21380e50e36404c034822b026e19dc33f867b0e960562244cb6d16c22d4428285d70066469c3d88fa908ea01d41e7849508910f3e2d785ad0ab22d6c1e48ff5079e2d221eac5af0b6217b42f58b451c922d4a1e7c2bd058e2d341208b4283172db45b08b510a0a309437386f516be1a3433e8ada83132db461286e70dea06245af868d0cfa0f3a0c4c18b16b6156404781ef03ba16b41ea8afd01e210b40c443d5811e07bc0ee85ad0b6210c45a98afd01e2470a0c5c3c300ea0efc2d785ad1fea2d2481784dd041e171c07980171ff22bf45a98027092a0144070c71f0f7a45ba025c08f03de07742d88c1b0096465c60280e10316125c21880f107aa2fd4587849501ce240a1eacc1b00963014070818b092e0f542778488892f16bc2a64489811e07bc0ee843117fa03c458e849501ce23fa1eacc1b238230120c5d1970dce1bd42d6868d03160f542ac84e515ad0f5660883cf89f62b6a0c5c5ad182e302c27791ce81c3306c6029197231e03820c4c0e711d903862d680e1182e304427291d081c3309433e8c0b09de4702025cc1b17de0384602847d006630942ec83bb232e16bc2d285b100ea0f5457c8c1103161414213880100961ec43dc87b30e3a3e8c7d487330e7a1c84226844b01ca15740c48bf51c922e4c2f6804f22d608a41e786030c02197c30f81330cf6474a0c4c5eb00a2125c0c443d588fa00cc2768b970f8a0f520c5d197161d038660d8bef184a465c2da818b17fe304403a860b0c1a2c3c8cb80e701c106261f7860300d219dc33d87e72145038623e8505009600cc2ec83d50f721cf407284270f661c8457c85a5013a06248a291470cee19ec02688388097109c2ec804b01c1062e60d848917dd0386070914681cb11f4019818b01ca0272244c47d09da023c2448aac8e971d2c416519da33a02728e9c55f0aba20e28e8c55915a9473e2ac8ad6a39b16b42bf8ab8a38315648e051cb8b5a27c28e4c0311f0903ee2ac80faa33b467403348fd81ce125447f88fca38f014c2f783ec920317043dd48ff8b5e16b42d888ff098e24028e2c6ef0dce16b4242859b0b3a06dc36651c381ce125448051c18b5a2b528dfc5ad0b6246f6045861908cd46ee23f91b6a373005405a51b78b5a16c4230845f001e46d62df87baa3670cdc1c351b18dde1b9c36551af8b5e16b48c851ad8b5e16b42d883ff0802171400a8466a3570cdc1c251578072455a8d4c3070651469e23e83d4a34b1bbc37386d0a347040409351a1819242728cfc5bf20a91fae3f587b2a1f3032431090f8a33b1ce4397519ba1261afa8cccb5500d9465e2d785ad23293f1e0808fc6a32b040c26e51938cea153a8c8c3c91fe9463e33a9030a31b1acc0c1834ea12b1c1434c9094a3170d541648fdca0d7017483551898e261a4a8c3d0bf0c0141a60ea906896f32de4487518580a608a25cbc07508ea2e5a8c1c26118dd310662082c7059230fa620cc4105ba31528c0c2b322ff172c12d517d892a23f27dfc73b1f7d45ee19b9016a2f31c4c34691778de618ea8bac3ab070d45ce33e8548887f176c7c243dd8c32119207cd0991f09002601f804500860094008800f001a0f741ed843f001213dc664800d001e0044012800909ee34e4006800f0022009400484f71c6200340078011004a002427b8f750b7e17548b98f850ed21cc439d842d01ce01b4033800701f145ce007826504c23c4c73e825b066e0f061628eac81f30464030809a801300246e04071878203e4038871aa2c3155426987130df9002662885c10b7e17542de8cd522c200228b2c59b0b46155e0bc857689a71554333854c801337146a98da70c7e459423284630eca1da42ab84930e3a1f5c398916f1b46101428784d3085a039c0048066a2c337146a991730b6a11046e28d5322ca1d9c39087651f4645848b582e3056145866e29161085a180a8b0cd610cfe45846c25173a2ca1d947d482090c7e01d41e087610bd6368c201849308de112a8b2d17308830b1c6bc443f804a0044007800d22be10fc628844119a9458e2f6804f045111062e085bf0baa16f41e08dc51aa618fc10491631b46106c0288a8308821cac3b28067012a3e12220c5eb0e3a1d848b784410926118c6d351638c7e101428782c71af245cc8b187651b4e1f5c8b28464a2c711bc8b151739f0a09941308d8f1ad20cdc15951658aae133221fc011001e00348b2843f22e30b74631443f887e0b74586516f8bd6106c02883ec961b0b246f347dd9c2a1ca62f5841b161910fe2de82dd0c7e03dc2e085bf05aa0ac439487c30fba133c268850f0aae10142328e110bd6106c02883ed150610fc70a472985c61ca48b58dcb05de37d28b6c6a90d9945ae2f690eea2d30b746765165a2ca))) (q (q (ReplayFast.packedGroup 6 0x476e0e5818ea3b306dc05c51d79a4e019a8eac67f1ed9474e4f6865313d5474609091cf803602d28e6d1631ac1439608b81f321c9138e08384e292ef08b418240a5823625da050c0a5000602828e1c02d00ce47067f987dea35b05dc1a649d18f6e16e2145c28b0c6527064e8836d06aa27024e8c9b506c227428d3c4731a29463e03f80b6a2bb196432a89f8a2773cec7aa84731a71443e08282b0a21b0d3c45f817f0175441e016842721b7013c8b190d3961e019a85fd18707a1428e89a9162a0ff3e8c1718226a0df005412c50678516095a411c3bb1045203e0fe880e8553173c1544cb78cd632da5cbc1fd172d164627685909093016442450478e061b1281ac6b321a535de27f8d7695cb411c57244c98bb2132278bc5e11e2d2e860a18ba0a0270dbc82c4ff9805610fa7fac589239930de01c8c369fcf19ac883484b8b2a212a7bec1f720dd3cfe2ca906690030eec40040e582220392511c5ad14453c5e01c83d09e2b085c10a8eab870e3a6e1c6817706a116e62ec85b89b4b00fc240900a9aef177421283d29ae715942324cb78ba2173c7cd802307f214ba656c45501aa128a654c67321b50bae32f82ea9827304c54d4c299792443a60fc1790ae5304e48484b31591303e16882d518c9302e37986ed0c9e41125ffcbff085a104c6544bff9e7e105465b4bf38d562fca200c05b08012fee78a8cab0816327a5fac1df03ae06ea5f9c17909aa16542b94be5802e05048864bc9979212cc25e8aca9793240c258890c977718442334bb380ae07c25d2cf7d11f612cc55344b98972243425b88fa897312f425c8aba974308cc182462194e612cc53244998192188424c4b9d973a35d415f8d4c973b0b5c1608de0972f0e847f387f6972307fc06681f0971f2e445cb8b8f0826328a5cbcb97172310845c84b97971e326a5cacb95058e0b146d24b959ae60b7474d4b9397263aac16e8d7697270b1c1628dc2972310b420a8f16971f107c2058cac9703191c1594b618b6203440f847d983f605622c8c4710ab203ec2c887f30fb1267648e811b13392b964b6853915c92d5e15082e0969b186404585990b2e1192594c62b0ba52c86044856b08c92c6603f825a96071b9437686ca90331c3434647cb84020ee23b0c5e32069143616e82c916dd13262069050888b06c481b423d866e0e2a070c23d01c2111416e8bf0888b08f407081110b5e16b4285903d07923fd4590423d81c208f45bb850b171908f622284c90a1608f45ce44c9847a2e3a222c44517e2140c5948be4888b142c2808b29182d0fbe21a854c81c303842e0902f181e13dc61640e18796044423a80e116063ee48dd802f16322e24028841b0af20ef440b82090bb6046c895881d0e561ccc38e880722de0fbc30085370cba1c1c16e82d1022a1a1c38d88190f9614342648761088a3022581cb03169a306a581c3c30b5e16b47fa8b030a122c9e5c68b21858a2ef2581cb81183e0b1c5d9484380522fca070cb21185a13dc28180e1172a304c11e8b2881c301141f2847507d23ee48dd8439165208f40f781dd01e22c0c5938b91005201d423a80e700a20ef42d785ad0b62303c26e849501e6210c0704b218dce16bc37a850909fa2e7460b823d16412d362788c0e968b053c4b046cf87021b3a23ac5b10b5e11d224bc431092d2cce0d890c6966306c40924b2d8df21b9c31d4b2b83660492594c6e70b5e1bd4590c68f0a9d2c3e7d1872a95f300ec0934229809e180c36a822895eb01fc12c4ad38e661f0a288c5ad0b620204233420f807e0f920f5cb6901cb03940f581b30b5a167461280e503d6083c12091970dce1bd423484850a22107c3478ad317a2303c616867f09e62b7e1e783cc95a730942d785b10bce17ac818915d17f514462428bee83d703940258b21048230940f586e70dea2cb411d8305164e1a3c5a085110cfe2ccc5a09197166a01045698a3905ca2cac0808129036a0b3c5974ad389e613a45988b370bc610c41f24511965a30948cb8b350dce1bd43478b410cfe2b4c2888ade95a7465c59a85af15a613a456fd031166d039637786e70d962da402580e504822cfc0f586f504760c1437381dd2136170457a804115bd2bd61dc8c2d18361ae459f8bdf15e706c41c640e596d2309437386f504821a3c0728c1f179219fc11d8bc903d61bd41828b9514820b945d9810120fe426a56fc6ef03ca06c41c6838b052e431c7d8801b05620d42072c6e70dea09043478c25232e2f4456f80e515e52b7e6128c2d0cfe13bc56f4ad7862e23fe0ac88ed8e920e923f3cc050ab2303a244c58515a90f3e85f901280973094025820f8bae30b2025c04b16d212245c485ad0b62083c22f85bf2135083e1078469184a012c5b4848917121f9c47683d1079e2fba476cb890fce1ecc39088170c0609045e8867f1859122602584891849205e2d785b10bda17ac23a44898fce46fc33d8031163212245d0843e8fcf10248d6841317f51d2e02788168cf709845d2460d8036003c0944189892a471a025cb69009606222dcc4270fbd06260c4820f804e2c620c4cb190912301403a83bf184a06243d887b90ed610fc5c48041024e03cc080871b041e2eea0c4cb19180a30942448075077e07ac37a81891f4616e45c48041048208ec5e883051736082c8b5871b05ca03cc5dd860b9852) (ReplayFast.packedGroup 6 0x15044b652d98e160ea2620c5e1188124e6189831d12713dfe51e831112d53dee7bf8f7b15094b5e1098211048539be2108e6ea44729f49118a64a5ab29f453684b714c9251e5728a7724fa251a969c80d0c714b3e967898706ae25e2968c14f1af94b3e1b7835913794b3605480af1f31071e13081c6a597075c0f380f09df310d4776d2ab08753b9e776847708da3b9a776cef908d63bb2964c1fb03ee246a95bc69b02ce0642806c6ed02f64adc1a8419183221b02175c2eb03960cc2803c58d11f53c6e8068f1b200e11f478e52c79062419282ec58b20b923fe29f88fea08341042e952c587e214c28f6c19517262e546f29242a05312bc565481b903640a280ad01523d923460fd81f311a14b0e6be8e7f058a37aa8edc75723b540fe95b802299771bec37c8cbb207e08e2960c1ab04094afe08684e091d74afc475831b11914afe18b8319119d4af61fe805ea3bb07cc08b91dca577072c1d24b5596aa01a2310c62111d14a0694085470a8a2a3a507c53f141d4ae64a984b112bd4ade37d86f9020a487a95ac5551db54ace577896b256314fc57152af8a3210d2956c5f1080d4aae1f8854e88e711cc6ce4b0d961a354a954c0d1094548e63848a7c933b48e44ce52a7895a26628adc0cd00bd3d0e32e915a997701649444cab997610b42098caa997732ec20a8f4292a3151429f8a8c929f253c4a8853712a94a9600d82b2a547006400a800d04663e6402f4e8585823a12950cebd1afa0b2473f5239a47204744b149658caa194c4b2529f92a60c7454f452f97420aa21e4c3c90a5d4a764a481f3131923fe09a88fe95471c2c55145cf8202173a94dca7d14e612b453645cf8b9e43c21d2c1f706d60e94854818e8b9f173c15852898df61bb437c86e525114a663088462a52f01f403d81f0a52b00fc05a4fc18df61be493c8aa51f814a4e006800f01b94a46084833905594a3e02b8402a51b184c12c528b810e07c2944d02d04714a1e0cc80baa50b047448d5283801a005405d40218042007c1559044a5032b6c2a18a9ea4ff051c92c8306a4fb151453a525d8a8a1c2418e925ca4f70c742a29266a4f3184c12b525d86de04642c4921296af151418d925c8f171e2c5ab522f826648ba93bc03d1f6149d637686e50d9947c6099865f23e149ce10b8306a4e30dac801526f861a26ba936c01908050e960fb836b074949ae2e385cb0c6549a608b836b242707cc90983a4a4cf04640fd83730b161fd4909c7a70f561d143ab92129f6704cc32f8fb2a4cb16645815263a4c60c1a8adc31d1f1e194c8ad525393ea494c4f4526383be0d42930c213042e0c0292dc61315e9484e90981589fa700ac7e98ff8965318b459446878e021944343492b828e496c8324929925214d449551a79df6469c778525f862e23fa4f5d25f13ae24bc2a189eaa4bf497c2a3854513a5497e4918541125123fe0fd88fea4bb046c32a8fb2a4b7193418348ff822e0dac47f43c987920f142945259842e0f2432685d290a7214442985d290ff21f443f85d290f321d443c85d2a4af068405d525585b6389a489c2c91bc102960528929023a244a297cf9b0a5d494e2a2892ca4a305e4270524f8ca21afa873c0dd03e1405636c9014954b020c12c46958d2a2a92560c655158106463ac81909fe33fc48735241902a20243299240a4431c043289220a49b04640af524b82f216542ba4fb39f661a1a924c33704ad282e50484af1415491e00d801701b949160a383069bcb2e4c5ca841b032904f609e8514999b332c66b82c71999029608b80a49a8f0c8c3474b939726351c6f28e2ea487014489091fd95a6019a0cac19523f9490635e86d90d0d379616482dd1bc948fe37286f3064e1a3a91ec37f0565479e8f39184a47731841638c7aa473045c4ce5237953a151c5774b6183fe2d8291ac1df060d48ce09982eaa463019c38fc72d0e3d48be14f82eaa45b1d243ec522b826605626a3cb931aa12e565ca8d46a453392421a522780a2475c8a452258eda0522911c4b114e548862c386c4a33300ac8cc48ed83f6045c1b588ed02b5487e08481f0a43b12c44f2521b830605ec270521980563fe420d80511fa5485e0a38304a42b108466251f398021d928f5c02b006230ea620c039188146162f79184a19b47ac4fa4d639ab20b1c6b14f17821247ca620c7271e2d071e0188fbf168d02860188fbf0141065e0b490cd21cd065610c8c4118a60b1463f415f832a07140cb415b82be071c0ad521383960642680c78d053e0b82531c2c71a0125364a68a63063a2a1a908c1b70719483e7718c8b084e3b22709c48507c137761648d3c9a8f384c6a382c91bb947a603e91e8a41b06dc243520b9c1233b42398e14a413382423c8ceca40f164c3655205a40a10ac20e8c58a40b317c2108e04a3f747ec577520383060d427f9cff300d941be8378238a403013c8e151ff8daa18028fecc4118c947ee4b5854515b147e63299028a3ef32c4663840d194d47d602d8521080947ce19c82b2a3e31d143c9881505d605641648686a3df1cac033507d94f604cc83e9002a3db1c0432986869073197c0998838a37300348dc51dfa3be26cc18589cea3d714fc4f74dc78592371a8f4c19f0169479e3b887c11fad479603e819f0175478e0289146a3c300a462c51df861e0c644d751dd82b2)) (q (ReplayFast.packedGroup 6 0x2fa42b285cb206644dc5b3444f80661dd43e283d080f316ac2d380790c1e113a585c2ef0812107c21683df16150bbe1778c23085a2c5a177cb1318560bbc6114bb98c4e1fbe389863a8fab1c4c333868c85df178c5c387d50b8217541778c15266e0b745b382d903622f72177c67d26861fbc40182dd16ce0b1c169860317722f3c2f6894b05de2e6299bc5e3170e4cdc9a28b67210e121460c8509151d4cde2f18b8707ae4ce499b5345807e048c08082c717714d0e8b984fb09d2140c60c8c0d267b44fc5b353378b5210c458b8bf90056490a8b9c5a922e51f5659e85e3170e00c499e8187162e1f5423d934318311f5607385ab09821f54399873d266e001c04e534385b22f7416e81b516cd4cf62f1933d170d4d06260933f81ce2c5a99ec2dd058e2d9c5dc933b80863e9299cc0df01712c4e5898beca233020405b4b1398562c4c2e085d51846446460c84770a0a15241e687b115861f5c2664ac38f621c741f58c19181a2fe423b8505182a146426d85ab0b522aa4243845115852aa62d48aa8a233308c6158b130b82175488c84790066152439183d10f621c747d483eb0eea30345fc8c03182a159428c84daa23330ac58985d522321126391802d162d000e3df871d0f921ec4224800307a144666158b13184615e42df911908d62fa288cc5790baa16a499c83eb0a9244642858c0d182a2fe43f5c51915a115262d484ff0cfa0f343f58548a67316fc2ea85ab0b4e1efc38e87c90f620f44001844917d144662e08c0d16ce305488c8bf88eeb16ac2d38774a26f142c2d38ad48e4713cc1e9872309992fa660c8b3d180644dc60644cd8b4e16a431f84cc96272fa4210841f16252fa65f4842d1615410603d80810ee50fae2d585a907d52a3628c8a8c8eeb01d4224424f87860f5c820416b8eea01dc127816b0e354cde013806687ab17b402787b107aa3e8c877418b808a062a8a0d14115091fee93c87fb0ee54cd61cd86690df90f7604583dca663017499853338cce1a3a7bccf790471376e6ed82dd058e35c2998c5f9080543ae19f90ea9bb735141648ddaa65f191c15746958d2a2a4e32c865315254cb66de8d9d08e2369a322c6490c8a1bf2558cab30ca62ac2995cfa7229101960898064903707f4384881b07514ca60fa837b0126064a993c6a906a11aee34c857d0d754c960fe8ffd86e20e9a064c0c91ff91d463a887a507414c8e33286630ba53b4e269868e9d873b4c76e84f31d854c861f8883303ce129a98fc29d262b036c3189314a63b1d2496c4ddd8e1a1b2a6e7c3f1221101b66ee8dce80d70074232400180da000403548ed862e23b298dc5f50df94c662f183e49ec713b42828f62a62f084c1475315894a405c1474a4586c20db45224f9583fa0e9a4e3cf3109e23c8a4ddc9c706d20d544dd49c79f2a271a6e1cdc31e7149b62e4926c94d329a44e1836d13b129a61b4837714d14c4e34d81c4832f07d41bd8093032d43fe02183e0839308fc18341c586ae091c385861f038a09e40e481cd21fd07163c187810f361e8c19981c520ad3d167b5841b1e893afe5748af10b0a268a205cebf1d8e102c7664849820a2122145c61305154bd62f092f491a307e446852398e0e48e2919c315246524ae339892aa0cf184c8334be58cd62f926bbc02d1aed485e33992169fcf05047f3484b8d5e212a879c38121e54336866892ca01f3b2423c8d1095cb2b9456d900f12c1402e241900aa5df12b44564f1d9c5a4bbc69a4d259a4a11bc23c8f1c9a4b346c2358d24a4ff49fc7da531187e232a2987c8131b2e14042738db2a5e712b4544415d82ba1d241d045838b062b5268cc4f71a31370e7b184f51b85117622e859ca22344449798d54a22313cc2858d4a947744441d049e7826604d451d428b8be60a2a494c9290a7a150c4f3530d84ca33da985c11924254c266fa8d1104c2399a983c02721a54c1673b8d2d04c23892981c4ad15994c0628c810ea53b4b3c94e4e1b884e103c7a64a2d80f228b26abc2611aad13ae27584fd1ec136b628184fb09d236b249ec04f21a5014e029893c9a9f386c6a784f71c554bfe2738e1e9b0335fc6c384f31b014bf624286caa5f71bb43728fb90d954be62ed8f74a5ef11ac65952f58bb238b265cc5db0bc23cda64ecc9d0a1613d476c4c9d9d9613dc7604c53993a311c62584f318a5327664e850b09ea32e264ecca709ee3272979c4f51c3d4b967018d4509ee382a54bca970a72254a737c35925c931b645088a9096e22e2315c62b1fc24aa2635ce6f18d6107c6364e6f885a39ba978d2f1192a107c64752f1885a108477752ef84c239ea8c1cc3b2306318a976cf69085a32f2975cd4d029a37c205ec49b01794ba67048e7104be3bc27f9c7df005a3fca973c25f1e0d3d667ac8f2d1e7613a47924f599eb2139c27f8f649eb33db42798f58a07f085c81f4cf380a2013c67952bf8c9a4afa964c035188d4a76973898c9ef74b2494e4acb863a256a255cf7b153a2aec2558acaa5cf291c1b189cca5cb059c85552a7a54e268a971cd1108de3b4275fc41f08263afa7d9c3151f654b869708abca4fb29fc93e8948a5c3256c2a28aaca5bf345496ece6b04c237fa54cc10709b92546009801d0175253e4a78951152614e454c485583f621526cccdad09e6366296dc5e124011506940895312c2) (q (ReplayFast.packedGroup 6 0xf1421a4d659f4e459a69ecd3d1aca0b1c6b5538586fa4de29c1c3ab25bd48f61a4834b03aa1b841dc5027a47a409a9c0c3c3078a2e3a9a5d34b09fe139c76c537f9e02139c7794a3b9476435235fc6990e0a1afa9bec1e50df94dee3348300a6f305dc1a451578bc2455a6dcc2d905ae36e29bbc3d50b712c5e3348b16a383470403453759b7213d47ad53738d1e4dc637586cca61f14cc98741d186ca07429b7d0ad1af54db671582c51d4d4dae1008383204d4da67158de3057a37ca265c139099614529b3c1df03ae06f29b2cf5d09ea36ea794cf571e5213cc7b34f0b9e1638a412f8e78a6c7189c25044a981b612a29b0c29504b1378616c8de09fbb43f47ee47d58a961f529afd08721fe06ea752cdbd1d4a0b247b9535d8b16265a9adce0b1d960b446cf53599b1e37fc16e8f129bd337a416c8d7a9bd337a46aa82c31a7d37a616082db1bd148964de82eb1361376e6ed9224a1cf4a5c87347278bc21c9a93fc3f70ce649fa6bacdb91a9a0b1c6ba535785a60b2c78453559c1211ac70a5353a4824d460868fb4a69f050499f4cb999724bd4704472780721c9c1e951d5a3aa3da25fcc71517f14d360a0852ca2db1c448b6534b9d8213a476545018a0236dc27f8dc48a0314042858f6ca693096412a91878c2e0d321e6c3cd0bda461a9a3c5f50cce101a9a2c47900660f429a1cbdd1a694d0620385c508cd4cfe333852c813f01d404f533d895e29ca99cc03707a14cde06880cb08c54c861e283f702824c82505ca0b11bd4c8629684d90ba542fe2ec85ed217d4c6609781310e350636675818d1aa14c5e4188fbca517189c956400987c200241ef52458b321242920c67324890f3e21383cf0b7148965d18e0aa43f159495f51f387e20faa358c6b106a11e761b082a121be1e7486a51e78bf208fc7de8238a2e7349c30151378c2a15a4232512b8116186412c50c58c8a1382569cad32255430e38e916ea177159427050ad858e0b6416e8d6e9af735ec16282d71d1d35ee6c882bf1af51d36099874d246542861ac9058a1334b1c7de47fb84aa03543fd5083854239fa7bfc5af21413d3e32382b4865b059c1964e95828e19cc11683069ce3149c2034d818eda049a67bc1ff037932764b5895b095a257a615c6a92001308e5a1850d171930661f892a8982b013c606c5d9084e451a175c36105d5300e12a808325152fe619186690d252b0664e8d8095632ac432c8ac095974afc832495d95960c5c4ae4bed83f642ea5f4c47b1a352f7623c8f36979f48940f84a5799da097c67b49e388f200cc1e890c3013926e652b89e306b626e252bc37106ae295a5d1c2191bb63a541628d9e973317642ee8f74970f11bc7a94b679a5a11bc7a74b3d842a4c5a58bc713064a1a4a589c39b027e487c585c66906052b0e85281b887c739c470482611a35011602285e307c51d263a48158956b11e423b8d32955307ec0fe88cc841b0834039871a951b011498c40538416014a419c0e7038d1fd638283190fea1e9c92087a48fe3176c7fc909922cd1e3e8f98f8485d70c3c150869b0e02194c17588210d790bae3c7879905d51f8635e86db0c7106063f887e082fb06040be482b8f7a1af23f9c6e121591c8e25c87228fdb2a3c56c84bd12091fae4d184bd11a9163e2aa854f07e2163a3f4d2bf1f691f464c9811712a516ae25085ab0ee5163e2c784a68f9f045c4cd47c787e210d23e2c1830d660d323dec82b0f5a0e9a3bac6670a9620ca391ca8511de12ec54e46ab9efe29f2307c6e50dc64c820bec17d004516ae0f0849d0aed01ae03585d28b53128425186f30b1f079c29845498942128c37690c4899b060c841444f8d561abc2e944498c4e1dca1f5c0d1094d0bbe02183e480f3004c00f81228007308c61585d7089211a403c8bed083e152460a82ef0a0a142c2798c1916ce3034227851917f20fac38e80030f62300c1e880330c1d113e08184dd0aca44fc24542ef8bae2fb420f84690a9230542d483cd0f621c743eb82ef099a2fe43f58c0c888f00f405a40038b56169c00142ef88260faa03cc079167a163c2278c15089211a461585ab0b522c5c21680e709821f3438e87d7224213345fc8c0d08622a3203cc44f182a0bbc2d4803f00f21f1c3de83e5162e10c48908bf880f31124242848108d2300c03c8ba30b56169c22386090b56169c58c8af520c21294564458f889e3054224846905de16ac2d385a9162e10b42c78b3d007e12041f28c0308622fe41f587bf0f92111c03c860917461ebc5cc8af504de479a2c7c2ef089e305458b842d089211a461585ab01ce13043e6871d1f520fac3ba8bf9180610c423f83e51832010c2848b66889f11242348c2b0b5610a422784fb1832121423f8b3d18061dd43e387cf2681113e224842908d230ac2d585a722e61fa43f68fa90fa21fcc26080df267e2cf401f8481090a300c60c80790b1e2e8c0c38fb0889311241778c2b20aa2d9c3b082dd170d11265858c2b0bae169c2d48bed089211e40198549089e1c8c1e88c15180630343d88aa90e3a30641f5856517f2146455a444996162fb461585d708922cf460687c5180611ac5548c19155a142c99e4aa98bae15242d385790a0a0f345548ac309aa2aaa3e2cc0d167a175c307857908ee14142a483cd15862aa42e584d51fc1183e21e8c0d1832) (ReplayFast.packedGroup 6 0x37a241dc05d23cd208e5d291408b9f1c242e745a78502169a297c5d10a5d1e1678a800a85531744154476f82f64e623b1c5f51ce11d7e331881881a70f0c137888301a51a7e1b392b68d3b0c3c8f846978072208a315c62b07d5173e18e88fe8b7707cc82e45a78c263f02297c66d0a5d160e10b85ce8ac70c5c93444eb8836490a154c66d05510ba62c4858285cf140c27542e58be632ea151c1f724e109362e8801f204a204c44e422589221654233416b8b321232005c87500160854441889102d505be0b790d8840f43ec058906882d7085c10a816b2092223a005c217042a05ac824887500160d5c447400b912e0a5c00541c5a5de22a2062c0d10ee5002e0058355018a225a005c00b0532085c10a816b209222341b48868818b0a64005c217042a05ac824888f02d6002c062936b0e223f8c1ae8883072a17442e185cd0b920c9c190883f10f621cc43f885310ce030430f85a70ac5002e43a800b042e08540b590491106091c447400b801621d2062c88304de0a72005c217042a05ac824888f044a0a5c4308363044a220c14d8897107a22e4809861f038a1e8c34f869d0f0209e406380c5042a08446e882171cc2084c71982071cd231a42f685db00561d7c2dd800b0ede0a8c8774225803a004c05a82e5042208549868dd282d70894447824d02d6220c10a889084e70a6c4554225842e08541a481770d8a089413982e710c109ce10b8215069205dc3b1808f04e60894382816106961a5c12690ab212e07ec42742e78b0a22c2139c217042a0d240b08177109a1b14126822502d61e144418395003a084c0098895110e217c2d3858504e6210405a9381012641e467882e719f509ce3c28217042a0d240bb885f044a1b1444a85850b4e2134443834b0d2e09341098e45049a08547358785110609341128395042e09cc14d88990e061b0474682e910411d8e126816b05cb084410a92de849b08940b58785042e08541b8837b273a4de442f422582d61e1410b8215113608941ab836f11264de4432422582d6220c10b8211042a089444982471cc237441638e6c844b0894184816b0f0a226c10b8211042a0d240bb816110ca07dc1d087ab0eae09347308dd1058a4b740c7424d844a0c243c2889b042e08541a4817710ca07dc1d087ab0d8a22d42d3884d11160584126427185362302126c785113621940fb8883072a007c109801310b20484099811703a609c46ad422582d6220c3c2889b042e0854126824711261b141a4884d02ee22d40b0888b10ca169c0fb830b044a1eac1d0424d8f0a226c10b8213042a38cc7308e6505ca222c44288c3063a2162112c883072a085c1098215061639fc71f8e6505ce09c40e9416b8f0a21ac4408763044a216c7be87a30f321eac3ab81f702d621a43628873200621ba112c78511021d8c435870510ba21a442b830907461e8c3cc816b8d361c1441d8217042605ac4339241110a21c443e88510a7e3d0a0b5c883042e08441038213042a0a847308dd91c6e3a2c1988c73049a08947fc802b02d61d9242ec217042a4de23b1c86b042e085442e8373069205dc42d42e985d21d8a442c21704260c949bd47c98f9228b242ac855112d21769d0886a909b085c109821506960d2437592348f0b0a5c4418217042a4ebc3c2884d10ba4e14442886706ca22461238e6a90bb1e1442693af10ba084400e8215002602d4433837b25bd21364268857842e08447c0484d842e007c1088215002621346f48121270a4eaa426c785064e085c10a884d270a215c431c6531e25215e4418217042a22441508e61048e21f2426c217003e084400981211af6194c856886310ae045c6a14785909a4ebc44582990f0a23029d7c21704260c847ffc30105fe1b8c41cc1d707711e1642c81f9275e230c44180c11072224c3c2888090731c1c441861f072a085c10a86c506960d2445a869702c2169c41c478590b24ebc4618883048e3ffc3c28793054248ca9d7c217003e084c10a8013064e1c543e583b926f62164432812103aa222c08b8349061a4eac6be53ada482153a9d5d3ab06c20ddc43453ab91020d7444953a5803e004c093488391060a5445c829327494ea69938384a64b1c1499253a78e1e18ea9d2c84711062cf49d1c4b511594e861ad8868a73f07f496c539d90d6226c1b2888ca7370d6c7ca4b3d81b618c459e45638d4205bc0fc8707107106060c085629d133c346fe82c71d114e3638186bc9af7085c1088d7b1c011b160c1938c8d871b1436b86c2a7330a941a85397878641a405690a4a0030e0c8005395869a0d2430b8af4a72705dc9c2834f0c961b8415883210f954e4655089930b0a2a6a9bac50709ea3b528cdc5ed0bb6180a6cbc6f30dca1a3264dc6650bf5204e6cb8813261e4dd22f7c70523360e8a208cbfb083a1042029c5ef00a51046215841119353c8627f84e91e41139627d84f909ca3c9a9c7c57f0b162bb29c6c217042a1acc1a8538183ee07d4420531d8aee15c435385a28c1f183c41a48a5a0d206e2330c1fb263a1f621e1d3810786229209ec66102794e2e389868ea65319a41825079818241e4994538986fa1f2a9c3c6690d1d206e32a83191035470601691c09ea311ac7a8530b9de211ac77d4fb383f23eca38fc71f00d135ae0fd92d8878b1c2418e930a827b131c09e43c38786))))) (q (q (q (ReplayFast.packedGroup 6 0x13460d8baf0a1a2d7c080912700962cda286cc1705ba2dfa263c4c70a1a2e342888be28a5f139c393451185ae07ac5de8b6d0202013460d912717b1143628681eb1756131c5b982dd169e04040268c1b0096449c597450d898e07ac0268c1b05b20b6c5b78b430202012c8938b24898b13148cb813a898f090407044758202450a198c01b04b503860708bd083d70cc416082bf009a306c0f58b6900962cac5924331866211d407082c917a911d61988111053e09042864331866211d45b4448981ce45f223ac04d20a6306a198cb4f009a306c0258b2b165d0396463830b119103862638c2501ca07ac16a851101c211d40c58bf1081a13243dc873306120cc42448b1c8a23131c0f582bb05aa039461285af0b5a2ef48c8818b207a2fc458e83d587aa2002263c04d1836131c2888b8d059e414c5b9451185a630b2263c4c7171a0b545a144c785a20b4c5b64489805201a44218c0486632f541988b6c88871cec04e4331829a2c720f2c30d144104ee2d685af0a1a46445938b5a827318fc3208b7d235e2dba08fc7cf12c104560278892818723fc562404d9822013408a80c315b904562d6938f022a15f44d341158b5a4e3c4d040c3809a266c2d68488809b01340618c0918460b7416a8b7b04822f02061cc2301861bbc2bc81e503ba19ec0dd80b30a2216fc7d08b8881870b74616404d809a2f7c21e857903ca077433d81bb0b5a2b543f385af0b5a136c8768bee809b308c2d6811f009a15f408d8968809b308c08f86ef0af207940ee867b037602c40478b2d009a030c08d896e81870e0c08d8948809b0d4c2d685b1027207f40268ac9159e0e0416882c514b23f741d0404d89fa1be42d785ad096a01345708ae910361fbc575404d8966030c1df85a50abe110c0fe838f006a0824168811502360e843d5874103a603ac026871e8273046c466411f8b5a2b5408f8c230dde15e40f281dd0cf606ec0588b2d0aba157c1a9890515ba0b4416283810706296c53a833103fa43f41d0411f984600d410483bf0dde15e40f281dd0cf606ec05880b30156131c59681870b5e16942d685b1120a2b1456a8ad105a21564221855f0a5e29d43928135027604e43a1811e8a5f16bc56885ad15aa0df452d879d146e0c84297902f1789308e33d8b6897bf19ec5b48509185919ee072867a966b003c00d81268cf72cd459685ad15aa06c426391970cf51c961c780c3264a07f43924b35a32e2cb40d8811100962cd42778b4097b3012c5a044c7898e27a48e5857d0dde15e437c81dd03ca16c40dd80b111ba27944fb84b5274e27ca263cb2d022206c48cb84c700962cd2263c5af0b5a27bc4f884c713d12cb6611857903ba07940de91970dde43ec5ef8bd918d22cb44f4837715b931a62d689f106ee2bb2596c5b10afa2b3c48884b5165a2bc25efcc2318d230b435c8bde98d316bc2d68ae715da131c56e4c238af2469259fc4b5158929be1888a2e8cf72cfc3f391bf0cf62e224aec95d14de0c6c4a24c05809e11d25f7d197235e308a5d9c29b10452d265a48ab88ddf2ecc5f786ef180930462bc91b0980b2774536895b03f616bc55b836911322ab2377cbef0b5a2ae43778b49957e15f455646ef8af21bbc8004b2798220b745be450d8a1a2db45a182c7169114362868b2697df2fbc6024bbf801a2efa605c5d70bb62e32602c46d18092fbe2d685b11fda46dc5f7847d167d2ece2d68bb31336265c2bd89a0976716b47fa82e915592e961f083df001a16f42014b298186427241cc71510722c2a586cb0d05ba1102561d16919a928b669c82611cf923fe25a8ad89173151456648af83563ec2456cd65224114a629481410a55225e24191d89113060c359918d069a44ac0e184cc90f309e436d9090825710145c740138256004c38b86e10e1e1e12009c8350025218666e8d13058e33e2353c6a7240d211e7fc87650ece0cbe7d1872122d60b8c8a9412ba5ae002c441826f003d04a69208328803f0eac14e4013802623fc45c8299112d004e47f88b9115a004c0058847003e0e0444181fd06a617442e185cd0b9221e44478247145a468436b87090f0604ac3cd8885065e0a84444401f873e1fcc3c24013908e007400980b510c2085c00f8211002604a443a88af012604746664a2d80160d4c441824721f20e9a47fd3a3108d22d62ca81791169230e4f4892d0a7227ba460c05b1765065e2c28196916b07fc7ed48b19c020b246ec48ab81b2008a294c529195219ac15844d181ee1342454c6a70d99227603e928691371bcc372868e9133046c18b8539026a48b41d04895815203c2303c0432229181630385b30c09224e0149154878717c498d41819f56461209ec181027901ae1e1806a889f0f0c227417d878605f2448c3c3158522361e190a691170f0c852488787864c8a440c3c3210921fe1e1903e90fb0f0c966487b87864a8a439c3c3165121c61e18c0a90df0f0c878486b87863f7a434c3c32089219e1e18ffa90cb0f0c7f446a387861a8a42fc3c31f3121761e18f9a80470f0c01145d38786174a42dc2170422084c42d8dcd058a38f242dc2170422084c16e8dc690b3085c10882131ac634ea42bc41f2689214e71a826119e905760fd815c844b089424548518cce152c8c4484f83c64df2426c54f08712106382939a907f13ec790483d86a6) (ReplayFast.packedGroup 6 0x3ebe0cf85ff0df2003405b4fab8096101a7cfc33f04ad3e6e2da902488ab11543b94dc7949a371c5144f9984aa095c00785bf1f413dfe98b8fb4910f0c9c4434d2b9a5619fc69747e78e2a1f9a7bcc49d0df13d3e02584049e8707fc0dd4f218dd60cec1834f15899216c25aecb5d05613bd60a78c8a9a171b1c6854ed397ce076455285c50b613af6375833b06053a6e19b8fbc9d1730040f84e6d9cda10d2648cdf519223612738ccbd1e5a109c7b44e6d8876152c9564e6b8e1a16ba294c1c30a5139a6283881e9ccb207c2858a489aeb043c01141e583ca2522596cf7f0cde174a489cd75165a244c7134e619da615526f4cde914e938ce29c89069c0f0fdc2fd4de9929214e453c4a7b8afa29ea587cb0f00d1374601e918e9b8f0bac54f48ad8bae19fc4564db385560d4435984da97c72f8c62881511979368680891d49b3337046ce842718a134a627a850b1a5136562da8cd1820e4092667cccf19ae13cc6684d0b8d92125a518cd0b0cfa343a50fca31143d11ce2398da6943f0c5450f4d93835e08126c0d109237935f66be85070a123b2a6becec50a163b826bdc5051b0535961e18402989331246cd8c4f081e3682624cd65084e10346244d65988e106c6c94d638ce219b42e94b7996f223326adc17d0ae9351e28f8e48999b2fdc05b81490bfd32ee30a84968d0f15143434c91858a3a0a639c5011e5931a66ed8195084e2e4a622c01b02912eae28881a703362eaa616c33d0709309619e81f0984707840f380d326023fba60dc32917bf1a24345849697b32f7c0aa8bd88a4f016c2934c1781060372602cc05182e3c443408f04982f19fc3418f08982321742004c0b9822302c64a4c119816105477a4c0b882610b46484887910e1a3a604cd851916053c76d4c059d7a3ae433e8eb4980717ec3514c01886a148421d4bfd9f5a34925f8c07f272a09525f7c07d01692f8e0aa814d1b6d2f7e622815119252f660a68d8a97ab32049688eb497a301f492b4bcf8446087c0f8885f0b612f1638686cc978307840ec81bc977b1bac370868e975f2ebc62c842d1c0d2ebe20f842118c11e560d681a103e1138e016804f09c5016603f8059218d16ce20d922689c7019c8e1872b0b663002267c7952101016603f84cf034a01642714bab829207c25cdcebd05ba35f2263c887098d2e4602785ed16452e3616a8e00971317fc05b4b818e26402458b84c90471234e0808022919703bc07681f0918b232c08d811d1189232e465811711a52dfe67685db1a692df63868b7b8d461b2a259c4b311b92dde42e853096e705f42b94b6f85a20b547134b6d820a0522259c9d5096627925b4c33903092d7e0188fbf013d2d1e42e852a813f00c404f420d968e083439a4ac3958634e25adc2dd1e112d4e28982b0896312c44cc4b519c2234841308e72969f1854233456d8ada213a5a1cacf096624425a0c44f0ae92cde418906123212cbe1328d2c88b305f422c808c965b35d416e82c51d4505fe0bf817b00452c9e39086048a4f149c85b4a3186220c745184b25827e043a58ec86f01e10d2e74d834a962707fc2864b0181ce3262458d36f1162350a57ec30d21052bde81c848a95d70cdc41844898b161222570c6510b161b0a54cc0d3051d2a2613e912a91ff016402a81f091cf014420d88e691fb175c7cf48e7829a00a403448c9868607c2463c4ad13c923062ee905090d706640f848678a5a0504093484397c20b1c5d4481f903e210c6d985051b29210e27684ef1b3d207e6cc8dbe903744f41928fbc902f021c0f847e78cd2351a3e7c20102ee0df40dc476d88c6118430a85728ea307c444585ac8d27199c2a586928e87052c0c747258e4a1d0c0aa814f1a811d0e62b8151187d1c969758c5e8097012c46043c380960f0a37ec04b265d1be602590e68deb012c86246ef80962f3a373c04b1b0119ee0258c028c8f012c7a7464580962c4a320c04b153118fe0258b808bff012c94b45b5809619122d8c04b1ef116be02593348b5b012c7d745a580962e422afc04b22c1144e02586468a23012c881450d8096239a271c04b10d5041e025810689a3012c84f44cf8096207a1f3c04b07cd1326025902c898f012c43344c580961db224bc04b0df907c602581f089131c04927444b83ee0dac3a882a283df012c32284e283d7012c460840283bb44ac830413b8b6a112a09cceff157903de3b387212291038657a804d8b7e0882025c0e10482131c0268c1b20a6131c1a9813b092e07ac5c68b43009619d46128c0b03ba205c07b84f715ee04e420981ef098a2dda0f7c04d183616c48dd8a89092a2dea0eec67509ee013460d81ef03ba16c42648b77238a46ec5928b0101e212245bd44c98812205c07b84f715ee04e4262c4c90f621ed43d987d710221c8426884cf0cb617fc28987030d3201342d286371fe1012e818804a83d707ac16e8b6883d7013460d81eb237630248e28b41092e04ec0f781dd0b62144407888fc83d707ac612849716da131481e84c90f661c8458e8817009616bc8c99144892f012c26284c701c216bc2d88b890a1a39245cd8c2516d2144440b82dd092e07ac81e88010f621ecc7d1872122d645141d5855d85c6448a286cb5305ba2ff2025c50d0095144658e82dd15f9143637385af0dea1a3457241eb97e20b745a8404b83d6)) (q (ReplayFast.packedGroup 6 0x1c543e54e6390e612821acc99b14ea0d6452d4d3da5b20ea491c8aee80db34f403682c505ba398a523c2651a6915a6248848b0ad22d3a258d2a3022e12c21b0ca4706c22a025f4c2c51c752ad655a8be8a05312ec8145207a67a23a25bcd20716f12fa65f48f3296532aa45945111a2224b92567caf1122212d45674a35826628d2601cddd1606300a531cd3914c633b2174c2e913354b6e2568ac4a5a3267c29c891a9dd30cfc1c34919823a046c48c4e0ba51618ea702d2d11559380e178833903e113a67058e0509d2380a458c4ff09d23ba241ec83d11614b4655b853912b54ab631892aca59b0fcc22985d297cf077c5f34b2987521e8c3c088fb14122ca455341a3835e068c0f846ab896e1aaa8eac1ab033e07c28dbc39b1bbe43827f4c6f31fd14696565854ea1770acc935863e9c2f008c6efc105236d375670386a2949318942fd481f9492207c28491d480db01b46ea447388e633526a4cd491c2e0b246ef445f9976117a6b9cd730b9642ea2b6c56d2349427e0848105213e0aba95cccbb08c94ade386868ea54b488c18b92a29977184465d52a3a57225aa0adc11702b54a5e308861517bd03e68cd85db01f14a1e37980c5268d49ee93d912a90274094409527fa53244dc24b425d8686097415a4af78b8a16fc2e58af6a4f744247d6527191f62a9c25a8abaa4db1bac370868ca4d31bcc376864f10e5495e2768f5aa49f176c05044b1932612c44d14a59896a2962921c873094d464e37684a68d3f07cc08c858b0d3d2f9e0eb81b880b32f9c02c4891801622426e9c41b1ba53b4e1448ed2982349b460848958196225283ac64b2325384e01f8e1290b704fc83a4839864620e242cc85b10b11d8e02d8762a46b0a6c00945658aca11fc2df846500361704270474d866e17042df92a504b5132611184c887270e4c3a64ad783f62b5a916c37d27250f162a283c4a44f49fc6545207895e3bfc4af853f158d480e2c389a6a3ff16344cd51f185ae0b646c35105a20a03725fec46917f9479e892912b0a1a06b424351cb88d63b428e2d1cb1dbd40be14d8013205d15ae2b5848aa37f46fc1b691c49bc70b641618de2a3c70c0c930885e9ac7358c10982fea3ab13c47348f26a39711dc76451c586f226328dfc9a706d62a02737ca6d132e29547378abca36340ac2bb4881a4c2220253bc31b14ed258e18c831712c5429685291b108f6341249cc96d128224e44b741e583ca46f618b830b127529be537895aa37728a44a9831114c946de08481f0a3634294762458d8b12163456e4be5855a2f941574b9d973a362c6fd82c51d0d29165228adca35f28544fd8a1305d627fa6e3cdc7154129e64a4853d14f1413642e852ca05f21a48174a4994923994826881ea34b041c37a5197925a27d418e89cc965b2cb424b47f583f60db43fa46d18e1e1b427f3cfe7042e0d424bec97d1399299e01d8a66a3270cec1575191814e02b40115127a24e2732589c38d16260e1a494c92913a946164f4892d0a8627528bec6a9126d45de1ad89bc9e0b07fc05880f092fb0db41b5897c9927324c2168f04a2d3142c27b8ee8a2c31c241d1515587ae10d28a9d3a90719450e87b84df0d65132610f84c8a283067c4654f4f87863d3a5ddc63b106a2eea891d06922461232893c9f7125a27d44f4927b12f1448e8958350913307ec44c51038d66008426e50fd8afa27c2849c7050d7a424c7c750fb82fa15c2046c1df011a217a878c00b272e06f2877c0a7015a439a635d2f1175e097c63550ed89be204a873c39b10be008c0f88109060d43668348f429f5741a40ed8ff71f55431655c8aad0afe265a737c7091cdd42de43e92caa15b30042a750a78a9e10ea337c66f0bf5381e3378e06a14b11dc23c8d0ca13f0e640f8509d809639b40f550918e1e18ec37686cc98df31bc631508b8dd21bec31d4a7194e2372a842c5ed23fe45aa73bc5db172131be73b8c6ea107217401f8c0090a7214c6e550798dc645da82ec5c5080d414601c90bea0930dc48114dd38bb6374a822c4c51eed40fe0cf83390711374e015922694af4b7c52b826304ca374a2b5c4670ad612427eecfdd1e9610b46574fdd882610546624fbf88424b6a73bc25f192d38d69738e76965f399c12f8eba94e338d412f8e449487185c12b4053877a014a515c617092d287e7838b2f1c4928761328d1093730e641a18fdc867b3aec1318e6685ef0bdc1cd8f9f067a3efa17bc39b04ae19ec30b82f691930e6c0a388c91f7925662e2825892ab26e4521836514e124de38786cc862725644aa89370626250a4c8c36906ea0ddc4c84959943a0c4418e8a2a92730bac49d48f992b223e449c894491f3287c47c503d83ce1dca6b1cd63060532860a6850b0a123282661c14d1986141c6535031866e0abc2e58b18947f0c3451f502f8c36174a816c08704b53f9e2e982ab10dd32de65b93211fcd404e4998a0f142540264098960a003422c9c78ad49ff72e546ed819523c62e546ed840f0329227601d889c9feb4d447de4ff18d5a0d427f4c6eb1fd13096612867a9fdb17dc347866904712236053888c9f3f185c7cf4fe98c36358a7efd23712d53f760f8810516a51ace3599202999b06ac66646938e2a1a4a7edc5ff017505ee0bd81f1020a0d42622c01518893f0697a8dda9f7f07c417bc2f7092d) (q (ReplayFast.packedGroup 6 0x2dc220ec42b083a10a46514d9f835206740f8432386461552671d2411bc63ed262ec2d705b2367a2f7cc5d01ce338a1adc35b0bdd2bfe0738afe8f1f17b43c74f35a1ba252c325c64b117d0d1e0f8834725b93cc642f83069e4714649a84dd58dda37522dac5b52055139e7b18f2289cb13942734f239e4613bc79c4f299ee23cc42798f5c9e3f3edc60f44e589ca3ca42828f1e9e53139492b8f2e86c30d841b6835514c10ba617490c4907f3ed457244e79e5220fc79a84e71ec11626862857b0b122682784c1790ae129ee53d8a809d4f269c2be89a09d4747fc5564e898d521bf2743cddf16a5378e95f918d106131566f18e88858731941618c549c5f354416d8e2e9c57136c93593509bc7378c71582bf1d4d37867438ea305863782751cea3057e389a743cf091d0e0b1c6fd4b2d9346235425a89988def1bac37986f71659401684f82b08f3b1e7456e4f1f89de3c7a3ceca3715a2296c3ce8ad49fcb088c10f81ad034223fc4d946158c2a3f9278cc1a5171126ce0d681a10df10c3e187830d063626ca70dd0051949293e1b1837b149d27864f0831b1249370e16a8d189a53370c8258daf09e6366a68cd1f71c363c6420d8f38868b266c04989048663185c1a283310c8d333e6678d291a323472810c1e103da3d3a747c04f0bda4082340c6810d0634da55fd35d157d2fce4258bf30ba535be74782d5057a35ba747cd9105763a3a351c6a30d99205e0418816a3d33ddc8e7c011239d471e5528c24a37b040431f510586720bfa856c4df15813ae62a68d650a613a2e00b80dd1bbd3746334938a9aff226c3f7404d809a226c3f7804c9afb068c2d14ccd817202dc00a8ccc94df29bc53646b99dca1ae476f482b8e0a20aa6bdc9f715020d5c5304b218f8a166a1b3c97306ce26da497c14516410c3e48f830f125d320616c8eca9643036495e41818302471a53ccd7d1afe35ec6c34a2ba25a28ac58c404d809a15545908a791ce12c86590804d05321b42590c04d14f24ad249bc08508c91b4694f8a64811b079c0464089811232044a4408986360c5c53f404d809a0a644be843a809b0224026900e8c171aa41c240898532182c026843b086a1b444ae8295255610ec14d80888da3182c49b863508122c848de870f0da218ec0da8b029643102431a81250da124de21a843b25560a5421d82990c160a6c02680898922364c21a908b01121c3c1c6854f18020fe488281a291f30a54895460b809a10ec14c82950c1623e449b897d965224d249bd00f067a277247cc8f9087612442a78599242e24d43f988bf067a270475d48f9886a10ec955843b126e1c3c590897d11f2168c55a48f991f22ca690b854e96430a6c102843520f2422c21d897d1642012c8828dd09643077c182893492fb0cf44be8eba926f0a6c1029079211618ec31189370112257455a8d25164249fc9a580851d15022631d862309162ca4044856a965310d4845829b2696012c600910503e124de3f9833d1d7624dc4be460b84860a5414c8435087601348958d250916182c4ae92ab0dfe44ac2458d25048a2ca271fc04123452ca614d8b292689182e14a87f30c764b7c93c800f002a006c0438e0b069a485c3054dd1a15a07c26b6c2c305b635b2026c29b048600f402691e905324b0414a908b086a374471f804b0bfe07c437c80b7093a121a71fd0ad0875374614d92c1007a47a421a804b036e4d34600928b274e0e32640c31912d9013621d804d0a9e0a644aad2171269013602690a68bf71bac2fd46d19dc63b247209317217d01361218299052a0132238cec91dbe11c4768404d807a102414d80130c6a10ec84587f3086a30041fc851907e24d34445804d0df237449be81ad117e3204368895513b9320675c8c811d5e38fc01690be809b0a6c009803d21164d343f99105015621940d68487183e0134233534d840a4d5a9a5c63b086a012c94551bd95623b9258bc1f5119929e6299829926964d342a09189162e199c8de8a7914c94df68079039007a44629a5d34d269614cc9be91890cce2a5a9bed34d0a814d5e2ff8446a69b14cc21d5131836a2872810d0210c010ad615a913126994d2e9a58ec7085e320a9a5c423084a3222761d34b1d85310e64682dd18854d462da84da9dfb3bf416982bd18a93bf663f82b918c93bae7848eeb09e63bf29a2d20714d94cf602e8880a39700342024a97952e2a3a81cd1cb1d9137ae7578c411bd5249e25a892689a340e42689016a66b34447648ee31c8227446454eb5836602e21ffd33107fd37c675a8df0a65f0ec47cf849680bf0fe402f51079c4e38842778e188adb15b40f84401836202e21ffd21707fe10042fa830493a3458c8838771012a2742992d1630daa23f25bcc63116f138d671a8e249c1b317c20d8e0c96f3036c14748f796f223da991c2ef09154c8621b853aa63717647715317805a00dc621530da0c24afa19ec33d1a21431e7bb860d01fe03f446590c6965f2cbc6fa4a1d9d7628746fa4f9787620ebc7cf8b1f24f23e5c24b82fd18494c066ef82b4a5df01fc05d52eb87b202bc0234d138102121a29ac53512c1065e3818196946328c468952e783622daa972c07f25bf0a049464edd90e603122c2c58512110426084834e9d6b4d5c6fd82cf1c4d2e6e5cd8dea9be337c475a82d91db94b766ef82b2a5b3) (ReplayFast.packedGroup 6 0x41760a78d529f2321748ad4ee7819a034482e933699ef33dc7c88ee6a1a7153c957855499a314746684e75a1ca254a039c07500e639d21dec3bd00a248c27ecd0d322d5159e2cd920b099a159c7ec81c30b4e0d42939cd970d1a2d4c00b9346a4d71a9c5a786caa41732ec99b45fba4ea17ea8ebd1d70c052dc68959304964343cc59044e9a4162dc4274523b8db21a12816d02d051d461e55291870cf52e2e10f8b1b0e962e2a905d2bd09d12a4654892f3150542e692090b9080d253e710894f2609469e36483aca1cf4c0c57750598b3a2ad2565cacb1f793d3657a8bf10b9640127a2cb0d1d5a38c41628dc49b07084c02e802298ff0a4c92a4a4fa2b6293a5ccca75158a2b644cd8a0d21f24162551cec526ea360a043c087068645fc96e46f78dee14c2527d27321cd276691c8aa293872e6479b85d71e750b0e16182bf05b231fa4b9c99512e60dac4e1499586d20dd44c549859e6e10b4652436786ce293c4ca836513090d9e1b389d89d430a5c1c64e9785363a5a74fd18307c6103c5a84e9da34e44ec16c920a9d2f3fdc255447d9a6a3cdc23e8f6e9c473c3c6e082db1ee9316e0248022981b0f8c78e8c0d230515a6245856922560d3a20bc41718b5388678e918308362d42707c261158532c67168c798bb6175c7184c7798fa318c1638cc8882f105c658841918ed316e7a28c5b1c42388a62dcc5b058e31e420d8e968d5f3d5470a82c71d3915be87b901704b61abc2b74cb1a476331a63bce0f1e9a0b1c74c4417882e10bc62d8c77058e32c2710c2c71d41383674f8f67058e388262dce0d085e105c62d524393ba231c4f94c4f998e313c16e8c6084bb07c46ef825ca3632aa48d881f911d1043e0f3810f11552c5e0f98b16a44b44ac52b4f79977e06ac7bc91d4a3ff3f6417987c4a3632aa44a4508f839e03aa479c0c111e517ee36685fb0d4529ce3128e068a5332a4294492b817206b45c442f59256153c19482f50a61272e91289f493930fc473149b591d229cc53e49af864a153a09ec9c9135e272c09e89b49f1f25845688add146e423c7c75097903e070c26d883d22860e1a734c9051cd22ab278cc371212d2d4e8ff8b528b032b742c08ad48edb02e401d8f188ae31db42b8516d833604820a1c6f324820c1c0a1928aa16701ec06e504389e23b02697cacf0ca2030a569cad32241317e65f8c79058e317a67fcd2f19fe0b1c6735019899208e2800c43109450236334808c9aeb222c6ba4f2983fa410c0754ea7920a39a62578ac4982f049c88a92c685130a2460b4aeda0023a9a273c4e71e5128ce1f99242908f176c4234587896a28ca2bdc57b0b0e2bb2640c2cb190112a6254926a84bb021c12e4e659cca15e47344db389be36ca06cc0d9216518b61be901887f718b41fd4ffd8e0a3ff284ec37f22d93b4e0f08ed2851b184c14648d3842e234a138c271002522ce009829b116509ce1398012914f004c14d88a68df71bec84e5103889e46c27f3c1e11fcd43be0ff90ee996f170465b50f183fe43c2661c4df220532866508cc2910f1c544434bcf84262f3a849c36d212539961e58e649cd30f2c7344da1861236826d9c10b1b653a9e753899aa6db0b4c757535da5be4aaa061c0c3120940ae318925708a92d065a085c120554d5e5cd8fa51f01495e1fa9256a69b27cc46e84b513c94c1e8b1804f01ce4c1a9a5c231051d25de4bb81e706694c5e11f8b7905394c3696f84968f8f1f1c2a741098562042415752ffa5fe0dd41b589cca5ff25e41b4898ca58f03f42984ecb9f1a3b2a960cfbd0a9d02360468302a57b13fc97f52ab8662125a6b7cd6f13b94086810829ca54308b414e428d851a2a928f8c2870539364601d8bf7024d35be46e84bb13e5350e21d8d319b9e153a5cdcb9b171b347c6988b8d1a8534c616782cd1aa92e6e5cd91f11bee0b6c6a046f78dc61bda68fc2d105960b4c6c84ce98472090a61ccd6f25411fc668f8d3119d21fc461c4da9846a0c1266bcda908de335a94fc2350485495621a913d048536e66ef82ac96b72d6c6dc92551a99324e64a8c92a0433fbc724828e9bf707648104c95885210ac64a4d8d9b1a37f416e8f0c9b170fcc31684a096032c0468b4b5b9b162d6c6fd527f8ee6128c3168404987b4c344184c2f986230bc16e8c3c9b7f4db46df4f15a0ea4a4478a527190e61dca935c4a1094601549445195972610b40ca4f579b6a3d9c27b8f56968346540bc8b409e8b3d1465f456d86523ed429d451b8a3a146c2b64adf8bb22b7a7b1c3291ec64b1c2a752579156129a6c4cd8905ba3bca8ffc399055941363068f9d2099115601188ab08a90eb61d68718a3ef0b74624440d881a31da713ce27083e1084663492b8a9e24ac19450c58106427e02b80dca09708044485029920a24442be8908916322c49bf4ffb85c60ca22b1c70b0ac516260168037187d0ba62c482e89f833f047fd4b41a05646542e38b409f6f146426f4f718a323922267c4cf21a9240e48192709ec70c94094c1290a9d3d860f081d903713d762a289329ce32cd4093885f02020c1a427c41d1ce10d1e17882f3068e213c0f84e27994e10b479c4a73896a29ca70cc8cd12be12d44b54903a052240c256890c9947126c21a48ab81aa22aa337c055094d191e6ef864687f70fec3374b719c3213cc71348439086)))) (q (q (ReplayFast.packedGroup 6 0xe1c755861b05560a7c12788c313de133c4d842718cea0d4c01780df1bca10e419b854b22e627bc4f4892d11322732036d2cb1626034406681d9070e0a6c0c4928f0b7a17142e383e5238e0044158806d232a2a3c95189d5023607167078d52831319d4965802f01be37940e19075066e45cc8c289d519561a243458eb88307011c33a838d21b24b2c58980d1019a07641c390690312060c9a381c508761a2c2b341c5a5962c4c0ec8e968313011c33a838d21b24b2c58980d1019a0c240c19347174a10c4936868d0dfe06240e1852d22c9062614d92cb162603441a98eab2256244c0ca8245193a4a6c0a783a30f461e045538b0d19ad060e14d92cb162603441c3802f01be379419b9173248503ee0048bfe808f0e3486c92cb1626034406680cb03b20e1c834829b01be0ca47908785030622d48d38189163a011c1ec847f0aaa15046b280fb195232ac4ea8337129d06261528b25248238aa0c1c38725960ca479087851626034406680cb03b2037c0c18047163a0a943b7912b01f5060e14d838725960ca4790838d21b22c4c06880cd234e060c85c8d6505e60cdc218920b2486327478e9183260a053c8fd92e119ae12b433e8acc83070a6c9658b1301a207641c3802f01be490c74b84390252153c19b850f251503ee1c38f21005e3aac85c9195032a09645ca860900a2019c3958a630d5e3ea4237914c80d709040c181ff00d60a4c07680fb04e2002c07680a7015a217c3ca86d281f703b4149823f052e060c03586b5014e02b405881ff0482037c1a981b70702450489281c50cea0c943868db9031232e48ca81951726376c139843b180210d43448149020e288c40f92b91002451c3d887b50f66013c3eb88110e4216dc6df8e511c7a03ec72942738cea0a6c06f92d50696149c1398818869706546ed802d172632e47e08b9523da226440e42738a4215320c4c0ed070207fc6dc81b7015a02c4139834b172606548ca867501be1eec5ca85d522ce2c0c6ee8de50ffe0fac30a802b00521c746a481891a750d2e21882f7a4da3772139c1b7033e02c40ff935e838b0ca442f82f11106223c036824710e901ae0c181ff04820a5c14980ed00d607141928271907a36e480281770d5a3d341a7421597e205dc89241c5801603b414d80b1014e02b40ff832910be1e5428681c5107a20c496e881f0b9626ec67b89da838b20f448092dc80d703b414982970306029c05680b103fe0904184829b162606dc0358325038a085410b81c31bbe3c7c42e881f029218ac21a8b8f15210856184806b038a03b405380b1053608547cf925b203a306c7c84215870e06dc0cf80ed16260a6c0588ff10d620d2c3598fe10dda49b4062853309564a6c21a8c0107d2425c7c741c581da02b405881ff042a07144809004842b46d457a41c58cea03b4589812d070e067c1a9829b0162037c358834b0d663f84376926d018a14cc0ca84ab193a4a6c21881fb1bca0e84014874880d70e1c0768b1306a6029c05680b105360ca442f85c90b9a170c2e887850d8a01ac37680c510aa4a6c0e2827304e2242c459418384823a8410a8183064a1c3407680ef24ea3a1c41e4183842a002c7508241052e08fc07680ef065220f40438ddf05e20bcc46585ff030602bc0118a4f05ee2d6c6718ae485ef153c1fc855485eb12143694183907a0ca417885ff02c2023c14d80bb007e060c427843b13264b541f78a8513b2093423b90aa83070ca417885ff017600fc047829b05ea060c2a782f707de10d41f8929b06d2490a1f7d2d506d60da4535899285ef16741748d8c85eb058419482f300160a6c41892dd0b8e170417a85550a9e1a8c36983f10dfe15e494d92cf21564a9c737424d9b1237e210acea104820c241a98215052e0c9438683850d520a4c07680ef049a085c19c8ddf200a232c5a9875f05ee02a405792fd10fe217402583ee85ef1d7c299812d0b821c34047928316da1b2c97d854b0a4215e45c78e751325093607780ed070a1aa4386824d1032199c42c92fd05ed21661c291e5007e0bde427843b152e244a126c3850d521c345ef925b201a4c9c03e824d015e4bf465c84690cea037c17b8409032a2e4c6ed83cf238617b4024885900450bde65c80df232a06546ed88a118b6470a126c3850d522f7c92d86b30e1a167436542159d42090414b823f052603b407783850652380c1949241070a1aa40949337042a1b8c379898905ee1214241884f087617941268fe8842b0c1c931821510f94cde1c291e5007e10ec29d8912a3cb479499b537d80fe407299bc0bb00fe4c9a750c297237e3a84981c24126b141de11f8128917322e45624f91887612aa6a8c36f253534b605888a498c30fe47c848a583fe2292296cee7243e14b2535ca6b13b92ae6246912b155d2ace630814f1aa1169e7cf85a7092d2abe8c1842d1e3902f62f880bc94d712dc4f94a558536490a528c29b24860fc48664a09a60a277423d8d2c940f295455c8a0920ee27720a4c05b0291276e55989db14d62abc503931314a14bce3858ad6a57b2f9c33d8be70a19021e1788086a55f49040a38087810e07c28b9ce2116a23c748b99182a3ef47dc68c4de5972a06545c98de522e717ac028806718f245ca553caa7234228220eec1dd0d654a2e5a88f1d09d6460a918c6671031456e56691a11425) (ReplayFast.packedGroup 6 0x11c021818903fe06fc0788583019641a41498297070e09cc9368351236a0962139c06d008e06240ff81bf217a41a40da824105264b2c33a829b01be1a2c344924326be169c8c18431041b45cc015802719d906fe023818903fe03b42628af8831b019c6939166826302c4863406d852e04c40368047053608fc1498241024a2cd47e8908920d2063482985990e3206fc08088d32176010c2b441bf865249040948ae51bc1063619492cb024a42247e88491091a010c89591a3248204a485c8ae5087232ac98289d4826301b405890c7008d01b6036804704820a4c11f829720d24b2c14d818903fe42f42d280f1019604c40df818d041a165c2308d25157a2ab4921929b0caa0da4789420d86520a6c38c859b14aa295c94691ff04a90636194804321fe234c85c8129087104c6036818903fe03c406590692596169485e82970652011c1208293047e044414d80df06a606d40c68cb9156a08341c08b031312095418391bd04e6490c64e929b0dfe0f8c8c192e115ae04c48e1420d836a4b2c14b823f05260ca40ff80f10196063455a8353217a0444184829b15623a5c94d8abd087645840948d010f4d06360da804311a60c1c37589891d56467c12c4189824a011a0c1c25904aa185c8d6412f8c2e0962036c12f0016011c01d8b6b113a029c14b806d1195056e53589d4825f4b9c023406d90be0ca2035c70d24ea3a245e2404780d6011c14b8241114a4bfc9ac4047808e01ac0c4806d0b324362036c189048201ac14b823f008e4b2c1c2812f0a66056c1f7843b031a164c03688190cce4b444cd415b848201ac14b823f02b610240238293025e14cc0c4818308760f5c21c83850d5211a41a99069259600bc184829b01be0634364859308fe0f0c03683251b2e20640628667250e49cc6f4804900320d440ca8067098e0914395860917322b0c3578fa908960244226406d8a660ca40368ae4831b0f5c29986a9091a3774138832915ca0a9c1528fb5244e115c27041838a66494c91888c282b704bc023806b048214cc14b92cb02b6110c54b92310a81056e0c1919513a904be14b812f131a0a5c7bd835306120e843d38745025e246c184899b02361f646e281330caa0b7a097c12f052e011c7bd818906a6252408b83091b8a29d432a8a7f064a1c3451086a720f904be120806b052e08fc149804706120d2c0c48f7b06a60e843d187810f561d5c3d3878d0e8a10241c286a908d241a401780df025e056c4b09003023a25a46e285930caa37744b6415b86a6045c0ad91dd0fb2072c098813321d2019c2bc872b091a3e8c895818c825f0a6c06f8877135a24b44f980a50c3e47743858ad7039e04c4097820c86970624120806b06950b7e4d28325130506361a99153031a0a7c8b58d5705bd06360c68d6704c2334a1a5c29705260c241a583ef9326110c4bc434b9ef60d4c017834b088629944a9811705362a7444f88a308d2037c1d087a70f561d143ab87a107de124c26091dd25e61f340489318888746548d58aae87df0a6c06f92a300e6056c8ee87d90122072c09790e90af2123455c843d113e281454583bd09310d2e14d89d5139a24b44f9870b11da045c2168dc0838b4aec56b4189848201ac14b834b0526011c1a992cb005e0c2414d81c503fe436485e838101e2165c9218c9d253619ec06581fb0742460c23087a30f320fbc0a78189140d0fbe149823f052e037c9828a071a4a10c47b1867522e50716120806b052e08fc1a58293008e41a496581c507de14cc21c84430a664b2c14d8ac301324a9c48d80d120b6267c29c899a888714cc7bd835306120a6c9218a5101a2416c1928d97018a44ac8a9829f139a27bc51d89b087df0d4c1f784430a5a00bc14d80df254e246c4c680d109622b0c23c85268a5b2dc45b345279a4a44ac1f144b1886240044cd912b11324a2a1f7c29b24860fbc2bc897905362734496856313e50fbe1c286a925962c0c1388ab507d646ac2188e2514123d9c16e8db4838b011c0358297048208fc1498f7b06960d4c96583ef132e12c42998309038a034482d8e04838b0a6c64e929b022e0e843d18781038a2a9a267c14f0cfa3712258c5330536490c46180d120b50fbe1c28f7b06a600bc18483ef132e12c42bc829b157629b42b1895a89631aa49658b031bba1b2c13886ff23564c1425891f30a9d12c6982802f0536037c64e929b157a045c92f85cf1b8a04c49458655086230321f7c29b01be25d44e2886d124a26ac4ef83a10e16187c3d387ab0f46497c3a287570f02073c098812f23ba0836106827886970904035834b052e0a6c1f78993150a2754221c09915850fbe8ca91ab04e5060e2998182869707fc74b4273955e29aa138c9891bba46a20c4cac308de369a0c1c9eb12520c940e1933e80e70a6c258406d8fd24902023c06b052e011c45291bf2605011e0358293047e0a5c965824116260e341c381d9019603340688047064a060c036807282a7152c7d54073a0d2122c11285c5252e10ec0f5818880db0e3486c8183008e19d42bc818725962c4c0ec8387005e0c2423f806d07b209c41f4843124da365c3c28b1d02a601cc19b8f4480e70f641eb840908d2037c30d8f1d1fce31e42f3860315862014039844282a70e3445a838706a609cc19b8913032a24b40a989cd13ee42544f842738f0a)) (q (ReplayFast.packedGroup 6 0x13bc2848d4a913f4894245489da43a27ca447c7131c15220e55f8ea290ff0b7479c487d81862b3c2be9029159212d4574487b85ce3d5a433d1350fbd04ee03a802701ce04ec8f74843a082240a115c02b087e1d9c39085db0bda109c393914504561514106422b8bda013c015843f0eca3e8c11587670e421da439885db084e45140338137041a1c1c7d946f7809e176c015842d0ee23e8c39887b70ffe019c3ef84bb026d1ba615c8eac8d73039c900461b83c207640dd413b9f521c74028849502760fb22f0c85d0ded16461ae816e89e73924180446b94be0c5450d4405880a3b2c7704405880a3b542798ec4880b3e342778ec08693426c2df834924ee06941388af9209e13121a4c40523d206c41a48291034a090496c87cb0dc611aa295c93909cb0c6c51f446b84e200ec59a86e71fa2153c2aa80dd07e2305a1a4c2410316426c2e091e90476013414e846b16f206cc0d886d3034a06640c385bf04e200ec88a852b002e012c06b8a9910f61bb444d894b0692307c49a836108ce1ae4272452b807644540c5909b23d208ec026829d08d602dc5bc81b303621b4c2df80130046234c870937906c23aec49a8bbd0bc1139675b8eb31d5e39fc2c88eb088d70694138803b00f61b9a202d1e9036606c4369846b213616f40c5803b04821a4476d8843234644547e884e50c361f2c11d86e30a56219c21d84048a5710dc5fd8edb0da23ffc6e3446b807647442998d9108d602ac0c5801300761ba42954843836200ec8d193788dd314cc42f885d01fa0524990452b815606cc299909b0b7e062c01d911515ca1504295886707e21bac2f0cc1f0bbb119c243446b84821a42197c7b1065e1eca1eac1b30da509c637490530dd209c45f5908b07aa11ac2ee84f3227e2f5c138846b170a422c16c85dd97d62e142f08be1225a446c5d380df1c4e097c5c5446b8dd206cc1388beb043e00ec2ee824117a6309c58d900b26ee11ac60345dd87aa1ba41388beb07360e5c2798241222644fc49a8bc287ab1ba44218b8507aa09c45f585dd0366422c1cc83970482444c88d80df10fa2c44584897b160d0f561388beb043e09045e98c2707aa2c6a421c27115f6210c75682bf17c1210e1388afb058e0b645d446e984e22bec5f5908b0dd2090488d80df108630745d882bd178d210e10f884310fe2c6c613847726ed21fe2ee850510fa0af4582487d96b2087a421c21f17a62c1c5e5850518291ba61388afb0de21ba41cb86cb15e6210a138c87d1696087c11181e90de20e5c09281b3036209c40c5884290fb087c11188778316090a421c399072e0d8442146b98d723aea43ad0fd13ed21b629484de90b3277446e84af13c90d260bb8f3506910a36250828d0945215613e8242903b4834245480189b636cc2e58aa48fd33c9479d84f71b39078e0ef81e3184903fe07f916c8f9b32341638c708f6b0a6c64e929b063a1e868738abc868f144c1a3417d82fa13823c2ce4504ca33d23b7c8b912bd085e10b8a530116385a11ec23d17351d7e01880f88e93311440b47378202085c58e81a71f491cd628588c08e5b0a741d582428dfb11e40738fbe80cb0efc01a820900ea027c39a87370e361cb403240f78bb63fe420d80f68d8b19a495b42078482081a359c7610099108e3598cc7194e108c65f46b38d6610942138f6a8d673ce42178f2e8d6320c492046af9d5620f2337cd6d1d0a361a30dc96112c629da27acd411bda13d46f7461795520ea230ac6e326e103ae0fe80ea8c133174126420d809e08322e7c5412569173657285c98a9e3b6a2dbc3df07c216f48e545a78a3e3d3a117c22f0539160e14e85698506090a2b3ccd103e107260e483288ac72ef43654527864e4daa260ce471b920b1c71b44b183c205dc8164347868e401224cc1c321ee438a230d01f04d111361ec843a855f0ab4157801b22fd110e875930c87df122c1e7d12b26110f0e18b815c85e729b40fd895a85df199c5bb42df892e0bcc37e420d80562d52103c23b009907ae2908148831344f43378238821f07840874153a2c6327a09ece4513a23bc2036d12b0d65011e0a9820d031209cc0df829300da0c9414b804720d23c1412080cb027a07ac79a894b0b96413a0f5d34914ae0d244e0413d8312054c10682070b2a06fc78280cb048207fc149908900da0c9414b8047027a122c978822522564a5c52b843b13a904f62bc80cb20d2002c3038043163a160c9a48a57069227a449681eb027a14cc9a788c2827b3c1c2a589ef113204f20f5c2ef13aa16f40f58c0a84e71664369420d82a601b40238189036a06fc106870d21123c1424680cb24d508360238189036a054c0df8297070e0a4c8448f05117a124424680cb0c0e010c46990f7169e448a0a9c18903fe0a4c0a9820d00da0c940df82df03fe03c40658241217a41a414d868b0d1209cc1a5d35d2691054e0238189036208340ff815305bf10ec74b4153808e06240d88241041a06d455a81ff052642f4965806d0cea0a6c06f868b0d12169c92183e31e3a460c01683cf1d2e45cc2f38152841b06240ff806d064a011c14d8043037e4b2c83490bd01e20a4c1208583041a461c139ca57248508360368047031207fc0df8241052642f483492cb0cea0a6c06f81b504e60e046ee867b24da4d7c2189243041a460a139c06d064a) (q (ReplayFast.packedGroup 6 0xa1c06e91f0978709fc12a483f8a6620fa06ec62701b92ede4ad811b15592ed629993110a810b861b482e0976736645d782d725e12236076888c90d30a6c009886896d70fac5b54bb1831610ea5d5c28124f12ea64ec8d8e8727434c2c7400380060e4a3fcc0030ff11d76001875c8eb7000c3ad41d38006074a36fc0030dbd20b6001882c8ffb000c3fe4ba791a6478a367c6a90d9d158e3868562974b23744ea84bd13e50cbe2f6832e89b713747ea84da87ab06c41ea4b999dc237cc1638e80972303b41a44b8b8a661a442a04b898dc21c3c7554b859542264c2c58a8e97070dc43104347868e20f25c0c0d1111a42f2495c92b1c992dde2868aae96eb320c6208c5696e31fcc7e541bd82ee0df40de4b6ba2120a725b3c49516b103ee07d8b8e96cb1bb489b8772886f0c9c96c420f841e10da26bc02309ae2dca11bc23700bd2d8e1498a0c96c3086413349ed86d20db44f64b59a2de01448fe4b558f0a33623e2c7c514ad0b7e19b82de8d970a1414e460b8da6182c36542e796aa0b9c6d68dc4874b045c0b4809307492d5e317934a914732d46e288a318992d561738f571b8a13bc6d54b4f86ea2d2e08b8d8e925711e467a41db83b624aa22cc1db08b12cee0ed93009673076c5b0474983b61d2240bc1db102d2cde0ed8fae8b4f076c2d34b2583b63e5a098c1db0261110e0ed844292c7076c4b141bf83b606fa1a5c1db069501ae0ed806a9637076c78a42df83b60b7a043c1db010d0d1e0ed8346962b076c7014b1183b64aba586c1db20892c260ed8db8960f076c7bc425d83b60972582c1db19992bfe0ed92aa8a37076c28d45b583b616d257dc1db1e452b5e0ed8d7c959b076c6cf464783b6191a564c1db23792afe0ed93509367076c4d9479583b61e5255ec1db17110cc60ed83309573076c7cd4aaf83b64b72554c1db25712a960ed8dde8347076c0d1488d83b6223254bc1db252d2a460ed91d494ef076c65d445f83b6117a535c1db2281297e0ed8d0a94ab076c7ed4a5383b62eaa528c1db1ac9293e0ed8bde898f076c2634a3f83b62e0247fc1db11fd232e0ed88ca8ea3076c3a841ef83b607ba025c1db00951be60ed86f88deb076c37a46ef83b61bba373c1db0dcd19ee0ed867a8c83076c320463f83b618fa2ffc1db0bfd16c60ed85b08b5b076c2d645a583b616922afc1db0abd144e0ed85128a23076c288410783b6041a1f3c1db07cd21960ed8864898b076c262449783b6125a0f8c1db03e128ee13f92928a6b2a5c29a85430a7a2b4229ac53512cd28d60ed8d948acf076c2b3420f8872083a517c431090d288e15d8eac8a0b141c2824a2185a63712504c1db2176006c7454a0783b63f4406e86e689572ecc25549f183e648aa4efc297064228bc4ad8327157a2aec4ef81f911f5277e383865f02662d5c5564957853e3a523c7c5db0f1d25160928d8e83ef07dc4a24919830e045c48c89569357004415291e291730f3c971473fa59a49c237ed13d1f6a3922095c40902550a36884912b05191bc624091188a0b14146e2404783b6011a36bcd391e26099471842639cfa098c69c46bd83b622e215bc2cb056e0b3469f41f583ea057c3a987550e8a1cfc84781568c87010c01d849087371b5c35e4399863647e21cbc1df220909c645a8aac843f3fd46c141ed805610bc07c41e997da1f620edc1db048207a20edc1db043e088c121912904e107a610f822303d20e640f68397223a090c1cd8b1306c22f6a1cdc39b072e0ca40ed86f107322f148a58ddc83b7076c88e456588fe1592138c27116290e762ec90c084e30e7410382712236023c0ed4271873a081c88d8beb15f6190c59c8bb504e22d8c1648c268c87037c120821f07360e5c42b8675126a2f321cec9f1043e2fac111839b072e1bf41ce80df10ae19d41948242873b2fac5ba86430dfa26ac10f8223073a1cb24d5c21f084e17b4016863513562e443008095100e1dac7fc8afe8dfb1bf410f4857809e00b42ec85ed084e475a321cc2110ae0904103911b01be2fac10f8afb162a190c016804f084e3f6242bc85713e2277c5c2485793e22fac0198c21170a10fc3b487b70bb2215a37ec6fd1705190e10f8643176d27c659d827116c9277e1328bda93b719fc8b349d99aa6097c6b449c59156128a449c04f112619f44e24893885e224a4e2cd2711f911962e58464937700f497749ab884e42fa4c1c135146921ee8b4903a85cf21ec173850909e23d6a1e6c5d90799063620d8051031924ae5e888cb12551f1680b912b0f8a36024bdcc5118fa0b246644975807a02ea4b1cf612579253e30f827a8daf1b5c91d413b80a204ea494c48523b115962b287bb001e00446b94859a4860a6c42c492595123c72476c529166d11660d68cd10f29007600e84588ba3172c2e841e383c2078a0bdc39902f51db6138876c8033006447643318dc20cc2097c12f20f521ae1bf8c2a8513015414440b5807602d40d2827110d51bee2f886fa8adb14cc2b6407980f24132485d3a51ce124061cb932e911b07fc4464459802a11622e8c5d1196d23b6006925686631bb419846a380161a8a460c271218d22f666e8c411a09115e2e98457205d22e640b8258916b4b6c56c447788ee3d42459c8b31d9a105464448b3882610b464248a389de312a450cd4f114235542788e1e9143) (ReplayFast.packedGroup 6 0x3b6c14c8271019e10e4655894c85e71d8414c82f3052a09c414d80cf037e12e42a786b30a1e088c25383530a92277448c8245051a2574505934507421e8c3c080c911e609d248cc02f01f63c745a88ad32305152606782710a9e41e42a444a7819e153c83c8271094e15260218c16894f1d845cd434b88860d2a138c0090532033c04492e11db503ee8c19309029a15c2067c7610d22002407d80cf04e2226c1f5427185363274138811b1b0a0c5c62140cf837e4b2c021905523463f4462d85bd1616033c11c8c1c81f71a4400480131afe240c07d804320aa468c303889b177a16fc7c084a70942414c638893681f735fc07d8691001206fc2048903092644246b7828d0a910f8648c8d8487bf0a4411c40fb8d22226c00483df07c217040088a8501f61c4c646cc8d095503ee999902501f532361f58722991301fc94a4c859876318c1328c969907006c03f8a9898e7361416b8eba92e30b541698d5286330c5c18c8970931f199495b458d8b1a480c751491d923a0c5c4c742619a66098473c4ac9857a336a281c6eb1d7a2b24181450198e614046ce85031e7531c660f882516e5317602e8c4c938b4aa400989c4806700cc61b8c59004e338262dc12503fe1b9a5ccc60b0719299e2f5839c9123003c00a8b3511211b763c087990db9170e2e18b98888b01fc222813114cd315e5988d84989b100c2a58406989719a4440421fa42e087c1e44c45826a1982621c2972535208e3919363104518a63148627248d2ffe0528bfe8f7b1c34999906a8d7f1c143de86be985745748e94c27894227140809268984349ec52b4c07801640dc03f8199034a234c0118bf104fe13125e8ce35143e12148c74b3b965a046470c4aab88a6398a551cd8f25860b4415d8dd894ab3c3c523ca471c59224e217889291fb10bc47e475b8eb61e1c13c49afa62e4082473cb8f23751f3648284bd151d1f0e596934d06de26d23aec5411db5192e05281251b0918fe092863e8c9302ec6228a548c7f02948cb8d848b870c243749368859b0b3c1668dc48b6f2a8c9ba90428b3b1f3462b45898336069c0f840378072162201ac037006a47822b8ccd51aa609846b445598202440225cc4090ab2308425c4559881212aa2a4c02f14ae2d448c18f1d06a60a748b78b5927061f0c07393090e66239c66a4509814e217c54843ad8d160eb2085c10b24a113be63c908486770ab432582b0837f1d840df42e9892e0cec31f41bf807e0ba40df81a515f21b9c07e80ed0ed911b682786e6837f0ba40df912f0b82076c01f846d09de138400d801721e202da277c1bf225e16fc7f0908703b60ba42368bc12002170401f800917824d9c5cd883d16ee03bc8c7890320f21fcc29889af021111b617481bf225e16fc2e081db007e11b47148f7305ba36f2236c19f035629ac0f385671fc211642db846d1b4e385416e8f5488db15642368aaa88b313bc7b285091b610ba60ed81bf0012049405c862b05360ba464e8915022e36f20edc1bf03b616721a3c3471735076e0df8fb90b7e3f842e18fbb007e1d8400481b3035a06dc2cd909124ea076c25081e71206029c42e854f178a1aa4557883c837f00fc00485490ec23ee47dd85bf0b8615c40d981ad034206dc32480ed014e1d74465845910ba153c59d80a708c6129c0df889a9677133459d883c8c93152401f864903ce076a4a8c3b50e31192637885490ae23eec22c9087200225442ab4571817200fc2a48bd10a9200fc7dc8b9f01de03b42e18fbb0ace15c447f802301024c722b8c761183915263248009225e17042b886f10a9241b44a8c7f3120515c60bc80ed01de029c2b38c1f232615c2324c03f12a202e405d92831b4a03b4077807d1ab643ec3248566957b36146038ee494d729ac0d58abc984b0b6c6a94c218c4e1fcc2af45b79b623d9416e8e1c808b0b5c16c8dc4801310c487f85b700123d940228e1d05ba36c2004c431001116de21885190b6d0f76045856f07b9307602382429837314416e8cc88dd30b4c3744c0f84860a4c291ce490a461bf2606c0311ced242e485832890eb21d44f44c0b8186151488546f1807e1bc23cfd1cf1f622a62199c16703a61e7c1994c0785ba37d2457c4090e4d1e263c4882c8f9349646b142b3866e32420dec201037904fe19b8b1900fe40c42e58bc305663c5c5578011027e232c45747bf8e5212543e487be96cf10b45b34bff824a371248fc6591b89245e092883c8347068c7c34033806600b401c8c30913b22745108c42913b315c6078c3e90f3046c08e8916904f22744ea45f5802a4d82279cfbd080e17d4279430b8616247a405c1b7036a333a3f0c7e106121b149b581e4840f062c10347e186124dac044475d834202b4053885f11951b760b3824710f11a16858875c87371c0c3f0881507361a1441486dd25a51f86381880b104e1f825fdc4df242e070a5f6c01526792f7e05980ab17bd16be2d78a4f17d7406412146b38d66090a5f0c05521652f7e4d5802294970a6c0098454944f1a545138a4b17b70a8475642b59f6a0ad25ebc1511de92f4e01592c88b57189c22885ab0a324d8a2c2c0e71a1913c646a8585122113be27784f11b8904ee20a813a979b23548038910979746fc45f836094430b445104bc791161be217ec2fd03e124569538996850f247418c891481bb)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x20422343458b6e361201ac0351a890cd654887950da50bb697b8ca483830bb452d833515aa070456c8c0d14ea24140fe835520ae1e8c3cc90df13b628da19ac1c10e1a0cd42cb8fc883830bb46068a45066a296c4b081c1068a06c406e8af9020203f457e8b0b146d0d166068a75120a0bb452d8add0d3607f460183450af23c644f4434592c2303453a831705da2b7419a8a5b120a2b641c389e91f264c4c3e68a0d096a2b143ba90630f3a4a8498f41c1981a29d448282ed14b62b74522833515b20e1c42087a510121e8c3cc869b03fa363c9c6918b05ba2b545f6870b0b2a07044f4808f20910cd64cd8ad9181a0bb452d8359066a29d485087ab0eae059c48281fd031e045c4b04335868a27a2176cc0d053a303453a82ed06d227a2176c0c312c2303453a831705da2b6438586170f4a1de406d8631066a27a4122826904320c9442a42ed8fda0bb45688dcf01850bb64b08a3715b2303453a870b062e185c3d3879321aa0bb4111829f15b229d43858905062e185c3d28779167e12ec2528b79155a11441228ad513d20da41d2899b21e62b7434c9093058e09a21d2c3170749303660681251336258408b83271b0a0c343f38a36981b241456c89e90e2a0c9c14892d9271228341a98a5b02de12ec59f8ad5155a2ef479f4c0395b22fb625d8aac97cb153476d4bdb8c864452349c3270d252f665e38d8e97ab149c2aa487990f21a546e248fd8cfa23f235cc4210d712f1e06e88c092a31a2c4a8453b8812154429d8caa97230cbc3ef4b7b876608122bfc57f012624225a5c37916951ef638693728d9f07ac0f845278a4e1c345bd8c290e461664367829d263e442411f87bc96f72d1c2cc8b70968f42d425548c5824a23146c244f389e610e25a0c7171069109e18d8eda881f30ac5ff426384c63c4a206c40f081a31ea207c40f084e3a6259bc481094115262a48cde952f162c049924c8c9f198c3274005800a4b642aa4a7797ca2f6a524c409096504ee237813a8d7311e435c48b1919a12f44b54887943e2c6471a488391623baa40dc7152665204e12a8e9b227905f60938812820f07c4083817c8ff32f645ea47c98a961a4239fc8591aa22452269d2b709a61a42351c29712691a3614d8fde86b71a6c1ad4507875e0a7215dcc9105760b4c283466f8cde30e22c6c58d110518a6386859913121a3228fc43107ae29242e944f3837e10d2273c6a3036e2dea236c8150ff10bbe0098bc6842731e4747401d842610ec21c83d707b201742fc801d015212046c1829301da03bc08382390dfa0aa476e401d887217e402e843b07b20f5c10992cb052608e417784f3181e392437e821f1efe4afc3e480cb04a60072177d0692596017410980d10e7e172c1548d6300363f14153906708a906ce70d8cc081bb0bbc1938047000a0bbc01d9115036206943738b9101ba468c0d9819907aa49b460f846d01b62fc498b42ef85de00ec88a42ef8076468c00281b1034a0bbc3738329172220fc6f042ef800a00ec8d18b3505de2b940d881a50dce2e446f042ef8362069401d86e71722002c5a380ed0522281c1f885411bc1037614c81a500761b9c093862920f21fbc11f890a800b069401d80dd000a0a6c2a7868b177241c46c880ab140d001606e854f000a03b4002803b18b5001606e80051b22212c1a483d5007606c40d985cb152e16fc8d1800b0a9a28bc555846c800b03746c8834907aa00ec8d181b1001606cc17780050de210c41eb8b41166e309c236c87d18a9001617783490bca32e42048d9108d219d401d81b1001606cc0d28887047e0a7488a86e708da09bc06d934d0186139c53892e90bda00141ce42ef81ba15320a0ce950651037606e814115f1037601d91150332232c01d81a50bfe06c400580dd05de15548d190770522281c21a86f10b5103760cc88cb0eda06942ff82410362002c0d9851f01ba0ed440d8555086228bc1f883f714ee119c2f28bf290370c9c06ec03b0332232c8d181b1034a012c60385ff03e241dc06e854b10362fb43f7829c97db2de414a8c2890370a0c40d4bd39a2e2c047238c991c0230347884bc39dde390c6478b3d8bda211a584c50d16112cde5a08f08964b012c6264b078dd238c415e8de684c309847144ad38482295a167c2cf057a3a323fec8090ff92b268088da11db5292e15e8cfa86d70dac1b4897883b712140ed49db864a1b120a2c6271495017e0a2805e8baf175c4ed45a78dd6169a35fc27d164919be166866e8cd716f435f401d801e00722e8c66b0ba128ce0078c8293bb0e048be45239a8e148a041c083178526ae0068bec83ef00e45e941f383e607da0f1c01b135507560ea81e28033005c00c4629853618a24e3c989180526e60cf8b0688af48d422b494d83562cda2fdc00b0bf52006234905889bb200426e4919801a3182479c39f1a7921864dc86468b4f1b8c2d346bf8b8e28ca28dc51b14691ace59e902a85670acc5cd42e996a60bec1744507857a0b5469f42bb9b8a3ab415d8c9089e313c49c884bd1d7d13b62838dbb1b3613b46d74507938e141c9b24549875621843748ac919dd08de0a3823684b70a0412d86a5092d0dce7be8373215216ea219c0d107e2417c82d84331b4a4b2a25cc6590d7d0f864cb812507c1129e388909d215e1b32179c14f1b0909c606792e105e6) (ReplayFast.packedGroup 6 0x47243b387210c0204dc2f4827a87cb0e041cf89731bfe0e041cf89730c923c3a12bc381073e095c4b98f0f07ca37fc324c5db0c9119c678785db07020e7c1918635047e30d42848cf087cb0e041cf897306461b4475d425787ca095a324cf0f07020e7c1918635047e325c2bece450a133fec84243e587020e7c4ee8a6906460a6c47786951601095e14d912b04ae09543fd85c50b7e003c00a840310460f9424544b99262091c49f444b83f2250a1c0c29914c90c8e3898b3f053618d445382990c9246c42258a690a121c4c41a829506460d6c25987f320f21fbc5268ffd040e18743d18781070212e42ca8c1f206a077457581c304c20c945d08bde87030e0414d857d0486432447744b986b62a3c25c8c128c93112c14c8b328afb0a6c2258713106a1924609857d06b5192619285790e2620d424c82950646077452645098e2620d414c829b0c41112e389883505320a6c310829b0a4e264c14d85090e2620d46098a8f0fde226c184844a8a131c4c3534381852a2812108ca9d16862a7c108838103f63ff43d2880906e248845474381873e1b440fd8ffd0f4e20545438a250cbe1a1c541421183f608441b88381152620aa1c0c211073e0e0454e81fb04220b8c7fe87a510120dc41e585090d6e13be7ba8e5f048213bc66445098d6a1a5436143cb840e090a1c0ca9d0da20e0435b823f1dbe081c58f8df5072f0b746c24381847e3b92108ca9d064a3742095c5391f8503361c086d28197162c926407384ca346a02fc12b01960a6c10880cd007a03b412080ef16620a5c149823b044203842e09005072e0f2c1c2915302fe24bc02f807287970cd4053885c872f03340c5823b048200f409580cb072e1f840db85630b990e5e07782970c9211a40f2820393862e02066c241019a080c095818b03ca0f2a066c0f1052e09040668ff70256032c0c583cb0fc21a8c1c2870d0d520e5c4d58434872f2944473412b852e090411d80cb02561b140768211007a14248948385072e232c85b885f0102022481c83e08257032c0c586c501120f2a065cc0d25962ebc120829705362c4c0c5838d070e08ec0ec80cd019603444378011025624d460b8c1517fa262c537412ba596485c18293290ce23eac09584350da1305e49a82b10d22226c2e385cb189a089421a8c8c90df0344065818b04223e8443785bf10b608942318d2514dd303614b8211007a03b460680ed007a2ebc120829704220e34149850901c224d460acbbd1d552ebe120818b175e0f2e907823b07963b22606cfa1071a2c4c2e08509221d2ebe14b80df166208ec5d78ec91dc6390460a8c8a975f484453c4b81a41e25d47644ad187623982039d22305364a8c0398ad093574d1c34743cb87964c6c807897581be322c9008e40883f108420f8cc486df0dbc04c902287ff10245c783ff181a19a44d5926112ea41ac5c0812504762ebc607d20f05a236624bacc0d08122e3c33489ab24c20ffc0689217265249fc965808121de25d41214c0d8812155442743cf879e123249ec93d22d5301e02e85f918992d16056850889fb13f45a2412fa0c204bc52190d0908702ac4214c03829e363a5f6c4fd12c12f6e01d8c0697074c6c99c4b779db64c24866438984ae0f9c1c44b59840e4c225a1c713167f20d42554b33824a29a43e8838d1b1d2c7e14d8eb522610d0e1a1867a88030a6c5998d1308012bfe0098d5b20da46e257bd03701ba090a551c27d163d1d6e1ca875a940f2cd4503457d8afa2a3a53bc5c7046a252a514c35b170612ca458c295227915fe45889528a9b20ec72445238872148c121435b96862a82160c57f16590ade55182b71b0a0b5c1608dd6864745e42a68d7f05362a3c38984ab06120c8c29386a72122264c60983ab08961882191c29b0fe62a841848a8f065612ac32c835b0c420c8c53b8a2886b719641ad8579170a15f44a98a9b0236307c5ed8dc493172bdc11245df8bbe4be2405c16703a505669bd93ac82674444022887b222228846af8ac107560d4c65c881f0af24c3c60e8c5303ee34a43968635085a3a3c8428e7703f2046c09982e301ce0ca40ac8ccf1016439438987ef0e8a46e441a87a71cda0e844c5487b90f6363a57ec3251b5116de0928d85023f16dc08f4a7da37e05dc1b0402d805a0f4a18cc29b14fa0a6c18c4749848a09aa258cd7b06e245da085c51d03e2042c2e584b088871d242214add89c20b9a56ac29b12a629945028a9d151643e46b54ad1862e3612562ce2116a2460c5ac8f1c948b048c7ce92c70a9d272614b8c0c93370a0c11c491d80ba10e2043c3ab020246ac19b81a70106021c1564475808611d2441c0d3162916d644d93330b69211e2f6842f108d11ee688847b1dbd21b650e868314a921069988242895f45242d987ff095e430a41fc29322791fb608d891e8a03125c05e857489d313a42808fd1166a010c0c588d31f011406274818b173513a628082970d22049410087ed09d23e046f8883f10da193426f8de317f62ed4292828916ed13a627481c31f0113a67618883059613a23f6c501008244547ac47cd85022bfa38fc2db1b8a0b6461f42db85ae0b6c6324287850e0c6c48e40f581ea1c7a3cec03f016d1e6671a8b3126091dd68c1930502aa4c2230bcb35088516de08d92848b2f38d48928a1e874b172c22989c886b3)) (q (ReplayFast.packedGroup 6 0x17342a79305232d027614990692596002c234824324aa010c3dd85bd04721694412401d801611a482a900e80170a5c00580890139002e04e829703ca02a444280cf013a1f840ff80af0cd22e8414b800b00be03bc1c3801d03c614d2067c29704ba002a057c0a9052e002c84486c5071902a6005805f01520a5c05780cf110a03c494f843b048610d462e813104bb276c1c6413181a22d1485e40f1815202bc06783ff150902be04e829712b902a614b8a6f0139002e05780a9052e002c04e80f11a5a42240778089003b42dc3348afd16164ca471f8559086a317400e40f1815207fc14b800b013a2574206866901a242f45d08645232102a605780a9052e02743628088815302a404e8f0f01e219fc78940f181e237fc0c5823b06a903c6168894481df0a6c95240b1852e0222057c29703ca0272054c297237d027604e818b015e02a41498297053602c44138841261209144598ad4816342f42db40a9815e173c04e80af01520a5c06780ed1e0a384c07740af813a02bc07680b1019e3c142db40ef8ac60e32058c0af01de027401f829301623b6c572843907ee0fe41f892d7048608e4291883b05f217fc10f40b181be06fc218841b0262143c6c28c8b1d9e00a42758ee2815f02a4149809d052e0a6c83480b1015e4c248958f9f04860974218828d0a9e0a2c1e78ed301e207fc2db43cf8ce62b2c24b85750d921c6212ec293015e4c248958245016202a41a982971db62b9460c829b24fa47ec38583a30f461dbc3c0915b23423d745b140b184864b5c04e80cf07b241a496580a905260a5c00e854b015e0f3c984847f20a63e7c2db924b03fe16947828599112a19ec26e91b31ae902be06f80b08153027406f80a9019e02bc50e80b18c9637d46888ee3030e493a057c0b10b6d02a605485550eba02a6149809d048602bc07780ed01523b6c21c925315ca44f459781470407232433d40a9815e03b4077800b052606fc21880b10152106c58690831b0a0294597867b1192097415b40af81be28749298df519163b8c76d921908623b3a04ed20f0406154c04e820301da0a5c0778293048632e490792d701be0f846458ec9238601240288ecf107e2d14057856f132d02be96b8b450bf202bc0548bcf02fe0e122b7c0df08ce3fca1f0cebb01da0a5c0778293241e0d4c597824526fa449456a8293048649544649228840708ec101409da41e027411d8ec9263625d204ed20f0526037c65c80330ade0fbc7648c8b1dc616e48e187b9000e1cf406f8d11013a061c1f0456fa41e154e6fa8c411d9114d644a92eb0045142658c86131455119e08b8c56883f0df47c39388883721342a9440d8536327418b929a87d71a4444d843107d50f9629a8be48703107c4c2435580be037c7878c971c8a215c77843238722202a0c6c57b0b01026e23d8dbd029a3302045c1cf153900c614e81bd224900062048031011e176c64b80e70136325c0738031011e086452b80010e561c740c684311dee0a345b391211df6143c3e28c210116186423f846709be15ba0c6c08f1e0e325c0008733100e063407383550702086452b84090bb6466c30188cf06461e142f3891d04fa08e45fc829c870319f47894355992e055475d823f0f0a23f4789418d86aa0004693818c86ab023c64b80e7081200c42ed809b86aa46647e992190ed2001c77b873b013610c40c38f07029e25120c6cc9701ce00c42ed80010e561c741c084311dee063489086750a1e21321c0c08f0432325c073840900623c1c1c08297047e1e148cd855d12790e060478a571d76090c00e81551512256c2378efa8003023c64b80e7081200c40008067009e01443c28ef7047e10c475d81551e0d0d562ed8ff9239230d2191c6350c0a3c3a151cee5058e3a0a13dca2d1c6109de13b8b710e1e0a6c05c91b9090a09ec41a87f314a22e3c0e7427b96e20a6c13b80b9090a46e43878835274e39b413b8b71053602e42c99091090a4e9c3879071106a10ec14d91b92166081c05c84850bca473c009854f04f60eac5bd90d3180221c40ee8b6903e109ee14d80b9090a46e410382990bca21a414d801321a601344388f83070909de5b881b72121095e2068e931d22106c63a4211a482050e0a1884c83bb02ac10285fe839f081c09bc29506460e040ee8953026e2a8494087f482bb073c071815c826f04dc4a9821105360c8c38789dd0b3220d483984b3151e4a042aa811b0f3236da108c211168e2a82108c3810c6a08444ea41dd86462a7a09bc13705360c8c1c0839f0da20d4c13d87ab0eae1e9c3c6838d070a1c3c41a8b3f06460e041cf86d10536264c87a8a8f0546195408e89d515360b842c9829f03b904de1c0813706d20d5209bc32307020e7c36886351e1e095c09b8b2f047e31bc538850904eb176c6ff413785360c8c1c0839f0da209ec3d2877904ae04dc0478748818f09d413b80c1018e17a4591427ba2c20e840fe88f084af04dc047832307020e7c368829b11b2275c4d481fd0e12453c06087a31e521e0475d8f0f0c6a37fc2ed8ff9167a1d9c13d87210bd2180209bc32307020e7c368825714ae04dc75d8355873e29a41aa8972826f095c52b8381073e0f9409b8a6906ab0d544ee89b6826f0e0414d825714ae23640fe8323073e1b444eb914f0f461e044d480c10c6a3c3c6ff85db0ce2) (ReplayFast.packedGroup 6 0x38ca2f1c00b0fd5174e005872288ab004c22a45c980163f922d2c013115516060058e188af7004c6ea45758016473a2b7c01317e5154e00992cc8a87002c4d9453d80162efa29ac0131cc5148e0058a0a8273002c09c44eb801646e226ec00b240d131e0058ace898b002c48144b780162cb2259c0132205030e00580c2895b002c9a2447b8016364a223c00b088d118e005927688bb004c26340598016016222dc00b0965113e0058bee8867004c3a8441b8016463a20ac00b112d103600586f887ff002c9a6424f8026093a1fec013089d0fde009888a87d7002c5fb43e580164c7a1f0c00b11a10f3e00588ea8793002c949436f802621ca1aac00b23b10c6600988708607002c5e4429d801630a214dc00b1dfd0a5e00590ca8527002c885425d8026219212cc01310bd0816009885c816f002c05b40b9801602e20ffc00b053907ee0058204831f002c42240238026008a0adc00b11b904c600588d681e3002c47240ef8026174a076c00b11bd037e005890e81a3002c47740cf8016241a062c00b121902ee00588fa8163002c47140af80162412056c00b119902a600588e0814f002c46a409d801623a204dc00b11b5017e0058910808f002c48440138016004a00eceed09e500060008d14802f449c576859f04c1002e023829b001611a414b80170956056c96a8c6d01a200740ff90bd015a029c149808f00be12dc50287a9149a143442e885f23760f9202fc00b08d2005c255801d217a0a5c045809b013a0c6402f409d8136005c045800b08d212ac00e90bd014e02b414d8297015202748358c4b0d56017a04ec0170116002c23484ab003a42f405380ad053631b414b862b02f22ce442f809c8153002c23480170956007485e829b18da0a5c446866717420ff404ec6ab1165026e14d800b002e022c4b584690956007485e80a7015a31b4299868d0a7a2b8c446866707fa0f2200ec29b002e026c045801d12d6150c56c409b801611a414b8f7b0536005c96a815b096e1c2c4ca8993074e0dbc04c87ab0f4608643ab8781052628141218223129e07343e8818e803b002c234829b052e005c0ad808b1346026400e809b0d56421c1ff409b801611a402fcedb037e483a00ec0170116002c234801d18663b6c21084151a0a0024683401d8536002c00b896b08d20a5c18b92d4802f00740058469002e026c01e80a91376017c04e80bb20821bb48868081052e4a7498581bf1e0d00760058469002e026c01e80a91376017c04e80bb20821bb48868293052e3dec05783f104320074047829b219a251c95990130e161ea41b78986815302bc04e83f107ea4b5c068866b002e026c01e805f003a023c14b829b03fe029c8c8888b05262f3c8db84c5154a4df49bc86a31b0a02a492989472566404c3d48bd7128102a604e80af07e200742e4409d8136007400b92d7001611a414b829b0f421ed4058823b015202742e440a9814e02a2058c29b001611a414b801d0f4248e464e929b03f6216404d821906de2452057c017001611a4279409b801611a400b84f3003a0a5c04d83f10a9e2b940448eda8137002c234809b003a0a5c14d929b10b2327448a87a124ba22d204dc017001611a404d84f281532464446409d801611a414d8c9d0a7e4ac42568ac6813707fc1498017014e02b496b824301da17e402e888b179d007600b800b08d213cc00e81ff015a029c149809b048603b489e86451b05026e00e81ff0526005c05380ad001611a4279867525ae0a5c02f87610876152c04d8ee7047602741fa919111162a949ca87bd06c20d5204ec4631fd61714592409b801611a43b082972072026c206401d802e4b5c0058469052e0a6c5cf9283003a017c01e802301021d84985873f0137226c062401d801611a400b801d037e1a4200ec017001611a42798293048644f43628017001611a45cf8f77052e168c1c6858d237e47146c782d11bf9005e96b801d001e006c58e81ff013a026c306801681370a5c00e92d7001e006c58e81ff013a017c04d8089001611a4971845d08f5027696b801d001e006c58e81ff0526002c234829b013a02c4971847b22560cf44f9845d118d027696b801d001e006c58e81ff015e0fac96b801d001e006c58e81ff015e002c2348d2508ba2ad200ec09d015202bc005846910b20a5c452840d003a403c2f18a1c815f002c2348859052e0a6c48a873f0132103468140a9813a002c85e80a9015e0fac55a40af81a2002c2348b65178a168a054c29301a2407485e9069001611a414b80b125c611ec89b834f253a3aea04ec00b052e027400b80a90112403a054c09d002e017c04d90bd0526034480e8297015210cc0448b7681530a4c02f809d002e026c068901d217a124c017800b08d20a5c06f8009158a18fa04dc293001611a414b87b51172216200bc01700be0aea00bc6910152152c26f80170ac641a47a1800b08d20a6c2c6809b07d6327200bc05f04860a4c057870d131e4adc9c382390de6005c17440af801611a414d85a30b3642f45de855710b232747d680fa8153017c965800b08d231fc6928ab5087610d433492b70a963b9c56b409d8016027439b804320a62ad204ec05f013a4b2c96b800b08d20a5c1818b0b0cda02a400e8d630f6a04c476e845b20aa2002054d2cb00be02745858fbd052616fc12c829715ca))) (q (q (ReplayFast.packedGroup 6 0x1ef65c38d348e2f0a6438b840904e212ac313920f0fde257238bc1cf028a1c5c138843b086a0a64603895d1dc500c631a84f3011600c431a84f3011606fc5c747a98c6a214c78e8b511fae31e499541519c6a2ea40a88b2e8e87069c42f432382ce1d0c191479da6624a3c14747239d6e3c3416a8d8e810b021442e471980d6155238bc27100991c2641a88568e0332142168a548dbb061c32a8bfe8da711a431586b7828a21622b2cceb19de332c618889319b108c635b82310d5511662b283e283c311646de8f5f09ee3dca035c7bd04820c94035883d0da60f543de8241166a1c3430a8bc50d52078452b827324ea4e9c31546d38f7a0c940358241122d1a560f285b68d030a644e4460f852a28fa0c6c18d1691140e3708502846f29ac05c40d781ae08da225c0dd1eed07f60fe844a8aef16fc2bb439187061c447f1423d847a0aea199c3910665115e1fe84568b930d8c36e45038dda140a2cecefd0b3916ae5da8ae48b1f0a644ef45858e4602e210fc673043d15de2e588268acb15c4285827a8aaf28d43fa8ab88a5b384c36944f586da017a277c6e3106911b64c9809301a10bbe100936705dd0e663848aee8727371415e8d7086e7137c8884345879e21021a1c3af034e07ea12dcb6f144235320e8c61f1542293438181d0842728c43408d2a81cb03445028a9b149a05bc4ea40a981ca0c5c18680a884070eac64b41e184b609520b0c125169d04be895812e81771c0432e853f08da0e62050c435014222c40a38fbd053221440a281fb0176449c0a38295040e4c243b7820281770a640fd805d040e0a542068161068640fc59789f713d22734496837312f102860a28409009a10ec21a8c011ee2013414c87f3052a02840f0885d0f4202142bb80ba8143081c65c8295009a1fcc0508a890aae02ec2e4805923ce0d1433540bba072122c5a4859b0176161464340a1830e084c8079309117a21644f48b7501ce02842488acd09e9084e2e48a91238a22fc59789c11bd5078e54884ea831318d48c18f1d0426214a0a2c56508760e4c2b2860f16822ee45728edb232e189c00c8bb90aca183c21c83f307260a54103824315ca06243f9907909de14b413883d7028a006c0f182a90ff6154c817452d88d214b4820879c89df0f6401f852d04e10e4e2b2860f17722b942b2824107262d6c313801907264e9c83c8565168210ec11f840917720904194858f05c60a5431d86350b5646cc9828c2b09dd16ae3138b89060e44ac81e458fa08200fc3ce86f10e6e008c38c84850ee60a948ba8bc08acb1a542d590791772189c21893630aca163a34acbb90f8d16ae5dc85ab0f8e0e4c218883726c61bc430d45ab8fe6189c9d38bb90d2a2bb42a785ab0b191a5610390791772189c34a854f0b1e0fc48699363051a1bc413046959772189c9d38b41224d0e4e59a88350e2e1b8c5dc862701121a5402183930d2a010c21d46958c4e006441a87170dc62ee44698023222a03f4962858f15ca3b6c194823f0e3111262248ca48b2311a4315444988f230ea0fbcced19aa0b5c68a403785ae38b201ac03703ee00d21eec93312d216444a043ad803a08fc05c81b7075a03341d583e509890eb6224801d075a007400f83ab017206dc0d583dd098911de5488b571802101a1eec6310df2036c252851b07b91126224843b003a0eac01f841b0df21312224c5d3003b14f400e87130fde2cfc41a862509e631348bc401d8fe602e40db80dd003a06fc3ce86f100f6112401f86f1026f21c41f5912f0cd6170456e401d826e13cc00e80b9036e0a541f580dd08761ea4445847703d61a52445caad21a639923d4c2411c1202e406e8f3b05ba367209bc241026e12ac31390410f3a0e0200ec241111601ec3ce801d070204da00ec53d052a222c3d4807b0f3a0072445c3ab04ee0e1c3f980b903560a545488b15028e3aac03f937d0f3a429c2554031998a3d2c20c8f688017002c01841dd80160772442c00b17a9210e005884290fb002c5ed42c180160b022bfc00b0afd21ce0058a2890e3002c57f435b80160d6a437c00b167521960058af690bf002c5034013802635d2072c00b01c90e9600983a486b3002c1ac479d80161e7242ec00b213d070600581c090af002c524484580162dea420c00b1189149e005852689cf004c27344f1801613c2083c013020d141e0058506803f002c00f42ef80160bba28fc0130a3d208e0058822907f004c638421f8026087a41dc00b21e920ae0098c26904f004c555480b80163222400c00b17a11fd600592468de3002c37847c380161f0a3f5c00b18151f1600589ae8f3f002c3cf47b580262f7a3d4c00b21651e860058be08d97002c36544d78026135a3ccc00b14751dbe00590c48edb002c5d2475d80162822310c00b0c4102d600580b48ea3002c494417f802605fa39fc00b25411cf6005887c8693002c1a4473780164a522f0c0130bc11cb6005872c8e47002c4a645838016160a38cc0131e6108be005822e8df3002c98b46b78026271a355c01316f91a8e0058d2e8d2b002c4dc468d801646c2343c00b0ed919c60058b168cd7002c734410f8026043a333c00b160919260058bcc8c8b002c4da463f8026356a046c013011918ae0058d6e8c33004c5b9461380163a9a144c00b0511180e00588f68bd3002c81445e78016) (ReplayFast.packedGroup 6 0x27b453a40a580b200c43f980a5192e31bc45f89c0814b00e437880590fe606dc0188af306a600fc0478075028a0a547558387014a30f44518a75113a0c2407a8a91017e1a341d087ab0e8203ac05740f5815604b410282f1020a052421c853307862582052c585075a21241e540598062015e1c691bf192d00e601c8075086a32e40a2840900621fcc00486350cea1fbc7368605002a016c02b8fd1100a201c96f80350f6e1dac02c844923060f4421f8c5880b313ac54880a4807301d40a28409001218d46528c63007203d402c81230796319c85f846910b200746374123847e0224645405998c610d40a28409052a002431a912b0ede01fc176905118ce08fc914805910262e6a07acc6300ea10d40a2840900620a540048635089231048289183190a319c8d9854c80eb01d431380090c6a022c21684290fe6157c65e40a59796325a03ac63501163f7403a80090c6a022c216803110e6325c2558295071a02ac059819f0356217460881f080eb01d422d803110e60d6c31084ab0e2620ec37f80090c6a022c2168429052a460c7ee912b266212341e5857906120e8c3d387a5102a202480a40758c6a022c31d88570c4a002431a808b085a01d49728c6f1fba100c947805b03c501d631180090c6a022c21680a51fb900c683c8295001218d413b870f274e0f9c41a8031011610b42098075014a2d4493c936113ba49d430691ab1729029631284030bea460a03ac70f0e1100c63878835006221640188409274e1c3c41a907904ee1fcc03a87d513b6226c6ee806b20a611ec11f802f0cd6110c0c4811b0ae101d620493a704ee002403a87e113ba2eac984823f065231e4171806480eb01d41a9909080eb424403a8031274e18743878835052a0f2c11183450112148c5cb84ac80eb002463c8409274e09dc11f832905c601948d5821080cb18d40324031a0f24e9c3f9846908120f9c3878277001218d401886750faa276c8bc889b1bba01ac3028c7924ca414c11f8845100a201c01784430f6e1dac1e880a507c601d431e851e814b02947c28d5280eb18d400486051006204463c82770d6a09ec2b881890236196a018c7f31f96022483c93a708120f9c14a859903f600c482786bd0b6e08fc19482f11622050a018c59904ee00c45ac864a8063166413b8009047e0ca4171803114ae27d44bc86dd13d100c62bc863506a600c463c806590a642148c1403193ea25e44e689e9078a24b2004c2071c5a01d469a8031198a39ec00484690bbe20ca018c0751a6a019421e803100120f2c14a8cc501ea071c0bd87f3024604ec92581451e96153421892bf0df9071e004870f106a03d46628031052a0f2c03a8d3500ca41e43f993a7024604ec1f384c925be49e41eb8f4b01de00547c1854c82f703d4662803105320a541e580751a6a0194004907902763d2c2fc913d024605141ec83d70862153472486fd043e49648df825307123c3a091c0310796331403a8d3500ca04ec7a580e705323b8c99886270fde0f3a07ac07500ca10f4245800880eb0a6403a80f504ee0e3207acf0f053201d413b91be80eb00c4771807505963c3a03ac0311dc606c403a40f391fe02cc05587af224a171411c8bcf0f6a13bc3d0406580ca3c3c01882cb1dc501960188ee300ca0b446e082b90ab23aa2032c0311dc6019403ac2d11b81019679b8f5311f2002423480650fea4854620406589061002018c09b00622f1c04f4031806200242468d3500ca00242348295225633140738e7b0bbe071a032c2071c5900c60188009047e081c23f848508d234d47168f531cb63314073804f00ea03cc52a8b5f00ca17549918dc081e7081c7169053013f0a6c6e040758062002423f8f53198a121469a813b1e9608fc72d804f00ea0efc1038e2d0412039c8f5829920f20a54234840907b210c40f980671ed2061c395872f0e361ce4079809f02461fd452a8dc1083203d47544031806209dc0bd829916564844711417b8062081c7168f3704ee002423482950fe6121c14c80812256331473d8421039e31040a2843504be02147879175071a06ac0cf817b016613b60258022813709047164031848234d479b8cb9013500260048207017200c406e915e85370b747ba409b847e396c35c8cc48013002435b80310482026c3fa82950532295483c84191d520a6c6754419a4920f9c8d9429b858e34da0f9c0272339026e0188241047e00240a287f51f5a07cc04d8187081238b47a98e5b198a00ac03a804f01ce467207ac14f01e907ce004814503e61fd47d687bc83e71adc004409b8012051404d8d3508de3d4c7d687f50da5026e0f9809b1a6a039c66241f38532265c0f98a6d0062090414a8009028a0c2478e8a47048a0e843d18781154d013603591be8013331431a808b001210ac7b440098c6a022c7ee8cc50c6a022c0048418806318d4018808b009a0a6c6628d35037e10662108f368537013431a8031011634d47b490870839013631a803101160f2c662804d1ed210647a5805d266222c430785aa809b1c5c5ee86350062022c0048fdc80631c5c0188145009a0f2a018c031028a0f2c38b853d037e183c7718da10535013669a820710b211bc4928f5280631c5c9a18827009a051438b843b00623dc414a8e490f42300430986870f2a13b2413c71701724d0a3fac2071e39)) (q (ReplayFast.packedGroup 6 0x6fc438805300ce019470840678796449457a938b02ee17142e5854f01e62b2c0d58b5d17e101967a388751d9e39cc12f8ef716620b446d140538fe60124378803f03b621c41038075086201440188aed1e8d01460248021040e01d420480090c6a0fa42f58039086a01442ed91490ffe1c7488f850f040e01d483c938b1099014637880090bd6081c02887ff0e3a1f72028c0090c6a31e43004049840e00e4010820700ea102401887f3052a002431a8049086a014c2ed802b00ca019c2f5805101ee452425787ff100a09c438e873107b21ca41f688f500d244ac52b80fb23463aaa034cd0905a6348a033c06500923482032c00900a6176c1038075009210d401083cb028a102414a863501ce374c76782d11b4601948958b511ff246640988767063a2c9a032c0431e7a11bc5af827116a20994246828900ca3bda029c2070092014c7084065836a11ec2d64053840e33b40738027001218d463c85b28093081c03a843101d5008602980490042048c83b40538042050c1038039047e01d420480090c6a09d42be40498042050c1038039047e01d4018829506522f1c1718049020a41da024c409001218d413a8d8f210a04ec72340218286081c0108bc726b21fbc01092e5040e01d45e3808f00b20c240a1868d07421e943bc87a30f021e9c3a287ab081218d400486750c0a200c403876b100a1cc463c86230c3a0c942a58713007208fc29980310fe641e414a8387071a00749088eab0656061c05580b32286070c5dd881d145e147c31e82ab00460124032806d141a09b41c7802b00d2019c4c180e30fee1f640e9827902260b7403b81710496014c7a4855b1e8101b6450802b00d222643f68ae680cb27a47fc88a08043081c01880a5071a0294103807501d601b41ec84090c6a002433a8605100a1cc43f78039028a00c414a8743005e0084024801500d24b7c03289f70fda27a2010c207052a01d40a280eb00da0f640528743005e061c018838707ae11a421880590612050c34683a10f4e1d143d584090c6a002433a8605100a1f4c39d873110060c942a587130fde14cc05f81af091a44ac0109143004601bc032887501461fc2032c2070062029403a87f31d560a7c075843100b20c240a1868d07421e9c3c9800918f208fc204806521aa1ea205fc20701d601d41ec83f7052a05143a1802f030e00c41c3832b07ae11a402c838f0d1a00e411f830908121fcc83c8635088606ec755802119860f1c5b680230a1a01bc26184bf017e039c6918cf300d2279c3ec81d302260b740b885ef0ac23392052c20700ea03ac2048635028608fc5e98dff05ba02942ac8d8e8287081c01c80310fe641e414a835302861fbc389832500b229f45e5834b24b62cd427a80e703ed050e10380750062051402c836102860d4c01c84090fe60a540048635065246fc53e8bcb05c60d34895908513da052421891a5025e492c0ed813910b2195436b4149840e08fc07590d3178e357a0a1c20718f2002209dc2dd1b9104163f98145070e0ce4908801d071a02cc05581ab02760ca4082884d010a2c5209dc205065210341fc8435234a1bc44384123840e00c48d9838d070e08fc03a8145081241e4004832905c60a9c0758c79086201948d288591096147a082c01d242228bc42640a5a0ee081c03a814500621fcc83c82950fde1c4c2a583250c460294075806d07ae0c64303883d071a3aac8958443035e1232052c0a515ea1aba036c20700ea0514335885900621fcc83c829501ea003c00d8b350f7617048bc87d527164094218832503c20ac42cd916500da0e1c61040f58fde051433588590fe64b7c94c8a571d5615643ea84df22ca0782075c075028a10ec21a80eb0a9e223c3f780151fa2188c96f80f510b2116433540f58ad608940fd86fa81d701d421d8435197200e40a2840900620a540048c010a32152c075823f01ea1244245912b010a18d419482e300ca42144f49127159a357a07ac0eb047e0c2403a843b0a9600cc65c868d00b200e40a28409052a002431a88590a4604e48a787a30f020ca41718065210a091406340eb80ea10ec2a580310796028604480a080b301d40a28409052a002431a84ad09ba273402c843b086a03ac019848b22560f8c85f8853047e301c04483ee81d701d40a28a7500622a0414a89490236247c052c03b1182069442f405980ea05144e684ad00621fcc1ec8a7500b21fbc4a4811b014a1bc424292e510e229ec7858af31b79029602c87ef129229d40188a81139a196413d87ed166a4b7a02cc075028a12b453a80311502273414a8a7f0ca2016405286d704f644ac19b848d071a3ab40048c79007201d42048635036a247c017811b05760b14747823f1b9902960188075028a12b453a87f30de20f64242887114f629fc54086511ee501660188075028a12b453a83d9139a1fcc14a80590de21214892887114f60e1c785405980622a0453a8a7f0ca2273436b8031070d00e605280310072325c64289f706da273201cc0a500b200e403a814500620a541c380eb10b2460c19b8195034e010c42f40eb80620294075918313ee27a432c8cc881d701640528295225600c41c3833718fa12340da8c51058a318a052c059007200c414a803f014a449420d848501d6111419b819481d7106c57a884b192e085495f91a31146) (q (ReplayFast.packedGroup 6 0x1f845bb41a581d62de411d81c701b649143f093090311036e07586310032069437880eb01b60cd42f281d7047600f40988b79042e43ca0d2c0eb0c62081c1f984e70e1a1bc46a14199810202dc139838301d6120c4c481e705060c1c19483d5057504a688480ea801713ac956879e800b001400581bf0902040c25280ea800b002c00283ab15a1001609481bf0902002c2428103034a06643b980051781066610081030dca17c424f87cb23ea090406e8321161220f2094c1bf0902002c2428103094a07e4094803f0aea13ac39b880b1182113c4e285a508aa49fc37986e50dda148412985ff045e0ecc1d7834f0e460d9c0bdc17b06f60a5a094c1bf090a14b4581838320821cda005c199031610c40df81a5025204dc17a800a8253076c218818b0251076e0df83d7086206640d28bc7047e0c9c1da814901ea030c2fd811b037637120d2c481090a2cdc656910909461b9439b80eb17822f1c3e54199831610c40df83d7090200fc0cc8b37195a442429a80d9003e07841549288833306fc09b8199031610c409480c3090a0eac1c18563166204e407a8655023a37120ccc18b0862002c1d581da82f30a4c061400b837e0f5c378803f055602fc0df80c3090a002c05588c10526097c6de400b84860a4439b8201037e12140d288ff0332067c0bc800b03c63c2a0d2c7a10e6e08040df8485007e06941fb825d05de2f3c2a783b10bed0aae6c58cad221214d406c82a919d1076e1208129817e08fc15584f3086a2f1c1eb81db01d6442409486ab057104a605f843503b61bc411f8329025230f4832884c8573052406187ed02850aae075862f1936381c42641a59182069437340bf89e610d423480eb22121bc4121885503e60aac0d18149062202c42c380be8557322c7678ed11dc61efc733429d84be030a14dc1bb01e9071608b870b03890a6613780ea852f017c25e805a852b046c18b853918890a4e09c858b02850a2e25e80de801300241cc428980121642005c009001509de004884284eb00241604271801215fa12fc00910dd094e0048500849f00244a8424b80122b620e0c009038108be00484f0844b0024283401f8012007a111c00913e5087e00487c2842b00243f5421180121f12103c00916d507fe00486ca83f300243b641f780121d720f9c0090e7d078e004873c83c3002439641d38012160a0e7c009045d071e00486f88377002435141a3801219120c4c0090c5505ee00485e2817b002405e41718012174a0a4c0090b01051600488f282870024263413b8012131209cc009096d030e00480c2826f00241ff413180120f92097c0090515048e0049238820f002491b410580120c0a081c009053903de004829681eb002414940f3801218ca075c00903fd03260048ae2818f00244d140c580122ba205fc00914790296004896a8147002406240a18012285a03cc009140101de0048a5c80eb0024508406f801227f2036c009117501a600488b680cf0024577406580122aea02dc00915e101660048a18800703040fc800280a70dac4bc89cf06be0de44df909d13f1014612c82fe809b2714081882a80930afc7564039944225c4718403186a60132010c2c3192d007616d8c3e80371ac47da401598de10bc71a400985320022008c28911fe0bf480c4009840e01d4010843900721024004863500a208fc008801b002a2b941948c7905c6421472a40158fde223c00a92de80370044028820700ea008421c843b007200c43f98295003a00fc00d84eb017215d4227888f090a112c1c68049081d0076008805106121a34103805900ea008421c83e9007200c414a801d260a45e4572401d828a1024004863513ee1c141d488c30f4e1e8c3f1878113de26b44f2815b210203240738b7f2109006e0088051040e016403a8021087210ec01c814500621fcc14a86f1007e037400d84852496014c45f801d10ea230c2588f0280a70a541038075004210e40a28051002210ec01f801b01562174548805b04b2223c1944049869e00762cb8ba909fa3c2a00dc7f30a7a216400e888f07ee0d3c30185968023014401080111f6a00848bc8328802f003c2d64011840e01d4010843900a210ec83c8525002e004402491790391004600b820700ea008421c852507f210ec0a2803110b200442e585c109aa44bc3dd859b031a003c9b082608023081c03a8145052a148c42c805106121a3402c8021087210ec01c84090062002431a801b001e0044012803f07b60f2407a84e110d204e463c863b229e014c3d387a3048a095409787930f02031c0d19085245e3a3a00dc859040e1fcc14a80090f7616fc8bc813900ca014c895876f26c2006c270863f15ae200433e86d680cb1bc42a18687026d014e13d867d2609005e1038075004210e4292814500620a540fd8017017221642d1858d04c21dbc35e867b03e2172c90d401783f6081c03a8021087214941fc8051047e29cc21d814500620a541eb83d9002e21742e88106802f07ec00d81dd102e014c26a9179002d014e22b84e080a3081c03a8021087210ec0a2803120f20a5412186fd0a9a3924292805107b2012403c838d1735014683c9189159204e2024c64d257e212c12740218042081c03a814500620f2c02484352452301c050404980920a5410380750042014401887f320f210c4378803f03b6) (ReplayFast.packedGroup 6 0x46008828d0275004600880bf80f201f611d8a56802301e401d80110276208c25484a30942036411f823b01aa1bcc07d843500862e9a008c27d051a3e7c0ea80eb044a04bc1d88011120101ee2d085c280f308fc11d807902fa2e6a03ccb3100f6001411d823f00f207cc075803b094a01f449a8c07017e040a03ec03b094a36147728ec90a16030a03dc079047608fc34881f3126a2af203cc23f047600ec148817d00fe0ec415d807d00aa1e8403d8fed030a043c24f80790e6e2e3c21a90990aa243b4547407982fa0aec0db807911da14a417384390a762a3a087c23b047e05f415d8291076201f40c282fb00aa3fb403f8513039e043c0868079056a00e42e641cf847608fc0be82bb05220ec41d7807d030a0bec24b8513046a01ec01d80b90aea1cdc81385e507fa167c243418580fe2eb203ec23b047e05f415d83af076201fc148807d03e20be4172864680fb08ec11f817d05760ebc552807f00fa067c0c280b9039e164c1c541cf833e02e403e87370076121a079cb9b076a0ecc1a3403b847600ec01c823f1bea08fc01d82c31b0902d6184807881030f8c78e91830b721ee4399803316a2094c18d88f480772a2401d817d14ae020405a812481032a24040817d1e3a0814249849d16a2460c8b7871d0ffe175c13d40b5836a144432181268103040c0e78a8901e603ac11f843b245215a421a85210f9207fc04080b483ff07cc49a820481e703cc54481db82fa295c1d8820504ee040458340f38c2217cc07941cf80762a241ec848102ff08148d18b0681f703ec050403b847600ea05ec081007a02da01dc23f017a020405b803b1736073c0f9817e839f02f404080b700761bc405c80790876076a0bfc081016e00ec1f58415075a05fa05eca89017a460c102830901d615a40f981cf03fe09ec78e823714ae2c1c080929104ee0ac45a889350d220d0c36742b194ae22b42878a53071a1c3449a40bd95123c7411b820504f6295c1d8829123062c1c08082e914ee184407980bd09262d448b78fa70bad09de1028a5705d22c1a11bca89045f09ec2b882d5040b08fc984417f85760ac424c8464821f0ec417482ba81430aac4ad408580aa266a03cc01302fa00e40be8abd002700f4009889b00f209dc05b407981c2004c44d8bbd0762206c14881b7040200140be8681103e136c79f855680df370c62440598142016403c82eb00dd014640e8435093a0212009c54f01c200f411d807f02fa00140db83b1021201449b580130a32043c49c830d063628e45208ca1123d043e002817d00fe29e42058435144d004e070803d047601fc0be8005040206dc7d083b1021201440bf80ab040a2a442df819f0026043c02585310dd615cc2ee417f836e00140be8667016e08dc040851d02fd07be16a8a2280a30804002817d1f7a014418080ab00f6020437586f320da07bc0bfc81f045e2ab44b0932d029a25ea084cb2922650386100817d00fe1f2c37186e1173600f47d0823b0522170433780e1155e042403d888082fb2f1c1a48b3115f204047c04133a222011443d407f80fe0df40be8715026613ac16281df068205fc19c8291161600f45f542c580fe0df41bf813302fa15d47bb82c50e2a1f9c5de923f16a60d42162c463047905f603f817d06fa15d47e7417d82fa00e416242cb8566153a162c13302fa2af2161c2dd1dc90b0618d89f482fb01fc01e8fa10b820df4223807b089e04cc1d7823b06b205f41bf8567099a153c2cf8aed242e4014752417d82fa04cc03f837d06fe2ec444e80391b0a3b6c772899d029e25920bec13300fe0df41bf85550a82173c510817d16de35320bec3af0aea00f42238fa1031617fc2e08be312c240240be88790a4a10420edc2710e4a28846044133875601fe1608177086e01fc1908241052208fc1da9395038604cc1f58b5324b648b2099c0dd037a12145d98133151e3be4061407f858205dc9c482910dc20d3c07082c102ee4e24370834f0dc6107c161807f17420a9443e8b8d03b50b0e160817727121b841a7829115ea171410085b110ca2e6a160c8c1058215d41618463007a48f4227834f0dd61b8435683b90476075c18282b085872e6c160c291064222242ba8f77064e427416082c3014a246c056896f032e25a2161cb4f134a269c1bb8862858342744bc892d169627da15fc3ab048231ba159c45107e216a425084d522aa0dba155c0a5097602b2149c59305250aa62c981490527433c353428f8cee4e32139cfb50ce6051c8328555159a4b1442e42618cb214dc7b6425d873e03aa129c0331d3e2d4478e8a6707c503ce14280f28463458c0278b0e845f29e42388aac842f109476341e3999e11e43f441db85760acc8c041bf82920c5c0d141b192660c344fd41a5a21204da0ccc87f1b35036e4d8830d1259006606d83830e220e44139861524ea117c5548019001e020459a904a81b7069406d813b034a406c1398599037e2c0c4c481b10de202cc0ed80db010249ac38681ab033e03ac21a804b08ee0664418881f0185076e0758241047610d4110897708760a3c2de9133184506fe0d280db03b6062c0df41db81d6069406d81bf02760f5c09b826104f6030c27d8655260a03d42188230837f491409d41a5969a033480b40db81b603ac31882071b9e071c5bc823b037e10c40d241bf8d22))))) (q (q (q (ReplayFast.packedGroup 6 0x2f2098c0bf0482001481c83491b0a3b2403e8c8b081209bc5c187b11f463b8c00691631c8104be20385bd0441043e002843481ef09041a48d85191600a405f800514f203da082c00d07d6106c29e92ad1531002e006800a81ef01f4645840904de00347648e411dc6176485183d2817f2ec403ec06700fa4bb403e80bf0856331205fc42900f9022e64582171db5020600691cd18a101f6148807d14ca0dc45508357132a05c45268599019901f653280d1006219d4368808b001a4e7c3d2877900fa2a84081817116f202043a4407d811600c433a86d101a24e7c3d2880903fa03dc082807d017e4542082c08b01ee18dc01880d10cea1b449cf87ad096a0e3c3838679105a1a64545817120c62a6a07bc08b006219d4368839b017f194c0184081801a020423680cd0262040a040c59908d901f636c828e80df0034642802f04621e146e54067a27200c605f853300fa01bc040806700621a4407b8105006e105c20e80eb04fe010c82980ff05ee0e341c381a70a22094427640f780de03ec01840bf80fa003405f80f704850416037808100ce46cc29391aa81ef01bc01880f701f7071c08240bf817e01f40408067001a2cc465e918304861a2c344861681ef019c037808101d60a0403e80fb23663ba407b40fb80ce01bc04080eb050201f438685270c161b1c8d580f7949e244a05fc06f01d60204018800d020610b45bc863102620cfc03e8067001a090c5278f6880fb2a34018884f01f601bc07b807d01020904018800d02620cdc05f40fb820a00c207bc06f01d600c40068b79020901f60378081048203ac0338031001a426c2de889b01ee01f45c740f7a13616fc120800d0e9a413c9bd90530ac60e34288858903d6102c68c82bd04ad01be040806700621c541d583af00de03ec07b8041177a206c5c78dfb0dcd01be03780fb951a03de04080d9875601e2037c06701020eac38a868f0cc61a441d7803100de169c78b80bfa41e07bc6cc406f80de102a040c03107022a34033806b006200340408c9304860c9c046c36906ee2a02040c0bf006200340468080817f1c04018408d800a05f403f8c6b1756020c0794081848603ac002806700621a2c344832518d61f345e3883c80e701cc704407d96f21e7201bc195172610bc4894015852209041d583b3007601ec8928015175200dc787407b92c62b4a00ad12518d6001400a406780620a2c033403b80fe1f3a018c00d153e00c4293807b00fa00ec6318dcb1c5a32c402e403b953e00c4293807b010201f4075826f14d200ec10e80d9011a2f1c05f82c701ee460c8d98c7681ef003407291b31d52017471d40e5801a3c7402e885281b32a7c10e803100f60b7405fcf75017e017466440bf801a397a046c00d18a2370402e8d60810b1ba41514081953e00c4293807900fb0904008407b8a4e0c9c008832700f300341214031953e00c412084d3002100e601c8abc80632a7c0068243064e03ac018826f007601e40928b9323562de40814079953e00c4075826f007631e403c805d18c631dc66491ab05ba460c5e38c5080f300346e58e5f05ba04946b0405d81d609bc2f68228807700347878c971bfe39148cd86d522c500460818219001a00440758b79048a022c550870314ca03441b884611f29004602e8b85002205c4234803a80bb00440b8846900760a440458a0500ba01fc0e8405d82e201565468fcc807710dc0068a8d0aaa15042e78f2d1caa32f49bb8f68802305c40088291154208640c58a9f0ca600ec2bc8b850922004c564403b87620d4c550808b0d8620a43be826d011e122c22880e5271211b2012c00d1cae3dbc76f8f3326ee3302008c17100220e2c0c5807f1f9900461a9837d0d220a440c5808b002605c4245845101c9003e123826b0b921dda006c23b001a004403c822e801b0174008800f08d201e403e839f0756003411d8205260a00ec012804323061dd41f18291084a4bd478e808107a21a0c89e87b905c61e5c18f403b80f2004411d817e801b017403e83af07620eac00880790076003402a807b234602342fb83de80f7017400780790076010c829848e80ab017403e800f00f200ec1d5808500f6468c960400d801a0154373408580ba01f41d7823b017e02141ef800d0dcd02fe03e80110be6076a03ec05d001e01e401d80eb05060d0c373807b8086122a02ec0bf002309f411d80eb047e004402e8aa31da601f403d82b7066240145ae83b7099101f62e385cb20dd01ee4a5841f104a18344ac823880bb08fc11d8011173609f4008823f01d6017496c812480bb08ec03c8011190a08fc50e805d143e21b40aa896c80bb09f4119823f01d6003c2aa854f00ba0804092405d8ce6051c40b867b0d7a2e9c46485bf074a1e62008c27d01d61afc1bf837d047e08ec092823c801f003c02e827d047608fc07586bf06fa0cdc00892df0c1a0aea008c011001e017413e80eb0d7e0cdc2a6913d047e3ef41bf837d03aa08ec1a985f900f200ec48087730cda413c2df8549047a167407384b30c9201ea02ec03b001e04ec11d823f002201e425280fb01d60ec489e817107e20174050877500fa226c2a7407d894a1dcc0f385030b5e153a007c07900fa08ec09d827d01d608fc06c81d904024074007935681b309f407580790476295411f8a1d07721c5407b867f0dad) (ReplayFast.packedGroup 6 0x11c2dd81910ea61b643a287e30a2e132c1de8156808f187c067818f0e0608641bd81cd02d2058c02380690efa1e1c4068269129e18e412285ed073a450c8c6905303163672034c1350e8e20a43f281570d820ef436c851680c71c0c2c5837b04da1dec3bf877d0fc61d5c41480cb02be064c82386c112ce13dc0e586d90a29018610c858b06f60324051806900da01d40528093152e0e54060811903ea04d43a787550d0a018c03085c90efa05a40b1816500ee099c062871b048a1ffc8a1918d0c0a414c6e040e386f62b843ac8a96813b0c8490b40658026019406380a7001a12ec4cb813900470fc46568577125e0fec21a83d707b203bc2f084d9004501962a58065014202b40528291126602744af82cb12d2065c4b7909d12820d8c0b7409d814a12d405640658a96004c04e837500c9027656d800d012a485c51b83150b6d02561d5816080cb004c08c80650b6e0eac4a240678406322a032c00d0612485c2a584e480b3004c120800d12f9014604e80ac804b0a6c7724015802603ac03e8761002a19d42a580a1013a009404a8aad14da019414a8ab6804b03ac03e8409001a30ec69a8cf51a36176402e4015802609043b080eb04de00342a79217126a4cd2009c291002600540128a57040201ec4b1912b086e2cd40c186d70ab23a7444f8ab0804b0a4403380150026080403d843704821f2c371802503720104028885e804b00340ef817502ee0c1412a852b067900561be801501b20a447cc401585220eac03c837d075601ec0c580150062009418d8059014a17f44b28f7480b300c45508653097239f2012c0311dca483c54a40158316270c1d58013001a00940da801500b239046458ee51d92361435c82c919f101660f7805880a3062c3e3401586fa44cc1d5800d242e00542a74025802a0df41d58025001a0422012c3ab001a0094009820105fe079c5fa80410dcd0096009801500f60eac0c5837d0a563b948528491156100560c5837d07560ec4009820100f61a4c91f87e7177a1a04899802501c6066c84d80410b6a3f4437785bf107e014449b818d0029038e30d851b103d00960069053004a028408d8d8500b3371415e8d78804b11a42ca8abf1a52314c6af8ac126ee07bc1c940159e360092009c2910026043c234807f224a05f4002807b001a01e41d5832706420afc00a803525d22ea45388cb9009e4ce41dd9201041647043d880e901c6046c089814b0e3601648d7861f04921d6c0b68a5a80b300345388059079a092473d410f80260fac03f912502fa01e41d5832106763d12009c241002501ee4428019021e04ac075813b26d60e0c120858f00f600140be807f26164d543fd82d713b101ee08780eb26d609041c1820100f6295c59a84a6821f01f400c84a5025604ea066c0eb00fa043c0978019019a12942cc813a825f027400384b5011203ac03e8d310a6607144cc410f813a02246b587ab0eae1c2c34680eb00fa14cc087813b02ba29640958139000e0c8c407412b8032166424380050919043e006931481af44242188490815f00640b5409d814603ac03e809d015e152c0e08295019d02be04e870b0a66037c18e8d6b0f4e02bc2a7878d013a037c18e868d01d6046c32a869d05c2255c05840a9849629d41848033000e14cc0e24033806602b405480eb00fa003405281fb12da12d42a583250d121a2c4af8125023e2de42218d8e815303ac03e80ad0cea02942a784b51b9e257a019c0ad129202940038f7b096a1c2c1d387a50ef2257c075800d16f209145b08854800f001c019803d812602b2019c91b000f00cc049803d000e09044204033807a001c1208c8b01ce029a003c007012a024c4cb803302720206075807d0c6212946e7910907e6114c2a784310bca1172019c007012a024c4cb808f01d601f409c910908623f32003c0eb00fa001c2189109007a14cc09c813b01860f5c1ec80eb2212068c0199267028500ce08c809703f60f8404780eb00fa00340d183a10f4e028c3a2870b0cc204ac4f89213025a033c94580b10af209d440b80d70af6135a003c08f01d601f4019840904de00340038bdd1256436c2244007811e03ac03e803319720034121840904de001c6628ca507a21ec43d98fa30e42318c633919b0bda15741134007811e03ac03e8033081209bc00680071e6e436c726400781d609bc03e8409197200343ef84e323861ec40038fa313c6396c08b8125010100f60068309048603ac01e805701ee0e14054830d062e1aa404989811cd60a1a054c309079e1b14054410584fe01041a185ac81ef002c1378f0f192e34540c580bc80af002c1c689911a2a0e344c88f0f00ae062c13780bd801a04f201ec03d0482226c044403d8c621bcc120803d256e3b9407a8655018500f6140824100160e3419e400b807a02f405c844700fa02fc00284350016300414881dc817b02f4252829100fa02fc082810f035a068402580f70482051c0974105817a03dc05f8241007a04120a3c00d0a962552082c00500fa003421a848707d6106c29e810501a62d5c626895480530b347878c971b1e00a40a682d5026308c472340bd817a120c05f800500fa00f421a824106b203dc1a4800d0262126c1fa8b7908aa405c0de885b03c904c61ac807d0032023c10c81430522068c3468705209103de07b81310906)) (q (ReplayFast.packedGroup 6 0x328c2a983f1093a0fcc26885130a9e1bbc41c8210809b01040238bc700a2000409b848b00860f5c218804c80a3015c02340418082014200cc019094a04da020c047008203ac0928001026e27a42528659003227da028c04700823f4459a800100a23b9406d81f30cd242345d340518002465c7724041824a2cd4023800102fa4dac0208c2b0a9e014420f862d1c7e15642f28ee5061e0a4494f82a700ae09cc2b7903280af00040c44051808e00041448b35052201042a7812526d6011c0008c2b1dca0c3c4f08fbd1062468c1398642808304947e88b35008e4b6482980410cd22e9c00086430311010609292d920a61a04023800100a201040c5911501b61012028c1250e2a4e2486e936b177a16d42e18c1f10e9011e2aa8675006207e2019c02703f100b62488188804f01f4075401d808a0094216801c804b01147174023999245c4628401581ce318a005c2f1075a45d41c6801f054a02cc0698a90801349bc49040078002192c000919713b6036a000c00d0016090c000807b000e02e42758005001600f4004870d00d61a24040860b1cda297a004c03d00160004003808f00f602e40048081043d0026184868d00f614cc01980150102068c09c825f028a03340048024802b01ec05480c7019a2632003c03d00021a3403d800b01d6003429980230862090c00a91090612001c5bf80270346052409c80f5053a0514091802583d2476c3d540238016008c65c8025004f000403d803d002a001c0fd800b081219d42a5870d00d60c943448125088603946174025800201ec01e8023002a03ac698813b0346052409c80f5092202a42bc83c48047002c03c4001801600f4075826f001a10241218025000233b404d8dcb260e318a000c025004600b401380011e1d009e0168431004a003401e800b01d609bc20480272306319c6578cc903021254659917b058e31f2013c027001a00f40058243005a00948f580eb04de10241c38051008e3d1419b80e721b6214a023c0eb04de011c02b405194c615645614027807a002c0128026805b00948f5800d007a002c121802301d609bc204802d00b201440134059807a03ac1378023004a00b4006800b0486460c66482dd18a2021c63b405181d609bc02c85ed22c601447d18d1b0d2e34e202cc00d10a6015c6b091b317d1015e0068853010e38ec1638e5e80a303ac137804781ce436a016cf0f192e02f468a4025801a00f40058243004603ac1378409000a32e40168f0f192e3bc47229163004a2f62016c409001a00f4075826f0016008c002802d04862f1c0238d6105ba397a023c00b000a003401e8243178e00d420480eb04de008c0168cb9013e0eb423480eb04de17b40238ca507a20e743d8867520fe0ca2023c3ad08d22f1c075826f22c601743b886750f6e1f7c5d1838d070e0ca415281ab0166220a016ccb9048637fc04d8dcb1c12318c1d6916308d2219a013cf1d23663aa41638f74804b1dc43db87df005a046c1554023807a023200ac03d01d609bc1a98015001600345aa8c85148e458c7d187ff0ee21cc43e08b7f19da47ac37b87db00e610c4690401586a6002c01e80eb04de0034204808f04ca32146e5802701ce436c523400b807a03ac00a8057002a00f4120800b13b61a52005c03d002a008c1a98015007a001c0758241001602246884023a5fe011a00ac059007a09040328c8b01d6002c00a80510812008c048807b01d600342ca92bf0cde06bc0128b791dca3904061814301ce06ec32b805d1a1d009613f828102161902011c059048201946c2802303823b9427b8ed68047019401e824101d6002c00a800d0b9a008c120806500f60092032c03d01d60164137800d081200a4075807b048200340f2805fa42e05642a791b30cd2226c4bb4059807a0904075800b0082017c0328069033a06a40da8e3f00b22ef41a686e701060b3c131406980ca00f4075800b00be005406b81be80cb019401e80eb0016017c00a824100d202460c5849080d306d475d406580be00f403d808c80bf010401e805f008e019402b80ea80cb00f40358615148a153c1f8821e80bf3f1c02080eb071a03fc1c28105264d011e07b80ea807b00f40098069008e0c9c34080650122017c4b78a610126046403f812519a9024603586c506fe16dc50d830d128101960238327052200f40098065142a1b140d885b680cb01a40238671064e00f40328013012e02442db80c100be1b1418680b0812f25bc1b180ad014a02840b782a912d10246123836301221b6c30f8333026a0322048c24702ce0d8c00682790eb61e0c09689e70f360c8417f829f065901a601e80650026269c034898706fe01ac2a7406980ca01a4193854e80d3004c148897f007a269c032899f018e029c86b87830ef21e1c123861f072a01a44d287070cba12ec36f8139132e1a8414989a080d30034035824306a60864134403d85220194009800d007a031c053897f0a9e0c9c121821900d2261c1b290d7048e20bc3c14069864e029c06380690976265a036c61f072a1c0c34d878921ad01a606380a70d6a003403f84b5133221dc7e640638ca234e201ec671007a011a030c3ab048237fa023c0650a9d00f61bd829100ca003420485330cea0c9c34082430b160864030870300c6024c0488099012e00f4076818f019e046409a869f01e2) (q (ReplayFast.packedGroup 6 0x34747938f39194e393c7d180f922d608343a5804f00e2000a060cf2f1e72329c4238e4e817f02c405e80a900b208fc00f82191e1e2f1c78380bf00e6295c36b8785225619f42f68e9d15bd02fe64b87271de6390c33e81ec816302a402c80b1008a070c00f8219192e363c5ad814f201102f642780a9803e02a205cc0b100b102d66ae8d9b167a311a058c32101d502a60168219014301149ac408b843201147c4824c80b3022c00f80eb086e01a4016817d0432016404d84e9014222bc4f540a184320282051c219143e1b5c6428d7700e701cc77840a18dae0b4c50e408b824a022a04dcc8126da3bca045c01f00d3347c639401f803e00b421d8069075600ca034c01f005a10ec00f82190486003404d802d0222019404589d7124627ac034408b803e044401680650432090c006809b0116070c1898ec313a5022e10c81f30485019621182d319160194217808a8137007c04cc02d0d21007e01c801f07560256427843b013100d605689270149007e00f8035075a11a41d58095013202a40008c408133009c4ea4095803e00d41d5813f01f500d66078099003e0864121800d0e4e310423483550172399453c819f0356193405a81d30acd007e01a843b006a102401c83ab003e000411f8c1b043232e4393915918821da43db809b012a2cf4106811b1b8102562828d5f1ac2487c16e8e58806b00d401c83ab004e007c3938095188100d601c83ab004e007c42791f7084211248ab8fb718a5007e01c83ab003e02a420480a1043200d40cc823f0146367479680eb029e09bc11840a988120eac0508001047e028c59e8198803f00e41d58027003d028e72782dd1ab9007e01c8199043200d4050823f01460b7400f8e4e814708fc0cc80a11aba086401a801f809e1e3c137801e8143311c16e8ca6813711cc39a913a81330864510839726b500e610c8038812b2ad4692921f03c5024e1638e8c81230b741e040899d5a19f474940779d2633f43af8e38802f0864304400f801a02241218187001e005c0448077012602441c691bf1a2902460c3800f002e022403b80010756287c047c32700c501de000843b00f2023c1d5817d01720004405848500ee2ea471a8bed1e15023e2ba80b9000203ac21d83d910161214359838d02f23c2a00bc00f00022ec40478017001e00042048093030e024404a82f7001a090c5bf8097235633fc075814115c90256048808f002e03ac00780010812024c0c38b7f012a10e404b827f0502297c616876303f607c204bd18304f64c1478e867d01c9025636486c7001a090c075863116f20b7c5314091801e00040c380b901221b9437692fd087502460078001030e02e400b80eb001a11343cf408f802e003c00084090126061c047808d01720bd421d408f817e03aa046c00d0dae32145aa8a1f16fe2954041c67d00b9005e00780011762036484e8711001e000400681871152185493a808d04860ecc0478083002e295c05c857505ea05f437a9008802f0ecc93a909d002d020e00087110d9a1a9484e888724ea18540a7809114ae005e2538083002e03ca048c17d0a122ea2047cc850a1231ba046d09d001e023404783631281023e0358001048230144b6408d8e221b3484e800f0002024c0c3808d04821fe4148817d1f8e290c1318a4b0679023638886cd0c2a01ac84e800f000200341b1824107720a440eb8a43060a11ac04740898316003c040c001087501de71a8c6f029e2ea2031c43915ca0fc410a814880ab0a44033400f801e00c433a802700fa061c081909d0ff6018c02a8a5704e215540be809502a10156013803107560152031c24100ab09c45c5807a801f01f403380c10062009c049805515420dec0078a4d00fe018c547405580fa019c0608031030e12f40bd829700aa01dc2e4869b104212241254055897a009c03f8297030e040c0b8803100fa003412580550ca2078436b4077949a12f403b407580da0284052892d010201d448d4081815a0e442cc886b07b901d635a8067012e42744a0406d80ea24b4033800d014a187c05680a1072a25bc4b687030102027449d865f00da250403f80891236065c0a482b312d10226316859512c225a432886990ffa1aea040c96712de0004130896080eb0c9c49680010d21019e12e8a0300ce01d484e8a1480eb26b41bb8075141a0974501806701da01fc68a809312fe004c21b8f071eba284a03aca0d04ba280c03380ed00ea0d4c1be837f12fe28544d680930b16047432c815f0eb2411a033c933010228544d6807501da019c25e8a0480cf022450989ff007a02341848321075609044fd859705420d7491980671e1e1e440a7867d0f15023e76d8b2f067a322c1a4804c811b27fc9b5897f06c600f40448a13180a03b49b5897f01260224509831b08ce084a044c675064e02244d64081935a020433a8327011300c401e8690810303b44d68a13010225fc0718a0c81031ad404089ad0026284c044831b141e3b6a044cf7f235d020619091ae80f7045c18d806480d30eac21340659db600b46c240599be200b45cd4051907a070c099404d82aa0bca023c25b1db501062ef8f84805b01440208bc7008e00040169053003e035c09b402d809a01040238bc7024a0144057824f1fa20904000813708a221d402c802d0ab2315202cc2410352067423f85e5086a) (ReplayFast.packedGroup 6 0x234c1fb8de105220c9c9a48ad324a500563e78173107a0c8415640058006005400f8241000a000401680230a963d1426f80208047000c0028001005a434c010d11113d1007e1208003002a00b4005801f241210d40118bb7015e1244245824f0b2a008415c8ca315f644440e04021800600b49048023176e02bc77c82b8803f0054016800b0862007c05781290571007e02b80158016005411f801f087603ac05980ab01ba090424283d709021294010862905710086001820f0652096401c81ab033e2a4402580d321724d4c0868ae5220e030a00fc00b002a037400183ad0482009c6ff40158876002c120803f07b2008421c80152346000c30383d9024e4d3c7e883f7166a18a41eb926d0c9e007c8298040803f123460f855326810056120823f006a000c00a8c63003e02b2020cdff069a0d8201fc0030482002c11f84390082010c30391a31fa20084936803f20a637fc0358b2106c100fe00182f70c3200fa020c02100820fc409d4041806a006c00a81c10bce02b201fc18d1c5100e606e803780c62d6a013c003184a38c2011c0031aa5002e0018241001600b408f8d528017090401383ab064e0c840058bc700fe15d415680368017009c14880750756090401c843b00060c9c6ff933b16b61c7c005802300a500e6120802707560c9c01c40238006008a01cc125006d009e0928027087500de0318b9c804f000c120823f081200dc6ff8b5b004a1c7c075836b237e09bc027802700de248201bc38d108a03ac120843900420c946cb870d246220643328fef042221847a2403580061594673402f9df204da015c01703f1009e0018ab3029e002c69d93251b89008e82e8c84802b000c00a40218006018c712401f80063894001905c8037000c712400b8006133c55940038016000c04240178002009a005c23f00060864048801b00160eac010883d1e1e13040168bc71bc2152464a801f0ebe005c33e860704563bca00fc01b0006086404986d6802f32540158f0f0bbe000c020875f041a1d9433e853f0a8a1f5c75691171e01002e11f801700162f1c2ef8003012208649b78195172637146ed8c69075a0b1c2348b911ab1002e00b801b0bbe08fc0018219001600b400f8f0f004213047c58b3d065e028a00fc017001600b400f843b004d007e00b800b005a08fc00f884f0046310439384ff09f2414c23e81b3108e3962011c00301820b1c0448076803f000c10c8c5f1ed2213c59e8e54802f08fc00b80050bbe000c0488219178e06545c98dc5122600dc163867d00ba356200bc01b0bbe08fc00182190016005c0168f0f004213046f0842f167a020c36b401b80060b6402440178006002c00f804320a6006c0d380eb005a005c9368eab04fe1b9a00bc00b0006414c303838721ee00b410c801718be33fc70680e70bd1007e0219053005a08fc17b89891215006e0168121071a03f417b89890391005e031856c8017000c04884411b89000e00b817d003601a400d8017001605f40018005043201145ad801f011e09c200dc017001601fc418817d0522000c0028219075e0eac1d881e1163600345fc8fb5219a011a005c003002e00fc10c800b0036468c5cd401b8016000c00b8005007e08fc8d18219008a2d6c64b8f0f1b1e007c64a802b05ba391c14c82308017000c00b8005007e086437880eb0016090c348800d045a477c6458edb2346013425280348017005c07580030ea204fc002803f047e2f1c0e3802300162c0c54c810d0035008e00180170ea204fc0e38bc7000a070c00dc2e70185005e00d80170522000c10c83af07560ec40f08b1b007208cc17c8043020211d409088d3086618b406a81f6802f005c00dc00304321564050401780a2000c11f80eb002e010c0808475005a021c0698a990dca365c5818b99070e069c58a8328802f027c028823f01d609bc00b803300460c94171821900ca00bc13d833700362b947b6402f843200bc02087651f460162032c051047e03ac13780170066008c19284090bbe086416e8067012e36dc19b801b15c9008e2048219005e177c039809700821da4398802300e20b746e04023843200bc20485df012e01043b28fa300ca086401191631cbd01963b3872100c9005e07580030066000400b4073866e0aba038cdc504323dac62781151cb9019e10c802f00821d9c39082dd1b82019616e82190046358447e8db680b30864011916b1cbd014600185590071013e01f82f524ea28cc05b401f9806325a00bc4310349000e001826f003e0a44027823f002e01f42048001043608640288bc7008a2d6c64b8d8f1e1e0b740a7813080a308640398a55190a1e144e8808c802f016400f81c3002e0864028802d1eb1005e027823f00060a4400f8017005a07e4204872717860b640604017803e005a02cc00300ca0164016806680b30164033c43b03f1016602c804f064a086400f90d302650166027823f00060a44192805900cb020403e4059843232e4001826f003e07e4204872717860b5c05a802d178e30dc7c287651f46494c72581531e55013e0018291003e0864121800d045a01a40e18111005a37c43488065013614bc8ef872709fe3b6200bc08b0e4e005a001c0a9000602e40e18f588007016410c8cb9047e019c00f829f041202f405880bf05b202e40e18bc7186e1b5c7c287270eca)))) (q (q (ReplayFast.packedGroup 4 0x2752004c00f132612f40634001800a0004004818b0129002600e8001801208ec006802b0002005c8cb818b005a19bc5fd8ac113d10036004818b0476005c0168299005610242a58001005200344f44009802e090c00a81f300120c5c185400da15a19ba005c26f00e9001e137806c8007000c6fb4001800a002c075800d00020064003401d848603ac116801c80170014005818b01d608ec006802d0002007c2a5805f13d2036c0c481371582418c26d401f80160034000818b005d00365d8800b800a03ac121800d045a0074016801f0a9627a400580eb000a090c1428431040e06fc00a401f800603ac006822d000a477c6fa401d8d22000c49a8df4802b000c6fa400b80060dcc15d400584820054193801f002a0eac002801d0006002c902401d805a007200fc241000a00541d5801f004601ac0fc80130041007e00a83ab000a007c38c8023802a0eac0028aa103f2000c1bb8dfe803f000c00a83ab000a007c03581250fa215046a640218a82006a00fc003002a001455081f906ee018200ec003003a37fa005c541001615646f04015800a00ca005c0031bfe1c7c012842f16b500161208003001600040168005052201d44f4811b1aa5002e005801501ba090400283ab064e00da00ac2410876001400583ab0766224400a8fd10086) (ReplayFast.packedGroup 3 0x1540058005000614cc00089f513ee01ec9b58978800f00143488001001a01540058005000600b4340811b1b0a0c344fb86c51361000e0008003001e00140fc86b500aa001c00a8001005a2d2c4bc87cb007603843718be7173619bc11d83052265003e0008003000a07e496c89790d6a015400380991695000e00792530002088c02a861f072a000c11d81f90d6a001c00783ab076227d400b807b013a25e49c489ca802f00044fa89ef00f602ec4bc869b271226f200ad25305823b6a001c00103f21ad402a8007001e0eac4fa86530636000a007c00107561a4400081f90d0200b435a80550fda001a006c223097a)) (q (ReplayFast.packedGroup 2 0x240008003007a2ec2004c0790005001e000800b000e00249b5805a80170004003800926d612f45504007800e000c01886750016029408384268017000c01886750a82000c35a8007003612f400840098012000a003c0010006004c004400382b600040018007001a015400580050029000e0008007001a) (q (ReplayFast.packedGroup 1 0x1a4406f400b801a000c018800700163b6c056854701a1003600380ad0002000c00980070a6600c403d80a68017000c0188009800e0c6c0564007800e) (ReplayFast.packedGroup 0 0x1400080030016001c004803d1db619d403140078002000c005803d000e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok30686 : (runProg 6 (evenMask 217) (s30686,get4 s30686 0) p30686).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H3_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1.H2 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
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
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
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
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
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
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z371 := (m.upC 7 0 [3, 15, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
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
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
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
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z583 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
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
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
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
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z686 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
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
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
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
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
  have Z738 := (m.upC 14 0 [6, 30] (by decide))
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
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z763 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z766 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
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
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z939 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1026 := (m.upC 20 0 [21, 22, 4] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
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
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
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
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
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
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1492 := (m.upC 28 1 [24, 12, 60] (by decide))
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
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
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
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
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
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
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
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1887 := (m.upC 36 0 [38, 52, 4] (by decide))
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
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1926 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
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
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2087 := (m.upC 40 0 [41, 42, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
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
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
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
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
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
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2353 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2355 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2357 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2366 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2373 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2400 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
  have Z2520 := (m.upC 48 0 [52, 16] (by decide))
  have Z2524 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [49, 50] (by decide))
  have Z2526 := (m.upC 48 1 [49, 52] (by decide))
  have Z2527 := (m.upC 48 1 [49, 56] (by decide))
  have Z2529 := (m.upC 48 1 [49, 16] (by decide))
  have Z2530 := (m.upC 48 1 [50, 52] (by decide))
  have Z2531 := (m.upC 48 1 [50, 56] (by decide))
  have Z2533 := (m.upC 48 1 [50, 16] (by decide))
  have Z2534 := (m.upC 48 1 [52, 56] (by decide))
  have Z2536 := (m.upC 48 1 [52, 16] (by decide))
  have Z2537 := (m.upC 48 1 [56, 32] (by decide))
  have Z2538 := (m.upC 48 1 [56, 16] (by decide))
  have Z2540 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2543 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2549 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2550 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2634 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2635 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2717 := (m.upC 52 0 [48, 60, 36] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2743 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2952 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2953 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2955 := (m.upC 56 1 [60, 48, 40] (by decide))
  have Z2956 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2982 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2984 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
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
  have Z3071 := (m.sepC 59 (by decide))
  have Z3073 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3079 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3082 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3137 := (m.upC 60 0 [62, 56, 28] (by decide))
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
  have Z3177 := (m.sepC 61 (by decide))
  have Z3183 := (m.upC 61 0 [60, 57, 45] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3202 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3213 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3219 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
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
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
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
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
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
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3854 := (m.conC 2 (by decide))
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
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3911 := (m.poolC true [21] [16, 32] 1 0 (by decide))
  have Z3959 := (m.poolC true [47] [16, 32] 1 0 (by decide))
  have Z3986 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4017 := (m.poolC true [7, 38] [16] 0 0 (by decide))
  have Z4033 := (m.poolC true [7, 47] [16] 0 0 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4042 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4058 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4060 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4114 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4118 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4126 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4174 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4182 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4262 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4279 := (m.poolC true [21, 37] [32] 0 0 (by decide))
  have Z4286 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4290 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4294 := (m.poolC true [21, 44] [16] 1 0 (by decide))
  have Z4298 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4299 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4300 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4302 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4306 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4354 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4422 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4454 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4466 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4534 := (m.poolC true [31, 44] [16] 1 0 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4562 := (m.poolC true [35, 41] [16] 1 0 (by decide))
  have Z4573 := (m.poolC true [35, 47] [16] 0 0 (by decide))
  have Z4574 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4575 := (m.poolC true [35, 47] [32] 0 0 (by decide))
  have Z4576 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4606 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4610 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4658 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4694 := (m.poolC true [44, 47] [16] 1 0 (by decide))
  have Z4698 := (m.poolC true [44, 55] [16] 1 0 (by decide))
  have Z4706 := (m.poolC true [44, 61] [16] 1 0 (by decide))
  have Z4709 := (m.poolC true [47, 55] [16] 0 0 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4711 := (m.poolC true [47, 55] [32] 0 0 (by decide))
  have Z4714 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4730 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 44] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 44, 59] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5882 := (m.poolC false [9] [30, 46] 0 1 (by decide))
  have Z5886 := (m.poolC false [17] [30, 46] 0 1 (by decide))
  have Z5930 := (m.poolC false [40] [30, 46] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [30] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 29] [30] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6024 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 43] [46] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 53] [30] 1 0 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6122 := (m.poolC false [9, 27] [30] 1 0 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 36] [30] 1 0 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6146 := (m.poolC false [9, 40] [30] 1 0 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6150 := (m.poolC false [9, 43] [30] 1 0 (by decide))
  have Z6152 := (m.poolC false [9, 43] [46] 0 1 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6158 := (m.poolC false [9, 51] [30] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 53] [30] 1 0 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6190 := (m.poolC false [17, 29] [30] 1 0 (by decide))
  have Z6192 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6202 := (m.poolC false [17, 36] [30] 1 0 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6216 := (m.poolC false [17, 43] [46] 0 1 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6227 := (m.poolC false [17, 53] [46] 0 0 (by decide))
  have Z6228 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6286 := (m.poolC false [18, 53] [30] 1 0 (by decide))
  have Z6287 := (m.poolC false [18, 53] [46] 0 0 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6314 := (m.poolC false [20, 34] [30] 1 0 (by decide))
  have Z6342 := (m.poolC false [20, 53] [30] 1 0 (by decide))
  have Z6343 := (m.poolC false [20, 53] [46] 0 0 (by decide))
  have Z6344 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6346 := (m.poolC false [20, 57] [30] 1 0 (by decide))
  have Z6406 := (m.poolC false [24, 29] [30] 1 0 (by decide))
  have Z6408 := (m.poolC false [24, 29] [46] 0 1 (by decide))
  have Z6418 := (m.poolC false [24, 36] [30] 1 0 (by decide))
  have Z6432 := (m.poolC false [24, 43] [46] 0 1 (by decide))
  have Z6434 := (m.poolC false [24, 45] [30] 1 0 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6442 := (m.poolC false [24, 53] [30] 1 0 (by decide))
  have Z6443 := (m.poolC false [24, 53] [46] 0 0 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6458 := (m.poolC false [27, 34] [30] 1 0 (by decide))
  have Z6464 := (m.poolC false [27, 36] [46] 0 1 (by decide))
  have Z6470 := (m.poolC false [27, 40] [30] 1 0 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6478 := (m.poolC false [27, 45] [30] 1 0 (by decide))
  have Z6480 := (m.poolC false [27, 45] [46] 0 1 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6486 := (m.poolC false [27, 53] [30] 1 0 (by decide))
  have Z6487 := (m.poolC false [27, 53] [46] 0 0 (by decide))
  have Z6488 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6510 := (m.poolC false [29, 40] [30] 1 0 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6526 := (m.poolC false [29, 53] [30] 1 0 (by decide))
  have Z6527 := (m.poolC false [29, 53] [46] 0 0 (by decide))
  have Z6528 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6530 := (m.poolC false [29, 57] [30] 1 0 (by decide))
  have Z6532 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 43] [46] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 40] [30] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 53] [30] 1 0 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6622 := (m.poolC false [36, 53] [30] 1 0 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6626 := (m.poolC false [36, 57] [30] 1 0 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6676 := (m.poolC false [43, 45] [46] 0 1 (by decide))
  have Z6683 := (m.poolC false [43, 53] [46] 0 0 (by decide))
  have Z6688 := (m.poolC false [43, 57] [46] 0 1 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6698 := (m.poolC false [45, 57] [30] 1 0 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6702 := (m.poolC false [51, 53] [30] 1 0 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6704 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6710 := (m.poolC false [53, 57] [30] 1 0 (by decide))
  have Z6711 := (m.poolC false [53, 57] [46] 0 0 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 24, 27] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 24, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 40] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 40, 45] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 24, 43] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 18, 20] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 24, 43] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 40, 43] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [17, 24, 43] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [17, 24, 45] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [17, 27, 40] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [17, 40, 43] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [17, 40, 45] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [18, 36, 57] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [18, 45, 53] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [18, 45, 57] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [20, 36, 53] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [20, 43, 53] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [20, 45, 53] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [24, 27, 45] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [24, 29, 43] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [24, 29, 45] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [24, 34, 43] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [24, 34, 51] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [24, 36, 53] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [24, 43, 45] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [24, 43, 51] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [24, 43, 57] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [24, 45, 53] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [27, 29, 36] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [27, 29, 40] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [27, 40, 43] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [27, 40, 45] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [27, 40, 53] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 40] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 36, 45] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 36, 53] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [29, 40, 43] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [29, 40, 53] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [29, 40, 57] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [29, 43, 53] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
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
  have Z7784 := (m.poolC false [34, 40, 51] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 45, 57] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [36, 43, 53] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 45, 53] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [40, 43, 45] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [40, 43, 53] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [40, 43, 57] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [40, 45, 51] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [40, 45, 53] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 57] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 53, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h26 h40 h48 h54 h68 h76 h84 h86 h88 h90 h104 h106 h112 h116 h118 h122
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u40 := posOk (f:=f) (i:=40) ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mpr h40)
  have u48 := negOk (f:=f) (i:=48) (fun eq => h48 ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u20 := (R u84 Z970 84)
  have u24 := (R u88 Z1182 88)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s30686 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3794,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u79 Z787 79),Z5451,(R u79 Z787 79),(R u79 Z787 79)⟩,⟨Z1813,(R (R Z6622 u54 54) u118 118),Z1813,Z1813⟩,⟨(R Z2670 u20 20),(R Z7247 u122 122),(R Z2670 u20 20),(R Z2670 u20 20)⟩⟩,⟨⟨(R u65 Z227 65),(R Z4310 u86 86),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u88 Z1159 88),(R (R Z5749 u48 48) u112 112),(R u88 Z1159 88),(R u88 Z1159 88)⟩,⟨Z1957,(R Z6818 u68 68),Z1957,Z1957⟩,⟨Z3087,Z7574,Z3087,Z3087⟩⟩,⟨⟨(R u65 Z440 65),Z4878,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1389,(R Z5964 u68 68),Z1389,Z1389⟩,⟨Z2151,(R (R Z6969 u54 54) u118 118),Z2151,Z2151⟩,⟨(R u63 Z3265 63),(R Z7722 u122 122),(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨(R u79 Z659 79),Z5116,(R u79 Z659 79),(R u79 Z659 79)⟩,⟨Z1536,Z6220,Z1536,Z1536⟩,⟨Z2356,Z7112,Z2356,Z2356⟩,Z3536⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3873,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R (R Z915 u86 86) u90 90),(R (R Z5604 u48 48) u112 112),(R (R Z915 u86 86) u90 90),(R (R Z915 u86 86) u90 90)⟩,⟨(R u40 Z1831 40),(R (R (R Z6702 u54 54) u116 116) u118 118),(R u40 Z1831 40),(R u40 Z1831 40)⟩,⟨(R u63 Z2826 63),Z7283,(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨Z271,(R (R Z4574 u48 48) u112 112),Z271,Z271⟩,⟨(R u26 Z1236 26),(R (R Z5785 u48 48) u112 112),(R u26 Z1236 26),(R u26 Z1236 26)⟩,⟨(R Z2024 u104 104),(R Z6844 u68 68),(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨(R u63 Z3140 63),(R Z7624 u116 116),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R (R Z506 u76 76) u90 90),(R (R Z4941 u76 76) u86 86),(R (R Z506 u76 76) u90 90),(R (R Z506 u76 76) u90 90)⟩,⟨(R u84 Z1425 84),Z6032,(R u84 Z1425 84),(R u84 Z1425 84)⟩,⟨Z2224,(R (R Z7007 u54 54) u118 118),Z2224,Z2224⟩,⟨Z3320,Z7755,Z3320,Z3320⟩⟩,⟨⟨Z706,(R (R Z5183 u48 48) u112 112),Z706,Z706⟩,⟨(R Z1627 u24 24),(R (R Z6342 u54 54) u118 118),(R Z1627 u24 24),(R Z1627 u24 24)⟩,⟨(R Z2398 u112 112),(R Z7142 u116 116),(R Z2398 u112 112),(R Z2398 u112 112)⟩,Z3613⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4006,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u88 (R u84 Z1007 84) 88),Z5652,(R u88 (R u84 Z1007 84) 88),(R u88 (R u84 Z1007 84) 88)⟩,⟨Z1874,(R Z6735 u68 68),Z1874,Z1874⟩,⟨(R u49 Z2921 49),(R (R Z7341 u54 54) u118 118),(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨(R u15 Z308 15),Z4726,(R u15 Z308 15),(R u15 Z308 15)⟩,⟨(R u26 Z1294 26),Z5816,(R u26 Z1294 26),(R u26 Z1294 26)⟩,⟨(R (R u40 Z2052 40) u48 48),(R (R (R Z6879 u54 54) u68 68) u118 118),(R (R u40 Z2052 40) u48 48),(R (R u40 Z2052 40) u48 48)⟩,⟨(R Z3201 u54 54),Z7646,(R Z3201 u54 54),(R Z3201 u54 54)⟩⟩,⟨⟨(R u79 Z551 79),(R (R (R Z4998 u48 48) u76 76) u112 112),(R u79 Z551 79),(R u79 Z551 79)⟩,⟨Z1483,(R Z6100 u122 122),Z1483,Z1483⟩,⟨Z2256,Z7041,Z2256,Z2256⟩,⟨Z3397,(R Z7786 u122 122),Z3397,Z3397⟩⟩,⟨⟨Z722,(R Z5362 u86 86),Z722,Z722⟩,⟨(R u49 (R u1 Z1679 1) 49),Z6464,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2527 113),(R (R (R Z7170 u54 54) u116 116) u118 118),(R u113 Z2527 113),(R u113 Z2527 113)⟩,Z3649⟩⟩,⟨⟨⟨Z146,(R (R Z4174 u48 48) u112 112),Z146,Z146⟩,⟨Z1082,(R (R Z5704 u48 48) u112 112),Z1082,Z1082⟩,⟨Z1919,(R (R Z6761 u68 68) u116 116),Z1919,Z1919⟩,⟨(R u63 Z3037 63),Z7412,(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨Z354,Z4827,Z354,Z354⟩,⟨(R u26 Z1311 26),(R (R Z5853 u48 48) u112 112),(R u26 Z1311 26),(R u26 Z1311 26)⟩,⟨(R Z2134 u106 106),Z6907,(R Z2134 u106 106),(R Z2134 u106 106)⟩,⟨(R u127 Z3248 127),(R Z7684 u122 122),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨Z618,(R (R (R (R Z5038 u48 48) u76 76) u106 106) u112 112),Z618,Z618⟩,⟨(R u26 Z1507 26),Z6156,(R u26 Z1507 26),(R u26 Z1507 26)⟩,⟨Z2313,(R (R Z7066 u54 54) u118 118),Z2313,Z2313⟩,⟨Z3464,(R Z7839 u122 122),Z3464,Z3464⟩⟩,⟨⟨(R u79 Z748 79),(R Z5388 u86 86),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R Z1760 u106 106),(R Z6530 u122 122),(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨(R u49 Z2551 49),Z7222,(R u49 Z2551 49),(R u49 Z2551 49)⟩,Z3718⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3823,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u49 (R u1 Z821 1) 49),(R (R Z5477 u48 48) u112 112),(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨Z1818,(R Z6628 u122 122),Z1818,Z1818⟩,⟨Z2700,(R (R Z7255 u54 54) u118 118),Z2700,Z2700⟩⟩,⟨⟨(R u65 Z238 65),(R (R Z4454 u48 48) u112 112),(R u65 Z238 65),(R u65 Z238 65)⟩,⟨Z1167,(R Z5761 u106 106),Z1167,Z1167⟩,⟨(R Z1972 u104 104),(R (R Z6826 u68 68) u116 116),(R Z1972 u104 104),(R Z1972 u104 104)⟩,⟨Z3107,Z7584,Z3107,Z3107⟩⟩,⟨⟨(R u65 Z449 65),(R (R Z4894 u48 48) u112 112),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1394,(R Z5986 u68 68),Z1394,Z1394⟩,⟨Z2155,Z6974,Z2155,Z2155⟩,⟨(R u63 Z3271 63),(R Z7726 u122 122),(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩,⟨⟨Z680,Z5136,Z680,Z680⟩,⟨(R Z1550 u86 86),(R (R Z6228 u54 54) u118 118),(R Z1550 u86 86),(R Z1550 u86 86)⟩,⟨Z2366,Z7118,Z2366,Z2366⟩,Z3543⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3877,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R Z940 u20 20),(R (R Z5613 u48 48) u112 112),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨(R u40 Z1835 40),(R (R (R Z6710 u54 54) u118 118) u122 122),(R u40 Z1835 40),(R u40 Z1835 40)⟩,⟨(R u127 Z2841 127),(R (R Z7288 u54 54) u118 118),(R u127 Z2841 127),(R u127 Z2841 127)⟩⟩,⟨⟨Z277,(R (R Z4606 u48 48) u112 112),Z277,Z277⟩,⟨Z1277,(R Z5796 u106 106),Z1277,Z1277⟩,⟨Z2029,(R Z6850 u68 68),Z2029,Z2029⟩,⟨(R u127 Z3154 127),(R (R (R Z7630 u54 54) u116 116) u118 118),(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R (R Z510 u90 90) u106 106),(R (R (R Z4945 u76 76) u86 86) u106 106),(R (R Z510 u90 90) u106 106),(R (R Z510 u90 90) u106 106)⟩,⟨(R (R Z1443 u76 76) u90 90),Z6050,(R (R Z1443 u76 76) u90 90),(R (R Z1443 u76 76) u90 90)⟩,⟨Z2236,(R Z7026 u122 122),Z2236,Z2236⟩,⟨Z3328,Z7759,Z3328,Z3328⟩⟩,⟨⟨Z710,(R Z5317 u86 86),Z710,Z710⟩,⟨(R Z1631 u24 24),Z6406,(R Z1631 u24 24),(R Z1631 u24 24)⟩,⟨(R u63 (R u15 Z2420 15) 63),(R Z7151 u122 122),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,Z3617⟩⟩,⟨⟨⟨Z88,Z4042,Z88,Z88⟩,⟨Z1026,Z5661,Z1026,Z1026⟩,⟨Z1893,(R Z6739 u68 68),Z1893,Z1893⟩,⟨(R u113 Z2955 113),Z7356,(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R u15 Z320 15),(R Z4740 u76 76),(R u15 Z320 15),(R u15 Z320 15)⟩,⟨(R u26 Z1298 26),(R (R Z5828 u48 48) u112 112),(R u26 Z1298 26),(R u26 Z1298 26)⟩,⟨Z2086,(R (R (R (R Z6883 u54 54) u68 68) u118 118) u122 122),Z2086,Z2086⟩,⟨Z3219,(R (R Z7650 u54 54) u118 118),Z3219,Z3219⟩⟩,⟨⟨(R Z562 u76 76),(R (R (R Z5008 u48 48) u76 76) u112 112),(R Z562 u76 76),(R Z562 u76 76)⟩,⟨Z1494,Z6120,Z1494,Z1494⟩,⟨(R Z2263 u48 48),Z7045,(R Z2263 u48 48),(R Z2263 u48 48)⟩,⟨Z3437,(R Z7793 u122 122),Z3437,Z3437⟩⟩,⟨⟨(R u15 Z728 15),(R Z5367 u86 86),(R u15 Z728 15),(R u15 Z728 15)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z6480,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2533 113),Z7177,(R u113 Z2533 113),(R u113 Z2533 113)⟩,Z3665⟩⟩,⟨⟨⟨(R Z165 u20 20),(R Z4266 u86 86),(R Z165 u20 20),(R Z165 u20 20)⟩,⟨(R (R Z1098 u24 24) u54 54),Z5716,(R (R Z1098 u24 24) u54 54),(R (R Z1098 u24 24) u54 54)⟩,⟨Z1924,(R Z6782 u68 68),Z1924,Z1924⟩,⟨(R u127 Z3051 127),(R Z7441 u116 116),(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R u40 Z371 40),(R (R Z4855 u48 48) u112 112),(R u40 Z371 40),(R u40 Z371 40)⟩,⟨Z1356,(R (R Z5863 u48 48) u112 112),Z1356,Z1356⟩,⟨Z2139,Z6913,Z2139,Z2139⟩,⟨(R u127 Z3252 127),Z7691,(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨(R u15 Z622 15),(R (R (R Z5047 u48 48) u76 76) u112 112),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨(R u26 Z1511 26),(R (R Z6164 u54 54) u118 118),(R u26 Z1511 26),(R u26 Z1511 26)⟩,⟨Z2329,(R (R Z7080 u54 54) u118 118),Z2329,Z2329⟩,⟨Z3495,(R (R (R Z7846 u54 54) u116 116) u118 118),Z3495,Z3495⟩⟩,⟨⟨(R u79 Z752 79),(R (R (R (R Z5399 u48 48) u86 86) u106 106) u112 112),(R u79 Z752 79),(R u79 Z752 79)⟩,⟨Z1765,(R Z6559 u116 116),Z1765,Z1765⟩,⟨(R u49 Z2595 49),(R Z7226 u122 122),(R u49 Z2595 49),(R u49 Z2595 49)⟩,Z3725⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3847,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u113 (R u65 Z847 65) 113),(R (R Z5503 u48 48) u112 112),(R u113 (R u65 Z847 65) 113),(R u113 (R u65 Z847 65) 113)⟩,⟨(R u40 Z1823 40),(R Z6672 u122 122),(R u40 Z1823 40),(R u40 Z1823 40)⟩,⟨(R u113 Z2738 113),(R (R Z7263 u54 54) u118 118),(R u113 Z2738 113),(R u113 Z2738 113)⟩⟩,⟨⟨Z255,Z4506,Z255,Z255⟩,⟨(R u88 (R u84 Z1213 84) 88),(R Z5771 u106 106),(R u88 (R u84 Z1213 84) 88),(R u88 (R u84 Z1213 84) 88)⟩,⟨(R (R Z1976 u104 104) u118 118),(R Z6830 u68 68),(R (R Z1976 u104 104) u118 118),(R (R Z1976 u104 104) u118 118)⟩,⟨(R (R Z3121 u116 116) u122 122),Z7588,(R (R Z3121 u116 116) u122 122),(R (R Z3121 u116 116) u122 122)⟩⟩,⟨⟨Z459,(R (R Z4900 u48 48) u112 112),Z459,Z459⟩,⟨Z1400,(R (R Z6018 u68 68) u116 116),Z1400,Z1400⟩,⟨Z2191,(R (R Z6980 u54 54) u118 118),Z2191,Z2191⟩,⟨(R u127 Z3294 127),(R (R Z7731 u116 116) u122 122),(R u127 Z3294 127),(R u127 Z3294 127)⟩⟩,⟨⟨Z694,Z5147,Z694,Z694⟩,⟨(R u63 (R u15 Z1569 15) 63),Z6264,(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨Z2373,(R Z7127 u122 122),Z2373,Z2373⟩,Z3574⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3882,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u84 Z950 84),Z5623,(R u84 Z950 84),(R u84 Z950 84)⟩,⟨Z1846,(R Z6714 u68 68),Z1846,Z1846⟩,⟨(R u127 Z2852 127),(R (R (R Z7292 u54 54) u118 118) u122 122),(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨Z288,(R (R Z4694 u48 48) u112 112),Z288,Z288⟩,⟨(R Z1285 u90 90),(R Z5800 u106 106),(R Z1285 u90 90),(R Z1285 u90 90)⟩,⟨(R u40 Z2036 40),(R (R Z6855 u68 68) u122 122),(R u40 Z2036 40),(R u40 Z2036 40)⟩,⟨(R u127 Z3165 127),Z7635,(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R u15 Z517 15),(R Z4956 u76 76),(R u15 Z517 15),(R u15 Z517 15)⟩,⟨Z1470,Z6064,Z1470,Z1470⟩,⟨Z2241,(R Z7031 u116 116),Z2241,Z2241⟩,⟨Z3357,(R Z7763 u116 116),Z3357,Z3357⟩⟩,⟨⟨Z714,(R (R (R Z5348 u48 48) u86 86) u112 112),Z714,Z714⟩,⟨(R u88 Z1647 88),Z6434,(R u88 Z1647 88),(R u88 Z1647 88)⟩,⟨(R u127 (R u79 Z2447 79) 127),(R (R Z7161 u54 54) u118 118),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,Z3632⟩⟩,⟨⟨⟨(R u1 Z92 1),(R (R Z4058 u76 76) u86 86),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1063,(R Z5673 u106 106),Z1063,Z1063⟩,⟨Z1899,(R (R (R Z6746 u54 54) u68 68) u118 118),Z1899,Z1899⟩,⟨Z2977,(R Z7376 u122 122),Z2977,Z2977⟩⟩,⟨⟨(R u79 Z335 79),Z4757,(R u79 Z335 79),(R u79 Z335 79)⟩,⟨(R u26 Z1302 26),(R (R (R Z5839 u48 48) u106 106) u112 112),(R u26 Z1302 26),(R u26 Z1302 26)⟩,⟨Z2108,Z6895,Z2108,Z2108⟩,⟨(R Z3227 u118 118),(R (R Z7665 u54 54) u118 118),(R Z3227 u118 118),(R Z3227 u118 118)⟩⟩,⟨⟨Z581,(R Z5015 u76 76),Z581,Z581⟩,⟨Z1499,Z6132,Z1499,Z1499⟩,⟨(R (R Z2292 u76 76) u106 106),(R Z7050 u116 116),(R (R Z2292 u76 76) u106 106),(R (R Z2292 u76 76) u106 106)⟩,⟨Z3452,(R (R Z7813 u54 54) u118 118),Z3452,Z3452⟩⟩,⟨⟨(R u15 Z738 15),(R Z5372 u86 86),(R u15 Z738 15),(R u15 Z738 15)⟩,⟨Z1735,(R (R Z6488 u54 54) u118 118),Z1735,Z1735⟩,⟨(R u113 Z2538 113),Z7191,(R u113 Z2538 113),(R u113 Z2538 113)⟩,Z3691⟩⟩,⟨⟨⟨(R u1 Z199 1),(R Z4290 u86 86),(R u1 Z199 1),(R u1 Z199 1)⟩,⟨Z1141,Z5724,Z1141,Z1141⟩,⟨Z1929,(R Z6806 u68 68),Z1929,Z1929⟩,⟨(R u127 Z3062 127),(R (R Z7451 u54 54) u118 118),(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R (R Z401 u68 68) u104 104),Z4866,(R (R Z401 u68 68) u104 104),(R (R Z401 u68 68) u104 104)⟩,⟨Z1370,(R (R Z5870 u48 48) u112 112),Z1370,Z1370⟩,⟨Z2143,Z6921,Z2143,Z2143⟩,⟨(R u127 Z3256 127),(R (R Z7695 u54 54) u118 118),(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨Z643,(R Z5054 u76 76),Z643,Z643⟩,⟨Z1515,Z6190,Z1515,Z1515⟩,⟨Z2343,Z7097,Z2343,Z2343⟩,⟨Z3505,(R (R Z7850 u116 116) u122 122),Z3505,Z3505⟩⟩,⟨⟨(R u79 Z757 79),(R (R (R Z5408 u48 48) u86 86) u112 112),(R u79 Z757 79),(R u79 Z757 79)⟩,⟨Z1796,(R Z6568 u122 122),Z1796,Z1796⟩,⟨(R u113 Z2632 113),Z7233,(R u113 Z2632 113),(R u113 Z2632 113)⟩,Z3735⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3863,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z864,Z5507,Z864,Z864⟩,⟨Z1827,(R (R Z6695 u54 54) u118 118),Z1827,Z1827⟩,⟨(R u113 Z2745 113),Z7278,(R u113 Z2745 113),(R u113 Z2745 113)⟩⟩,⟨⟨Z267,Z4542,Z267,Z267⟩,⟨(R u88 (R u84 Z1226 84) 88),Z5777,(R u88 (R u84 Z1226 84) 88),(R u88 (R u84 Z1226 84) 88)⟩,⟨Z2003,(R (R Z6838 u68 68) u122 122),Z2003,Z2003⟩,⟨(R u63 Z3127 63),(R Z7602 u116 116),(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨Z472,(R Z4912 u76 76),Z472,Z472⟩,⟨(R u26 Z1407 26),(R (R (R Z6024 u54 54) u68 68) u118 118),(R u26 Z1407 26),(R u26 Z1407 26)⟩,⟨Z2217,Z6995,Z2217,Z2217⟩,⟨(R Z3316 u112 112),(R Z7740 u122 122),(R Z3316 u112 112),(R Z3316 u112 112)⟩⟩,⟨⟨Z702,(R (R Z5168 u48 48) u112 112),Z702,Z702⟩,⟨(R u127 (R u79 Z1595 79) 127),(R (R Z6287 u54 54) u118 118),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨Z2394,Z7133,Z2394,Z2394⟩,Z3589⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3886,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z969,(R Z5636 u106 106),Z969,Z969⟩,⟨(R (R (R Z1869 u68 68) u104 104) u116 116),(R Z6727 u68 68),(R (R (R Z1869 u68 68) u104 104) u116 116),(R (R (R Z1869 u68 68) u104 104) u116 116)⟩,⟨(R (R Z2881 u24 24) u54 54),Z7322,(R (R Z2881 u24 24) u54 54),(R (R Z2881 u24 24) u54 54)⟩⟩,⟨⟨(R Z297 u86 86),(R (R Z4710 u48 48) u112 112),(R Z297 u86 86),(R Z297 u86 86)⟩,⟨(R u26 Z1290 26),(R (R Z5807 u48 48) u112 112),(R u26 Z1290 26),(R u26 Z1290 26)⟩,⟨(R u40 Z2043 40),(R (R Z6873 u68 68) u122 122),(R u40 Z2043 40),(R u40 Z2043 40)⟩,⟨Z3196,(R Z7640 u116 116),Z3196,Z3196⟩⟩,⟨⟨(R u15 Z525 15),(R Z4982 u76 76),(R u15 Z525 15),(R u15 Z525 15)⟩,⟨Z1479,(R Z6090 u116 116),Z1479,Z1479⟩,⟨Z2246,(R (R (R Z7036 u54 54) u118 118) u122 122),Z2246,Z2246⟩,⟨Z3375,(R (R Z7767 u116 116) u122 122),Z3375,Z3375⟩⟩,⟨⟨Z718,(R Z5354 u86 86),Z718,Z718⟩,⟨Z1655,(R (R Z6443 u54 54) u118 118),Z1655,Z1655⟩,⟨(R u49 Z2520 49),(R Z7166 u122 122),(R u49 Z2520 49),(R u49 Z2520 49)⟩,Z3641⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z4118 u76 76),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R Z1072 u86 86),(R (R Z5683 u48 48) u112 112),(R Z1072 u86 86),(R Z1072 u86 86)⟩,⟨Z1906,(R Z6754 u68 68),Z1906,Z1906⟩,⟨(R u26 Z2984 26),(R Z7394 u122 122),(R u26 Z2984 26),(R u26 Z2984 26)⟩⟩,⟨⟨(R u79 Z344 79),(R Z4789 u86 86),(R u79 Z344 79),(R u79 Z344 79)⟩,⟨(R u26 Z1306 26),(R (R (R Z5847 u48 48) u106 106) u112 112),(R u26 Z1306 26),(R u26 Z1306 26)⟩,⟨Z2125,Z6901,Z2125,Z2125⟩,⟨(R u63 Z3237 63),(R Z7677 u122 122),(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨Z588,(R Z5023 u76 76),Z588,Z588⟩,⟨Z1503,Z6146,Z1503,Z1503⟩,⟨Z2300,Z7055,Z2300,Z2300⟩,⟨Z3458,(R (R Z7835 u54 54) u118 118),Z3458,Z3458⟩⟩,⟨⟨(R u79 Z744 79),(R Z5381 u86 86),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨Z1751,Z6512,Z1751,Z1751⟩,⟨(R u49 Z2544 49),Z7216,(R u49 Z2544 49),(R u49 Z2544 49)⟩,Z3701⟩⟩,⟨⟨⟨(R u1 Z213 1),(R (R (R Z4300 u48 48) u86 86) u112 112),(R u1 Z213 1),(R u1 Z213 1)⟩,⟨(R Z1153 u24 24),(R (R Z5739 u48 48) u112 112),(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨(R u40 Z1937 40),(R Z6813 u68 68),(R u40 Z1937 40),(R u40 Z1937 40)⟩,⟨Z3079,(R (R Z7484 u54 54) u118 118),Z3079,Z3079⟩⟩,⟨⟨(R u1 Z424 1),Z4871,(R u1 Z424 1),(R u1 Z424 1)⟩,⟨Z1381,Z5930,Z1381,Z1381⟩,⟨Z2147,Z6959,Z2147,Z2147⟩,⟨(R u127 Z3260 127),Z7708,(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨(R u79 Z648 79),(R (R (R Z5084 u48 48) u86 86) u112 112),(R u79 Z648 79),(R u79 Z648 79)⟩,⟨(R u26 Z1519 26),Z6202,(R u26 Z1519 26),(R u26 Z1519 26)⟩,⟨Z2348,(R (R Z7105 u54 54) u118 118),Z2348,Z2348⟩,Z3528⟩,⟨⟨(R u15 Z763 15),(R Z5417 u86 86),(R u15 Z763 15),(R u15 Z763 15)⟩,⟨Z1800,(R (R Z6595 u54 54) u118 118),Z1800,Z1800⟩,⟨(R u113 Z2636 113),Z7238,(R u113 Z2636 113),(R u113 Z2636 113)⟩,Z3765⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3797,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u79 Z792 79),(R (R Z5460 u48 48) u112 112),(R u79 Z792 79),(R u79 Z792 79)⟩,⟨Z1814,(R (R Z6623 u54 54) u118 118),Z1814,Z1814⟩,⟨(R Z2671 u20 20),Z7251,(R Z2671 u20 20),(R Z2671 u20 20)⟩⟩,⟨⟨(R u65 Z232 65),(R (R Z4354 u48 48) u112 112),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u88 Z1161 88),(R Z5754 u106 106),(R u88 Z1161 88),(R u88 Z1161 88)⟩,⟨Z1959,(R Z6819 u68 68),Z1959,Z1959⟩,⟨Z3091,(R (R Z7576 u54 54) u118 118),Z3091,Z3091⟩⟩,⟨⟨(R u65 Z441 65),(R (R Z4879 u48 48) u112 112),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1390,(R Z5968 u68 68),Z1390,Z1390⟩,⟨Z2152,Z6971,Z2152,Z2152⟩,⟨(R u63 Z3266 63),Z7723,(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨(R u79 Z660 79),(R (R Z5123 u48 48) u112 112),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨Z1542,(R Z6222 u116 116),Z1542,Z1542⟩,⟨Z2357,Z7114,Z2357,Z2357⟩,Z3538⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3874,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z917,Z5606,Z917,Z917⟩,⟨Z1832,(R (R (R Z6703 u54 54) u116 116) u118 118),Z1832,Z1832⟩,⟨(R u127 Z2834 127),(R Z7284 u116 116),(R u127 Z2834 127),(R u127 Z2834 127)⟩⟩,⟨⟨Z272,(R (R Z4575 u48 48) u112 112),Z272,Z272⟩,⟨Z1247,Z5786,Z1247,Z1247⟩,⟨(R Z2025 u104 104),(R (R Z6845 u68 68) u116 116),(R Z2025 u104 104),(R Z2025 u104 104)⟩,⟨(R u127 Z3151 127),(R Z7626 u122 122),(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R (R Z507 u76 76) u106 106),(R (R Z4942 u76 76) u86 86),(R (R Z507 u76 76) u106 106),(R (R Z507 u76 76) u106 106)⟩,⟨Z1427,Z6034,Z1427,Z1427⟩,⟨Z2229,(R Z7008 u122 122),Z2229,Z2229⟩,⟨Z3324,(R Z7756 u116 116),Z3324,Z3324⟩⟩,⟨⟨Z707,(R (R Z5187 u48 48) u112 112),Z707,Z707⟩,⟨(R Z1628 u24 24),(R (R Z6343 u54 54) u118 118),(R Z1628 u24 24),(R Z1628 u24 24)⟩,⟨(R (R Z2400 u106 106) u112 112),(R (R Z7143 u54 54) u118 118),(R (R Z2400 u106 106) u112 112),(R (R Z2400 u106 106) u112 112)⟩,Z3614⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4017,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R (R u84 (R Z1020 u68 68) 84) u116 116),Z5654,(R (R u84 (R Z1020 u68 68) 84) u116 116),(R (R u84 (R Z1020 u68 68) 84) u116 116)⟩,⟨Z1886,(R Z6736 u68 68),Z1886,Z1886⟩,⟨(R u49 Z2932 49),Z7343,(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R u15 Z309 15),Z4730,(R u15 Z309 15),(R u15 Z309 15)⟩,⟨(R u26 Z1295 26),(R Z5817 u106 106),(R u26 Z1295 26),(R u26 Z1295 26)⟩,⟨(R (R u40 Z2056 40) u48 48),(R (R Z6880 u68 68) u122 122),(R (R u40 Z2056 40) u48 48),(R (R u40 Z2056 40) u48 48)⟩,⟨(R Z3202 u54 54),Z7647,(R Z3202 u54 54),(R Z3202 u54 54)⟩⟩,⟨⟨(R u79 Z555 79),(R Z5002 u76 76),(R u79 Z555 79),(R u79 Z555 79)⟩,⟨Z1490,Z6104,Z1490,Z1490⟩,⟨Z2257,Z7042,Z2257,Z2257⟩,⟨Z3412,(R Z7788 u116 116),Z3412,Z3412⟩⟩,⟨⟨Z723,(R Z5363 u86 86),Z723,Z723⟩,⟨(R u113 (R u65 Z1695 65) 113),Z6470,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2529 113),(R (R Z7171 u116 116) u122 122),(R u113 Z2529 113),(R u113 Z2529 113)⟩,Z3651⟩⟩,⟨⟨⟨Z152,Z4182,Z152,Z152⟩,⟨Z1084,Z5708,Z1084,Z1084⟩,⟨Z1920,(R (R (R Z6762 u54 54) u68 68) u118 118),Z1920,Z1920⟩,⟨(R u127 Z3045 127),(R Z7422 u122 122),(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨(R u40 Z360 40),(R (R Z4834 u48 48) u112 112),(R u40 Z360 40),(R u40 Z360 40)⟩,⟨Z1341,(R (R Z5857 u48 48) u112 112),Z1341,Z1341⟩,⟨Z2135,Z6909,Z2135,Z2135⟩,⟨(R u127 Z3249 127),(R (R (R Z7685 u54 54) u116 116) u118 118),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨(R u15 Z619 15),(R (R Z5040 u76 76) u106 106),(R u15 Z619 15),(R u15 Z619 15)⟩,⟨Z1508,(R Z6158 u116 116),Z1508,Z1508⟩,⟨Z2318,(R Z7067 u122 122),Z2318,Z2318⟩,⟨Z3465,(R (R Z7841 u116 116) u122 122),Z3465,Z3465⟩⟩,⟨⟨(R u79 Z749 79),(R Z5389 u86 86),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨Z1761,(R Z6532 u122 122),Z1761,Z1761⟩,⟨(R u113 Z2577 113),Z7223,(R u113 Z2577 113),(R u113 Z2577 113)⟩,Z3719⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3828,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u49 (R u1 Z827 1) 49),(R (R Z5484 u48 48) u112 112),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨(R u40 Z1819 40),Z6656,(R u40 Z1819 40),(R u40 Z1819 40)⟩,⟨(R u49 Z2712 49),(R Z7256 u122 122),(R u49 Z2712 49),(R u49 Z2712 49)⟩⟩,⟨⟨(R u65 Z239 65),Z4466,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1168,(R (R Z5764 u48 48) u112 112),Z1168,Z1168⟩,⟨(R (R Z1973 u104 104) u118 118),(R (R (R Z6827 u54 54) u68 68) u118 118),(R (R Z1973 u104 104) u118 118),(R (R Z1973 u104 104) u118 118)⟩,⟨Z3116,(R Z7585 u116 116),Z3116,Z3116⟩⟩,⟨⟨(R u65 Z450 65),Z4896,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R u26 Z1395 26),(R Z5991 u68 68),(R u26 Z1395 26),(R u26 Z1395 26)⟩,⟨Z2156,Z6977,Z2156,Z2156⟩,⟨(R u63 Z3273 63),(R (R Z7728 u54 54) u118 118),(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩,⟨⟨Z686,Z5138,Z686,Z686⟩,⟨(R (R Z1551 u86 86) u90 90),(R Z6230 u122 122),(R (R Z1551 u86 86) u90 90),(R (R Z1551 u86 86) u90 90)⟩,⟨Z2367,Z7123,Z2367,Z2367⟩,Z3564⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3879,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R Z941 u20 20),Z5615,(R Z941 u20 20),(R Z941 u20 20)⟩,⟨(R u40 Z1836 40),(R (R (R Z6711 u54 54) u118 118) u122 122),(R u40 Z1836 40),(R u40 Z1836 40)⟩,⟨(R u127 Z2846 127),(R Z7289 u122 122),(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨Z282,Z4610,Z282,Z282⟩,⟨Z1280,(R Z5797 u106 106),Z1280,Z1280⟩,⟨(R u40 Z2031 40),(R Z6851 u68 68),(R u40 Z2031 40),(R u40 Z2031 40)⟩,⟨(R u127 Z3162 127),(R (R Z7631 u116 116) u122 122),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R (R (R Z511 u76 76) u90 90) u106 106),(R (R Z4946 u76 76) u86 86),(R (R (R Z511 u76 76) u90 90) u106 106),(R (R (R Z511 u76 76) u90 90) u106 106)⟩,⟨Z1447,Z6052,Z1447,Z1447⟩,⟨Z2237,(R Z7028 u116 116),Z2237,Z2237⟩,⟨Z3351,(R Z7760 u116 116),Z3351,Z3351⟩⟩,⟨⟨Z711,(R Z5318 u86 86),Z711,Z711⟩,⟨(R u88 Z1643 88),Z6408,(R u88 Z1643 88),(R u88 Z1643 88)⟩,⟨(R u63 (R u15 Z2421 15) 63),Z7158,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,Z3618⟩⟩,⟨⟨⟨(R u1 Z89 1),Z4044,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1027,(R Z5665 u106 106),Z1027,Z1027⟩,⟨Z1894,(R Z6742 u68 68),Z1894,Z1894⟩,⟨(R u113 Z2956 113),Z7357,(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R u79 Z328 79),(R (R Z4744 u76 76) u106 106),(R u79 Z328 79),(R u79 Z328 79)⟩,⟨(R u26 Z1299 26),(R (R Z5832 u48 48) u112 112),(R u26 Z1299 26),(R u26 Z1299 26)⟩,⟨Z2087,Z6884,Z2087,Z2087⟩,⟨(R (R Z3224 u118 118) u122 122),(R Z7651 u122 122),(R (R Z3224 u118 118) u122 122),(R (R Z3224 u118 118) u122 122)⟩⟩,⟨⟨Z567,(R Z5010 u76 76),Z567,Z567⟩,⟨Z1495,Z6122,Z1495,Z1495⟩,⟨Z2276,Z7047,Z2276,Z2276⟩,⟨Z3439,(R (R (R Z7794 u54 54) u116 116) u118 118),Z3439,Z3439⟩⟩,⟨⟨(R u15 Z731 15),(R Z5368 u86 86),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨Z1712,(R Z6482 u116 116),Z1712,Z1712⟩,⟨(R u113 Z2534 113),(R (R Z7186 u54 54) u118 118),(R u113 Z2534 113),(R u113 Z2534 113)⟩,Z3686⟩⟩,⟨⟨⟨(R Z166 u20 20),(R Z4270 u86 86),(R Z166 u20 20),(R Z166 u20 20)⟩,⟨(R (R Z1100 u24 24) u54 54),(R Z5718 u106 106),(R (R Z1100 u24 24) u54 54),(R (R Z1100 u24 24) u54 54)⟩,⟨(R u40 Z1925 40),(R Z6783 u68 68),(R u40 Z1925 40),(R u40 Z1925 40)⟩,⟨(R u127 Z3056 127),(R (R Z7442 u54 54) u118 118),(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R Z374 u24 24),Z4857,(R Z374 u24 24),(R Z374 u24 24)⟩,⟨Z1364,(R (R Z5864 u48 48) u112 112),Z1364,Z1364⟩,⟨Z2140,(R Z6914 u116 116),Z2140,Z2140⟩,⟨(R u127 Z3253 127),Z7692,(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R u15 Z630 15),(R (R (R Z5051 u48 48) u76 76) u112 112),(R u15 Z630 15),(R u15 Z630 15)⟩,⟨(R u26 Z1512 26),(R Z6166 u122 122),(R u26 Z1512 26),(R u26 Z1512 26)⟩,⟨Z2330,(R Z7081 u122 122),Z2330,Z2330⟩,⟨Z3496,(R (R Z7847 u116 116) u122 122),Z3496,Z3496⟩⟩,⟨⟨(R u79 Z753 79),(R (R Z5401 u86 86) u106 106),(R u79 Z753 79),(R u79 Z753 79)⟩,⟨Z1786,(R (R Z6562 u54 54) u118 118),Z1786,Z1786⟩,⟨(R u49 Z2597 49),Z7227,(R u49 Z2597 49),(R u49 Z2597 49)⟩,Z3726⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3854,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u113 (R u65 Z853 65) 113),(R (R Z5504 u48 48) u112 112),(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨(R u40 Z1824 40),Z6676,(R u40 Z1824 40),(R u40 Z1824 40)⟩,⟨(R u113 Z2739 113),(R Z7264 u122 122),(R u113 Z2739 113),(R u113 Z2739 113)⟩⟩,⟨⟨Z261,Z4510,Z261,Z261⟩,⟨(R u88 (R u84 Z1214 84) 88),(R Z5772 u106 106),(R u88 (R u84 Z1214 84) 88),(R u88 (R u84 Z1214 84) 88)⟩,⟨Z1977,(R Z6834 u68 68),Z1977,Z1977⟩,⟨(R Z3122 u116 116),(R Z7594 u116 116),(R Z3122 u116 116),(R Z3122 u116 116)⟩⟩,⟨⟨(R u26 Z462 26),(R (R Z4905 u76 76) u86 86),(R u26 Z462 26),(R u26 Z462 26)⟩,⟨Z1401,(R (R Z6019 u68 68) u116 116),Z1401,Z1401⟩,⟨Z2203,(R Z6981 u122 122),Z2203,Z2203⟩,⟨(R u127 Z3295 127),(R (R (R Z7732 u54 54) u118 118) u122 122),(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩,⟨⟨Z695,(R (R Z5153 u48 48) u112 112),Z695,Z695⟩,⟨(R u63 (R u15 Z1572 15) 63),Z6272,(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨Z2382,Z7128,Z2382,Z2382⟩,Z3575⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3883,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u84 Z951 84),(R (R Z5628 u48 48) u112 112),(R u84 Z951 84),(R u84 Z951 84)⟩,⟨(R (R Z1866 u68 68) u104 104),(R Z6719 u68 68),(R (R Z1866 u68 68) u104 104),(R (R Z1866 u68 68) u104 104)⟩,⟨Z2855,Z7296,Z2855,Z2855⟩⟩,⟨⟨Z291,Z4698,Z291,Z291⟩,⟨(R Z1286 u90 90),(R Z5801 u106 106),(R Z1286 u90 90),(R Z1286 u90 90)⟩,⟨(R u40 Z2037 40),(R (R (R Z6861 u54 54) u68 68) u118 118),(R u40 Z2037 40),(R u40 Z2037 40)⟩,⟨(R u127 Z3166 127),Z7637,(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R u15 Z518 15),(R (R (R Z4962 u48 48) u76 76) u112 112),(R u15 Z518 15),(R u15 Z518 15)⟩,⟨Z1471,Z6068,Z1471,Z1471⟩,⟨Z2242,(R (R Z7032 u54 54) u118 118),Z2242,Z2242⟩,⟨Z3359,(R (R Z7764 u54 54) u118 118),Z3359,Z3359⟩⟩,⟨⟨Z715,(R Z5350 u86 86),Z715,Z715⟩,⟨(R u88 Z1649 88),Z6436,(R u88 Z1649 88),(R u88 Z1649 88)⟩,⟨(R u49 Z2509 49),(R Z7162 u122 122),(R u49 Z2509 49),(R u49 Z2509 49)⟩,Z3633⟩⟩,⟨⟨⟨(R u1 Z104 1),(R (R Z4060 u76 76) u86 86),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1069,Z5674,Z1069,Z1069⟩,⟨Z1900,(R (R Z6747 u68 68) u122 122),Z1900,Z1900⟩,⟨(R u26 Z2978 26),(R Z7387 u122 122),(R u26 Z2978 26),(R u26 Z2978 26)⟩⟩,⟨⟨(R u79 Z340 79),(R Z4761 u106 106),(R u79 Z340 79),(R u79 Z340 79)⟩,⟨(R u26 Z1303 26),(R Z5841 u106 106),(R u26 Z1303 26),(R u26 Z1303 26)⟩,⟨Z2109,(R Z6898 u116 116),Z2109,Z2109⟩,⟨(R (R Z3228 u118 118) u122 122),Z7673,(R (R Z3228 u118 118) u122 122),(R (R Z3228 u118 118) u122 122)⟩⟩,⟨⟨Z583,(R (R (R Z5017 u48 48) u76 76) u112 112),Z583,Z583⟩,⟨Z1500,Z6136,Z1500,Z1500⟩,⟨(R (R Z2293 u76 76) u112 112),(R (R Z7051 u54 54) u118 118),(R (R Z2293 u76 76) u112 112),(R (R Z2293 u76 76) u112 112)⟩,⟨Z3454,(R (R (R Z7815 u54 54) u116 116) u118 118),Z3454,Z3454⟩⟩,⟨⟨(R u15 Z741 15),(R (R Z5375 u86 86) u106 106),(R u15 Z741 15),(R u15 Z741 15)⟩,⟨Z1736,(R Z6490 u122 122),Z1736,Z1736⟩,⟨(R u113 Z2540 113),(R (R Z7200 u54 54) u118 118),(R u113 Z2540 113),(R u113 Z2540 113)⟩,Z3694⟩⟩,⟨⟨⟨(R u1 Z200 1),(R Z4294 u86 86),(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1142,(R (R Z5728 u48 48) u112 112),Z1142,Z1142⟩,⟨Z1931,(R Z6807 u68 68),Z1931,Z1931⟩,⟨(R u127 Z3063 127),(R (R Z7459 u54 54) u118 118),(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨Z406,Z4868,Z406,Z406⟩,⟨Z1371,(R (R Z5871 u48 48) u112 112),Z1371,Z1371⟩,⟨Z2144,Z6923,Z2144,Z2144⟩,⟨(R u127 Z3257 127),(R Z7696 u122 122),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R u79 Z645 79),(R Z5078 u86 86),(R u79 Z645 79),(R u79 Z645 79)⟩,⟨Z1516,Z6192,Z1516,Z1516⟩,⟨Z2344,Z7098,Z2344,Z2344⟩,⟨Z3506,(R (R (R Z7851 u54 54) u118 118) u122 122),Z3506,Z3506⟩⟩,⟨⟨(R u15 Z759 15),(R (R (R Z5412 u48 48) u86 86) u112 112),(R u15 Z759 15),(R u15 Z759 15)⟩,⟨Z1797,Z6578,Z1797,Z1797⟩,⟨(R u113 Z2633 113),Z7234,(R u113 Z2633 113),(R u113 Z2633 113)⟩,Z3745⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3864,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u26 Z881 26),(R (R Z5594 u48 48) u112 112),(R u26 Z881 26),(R u26 Z881 26)⟩,⟨Z1828,(R (R Z6696 u54 54) u118 118),Z1828,Z1828⟩,⟨(R Z2750 u118 118),Z7279,(R Z2750 u118 118),(R Z2750 u118 118)⟩⟩,⟨⟨Z268,Z4550,Z268,Z268⟩,⟨(R u88 (R u84 Z1227 84) 88),(R (R Z5779 u48 48) u112 112),(R u88 (R u84 Z1227 84) 88),(R u88 (R u84 Z1227 84) 88)⟩,⟨Z2015,(R Z6839 u68 68),Z2015,Z2015⟩,⟨(R u63 Z3128 63),(R Z7604 u122 122),(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R u26 Z475 26),(R (R (R Z4917 u48 48) u76 76) u112 112),(R u26 Z475 26),(R u26 Z475 26)⟩,⟨(R u26 Z1410 26),(R (R Z6026 u68 68) u122 122),(R u26 Z1410 26),(R u26 Z1410 26)⟩,⟨Z2218,(R (R Z6999 u54 54) u118 118),Z2218,Z2218⟩,⟨Z3317,Z7744,Z3317,Z3317⟩⟩,⟨⟨Z703,(R (R (R Z5174 u48 48) u106 106) u112 112),Z703,Z703⟩,⟨(R u127 (R u79 Z1598 79) 127),(R (R Z6288 u54 54) u118 118),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R (R Z2395 u106 106) u112 112),(R Z7134 u116 116),(R (R Z2395 u106 106) u112 112),(R (R Z2395 u106 106) u112 112)⟩,Z3591⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z3911 u86 86),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u88 (R u84 Z997 84) 88),(R (R Z5639 u48 48) u112 112),(R u88 (R u84 Z997 84) 88),(R u88 (R u84 Z997 84) 88)⟩,⟨(R (R (R Z1870 u68 68) u104 104) u116 116),(R (R (R Z6729 u54 54) u68 68) u118 118),(R (R (R Z1870 u68 68) u104 104) u116 116),(R (R (R Z1870 u68 68) u104 104) u116 116)⟩,⟨(R (R (R Z2906 u104 104) u116 116) u118 118),(R (R Z7330 u54 54) u118 118),(R (R (R Z2906 u104 104) u116 116) u118 118),(R (R (R Z2906 u104 104) u116 116) u118 118)⟩⟩,⟨⟨(R Z298 u86 86),(R (R Z4711 u48 48) u112 112),(R Z298 u86 86),(R Z298 u86 86)⟩,⟨(R u26 Z1291 26),(R (R Z5811 u48 48) u112 112),(R u26 Z1291 26),(R u26 Z1291 26)⟩,⟨(R u40 Z2046 40),(R (R Z6875 u68 68) u116 116),(R u40 Z2046 40),(R u40 Z2046 40)⟩,⟨(R Z3198 u54 54),(R (R Z7641 u54 54) u118 118),(R Z3198 u54 54),(R Z3198 u54 54)⟩⟩,⟨⟨(R u15 Z530 15),(R (R (R Z4987 u48 48) u76 76) u112 112),(R u15 Z530 15),(R u15 Z530 15)⟩,⟨Z1480,(R (R Z6094 u54 54) u118 118),Z1480,Z1480⟩,⟨Z2250,Z7037,Z2250,Z2250⟩,⟨Z3378,(R (R (R Z7768 u54 54) u118 118) u122 122),Z3378,Z3378⟩⟩,⟨⟨Z719,(R (R Z5356 u86 86) u106 106),Z719,Z719⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R Z6444 u54 54) u118 118),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u49 Z2524 49),(R Z7167 u116 116),(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3642⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z4126 u86 86),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R Z1074 u86 86),(R (R (R Z5689 u48 48) u106 106) u112 112),(R Z1074 u86 86),(R Z1074 u86 86)⟩,⟨Z1911,(R Z6755 u68 68),Z1911,Z1911⟩,⟨Z2986,(R (R (R Z7395 u54 54) u116 116) u118 118),Z2986,Z2986⟩⟩,⟨⟨(R u79 Z346 79),(R Z4790 u86 86),(R u79 Z346 79),(R u79 Z346 79)⟩,⟨(R u26 Z1307 26),(R (R (R Z5848 u48 48) u106 106) u112 112),(R u26 Z1307 26),(R u26 Z1307 26)⟩,⟨(R Z2130 u106 106),Z6904,(R Z2130 u106 106),(R Z2130 u106 106)⟩,⟨(R u63 Z3238 63),(R (R Z7680 u54 54) u118 118),(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨Z589,(R (R (R Z5025 u48 48) u76 76) u112 112),Z589,Z589⟩,⟨Z1504,Z6148,Z1504,Z1504⟩,⟨Z2302,Z7057,Z2302,Z2302⟩,⟨Z3460,(R Z7836 u122 122),Z3460,Z3460⟩⟩,⟨⟨(R u79 Z745 79),(R (R Z5383 u86 86) u106 106),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨Z1754,(R (R Z6526 u54 54) u118 118),Z1754,Z1754⟩,⟨(R u49 Z2545 49),Z7217,(R u49 Z2545 49),(R u49 Z2545 49)⟩,Z3703⟩⟩,⟨⟨⟨(R u65 Z221 65),(R Z4302 u86 86),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R Z1154 u24 24),(R (R Z5743 u48 48) u112 112),(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨(R u40 Z1939 40),(R (R Z6815 u68 68) u116 116),(R u40 Z1939 40),(R u40 Z1939 40)⟩,⟨Z3082,(R (R (R Z7486 u54 54) u116 116) u118 118),Z3082,Z3082⟩⟩,⟨⟨(R u1 Z426 1),(R (R Z4872 u48 48) u112 112),(R u1 Z426 1),(R u1 Z426 1)⟩,⟨Z1382,(R Z5958 u68 68),Z1382,Z1382⟩,⟨Z2148,Z6960,Z2148,Z2148⟩,⟨(R u127 Z3261 127),(R (R Z7710 u54 54) u118 118),(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨(R u79 Z656 79),(R Z5086 u86 86),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨Z1520,Z6204,Z1520,Z1520⟩,⟨Z2353,(R Z7106 u122 122),Z2353,Z2353⟩,Z3530⟩,⟨⟨(R u15 Z764 15),(R (R Z5439 u48 48) u112 112),(R u15 Z764 15),(R u15 Z764 15)⟩,⟨Z1808,(R (R Z6596 u54 54) u118 118),Z1808,Z1808⟩,⟨(R Z2645 u116 116),Z7243,(R Z2645 u116 116),(R Z2645 u116 116)⟩,Z3767⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3799,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R (R Z810 u76 76) u112 112),(R (R Z5469 u48 48) u112 112),(R (R Z810 u76 76) u112 112),(R (R Z810 u76 76) u112 112)⟩,⟨Z1815,(R (R Z6624 u54 54) u118 118),Z1815,Z1815⟩,⟨(R Z2672 u20 20),Z7252,(R Z2672 u20 20),(R Z2672 u20 20)⟩⟩,⟨⟨(R u65 Z233 65),Z4422,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u88 Z1162 88),(R (R Z5757 u48 48) u112 112),(R u88 Z1162 88),(R u88 Z1162 88)⟩,⟨Z1968,(R Z6820 u68 68),Z1968,Z1968⟩,⟨Z3093,(R Z7577 u122 122),Z3093,Z3093⟩⟩,⟨⟨(R u65 Z446 65),(R (R (R Z4885 u48 48) u106 106) u112 112),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1392,(R Z5978 u68 68),Z1392,Z1392⟩,⟨Z2153,Z6972,Z2153,Z2153⟩,⟨(R u63 Z3268 63),(R Z7724 u116 116),(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨Z669,Z5128,Z669,Z669⟩,⟨(R (R Z1547 u86 86) u90 90),(R (R Z6226 u54 54) u118 118),(R (R Z1547 u86 86) u90 90),(R (R Z1547 u86 86) u90 90)⟩,⟨Z2358,(R (R Z7116 u54 54) u118 118),Z2358,Z2358⟩,Z3539⟩⟩,⟨⟨⟨Z35,Z3875,Z35,Z35⟩,⟨Z934,Z5608,Z934,Z934⟩,⟨Z1833,(R (R (R Z6704 u54 54) u116 116) u118 118),Z1833,Z1833⟩,⟨(R u127 Z2837 127),(R (R Z7285 u54 54) u118 118),(R u127 Z2837 127),(R u127 Z2837 127)⟩⟩,⟨⟨Z273,(R (R Z4576 u48 48) u112 112),Z273,Z273⟩,⟨Z1273,Z5788,Z1273,Z1273⟩,⟨(R Z2027 u104 104),(R (R (R Z6846 u54 54) u68 68) u118 118),(R Z2027 u104 104),(R Z2027 u104 104)⟩,⟨(R u127 Z3152 127),(R (R Z7628 u54 54) u118 118),(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R (R (R Z508 u76 76) u90 90) u106 106),(R (R Z4943 u76 76) u86 86),(R (R (R Z508 u76 76) u90 90) u106 106),(R (R (R Z508 u76 76) u90 90) u106 106)⟩,⟨(R u84 Z1429 84),Z6036,(R u84 Z1429 84),(R u84 Z1429 84)⟩,⟨Z2230,(R (R Z7014 u54 54) u118 118),Z2230,Z2230⟩,⟨Z3325,(R (R Z7757 u54 54) u118 118),Z3325,Z3325⟩⟩,⟨⟨Z708,(R (R Z5188 u48 48) u112 112),Z708,Z708⟩,⟨Z1629,(R (R Z6344 u54 54) u118 118),Z1629,Z1629⟩,⟨Z2401,(R Z7144 u122 122),Z2401,Z2401⟩,Z3615⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z4033 u48 48) u112 112),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1023,(R Z5656 u106 106),Z1023,Z1023⟩,⟨Z1887,(R Z6737 u68 68),Z1887,Z1887⟩,⟨(R u113 Z2952 113),(R (R Z7351 u54 54) u118 118),(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R u15 Z314 15),(R Z4733 u76 76),(R u15 Z314 15),(R u15 Z314 15)⟩,⟨(R u26 Z1296 26),(R (R (R Z5819 u48 48) u106 106) u112 112),(R u26 Z1296 26),(R u26 Z1296 26)⟩,⟨Z2083,(R (R (R (R Z6881 u54 54) u68 68) u116 116) u118 118),Z2083,Z2083⟩,⟨(R Z3203 u54 54),Z7648,(R Z3203 u54 54),(R Z3203 u54 54)⟩⟩,⟨⟨(R u79 Z556 79),(R Z5003 u76 76),(R u79 Z556 79),(R u79 Z556 79)⟩,⟨Z1491,Z6108,Z1491,Z1491⟩,⟨Z2258,Z7043,Z2258,Z2258⟩,⟨Z3434,(R Z7790 u122 122),Z3434,Z3434⟩⟩,⟨⟨(R u15 Z726 15),(R Z5364 u86 86),(R u15 Z726 15),(R u15 Z726 15)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z6472,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2530 113),(R (R (R Z7172 u54 54) u118 118) u122 122),(R u113 Z2530 113),(R u113 Z2530 113)⟩,Z3661⟩⟩,⟨⟨⟨(R Z162 u20 20),Z4186,(R Z162 u20 20),(R Z162 u20 20)⟩,⟨Z1093,(R (R Z5713 u48 48) u112 112),Z1093,Z1093⟩,⟨Z1922,(R (R Z6763 u68 68) u122 122),Z1922,Z1922⟩,⟨(R u127 Z3049 127),Z7423,(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨Z364,(R (R Z4845 u48 48) u112 112),Z364,Z364⟩,⟨Z1343,(R (R Z5858 u48 48) u112 112),Z1343,Z1343⟩,⟨Z2137,Z6911,Z2137,Z2137⟩,⟨(R u127 Z3250 127),(R (R (R Z7687 u54 54) u118 118) u122 122),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨(R u15 Z620 15),(R (R Z5041 u76 76) u106 106),(R u15 Z620 15),(R u15 Z620 15)⟩,⟨Z1509,(R (R Z6162 u54 54) u118 118),Z1509,Z1509⟩,⟨Z2326,Z7069,Z2326,Z2326⟩,⟨Z3488,(R (R (R Z7842 u54 54) u118 118) u122 122),Z3488,Z3488⟩⟩,⟨⟨(R u79 Z750 79),(R (R (R Z5393 u48 48) u86 86) u112 112),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨(R Z1762 u106 106),Z6552,(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨(R (R (R Z2593 u116 116) u118 118) u122 122),(R Z7224 u116 116),(R (R (R Z2593 u116 116) u118 118) u122 122),(R (R (R Z2593 u116 116) u118 118) u122 122)⟩,Z3721⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3829,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u49 (R u1 Z830 1) 49),(R (R (R Z5490 u48 48) u106 106) u112 112),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨Z1821,(R (R Z6667 u54 54) u118 118),Z1821,Z1821⟩,⟨(R u49 Z2717 49),Z7260,(R u49 Z2717 49),(R u49 Z2717 49)⟩⟩,⟨⟨Z244,Z4470,Z244,Z244⟩,⟨Z1171,(R Z5768 u106 106),Z1171,Z1171⟩,⟨(R (R Z1974 u104 104) u118 118),(R (R Z6828 u68 68) u122 122),(R (R Z1974 u104 104) u118 118),(R (R Z1974 u104 104) u118 118)⟩,⟨(R (R Z3118 u116 116) u122 122),(R (R Z7586 u54 54) u118 118),(R (R Z3118 u116 116) u122 122),(R (R Z3118 u116 116) u122 122)⟩⟩,⟨⟨(R u65 Z452 65),(R (R Z4898 u48 48) u112 112),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨(R u26 Z1397 26),(R Z5994 u68 68),(R u26 Z1397 26),(R u26 Z1397 26)⟩,⟨Z2157,Z6978,Z2157,Z2157⟩,⟨(R u127 Z3291 127),(R Z7729 u122 122),(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩,⟨⟨Z689,(R (R Z5144 u48 48) u112 112),Z689,Z689⟩,⟨(R (R Z1552 u86 86) u90 90),(R Z6232 u122 122),(R (R Z1552 u86 86) u90 90),(R (R Z1552 u86 86) u90 90)⟩,⟨Z2368,Z7124,Z2368,Z2368⟩,Z3566⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3880,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u84 Z948 84),Z5619,(R u84 Z948 84),(R u84 Z948 84)⟩,⟨(R u40 Z1837 40),(R (R (R Z6712 u54 54) u118 118) u122 122),(R u40 Z1837 40),(R u40 Z1837 40)⟩,⟨(R u127 Z2849 127),(R (R (R Z7290 u54 54) u116 116) u118 118),(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨Z284,(R (R Z4634 u48 48) u112 112),Z284,Z284⟩,⟨(R Z1282 u90 90),(R (R (R Z5798 u48 48) u106 106) u112 112),(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨(R u40 Z2033 40),(R (R Z6853 u68 68) u116 116),(R u40 Z2033 40),(R u40 Z2033 40)⟩,⟨(R u127 Z3163 127),(R (R (R Z7632 u54 54) u118 118) u122 122),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨Z512,(R (R (R (R Z4948 u48 48) u76 76) u86 86) u112 112),Z512,Z512⟩,⟨Z1468,Z6056,Z1468,Z1468⟩,⟨Z2238,(R (R Z7029 u54 54) u118 118),Z2238,Z2238⟩,⟨Z3352,(R (R Z7761 u54 54) u118 118),Z3352,Z3352⟩⟩,⟨⟨Z712,(R (R (R Z5323 u48 48) u86 86) u112 112),Z712,Z712⟩,⟨Z1645,Z6418,Z1645,Z1645⟩,⟨(R u127 (R u79 Z2443 79) 127),Z7159,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,Z3619⟩⟩,⟨⟨⟨(R u1 Z90 1),Z4046,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z1038,(R (R Z5668 u48 48) u112 112),Z1038,Z1038⟩,⟨Z1896,(R Z6744 u68 68),Z1896,Z1896⟩,⟨(R u113 Z2958 113),(R (R Z7360 u54 54) u118 118),(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R u79 Z331 79),(R (R (R Z4747 u48 48) u76 76) u112 112),(R u79 Z331 79),(R u79 Z331 79)⟩,⟨(R u26 Z1300 26),(R (R Z5833 u48 48) u112 112),(R u26 Z1300 26),(R u26 Z1300 26)⟩,⟨Z2104,Z6888,Z2104,Z2104⟩,⟨(R (R Z3225 u118 118) u122 122),(R Z7657 u116 116),(R (R Z3225 u118 118) u122 122),(R (R Z3225 u118 118) u122 122)⟩⟩,⟨⟨Z579,(R Z5012 u76 76),Z579,Z579⟩,⟨Z1496,Z6124,Z1496,Z1496⟩,⟨(R (R (R Z2290 u76 76) u106 106) u112 112),Z7048,(R (R (R Z2290 u76 76) u106 106) u112 112),(R (R (R Z2290 u76 76) u106 106) u112 112)⟩,⟨Z3446,(R (R Z7795 u116 116) u122 122),Z3446,Z3446⟩⟩,⟨⟨(R u15 Z732 15),(R (R (R Z5369 u48 48) u86 86) u112 112),(R u15 Z732 15),(R u15 Z732 15)⟩,⟨Z1733,(R (R Z6486 u54 54) u118 118),Z1733,Z1733⟩,⟨(R u113 Z2536 113),(R Z7187 u122 122),(R u113 Z2536 113),(R u113 Z2536 113)⟩,Z3689⟩⟩,⟨⟨⟨(R Z167 u20 20),(R Z4279 u86 86),(R Z167 u20 20),(R Z167 u20 20)⟩,⟨(R (R Z1102 u24 24) u54 54),(R (R Z5721 u48 48) u112 112),(R (R Z1102 u24 24) u54 54),(R (R Z1102 u24 24) u54 54)⟩,⟨(R u40 Z1926 40),(R (R Z6790 u68 68) u116 116),(R u40 Z1926 40),(R u40 Z1926 40)⟩,⟨(R u127 Z3057 127),(R Z7443 u122 122),(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R u88 Z382 88),Z4863,(R u88 Z382 88),(R u88 Z382 88)⟩,⟨Z1366,(R (R Z5865 u48 48) u112 112),Z1366,Z1366⟩,⟨Z2141,(R (R Z6915 u54 54) u118 118),Z2141,Z2141⟩,⟨(R u127 Z3254 127),Z7693,(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R u15 Z632 15),(R (R (R Z5052 u48 48) u76 76) u112 112),(R u15 Z632 15),(R u15 Z632 15)⟩,⟨(R u26 Z1513 26),(R Z6168 u122 122),(R u26 Z1513 26),(R u26 Z1513 26)⟩,⟨Z2340,Z7095,Z2340,Z2340⟩,⟨Z3498,(R (R (R Z7848 u54 54) u118 118) u122 122),Z3498,Z3498⟩⟩,⟨⟨(R u79 Z754 79),(R (R Z5402 u86 86) u106 106),(R u79 Z754 79),(R u79 Z754 79)⟩,⟨Z1788,(R (R Z6563 u54 54) u118 118),Z1788,Z1788⟩,⟨(R u49 Z2598 49),Z7228,(R u49 Z2598 49),(R u49 Z2598 49)⟩,Z3727⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3860,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u113 (R u65 Z856 65) 113),(R (R Z5505 u48 48) u112 112),(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨(R u40 Z1825 40),(R (R Z6683 u54 54) u118 118),(R u40 Z1825 40),(R u40 Z1825 40)⟩,⟨(R u113 Z2743 113),(R (R Z7270 u54 54) u118 118),(R u113 Z2743 113),(R u113 Z2743 113)⟩⟩,⟨⟨Z263,Z4534,Z263,Z263⟩,⟨(R u88 (R u84 Z1215 84) 88),(R Z5773 u106 106),(R u88 (R u84 Z1215 84) 88),(R u88 (R u84 Z1215 84) 88)⟩,⟨(R u40 Z1978 40),(R (R Z6836 u68 68) u116 116),(R u40 Z1978 40),(R u40 Z1978 40)⟩,⟨(R (R Z3123 u116 116) u122 122),(R Z7596 u122 122),(R (R Z3123 u116 116) u122 122),(R (R Z3123 u116 116) u122 122)⟩⟩,⟨⟨(R u26 Z469 26),(R Z4910 u76 76),(R u26 Z469 26),(R u26 Z469 26)⟩,⟨Z1404,(R (R (R Z6022 u54 54) u68 68) u118 118),Z1404,Z1404⟩,⟨Z2212,(R (R Z6990 u54 54) u118 118),Z2212,Z2212⟩,⟨(R u127 Z3297 127),Z7736,(R u127 Z3297 127),(R u127 Z3297 127)⟩⟩,⟨⟨Z696,Z5156,Z696,Z696⟩,⟨(R u63 (R u15 Z1573 15) 63),Z6280,(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨Z2383,Z7131,Z2383,Z2383⟩,Z3578⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3884,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u84 Z952 84),(R Z5632 u106 106),(R u84 Z952 84),(R u84 Z952 84)⟩,⟨(R (R (R Z1867 u68 68) u104 104) u116 116),(R Z6720 u68 68),(R (R (R Z1867 u68 68) u104 104) u116 116),(R (R (R Z1867 u68 68) u104 104) u116 116)⟩,⟨Z2859,(R (R Z7305 u54 54) u118 118),Z2859,Z2859⟩⟩,⟨⟨(R Z294 u86 86),Z4706,(R Z294 u86 86),(R Z294 u86 86)⟩,⟨Z1287,Z5802,Z1287,Z1287⟩,⟨(R u40 Z2040 40),(R Z6870 u68 68),(R u40 Z2040 40),(R u40 Z2040 40)⟩,⟨Z3177,Z7638,Z3177,Z3177⟩⟩,⟨⟨(R u15 Z519 15),(R Z4980 u76 76),(R u15 Z519 15),(R u15 Z519 15)⟩,⟨Z1473,Z6080,Z1473,Z1473⟩,⟨Z2244,(R (R (R Z7034 u54 54) u116 116) u118 118),Z2244,Z2244⟩,⟨Z3372,(R Z7765 u122 122),Z3372,Z3372⟩⟩,⟨⟨Z716,(R Z5352 u86 86),Z716,Z716⟩,⟨(R u88 Z1650 88),(R Z6438 u116 116),(R u88 Z1650 88),(R u88 Z1650 88)⟩,⟨(R u49 Z2514 49),Z7163,(R u49 Z2514 49),(R u49 Z2514 49)⟩,Z3637⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R (R Z4106 u48 48) u76 76) u112 112),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R Z1070 u86 86),(R (R Z5676 u48 48) u112 112),(R Z1070 u86 86),(R Z1070 u86 86)⟩,⟨Z1901,(R Z6751 u68 68),Z1901,Z1901⟩,⟨(R u26 Z2981 26),(R (R Z7390 u54 54) u118 118),(R u26 Z2981 26),(R u26 Z2981 26)⟩⟩,⟨⟨(R u79 Z341 79),(R (R Z4764 u48 48) u112 112),(R u79 Z341 79),(R u79 Z341 79)⟩,⟨(R u26 Z1304 26),(R (R (R Z5843 u48 48) u106 106) u112 112),(R u26 Z1304 26),(R u26 Z1304 26)⟩,⟨Z2121,(R (R Z6899 u54 54) u118 118),Z2121,Z2121⟩,⟨(R (R Z3229 u118 118) u122 122),Z7674,(R (R Z3229 u118 118) u122 122),(R (R Z3229 u118 118) u122 122)⟩⟩,⟨⟨Z585,(R Z5019 u76 76),Z585,Z585⟩,⟨(R u26 Z1501 26),Z6138,(R u26 Z1501 26),(R u26 Z1501 26)⟩,⟨(R (R (R Z2294 u76 76) u106 106) u112 112),(R Z7052 u122 122),(R (R (R Z2294 u76 76) u106 106) u112 112),(R (R (R Z2294 u76 76) u106 106) u112 112)⟩,⟨Z3455,(R (R (R Z7817 u54 54) u118 118) u122 122),Z3455,Z3455⟩⟩,⟨⟨(R u79 Z742 79),(R (R (R Z5378 u48 48) u86 86) u112 112),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨Z1737,(R Z6492 u122 122),Z1737,Z1737⟩,⟨Z2541,(R Z7201 u122 122),Z2541,Z2541⟩,Z3696⟩⟩,⟨⟨⟨(R u1 Z201 1),(R (R (R Z4298 u48 48) u86 86) u112 112),(R u1 Z201 1),(R u1 Z201 1)⟩,⟨(R Z1150 u24 24),(R (R (R Z5734 u48 48) u106 106) u112 112),(R Z1150 u24 24),(R Z1150 u24 24)⟩,⟨Z1933,(R Z6808 u68 68),Z1933,Z1933⟩,⟨Z3071,(R (R Z7466 u54 54) u118 118),Z3071,Z3071⟩⟩,⟨⟨(R u1 Z414 1),(R Z4869 u106 106),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1375,Z5882,Z1375,Z1375⟩,⟨Z2145,(R (R Z6930 u54 54) u118 118),Z2145,Z2145⟩,⟨(R u127 Z3258 127),(R Z7702 u116 116),(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨(R u79 Z646 79),(R Z5079 u86 86),(R u79 Z646 79),(R u79 Z646 79)⟩,⟨(R u26 Z1517 26),Z6194,(R u26 Z1517 26),(R u26 Z1517 26)⟩,⟨Z2345,Z7102,Z2345,Z2345⟩,⟨Z3517,(R (R (R (R Z7852 u54 54) u116 116) u118 118) u122 122),Z3517,Z3517⟩⟩,⟨⟨(R u15 Z760 15),(R (R (R Z5413 u48 48) u86 86) u112 112),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨Z1798,Z6580,Z1798,Z1798⟩,⟨(R u113 Z2634 113),(R (R Z7236 u54 54) u118 118),(R u113 Z2634 113),(R u113 Z2634 113)⟩,Z3756⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3866,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u26 Z882 26),Z5598,(R u26 Z882 26),(R u26 Z882 26)⟩,⟨(R u40 Z1829 40),(R Z6698 u122 122),(R u40 Z1829 40),(R u40 Z1829 40)⟩,⟨Z2806,(R (R Z7281 u54 54) u118 118),Z2806,Z2806⟩⟩,⟨⟨Z269,(R Z4562 u106 106),Z269,Z269⟩,⟨(R u88 (R Z1232 u86 86) 88),(R (R Z5783 u48 48) u112 112),(R u88 (R Z1232 u86 86) 88),(R u88 (R Z1232 u86 86) 88)⟩,⟨Z2016,(R Z6842 u68 68),Z2016,Z2016⟩,⟨(R u63 Z3137 63),(R (R Z7610 u54 54) u118 118),(R u63 Z3137 63),(R u63 Z3137 63)⟩⟩,⟨⟨(R u26 Z478 26),(R Z4919 u76 76),(R u26 Z478 26),(R u26 Z478 26)⟩,⟨Z1413,(R (R Z6028 u68 68) u122 122),Z1413,Z1413⟩,⟨Z2219,(R Z7000 u122 122),Z2219,Z2219⟩,⟨Z3318,(R (R Z7746 u54 54) u118 118),Z3318,Z3318⟩⟩,⟨⟨Z704,(R Z5176 u106 106),Z704,Z704⟩,⟨(R u127 (R u79 Z1599 79) 127),(R Z6292 u122 122),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R (R Z2396 u106 106) u112 112),(R (R Z7135 u54 54) u118 118),(R (R Z2396 u106 106) u112 112),(R (R Z2396 u106 106) u112 112)⟩,Z3593⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z3959 u48 48) u112 112),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u84 Z998 84),(R (R Z5647 u48 48) u112 112),(R u84 Z998 84),(R u84 Z998 84)⟩,⟨Z1871,(R (R Z6730 u68 68) u122 122),Z1871,Z1871⟩,⟨Z2912,(R Z7331 u122 122),Z2912,Z2912⟩⟩,⟨⟨(R Z299 u86 86),(R (R Z4714 u48 48) u112 112),(R Z299 u86 86),(R Z299 u86 86)⟩,⟨(R u26 Z1292 26),(R (R Z5812 u48 48) u112 112),(R u26 Z1292 26),(R u26 Z1292 26)⟩,⟨(R u40 Z2049 40),(R (R (R Z6876 u54 54) u68 68) u118 118),(R u40 Z2049 40),(R u40 Z2049 40)⟩,⟨(R Z3199 u54 54),(R Z7642 u122 122),(R Z3199 u54 54),(R Z3199 u54 54)⟩⟩,⟨⟨(R u15 Z531 15),(R Z4989 u76 76),(R u15 Z531 15),(R u15 Z531 15)⟩,⟨Z1481,(R (R Z6095 u54 54) u118 118),Z1481,Z1481⟩,⟨Z2251,Z7038,Z2251,Z2251⟩,⟨Z3380,(R (R Z7774 u54 54) u118 118),Z3380,Z3380⟩⟩,⟨⟨Z720,(R (R (R Z5359 u48 48) u86 86) u112 112),Z720,Z720⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z6448 u122 122),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2525 113),(R (R Z7168 u54 54) u118 118),(R u113 Z2525 113),(R u113 Z2525 113)⟩,Z3644⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4138,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1075,(R (R Z5702 u48 48) u112 112),Z1075,Z1075⟩,⟨Z1912,(R Z6756 u68 68),Z1912,Z1912⟩,⟨(R u63 Z3024 63),(R (R Z7396 u116 116) u122 122),(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨Z349,(R (R (R Z4795 u48 48) u86 86) u112 112),Z349,Z349⟩,⟨(R u26 Z1308 26),(R (R (R Z5849 u48 48) u106 106) u112 112),(R u26 Z1308 26),(R u26 Z1308 26)⟩,⟨(R Z2131 u106 106),Z6905,(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨(R u63 Z3241 63),(R Z7681 u122 122),(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨Z590,(R Z5027 u76 76),Z590,Z590⟩,⟨(R u26 Z1505 26),Z6150,(R u26 Z1505 26),(R u26 Z1505 26)⟩,⟨Z2303,Z7058,Z2303,Z2303⟩,⟨Z3462,(R Z7837 u116 116),Z3462,Z3462⟩⟩,⟨⟨(R u79 Z746 79),(R (R (R Z5386 u48 48) u86 86) u112 112),(R u79 Z746 79),(R u79 Z746 79)⟩,⟨Z1757,(R (R Z6527 u54 54) u118 118),Z1757,Z1757⟩,⟨(R u49 Z2549 49),Z7218,(R u49 Z2549 49),(R u49 Z2549 49)⟩,Z3706⟩⟩,⟨⟨⟨(R u65 Z225 65),(R Z4306 u86 86),(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R u88 Z1156 88),(R (R Z5747 u48 48) u112 112),(R u88 Z1156 88),(R u88 Z1156 88)⟩,⟨Z1942,(R (R (R Z6816 u54 54) u68 68) u118 118),Z1942,Z1942⟩,⟨Z3085,(R (R (R Z7488 u54 54) u118 118) u122 122),Z3085,Z3085⟩⟩,⟨⟨(R u65 Z434 65),(R Z4876 u106 106),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1387,(R Z5960 u68 68),Z1387,Z1387⟩,⟨Z2149,Z6961,Z2149,Z2149⟩,⟨(R u127 Z3263 127),Z7718,(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨(R u79 Z657 79),(R Z5087 u86 86),(R u79 Z657 79),(R u79 Z657 79)⟩,⟨Z1529,Z6212,Z1529,Z1529⟩,⟨Z2354,Z7107,Z2354,Z2354⟩,Z3531⟩,⟨⟨(R u15 Z766 15),Z5440,(R u15 Z766 15),(R u15 Z766 15)⟩,⟨Z1809,(R Z6600 u122 122),Z1809,Z1809⟩,⟨Z2664,Z7244,Z2664,Z2664⟩,Z3773⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3800,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z811,(R Z5474 u106 106),Z811,Z811⟩,⟨Z1817,(R Z6626 u122 122),Z1817,Z1817⟩,⟨(R Z2673 u20 20),(R Z7254 u116 116),(R Z2673 u20 20),(R Z2673 u20 20)⟩⟩,⟨⟨(R u65 Z237 65),Z4426,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R u88 Z1165 88),Z5759,(R u88 Z1165 88),(R u88 Z1165 88)⟩,⟨(R (R Z1971 u104 104) u118 118),(R Z6825 u68 68),(R (R Z1971 u104 104) u118 118),(R (R Z1971 u104 104) u118 118)⟩,⟨Z3094,Z7583,Z3094,Z3094⟩⟩,⟨⟨(R u65 Z447 65),(R (R Z4890 u48 48) u112 112),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1393,(R Z5982 u68 68),Z1393,Z1393⟩,⟨Z2154,Z6973,Z2154,Z2154⟩,⟨(R u63 Z3269 63),(R (R Z7725 u54 54) u118 118),(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨Z671,(R (R Z5134 u48 48) u112 112),Z671,Z671⟩,⟨(R (R Z1548 u86 86) u90 90),(R (R Z6227 u54 54) u118 118),(R (R Z1548 u86 86) u90 90),(R (R Z1548 u86 86) u90 90)⟩,⟨Z2365,(R Z7117 u122 122),Z2365,Z2365⟩,Z3540⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3876,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R Z939 u20 20),(R Z5610 u106 106),(R Z939 u20 20),(R Z939 u20 20)⟩,⟨Z1834,(R (R Z6706 u116 116) u122 122),Z1834,Z1834⟩,⟨(R u127 Z2840 127),(R Z7286 u122 122),(R u127 Z2840 127),(R u127 Z2840 127)⟩⟩,⟨⟨Z275,Z4578,Z275,Z275⟩,⟨Z1274,(R (R Z5792 u48 48) u112 112),Z1274,Z1274⟩,⟨(R Z2028 u104 104),(R (R Z6847 u68 68) u122 122),(R Z2028 u104 104),(R Z2028 u104 104)⟩,⟨(R u127 Z3153 127),(R Z7629 u122 122),(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R (R (R Z509 u76 76) u90 90) u106 106),(R (R Z4944 u76 76) u86 86),(R (R (R Z509 u76 76) u90 90) u106 106),(R (R (R Z509 u76 76) u90 90) u106 106)⟩,⟨(R u84 Z1438 84),Z6040,(R u84 Z1438 84),(R u84 Z1438 84)⟩,⟨Z2235,(R Z7015 u122 122),Z2235,Z2235⟩,⟨Z3326,(R Z7758 u122 122),Z3326,Z3326⟩⟩,⟨⟨Z709,(R (R Z5189 u48 48) u112 112),Z709,Z709⟩,⟨(R Z1630 u24 24),(R Z6346 u122 122),(R Z1630 u24 24),(R Z1630 u24 24)⟩,⟨(R u63 (R u15 Z2417 15) 63),(R (R Z7150 u54 54) u118 118),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,Z3616⟩⟩,⟨⟨⟨(R Z87 u68 68),(R (R Z4034 u48 48) u112 112),(R Z87 u68 68),(R Z87 u68 68)⟩,⟨Z1025,(R (R Z5659 u48 48) u112 112),Z1025,Z1025⟩,⟨Z1892,(R Z6738 u68 68),Z1892,Z1892⟩,⟨(R u113 Z2953 113),(R Z7352 u122 122),(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R u15 Z317 15),(R Z4738 u76 76),(R u15 Z317 15),(R u15 Z317 15)⟩,⟨(R u26 Z1297 26),(R (R Z5824 u48 48) u112 112),(R u26 Z1297 26),(R u26 Z1297 26)⟩,⟨Z2084,(R (R (R Z6882 u68 68) u116 116) u122 122),Z2084,Z2084⟩,⟨Z3213,(R Z7649 u116 116),Z3213,Z3213⟩⟩,⟨⟨(R u79 Z557 79),(R (R Z5005 u76 76) u106 106),(R u79 Z557 79),(R u79 Z557 79)⟩,⟨Z1492,Z6118,Z1492,Z1492⟩,⟨Z2262,Z7044,Z2262,Z2262⟩,⟨Z3436,(R (R Z7792 u54 54) u118 118),Z3436,Z3436⟩⟩,⟨⟨(R u15 Z727 15),(R (R Z5366 u86 86) u106 106),(R u15 Z727 15),(R u15 Z727 15)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z6478,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2531 113),Z7175,(R u113 Z2531 113),(R u113 Z2531 113)⟩,Z3663⟩⟩,⟨⟨⟨(R Z164 u20 20),(R Z4262 u86 86),(R Z164 u20 20),(R Z164 u20 20)⟩,⟨(R Z1097 u24 24),Z5715,(R Z1097 u24 24),(R Z1097 u24 24)⟩,⟨Z1923,(R (R (R Z6777 u54 54) u68 68) u118 118),Z1923,Z1923⟩,⟨(R u127 Z3050 127),(R (R Z7432 u54 54) u118 118),(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨(R u40 Z366 40),Z4847,(R u40 Z366 40),(R u40 Z366 40)⟩,⟨Z1355,(R (R Z5859 u48 48) u112 112),Z1355,Z1355⟩,⟨Z2138,Z6912,Z2138,Z2138⟩,⟨(R u127 Z3251 127),Z7689,(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨(R u15 Z621 15),(R (R (R Z5043 u48 48) u76 76) u112 112),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨Z1510,(R (R Z6163 u54 54) u118 118),Z1510,Z1510⟩,⟨Z2327,(R Z7079 u116 116),Z2327,Z2327⟩,⟨Z3489,(R Z7845 u122 122),Z3489,Z3489⟩⟩,⟨⟨(R u79 Z751 79),(R (R Z5397 u86 86) u106 106),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R Z1763 u106 106),(R Z6558 u116 116),(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨Z2594,(R (R Z7225 u54 54) u118 118),Z2594,Z2594⟩,Z3722⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3830,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u49 (R u1 Z831 1) 49),(R (R Z5495 u48 48) u112 112),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨Z1822,(R (R Z6668 u54 54) u118 118),Z1822,Z1822⟩,⟨(R u49 Z2719 49),(R Z7262 u116 116),(R u49 Z2719 49),(R u49 Z2719 49)⟩⟩,⟨⟨Z247,(R (R Z4498 u48 48) u112 112),Z247,Z247⟩,⟨Z1181,(R (R (R Z5770 u48 48) u106 106) u112 112),Z1181,Z1181⟩,⟨(R Z1975 u118 118),(R Z6829 u68 68),(R Z1975 u118 118),(R Z1975 u118 118)⟩,⟨(R (R Z3119 u116 116) u122 122),(R Z7587 u122 122),(R (R Z3119 u116 116) u122 122),(R (R Z3119 u116 116) u122 122)⟩⟩,⟨⟨Z455,(R (R Z4899 u48 48) u112 112),Z455,Z455⟩,⟨(R u26 Z1398 26),(R Z6008 u68 68),(R u26 Z1398 26),(R u26 Z1398 26)⟩,⟨Z2189,(R Z6979 u116 116),Z2189,Z2189⟩,⟨(R u127 Z3292 127),(R (R (R Z7730 u54 54) u116 116) u118 118),(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩,⟨⟨Z692,Z5146,Z692,Z692⟩,⟨(R u63 (R u15 Z1563 15) 63),Z6256,(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R Z2370 u48 48),(R (R Z7126 u54 54) u118 118),(R Z2370 u48 48),(R Z2370 u48 48)⟩,Z3572⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3881,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u84 Z949 84),(R (R Z5621 u48 48) u112 112),(R u84 Z949 84),(R u84 Z949 84)⟩,⟨Z1838,(R Z6713 u68 68),Z1838,Z1838⟩,⟨(R u127 Z2850 127),(R (R Z7291 u116 116) u122 122),(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨Z286,(R (R (R Z4658 u48 48) u106 106) u112 112),Z286,Z286⟩,⟨(R Z1283 u90 90),(R Z5799 u106 106),(R Z1283 u90 90),(R Z1283 u90 90)⟩,⟨(R u40 Z2034 40),(R (R (R Z6854 u54 54) u68 68) u118 118),(R u40 Z2034 40),(R u40 Z2034 40)⟩,⟨(R u127 Z3164 127),Z7633,(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R u15 Z513 15),(R (R Z4950 u76 76) u86 86),(R u15 Z513 15),(R u15 Z513 15)⟩,⟨Z1469,Z6060,Z1469,Z1469⟩,⟨Z2240,(R Z7030 u122 122),Z2240,Z2240⟩,⟨Z3353,(R Z7762 u122 122),Z3353,Z3353⟩⟩,⟨⟨Z713,(R Z5341 u86 86),Z713,Z713⟩,⟨(R u88 Z1646 88),Z6432,(R u88 Z1646 88),(R u88 Z1646 88)⟩,⟨(R u127 (R u79 Z2446 79) 127),(R Z7160 u116 116),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,Z3620⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z4050 u76 76),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1048,Z5671,Z1048,Z1048⟩,⟨Z1897,(R (R Z6745 u68 68) u116 116),Z1897,Z1897⟩,⟨(R Z2961 u122 122),(R Z7361 u122 122),(R Z2961 u122 122),(R Z2961 u122 122)⟩⟩,⟨⟨(R u79 Z334 79),(R Z4749 u76 76),(R u79 Z334 79),(R u79 Z334 79)⟩,⟨(R u26 Z1301 26),(R (R Z5834 u48 48) u112 112),(R u26 Z1301 26),(R u26 Z1301 26)⟩,⟨Z2107,Z6891,Z2107,Z2107⟩,⟨(R Z3226 u122 122),(R (R Z7658 u54 54) u118 118),(R Z3226 u122 122),(R Z3226 u122 122)⟩⟩,⟨⟨Z580,(R (R Z5014 u76 76) u106 106),Z580,Z580⟩,⟨Z1497,Z6128,Z1497,Z1497⟩,⟨(R (R (R Z2291 u76 76) u106 106) u112 112),Z7049,(R (R (R Z2291 u76 76) u106 106) u112 112),(R (R (R Z2291 u76 76) u106 106) u112 112)⟩,⟨Z3451,(R (R Z7810 u54 54) u118 118),Z3451,Z3451⟩⟩,⟨⟨(R u15 Z735 15),(R Z5371 u86 86),(R u15 Z735 15),(R u15 Z735 15)⟩,⟨Z1734,(R (R Z6487 u54 54) u118 118),Z1734,Z1734⟩,⟨(R u113 Z2537 113),Z7189,(R u113 Z2537 113),(R u113 Z2537 113)⟩,Z3690⟩⟩,⟨⟨⟨Z194,(R (R Z4286 u86 86) u106 106),Z194,Z194⟩,⟨Z1129,Z5723,Z1129,Z1129⟩,⟨(R u40 Z1928 40),(R (R (R Z6791 u54 54) u68 68) u118 118),(R u40 Z1928 40),(R u40 Z1928 40)⟩,⟨(R u127 Z3061 127),(R Z7450 u116 116),(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R u88 Z393 88),(R (R Z4864 u48 48) u112 112),(R u88 Z393 88),(R u88 Z393 88)⟩,⟨Z1369,(R (R Z5869 u48 48) u112 112),Z1369,Z1369⟩,⟨Z2142,(R Z6916 u122 122),Z2142,Z2142⟩,⟨(R u127 Z3255 127),(R Z7694 u116 116),(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨(R u15 Z634 15),(R (R (R Z5053 u48 48) u76 76) u112 112),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨Z1514,Z6184,Z1514,Z1514⟩,⟨Z2342,Z7096,Z2342,Z2342⟩,⟨Z3500,(R (R (R Z7849 u54 54) u116 116) u118 118),Z3500,Z3500⟩⟩,⟨⟨(R u79 Z755 79),(R (R (R Z5404 u48 48) u86 86) u112 112),(R u79 Z755 79),(R u79 Z755 79)⟩,⟨Z1789,(R (R Z6564 u54 54) u118 118),Z1789,Z1789⟩,⟨(R u49 Z2610 49),Z7232,(R u49 Z2610 49),(R u49 Z2610 49)⟩,Z3729⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3861,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u113 (R u65 Z857 65) 113),Z5506,(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨Z1826,(R Z6688 u122 122),Z1826,Z1826⟩,⟨(R u113 Z2744 113),(R Z7271 u122 122),(R u113 Z2744 113),(R u113 Z2744 113)⟩⟩,⟨⟨Z264,(R (R Z4538 u48 48) u112 112),Z264,Z264⟩,⟨(R u88 (R u84 Z1225 84) 88),(R (R Z5775 u48 48) u112 112),(R u88 (R u84 Z1225 84) 88),(R u88 (R u84 Z1225 84) 88)⟩,⟨Z1989,(R (R (R Z6837 u54 54) u68 68) u118 118),Z1989,Z1989⟩,⟨Z3124,Z7600,Z3124,Z3124⟩⟩,⟨⟨(R u26 Z471 26),(R Z4911 u76 76),(R u26 Z471 26),(R u26 Z471 26)⟩,⟨(R u26 Z1406 26),(R (R (R Z6023 u54 54) u68 68) u118 118),(R u26 Z1406 26),(R u26 Z1406 26)⟩,⟨Z2214,(R Z6991 u122 122),Z2214,Z2214⟩,⟨(R u127 Z3299 127),(R Z7738 u116 116),(R u127 Z3299 127),(R u127 Z3299 127)⟩⟩,⟨⟨Z697,(R (R Z5161 u48 48) u112 112),Z697,Z697⟩,⟨(R u127 (R u79 Z1589 79) 127),(R (R Z6286 u54 54) u118 118),(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨Z2384,Z7132,Z2384,Z2384⟩,Z3587⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3885,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z960,(R (R (R Z5634 u48 48) u106 106) u112 112),Z960,Z960⟩,⟨(R (R Z1868 u68 68) u116 116),(R Z6721 u68 68),(R (R Z1868 u68 68) u116 116),(R (R Z1868 u68 68) u116 116)⟩,⟨(R u40 Z2865 40),Z7321,(R u40 Z2865 40),(R u40 Z2865 40)⟩⟩,⟨⟨(R Z296 u86 86),(R (R Z4709 u48 48) u112 112),(R Z296 u86 86),(R Z296 u86 86)⟩,⟨(R u26 Z1289 26),(R (R Z5803 u48 48) u112 112),(R u26 Z1289 26),(R u26 Z1289 26)⟩,⟨(R u40 Z2042 40),(R (R Z6871 u68 68) u116 116),(R u40 Z2042 40),(R u40 Z2042 40)⟩,⟨Z3183,Z7639,Z3183,Z3183⟩⟩,⟨⟨(R u15 Z524 15),(R Z4981 u76 76),(R u15 Z524 15),(R u15 Z524 15)⟩,⟨Z1478,Z6084,Z1478,Z1478⟩,⟨Z2245,(R (R Z7035 u116 116) u122 122),Z2245,Z2245⟩,⟨Z3373,(R (R (R Z7766 u54 54) u116 116) u118 118),Z3373,Z3373⟩⟩,⟨⟨Z717,(R Z5353 u86 86),Z717,Z717⟩,⟨(R u88 Z1652 88),(R (R Z6442 u54 54) u118 118),(R u88 Z1652 88),(R u88 Z1652 88)⟩,⟨(R u49 Z2515 49),(R (R Z7165 u54 54) u118 118),(R u49 Z2515 49),(R u49 Z2515 49)⟩,Z3639⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z4114 u76 76),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R Z1071 u86 86),Z5679,(R Z1071 u86 86),(R Z1071 u86 86)⟩,⟨Z1905,(R Z6752 u68 68),Z1905,Z1905⟩,⟨Z2982,(R (R Z7393 u54 54) u118 118),Z2982,Z2982⟩⟩,⟨⟨(R u79 Z343 79),(R Z4788 u86 86),(R u79 Z343 79),(R u79 Z343 79)⟩,⟨(R u26 Z1305 26),(R Z5845 u106 106),(R u26 Z1305 26),(R u26 Z1305 26)⟩,⟨Z2122,(R Z6900 u122 122),Z2122,Z2122⟩,⟨(R u63 Z3232 63),(R (R Z7676 u54 54) u118 118),(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨Z587,(R (R Z5022 u76 76) u106 106),Z587,Z587⟩,⟨Z1502,Z6140,Z1502,Z1502⟩,⟨Z2295,Z7053,Z2295,Z2295⟩,⟨Z3456,Z7833,Z3456,Z3456⟩⟩,⟨⟨(R u79 Z743 79),(R Z5380 u86 86),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨Z1750,Z6510,Z1750,Z1750⟩,⟨(R u49 Z2543 49),Z7215,(R u49 Z2543 49),(R u49 Z2543 49)⟩,Z3697⟩⟩,⟨⟨⟨(R u1 Z211 1),(R (R (R Z4299 u48 48) u86 86) u112 112),(R u1 Z211 1),(R u1 Z211 1)⟩,⟨(R Z1151 u24 24),(R Z5736 u106 106),(R Z1151 u24 24),(R Z1151 u24 24)⟩,⟨(R u40 Z1935 40),(R Z6809 u68 68),(R u40 Z1935 40),(R u40 Z1935 40)⟩,⟨Z3073,(R (R Z7481 u54 54) u118 118),Z3073,Z3073⟩⟩,⟨⟨(R u1 Z415 1),Z4870,(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1377,Z5886,Z1377,Z1377⟩,⟨Z2146,(R (R Z6944 u54 54) u118 118),Z2146,Z2146⟩,⟨(R u127 Z3259 127),(R (R Z7703 u54 54) u118 118),(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨(R u79 Z647 79),(R (R Z5081 u86 86) u106 106),(R u79 Z647 79),(R u79 Z647 79)⟩,⟨(R u26 Z1518 26),Z6196,(R u26 Z1518 26),(R u26 Z1518 26)⟩,⟨Z2347,(R Z7104 u116 116),Z2347,Z2347⟩,Z3527⟩,⟨⟨(R u15 Z761 15),(R (R (R Z5414 u48 48) u86 86) u112 112),(R u15 Z761 15),(R u15 Z761 15)⟩,⟨Z1799,(R (R Z6594 u54 54) u118 118),Z1799,Z1799⟩,⟨(R u113 Z2635 113),(R Z7237 u122 122),(R u113 Z2635 113),(R u113 Z2635 113)⟩,Z3763⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3868,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R Z887 u20 20),Z5599,(R Z887 u20 20),(R Z887 u20 20)⟩,⟨(R u40 Z1830 40),(R Z6700 u122 122),(R u40 Z1830 40),(R u40 Z1830 40)⟩,⟨(R u63 Z2815 63),(R Z7282 u122 122),(R u63 Z2815 63),(R u63 Z2815 63)⟩⟩,⟨⟨Z270,(R (R Z4573 u48 48) u112 112),Z270,Z270⟩,⟨Z1235,(R (R Z5784 u48 48) u112 112),Z1235,Z1235⟩,⟨Z2022,(R Z6843 u68 68),Z2022,Z2022⟩,⟨(R u63 Z3139 63),Z7623,(R u63 Z3139 63),(R u63 Z3139 63)⟩⟩,⟨⟨Z481,(R (R Z4939 u76 76) u86 86),Z481,Z481⟩,⟨(R Z1419 u20 20),Z6030,(R Z1419 u20 20),(R Z1419 u20 20)⟩,⟨Z2223,Z7005,Z2223,Z2223⟩,⟨Z3319,Z7754,Z3319,Z3319⟩⟩,⟨⟨Z705,(R (R Z5179 u48 48) u112 112),Z705,Z705⟩,⟨Z1606,Z6314,Z1606,Z1606⟩,⟨(R (R Z2397 u106 106) u112 112),(R Z7136 u122 122),(R (R Z2397 u106 106) u112 112),(R (R Z2397 u106 106) u112 112)⟩,Z3595⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z3986 u86 86),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u88 (R u84 Z1001 84) 88),(R (R Z5648 u48 48) u112 112),(R u88 (R u84 Z1001 84) 88),(R u88 (R u84 Z1001 84) 88)⟩,⟨Z1873,(R Z6731 u68 68),Z1873,Z1873⟩,⟨(R u49 Z2920 49),Z7332,(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨Z300,(R (R Z4716 u48 48) u112 112),Z300,Z300⟩,⟨(R u26 Z1293 26),(R (R Z5813 u48 48) u112 112),(R u26 Z1293 26),(R u26 Z1293 26)⟩,⟨(R (R u40 Z2051 40) u48 48),(R (R Z6877 u68 68) u122 122),(R (R u40 Z2051 40) u48 48),(R (R u40 Z2051 40) u48 48)⟩,⟨Z3200,Z7643,Z3200,Z3200⟩⟩,⟨⟨(R u79 Z550 79),(R Z4992 u76 76),(R u79 Z550 79),(R u79 Z550 79)⟩,⟨Z1482,(R (R Z6096 u54 54) u118 118),Z1482,Z1482⟩,⟨Z2252,Z7040,Z2252,Z2252⟩,⟨Z3395,(R Z7784 u116 116),Z3395,Z3395⟩⟩,⟨⟨Z721,(R Z5361 u86 86),Z721,Z721⟩,⟨(R u49 (R u1 Z1678 1) 49),Z6458,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2526 113),(R Z7169 u122 122),(R u113 Z2526 113),(R u113 Z2526 113)⟩,Z3645⟩⟩,⟨⟨⟨(R Z139 u68 68),Z4146,(R Z139 u68 68),(R Z139 u68 68)⟩,⟨Z1081,(R (R Z5703 u48 48) u112 112),Z1081,Z1081⟩,⟨Z1918,(R Z6759 u68 68),Z1918,Z1918⟩,⟨(R u63 Z3025 63),(R (R (R Z7397 u54 54) u118 118) u122 122),(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨Z353,(R (R Z4809 u48 48) u112 112),Z353,Z353⟩,⟨(R u26 Z1309 26),(R Z5852 u106 106),(R u26 Z1309 26),(R u26 Z1309 26)⟩,⟨(R Z2133 u106 106),Z6906,(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨(R u63 Z3247 63),(R (R Z7683 u54 54) u118 118),(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨Z591,(R (R (R Z5032 u48 48) u76 76) u112 112),Z591,Z591⟩,⟨(R u26 Z1506 26),Z6152,(R u26 Z1506 26),(R u26 Z1506 26)⟩,⟨Z2304,Z7062,Z2304,Z2304⟩,⟨Z3463,(R (R Z7838 u54 54) u118 118),Z3463,Z3463⟩⟩,⟨⟨(R u79 Z747 79),(R Z5387 u86 86),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R Z1759 u106 106),(R (R Z6528 u54 54) u118 118),(R Z1759 u106 106),(R Z1759 u106 106)⟩,⟨(R u49 Z2550 49),Z7219,(R u49 Z2550 49),(R u49 Z2550 49)⟩,Z3713⟩⟩,⟨⟨⟨(R u65 Z226 65),(R Z4308 u86 86),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R u88 Z1158 88),(R (R Z5748 u48 48) u112 112),(R u88 Z1158 88),(R u88 Z1158 88)⟩,⟨Z1955,(R (R Z6817 u68 68) u122 122),Z1955,Z1955⟩,⟨Z3086,Z7567,Z3086,Z3086⟩⟩,⟨⟨(R u65 Z437 65),Z4877,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1388,(R Z5962 u68 68),Z1388,Z1388⟩,⟨Z2150,Z6966,Z2150,Z2150⟩,⟨Z3264,(R (R Z7721 u54 54) u118 118),Z3264,Z3264⟩⟩,⟨⟨(R u79 Z658 79),(R (R Z5098 u48 48) u112 112),(R u79 Z658 79),(R u79 Z658 79)⟩,⟨Z1530,Z6216,Z1530,Z1530⟩,⟨Z2355,Z7108,Z2355,Z2355⟩,Z3533⟩,⟨⟨(R u79 Z786 79),(R (R Z5450 u48 48) u112 112),(R u79 Z786 79),(R u79 Z786 79)⟩,⟨Z1812,Z6608,Z1812,Z1812⟩,⟨Z2668,(R (R Z7246 u54 54) u118 118),Z2668,Z2668⟩,Z3793⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p30686 ok30686)
