import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1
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
private def s29387 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3408249) (lf 57349) (lf 57349)) (node (lf 10920940896786378440712) (lf 864776898415689756) (lf 10920940896786378440712) (lf 10920940896786378440712)) (node (lf 14765629642) (lf 119861129461846) (lf 14765629642) (lf 14765629642)) (node (lf 7852679251) (lf 1062939679261163556) (lf 7852679251) (lf 7852679251))) (node (node (lf 1138699) (lf 981896882039767116) (lf 1138699) (lf 1138699)) (node (lf 33538661720085) (lf 13690830888) (lf 33538661720085) (lf 33538661720085)) (node (lf 119311441748167) (lf 666607515668217864) (lf 119311441748167) (lf 119311441748167)) (node (lf 16846250203) (lf 118758665027626) (lf 16846250203) (lf 16846250203))) (node (node (lf 810733704834072708) (lf 7084387473004291375120) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 105565532897460) (lf 14630469676) (lf 105565532897460) (lf 105565532897460)) (node (lf 121510733389981) (lf 747687700647411724) (lf 121510733389981) (lf 121510733389981)) (node (lf 3211529) (lf 972888576092618812) (lf 3211529) (lf 3211529))) (node (node (lf 778273) (lf 100063611633688) (lf 778273) (lf 778273)) (node (lf 98531217821735768226848834) (lf 9298239979323086733370) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 108807751456828358694338600) (lf 738671709728833556) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (lf 3211591))) (node (node (node (lf 1597575) (lf 3408255) (lf 1597575) (lf 1597575)) (node (lf 59927477723173) (lf 10469965852) (lf 59927477723173) (lf 59927477723173)) (node (lf 1071978770998018190) (lf 6980100108) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 66528305913909) (lf 990882084955062308) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 80999653353768227677749252) (lf 131954482479188) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 1098979476296319140) (lf 837768490630152236) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 66526426882133) (lf 747672308961034248) (lf 66526426882133) (lf 66526426882133)) (node (lf 139105067180253) (lf 972875381952970802) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 13745439023113) (lf 7896125277042280857616) (lf 13745439023113) (lf 13745439023113)) (node (lf 137451504287898) (lf 864790092555223092) (lf 137451504287898) (lf 137451504287898)) (node (lf 942181) (lf 828755793682972684) (lf 942181) (lf 942181)) (node (lf 3408153) (lf 134153707094086) (lf 3408153) (lf 3408153))) (node (node (lf 2214830097) (lf 112155823800344) (lf 2214830097) (lf 2214830097)) (node (lf 5973286983) (lf 138551351017536) (lf 5973286983) (lf 5973286983)) (node (lf 62129722712109) (lf 945837291111677972) (lf 62129722712109) (lf 62129722712109)) (lf 3162451))) (node (node (node (lf 90169886703749) (lf 981891931620196380) (lf 90169886703749) (lf 90169886703749)) (node (lf 1466419) (lf 918833285130780712) (lf 1466419) (lf 1466419)) (node (lf 1513271052682723344) (lf 13288333382) (lf 1513271052682723344) (lf 1513271052682723344)) (node (lf 8121147495) (lf 990883183661121574) (lf 8121147495) (lf 8121147495))) (node (node (lf 1187857) (lf 900799095143333904) (lf 1187857) (lf 1187857)) (node (lf 100617327796375) (lf 1080966172666970156) (lf 100617327796375) (lf 100617327796375)) (node (lf 1794139) (lf 7969822176946659196936) (lf 1794139) (lf 1794139)) (node (lf 909407) (lf 101162049568824) (lf 909407) (lf 909407))) (node (node (lf 10537361547) (lf 2953117720) (lf 10537361547) (lf 10537361547)) (node (lf 35738221912093) (lf 12080578612) (lf 35738221912093) (lf 35738221912093)) (node (lf 1990851) (lf 101162049536012) (lf 1990851) (lf 1990851)) (node (lf 3162407) (lf 129757136912476) (lf 3162407) (lf 3162407))) (node (node (lf 1466531) (lf 837755296490520604) (lf 1466531) (lf 1466531)) (node (lf 50033081294923) (lf 113263388508236) (lf 50033081294923) (lf 50033081294923)) (node (lf 132507057823949) (lf 6789149506826970382372) (lf 132507057823949) (lf 132507057823949)) (lf 3440987))) (node (node (node (lf 22541666230281) (lf 12080930868) (lf 22541666230281) (lf 22541666230281)) (node (lf 33538930286643) (lf 102262634922024) (lf 33538930286643) (lf 33538930286643)) (node (lf 51133264076883) (lf 1098999263142838335) (lf 51133264076883) (lf 51133264076883)) (node (lf 113643749955258445950943320) (lf 97867943788586) (lf 113643749955258445950943320) (lf 113643749955258445950943320))) (node (node (lf 12013756563) (lf 9664004112) (lf 12013756563) (lf 12013756563)) (node (lf 66524816023607) (lf 927853678659469356) (lf 66524816023607) (lf 66524816023607)) (node (lf 9224371956933029675162) (lf 134149546344456) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 8657969217) (lf 990893080071340088) (lf 8657969217) (lf 8657969217))) (node (node (lf 85835946946058649289785356) (lf 109955994976280) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 11806492703664705601592) (lf 7379562422871689527354) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 7047274567) (lf 16375513100) (lf 7047274567) (lf 7047274567)) (lf 3424565)) (node (node (lf 10847144912192639614982) (lf 6862999529118679597084) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 8634058123378647646346) (lf 963883575726997582) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 1974511) (lf 97867541135396) (lf 1974511) (lf 1974511)) (lf 3195245)))) (node (node (node (node (lf 155655) (lf 3506553) (lf 155655) (lf 155655)) (node (lf 10994736873683535806474) (lf 8855337961075482624028) (lf 10994736873683535806474) (lf 10994736873683535806474)) (node (lf 15839494349) (lf 131956025983066) (lf 15839494349) (lf 15839494349)) (node (lf 16846332147) (lf 118758262374436) (lf 16846332147) (lf 16846332147))) (node (node (lf 5033271307) (lf 1080976073842098252) (lf 5033271307) (lf 5033271307)) (node (lf 93091568025198314593222676) (lf 963883575726948392) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 119311441649815) (lf 6125057697579801018376) (lf 119311441649815) (lf 119311441649815)) (node (lf 2072701) (lf 134151828045866) (lf 2072701) (lf 2072701))) (node (node (lf 810733704834072708) (lf 7379562399781945344016) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 1531963) (lf 16912449580) (lf 1531963) (lf 1531963)) (node (lf 121510666272924) (lf 11006148620) (lf 121510666272924) (lf 121510666272924)) (node (lf 3195149) (lf 118754235842620) (lf 3195149) (lf 3195149))) (node (node (lf 778263) (lf 1135009369000722456) (lf 778263) (lf 778263)) (node (lf 127007486189767) (lf 900825486644019264) (lf 127007486189767) (lf 127007486189767)) (node (lf 7315742795) (lf 6789167512429386874900) (lf 7315742795) (lf 7315742795)) (lf 3342663))) (node (node (node (lf 1335443) (lf 107212048072720) (lf 1335443) (lf 1335443)) (node (lf 1400999) (lf 98959536521256) (lf 1400999) (lf 1400999)) (node (lf 5302231057) (lf 990873288258060308) (lf 5302231057) (lf 5302231057)) (node (lf 112434528969722038816768052) (lf 9003074047650059616292) (lf 112434528969722038816768052) (lf 112434528969722038816768052))) (node (node (lf 81000834017453136196747268) (lf 1135024766928781398) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (node (lf 1098979476296204436) (lf 98961684070444) (lf 1098979476296204436) (lf 1098979476296204436)) (node (lf 66526426882073) (lf 747672311913824264) (lf 66526426882073) (lf 66526426882073)) (node (lf 139104664527069) (lf 118759201898546) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 48932092846101) (lf 113259361976336) (lf 48932092846101) (lf 48932092846101)) (node (lf 35738222026797) (lf 8855337974269622157364) (lf 35738222026797) (lf 35738222026797)) (node (lf 1892581) (lf 990885382684229644) (lf 1892581) (lf 1892581)) (node (lf 3391773) (lf 129755928952906) (lf 3391773) (lf 3391773))) (node (node (lf 4362346513) (lf 688152) (lf 4362346513) (lf 4362346513)) (node (lf 7047159881) (lf 112163608428616) (lf 7047159881) (lf 7047159881)) (node (lf 62129722466349) (lf 108861583835156) (lf 62129722466349) (lf 62129722466349)) (lf 3293523))) (node (node (node (lf 4765048839) (lf 4496654376) (lf 4765048839) (lf 4765048839)) (node (lf 92487031319405306755432466) (lf 1135006070465789992) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 102158438020456222141603906) (lf 14967046232) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 16577880279) (lf 111061815083046) (lf 16577880279) (lf 16577880279))) (node (node (lf 9731956873) (lf 702640709391581200) (lf 9731956873) (lf 9731956873)) (node (lf 828762948696850582) (lf 918839882200645676) (lf 828762948696850582) (lf 828762948696850582)) (node (lf 104576584825608357357895706) (lf 9127297032) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 2105583) (lf 111063023042616) (lf 2105583) (lf 2105583))) (node (node (lf 14698111123) (lf 105557411561496) (lf 14698111123) (lf 14698111123)) (node (lf 68723570810925) (lf 105565330604086) (lf 68723570810925) (lf 68723570810925)) (node (lf 7315726437) (lf 118753161871372) (lf 7315726437) (lf 7315726437)) (node (lf 3424553) (lf 134156257230956) (lf 3424553) (lf 3424553))) (node (node (lf 88255274378863047984037892) (lf 85767544438812) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 99740291179273090748661770) (lf 13690896460) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 1135039063399416036) (lf 8117315080136474017828) (lf 1135039063399416036) (lf 1135039063399416036)) (lf 3277149))) (node (node (node (lf 79791760533807327459983364) (lf 864793393975787578) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 33538661834789) (lf 927847081589604392) (lf 33538661834789) (lf 33538661834789)) (node (lf 51132995624981) (lf 747672307484426248) (lf 51132995624981) (lf 51132995624981)) (node (lf 113643749955258445145505848) (lf 7969822195638356869162) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 1220629) (lf 864770297587662864) (lf 1220629) (lf 1220629)) (node (lf 35737953542185) (lf 1080976068271767596) (lf 35737953542185) (lf 35737953542185)) (node (lf 51133398294605) (lf 972852293282758664) (lf 51133398294605) (lf 51133398294605)) (node (lf 141304157569216) (lf 1098979471933636664) (lf 141304157569216) (lf 141304157569216))) (node (node (lf 85837127663780156267462668) (lf 131948911886360) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 12953526433) (lf 864793391090106426) (lf 12953526433) (lf 12953526433)) (node (lf 16040911015) (lf 118754235842572) (lf 16040911015) (lf 16040911015)) (lf 3359035)) (node (node (lf 31338833174565) (lf 98966515908636) (lf 31338833174565) (lf 31338833174565)) (node (lf 7315497035) (lf 119860592590926) (lf 7315497035) (lf 7315497035)) (node (lf 1958119) (lf 101166076067876) (lf 1958119) (lf 1958119)) (lf 3342701)))) (node (node (node (node (lf 1106053) (lf 3375485) (lf 1106053) (lf 1106053)) (node (lf 1053944578863022218) (lf 112160655638556) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 5302181903) (lf 138554572243056) (lf 5302181903) (lf 5302181903)) (node (lf 16577880243) (lf 134151425392676) (lf 16577880243) (lf 16577880243))) (node (node (lf 11476885643) (lf 13826023502) (lf 11476885643) (lf 11476885643)) (node (lf 99517816152213) (lf 8053751848) (lf 99517816152213) (lf 99517816152213)) (node (lf 135804116164759) (lf 90169080578056) (lf 135804116164759) (lf 135804116164759)) (node (lf 68727329235005) (lf 1062942977796407338) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 5838675991) (lf 7600959357463881646096) (lf 5838675991) (lf 5838675991)) (node (lf 94905178124558541550665754) (lf 7084369478396991160372) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 1826911) (lf 1098968476816801804) (lf 1826911) (lf 1826911)) (node (lf 3326221) (lf 1098999263142838332) (lf 3326221) (lf 3326221))) (node (node (lf 1319055) (lf 105561169854488) (lf 1319055) (lf 1319055)) (node (lf 127008023109831) (lf 113262583201856) (lf 127008023109831) (lf 127008023109831)) (node (lf 16846266603) (lf 801722101559345172) (lf 16846266603) (lf 16846266603)) (lf 3260747))) (node (node (node (lf 1409359877) (lf 107215269134360) (lf 1409359877) (lf 1409359877)) (node (lf 1958055) (lf 5637505064) (lf 1958055) (lf 1958055)) (node (lf 7583932489) (lf 11409285162) (lf 7583932489) (lf 7583932489)) (node (lf 139104664461493) (lf 828753594928267302) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 9731956871) (lf 16107462768) (lf 9731956871) (lf 9731956871)) (node (lf 93696104730989123407855638) (lf 864791188308672556) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 66526426767385) (lf 765686707470549000) (lf 66526426767385) (lf 66526426767385)) (node (lf 1139548161054703836) (lf 8117540267814424346674) (lf 1139548161054703836) (lf 1139548161054703836))) (node (node (lf 84628054252196339615170568) (lf 119856431841296) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (node (lf 33539064504349) (lf 927840484922605620) (lf 33539064504349) (lf 33539064504349)) (node (lf 1876131) (lf 11945787404) (lf 1876131) (lf 1876131)) (node (lf 3440927) (lf 14093713490) (lf 3440927) (lf 3440927))) (node (node (lf 105563922071696) (lf 14630469656) (lf 105563922071696) (lf 105563922071696)) (node (lf 119310502125705) (lf 13422461000) (lf 119310502125705) (lf 119310502125705)) (node (lf 110016382146554406048989228) (lf 120956211920916) (lf 110016382146554406048989228) (lf 110016382146554406048989228)) (lf 3424599))) (node (node (node (lf 13355786375) (lf 102265520603180) (lf 13355786375) (lf 13355786375)) (node (lf 133603213615283) (lf 918834384642424872) (lf 133603213615283) (lf 133603213615283)) (node (lf 133605361377491) (lf 15838576703) (lf 133605361377491) (lf 133605361377491)) (node (lf 16577650871) (lf 11140923430) (lf 16577650871) (lf 16577650871))) (node (node (lf 5570207763) (lf 85771570872336) (lf 5570207763) (lf 5570207763)) (node (lf 1107986125593821334) (lf 105561169854508) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 138003542139083) (lf 1062924286098374664) (lf 138003542139083) (lf 138003542139083)) (node (lf 2023663) (lf 12348883000) (lf 2023663) (lf 2023663))) (node (node (lf 8043618171440365453450) (lf 5637472280) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 95509714830349899919687724) (lf 112162400469046) (lf 95509714830349899919687724) (lf 95509714830349899919687724)) (node (lf 7315693605) (lf 134148203708428) (lf 7315693605) (lf 7315693605)) (node (lf 3260715) (lf 1062964968028962898) (lf 3260715) (lf 3260715))) (node (node (lf 98967120789636) (lf 810733698323677212) (lf 98967120789636) (lf 98967120789636)) (node (lf 113813212455051) (lf 117661435084876) (lf 113813212455051) (lf 113813212455051)) (node (lf 1135039063399366860) (lf 6789167521225479897124) (lf 1135039063399366860) (lf 1135039063399366860)) (lf 3195235))) (node (node (node (lf 110510650499207) (lf 12483584058) (lf 110510650499207) (lf 110510650499207)) (node (lf 64324987412517) (lf 1135012667535654952) (lf 64324987412517) (lf 64324987412517)) (node (lf 64327403610133) (lf 9126903816) (lf 64327403610133) (lf 64327403610133)) (node (lf 8389615675) (lf 972870983906459690) (lf 8389615675) (lf 8389615675))) (node (node (lf 46732801187861) (lf 963849490866208784) (lf 46732801187861) (lf 46732801187861)) (node (lf 66524279119913) (lf 117653516222508) (lf 66524279119913) (lf 66524279119913)) (node (lf 68725718605853) (lf 1098953083654569992) (lf 68725718605853) (lf 68725718605853)) (node (lf 3219847) (lf 14093533244) (lf 3219847) (lf 3219847))) (node (node (lf 87971467575444) (lf 864790088797028376) (lf 87971467575444) (lf 87971467575444)) (node (lf 581699) (lf 112162668904506) (lf 581699) (lf 581699)) (node (lf 1108016365720617126) (lf 129749620686860) (lf 1108016365720617126) (lf 1108016365720617126)) (lf 3375425)) (node (node (lf 57728185999399) (lf 102265050841116) (lf 57728185999399) (lf 57728185999399)) (node (lf 59928551710733) (lf 981902372551442516) (lf 59928551710733) (lf 59928551710733)) (node (lf 7584211049) (lf 8707691955289546227748) (lf 7584211049) (lf 7584211049)) (lf 3482023)))) (node (node (node (node (lf 1597573) (lf 3506557) (lf 1597573) (lf 1597573)) (node (lf 33538124898317) (lf 1134992876326518812) (lf 33538124898317) (lf 33538124898317)) (node (lf 131405532717199) (lf 81370235961356) (lf 131405532717199) (lf 131405532717199)) (node (lf 9224480056519836713138) (lf 8117540260117842952228) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 24740957921293) (lf 117660831105108) (lf 24740957921293) (lf 24740957921293)) (node (lf 134702591025317) (lf 16107044904) (lf 134702591025317) (lf 134702591025317)) (node (lf 9076798002144061571222) (lf 8707601867903835865096) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 114852675792889672658288700) (lf 101167015591986) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 12282159239) (lf 900799098364952592) (lf 12282159239) (lf 12282159239)) (node (lf 138001260109979) (lf 9297996781644673400884) (lf 138001260109979) (lf 138001260109979)) (node (lf 1827035) (lf 11140382732) (lf 1827035) (lf 1827035)) (node (lf 3195157) (lf 118760544075846) (lf 3195157) (lf 3195157))) (node (node (lf 1237135) (lf 13422362648) (lf 1237135) (lf 1237135)) (node (lf 8486430125394151096454) (lf 117660629778496) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 16846250187) (lf 101165002326036) (lf 16846250187) (lf 16846250187)) (lf 3244369))) (node (node (node (lf 2483200005) (lf 13087211544) (lf 2483200005) (lf 2483200005)) (node (lf 1974465) (lf 138546786959400) (lf 1974465) (lf 1974465)) (node (lf 1513271052682756168) (lf 12348547128) (lf 1513271052682756168) (lf 1513271052682756168)) (node (lf 134706416615604) (lf 828753597881057318) (lf 134706416615604) (lf 134706416615604))) (node (node (lf 13892706443) (lf 16913031292) (lf 13892706443) (lf 13892706443)) (node (lf 135802102669491) (lf 864793387331960876) (lf 135802102669491) (lf 135802102669491)) (node (lf 1777878) (lf 97865662087176) (lf 1777878) (lf 1777878)) (node (lf 1007735) (lf 909828284765143096) (lf 1007735) (lf 1007735))) (node (node (lf 3959660571) (lf 85764591550488) (lf 3959660571) (lf 3959660571)) (node (lf 68723570860061) (lf 1135006070466052148) (lf 68723570860061) (lf 68723570860061)) (node (lf 1892515) (lf 891813885987192844) (lf 1892515) (lf 1892515)) (node (lf 3227941) (lf 14496366680) (lf 3227941) (lf 3227941))) (node (node (lf 417827) (lf 138546787581976) (lf 417827) (lf 417827)) (node (lf 118760746303624) (lf 131954818023496) (lf 118760746303624) (lf 118760746303624)) (node (lf 139104396091627) (lf 8117540251321749930004) (lf 139104396091627) (lf 139104396091627)) (lf 3277145))) (node (node (node (lf 13355901063) (lf 13086916652) (lf 13355901063) (lf 13355901063)) (node (lf 8929043885775664726162) (lf 864793387331960872) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 981902380672499858) (lf 111057654505546) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 66528306077785) (lf 990883184466690086) (lf 66528306077785) (lf 66528306077785))) (node (node (lf 12013707411) (lf 864770297587630096) (lf 12013707411) (lf 12013707411)) (node (lf 31339772813337) (lf 13422362668) (lf 31339772813337) (lf 31339772813337)) (node (lf 138003407855771) (lf 118756383326216) (lf 138003407855771) (lf 138003407855771)) (node (lf 8658067577) (lf 909828286778523704) (lf 8658067577) (lf 8658067577))) (node (node (lf 33537050976269) (lf 98959536521240) (lf 33537050976269) (lf 33537050976269)) (node (lf 516155) (lf 119858981978166) (lf 516155) (lf 516155)) (node (lf 16443547813) (lf 14496235532) (lf 16443547813) (lf 16443547813)) (node (lf 3195187) (lf 9003074076237361938520) (lf 3195187) (lf 3195187))) (node (node (lf 1026919682161262724) (lf 85767544471580) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 120410416439435) (lf 138552156323916) (lf 120410416439435) (lf 120410416439435)) (node (lf 7584211023) (lf 8117333094534983532580) (lf 7584211023) (lf 7584211023)) (lf 3211625))) (node (node (node (lf 900799099506311300) (lf 13087801408) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 64325524332597) (lf 109959216431144) (lf 64325524332597) (lf 64325524332597)) (node (lf 48934106587207) (lf 1062924286097981448) (lf 48934106587207) (lf 48934106587207)) (node (lf 16980599003) (lf 1098971775351881770) (lf 16980599003) (lf 16980599003))) (node (node (lf 83418980840616371454885892) (lf 810727103401459728) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 66524816023577) (lf 8053751852) (lf 66524816023577) (lf 66524816023577)) (node (lf 68725718491165) (lf 828743699054886924) (lf 68725718491165) (lf 68725718491165)) (node (lf 3293443) (lf 15838576700) (lf 3293443) (lf 3293443))) (node (node (lf 120956816408724) (lf 98964099989528) (lf 120956816408724) (lf 120956816408724)) (node (lf 1663171) (lf 117660227125306) (lf 1663171) (lf 1663171)) (node (lf 62129453998121) (lf 6789140490831622602772) (lf 62129453998121) (lf 62129453998121)) (lf 3506497)) (node (node (lf 57727112224777) (lf 7527136358968959959068) (lf 57727112224777) (lf 57727112224777)) (node (lf 59929625468941) (lf 16107044948) (lf 59929625468941) (lf 59929625468941)) (node (lf 16175194349) (lf 909817289648865316) (lf 16175194349) (lf 16175194349)) (lf 3277173))))) (node (node (node (node (node (lf 90117) (lf 3424633) (lf 90117) (lf 90117)) (node (lf 10920940896786378424328) (lf 7527172387765978988572) (lf 10920940896786378424328) (lf 10920940896786378424328)) (node (lf 15839371466) (lf 131955757547606) (lf 15839371466) (lf 15839371466)) (node (lf 7852679219) (lf 1098968476816998436) (lf 7852679219) (lf 7852679219))) (node (node (lf 1006739467) (lf 13691543628) (lf 1006739467) (lf 1006739467)) (node (lf 64325524299813) (lf 1080976068271767592) (lf 64325524299813) (lf 64325524299813)) (node (lf 135804250415315) (lf 81372987424776) (lf 135804250415315) (lf 135804250415315)) (node (lf 16846250171) (lf 120957688315946) (lf 16846250171) (lf 16846250171))) (node (node (lf 85771907383428) (lf 7379535378184181071888) (lf 85771907383428) (lf 85771907383428)) (node (lf 12416630964) (lf 119854821228588) (lf 12416630964) (lf 12416630964)) (node (lf 139103053766813) (lf 765702099425329164) (lf 139103053766813) (lf 139103053766813)) (node (lf 3293449) (lf 972892974139195452) (lf 3293449) (lf 3293449))) (node (node (lf 221207) (lf 1135007169977434136) (lf 221207) (lf 221207)) (node (lf 98531217785703672605851654) (lf 1135009369001230394) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1925227) (lf 9002749779680795328532) (lf 1925227) (lf 1925227)) (lf 3227975))) (node (node (node (lf 1204363) (lf 3441023) (lf 1204363) (lf 1204363)) (node (lf 59926403915789) (lf 138548935098396) (lf 59926403915789) (lf 59926403915789)) (node (lf 8781650092016033906830) (lf 9932627988) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 68727329169461) (lf 9003001990056021557284) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 81000833945388945089052676) (lf 981902379597906006) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 1098979476296319124) (lf 864790088797028396) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 48934106603545) (lf 91268592222216) (lf 48934106603545) (lf 48934106603545)) (node (lf 141304224719085) (lf 1062947375842558002) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 18143619751945) (lf 112159850332176) (lf 18143619751945) (lf 18143619751945)) (node (lf 137451504222362) (lf 9298023803242437673012) (lf 137451504222362) (lf 137451504222362)) (node (lf 876647) (lf 93462515236876) (lf 876647) (lf 876647)) (node (lf 3424537) (lf 118760812511306) (lf 3424537) (lf 3424537))) (node (node (lf 4362346525) (lf 13690830872) (lf 4362346525) (lf 4362346525)) (node (lf 7047028807) (lf 9298239982621621616704) (lf 7047028807) (lf 7047028807)) (node (lf 62129722662957) (lf 972858889278554132) (lf 62129722662957) (lf 62129722662957)) (lf 3195219))) (node (node (node (lf 1105927) (lf 10940022812) (lf 1105927) (lf 1105927)) (node (lf 30240126951443) (lf 98961684070440) (lf 30240126951443) (lf 30240126951443)) (node (lf 1513271052548505616) (lf 13556768842) (lf 1513271052548505616) (lf 1513271052548505616)) (node (lf 8121147479) (lf 91266444918822) (lf 8121147479) (lf 8121147479))) (node (node (lf 1140973577) (lf 918813493921251344) (lf 1140973577) (lf 1140973577)) (node (lf 135801968418983) (lf 102262634922028) (lf 135801968418983) (lf 135801968418983)) (node (lf 51133398278219) (lf 8117396129536604045320) (lf 51133398278219) (lf 51133398278219)) (node (lf 115457138689183988937637950) (lf 1062950674377441336) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 12550643867) (lf 98959536488472) (lf 12550643867) (lf 12550643867)) (node (lf 68723839311917) (lf 138550545711156) (lf 68723839311917) (lf 68723839311917)) (node (lf 1990819) (lf 1062950674377408524) (lf 1990819) (lf 1990819)) (node (lf 3211559) (lf 134155183489116) (lf 3211559) (lf 3211559))) (node (node (lf 1351717) (lf 864776894657396764) (lf 1351717) (lf 1351717)) (node (lf 58829174300683) (lf 8855365009061525962828) (lf 58829174300683) (lf 58829174300683)) (node (lf 139104396091597) (lf 747687702123823140) (lf 139104396091597) (lf 139104396091597)) (lf 3490139))) (node (node (node (lf 40133852274697) (lf 13087703092) (lf 40133852274697) (lf 40133852274697)) (node (lf 31339638579237) (lf 1135009369000722472) (lf 31339638579237) (lf 31339638579237)) (node (lf 64327403610195) (lf 129749620686943) (lf 64327403610195) (lf 64327403610195)) (node (lf 113643749955258445950943288) (lf 8707664936990316838954) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 14161240211) (lf 1134986279256391696) (lf 14161240211) (lf 14161240211)) (node (lf 31339772715033) (lf 112155823800364) (lf 31339772715033) (lf 31339772715033)) (node (lf 9224371956933029609626) (lf 7969903241739952013320) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 17249050865) (lf 8707854095871248138296) (lf 17249050865) (lf 17249050865))) (node (node (lf 85837127537679366701088780) (lf 112155286667288) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 96718788228421268288241696) (lf 7527136375461634375738) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 7047274535) (lf 972886377069330444) (lf 7047274535) (lf 7047274535)) (lf 3359031)) (node (node (lf 12282290311) (lf 7084360458003596869660) (lf 12282290311) (lf 12282290311)) (node (lf 8634058124478159274122) (lf 13825114190) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 16040943823) (lf 7969795170742057713700) (lf 16040943823) (lf 16040943823)) (lf 3244397)))) (node (node (node (node (lf 155659) (lf 3539321) (lf 155659) (lf 155659)) (node (lf 90068884532266470469812234) (lf 900805695434719260) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 1695823) (lf 14630715482) (lf 1695823) (lf 1695823)) (node (lf 16443662547) (lf 120957285662756) (lf 16443662547) (lf 16443662547))) (node (node (lf 5033517067) (lf 113262784577614) (lf 5033517067) (lf 5033517067)) (node (lf 101716973740197) (lf 13825065000) (lf 101716973740197) (lf 101716973740197)) (node (lf 135804250415255) (lf 6272631650169745866760) (lf 135804250415255) (lf 135804250415255)) (node (lf 70926889558125) (lf 8117540263416377835562) (lf 70926889558125) (lf 70926889558125))) (node (node (lf 98966516703364) (lf 105562780467216) (lf 98966516703364) (lf 98966516703364)) (node (lf 33539064487979) (lf 131949449314348) (lf 33539064487979) (lf 33539064487979)) (node (lf 138553297944732) (lf 972867685371379724) (lf 138553297944732) (lf 138553297944732)) (node (lf 3244301) (lf 1062968266563715132) (lf 3244301) (lf 3244301))) (node (node (lf 86441664369572614215221262) (lf 900825483422728216) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 113812943986823) (lf 112163071557696) (lf 113812943986823) (lf 113812943986823)) (node (lf 7315742763) (lf 93468420816916) (lf 7315742763) (lf 7315742763)) (lf 3162443))) (node (node (node (lf 7158066364012550996100) (lf 10939924496) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 1400975) (lf 105557411594280) (lf 1400975) (lf 1400975)) (node (lf 7583948873) (lf 1062930883168428052) (lf 7583948873) (lf 7583948873)) (node (lf 112434676543674628493180980) (lf 6789167522324991524902) (lf 112434676543674628493180980) (lf 112434676543674628493180980))) (node (node (lf 81000834017453136398098436) (lf 14631067738) (lf 81000834017453136398098436) (lf 81000834017453136398098436)) (node (lf 1499191) (lf 12080021548) (lf 1499191) (lf 1499191)) (node (lf 66526426865737) (lf 8707610875103090622472) (lf 66526426865737) (lf 66526426865737)) (node (lf 1153060609606975724) (lf 11946229810) (lf 1153060609606975724) (lf 1153060609606975724))) (node (node (lf 48932092846089) (lf 9664364560) (lf 48932092846089) (lf 48932092846089)) (node (lf 35738222026781) (lf 918833285667848244) (lf 35738222026781) (lf 35738222026781)) (node (lf 1925349) (lf 93465468026892) (lf 1925349) (lf 1925349)) (node (lf 3490077) (lf 134153975529546) (lf 3490077) (lf 3490077))) (node (node (lf 10805813393) (lf 131948912214040) (lf 10805813393) (lf 10805813393)) (node (lf 5973286921) (lf 8855355999663247949896) (lf 5973286921) (lf 5973286921)) (node (lf 68726792233005) (lf 111060607123476) (lf 68726792233005) (lf 68726792233005)) (lf 3342675))) (node (node (node (lf 9597689991) (lf 107215269134376) (lf 9597689991) (lf 9597689991)) (node (lf 102816619602099) (lf 837769590141796392) (lf 102816619602099) (lf 102816619602099)) (node (lf 102158438002440724053245970) (lf 14764728412) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 16577880247) (lf 115459861659686) (lf 16577880247) (lf 16577880247))) (node (node (lf 10805715081) (lf 6641530507245635469328) (lf 10805715081) (lf 10805715081)) (node (lf 1107986675685277862) (lf 105558753935404) (lf 1107986675685277862) (lf 1107986675685277862)) (node (lf 121510733439179) (lf 972852292208787464) (lf 121510733439179) (lf 121510733439179)) (node (lf 2056439) (lf 115461069619256) (lf 2056439) (lf 2056439))) (node (node (lf 12550627467) (lf 109955994943512) (lf 12550627467) (lf 12550627467)) (node (lf 68723570810909) (lf 864791192066850870) (lf 68723570810909) (lf 68723570810909)) (node (lf 7852597349) (lf 120952453562380) (lf 7852597349) (lf 7852597349)) (node (lf 3457321) (lf 9002956972751445442630) (lf 3457321) (lf 3457321))) (node (node (lf 88255274414891845003001860) (lf 10469310492) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 99740291233316286277107722) (lf 1080976068271833164) (lf 99740291233316286277107722) (lf 99740291233316286277107722)) (node (lf 1080994218402152652) (lf 747687705076613156) (lf 1080994218402152652) (lf 1080994218402152652)) (lf 3318163))) (node (node (node (lf 79791760605864921497911300) (lf 918841538850160698) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 33538661834773) (lf 105558753935400) (lf 33538661834773) (lf 33538661834773)) (node (lf 64327135158293) (lf 765686706262343688) (lf 64327135158293) (lf 64327135158293)) (node (lf 113643749955257345633878072) (lf 828755796904312874) (lf 113643749955257345633878072) (lf 113643749955257345633878072))) (node (node (lf 29139004497941) (lf 900799095143497744) (lf 29139004497941) (lf 29139004497941)) (node (lf 35737953542169) (lf 112158239719468) (lf 35737953542169) (lf 35737953542169)) (node (lf 68725718605909) (lf 8707836055084459556872) (lf 68725718605909) (lf 68725718605909)) (node (lf 3162371) (lf 9003074058645175894072) (lf 3162371) (lf 3162371))) (node (node (lf 85837127663781805736230924) (lf 8053424152) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 17248559289) (lf 9298023806540972556346) (lf 17248559289) (lf 17248559289)) (node (lf 16577781959) (lf 1062968266563715084) (lf 16577781959) (lf 16577781959)) (lf 3178813)) (node (node (lf 22542605918217) (lf 7084387479601361141788) (lf 22542605918217) (lf 22542605918217)) (node (lf 5167996941) (lf 131955220676686) (lf 5167996941) (lf 5167996941)) (node (lf 1958095) (lf 7969822192339821985828) (lf 1958095) (lf 1958095)) (lf 3285391)))) (node (node (node (node (lf 1138821) (lf 3391869) (lf 1138821) (lf 1138821)) (node (lf 33538124898341) (lf 9298077833243826683932) (lf 33538124898341) (lf 33538124898341)) (node (lf 61028197556295) (lf 16912449656) (lf 61028197556295) (lf 61028197556295)) (node (lf 16846315731) (lf 7969885242734605287460) (lf 16846315731) (lf 16846315731))) (node (node (lf 13624369291) (lf 1135020368882270286) (lf 13624369291) (lf 13624369291)) (node (lf 134702322573477) (lf 138546787287080) (lf 134702322573477) (lf 134702322573477)) (node (lf 135804116066455) (lf 7969732104954111623176) (lf 135804116066455) (lf 135804116066455)) (node (lf 68726792364093) (lf 1098971775352242218) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 5838921751) (lf 900799095949033488) (lf 5838921751) (lf 5838921751)) (node (lf 94905178124558541550600218) (lf 819754096281436212) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 778331) (lf 765703198936973324) (lf 778331) (lf 778331)) (node (lf 3457297) (lf 129749620686908) (lf 3457297) (lf 3457297))) (node (node (lf 1269911) (lf 1135012667535654936) (lf 1269911) (lf 1269911)) (node (lf 118211393151111) (lf 12885590080) (lf 118211393151111) (lf 118211393151111)) (node (lf 15906726091) (lf 97866467393556) (lf 15906726091) (lf 15906726091)) (lf 3490125))) (node (node (node (lf 2483101701) (lf 13086916632) (lf 2483101701) (lf 2483101701)) (node (lf 1958031) (lf 360488) (lf 1958031) (lf 1958031)) (node (lf 5167980561) (lf 11946156082) (lf 5167980561) (lf 5167980561)) (node (lf 138554908754148) (lf 101166210285606) (lf 138554908754148) (lf 138554908754148))) (node (node (lf 1187983) (lf 16107724912) (lf 1187983) (lf 1187983)) (node (lf 93696104730989123407757334) (lf 12214255660) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 12691900403601495457864) (lf 93467615510536) (lf 12691900403601495457864) (lf 12691900403601495457864)) (node (lf 1153060609204256988) (lf 9002983983354093436978) (lf 1153060609204256988) (lf 1153060609204256988))) (node (node (lf 84628054252200188107210760) (lf 131951059927056) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 68723570860085) (lf 113261777895476) (lf 68723570860085) (lf 68723570860085)) (node (lf 1925351) (lf 1062947375842476044) (lf 1925351) (lf 1925351)) (node (lf 3490079) (lf 129756465823826) (lf 3490079) (lf 3490079))) (node (node (lf 303139) (lf 16107044888) (lf 303139) (lf 303139)) (node (lf 14497161414) (lf 117661166649416) (lf 14497161414) (lf 14497161414)) (node (lf 110016824881924623630434348) (lf 9932963860) (lf 110016824881924623630434348) (lf 110016824881924623630434348)) (lf 3490135))) (node (node (node (lf 11208351879) (lf 105564055535660) (lf 11208351879) (lf 11208351879)) (node (lf 102816619585683) (lf 12214255656) (lf 102816619585683) (lf 102816619585683)) (node (lf 120410953375891) (lf 15838576735) (lf 120410953375891) (lf 120410953375891)) (node (lf 1112522164304265398) (lf 129753513033766) (lf 1112522164304265398) (lf 1112522164304265398))) (node (node (lf 5570453523) (lf 702640714760290320) (lf 5570453523) (lf 5570453523)) (node (lf 1515577) (lf 1135012667535654956) (lf 1515577) (lf 1515577)) (node (lf 121510733373595) (lf 108860778528776) (lf 121510733373595) (lf 121510733373595)) (node (lf 1958111) (lf 129754720993336) (lf 1958111) (lf 1958111))) (node (node (lf 1286173) (lf 327704) (lf 1286173) (lf 1286173)) (node (lf 95509714816837451367415836) (lf 918834387595395126) (lf 95509714816837451367415836) (lf 95509714816837451367415836)) (node (lf 7852564517) (lf 13288128524) (lf 7852564517) (lf 7852564517)) (node (lf 3309867) (lf 8707854113463434182744) (lf 3309867) (lf 3309867))) (node (node (lf 125356406513826) (lf 837755296490553372) (lf 125356406513826) (lf 125356406513826)) (node (lf 129207314784459) (lf 119860458373196) (lf 129207314784459) (lf 129207314784459)) (node (lf 1957999) (lf 765702100633337892) (lf 1957999) (lf 1957999)) (lf 3260771))) (node (node (node (lf 110510650499205) (lf 13087752250) (lf 110510650499205) (lf 110510650499205)) (node (lf 64324987412501) (lf 918844280247222312) (lf 64324987412501) (lf 64324987412501)) (node (lf 64327672045589) (lf 972852292208394248) (lf 64327672045589) (lf 64327672045589)) (node (lf 8255135803) (lf 990885382684377130) (lf 8255135803) (lf 8255135803))) (node (node (lf 83417800140907063963435012) (lf 9664036880) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 66524279119897) (lf 119852807913516) (lf 66524279119897) (lf 66524279119897)) (node (lf 68725718556749) (lf 738671705165299724) (lf 68725718556749) (lf 68725718556749)) (node (lf 3227907) (lf 14496235580) (lf 3227907) (lf 3227907))) (node (node (lf 990879889489084564) (lf 900818886352863256) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 614467) (lf 9298077849736501100602) (lf 614467) (lf 614467)) (node (lf 66528037642341) (lf 134148204068876) (lf 66528037642341) (lf 66528037642341)) (lf 3408193)) (node (node (lf 57727112241161) (lf 8855274910680699322396) (lf 57727112241161) (lf 57727112241161)) (node (lf 7315628109) (lf 14362001492) (lf 7315628109) (lf 7315628109)) (node (lf 70926084186217) (lf 9002839860469435924516) (lf 70926084186217) (lf 70926084186217)) (lf 3539313)))) (node (node (node (node (lf 1138823) (lf 3539325) (lf 1138823) (lf 1138823)) (node (lf 59927477723179) (lf 117658213859356) (lf 59927477723179) (lf 59927477723179)) (node (lf 131405532684431) (lf 516108) (lf 131405532684431) (lf 131405532684431)) (node (lf 2007157) (lf 972867686445547556) (lf 2007157) (lf 2007157))) (node (node (lf 42333143965709) (lf 1335380) (lf 42333143965709) (lf 42333143965709)) (node (lf 134702591025301) (lf 983080) (lf 134702591025301) (lf 134702591025301)) (node (lf 9076798002144061472918) (lf 9002749773083725561864) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 114852675792889672121417788) (lf 7969822200036403380274) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 14429642887) (lf 9298059812248247402512) (lf 14429642887) (lf 14429642887)) (node (lf 138001260044443) (lf 7379562419573154644020) (lf 138001260044443) (lf 138001260044443)) (node (lf 1827031) (lf 972868784883023884) (lf 1827031) (lf 1827031)) (node (lf 3277077) (lf 120959567364166) (lf 3277077) (lf 3277077))) (node (node (lf 999887088542466190) (lf 1080973869248479256) (lf 999887088542466190) (lf 999887088542466190)) (node (lf 8486466154191170060422) (lf 119859653066816) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 16846250155) (lf 8117396136133673811988) (lf 16846250155) (lf 16846250155)) (lf 3260753))) (node (node (node (lf 10000343173) (lf 89620667007004) (lf 10000343173) (lf 10000343173)) (node (lf 1974417) (lf 819754091852234792) (lf 1974417) (lf 1974417)) (node (lf 1513252360850833424) (lf 12348809272) (lf 1513252360850833424) (lf 1513252360850833424)) (node (lf 1135041812513980596) (lf 8707691956389057855526) (lf 1135041812513980596) (lf 1135041812513980596))) (node (node (lf 1171591) (lf 702640708586242064) (lf 1171591) (lf 1171591)) (node (lf 101717107859607) (lf 900822184887795756) (lf 101717107859607) (lf 101717107859607)) (node (lf 14564376776) (lf 7969795155348894924808) (lf 14564376776) (lf 14564376776)) (node (lf 1007711) (lf 945857082320977976) (lf 1007711) (lf 1007711))) (node (node (lf 6107144219) (lf 85764859985944) (lf 6107144219) (lf 6107144219)) (node (lf 35738221977645) (lf 117659824472116) (lf 35738221977645) (lf 35738221977645)) (node (lf 1990891) (lf 909828284765110284) (lf 1990891) (lf 1990891)) (node (lf 3260709) (lf 129756868477016) (lf 3260709) (lf 3260709))) (node (node (lf 1351843) (lf 85764860084252) (lf 1351843) (lf 1351843)) (node (lf 118760746303624) (lf 13422755912) (lf 118760746303624) (lf 118760746303624)) (node (lf 132507057873101) (lf 972858890352525332) (lf 132507057873101) (lf 132507057873101)) (lf 3293529))) (node (node (node (lf 13356032135) (lf 1335340) (lf 13356032135) (lf 13356032135)) (node (lf 8929061900174174208146) (lf 900822184887795752) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 1089988771729391762) (lf 972892974609006674) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 66528306077753) (lf 1062940778773151782) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 14161191059) (lf 900799095143464976) (lf 14161191059) (lf 14161191059)) (node (lf 66524279136309) (lf 1080973869248479276) (lf 66524279136309) (lf 66524279136309)) (node (lf 138003407790235) (lf 120955406614536) (lf 138003407790235) (lf 138003407790235)) (node (lf 8658067521) (lf 945857083797553208) (lf 8658067521) (lf 8658067521))) (node (node (lf 51129237020685) (lf 100059182366744) (lf 51129237020685) (lf 51129237020685)) (node (lf 516151) (lf 131953610063926) (lf 516151) (lf 516151)) (node (lf 134156258156708) (lf 14764703756) (lf 134156258156708) (lf 134156258156708)) (node (lf 3227955) (lf 1099008059235991656) (lf 3227955) (lf 3227955))) (node (node (lf 1368103) (lf 10469343260) (lf 1368103) (lf 1368103)) (node (lf 8634058124478226456770) (lf 1080976068808933452) (lf 8634058124478226456770) (lf 8634058124478226456770)) (node (lf 16175194347) (lf 765702103586127908) (lf 16175194347) (lf 16175194347)) (lf 3228009))) (node (node (node (lf 109960357789828) (lf 107215269593152) (lf 109960357789828) (lf 109960357789828)) (node (lf 31339638464533) (lf 1135017065582231592) (lf 31339638464533) (lf 31339638464533)) (node (lf 103367511432038939215151174) (lf 1098953083653816328) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 16980598971) (lf 108863060230186) (lf 16980598971) (lf 16980598971))) (node (node (lf 83418980840616371656237060) (lf 98965710602256) (lf 83418980840616371656237060) (lf 83418980840616371656237060)) (node (lf 66524279021593) (lf 138546787287084) (lf 66524279021593) (lf 66524279021593)) (node (lf 12839492372788973043788) (lf 81367887151116) (lf 12839492372788973043788) (lf 12839492372788973043788)) (node (lf 3326211) (lf 16375513148) (lf 3326211) (lf 3326211))) (node (node (lf 120957017759892) (lf 864791188308672536) (lf 120957017759892) (lf 120957017759892)) (node (lf 1728707) (lf 119859250413626) (lf 1728707) (lf 1728707)) (node (lf 66527500509225) (lf 738671706776043540) (lf 66527500509225) (lf 66527500509225)) (lf 3522881)) (node (node (lf 57728185999369) (lf 864776895999770652) (lf 57728185999369) (lf 57728185999369)) (node (lf 12249124504285601153036) (lf 983124) (lf 12249124504285601153036) (lf 12249124504285601153036)) (node (lf 17248952557) (lf 972867685371576356) (lf 17248952557) (lf 17248952557)) (lf 3309941))))) (node (node (node (node (node (lf 155653) (lf 3449251) (lf 155653) (lf 155653)) (node (lf 1400875) (lf 900805693018800156) (lf 1400875) (lf 1400875)) (node (lf 129757137707210) (lf 14362280022) (lf 129757137707210) (lf 129757137707210)) (node (lf 7718199347) (lf 111061680865316) (lf 7718199347) (lf 7718199347))) (node (node (lf 1812045835) (lf 13691805772) (lf 1812045835) (lf 1812045835)) (node (lf 64325524299797) (lf 112158239719464) (lf 64325524299797) (lf 64325524299797)) (node (lf 119311441748119) (lf 8117233999950018412552) (lf 119311441748119) (lf 119311441748119)) (node (lf 16846119099) (lf 11409358890) (lf 16846119099) (lf 16846119099))) (node (node (lf 98966516703378) (lf 102264245534736) (lf 98966516703378) (lf 98966516703378)) (node (lf 12886417590) (lf 16107044908) (lf 12886417590) (lf 12886417590)) (node (lf 139103053652125) (lf 828752495148040204) (lf 139103053652125) (lf 139103053652125)) (node (lf 3326217) (lf 1098993765584617532) (lf 3326217) (lf 3326217))) (node (node (lf 221199) (lf 864793387331960856) (lf 221199) (lf 221199)) (node (lf 98531217821732469624815622) (lf 900825484228100160) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 7449976939) (lf 91269397528596) (lf 7449976939) (lf 7449976939)) (lf 3260743))) (node (node (node (lf 1335435) (lf 3506559) (lf 1335435) (lf 1335435)) (node (lf 59927477723149) (lf 9298239962830412316700) (lf 59927477723149) (lf 59927477723149)) (node (lf 5302231113) (lf 9932890132) (lf 5302231113) (lf 5302231113)) (node (lf 112434676557187077582389300) (lf 1062939679261524004) (lf 112434676557187077582389300) (lf 112434676557187077582389300))) (node (node (lf 81000834017446539126980612) (lf 14362632278) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 9002839869819446395028) (lf 900818886352863276) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 66526426882121) (lf 7969741112153366380552) (lf 66526426882121) (lf 66526426882121)) (node (lf 141304224719069) (lf 1098976173398392882) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 31337759285257) (lf 918813496874467344) (lf 31337759285257) (lf 31337759285257)) (node (lf 1126002723126591642) (lf 900818887158333492) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 942187) (lf 11408850956) (lf 942187) (lf 942187)) (node (lf 3473689) (lf 120959835799626) (lf 3473689) (lf 3473689))) (node (node (lf 2214797329) (lf 112158239719448) (lf 2214797329) (lf 2214797329)) (node (lf 4899528713) (lf 1135012667536113728) (lf 4899528713) (lf 4899528713)) (node (lf 68727060930637) (lf 81370840268820) (lf 68727060930637) (lf 68727060930637)) (lf 3227987))) (node (node (node (lf 2617319431) (lf 13087506460) (lf 2617319431) (lf 2617319431)) (node (lf 92487031319406406334308386) (lf 12080021544) (lf 92487031319406406334308386) (lf 92487031319406406334308386)) (node (lf 1728595) (lf 14093639762) (lf 1728595) (lf 1728595)) (node (lf 8121147447) (lf 1062940778772791334) (lf 8121147447) (lf 8121147447))) (node (node (lf 1140957193) (lf 9663873040) (lf 1140957193) (lf 1140957193)) (node (lf 135801968418967) (lf 1135009369000722476) (lf 135801968418967) (lf 135801968418967)) (node (lf 104575551798932480008470554) (lf 828737105206640648) (lf 104575551798932480008470554) (lf 104575551798932480008470554)) (node (lf 2105595) (lf 1098979471933276216) (lf 2105595) (lf 2105595))) (node (node (lf 14698127515) (lf 100059182333976) (lf 14698127515) (lf 14698127515)) (node (lf 68723839311901) (lf 7379562420672666271798) (lf 68723839311901) (lf 68723839311901)) (node (lf 8929278100447367282850) (lf 1098979471933243404) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3309863) (lf 15838576744) (lf 3309863) (lf 3309863))) (node (node (lf 29140078370853) (lf 900805692213231644) (lf 29140078370853) (lf 29140078370853)) (node (lf 99740291233317385855918146) (lf 927853681478058060) (lf 99740291233317385855918146) (lf 99740291233317385855918146)) (node (lf 139104127590605) (lf 91270471270436) (lf 139104127590605) (lf 139104127590605)) (lf 3539291))) (node (node (node (lf 40134926016521) (lf 107214598209590) (lf 40134926016521) (lf 40134926016521)) (node (lf 31339638579221) (lf 900825483422728232) (lf 31339638579221) (lf 31339638579221)) (node (lf 48933972369429) (lf 666607512983797768) (lf 48933972369429) (lf 48933972369429)) (node (lf 113643749955258445950812216) (lf 828755793951522858) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 14161436819) (lf 810727101253910544) (lf 14161436819) (lf 14161436819)) (node (lf 66524279136297) (lf 963882476215304236) (lf 66524279136297) (lf 66524279136297)) (node (lf 9224371956382669815962) (lf 909801898499457032) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 17249050817) (lf 9003002001051137835064) (lf 17249050817) (lf 17249050817))) (node (node (lf 85837127663781805736280084) (lf 5637505048) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 11806492703664705601568) (lf 105565599039546) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 6912794663) (lf 972888576092618764) (lf 6912794663) (lf 6912794663)) (lf 3506487)) (node (node (lf 15503646887) (lf 7379508363183486566428) (lf 15503646887) (lf 15503646887)) (node (lf 1679437) (lf 113257751412814) (lf 1679437) (lf 1679437)) (node (lf 1958123) (lf 9002812838871671652388) (lf 1958123) (lf 1958123)) (lf 3260781)))) (node (node (node (node (lf 548875) (lf 3187075) (lf 548875) (lf 548875)) (node (lf 12550758539) (lf 9298059818845317169180) (lf 12550758539) (lf 12550758539)) (node (lf 5302214727) (lf 138553095848026) (lf 5302214727) (lf 5302214727)) (node (lf 16443662515) (lf 11006705700) (lf 16443662515) (lf 16443662515))) (node (node (lf 11476787339) (lf 981897981551394894) (lf 11476787339) (lf 11476787339)) (node (lf 101716973740181) (lf 113257751363624) (lf 101716973740181) (lf 101716973740181)) (node (lf 135804116164807) (lf 6789140484234552836104) (lf 135804116164807) (lf 135804116164807)) (node (lf 68727329366109) (lf 972870984980430890) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 1237015) (lf 9298023783451228373008) (lf 1237015) (lf 1237015)) (node (lf 33539064487963) (lf 1135039055815114796) (lf 33539064487963) (lf 33539064487963)) (node (lf 1135028616763637916) (lf 990882084149297164) (lf 1135028616763637916) (lf 1135028616763637916)) (node (lf 3260685) (lf 1098997064119550012) (lf 3260685) (lf 3260685))) (node (node (lf 1319067) (lf 918839882200645656) (lf 1319067) (lf 1319067)) (node (lf 127008023060679) (lf 918839885153534016) (lf 127008023060679) (lf 127008023060679)) (node (lf 7181262891) (lf 7969759133148945661972) (lf 7181262891) (lf 7181262891)) (lf 3195211))) (node (node (node (lf 1089541) (lf 13087408144) (lf 1089541) (lf 1089541)) (node (lf 1958059) (lf 109955994976296) (lf 1958059) (lf 1958059)) (node (lf 5302198289) (lf 11006631972) (lf 5302198289) (lf 5302198289)) (node (lf 112434676557187076642734132) (lf 93469628776486) (lf 112434676557187076642734132) (lf 112434676557187076642734132))) (node (node (lf 5301739535) (lf 14631329882) (lf 5301739535) (lf 5301739535)) (node (lf 31339772796967) (lf 1080962874132037676) (lf 31339772796967) (lf 31339772796967)) (node (lf 48933972287513) (lf 9002758780282980319240) (lf 48933972287513) (lf 48933972287513)) (node (lf 1153060609606975708) (lf 129754318340146) (lf 1153060609606975708) (lf 1153060609606975708))) (node (node (lf 84626873552489231146975240) (lf 79172890951696) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (node (lf 68723839311931) (lf 112162266251316) (lf 68723839311931) (lf 68723839311931)) (node (lf 1990885) (lf 1098971775351734284) (lf 1990885) (lf 1990885)) (node (lf 3359007) (lf 118761349382226) (lf 3359007) (lf 3359007))) (node (node (lf 12953329821) (lf 8053751832) (lf 12953329821) (lf 12953329821)) (node (lf 7047028745) (lf 9298077857433082495048) (lf 7047028745) (lf 7047028745)) (node (lf 110016824881924623630630988) (lf 115458653700116) (lf 110016824881924623630630988) (lf 110016824881924623630630988)) (lf 3490133))) (node (node (node (lf 10134560903) (lf 1335336) (lf 10134560903) (lf 10134560903)) (node (lf 100617462112403) (lf 864791188308672552) (lf 100617462112403) (lf 100617462112403)) (node (lf 102158438020455122562727954) (lf 852031) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 16577781975) (lf 118758396592166) (lf 16577781975) (lf 16577781975))) (node (node (lf 87970662170760) (lf 7379400270195359711248) (lf 87970662170760) (lf 87970662170760)) (node (lf 1107986675685277846) (lf 12885426220) (lf 1107986675685277846) (lf 1107986675685277846)) (node (lf 138003542139091) (lf 990866690986704904) (lf 138003542139091) (lf 138003542139091)) (node (lf 2056431) (lf 118759604551736) (lf 2056431) (lf 2056431))) (node (node (lf 14698111115) (lf 112155286634520) (lf 14698111115) (lf 14698111115)) (node (lf 68723570745373) (lf 109963377180726) (lf 68723570745373) (lf 68723570745373)) (node (lf 7047258149) (lf 6979813388) (lf 7047258149) (lf 7047258149)) (node (lf 3162411) (lf 9002956974950468698186) (lf 3162411) (lf 3162411))) (node (node (lf 88255274414894044026257412) (lf 85769960357916) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 120410416455883) (lf 112158239785036) (lf 120410416455883) (lf 120410416455883)) (node (lf 1135039063399416012) (lf 8707610890496253411364) (lf 1135039063399416012) (lf 1135039063399416012)) (lf 3514795))) (node (node (node (lf 79791760605869320014209030) (lf 927848738104918074) (lf 79791760605869320014209030) (lf 79791760605869320014209030)) (node (lf 64325524299827) (lf 12885426216) (lf 64325524299827) (lf 64325524299827)) (node (lf 64327672078421) (lf 828737101985054728) (lf 64327672078421) (lf 64327672078421)) (node (lf 2056315) (lf 8707691958588081111082) (lf 2056315) (lf 2056315))) (node (node (lf 46731190542357) (lf 918813493921415184) (lf 46731190542357) (lf 46731190542357)) (node (lf 66524816023605) (lf 1135019264605519916) (lf 66524816023605) (lf 66524816023605)) (node (lf 51133398294557) (lf 990866691792273416) (lf 51133398294557) (lf 51133398294557)) (node (lf 3187075) (lf 13288128572) (lf 3187075) (lf 3187075))) (node (node (lf 121506572230805) (lf 138546786959384) (lf 121506572230805) (lf 121506572230805)) (node (lf 17248559265) (lf 109963645616186) (lf 17248559265) (lf 17248559265)) (node (lf 16577781927) (lf 1098997064119549964) (lf 16577781927) (lf 16577781927)) (lf 3277117)) (node (node (lf 57727112241189) (lf 7379535384781250838556) (lf 57727112241189) (lf 57727112241189)) (node (lf 59929625469003) (lf 13825409102) (lf 59929625469003) (lf 59929625469003)) (node (lf 1974385) (lf 8117396144929766834212) (lf 1974385) (lf 1974385)) (lf 3441009)))) (node (node (node (node (lf 1204357) (lf 3416479) (lf 1204357) (lf 1204357)) (node (lf 24741897609229) (lf 113260167282716) (lf 24741897609229) (lf 24741897609229)) (node (lf 131405532717255) (lf 1135039055815180400) (lf 131405532717255) (lf 131405532717255)) (node (lf 16846315699) (lf 7969903257133114802212) (lf 16846315699) (lf 16846315699))) (node (node (lf 13624500363) (lf 117653516222499) (lf 13624500363) (lf 13624500363)) (node (lf 134702322573461) (lf 14362001448) (lf 134702322573461) (lf 134702322573461)) (node (lf 9076798002144061571270) (lf 8117306057544056471560) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 114852675792889672658419804) (lf 9003074050948594499626) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 12282159251) (lf 109960827043856) (lf 12282159251) (lf 12282159251)) (node (lf 102816351084699) (lf 7084387492795500675124) (lf 102816351084699) (lf 102816351084699)) (node (lf 778327) (lf 828753594659684364) (lf 778327) (lf 778327)) (node (lf 3490065) (lf 134148204068924) (lf 3490065) (lf 3490065))) (node (node (lf 1269903) (lf 918844280247222296) (lf 1269903) (lf 1269903)) (node (lf 8486466157489772093634) (lf 105561170018368) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 15906726059) (lf 7969795161945964691476) (lf 15906726059) (lf 15906726059)) (lf 3178833))) (node (node (node (lf 1409392645) (lf 1335320) (lf 1409392645) (lf 1409392645)) (node (lf 130853293572238) (lf 131948911886376) (lf 130853293572238) (lf 130853293572238)) (node (lf 7583932433) (lf 972875382422962226) (lf 7583932433) (lf 7583932433)) (node (lf 1135041812513980596) (lf 7969822193439333613606) (lf 1135041812513980596) (lf 1135041812513980596))) (node (node (lf 13892722831) (lf 1597560) (lf 13892722831) (lf 13892722831)) (node (lf 101717107957927) (lf 1080963973643681836) (lf 101717107957927) (lf 101717107957927)) (node (lf 14564376776) (lf 7969759126551875895304) (lf 14564376776) (lf 14564376776)) (node (lf 1056887) (lf 12348522552) (lf 1056887) (lf 1056887))) (node (node (lf 84628054252200188107194376) (lf 9664659472) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 33539064438813) (lf 12080283700) (lf 33539064438813) (lf 33539064438813)) (node (lf 1990887) (lf 101159096745996) (lf 1990887) (lf 1990887)) (node (lf 3178789) (lf 134154512400466) (lf 3178789) (lf 3178789))) (node (node (lf 319523) (lf 983064) (lf 319523) (lf 319523)) (node (lf 118760746303624) (lf 119860189937736) (lf 118760746303624) (lf 118760746303624)) (node (lf 110016824868412175078228012) (lf 129752305074196) (lf 110016824868412175078228012) (lf 110016824868412175078228012)) (lf 3539287))) (node (node (node (lf 13355835527) (lf 112161125400620) (lf 13355835527) (lf 13355835527)) (node (lf 6863008549520194945170) (lf 100063611633704) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 133605092909203) (lf 16375513183) (lf 133605092909203) (lf 133605092909203)) (node (lf 66528440393833) (lf 134151559610406) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 10134659219) (lf 79167790317584) (lf 10134659219) (lf 10134659219)) (node (lf 35737953558581) (lf 918844280247222316) (lf 35737953558581) (lf 35737953558581)) (node (lf 138003407855819) (lf 111059801817096) (lf 138003407855819) (lf 138003407855819)) (node (lf 1153058960071049438) (lf 134152767569976) (lf 1153058960071049438) (lf 1153058960071049438))) (node (node (lf 15944730714125) (lf 8053391384) (lf 15944730714125) (lf 15944730714125)) (node (lf 95509714830349899516968988) (lf 113261912113206) (lf 95509714830349899516968988) (lf 95509714830349899516968988)) (node (lf 16443613413) (lf 13556596748) (lf 16443613413) (lf 16443613413)) (node (lf 3457325) (lf 9003002018643323879512) (lf 3457325) (lf 3457325))) (node (node (lf 125355399856260) (lf 900805692213264412) (lf 125355399856260) (lf 125355399856260)) (node (lf 120410282221707) (lf 131955086458956) (lf 120410282221707) (lf 120410282221707)) (node (lf 7584211051) (lf 93469494558756) (lf 7584211051) (lf 7584211051)) (lf 3342691))) (node (node (node (lf 79174032212100) (lf 1135014320964337722) (lf 79174032212100) (lf 79174032212100)) (node (lf 33538930286629) (lf 109956800512040) (lf 33538930286629) (lf 33538930286629)) (node (lf 12544200349672429731860) (lf 990866690986311688) (lf 12544200349672429731860) (lf 12544200349672429731860)) (node (lf 16980599027) (lf 93465468174378) (lf 16980599027) (lf 16980599027))) (node (node (lf 83418980840616371656237074) (lf 79172890624016) (lf 83418980840616371656237074) (lf 83418980840616371656237074)) (node (lf 35737953443865) (lf 688172) (lf 35737953443865) (lf 35737953443865)) (node (lf 51132995575837) (lf 765693303332175884) (lf 51132995575837) (lf 51132995575837)) (node (lf 3260675) (lf 14764703804) (lf 3260675) (lf 3260675))) (node (node (lf 990879889489084564) (lf 918833285130780696) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 680003) (lf 113262180548666) (lf 680003) (lf 680003)) (node (lf 66528037642313) (lf 1099008059235991564) (lf 66528037642313) (lf 66528037642313)) (lf 3440961)) (node (node (lf 31338833158153) (lf 837755300651417628) (lf 31338833158153) (lf 31338833158153)) (node (lf 6241755149) (lf 1080981565829988436) (lf 6241755149) (lf 6241755149)) (node (lf 7584194665) (lf 11006345252) (lf 7584194665) (lf 7584194665)) (lf 3178869)))) (node (node (node (node (lf 1204359) (lf 3359103) (lf 1204359) (lf 1204359)) (node (lf 59926403964941) (lf 119857237147676) (lf 59926403964941) (lf 59926403964941)) (node (lf 1071978770998051014) (lf 778252) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 68727597867093) (lf 8707836070477622345764) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 42334217707533) (lf 688195) (lf 42334217707533) (lf 42334217707533)) (node (lf 134702322458773) (lf 16912449576) (lf 134702322458773) (lf 134702322458773)) (node (lf 9076798001593970114710) (lf 6272640657369000624136) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 139105067245805) (lf 9002839868166017318962) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 14429905047) (lf 7600977371862391160848) (lf 14429905047) (lf 14429905047)) (node (lf 102816283967642) (lf 864790090139303988) (lf 102816283967642) (lf 102816283967642)) (node (lf 1827023) (lf 91266444738572) (lf 1827023) (lf 1827023)) (node (lf 3293461) (lf 13288407110) (lf 3293461) (lf 3293461))) (node (node (lf 1318945) (lf 109959216431128) (lf 1318945) (lf 1318945)) (node (lf 8486466157489704943750) (lf 131954281152576) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 15772246187) (lf 9002839851673342902292) (lf 15772246187) (lf 15772246187)) (lf 3293521))) (node (node (node (lf 11074084997) (lf 837759151358033948) (lf 11074084997) (lf 11074084997)) (node (lf 16174817425) (lf 864790088797028392) (lf 16174817425) (lf 16174817425)) (node (lf 12396716463577138528272) (lf 778300) (lf 12396716463577138528272) (lf 12396716463577138528272)) (node (lf 138554908639412) (lf 11140562982) (lf 138554908639412) (lf 138554908639412))) (node (node (lf 13892706439) (lf 79167521751056) (lf 13892706439) (lf 13892706439)) (node (lf 135802102669479) (lf 918836583665713196) (lf 135802102669479) (lf 135802102669479)) (node (lf 14564376776) (lf 828737102253850632) (lf 14564376776) (lf 14564376776)) (node (lf 974959) (lf 972878680487854136) (lf 974959) (lf 974959))) (node (node (lf 6107389979) (lf 900805692213133336) (lf 6107389979) (lf 6107389979)) (node (lf 35738221977629) (lf 119858847760436) (lf 35738221977629) (lf 35738221977629)) (node (lf 1925315) (lf 972878680487821324) (lf 1925315) (lf 1925315)) (node (lf 3309861) (lf 134154915053656) (lf 3309861) (lf 3309861))) (node (node (lf 1368227) (lf 810733698323644444) (lf 1368227) (lf 1368227)) (node (lf 14497161352) (lf 138551887888456) (lf 14497161352) (lf 14497161352)) (node (lf 139104127639757) (lf 9002983966861419020308) (lf 139104127639757) (lf 139104127639757)) (lf 3359067))) (node (node (node (lf 7305658333200028598407) (lf 1597484) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 8929061901273685835922) (lf 102260219002920) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 1089990970752647314) (lf 115455701016658) (lf 1089990970752647314) (lf 1089990970752647314)) (node (lf 66528305946681) (lf 1098969576328986662) (lf 66528305946681) (lf 66528305946681))) (node (node (lf 12013723795) (lf 918813493921382416) (lf 12013723795) (lf 12013723795)) (node (lf 35737953558569) (lf 109959216431148) (lf 35737953558569) (lf 35737953558569)) (node (lf 9224371956933029675210) (lf 9127657480) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 8658034801) (lf 972878681561825336) (lf 8658034801) (lf 8658034801))) (node (node (lf 51131384569877) (lf 102258474057752) (lf 51131384569877) (lf 51131384569877)) (node (lf 1581121) (lf 12214796342) (lf 1581121) (lf 1581121)) (node (lf 1892455) (lf 851980) (lf 1892455) (lf 1892455)) (lf 3309875)) (node (node (lf 10847144904496058220550) (lf 1080949679992438812) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 8043708269824413548682) (lf 9298239989218691383372) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 16175194343) (lf 6789203550022498926628) (lf 16175194343) (lf 16175194343)) (lf 3309929))) (node (node (node (lf 109960827576454) (lf 13423108168) (lf 109960827576454) (lf 109960827576454)) (node (lf 64325255864357) (lf 927853678659469352) (lf 64325255864357) (lf 64325255864357)) (node (lf 103367511432038939215151126) (lf 6051198663690790535176) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 16846315739) (lf 111062083518506) (lf 16846315739) (lf 16846315739))) (node (node (lf 99516339626131) (lf 7379517363785671557136) (lf 99516339626131) (lf 99516339626131)) (node (lf 106115288719541) (lf 14362001452) (lf 106115288719541) (lf 106115288719541)) (node (lf 12839352759550854397980) (lf 9932275724) (lf 12839352759550854397980) (lf 12839352759550854397980)) (node (lf 3350935) (lf 972886377069330492) (lf 3350935) (lf 3350935))) (node (node (lf 270363) (lf 918834384642424856) (lf 270363) (lf 270363)) (node (lf 1630279) (lf 131953878499386) (lf 1630279) (lf 1630279)) (node (lf 108807751488355205487820872) (lf 90169885884436) (lf 108807751488355205487820872) (lf 108807751488355205487820872)) (lf 3547567)) (node (node (lf 10920724715757726105608) (lf 105563585773596) (lf 10920724715757726105608) (lf 10920724715757726105608)) (node (lf 130306960629963) (lf 16912449620) (lf 130306960629963) (lf 130306960629963)) (node (lf 140753663541484) (lf 990882084149493796) (lf 140753663541484) (lf 140753663541484)) (lf 3252619))))) (node (node (node (node (node (lf 90119) (lf 3473785) (lf 90119) (lf 90119)) (node (lf 32438613270539) (lf 109961632350236) (lf 32438613270539) (lf 32438613270539)) (node (lf 129757137707210) (lf 138552827412566) (lf 129757137707210) (lf 129757137707210)) (node (lf 16577896691) (lf 115459727441956) (lf 16577896691) (lf 16577896691))) (node (node (lf 2885787659) (lf 1080976071694614604) (lf 2885787659) (lf 2885787659)) (node (lf 64324987297813) (lf 1135019264605519912) (lf 64324987297813) (lf 64324987297813)) (node (lf 135804250415303) (lf 666607518621007880) (lf 135804250415303) (lf 135804250415303)) (node (lf 9298289549712696230074) (lf 129753781469226) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 98966046916740) (lf 9297996761853464100880) (lf 98966046916740) (lf 98966046916740)) (node (lf 12886417588) (lf 983084) (lf 12886417588) (lf 12886417588)) (node (lf 138553297944780) (lf 90163980304396) (lf 138553297944780) (lf 138553297944780)) (node (lf 3178765) (lf 990910671452045372) (lf 3178765) (lf 3178765))) (node (node (lf 188431) (lf 900822184887795736) (lf 188431) (lf 188431)) (node (lf 118211393167559) (lf 109964048269376) (lf 118211393167559) (lf 118211393167559)) (node (lf 8255283307) (lf 747678908983590932) (lf 8255283307) (lf 8255283307)) (lf 3293511))) (node (node (node (lf 1597579) (lf 3539327) (lf 1597579) (lf 1597579)) (node (lf 11068532865973856010252) (lf 1134992876326813724) (lf 11068532865973856010252) (lf 11068532865973856010252)) (node (lf 7583948877) (lf 972858889748545556) (lf 7583948877) (lf 7583948877)) (node (lf 112434676557187077582258228) (lf 1098968476817358884) (lf 112434676557187077582258228) (lf 112434676557187077582258228))) (node (node (lf 81000834017453136398098442) (lf 14362894422) (lf 81000834017453136398098442) (lf 81000834017453136398098442)) (node (lf 1098977826827436180) (lf 918833285130780716) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 48934106505241) (lf 8117315064743311228936) (lf 48934106505241) (lf 48934106505241)) (node (lf 141304224653533) (lf 111062620389426) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 48929945329673) (lf 9298077826646756917264) (lf 48929945329673) (lf 48929945329673)) (node (lf 35738222026805) (lf 109963242962996) (lf 35738222026805) (lf 35738222026805)) (node (lf 106994141370981130044981282) (lf 972870983906312204) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3490073) (lf 13556842570) (lf 3490073) (lf 3490073))) (node (node (lf 4362346521) (lf 13825064984) (lf 4362346521) (lf 4362346521)) (node (lf 57729259986953) (lf 7600977402648716738632) (lf 57729259986953) (lf 57729259986953)) (node (lf 68727060930605) (lf 1098959680723976212) (lf 68727060930605) (lf 68727060930605)) (lf 3277139))) (node (node (node (lf 4764803079) (lf 1135014318951071772) (lf 4764803079) (lf 4764803079)) (node (lf 92487031301390908245950482) (lf 1080962874132037672) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 50033618231379) (lf 14496292952) (lf 50033618231379) (lf 50033618231379)) (node (lf 7986667575) (lf 1098969576328626214) (lf 7986667575) (lf 7986667575))) (node (node (lf 10035172900632860393480) (lf 1134986279256260624) (lf 10035172900632860393480) (lf 10035172900632860393480)) (node (lf 135801968320663) (lf 900825483422728236) (lf 135801968320663) (lf 135801968320663)) (node (lf 104576584825608357357961242) (lf 8707691939896383438856) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 2105591) (lf 108863999754296) (lf 2105591) (lf 2105591))) (node (node (lf 12550627475) (lf 102258474024984) (lf 12550627475) (lf 12550627475)) (node (lf 33538661785629) (lf 7527136373262611120182) (lf 33538661785629) (lf 33538661785629)) (node (lf 1876069) (lf 491532) (lf 1876069) (lf 1876069)) (node (lf 3326247) (lf 16375513192) (lf 3326247) (lf 3326247))) (node (node (lf 88253503491431971867082756) (lf 918820090991149084) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 99739700883462732043010058) (lf 963882476215369804) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 9298240007368016167116) (lf 7969741127546529169444) (lf 9298240007368016167116) (lf 9298240007368016167116)) (lf 3244381))) (node (node (node (lf 40134926082057) (lf 13087719478) (lf 40134926082057) (lf 40134926082057)) (node (lf 64325255864371) (lf 918839882200645672) (lf 64325255864371) (lf 64325255864371)) (node (lf 64327672045651) (lf 738665108095467528) (lf 64327672045651) (lf 64327672045651)) (node (lf 113643491687329514818043960) (lf 101166478721066) (lf 113643491687329514818043960) (lf 113643491687329514818043960))) (node (node (lf 7748434236364146507923) (lf 837748699420786704) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 66524279136281) (lf 13690830892) (lf 66524279136281) (lf 66524279136281)) (node (lf 1810525) (lf 8117540244724680163336) (lf 1810525) (lf 1810525)) (node (lf 17248952513) (lf 1062950674377801784) (lf 17248952513) (lf 17248952513))) (node (node (lf 85837127663781805736280076) (lf 360472) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 11806492703664705568800) (lf 8855301948771138011194) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 16040911047) (lf 990910671452045324) (lf 16040911047) (lf 16040911047)) (lf 3522871)) (node (node (lf 1035927981061849222) (lf 810733700471226396) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 6241755211) (lf 117661569302606) (lf 6241755211) (lf 6241755211)) (node (lf 16040911055) (lf 828752495416639524) (lf 16040911055) (lf 16040911055)) (lf 3309933)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3219847) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 15772115115) (lf 918820091528314908) (lf 15772115115) (lf 15772115115)) (node (lf 7449731147) (lf 16107110512) (lf 7449731147) (lf 7449731147)) (node (lf 16577880275) (lf 129753378816036) (lf 16577880275) (lf 16577880275))) (node (node (lf 13624270987) (lf 13825761358) (lf 13624270987) (lf 13624270987)) (node (lf 134702591025331) (lf 688168) (lf 134702591025331) (lf 134702591025331)) (node (lf 118211661586583) (lf 738665109706276872) (lf 118211661586583) (lf 118211661586583)) (node (lf 68727329366077) (lf 8707836073776157229098) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 3691192343) (lf 7527172381168909221904) (lf 3691192343) (lf 3691192343)) (node (lf 67624059232307) (lf 138546787581996) (lf 67624059232307) (lf 67624059232307)) (node (lf 138553297830044) (lf 90166933094412) (lf 138553297830044) (lf 138553297830044)) (node (lf 3293453) (lf 120953259130940) (lf 3293453) (lf 3293453))) (node (node (lf 1319063) (lf 12885426200) (lf 1319063) (lf 1319063)) (node (lf 118210990497927) (lf 9298077853035035983936) (lf 118210990497927) (lf 118210990497927)) (node (lf 16040960235) (lf 6789203541226405904404) (lf 16040960235) (lf 16040960235)) (lf 3244363))) (node (node (node (lf 872488965) (lf 13086556184) (lf 872488965) (lf 872488965)) (node (lf 1368207) (lf 112155286667304) (lf 1368207) (lf 1368207)) (node (lf 7583948817) (lf 11140849702) (lf 7583948817) (lf 7583948817)) (node (lf 139104664576181) (lf 97867675353126) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 9731956875) (lf 1135026965952036954) (lf 9731956875) (lf 9731956875)) (node (lf 65424633258023) (lf 1135006070465789996) (lf 65424633258023) (lf 65424633258023)) (node (lf 66526426865689) (lf 6789167505832317108232) (lf 66526426865689) (lf 66526426865689)) (node (lf 1153060609606910172) (lf 134152364916786) (lf 1153060609606910172) (lf 1153060609606910172))) (node (node (lf 84628054252200188107210772) (lf 117657408552976) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 33539064504365) (lf 9298077846437966217268) (lf 33539064504365) (lf 33539064504365)) (node (lf 1876163) (lf 97860561813516) (lf 1876163) (lf 1876163)) (node (lf 3408159) (lf 120960372670546) (lf 3408159) (lf 3408159))) (node (node (lf 12953329809) (lf 14362001432) (lf 12953329809) (lf 12953329809)) (node (lf 57730333745161) (lf 113263120072776) (lf 57730333745161) (lf 57730333745161)) (node (lf 110016824881924623630630956) (lf 118757188632596) (lf 110016824881924623630630956) (lf 110016824881924623630630956)) (lf 3359063))) (node (node (node (lf 11208302727) (lf 13087211560) (lf 11208302727) (lf 11208302727)) (node (lf 133602945179827) (lf 900819985864507432) (lf 133602945179827) (lf 133602945179827)) (node (lf 102158438020456222074355730) (lf 852063) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 16577781943) (lf 120957419880486) (lf 16577781943) (lf 16577781943))) (node (node (lf 3422724115) (lf 702640712344371216) (lf 3422724115) (lf 3422724115)) (node (lf 1107986675685179542) (lf 1080969471201902636) (lf 1107986675685179542) (lf 1107986675685179542)) (node (lf 121510733439131) (lf 74773770502152) (lf 121510733439131) (lf 121510733439131)) (node (lf 2056415) (lf 120958627840056) (lf 2056415) (lf 2056415))) (node (node (lf 14698373275) (lf 113254932480024) (lf 14698373275) (lf 14698373275)) (node (lf 95507501207548606221221916) (lf 900819989085880374) (lf 95507501207548606221221916) (lf 95507501207548606221221916)) (node (lf 7852630117) (lf 129749620326412) (lf 7852630117) (lf 7852630117)) (node (lf 3244331) (lf 8117540285406610391122) (lf 3244331) (lf 3244331))) (node (node (lf 125906229436549) (lf 1134992876326158364) (lf 125906229436549) (lf 125906229436549)) (node (lf 129206509478091) (lf 1135019264605585484) (lf 129206509478091) (lf 129206509478091)) (node (lf 1135037413930598604) (lf 9002758795676143108132) (lf 1135037413930598604) (lf 1135037413930598604)) (lf 3162467))) (node (node (node (lf 79791760605869320014209028) (lf 981891933633462330) (lf 79791760605869320014209028) (lf 79791760605869320014209028)) (node (lf 29140480991253) (lf 105561169854504) (lf 29140480991253) (lf 29140480991253)) (node (lf 51133264076821) (lf 74770817318920) (lf 51133264076821) (lf 51133264076821)) (node (lf 8389615707) (lf 11408998442) (lf 8389615707) (lf 8389615707))) (node (node (lf 46732801155093) (lf 79170474704912) (lf 46732801155093) (lf 46732801155093)) (node (lf 31339638497305) (lf 13825065004) (lf 31339638497305) (lf 31339638497305)) (node (lf 51133398229021) (lf 1062924286098735112) (lf 51133398229021) (lf 51133398229021)) (node (lf 3195139) (lf 13556596796) (lf 3195139) (lf 3195139))) (node (node (lf 121506840682645) (lf 819754091852234776) (lf 121506840682645) (lf 121506840682645)) (node (lf 140750441873568) (lf 9298059835337991585850) (lf 140750441873568) (lf 140750441873568)) (node (lf 15503777959) (lf 1062970465587003404) (lf 15503777959) (lf 15503777959)) (lf 3350935)) (node (node (lf 31338833174537) (lf 7527109337371195686940) (lf 31338833174537) (lf 31338833174537)) (node (lf 51132458688525) (lf 138552290541646) (lf 51132458688525) (lf 51132458688525)) (node (lf 7584211053) (lf 828752498369429540) (lf 7584211053) (lf 7584211053)) (lf 3457393)))) (node (node (node (node (lf 1335429) (lf 3441021) (lf 1335429) (lf 1335429)) (node (lf 59926403964965) (lf 10469670940) (lf 59926403964965) (lf 59926403964965)) (node (lf 113813078204559) (lf 9127583752) (lf 113813078204559) (lf 113813078204559)) (node (lf 16309182643) (lf 7969939285930133831716) (lf 16309182643) (lf 16309182643))) (node (node (lf 909820593553129611) (lf 117653516222531) (lf 909820593553129611) (lf 909820593553129611)) (node (lf 101716973625493) (lf 14630469672) (lf 101716973625493) (lf 101716973625493)) (node (lf 8191327264458147414166) (lf 738665112659066888) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 114852675792889672658419772) (lf 828760191998033970) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 14429642899) (lf 8855337954478412857360) (lf 14429642899) (lf 14429642899)) (node (lf 138001260109995) (lf 102266661453876) (lf 138001260109995) (lf 138001260109995)) (node (lf 778319) (lf 91263491948556) (lf 778319) (lf 778319)) (node (lf 3178773) (lf 1099008059235991612) (lf 3178773) (lf 3178773))) (node (node (lf 1826971) (lf 109956800512024) (lf 1826971) (lf 1826971)) (node (lf 7896134315035445444742) (lf 1135012667535818816) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 16040943819) (lf 828743699323617300) (lf 16040943819) (lf 16040943819)) (lf 3211601))) (node (node (node (lf 2483134469) (lf 1597464) (lf 2483134469) (lf 2483134469)) (node (lf 1581201) (lf 8053424168) (lf 1581201) (lf 1581201)) (node (lf 7583899665) (lf 97863514972210) (lf 7583899665) (lf 7583899665)) (node (lf 138554908754100) (lf 8117396146029278461990) (lf 138554908754100) (lf 138554908754100))) (node (node (lf 1171595) (lf 16912769148) (lf 1171595) (lf 1171595)) (node (lf 101717107957911) (lf 100063611633708) (lf 101717107957911) (lf 101717107957911)) (node (lf 14564376776) (lf 765686710423339016) (lf 14564376776) (lf 14564376776)) (node (lf 1056863) (lf 891813885987225656) (lf 1056863) (lf 1056863))) (node (node (lf 1269787) (lf 138548129792016) (lf 1269787) (lf 1269787)) (node (lf 68723570860077) (lf 1080962874132299828) (lf 68723570860077) (lf 68723570860077)) (node (lf 1892547) (lf 12348489740) (lf 1892547) (lf 1892547)) (node (lf 3195173) (lf 120960775323736) (lf 3195173) (lf 3195173))) (node (node (lf 352291) (lf 16912449560) (lf 352291) (lf 352291)) (node (lf 13490503816) (lf 8855419050058031251528) (lf 13490503816) (lf 13490503816)) (node (lf 110016824881924623227781164) (lf 134150351650836) (lf 110016824881924623227781164) (lf 110016824881924623227781164)) (lf 3227993))) (node (node (node (lf 11208417415) (lf 112163272884268) (lf 11208417415) (lf 11208417415)) (node (lf 8929061901273753084066) (lf 1135007169977434152) (lf 8929061901273753084066) (lf 8929061901273753084066)) (node (lf 1089990970954113218) (lf 972888576562495562) (lf 1089990970954113218) (lf 1089990970954113218)) (node (lf 70926621122665) (lf 972868785957175334) (lf 70926621122665) (lf 70926621122665))) (node (node (lf 10403094675) (lf 837748699420753936) (lf 10403094675) (lf 10403094675)) (node (lf 31339772813353) (lf 109956800512044) (lf 31339772813353) (lf 31339772813353)) (node (lf 120410684874907) (lf 115457848393736) (lf 120410684874907) (lf 120410684874907)) (node (lf 2105473) (lf 891813888269008952) (lf 2105473) (lf 2105473))) (node (node (lf 33537319477261) (lf 138546786926616) (lf 33537319477261) (lf 33537319477261)) (node (lf 532543) (lf 12214501430) (lf 532543) (lf 532543)) (node (lf 15906676901) (lf 14093533196) (lf 15906676901) (lf 15906676901)) (node (lf 3162419) (lf 1062968266563846232) (lf 3162419) (lf 3162419))) (node (node (lf 1026919682161262724) (lf 918820090991181852) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 129207314800843) (lf 13691191372) (lf 129207314800843) (lf 129207314800843)) (node (lf 7584211047) (lf 7969759141945038684196) (lf 7584211047) (lf 7584211047)) (lf 3178857))) (node (node (node (lf 900799099506311300) (lf 12886237248) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 33538930286613) (lf 13422362664) (lf 33538930286613) (lf 33538930286613)) (node (lf 1761367) (lf 74773770108936) (lf 1761367) (lf 1761367)) (node (lf 16980599019) (lf 1062942977796046890) (lf 16980599019) (lf 16980599019))) (node (node (lf 83418980840614172431630340) (lf 7527082309176361648144) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 66524816023593) (lf 131948912214060) (lf 66524816023593) (lf 66524816023593)) (node (lf 68725718556701) (lf 801722100888010764) (lf 68725718556701) (lf 68725718556701)) (node (lf 3285391) (lf 852028) (lf 3285391) (lf 3285391))) (node (node (lf 120957017759898) (lf 12080021528) (lf 120957017759898) (lf 120957017759898)) (node (lf 1630403) (lf 12482936890) (lf 1630403) (lf 1630403)) (node (lf 66528037642281) (lf 6567779561946705330196) (lf 66528037642281) (lf 66528037642281)) (lf 3473729)) (node (node (lf 57728185999397) (lf 7379562406379015110684) (lf 57728185999397) (lf 57728185999397)) (node (lf 7315496973) (lf 14630469716) (lf 7315496973) (lf 7315496973)) (node (lf 13577380161132323242088) (lf 891802890870947876) (lf 13577380161132323242088) (lf 13577380161132323242088)) (lf 3228021)))) (node (node (node (node (lf 1335431) (lf 3383707) (lf 1335431) (lf 1335431)) (node (lf 33538124849165) (lf 131951865233436) (lf 33538124849165) (lf 33538124849165)) (node (lf 1071978770998050958) (lf 118753631862796) (lf 1071978770998050958) (lf 1071978770998050958)) (node (lf 68727597867061) (lf 9002983975657512042532) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 42334217805837) (lf 1597524) (lf 42334217805837) (lf 42334217805837)) (node (lf 828761849185206420) (lf 138546787581992) (lf 828761849185206420) (lf 828761849185206420)) (node (lf 1777753) (lf 6789149491433807593480) (lf 1777753) (lf 1777753)) (node (lf 139105067245789) (lf 11945869362) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 963870385950048390) (lf 918813494458548240) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 137451504287914) (lf 105565196386356) (lf 137451504287914) (lf 137451504287914)) (node (lf 876645) (lf 1062940778772611084) (lf 876645) (lf 876645)) (node (lf 3375385) (lf 129755660517446) (lf 3375385) (lf 3375385))) (node (node (lf 2214830105) (lf 1135017065582231576) (lf 2214830105) (lf 2214830105)) (node (lf 1646665) (lf 12885884992) (lf 1646665) (lf 1646665)) (node (lf 1941613) (lf 9932603412) (lf 1941613) (lf 1941613)) (lf 3342673))) (node (node (node (lf 11074183301) (lf 864780749122306076) (lf 11074183301) (lf 11074183301)) (node (lf 16107700368) (lf 900818886352863272) (lf 16107700368) (lf 16107700368)) (node (lf 1513271052682756112) (lf 120952655151164) (lf 1513271052682756112) (lf 1513271052682756112)) (node (lf 8121147507) (lf 972868784883204134) (lf 8121147507) (lf 8121147507))) (node (node (lf 1695887) (lf 79167790186512) (lf 1695887) (lf 1695887)) (node (lf 135802102669463) (lf 12482723884) (lf 135802102669463) (lf 135802102669463)) (node (lf 1777864) (lf 101164197019656) (lf 1777864) (lf 1777864)) (node (lf 974943) (lf 990893079265771576) (lf 974943) (lf 974943))) (node (node (lf 10537361555) (lf 10469212184) (lf 10537361555) (lf 10537361555)) (node (lf 68723839311925) (lf 131953475846196) (lf 68723839311925) (lf 68723839311925)) (node (lf 1925283) (lf 990893079265738764) (lf 1925283) (lf 1925283)) (node (lf 3326245) (lf 14764802140) (lf 3326245) (lf 3326245))) (node (node (lf 1400995) (lf 819740897712603164) (lf 1400995) (lf 1400995)) (node (lf 1663051) (lf 927853679062138956) (lf 1663051) (lf 1663051)) (node (lf 139104396091621) (lf 6272640672762163413028) (lf 139104396091621) (lf 139104396091621)) (lf 3391835))) (node (node (node (lf 1122313) (lf 819754099167117364) (lf 1122313) (lf 1122313)) (node (lf 1482805) (lf 12482723880) (lf 1482805) (lf 1482805)) (node (lf 8929206034056095482002) (lf 1062970465587028060) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 66527500640313) (lf 801734196187250730) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 14161207443) (lf 963849490866176016) (lf 14161207443) (lf 14161207443)) (node (lf 35737953558553) (lf 1135017065582231596) (lf 35737953558553) (lf 35737953558553)) (node (lf 8191345281055680184474) (lf 129751499767816) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 8658034753) (lf 9002983986652628320312) (lf 8658034753) (lf 8658034753))) (node (node (lf 51131384569869) (lf 105557411594264) (lf 51131384569869) (lf 51131384569869)) (node (lf 11806208975238779568160) (lf 1135007169977974838) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 7986815079) (lf 15838576652) (lf 7986815079) (lf 7986815079)) (lf 3326259)) (node (node (lf 88859811120682653817520134) (lf 85769960390684) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 8634004080183119200394) (lf 1135019264605880396) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 16175194319) (lf 801730897652367396) (lf 16175194319) (lf 16175194319)) (lf 3178861))) (node (node (node (lf 109960827576452) (lf 13423370312) (lf 109960827576452) (lf 109960827576452)) (node (lf 64325255864341) (lf 112155823800360) (lf 64325255864341) (lf 64325255864341)) (node (lf 103367511432038939215052822) (lf 6272559592575707807752) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 16846315707) (lf 115460130095146) (lf 16846315707) (lf 16846315707))) (node (node (lf 99516339626117) (lf 100065222246416) (lf 99516339626117) (lf 99516339626117)) (node (lf 105565532897460) (lf 117655797940268) (lf 105565532897460) (lf 105565532897460)) (node (lf 139103053766861) (lf 972858889278226444) (lf 139103053766861) (lf 139103053766861)) (node (lf 3178761) (lf 1098987168514752572) (lf 3178761) (lf 3178761))) (node (node (lf 270359) (lf 12214255640) (lf 270359) (lf 270359)) (node (lf 47834058006599) (lf 138550948364346) (lf 47834058006599) (lf 47834058006599)) (node (lf 108807456308923179341512744) (lf 7969732111551181389844) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (lf 3162439)) (node (node (lf 10920940896786378440740) (lf 8855301932278463594524) (lf 10920940896786378440740) (lf 10920940896786378440740)) (node (lf 129757137707210) (lf 131949449314388) (lf 129757137707210) (lf 129757137707210)) (node (lf 1990771) (lf 90166933291044) (lf 1990771) (lf 1990771)) (lf 3375481))))))
set_option maxRecDepth 524288 in
private def p29387 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x95212cc1c104b1117e1bd845e88b30dec22c439b86ee0e6a24ec51b0939126e28d849a8933146c24c425d8382097212bc1c104ad096e0e0825a873b0ddc1ce439986ee0e621cac37707290e5e1bb839687bf0de41ef43e186f20f8222ec37b08b9125628d8494892f146c24b44e58a321392270c51909c1137e28c84de89c714642714f6586f23d92816c37720593fb60df8fec83af15640eb471b8a361c6a391c0cf048e3f2407c4185900a1c8a0b0c1a10132031c0c28160a07f3ddc1dc503d899e066a397c72f031540ee8118e548e9320143a447b38f9a1eca81cc14302e1392e7258e54a06f05c40a28506a06b1c743fd50338b7216fc2a25031829a0412817c04f00b60ee2816c05b0ade0e72815c1c10cf619d412e40bb817602dc0155029803214bc0ea5027a04e118c2388daca04f3cb42358daea04b19e428186ac88b70dec22d50239c9a11c46c24e4b9c9611ac6c25021837600f4802852903a9407e2358f2ea03b11ac798501b829a02bc0cd4a4d827a19cc22384c692f719ec18f484b841e0c7a2eec4af094226ba2edc5dd0bb61512401c805100520c6418884b12920b844a2484b85f20b9c526483185f60b9417b897a905f20c441782f9109520c617d82f7106132166678c7702b2321a63ad01b18ea05740af8c6498eb32140ac8c74a0373204637815b199940660279013807601d25a5cdb71e7a119479a445b8c2e116a561cb4b202521ee5618a0113ea0ca44ef445b81ca116a427ca91135a01844964839909e21ec17a8838898b04ec22384c496070de42ce854495872c0c568832b1585405e4da8a9b00c224d280ac03d009e01d25a5cb4b05ea0b7c52a4b4b94de0b8c5a550139302255416e8990a023036c22e40218032008403a500fa0064012806c03b0206402e00e8074a013146c25c500784ba00ac106814b0645401602781e6a00715b42b486d4848f06e41234b03866a0d045b44aff95fe111c581500186f6036c22d4fff8cf60c827fec6e506dd3fee1bd845a9ff3155c0ea47038fba1f2c3814ff7807601ea7facf21081a3caa7f9c1ab0a0a3fba7f8c67b06453fbe0a181769fdb167404a82109fd7021c2c580a112f23f9a0f0c1b5008a07827f4c5e90bca15127f3c1b7010e082a501c90f1406026456a4fe59e720e9c78c4fe389622eca590c4a9094e2eea589cb130256049c67c4b139a7a049467f43ed9ab6357c1f68d5496230fd41f58f2492f31d3438342d585aa25e45908b1105f22c4a590c2df05ce2c824bcc2d512f225bc17089709fc30fbc7a04fdf8c12183418f4fdd836e022c105471d8f961c727edc5330a6a1a1a7ecc52b0a5a1a1a7bbc56f1eed1b3e36686cf070e10727ebc0f102c93f5636686cb03ca0b447e9c19904693f4636d836283af06ec14e81d69f9f021c7ce4fcd8a9e1a3c2da4fcb8aa2162c0db80871f2a08243a687349f931d5c38b4fc7824e11c407b4fc5846a023c05f83de8eaf20343ab4fc383760a5c0ebc03f03ad3f0605a80cc9f7f3efc2a985511e913efe707854f1c210ac61ad82b080ab0ddc02a80bf07393ef615a8f769f7705140a083dc8e5320543944fb98cee19d42a24f77837a3dda7dbc6790a061aba20fc51d017e107a7dac5930b953ece34185db0da93ec628c86850da905ee303863882f305e40c6817a9f2f149c7cb85b4968f0bd41718b469f5f15340e54fad8aca01241c24fab80d63ea639b8701901e1c027d3c283044207327d2c3e90b693e8e33d86d49f431f8c39c4f9f8f5e207c38f4f9d805e0fdc06280a49f37162c10e8f8a9f33149c7cbc7df101a1f3a7cac1b3006e088c0e647e38ffa1f8a7c9c2831f231a3c3154f8f8bea15fa7c6c651023a0b327c5c5f50b613e2600d801300f13e1e23580d101f13e0e2a9828703991c6e328811d093116de3f5871a82171c9c3e68808820b19e4270407f82160054082407d80fe004403e45b386f23e0a28fc5b70a3e16ca7c2c7a702013e0e2ce809507bd3dbe341831e8fb3148c2bf47a781ae03540cd441f8bd6107a359c51d0bd6108a358c6b10d8a1aca3c5c1c1052a3dba3a3c51d083d1bf637e87468f0f1f2c3c3477f901a1e2a376c6ed0efd1d36406874c8213008c08446f78dee1e9a378c6f10fb11e06378878083a306ec14b81d09f031e3c3fe87a49eff16d43c5880d0fbd1d0e40787429efb06ec0e84f7b8dba19920eac1bb03a91d0640687408eb71d6c3a7c7fd0e9d07660dd81d88e271fc438945d1822e046c01545cd8ba214ac2e64119823204540154f798cf205142704f7780b6079a7bac769103e20421b2c35706c918f614680d904b1031e04c80c68c6f18f4296863685ab0b547ba82f305b625ea7bac2d516960b644c842d585da0b5417589809ee73dcc19d8327157d3dce5b2832f15993dc676684611d953dbe06c860d04b13db60c7819302ed3dae76783ef1d913d960a0814507c13d8e76483f11da537960c8819502ed377e77282831bd907260d981c884c309847b18ddf1c06098c75242619eca09e413082751bc93da63628f6782860c826efc26704fa377a7b1cf631ecb3d9413682831bb93d966f982691d393d8e6f38e9704e23b127b0cec10bea3b0a7afc42b17813d762198425125133ce2188427175d31f67ae8c7d005e00cc6794c7d9eba31f401b8c649ebb00c401a803918cd) (ReplayFast.packedGroup 6 0x2ebe7ae8baf0852245288fc05100f5447639a873d0e721dfc38787e30792029421785b0a2371c3c05443818ac20e0288cc481222f01441cd511581123e72889c65908e218a23b2c7650e4e04ba888c60b0c65443e072861704b944362c985c6a2171f8c2d75109838e441e87d80a4a20b000c002820b0eb60922881c55903a944065688ab105ca28aa55bcad105be2ada87fc087015143f6185858b1fcd43ee3858738870b0e9c2b08047070943e62409000a1ef1814069844aa1eb036c08350f38fd61cea878c6030c5143be3059010a1db00f42ac81d8a1af12a486b50eb867e1fc2874cbb9175e10bc48a506b8c2a41aa34dc6710d35439e0c984e4a09f1d1c21083d7209d43960478402a1c706ac0bb50e1829e1a1427050df815e02c40154755818e1d541b350dd827219c418850db8c9e0b4286cc64702260aca86bc1110c8611f286ac1190056093416650d389e213b45fe50d185ce043c32282b29fc73f8c773865d1eb53f8e32c865f1dd52c8625484af17e5129659089b5133212944d74b2196423f8c6024cff82ba057c67f50cf9fda06fc27280910292084429e802aa19b047424e50cb827e05c2792c3ed101a3c92864c0e301be066a587c5a90b4a2c3a863c1771fde050410850c58f4e00ec08150c3926a10a45f650c18286066a843c0bd0bbe421a85fc14306450f4e0a283d309c542f66078935085e2fb285dc5eb017e108280dc0b9203542e649a8bed085a2eea85ad0b5126942de0a18ffea16b303c21a8bd6a167183431c50b18ee20d9a7ebc13b09da3f5a857c19504560c8a856c5550c6942ae02281de9443288427c8bd6a15300ec03b50a7822a0b223b3c11d09351b0e3b386c2a14b0dec1bc84dea1470f540a684e2a1430f3484fc6c50d92138c84ec1950e8d426e09d84c6a1330654271509782f237940bb80cd007601c483f509580763e4c01550939f2601d2848c1850eea0d9a813c679204d423e2e185fca11b00ec083508b8a5614ec31c50898ab2074a843c38b0841421633b8210a1070e1c1d9416381da058a0b3c36502ce1cac3bc50818c22194a189c139062541fe09f814100550c4e19c8312a0fb043c099507b828a05da83cc60b200141de0cd82c1046941d60a18ff0a0e71b1c36586aea0e316d4837c7110fd141b632486d4a0d7184436a5069835a3fba833c03f03b141962c087378de21cda831c6d104690c4e3388312a0c31b6c82fc36520bb1a6c82dc7f90ee541660a2902689931bc43f043c18ce60f04264505782320b3a82ac68509c9414e076812e8e5f1ca439750519a4e088c747504f87121512826c1110265412e2ab81d2a093051427150478ade0e6a822c1950199410e09d84f1208319bc2645027879a138a80dc3d1012d403e1e6841ea00f053c34284e29fd70e1c3594fe183463f4637083649f9f17842fe47558e2a1de2113c365044e1d543bb4fcb807a07623f9c77b0fe53f1e39387789f8b04ec3378447098d3ebe33784c69f27012c026819a8317062c3ea4f838bbe1082293c7eb0a4d2d2e2ef85fc95870e1c24d4a4d807a3df241cc0e50c2e096a418c1c1200d20be0de900e904f0de47e24825837a02ea411c21d1fd520868138b4a898b144c262481f80623f1a40ac5531f25031e0d080c69027146480d480f8a262932406c3f11fc1201641788388ffb20c456147f186ae3f423e6c2231f951f2e10e8fce8f8700e47c1477d83663eba0e3c1b3038d0d9e1ab8366841706dc1054209836e08221c0c37107010e161b8838485670d6c15941df836a077a0eec1b503b90f261b983c8839706cc0e541cd83660732124c1b9049109160dc824486c70d5c1b1436186ae0d821afc35706bd112e1ba844a87070dc41c1444986ea1122227c375089d132628984c88ef71df43bd47678efa1d9a0c5c7cd03151eb63e687ac8e571f3439547938f9a1e4a3b7c7cd0f851c563e687148e4f1f34393400f8ede003a39fc76f0e7d1c463b787108e0b1dbc382475f8ede1d7a37cc7cb0df11eee3e587ba8f3b1f2c3ce470f8f961c3a3d4c7cb0f511fbe3f887ee8eab1fc43aa474b8fe21d2a3b0c8050ec11ec640287b08ff3205440947bf902a1efa3e8c81f0fa11bee40f86fa8f7b207c3de47af903e1eba3b4c81f0ed11d8e40f87628fd71fac3fc47c98fd61f223dcc7eb0f711db63f5876c8f8f1ff43e347998ffa1e623c7c7fd0f1d1c2e3fe870a8f2f203c3cb4733901a1cca375c80d0dd51e8640687a08d87209c361481d90421b0a3eac8250d851f4e41186c28fa3207436145278fa6149a3e7c7d10a4d1cce3e785268e631f54293418b8e66062a396c73103151bee396818a801f1bec00746f98df2003a37ac6f5001d1bce379800e8ddf1bbc00746eb8dd6003a7d3c1b30a9e3e9a188c35906210c4e1ac8312898f144c263447b8a2a11ea23ec51508f911fe28a847e9ebf10c47af43c786e60f1a1e5c37307950f161b983c4889b0dd422650318a3240c2082c519020940160de9004960706fc581501186f640427dec56f1f793f762c68fdc9f770de47dd4f958aa23e527d6c3711f593de62818f7883a300fc0e841d38376074a211c51d0845137628c84dc87c70de41f143dd86f20f721edc37907b518f60e0863c883b147420e44218a3a108222bc37b08ad079e0de81e6842306fc10842558382)) (q (ReplayFast.packedGroup 6 0x66a7b1c42b15dd042e08581329dcb3d8c69b46938d261a3c7725253829e051c22e52518266042c332524f823a0b3a926c1850261492e4018660a293452439a5199806600dc63c510ba2161ce28b5c56523311e1e3c38b06a24f068c1a287f082ff432422e416b806e05ac893417d806e029c0b5d0fb039104b6075812c82d305a40be816a826b1b34364916a826304d40bf8130a493060c0b2524789ce1022922ce0907563242921d243181d48ee02b923aa48726cc2578bf8a4830164244839aa47f004c00d807aa47b013c02682d08f0f12a457e47458e8a1e1c7d6523b8576079a4adc2e112b50dfe1bf847e95a7196c7ac445fa192117a562c0ef13b102ae3228668814f02ac00180a68fdb200c3f64ab98c3e0bb4762433386660cfc1938ac486672ae41998ad2a4732bb455e832d15911bae37580f88dff1bfc0355237835605c291ac051073148ce7f68402a463180c0678248a45f29c41a689c2a3f3033c8fe49bb947226ec1a28a2aa37711ac8dd51618c0a458288ec3e922391d560d487548ea708943a95197806e47e27c7c5491f1d3e462a78f90a2ef00bc8bb4f8b8a923e2a602c5dd1809450e01b9142a30f00e48cb47c383661f0a87ec035230d437610d90fc878304f41e04fc589da3f12262c4ed0989082610e8208a1570d047f0505983e642aa813c33921b90f4e28083d29ef313fc813484b8a024162341c6831095146628c8f78a45b050c1924209810e162c104522b89960f8284bc1ab212d48a61e880b90d65489e02883b11fed1d9e3288766a443183414786388563191415850e9a44243a2912c14509c1488e02c83969fcb3f9466c5221a44210b421b8beaa44324a42158932a43f165c1f1521d8ace0e627aecf5d124610b45e0521ba43624cc2188922a43710dc2198bd49b2b2e442168b8699a7334c6ca82691afd334e140826b1bc505ce0838172816306ac058819a874b0e9466983a319b9334e1d28cd2a433158c0ee43a5875a0e9478e5217a0d6096a28ec51d016a066a90ac1a7025d484e0de83770ade3ee2908c1a30352069c45d520f8f8e1e92906c327065627a2602c9b509463012905c59d012a141428183e0a413178c2a252078126134c1f0520583563f02901ca3100c223ba900c1ad06dd47fe17082df13692f0e1f4840d178547f63018246a3f70a3c12c46358c1a18d28fcc2232281465e13d81ca8797130c8cb83caa3ef109c54551bd8ab246f28fac3b7096d47ce2ac91eea3e31e1c39e46298af618a28f7c03d03a9466e3ab81b90e6609242c1919aa3db0a6487651eb8ab20a4c7e551e9864208428f3c28d23611bfe3a086fea34f469c4bb51e59f8e0d8a8f1c03f03a9478601180130205477e01f8f7ca3bb087c14191c4a3b710341c151d98076402c08351d78ac601140f981dca3ab165410851d3807e3fe28e8c09915dd473e2ab8fc2a39b00ec8e5c04f00f5472606c825aa38f16542e451c58a9a470e01b81cca383183406c829504b546fe40187d2a37b0a640e94383809215941c151bb8c0246b47c3472d8f621cb28dcc52b042144e62949138a36f02542ce83e2a36b183412d505ba0b61a5a8d9c01b07c546c606c8106a35f004c1f140f781ee46b681a862a8de71c2c37951ab8dc20d828d4d05b0d31469e2548b3aa34b036c22c51a3807a3fe2833c55720cd46862c983daa33f01441cb519d8d0a053c191505f8db619bc82f504780b6411a7d1c6e31f453f267e48248a08b0634822519b861208423d4c71d0f5203dc254844aa33301240ee43cb81120fbc1e547c384461f0a8cbc5250899447604485892239465607c85b70e19464e29d8210a3231e8438b518fa1c20f8a8c6c7a90eb9462e36885fca31319642595187850a05647c351858cf213728c1c5950b9546063268544a2ff164c1ef517d8b3a0f828a0c549228245ee39b81c89f170fdc7c55179844235428bbc3f7018a02aa8bac6790da93e7628381450a1d001e0038f9c85671b0c15943c9811216241e451738ac20e9c0238382a27f15841d3913e9f230a147c881590ff61c747c34fe78b1608747f351718cf61aaa855c56321553e3e1d68f8ea2df1d0c37743c987e20f228b6c6cb0d8e45ae31886aaa2d3024c04a8322a19b19448665167872a0e7402883bc9eff02242c483f11efe0f228b2c037006631c28b0c0d304d209248b081cca1670a548595163899640428b0c7570e69059e0d18166a2bf034c302844ca2bb002c124515b865a2a8a8acc77b10151d7e124875f0e611dae3ab876aa2af1b7c8aac66510161dec1b351538dbe0d9a8a8c4cb07b9453e06d8102a29b14ac8a5c53b0c651bae3758716a2931d040ee51478b1616c27c8c46b0c023e428a2c52d0a76173a8a1c22303910f2e26183ca9f433e842d8513f808e44fa8a0c5610bea0e8c2bf470380d61c0c2bf513f881a0e0a882c30b220944f62a48561074617d42bf84c90b611d4e87e87530e1e43fa89dc60b1ff52ac617382f9156144e629985cea26f17b42e651358aaa18cc29d85c6a26714a429985caa263036412e512f821604ba896c5550d5218ca895c4cb08ad44a629d8634a24f021c05251258e6e15fa889d11317a116362c683c8a2272f5c25489a2903f444c81a881ea227152c1399112a2471bdc3c250658a9a41943be51218f021bba889c6032225) (ReplayFast.packedGroup 6 0x7bc0fa8dcaa6a74d4c6e081f31bdd4d4e0fc81eb1c714d462a685511e894d3e9a38a8ea69b1b343554c9f83da327a832c56303da41929a5c48f09c94d2676a846b1d954d1e6418ce108d6335a990c1eb26414d1616787fca3ff47fc4ed4cb79c1a37140f98c90993b32dc0f68c9ca68718043155341a682333c64781ed19414d069a08dff03e6370a9a0c1eb03f2390a99fcdf51f56011471e533d9c0e35f42358e108ccf15dc333533b85420b44182533982060a9a4ccc4ab1d99128e5d984a313314cde2158a8aa66b1b3436486ab026a18bc2ed533394da272c1958a5ea663220c21888b0a65f38d476e81f3198133ce6798ba8a65b254c2588a9aa65732cc1d68e84a6533324993c3ad1ded4c96635821718cd4c7e2fa8d0e9a274c7c10b8d12a64708547485321808a3eaa828c21720a14c7e022931e96432c845fd531f8aa23eae0198fab03954b760e092dca63b185c96d5109810e085488453178072320a838c58b043a021c83880a4a5db4c5c4fe52e99cce085c6f44b618d9a1b24355813525d12ac6318855a93ef2ac44fb8ac7066a2d8295cd2ed25714afe95b89dd06824afc50853198d9a1b24355813526314c6e36686c90d5d4c663179208a62f2d9419a8acc95632ac41a0832b15752ac64ea832913d9256e558895b12d54c561d18ec6a6274c4c5eb52ab973e4aac4c7531393464c462578bc89cef35341118dfe9a9f353c73b82151c014c3e1958341157940f6369871b023a40f2986c6d3023a40f486646678dbe199c1b3530b866a2d8a560d0c908b1277656089dd065227ca8aacb4d22aa2eea679ccf317714c260d3883482ff1b4c0bf5257970e2e7692b8b9ca60f040c15452af8a9a05aa255d2af133226a425589b4a60b1b841b34b21964226a2981c4b924d61422980c50525ff411487147ed8fda17da97ec6ad25e70a6c0bc493f8dbe0d9c1b282f925e624fa97dd1ff13e20ca44ed52f98dc217da560c34106562b028ffc34106562afa8aac6df0c8a47fc8aa45dd964217744d4416b842a05aa97bcd69075a31ca97ac18f03320332979c34106562572978c3b725860ef223dc64308f54bbe2ba85f69ddf3bd41f38eee876b0ddc1da52ed834e068c49f52eba5d60cb41a289f0a5d72dfc1958a22a4ab495412e52e98c5e3fa2971cc0f17da10ac5dd4f25893e4b8a406c80d065a0d144fa480d944e0cac5c146358aaa18d21f6c3ed1e4a20341fc8f288ccf4564333469b8092077a189c69b06254b9e1c3849ca5cb18bc15352d38dbe4b4a971d27109494a462749290a5c310a45f552df8b1e171a96ed25500554b6e072845ca567092c9598320a5b30e4c02e4d959b2a242a957d2af096212bc5d852d7849e1862935c6cd0da249aa96acf0907463bf2969c6d917414b464cc842b134d4b3e317824f0541495636980dd24a94b3625f8ecca5971b7c1b14c1393fa2d9419c8ba09443288460952c9981e26cc2548c02a58f12041db52c58ace0e72961c38709713ae630682589d6f02d43594bc39d722f0c75b52c18dbe2e7295fc42714294af677b83af19914aee3b384a49d3b09ac74e4ba3974627fc19c8b669d2f3b146cb82731d2d49c655b9270a573263c0cf89fca56f2e745c8842717152ae619f8ab8a56b165c1ef52b383260b32958c44521c14abe5fd84ad17754ab608e927b05a14aae2578b9293a70b9c4e952a985f24a8a94ac2f925513dd694a871e8d373dd434d52a9895e4a3a953c66f16f522be1bd90e1115d4a963d98778a5470d0407684ed2491274e36c89d28c4312bc31049d3833e12bc076861d13a54a864de8a4381da290a829c19f20a53d9e1288f66a53f1b4408e929d219a0ddc7f481bd03820b4294ec5e50bd21b441bd927b1fd206f4168529ba2ce0eca94cc4510c314a5e8ce8508a52b04ec37d529381d60cf492452918a2e0f0433987bea493067c9248362a51f03b40d3834509ee1fc4924c7750ef20614395924893a7043c322912e93a30bac5a0476b8ed60d4a193c32713a20cac5504327867a0c9c4e9466b960e19ac57a528d8b1e1722945c1432513092c1905287837a07041655249a49204ba7e2c6cd0d921aaa40ec5151f8a19bc3dfc7bf10394a162c785caa413179c904528384a20c82940c6d90c3a199293fc6d30f4e040a93ed27d15ba25ac2568af8a4fb49f425884af15ad49f64b084ab12c918860778621225d49de2ba9276956f0dec1bb849495632ac455b527b83820dec30b854490bb216c42e8544a4f3093c166527785c202aa93ac2851c3d49ce1ce805905a12566339813d098d24ee2ba857b14691d163a2895912ca03c449d52718ba2126a335c4af12cd199e33586b50ccd49be0a2845ca4db0cb4338861d0d312a4e310861f1525045e24d811709292cbe5ef8621165d49ae27281930939272607789c8a4d3188c5a052678c3e18745215265a4ca0be41768958a4cb257c1798aa2a093140c824512fa25e1992931c09b13a945ae1258f8ca1b304741684ac5822611f23a2c745158a27423a2c0eb01da2aa2361c74522d50d6e1ad86470d8643627cfcf9f0265042e08782e7021602aa08bc11708b949861258ffea4bf092c7ff819305a1497627184dd02923fea23fc64308fd496e087812e8a4f149c31552598f4e047a92bc42b172147960d380eb067a4794098525581c2))) (q (q (ReplayFast.packedGroup 6 0x20c42e58505260d20c600c82a90542036449f807300e21b3436885290a5a14bc11883b30bd620c49279166a61f1b4481e938a900b1b443fe8805250e0b2c1278fe8a21337ac71a8d3d1dba39a401b81ed2211495649f91a300321b3436486d10192032c118822d05421ab415484b92546493c282907524aa14b49424dc983e207dc6e44e379c6e3b840f68deca53f0bd44d24b61802a007403d40198bc200622c6cd031a9d0066987929f127e163411b828f0da20c1491e807b002e00645b0529f8bd64a7a987c6c90b1a4d3297dc427111d4a7e2c6929f04624d6449f807105fa4dcc08e938a9a0f08043a487749a07340c68349d795924c3c4eb4889911208741118dda91134c7c10b8d2a910f22244438fe8a5ab38949918d70a55b357c1f58f289a4700947f44d03844a086c1108d029a0f4ab468382171a454ab611193249cef17d473b529f8b1a1b343648237060a4a7c355503da55a1c6a2c6c5eb0b191b4e00b801f00f5163699d86d3046e1632369c50525f5163681e933b0da624fc9b883050ece12942e282d3271a13fc96a858ca71b1b4418286cd0d921ab4317828f247a01ec00b80191fd14dc6028921ca5ab08b496a936724894cee81e85eb19e71094679503d846e40f2590cc05164140f649f91a320794b6e1c38766a07b4dc411886d3060a1aa405985eb0bd21b4449f80cb0766459c38d811d207a4cec12792da9ceb37fc6a682151ce938fe7848e3f03da37ea9b8c231127e01c436986c90d9a1b44356830526e204742f5938ba58a0eca7afcfed080110967af842517a94e262188a98a54700ec93f458d977216345c386e1140e2ec456c92a317691b4e36984be884b3d7c2128beaa70f04cc7e3cfc706bd4e1636686d1093a064c27044ef89de2fda645c09309ae0542369c237191505fe369848502fe135c0cd52dd8d9a4b748b49254a7074cb40ac9376a703358467e902988d6355a6eacdd50426087c6924c8b99164a7c1824c8b927e032c06483b1046238ac645902906094dfe725933d26ee07b480e8f46a053093c814537d9e2a391c0f68e02a6f738f46fa81ed1ded322e3688c8aa6f33d1c0f68e54a6ef35f46c2cd8503da36ca996cd191a1207b46ae51f7953247dc540529f8c6218bc94f84b89baf4cb453b4dcb9bae372a9bac7110fd2147a99fc2f7136924fe2f0893e9b0f31d46c3815f03f24d3a6c3d341190a47fc0ac8d8103d6361a653cca7267e07e40f58e58a6e34dc4182530d9c6232f40f58de6a0530c143688c8b205212e498692da949f299453c82e1149d4dae5328a7905f2252a9b3c24b12f54d166028a8ea0530c1486684b899170c1486c84b8927f24fc8148c8b26ea344e1188c88991728cc9ba935b045a08c412f86d126ce322c06093451a260eb49b55367a6ea08b49b35375846e4dd27d5c54d074e011c7d5537584624bd449f93738d9a1b2436883050d564dc614782d098d331dc0f88c68a6df253453382df14a14db60769248a6d739ac4bc8d409a27344c6e889791a0932ae9b58cef03e232aa9b5c1fb03de396a814c1bb20522d829b4c6cd0d920a4c3555367927e08c49b38e6d9cda37c29b3c6d126b64d12736cd43042a39b29b2cce9194a07b46494d138446344a37fc02f0dfd4c9610e82251ba5322e6459324a0a31f3465a4dd7a0a2375c10e8d0a991708741118c8aa6c70fa41fb8d549b973a3c6b582151c3932be1fb83e91ac925e63e589790411266e4cd8e5b1c4a07ac677499b933632640f68caa933707e46e5493fa6c624fc9ad86d1195e266c1189345095633041d68edca6c724fc9ad86d1195e1b3482292ed046208b4191934514ee27dc97eccbd1c6207cc760493fa5da24fa97dc6cd0d924bf2976c1ab257b02cc066493f846e24fa922d2fb25d92e7695e8ef2927f266c657859f0d9a174c36892f5208a08c411683230bd602cc066819d060a0b441459245268227dc43d8b9d0af6277449f87f325f1491653b9329248a4cb497b821f14654d8653689cb068228ca9a2d2f526894d7e0338132933732bc25f458da5a2266a045c08b0b1932be65783bca6bb27745674dd59baa086468452bf9a9237ec10a8e7098d7084c6355031a06245fa653cca7192a07b46764cc5823a12e2657ccaf0c6218bc95f8237198947fe68781eb1a39331611892f50da23fa40dd81c1109a0b441828c88995f08c497a86d123fe0b3c9ad8caf0bd63fe401f8011076e1ff4962848119894d6e0d78ffc995f1b4411892f523fe0b3c1cf825f018208b464487fd146632bc6f45333808a1bfa715c6cd0d921ab2657ce2b18da08546574e2ba6664c8468a82151c5547fe11892f50da247fc14582d126b308dc1824c9d993a319c9abc219191532769aa821519394d5663481ed18ed4d3e68781f31a014cfe71081f31b914cce2a685531ae6085474951ffa57e08c482292f501821b3436880b3046e08b4066832303560c1416881c1051a093c8ff52bf86ee0eda8ffc5eb073e097c7f485470b8a0edc25c848123fe4afc999934ea3ff28cc9a091ff256d4cce95f9333267d4afe95f9340993f327c1825353929a2a1417c8a669b9737340f98e24998b3b447198ecb1daa32fc6cc846b03e62a3a654c2a9193f0ad41534c899b96327c64b8c8903e2323264fcc9f03ee07a46544c9f993e33126e5d35303f6) (ReplayFast.packedGroup 6 0x1ee42598c471f0e313c28b8c530bea10e43ca86ed070231043cf87110e82483c60b87cb186208a48eb8c2ea41f00f402883b100f544de6298c551f0e145c89b843b0f2a1dfc1e28c430f361ee43cf87110f421bb4224852d0a56144c28a8c4f070231042598c4722c6305c3e5802f186202549158c450c02113c00580a5044a30f28b1c3b1175112ce28a8659096611c42318c2522c6311289bcc5318aa3e1c28b80c1018a305c627855b0bea00f421c87950dda0e049c28c408f47004c03a4449989e312c62a844907ea3072224cc4b1f0e144c28a8449188e196423684b30f6e1f1c27d8691187911267c38c4b0a2e144c28a9137188a180423384490f461e943c087970f8e0e0421d84fd18823074062815b2322305a89bc52d1f0e312c9078c53273a4e7c89b852d1f0e145c28a9399070231042408be108ad4e667c3852d241e314c60e85130f0a1f2427e815b273544de28b85132732120462083810f0a1e0c3e4879909f610e43449136a73f4e747c38c43183a10041e393990f1a12043c0838118814e762968f871896483c6298473273730947c3852d21f231042ab8c2d07021e2439f8c1d271b477461e520f8a2e17d49078439188a1e543cd86ed0f920e049c68c4108e611b461290f9188d2f861e68be0a73314545e3539789964e562408456878f145c28983c6a72701441d9538f8a262fda9c6c5132719431628985150c0211227c3c39f189e0eb460b807d073e313c1d18c41075a305c1d48c470a52445c2408c45246a01449208547016a3e1c0658c1d00a20e7c2889143185a00dc9c7846b218a30929c7c6010a26145422487ab0f421cfc3fa86292323489c6124629850e18a43be4f878c0214c429785130a2214540a981ab033641fc016803b007a3094616846b050e11248c88f86a41f144c28a860108ce4e3c9078448a7232d84081538f8a261a3423384fa9fef3fdc612538d8d1a13ea1e2c5170a2616241e243818a2e14541c0518783ee461a1e3c089078d450e01e807a887f10fc0609142a717036c015538580a201d29b9c605048d16be347854f0b5d4da62178b32975f2ebc5d4517d812a45f29a9c05b26a54cee99d828704e2364a9b1ce7b1d0a0e9c6595263813a498a9a9c56f0731267e48d8061133d4d36326849aa67735f41398de094b72714030893c930f296c0308986a4d31874934460f8c26183c36a4bcf8c921b54309849c9657119c7034995979e2cac30f8bcc921f2654487806114e5463630486070da9112e30180d323fa4634225466f8cde13ac34a532583524c8e1a18364a63f03f407f80baa62b06a41948364a61f301c1968b78a60f0e1c56181990841485608886430dbe0d9c3ba81850f62200c90a90d708d6199223fc111095211fa35ac6b506cd4bae1c390ba80df06ac066406d8dc617f2000c06f000201b28f2c2eb23c94ba607f8178a5bb164c1f14a938ad61b52311ca930c454b067a3901d1b65188e5a08a910c462a7a523c575148d4ab60de8234a5473fb411a5063a0c60b4294fd1a906c94a762aa927fa296172293cc3790a7a14bc2e483fea49f14a429985c880f301e402580510841459e6ed821b1bfd456e108823495432a848ad8aaea287014403c466785ee199a07dc6cd0d8a17f207ac0fb000a03d24e0c32d138129c67ce92370a1d29664e18a7106722962512c32d1449304e9758c12a213302460884f1143d41265de8b87068a281a7c8c0351f213d9e36e92c09cdb192c93c4b4f8aa2450a49fc67f1ecd201633c90488f53194492743d38d020f4a3afc1b90ebd05fe06887a8803324fc0bf8805003248fc204840309fe17ac90f4019927e05fc91f80191cda20149ad85eb256a348c5c68998911322242214b458b060842527ca4f169e0b9417b8b44900b39b400c817f127e4d6c06085f9045a08c44024f25a62a3b42402c5eb23461b4479287fd100a493c2e284a5084a221c53b4f258da648fc2f585e9246a468c368927f22123c9471acedd1bd607b471a51098b1e097c01d91670b960f942559108a4ff375c7664b4f969e0b745c451c38aee15ec5dc51678c620aa2736c17f097d221e44381f703e2371a443ce1b03d2395a418c2f505ee26b23c3c78712cd05fe00c935b110e1ff40bf86d110624da411882ca906300649ad88870ffa20c40bf8ab11cda3e3438d811d049e4a72736c3b30ace17ac8b3488782fe24fc039888702fe006442b868904be3b4c1168ed10a9217d47368d030a3d39b63f4873f25d234dc8e18de8906305fc00c935b0da208c441887fd05964da455888049a474d8c9564b8da6a6348c94f8b8c9a470bdc17d898c906305fc49f80731062221e09a81d490af3b4c1fb8d36906324fc03880cb046203240bf801900e61b44951862f106210242018505097249fc1bc924f25ba0a7a418d2a30c5e05fc55880190bc220c242acd031cd920c61168d231dca221c418885710aa3fa2691c5eb06f2348c95a52a382fe3f12444c7970fc120c673685f5111105fe2fc893f2346163c03888310c6218bc35485cb02fe08c406480cb0bd217ac98785eb127e01cc0388019076610041bb92dd1fd20a7c01292a3243e49560a290e282ff24fc318862f076212e406480cb080217ac1bc817f1fd24e14012921e906324fc8d1858f00e6006436686c924aa0a8435682a901b2)) (q (ReplayFast.packedGroup 6 0x4bac25f432580ee182c30685ff0d020c921e3c5130a2a310c6228c1d01a6113c7c083c6864b144c28a8c59186e3174069844f0f4a1e3c1e38c20822f01dc2898515064a30b42ef81170bfe183430587c7070e10545da8c09136210c42568c5718b630d4069844f0f4a1e3c1e38c1e822f1b4455b8117070e177c03b8513182e48242aa8c530fc244dc5db4c2d864a144c2108387176a1f863f08c46982f144c4554ac386f2155488c432580ee1444192874708420de41eb838707220f148c68545188e21f43f0c3a9189d0f1603b85550bfa314c6238c4f075217d45dc432580ee177c1928555078a10543f083b30fbb2ee428ed13718a50c9603b851d0c161b4455b85e30bce0c942a243c58fba310c6238c4f075217d41e247dd80ee1554629478580ee155460b8c528a3b1b443ee87c6864b0c941f285df21060e02192c6cd064a064c44183cd26961aca192c5df0d9a1b4424d849915861054441887d116210dc41583250a3a133c20043259096210c0e081bf031a3de419288b70f0a21c260bc3e918852fc636486c7260d14e629a853907222f820a4c14900552f86904841d08420f5c0cc934d0a891f8662383a118811f76366841521ce12623e4c195082e13923e3c497092a066436884208f7312b46234363a0ba0d8a3dbc41d0d661b443cfc19909391e6633c84e48f2b107435986cd2131137626e84df0d9a42723c8d11d1f291e360a790548f0b0ce461e46f78a2a2fca340cc2107d6316233ec41d0e8e12041c881950b621392314d26b083916c633e86810a8916b62ef87468a47169462f44fb85f62a2a259c0b5084111263688415093911061738f8d16b110fe1cf84be87034cc443e4077989e01dc38e838088731204265922b0a76115a1c0cc1d0702110462a80770bea152c28b843f087212cc3cf879d185a1c443ee920f182e1f2c61884fb0ac6112227dcf8f03e611261148c2e887f0e0462a807708920eb460b843f23de30b221fc3ad182e01441cf8ff7075a305c27d839f0bea145c3e1873d0f3a10fa27dc2230bea00ec61287c30e721f8c27d851e87030e0427ec3a318810e0662080770bea145c1c087830f321c7421c444198aa01dc2fa854b0a2e311c1d48659088210e43cb879d0fc21f742be85230b5a13ee3478c3c88831c7403bc07718a510ee265840280ef01dc22083e518aa10ec27e8c1d18860f1c3c687810f2e30cc60b84fb18820ec402885b1188a11ac7fb44fd888210ec03b83e518aa307462183c70f221e3437b87810f2e43146198c45182e16c462084fb87460e0221dcc55088201dc21d83fd0b260f9422485170a2a307462584fb188213f460b8c330f2a1e848628c4509022f849c744fb8a2e144c1d183810f0a1e0c3e4879909f513f61fe8c4b07ca144c3148c45218a1e943e384fd02b64642314c3b10a261454240919f079a2fc221dc3fd189611cc2338c25188a10ec1d183ad1882305c87c85350c5110ee1f283fd1896119c6228473184a036c60e85170a2a1edc21d87950dda0e04620848108b20f345f347b7818a305c8d18c2d0b6231041c087890e7e4e322d8c3b1187501de2208c5500ee0ff43db8c4708da312a03bc3e50a2e100462383a9183a310c1e387910f1a1ee43c087970b620e04619843b08e2118c6208c1701823094622803b00a2453c03b850121511ede623844107fa164c1f28c550892145c28983a90b62312c3db87990f8e13ee21c84fb0bda1a242e44c338a2e0eb461951198b2615127c3c7990f0530ce062843a924317e436a462987624462220c62918a6307422485130a22145422087950dda1dfc3d0838118820ddc88f8c2d0376468c60b80c512420fac1fa8c431896164c2e585cf0bf217ec35086d50ad630cc2a249218376144428a8ae7078e310c2c985cb187a0864618917d0b663e1c11d89208883112422080c5182e468c88f8c2c8883145c220843b0bda0fac2e585931885447e2248c550a26144428a911f0e6a1e8461e821f15ce0fac1fa8c431896164c2e585f90bf6458c619c5ff20d6183c6198c4501a6113a88fd38d18a943f614891b0a153145c289851518020e1c5f44f878b96173c2ef86e30cf21b5432491808c5331541cf83a3075a0ea46298c41182e311c8d18c2d18763114314846b232130ee24084b68f5700f488f4629a18a1e843fa87ab0e7e18042a59191007218a21e2c51707d20f1421c87bb8f2e1e323cdc01d020516c628a91888967145c2fa83f7044610e43cf87970f3a1cfc3f087dd1f2a16c428f85230c3e15f2224cc5508921e6c2598c530e3b0fdc60e44b387ca3e1c2968557189e30b460e83eb188630f48ee87350e7a1bb438e87bb070212cc6208c47272e311487e8c25187603040628c1700a20ec48544c3b8aae30b46278c3d23ba1cd43d0873d0e3a1cec3f5879d0e1e087c1418f87006e151c28b84410bda30ec34485cc9877144c28a8601089e43f4312800b01a6309432d80a1186630ec0a9828d00fd458e2f683eb1886145c39a873d0dda1e743dd8381088212cc62080c5013a311c60b83b115b11e6e2248c550f36307461e8557185a313c7c3852d0a2e477439a873d0dda1dfc3ce87bb07020f1c21d8c41188603141fe84b3182e458c62351378bea313a3cdcc53089231547c3852d0a2e307489b8403189e156c2fa84390f36) (ReplayFast.packedGroup 6 0x2f443d286a5180e114c629441b880a041436486c508360f3420e84dd090212e220dc51508362f44220848100ee2f5c24f86bf0302062435b84ad1841110608286c70d920f1a20dc077020a101419286c90d8e106c37186330aaa1e1422087a488a716ac57e441b80ee041420283250d921b1c20d86a50c661e14220c4cb078f12fc25c8387078d106e202810500ee427c3d285550d46443220ccf8d263a1c6a202c5130836101420c8b9b05ee2a5a20cc513020a106c2028419176a0c9403b86e50dce30343198c090b8e15542ba8c628833144c28a8c0105a61b243638387078e26c498e8440880b106c03b86bf0a2606040c486b70a2a30042028bb5070e21f2202c41b020a144c2298419181a1b943718b9b080a302220cc4530836148c405877b0ffe1d8c08286c50a2606040c485c71736106496545c7820a144c3738c090b4e2c02229c41b0a46201c3f7810500ee186c36086bb0a2606040c486b708a64bbc60444538dc61b9c60684531735148e03b861b0d7e1adc33283a90cc5114e36287ff1002202c3b187f90ef61a5c20cd0eb068a0cb459e8a1d16f63da4945824105622d62202c0770c361afc0c086b70bea2eda192c40500ee182c08286c90d8e144c28a8c01078e0e1c5da83251362144c3dc8bf6864b101428981050d8e1b2403b860b0a2a300419283c6880b106408286c50d9201dc30584dd079a101429d87a50d4617ec1e24419820a1b1436480770c1613741e6840509c2064c0ca84210d8e14545e883250931101608280770d4a1b14364860b09ba0f3435d81810d6e145420c850f08a6301c5f9861b0dce18dc5cc893f261e101226ec41d0f921d1a229c5151806301c296853b17a2171c26e4419820a01dc30586c90d8e30b41e3c79f08410c961c384be820b01dc08283c708a6182430584190f6e0e1c9c787c90e8e177c5d88bf9064a15e45474419820a144c5fb83cd07b201dc229860b0a8615041e3810517922f842ef841908922fe40c785d1086a10c44958bb100e60332229c3c7020a148c31486951136114c904867d07ae0f342a2864d186213f2229c10500ee226c29183c70aaa2d2c5fc86f7079a2f2421a843112562ec405a8387076e1084038807308a51bde03b85550f0a100c5e44695878e04143f09083176118a61bd837906ee18a2291c105271d0f1e08286f6878b15542e3411787ee314a082c11700ee144c28a8c01020a0f1c2918a1b0bfe18cc2aa87a5078917fe304860b2449148e28a8c070a2213dc29185df231a1f1c31945238a2a301c2898c01180617fc5e891350a4517fe1e68400878f045c28a8105180e144c60080770c361aec35b84e7135e167c89686950bfe182c40887691096286c28783e5079a1e345bc83c7204d212e304853b0aaa144c28a8c011096173a4d7c1170a2a0414603851318022d2c601868109ba2f42340c3cd080513762d28c52820b144c28a8117180201dc08284ff0d522f446918515022e144c6008077020a13fc5e8850314361aa4340855915622cec078807f09b91a062898515022e300403b810509a613fc5e8850314361aa433c89af09ba42cc1908b790d022cec1988c3c8d03144c28a8c0107ae229445380770c5e4c643408544935f144c28a8117180201dc0828503185e286a340c5130a2a3004340856b0bfa108460180b5086a24ba26ecc2b07ee3062082c5130a2a300433c88a5114e144426e83cd07ae2f446058a1b09ea30fc614810521c206345bc833106562cec5cc836f135e301425c829b01da309a614c51520f230a4617c0ed135d302e33c86af0aaa051428c860b20f21514904817503222a4c21044dda4ba182c26e481b829e1a141904405880a0d9640d877b06c92f86288918c880b1a6434b84e709e6167c1e2cbd1079a101208bc3c5022e106e2898c0a822f0f142898117095e26c208bc513022e0f1420d8bb5070e02d449880770c361afc289818103121adc4d88c2f16b20b9c5f04c2f8c36433498e8f8d05a62f869288061152d21f630d83b3076e127c02f89b124a20bec54b441b8a260f1408b80b5126201dc21b8c090bbe106c3e3c5550bf9106e28880770a2602d449884371812177c8c6843317a6423c31943c5985e045c28880770836463405a8c31186610741bc87c7090630d443e83c517c130d608b841b185e30c43e3848318660eca5dbc36722b2198a3e3c41b022e30bc6188c330ca21b2c2888077231a02d40ca87c709c2127c8968c3500ee186c35f818103121adc2fe83b7216a017c61b8c3b086a2d445db89a2987723fc5db88c4986f2d6c5db89b2986b12b42fe89159752245421a8bb898671b2c24687c8986302d40cc85110daa30c41bb8391082e0e1c03b887d0b6215543c285fd24362ea2618c49d09aa107243ec88310fa10cc4154c2f88360f3420e8c2d870e12ac25f8c4688371b4408b81990836127403b860b08321e5489684030da2045c0cc841b093a01dc305837b0936106405a849f0bbe01dc35f818103121adc90d90b5185a30866108ba8985b177c3c29209116210d44154c218c36268c1db805f24a20bec5404c1f831e05c23d2c7a51895305e47084351531114e1ec83790ba200ac2298448976f0b9c92846818a221a043d2c3f318a51a0636a84d1189513f62f38391084112b627e8c4e889f05b40814117822e)))) (q (q (q (ReplayFast.packedGroup 6 0xa6c08342ad855a1b043ac87430d350926069830b04921d6c7ee503d82860c726dec283050236f2813cf371e460fbc6ac4e9b9d3609c476f4fe586ee0eca1dac3771fca0ed2425c24b05960b24365884a876b0ed443f469b8aca1a6a7fbc6cb0d55009e7cf80271f4b14143404f9f89fe31527c0c37706f23ada3ccc37906f61e627bcc49f10413dd62e78d229eaf0ddc1bc8ab898b7316c11b88789bc70af40f347ff8b96348a397c7ff269d058e0d0889110e620dc44f8517015a0d6409c8caf0e5e058a657c37706f6043c0888c6b90ce43344534c63831a0dba62dcc5b10f1317e45a86dd116531760d68ffc98b708e46228377004231661db90e898af31bc6358c6698ab0de41bd9184989710a44484c47908a13dc44f4c458bd60ddc1bc841c988705148524c4186ee0de42e985d90846222a55cc5df0839226605f86b290cb2194866889894730a0c6f14175827e03f40ba4a2b945628e451b8ab9145130fe27b8a10987b15542e54c3b8daa13545874c378d4e1a8436a4c35964e12c44bb4c3387fa1d1a189c339062530c61258306985f15ac3289116985b024c1f1463ba67618ea2c7c58f0b221b52615c2f3147930a61c686512079309e13e82751e19114e2aa860b08a52e8e14d830697031b1430c4a258996142a4f9cba3144a27cc1a28b80944b0cac51246bb8d76196435f4c2196e6039438d4c19a6a2383c2a48e0c982b386c32d8e1e95a72b4c7ab4c0b9de630266cf84711df502de05b80930335301e3288302980b1b948b84c019d96118c76a4be99b6e11b46d84be1812a100a5e8c4c122bd1aee35d8d5c976f0e7429983e2973736cc2388f46972310a45c84b9988522a2a232cdef0cb237ca0bfc46502fd082e185915d04150f1635483c496f712a40888f9f08fd2de628284088013180c133800896eb2dd45bc88d500ce22fa5bcc06500c625025baca2d11d601844b04b738ca2436231dc63b1c212d66265931c965f0e1c25944fb89f640b2591d26311d52c662cc84d107c12c3e307845c95fb182c55ec4cb08b9188e12f8622956f4ac423e4aaf8a5644a2524c2df20f9290658c8b2306522aba50dd0dd04d21d3439a8f94936314ec22e49af8a3641b24cac2fd03cd256e835825c925f124c1ce491580764e2a452c5891f4921f64d989a3084e269a425c1930641202e32582cf05a2093c183480187fa107a3ffc1f923fd1f8633f92828fbb3c5c10e8e788f93051428181768f8f141435847b985fa1ea22d5c5510b551e969a48d988f47499c52446bf8d7e35823cfc79f16820bec520479f85de0bcc5424791932a49a45974785a63a43323a0c28d060d08062bb82008e3b04c40d390908def0fd41f98d5e8d83034c9b946bf87ee3d2235dc3f71e891ade6b8865b1ae91a5e2c983e08d2b49640cd43eb9a6e0fac764468188024b74204467d844a3412331c66315da0cb455e466386860ca45b94405880a440231dc1c3267618a6757826f1b6d17fe2a68ed0814300dc0e690fb0141171e1fb8d588b5700dc11187908aff32bc79d4539961e2c2c2d58c148a3b3bf42068f008a2306fc95644fb8e363dda26ed07f02e112b66818e871c1e08546af41dda2de0772226c03502b202a2220c5511f422d3a20dc5630afd10161ae895a87a71e9c84642479e7636d42328f328353069c0d488c483bf162c2da40098ac60ab40f885810fae1d043ab81df0012091a1c0d06f21fd0d962178aee864b006c3d141898c0211320c0d14903910536275880e825f13b484d41179eea04ba082c5e90da901de28b8105064a285408b80770702269c28b8be317da14545f3861b0d7e06040c486b701da0f4c25782d306ca309c5aa90b31f1905260a6814887a703b4257912e8703145c30d86bf0302062435b849f17c62fb44d380ed09f644ba1b2c2e315150c961c08517020a144c5f483250a022f04281811706c90e0628b810500ee144c5f483250a06045c8a543658e3a173c629432580ee041428b851317d217fc0a281171122223c28a8be70a220d945e087a5064a19340bb81ab125210d45f585db08a645d4319436580ee041428b851317d2045c448888f0a2a2f9c288840906ca2dd40bc86850bfe0f4c2a2864d028a0c8414a863b0d460e021b2c5150a2e04145f3888f00ee144c5f485ff022e22441e985450c9a167c0a2851102ee06b45c8836517de1a8c33c83819fd21b521b2c0770c361aec0c086b7065a0d9434b43258b622b0c27141178a2e041403b8555022e1e942048bc0822f01dc08285170a262fa430d86bb03021adc2738c1d022e2f0428084ff142a0c945f78b91068a4a7a08bc0770aaa045a192c0770aaa041460e8517142a0c9428e8bea864b08f48e88928820b01dc082841b08822fc419285550fc20e0403b83250aaa12b420d87e1020a11045f886e7170e101430d8181079a2ea43d284cb0e3612ac8aa44ad88360c943f080770aaa04142208bf10fb90e063c2840317510c9620d81050d8e110455b8bf1080a0c943648539095a13741c0854507ae1d1c05a8523a436245226ec105064a114c03b44ad820a101419284dd00ed11062028325020a01dc22084ad09bb42843528632895b110428a88a5114e101419281050d9201dc5e88453180610d4218892f176602d482744538dc618ca220c515020a01dc2aa84050d02) (ReplayFast.packedGroup 6 0xd6a3dbc6db24d913be27a84ee8f3307e47d547958d960b423c7c4090a020f8a3b0c0b50e8d1bee6fe82151a95022e3c7808a8db312cc34046998c0a44148b04621835a41ea288c8871c690b2e5b984b8802f213400b823b105606f40df82cb10b606ec41a8061193a4d02165c01704761a620b9c6db26490096371908e802f005c44188b10c424bea00bc017116220ac310842f111d005e298853f004a005c2e488b10f3202cc28885d3046e05cc37d850124a90a2671d8ee703da37c20b9c1bb037a06fc7008e4503da07a40148d4f10a5005e01280b30a221b343648237003213fc00b86ad0c3621dc05985110da207040de88b102e60b4c17482dd0596217a0b9c2370df646ac3ba876102e6216c43081c5051105ce421886101d620d200bc4ff0166144400c801680534be43f991aa802f06ac0a28016804b08dc43b80b30a221b3411b87990f2a1edc01286210db2139c34040178052005c0b947b7838206fc91646d98f3208dc3ca86d9115621c433987b7116e4c2483047b78c4200947d246d98db2216c19488708f2b1bec43b8795108622c40d180b30a223f843bc872b1156417c45b801910c23f5c44d479591561e544214799837606fc681885a8f2b13b444d46fb8db21bec429883f066a21a237dc6fb10760cac42846fb86520d0441e46d9838206fc18e831f032a1b342884699803e005c03a46658e5e4d546334621817e17ac288413181d6018409845e585960b2436380268b03179411a454185fa480229ec6cb0d8e318c1904537a0560a9a297c5eb2569145e240904689bf07cc0fc8dc6898712c493b447d977a281c2788bb488c3158c2a681ed0b010d8636d91a906c1108e0f98e4a8827118c797440f88da118479a43b589da13dc606437b89ca137c33c850e86f32fc45a54377a4220d7a1abccc9074e3bda170d04502e1060e24e84b6829b01849a341178d52173a013c18f06dd008662d8183105a3f9441b81a5004e05344428f9f115a0084439867b195e22d46358357113e21fc36f82f90c42218c08b88452516219c37d90b0822f144c08b4183804e05344428f9f115a20dc0108873113e22d443f85410a5e14f429b8ff3108a316c36f92a910b9045e076811682c7111c23e81831f5d009e44f814d00420de41bd802705c20ed445a81630a8214bc319837b1e6a0de41bb8ff5115a111c448837706f20dec3db88a685c3009c20785410a5e18cc0a6837706f20dec62182e11e863fd479a84c3110222347ab9278804f103c2a0852f0c6622d41bb837906f6104c21185170cca187442388af09da3cbc78d8447081a009c454466586f63d0c79a84c3108213dc45745178a8214bc3198021116a21d4437861d09d63d0a211c5410a5e18cc01088b506ee0de41bd878d0f2a21d4436861d1fe9104e010837906f64174285440f8a8214bc31988b506f2058c79543b58a021e3443542e1916a058e30e88b8829b05347ab823b02c508f632282e10cc905361f2852f0a7a0de43ff413d8d961ab2097cf3f1aba0fbc7934021825e00841f2852f0a7a0de47ba412f827a04bc422413d847a0534621889f115a13ac09e414d910a227c2738501027b08f445a814d0ce20d6463588ad10ce144c09e83b52082104c4598f571122103c36c867106b221fc3e987d110062044940926d05a64242209cc6b0db221fc82787d310064a041738836876b187436c86710a8214bc29e85370f7a204434c833710b9053644f837706f6433445188b5047a1b6433885410a5e0084319835906f218744538c6b115a0534223876f1e9a3d2c3ea8413209e22447ab88b2847b008445c412f804222e40a98c47047a20cc11e812f067222d436c867102720d6442c8c4518b6222c83e8fdd0a2e1dc441487d10166310411d88a0847b0ce445a85410a5e008431981378c3a3bea013c7b71125008645a80271f3e1e6409b8c5509ce00841da823d0a5e14f41bc85cb1a46221211ec5410a5e14f429b823d10f21b7c1958167110a027c42e43b5804e0dec28c88448043009c1bd8519108a009c7cf80211109058e625882c80430dec013851918aa139c3cc81951f3e0c2443f837706f200841da9303084620b404d81628f7f190c3df880e8f8b069c98243c18dbe0be49b6412f916a0ddc1bd8864804f22b40978027110a317c45a86df113e13a42a0852f0a7a14dc7ab889107821f143bd885d262a415262fc88510f24264836412fa142009e4598f81115a317c1ac88b506ee0dec289867318d6227c82787d50ede31140138867219a229c223812e804f144c62f904f116a31ac3e8871f113e21fc013883705ce043c829412f825e009e013884490cb190c32288649f033e0444288b3086a20b27c0c8851f02224462f90a5115a0d6445a8c6b2522227a852c5d9116542862e183790805427e2d39060a13b167c83046fb905a3f9428983570ec61bec84e82b1027a090485b8872a13b21141ab882d02763f9437d509b85de0bec5a050999eae312a848c87921071b9c9004c6b86ee0dec321864518d5228e28a8513114541f617c91269fcb02b47f2506d847a20b2124c60504913c761d48f1c86af0d5c62d505d8f1a21ca827c5d91fcb3114448487f893e413c7f2887ea0ab08ec416504f906e12c445a4165834604ec0b24fdd8132059a0cbc1970da91d6e1118dfa8eb3)) (q (ReplayFast.packedGroup 6 0x34d289ac091005544be328811d059e0a2c5b95129844a086c69551279c8a33440f98f12a247074c7be852b00260f7a18dc11d0ca2066c18d86d49293250c4a482ed12a9447e649822318e51cbe9a0899b044208943978c66971f0474328824b05a12d8e3318b63066e2e3a88ec6e30d55434645688a9054d41562dc85bf107a43023b2c10f0eca4342094c12920a9446680482d0a21b0244108510794be19c454e50d38dba19a21dad0d3076a2fda882c6d52127224c84951019e760eac66f50ff8b1e172287dc58f0d0d43ae08e819a955f155455785c8a1cf17142de90088a7f22b485645318a7e14c42e450df8ace0e6c324883ea1b3183c7fd50d587a21d1a864cb1f0c3e2e7a862c487097135b66b4865b1ad924be49783eca183402436a4ddd9be637741398d78a1633df40e9801323713ebe7be81d300223eba854c49f2575429644d81e6a1431b5444d900903cd42766a98d5d074e31c284cc2bd0da9425e0d883050576066a84ac0e70055424e33f8544a12326bc3268544a11f3cf47668ea91e720024726507f871a15c283ec4bf1172208222ac45509712c4e2b3805495a73f8c5694129962631940948c72a0f716c494c5077880614048db506d899646da835c4ff081141766b0865b1ab9415e4518ffaa0ab2c4c63650539a7a19646a0504fa17646da512c50f144a100a820cecf08e63b52237c47108de3d0a819c567073140ae6d98c83074e36a2804c64f0c961512271c5b10292138a801c48720593fd6108853b04b916662cc86d49fd311cc7a04fdd8b2a15127eccfd90da918f6454863c9f57121c36a412b82563eaa5b3c019251927fe4ff833516cd3c567ee8fe91e2a19747844fe98cb6197c7864fe5a35a03e27f0c09f013a23321abc3571dd93f767628ec10cb23af2480c901066e2432004c65b0a9600227ebc3b709120ef27dcc5b31a453ece2ab91c69f5f14a40f34de38ada378a797cf2f1a993eae0928da29f4b22a4161858f0a893e8e242837b0a11051e0a3819a9f3f079c42e811903353e4e64883ad1c192e5e4558fb10a0d27ee4fd8343068228624fdcb97069a27ea64fcc9f060d3e1e91783410686273a7c2cf8708793e0608f819a822f155408b4f759d8a0a1c6cb482d905a47f27aec4bf18153d5e35188ac9e9b22b42a24703808a158c3814f4b84fe380a797c65b1aa13cae42e819a9c6b38d44794c35986a2d0278dc093033538d656c842d15dd371e2e884969107088c44145838b061f3a053c035232a029a6dfc2871e19353e45482589a0710ac6084caf8856285264ecb27166610ac59f4c6b8b320f8a26cc4d9032d318e18d821087972fbc216893681a303440ad803507961c5c07c4c5f8112220a62dc22118ab087c6b543d582920f5404b4c4b8296051c0154c4991c210b45454c4781260f82622d19d2639310e259807898832a6453b842b11c212cc54540278496009a61dcb030b2a100a61bc38d0765015e05d823480a7015c029819a986706547dd8f650bc61082606c0cb0335300e18a819a979f109c5774baf84e647e2587cdb11b5a119c6db4ac58cf61ab2560c0bf1f052a4e048819a825b068c175812c92b706b481c492f87be0f742cc84e09123066c42e8890924315548568aaf0c0e182443b85c88a37146c84945678a36159a43bc51b10ed02de28d80b68b1f146c2c749158a3630ea45cc51b161d22de28d8c368d2b146c34a48b58a36256a082c51b02090f4e28d83d29167146c56048b18a362f3a457c51b242d183e28d860e915b146c8c640b18a3602c2455c51b1f4522a628d906a914f146c86048a38a364322420c51b1081228628d9076913f146c7c9489b8a36400a417c51b105d224e28d8fb29123146c7c247a78a361e9a36ac51b0da9066e28d819a88bf146c307845e800b002c00280a4911f146c0de869d0d4616f48018544911b430c5eb488b980610ac5f34885a20e4712441cf95006e441a28dd0090a363122440c5350c7121fe01182108a37146c590477fa05e079a1e5c77f0f420f2a23cc47910fe448c87b41018076040234cc30b0d3121fe23c8fac90e721cc5f148798026008c08348198a7614b42e548178c32151233ac45d0c1619d43564647a13a17f2014c2f70aee00a20b1c8190ede205c3d881628a7b191c562402785fa14f495982cd0d8a009a43bc5fb124121d62dd85c10a8921ce2178bf890e3254c54d84af151d21be06c8295020d21b68ce825c90d70a1c6c748698a020f542004795a516092c08c879490cf02f401548658c16494c7ff4863883e4d4a430c42f11c1217e33c86aa8acf159c5494021804224522d8c0210b610526010814889bb008426e485d804241fa42dc021263d2166010905690a7008499a485180424822426c021212d211e01090de908b008486a484380423fa2420c021212920960108824907f008481945db8042176a41ec0211f71046601081188ba300842e8402b804200aa2a2c0210a8920ee8d38b40906f0fc4724457d822212a441544c9899215f241ac3cd0ec120ce68088331b9920b6416875c906708746df482d8f3a10f2415c1a7270d1e3e3c7840290532dcc182481189c21a023ffcd1503da3502209c46d08251d6601d87588fe702d461947d39eba2eba3e8c56b125d1ef62a691868177008400b80ba8a2b0bac949435b8a2a) (ReplayFast.packedGroup 6 0x274695b887d0e3a1b845ea4971a33e445c2f38760929325c44a48a6f05f22742537cc2b14dd25be172896e9ed73dac69b4837906e34626dccd6702b236e290ac01925bd453e8a790cca41b006445b4b19a56a2c6436a45038a0605e28fdc5cd1bc62f9465444cf899e117261dc5330a5614ec61d4b5989723e345ac90cc96bb26d41718b5ca2bf42ec2d9514b807a4e4c03a50c98b3649941084039806e00e467e4bc192462f042178bd4a0db28c42bb8af8944b2894204500b899610227dcc40320da10220bec54d02f932be5038caf143d0b7616e936e951714b42e44861953221845454f9b90a2108279ad143097a194491e498b93164daa702cf4708e63cfa190c24b06421b2c6184be58aaa1a8c2c785ca94ff2f3453f8577179524b62bb892d085e2f922bec015201514764e0851d0af92d9e04a841e8e8340643a043ef9c0a382c1f78d0890b3066440588748e830c9401d807510b21d0491e488f8b8a223a4f0c5491f35058e275816289bb005c26e44a1834e128227dc4fb26a50c9e193833b13c119fe11d8b66847b1b7c11e40af815e0332128c67f04a13c4e30691fa958b1b945624875802e21d23e8c0590fa130a62df85b917d3005c2a241dd836a0772250c4a12429130e37084c2878312bc1e04be798521d9a220c22308812116943884490a7005c4294451802e15bc81684fb08a221d2254c4a917cd2d961828325002e00f480a91591e252d1e27c8b1189e6288a548c4f9142d29ae14082831b39298e1f28fb88b8f171c79d446f94c611bc5f44a639e6e3cf42398dae9387457c20142dd968e0b724d6c9ad13860cfc1a289e893fb2e845c584f317250b361669287023127c64fe89f087cf0f9c5884a5988d23cd24a8ca9114d60be44a844fb876213ea4fed14b05ea0bec5cf49f194da2a6c17c895293872c7c1a589fc935b288c5d0833d1685185e30b9253107126368648ba090b34a1c42c497d85e62e52175c2ed05d626b21facecf07ea34da128c251063d0b764c682dd12f9211e00b88469383270c4e042df85be4a024e7c9cf13e22c7c1988b6493e3483419e8b16939f27f490689f0938729641a2832b14c527064e789c1138513e627a84f917f9068e0d18362a5032a744a98a8f14da4a3c4e54efd97b228449478bc886c71b6c1b14cd399a6368c6fd826f1d411e667848dfb19961e6477e505b97fa2ddc1968b928fe31b6c82d87f090bf1ac442f8508a4cb0c5c1534c5f87e2317a80fcf43203e2c3a02ec5d109020172568c8a3117126be932896b13a22b4241fc5bf0dc620fc41e89aea123259c58382f915992a8684886d492bf0ccc550495d92ba257a93cc6e30d5d43f601f90fc87bb024c1ee52778c160a9a572cae51599370e0a28dc293bf277c57c526d914e0842174c2e905ee2d024b6c6790da925764b6832d12b949ae1968abe9e5706ac064807100e63caa87dc0fd01fe00aa26fd36509be395c0f58e1a9b87065c0a190fa909b005c4264ca1994207d40f78dc29943323c0f48ca0a42f485c9358dff03ea333a935c1f703f6323a90bcec11bce07e465e4e439c86379c6e181f11bfd390e90b81f703d2390a933c46b1de1277e4b580ed13bd498e0438882a4b30fdc6a3525590ee163c2aa869d0b9d2b567928ad4a45f335c3608cb8a43f00dc442515580764e42885d10b03992bfe57f8af8912714cc29d86531125258656f8961158e27549478ad6960317f45a5921e95cb2c244b38b0715ea4a544ed4ac989d62c024cec99d1599258e4b18ac915ca2bac0d38b7a933b20ac4b3498ba2aa262c17b899ca45b152c3814b119622356a8c2d1851991489671981f3197d486e9a08a76a42f38c40f68ec09bb3005c0bb817900762172271c38d071e138a658cc6f042a32c2686cd0d04323762694c21f042634a2068c46901a148466a38df5042a39ba4f5d21106760cbc1a389eaa4232c5c4f089e3866a278a4f7c329068227ba777cdd51ddd4826125831ca3ff4ca47c98213265547e615391dd88b620824f0c329068227828e8cd351bce08547324e738daa424425c46fb8df639ca8d6cdd5268146ae2aa8632a35312e41d94e69823200ac0cd80e105a134f675e8d3d043239a28d3c5551e3946561308a44a3230fac596518d9baa4afa770c02322fd37b6153903904b9330e6618ee103f237b216fc95314da0b7c52943e787ea0f9c6aa518b8f4e040a7c0c89f1f012f4e5e98bc909da28428c4ca8f09ea272a83fc49f077642a278ec8ad0c6526467eb84b887470e3425c43a187423c641d18f3887430e8478e4971a13625c417482f1132125c64b88b409a0b19342b84a8d8c9a41fa544ce331bd207b47684a6983e207dc6e2497185f60bdc4b847ff8ffe34124a7ce671a6e08546f4457d929e29a4546857d151138b671681ed1d09461e2858680a30b07cc71e5181997e0eb476851758d8e462a789c2cf05a20a2c1834e918a660e72618c2cf18620b4234dcd711d22086478942438d36090c3be517180320c1a8b7c217044634aa381c1f30e05458e6858c5b1a911e5e3cb8442a2c314a429a8632a2bf0f8c2698408a2bb024c0a483e2a2b304641824f85a3b610347c2515585f60bd45c447bb8436349221eced31a6e087473343c9881a0f243dd843c98ab3c2c62a8e1ca2974cfc4c75149843e350a89bc2210446))) (q (q (ReplayFast.packedGroup 6 0xc141838b670056040c08e9283229e204c98e82a68a3b08ec2e6410380e60324065830716ce0c140818ca918b612e428e4c5b803208d228ecc5b019204640398071002e032c1838b6700560c1408182a7056e066c04986b3049632a4169805f1642147262dc0c900e6032c1838b67060a040c153824b18250dee1bd92b71ece1b84607451d9c7e14725ffcfcf047d1d6603984dd0f4e1d625fac1ed1ca52dee4108bc896cf1e9c06e82a696032c04708446388c6355a580ce0908c6381a558cefb08c63bc2124cea91e5a3c8c1248e80868b2b2c1a289d88d83355c3608d309403156c153824f1605274674f86c11de126ae5fa89ab16f62ffa4b1c71d1ab6057467e487d901a280238ec15f02b236c227dc039039912a612792e486f712a495b871d10f9091e351869d2181051e374858e8233091c18283b100a208fc06480cb00e6005c1bd84fb12c6100c4e88235012a3fb408c814693a3005c3688c1f1cd2047405b4963802e08fc183830513a2493c4b187a7051a00ac5b9929b07a2107a4e8c01721ce0064906925f1ebe08d24b1c017047e0c1c1828963046a1b449468c1f1cd214b4610811d0e36204c22e4963a38e2edc2aa82a689f70dec1238017047e01cc06580c9060e0c140288de305760ad42b7819b1e5605248c5882708061024049802b114613ec1e7850b15624b942a24827856a32a42aa86bb25ca223a35dc6e921fd0dee1238017047e01cc06580c9060e0c1402882d300be2c04413837b01d21e9c146802b16e6307c11a80950ec2348c88989d086f7209c5808247047e01cc06580c9060e0c141d8805106fa017c35d84dd002e0b4c00c8235176e2dcc74892e50326045408c8ffb164202541bd85c71de614244b18bd318b6386235dc4dd002e08fc1828b67183e08d45db8e910232083404a86ba9d23005c0cd90db02924a6c61bd17d083d2d9e1c38c21023a2dcc015819b176e204c5b348279602091c11f80cb01920c1416982bb033608a400b83b106fa017c413807300a205241d8838716cd307e2f592c496cf0f7443e8d2315ce2f5c9888dca9603091c00b823f00e6032c0648307060a0ec402885cd00322c0411a91830a5218c45db82a716e61e9c94d8b6700552ede15b80dd226a066a580c305048e08fc06480cb060e005c0398051057647ec795918a8d77348c35d4827904e2c842e344539602100a21dd1d50469091e22980510476404c2be8325060e097c18283b106fa0b4c02f85e1004a2edc147843b22762f5420180fb0812091c9458af19036142a123cb2104763fb48c68ef312ba2bc470482471ab21f347404af192562be457881a516f52f562fd84518b823c7221dc3b1186e0e1c38d8b730c161174228887508752ede229823b0bc200940289013064a0c1c18283b119520a9c15c824f04962f548ee8b211de628ec0bc8501183e100c7f68bb7082e08d260fc5bb0d0e21da5eacc370e3621d498e900b0805114620484510d012f360c98c1e8d77444c748445380a208ec8098307060a0ec41be82d300be178435d828f08a62dcc59089a10b8e258c57ecef318aa08948b149a18bf6155486892551e3a193c614445393421aec11d85e100a215f400b830507620df4169805f045e425c6f1822915fa08ec0d8871b0c16136422e929308a6135c1f69294978f107c81649a1860e1aec147823b0bc20144809830507620df4169805f02f226845b98b21178e17f42e386e31ed2258c5b18ef2978f17ec868912c9343014411d90130d7615f400b830507620df4169805f0452268457ed02d1642209c20f85c70bf62f524d0c1790e362bf4305912d1a464a52413d113231a258a35dc23b0bc201448098325060e0c141d8837d05a6017c5e692b9178e1aec59082a723f20ae412589a10b8e17ec2c791d51256209c8c68429083e2bba35dc23b060a30dc1c3811d0ca2202c6189293253e03ec88e86bb25314a7e00b883f22fe0f9c94cd3131d23304c7794bcd8476178402890130afa0c941d88bc7179a4a640c78199207208d47f6841f1d22084294ccb21060e0c144058ffb10420a9c1258bc90b8e47548c68af4a18747548314bcd860a047438d865116e6202c618931d02f22af428184cd10ee348c5c58a812626198c71f4bc7847601448098c9e93432f1c4d08b7b17991aee2e386bb21854a5657393131b954a4e61b850f0dc630a42fe45e38d6612cc2f192069f0b17d47c24bed82921392254c4a9222528ee4fd8af489534b2443e842709522fb24b7cb4112de2d0451d82e712854a463c284b8828f051c015528f81ba00aa4ffc5d109320ec424e448f891e12141d949dd93ba27fc9ae528797ca1732941c71b0762433280fc23b241a17325afc2e316bd2c3e546883c94b3407c587847314b12b763cf894c92df0bec4b74adb945a2b742bb8adaa4cb33f46da83f11b5548f62aa858f0d3a172252ac59907b5136626c8ad081c33ae406ec0e101ba066a523cb41148e28fc2bb8b28948f15ec52349818b320f8216bc2d713010b6684d82d914a945ee8bd8b0705e60bc44a0517b9682291417d89769c0b38146d94b25932e2c940758a0492db1b944b645998b2e16624d8c9b107c530ae96889b288b3132c22c4bd58ade40b4561841511592a0e53e8a83085e2372212c425175129be59f936911f51186230854d22f5) (ReplayFast.packedGroup 6 0x309c6fd82791c3d21f67ba8de68ff337ac75e82831dbd1ede61a8a471db91e5606e825a8eb334d46f382231d85171e6448a3289af31cc665821919690b5e84d82f105ad133e114872e8793323465e821f18d90dee21a88fa86574e0c9bd413590a21072050c0a1007a468c8f681d123de2934295852d06f60c1409a807d247e450c8e580c901960144897889f2176270c2e34135814200f43ac80cb03a201c426e837b01920c14526828b23de14b48f691a303760cac1e486b122da04d43ca8509029219e40cd8115023a0aec7fd90cf04690f2606580c9079229c437b8ae716c6302c5e443c99036143437b84d7023a1fe4941432b814200f43ac80cb03a201c426e92b906f60ecc1be80c904760c14526828b23de14ac8f691a303760b4c02f840308120f248b6813509fe1e547f68235057602dc01583e311464bac4108b2113560cac3a043c98812133c1e4850a8eb30dec8a580a0899f100c2048af11fd90dee3ac80cb01920c140508a4d051647bc29691ed23463cd41bd86b109720474941819b1146133a3cad3670eb708a492f437b81960dea3acc0a1234608fc8ba8b64895327044f9875b0aee12a22e3cb2120ae171c5bd43c982920f541e4432b942e2e4c1958b768dd34c141b38f67181d135e5e488b3104112a643e8b6906722e921bdc0c906f612e221dc26f1d3d10967268e0903da3ce21eecfed083d046610f8d708143028403e80cb01922d841698305060e0f745d1828f023218bc25f843b0ca204743b3849916e6066c2128862887701f425580c90da61ba41d0843b15fa2b6221dc23b0eb2463456d8f38823301f411d80cb01922d8494e9161097e0464328811d0ece12645b9819b10c6182c212c4d708b90466252911715fa0e844b08ef3158e40e408c43dd860e0c14050807d019603245b083dd097e12ac21d87b7084a194408e87670932066c3ca841f09ae12a422e442584761ba421247b780fa032c5b0923f0da621048aa816d0d611ba600c8c2f12e2411c92f92a2884b171c85d83a117622084459906b084910ee050807d060e006418280c9247e10ec65482a7046a092c8ea443b860e0c1403e80c9247e1b4c4d043dd860e0c14050807d0476032c06483dd185e220c21d87b7023a12640cd86e909b11ede028807b0076220c03e80c912e2411c11a8fed04960a9a21dc0a107ba014403d803b11060c14183807d019212ec244843b0f2a107c27e8ca9140208d23cac883185e01f4064923f246a4d4c2998c3122b510ee028807b0076220c617807d019248fc6548c3108750f760508307060a48fc36984bf09561d9c1d08bb123f200ec8e691550f2a0f743db49a180760a348e6915522b21e5486144d18812100c2688c6a910717ac9b848279aba38341118f44901b14ec54547f9a4a6066a3dbce3f14ed0f765c3811996da0cb45de40a1823202841ee8305060e0a3c3fc83b3047642ec1928fcf0dc612e49418b73222208a429584ad101a0f7c3db480d8f1e28923fcc0a102320f745d18307060a17842aa85fb115a26842b8c5e1002e16ec43a900903ca15c21eec11907660c140508307051e0f7411482ca8eb727044f9857710191d662aa8595238e19fc12347419e1617d478443dd823208fc0508741095a0324065807100e60c1418380170eb242ec1d9828f05960af415d819b02921d6c1ee87b79a462b9a3adc403081230b404985990d4a461a3a0c0a117460c1c182823f00e203242aa867f046a0af441391fa81430c1c050811911060c14941875b047e42ec192874107ca348c8a886f68e8342ec2be83250e8226c4265840915ce1dce8af84ac8e830c143b38bff0dc61b5c07d86510e82127c1698403171606a41b387730ff21edc0bc88599dfa268a3dbc4e70a1e4a2c5e48bd916e21edc5eb475b91060c14328875b10ee4a0c050857d0bf604642fc88b90cf23ec448a84cd0e820c94864885907ce2b9c5b192108fe318743f84aff886a4b82482cb911215221649b832d12091bde37b8f4107ee356a42cc5fb0bf20c1419280170b8216ec80490c10e82432465482350ae22162441c119235121a62e1823e902737549084807982224dc2178bee8eb7028411f474ba01a15fe01d816f02da146a277c4ef142d156e2138be2879345640cd437b8476194408e928316e61ba40cd823109b1080610085770e96201c86940a181420c1a081cb2d167e109c59940a18206005c434807300e2032c064823b018204641cf82d304be2d9c0158081012202540cd86b3102613744268305023a0aec074815300be12e4590857f06f614048d2855b01423154112875a8143028470b83c915fd156e6b58d690ab63592050c88301410f2670a8e1d1c36384c6858589227a15dc1e4455b9ac63e1468d40a1806e028444285531eb5040e03980710196032408184dd0f4e041c43480c9002e01c4039810310ba032c26e87a70056025c795884d051a0c1415f811d0576116411a86cd0c32156c4214c5b8afe2b9a5dbc533200a1602434c81300e601c406580c90476005c26e884d1e561e9c0158bb7045a08341828307057e407c9068869238e1ba47ec4bb780e601c400b80cb0192204c26e87a70056213442e8f2b012e0ff48468305057e407a409c07300e2032c0648103002e0c141838bb716ce4ce2081c01700e601c406580c90232)) (q (ReplayFast.packedGroup 6 0x1e522a9c5530a9a3d1a587c6cd161d2cae5958e0a998f07e45e94cc199b6382c0fc8f3e9963361c653447f8c1e4002209d2a508fd103e207841296572cac7084c319e62119c7a34bd399ae119c670440f881e30c42078f3c89df13bc5e9446d9de611b477d4ca58d8e312264dc305191b1c6c5904a1da33a4c7450e44139e6e104c7a14a1d863e0c74309925289eb2f4c27484f514390b2e16583049447288c2758a1c95232a445e44c8b9c2233840f58e5498d731ac98e4c6d82f23fbc8e44c6ba33a20e2634c0e31915318e13482831d5d238e64d8e2703e6373a46bc8e30672235a62ac2691b2528e662a8c6304da28e2631ceb304d2387a62acf0d1d4209c46fd4a15943e23442178a1498931b2c3688aa0988f164c6234c45a1763ddc5b34c3f85fa028261acb671eee2262618c4671e5930be622910e984f159c2a2437b86f62cb25f0d31d24ee11725eac5771e610dee1bd8b3e97333ddc1d94b8799be0fe46384b8383ea07ec7104b6f866a0d345b743a799c23c841d38f4696ff0244631487f8b360c5c43f88b496d3005401191b903a91e8e2d884e48c47188c3d18b4093f340a46b049ef93de4c2c4fc44f789ee272a449c89315012c8e0ca831c95bb248c04c8a109527197432f8d7294c330fc5ec49c5938a28b2525ca4b04fe099c6c84a4b9b4e0994752408d811a2a4a501c43311e527d64fa8a029457121c53843afa5ee31c41d78d5c93eb3f84591491589062452349c6931dd61a4477149d596122e841948b7e939b238c46c832d11ad1a1e18b8686938f02646a349bf970e271c04c88dc8237275419c8aba817b046c05e49a58b162e524c9c885121502f605e92d892eb41046cc494b897e04a2449c43311c1212e530894705ce292a08bc117097e252a3accc4914ed045e08b823913e10f264e682e7137d0e8e961917e822f1d641de85fb0bf2005c1d183e507d60fd42c98117240e0f24825884b191208e45158a9d13263ad21e4c3bd0bf617e400b83c9109716fc3508e728793045c1de85cf0aae0a84154850f01b212e40b780ff1fae02ec0cd43a38eb20e8c8258c89134a412c75a8c890bf617e411d853f047228ac4c983c91a6e031447143a38eb20e8c57889a487471d641db83bd0bf617e400b82391d6a0e8c89c89f5109625d464485570b9e4414243889287471d641db83bd0bf617e45b491d315ba0e8a5b4c7590b8216ec1db83bd0bf617e400b84b917aa0e3455082a10c2a21d256ec8a9115a0a8a533cf570d3a159c61443a3874621d24d2c5c3150125d65178a6706862a1a3cfc79f15ba25d417889a496a7351c737821d1df1241e6a38ef907f23bd2480c9010686241a4c8c7fd0f5212e2486c40322d2270c191475984720edc11d8bff0d921d6411a8b530ffa24323acc239076e0ef411587592586298c4c88b8d14022b9a4c8d07708111d6611d92f10362298c4c88b8d10ae06c44c88a8115ce4bf45f082250eb126461de84031fda46dc40d83151322066a5b1c26d050a363a51ecb6912a5243621e8af11465241e4868329120d27d65b1923893270d241a18a3c83430684462496f866a2e0a16cc34d066e27d216bc2d905ae25ba4c4cb99150126164c48993066e2612600ced1197e07e46f44be1998e38ec0f98ee697af30047664b958aa23e840e6495192a220c44d482fb172929e63078456920b0a8489882a885b30b644b742ed920a2e2a174c2e914ca28fc1768a788947128c5d84b99973223825d2cb41095e25da5c4c5791615283e4768ae9085e2b82467ca0f013e02744674a0f941e026448f49c591b602644e246878b361a1a248c49120ad0e569a983949637037412c48838b1e19441ce47f991061fe2528c6e716950ba61748b8905e22c6a26bcbe1005504a609484d714a22e468488ecc94a304a45288a32962717ac44c80bf2545294626b894b02520ef47668a51162633a411b8b74962715e456d4a5192d20bec585494b89ae08ec0948239212233041de8b748cfb40b4589858089af04a433541efa0120b3a094c1ef045219f409492f7173a0864740412983de08a4528867d231a135c7fc803f1a7a2e440fd8129077a252a094cd3d0252135a5c8cd691e12086474641ef8cfa2a140f743958f520e54911856b059d07be33e81ef077a29da095d183250a08d2094c1290256049410c8d8c970f027c04e88c894a319f479d8d59044a3bca0f7d32f03de29446524b678bd62db2542ccd9075a3ce20f7c1f103de33a2528c1fb03de395a171cb6705c62a141738a5096f72dec5c38e8f04323c2a5c3c225043a39c25bdcd271ad6086c6a44b71818a236a5b6c0bf04692da652982e715352d4e3d4819900aa193c16747598eb231a40fd81ef1a390b8e5b382fb05c62d4a5b3c9a50c5a254a5b2c061124518b617d862c95e34894768498986860ca44c44ac789322c82545cffd031a3fc2538c6d50ace194a3cdc0110f35291e11f80b30469289610f8cb0940334dc75a89f3844a3b4a3accd4118da07cc68a46278c4e1d648a48df09363037412e497f843239aa271c4e3202119f61de84aa8c5b0b944bf46278eb244dc33e45218c5a148431349aba0a635124aacc5d047d25162aa88190c710bce8e4826085b708a442a42d985b2255416d894485b30bcc16c49a190a21d824b8c4f1126125861798a9a9107) (q (ReplayFast.packedGroup 6 0x4c1fe85050a023fac8ea880d08ba0edc24390ff06d6053443084490f4a4d1c0fd92c0889342f44d4892d05f635044bf8ec0829b05344308b050aee4b0457a414d95f228dc4b5814d11e902de1a5823f097202dc17e81ad0632005c47192e90c4205e46f28f6d080205d460181771982164c1c784491859238e18c80170a0a203459b885b16d919d69ab8c8e816f0d2c18c80170552216c97581ad16da18847b68401016e1a0220ecc8910c10d2e20e8303047e0c6400b84b90ca20d2c47185c51c561b944b686ad107a0e3486686750afa0eda471c34b11c6107411f904b063212e4663840100fe12e4181863b13c60ad41e68369217a38fc430861726fa287c9418cb08697107418184b911c601fc11f904b06320ff41a584ff186e278e25c863b056a4c74790928310c242f450f934126fe0d1c4f1434b86320ff48258c3700fe0c0c31d82b506d2107c30b8861217a201c9418a1f06964d02471c41d060608fc18c81ad0972047432888e302f2379431088790f4e330497386809983404440686e50ce9238e328811d20960c641fe85050a02203466090110afe363c9738a6f045e38fc43088e3195a4df2660c1ad2096256c54290cb04b63fac31d8a6e883b08fc20e84b91982412c03f887d198f4bac5374cc182f2379483481ad18ba480443c91d50f4e493c40686c9046a041c12d80111f1a079a642cf2f1a6931b67158ac50dca22ba20ec23f20960c641fe84b9083a31b403f887d14dd31b618c83fd083a412c537887d0afe2db4430822f191130de20f8a6e96734e04062934693cf2aa44f3834d1671300e42e817696d7300c200410980260422224c44908410cbe19d832f06922daa601cfed012a438496e802b071642ea20ecfeb070e064420e86c906dd27be6cb8ebf02b634d21f7cf8d09710c661f78e97047e0fbc18c84b9180640344f783b6986b2b148ea4c038b9a1b9440c8017035a03fc812901110b62db409e8f6d02ee12741c7885c96db15fc7eb8d8e93df3aa425c49d793de275a1d1d1e107452cc65958cc1198e30c2477c09b11dd28c604d8a2e93c726a451889d915ee23bc57c80610aee32121f7c9e307de124e8d183bc87df278c1f78319103217341538b31047e0ef41d986e505fa0c941b4822d045643248ea8aad14e20c54249819a93c70fbc18c91331032173400b8b6d0aae468c942883d076e08fc37282fd13c61ab25b6c319054e0fbc89988190b9a2cc411f86e505fa0da4116822b155a3604329848b18052cc618c82a707de08fc17e8b3112512cde8658dec966344cc40c8369186a02fc06e886d16d92ab643f86d4951730dc5b346cf8d9e2b9a4f1c6a70d4228ac45b43ef86320aa415185571ff2005411f9183250a44cc2e680170dca2a2c7fe88b50322278a18cc31907de01fa551d2c1267a07e49a348f991f22cdc2178b30945328a45548e9115590c662e6881920960dec31d887d12520c0c18382b705721b9418c49e39f4a04aa18cc3690bd602fc18c4327864e2c544f18aa2954f0264553461798d6116c30b822b21d5232e04e88ca8d9f23cc21a8b0487df173411f86e5035a1f246bd90671032332c63681770d5a311c1bd83ef262628e425c86cf1251332e2e6823f18ba0c0c40c86a11b62332c5b984b91d2d332e8e482b7215e363a631cd290df50fbe6658c6307dd35ee6c183031af52e965d28b349b072f345428179103217346bd8307035a256c0b887950282475483182bd046222da6bdc9550b992db68d086970bd62db400d81e69af34bac25c4a6b9bfa09f4788487d90fa369c5358f4b1af529ae13c82771b0521f643e8a6b1be60a146bc4f2b85063ba2790c4b9070e4a4274bc3b3077a01448094ddf859e24126dfcddf1d7d369e13d827504fa369a5e9cbd319b5292e5258e969b7b037412a4d7f9b7e36f493a8d7e9e3b15dc3f64f0d9a960314666405580aa40b411a4f0b8282025a784d0bf252d36fe6d18dbf1bf51ace3a386b30bce0e6a76fcedf164d154e2a98e110a96383277ed19d07c13b8e4338420850f367c1438efa9dc3191408792509dbf2cfc21b88fa8f4705243d14edd8056219c86a4ebd8ad64202759cd9f024e3322754c3871251361e6c383029d4b12bc57f4ea190b62a12496c92d17f1287e50b8a1f1d2315dc9604e8f835a1372498c92b126e13ac4984b0f961e2a82746c28d103539c65e383b69cd3091c1824e5da41a1a9c6244e578cb2189227acd8f0f3513be27a84ee97831204816492992522f02542c195032205c21d5c3ab150933c615b82b906330c640cb819a995b32b41418cf103d63972656c28303f207b46564e4d99c20eb47a34b23802e0f347cd8b231fb52bfe46289a7085e26ca494caff1252109c4994e3f900e187c85e4e3b882a0eda60bcc171501219e05c88669c2f43cc2904e15884202e434b4d8181ba22d209ec6c7027909261248ef291af05646c048c991ae2322709d0312341382e1c88d049c0f115c7fd8ee124b9373e624849887570eac1d48cdc9b6308bc15d8d8f82de05b40cd4d8d96e631ac38d4d8789722dcc63590cc9ad7328c0f68cdc8fdb1b743f690d29acb025c2e8432d865a0d82617c2a7185e20826b1c65920c920a614688289a7b3ddc11890c088db11b477a4d27907a1ab2665cdf51d3e09c477d46158c2a42fa18cc19b0632) (ReplayFast.packedGroup 6 0x21d2327c01704720c141da85c10b7640241b183b7077a3ef42b78ca910ea3fe400984b90c330e1c83d8680876b0d8c11c8305077a0edc16983b5093e204425c8387225e329c4c443b5857a32a42ab85cf0b2221da1b1c4e704720c141de83b705a6167c00b864f0b76170480483b509720e347eb848110ea202c127893f0c3219b46d883630f462a3c59c88e08f4720a441243639a8e0d8c9a380c5121606a43d14363972606a41b18bfc905324044c28061268e416a412c825159a06a48308b08904b257457a934700c2264a1dac0170c9e17041fe83bd076e20a4412828d00820ed2412c2390c9e005c1de8825076d20a600b82390c9e0ef41db828b104b0c142e085bb20120b2c25c850b0ade41ec43a464f84720c141de83b70a1e193c41282a71952092c1de83b709720e1c240898926824dfc82d482581fa03fc25c8829104a2db2327c5571f86173c54285930b5a17ec32743b589720e341c784810769108e9a384232581163e2c88a2b0b1d193e89c8ff90aae004444185ce820b193c082487f86d621fc14d887290ff15541818aaf0b7a091c11682311b0d21ce2aa8299051e4a7434e85bd25ca151425c864d020921b62348eca89ef13dc54e48598ce24a9a38dc71b24e5204654889fd168e2162400c92b08522f8a3d1c92b110a24dc3f88934876b1e8c285434b876a0d2a3bfcc311e7d1df65c18ced03ee325213acdbf14d609e413a8e228e97023c7cd46c18efa153489240d19e0e3c0c6a48f0101a2368a0e3c1c70e6a1d5c91780c50d810bce179887c8893084c224444f802e3a8206bc0d7089d1b6e11d92148d33088c62f44a187ee2782199c2f909410cbe19783328bcf179c70546538db64c8a1f6c4e707d9185e0df8fdc8baf1b1c83e45d58d8e437a29bc1bd1f3d0176008805c89e30f9449744d983263e8a249c6e320a912460e08fa4889309a434c43b985a62b4a1a5ca23142d0c6e2ea85d70e6505d64038ea5217902de249823f02ea0d2c30b8369016e200418d900d07790d2e7fc8fb3002630d218dc493047e185c1b48175045a08ac18d82fd06d60c6415390d110fe2ab46c086ad041a0c54927819b0ca61244975881082eb0d2c5b381750c2e02dc1dc91cf201a21cc43891ad0cd50ee61dc91a3016e0ef21dcc34b16ce185c11f831b05fa02dc61788068697185c11f831b05fa0dac05b8f77205e1dfc1dc90a5249e468c2be90130a6d05d630b823f06360da405b8493002e4ba40ba80bb1ff205e47b6862102ee300c1468cc1205e2d9c02b8581185a1b44563834a863708fc30b836906d602dc18184d9045608a4116831b1642112218dcc21063622bc5b9444989b208b411485950456112403f86170606412c11f8369092602dc18c80171afe1d2c2e2813d158a25b45f391d51166004c011840f09e223e23a5d04b1afe3bcc23789e689b3112403f8617047e0da41b580b709260c0c82584d91b1a2c846bf918d08de2aa226cc30320960ad411782bd057608c431d819b16822e9426c918d1451112611f84930892185c181904b047e0c6405b8493002e1d2c6c68b6716423a5c6bf8a6e8e970da41b5822f057a0aec118819b027e1d2c4068dc2900341a40bb814123a91d2e2e28c6d0d5a3f5441e4617816e04a48d1823f0926185c1549019007601d4026900d18ba4804834880d0d8e377a30bc0b70252468c4bf8ba523b220041148ecd110e2912249c0b7092602dc74b8617047e02dc3a582fd06d20dac18c83fd083e0a9c4e9886d09fe4c74410880690db107c927880d0a160ef41d9929b0afa21b412e88e3091a1e324e9c505101a2cda3a5c1290e960aa230bc31907fa107c05b823f14de25fc1b483031d2e35fc31d88070c2e3de24bfc12912d7476443e48e3845a2ab2439d18d1259201e439892a900335fc8c68aaa8fdb17ac278c14d1db911260bc906910f247521c5d0070cf2428c8ea434b9472068a1a2ce79042a380a124c87d236209820d1d18d0491057e57d89d915e62b2c0af84f10345057e4fd8344829b0e2c77140b78fda155c0a6815f100208fc18c8017016e1b9409e8ac511c5053640087ed2346155c11f834b0632005c49680b70b7a1b9435084b9154231248e98861045a041411883b7090205341458449026f1e9496081f11c9502de40087ed125a42f405b8a152346155c11f8fb3249e201c1a68ff910c200441db839d090e43fc1b58137089124b6582836586ca23ca400c7ed0aae08fc18c8017100210042c985c90dca1ab441e83892175200640083188fdb08fc05b8319002e35e43f6892d0b8a1b944b585c50b7a285443080170d4212e45508231045a46b4806832a925b1fb41a58d79016e2854430823f249e201c1a6892d12fe0bf4802937a92ff4034154492d876e4d0490b805b13291fb600b8319069635e485e80b7142a218411f8b0515fe15dc17d892d0b8a1b943f6896b958a38ac09e88e38d5a25b441e84010d023fb40098023064a238c02b47ed8dca17142de849f0b3e005c35084b915423b442e982fd0fda1914559492da17a218457f82fb160a15dc4038ed105fa2acc4e98af491c715bc1db46fb98c6343437d43c9879224e240bc193033235920afce2b251905764f7815f02ba33e20a6c5bd0b8a1a8440b40b7816e155c11f81ad09720c648e981d5234605e4542895b2196)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2f2c5df842f123d226644c8b670bd63eac8234ae38da238ac5f2931a91df23bc571446388c6356242ece371b922172232c4650cbe19747134bdb9ff6103a5e7c0ff0081288e0ca814314452e264d68f14963733c458d4b858d52469a4a3ce770bea251c4634b83a3e604a25c0c23b00f92dbe30180cf1fc92db617a836696ab0444253935e968f08ec92b8c2b25c632bc64e8f6723c92ce62c98c3c928f088473b49419272251c19a8940965b19ac26f4b2b8476219a585d3131d992bee33c868095f321543d28af495ef1ea412e44799d9a3a647198ec71d963c9423c4adb9bd234dc9318e66941735843478d468493097c12448ab9ee23b3a27bc4f7151d1ace03e8128839300dc0e445d792320264505427384e648c22eacbb1084629da02cc48900b1117e2ab8595239e468c825829905163fe400991d50bae08ec0ce85e11036004400b85fb047208ac1148adb0d66170c4558fff0cf632942ea818d08be0e944fa938115ae29d45028b8506820d8a359d1cf20963fe400991d50bae08e411486b315b72f340a1832106091ace7fc801323aa175c11482392346412c145823b033a206c56d83ab20920eac23e850b1de9175e7fc8013002a0044825828b0532473c2ab85d720963fe400991d50516155c8e38fff032a06348d180cc8baf47548e38fff032a19ec8c1881b0b2a005c0ce823f045a0dac56286d515420ff42eb86b3100d2bce282817895bf120468240e7832a039a56dc305225e12f2512c5e7107d118e2318d60825f04bc5ce467598ae289433a415f82be2dd45e949dd80a6378a34dd1290d3521ee25f8ce8908f1b1c5c0412f93ae277443d8575025d03f60d5817701fa03fc4234ad395a633fc6dc4ad39b4635240ad8f06958f172c2c989a088632cb42188b3e8aa7154c5634acb89720e3c25f4287850e37d2563cdf51c7a4c8466442e183560b8208fc23b023e2c2a554cf8b0bea222202ec05d0055047e11d8af7159e2ad44b48b0d0c8a069c30e915680b3016408f4a6b8bea1c0a4c2cb73023a26140cd4a398a722f7c2d38bda946f0edc1de84b9145a0e3c84a4a2d89724b1c25f4a2b890a415a343c8a90d0e1b52514c1591abd289e7b991d0908f211c6c741c7838e2b9a1eac50b07aa143a511d10d0469274e70d85f51c39071e0e38af491db159c1cd48b391da2a020fac1f703ea33720cbc09313a6065a419c855116607c40fb883287bb0f7462247858f0a3e3250fc69d0d4629c24fec6a50d3e065a4f6c9ad0c7627b24fdc1bd00b600aa4f6c97b064d278e2ab9182801300246ae82251ded00264f082251a6e358468c80091a61278671e8efb1d3e002475a49d9844a323a3bec77d1985274e26d83e08d3337bc6a08ee70d323b62440c52911010d168e88e750cb60d124e6c9cd06ad274604880dd062a3fd24e6d363043242724c9c23121312616048831523261e524bfcca5093925be4b78f470a9e3d124b7c5490a963d22471cf6f11c510ee21d8df492bb32e41d68eaa8237046c5b78a0d066e27b208dc11b15bd242e11d890a927729dc8e18bba917724ec45d493f83d2394249dcadb12762e22497cf0f199a07cc720490b9f8233ca1fccd5d1e8a0fe479f49018d961b1491e485d90ba38da224ce8b1e0e3ac47a98e191e9e162c22448f996b610ac5aa48eda71229da471c2510a89231e1128d0e899f133c25648bb946e24ec51648b3a5aa459c8b792d490cf2b9c5e78b0490bb38840f48e58834b06a442e81a51215039e0cc80e710cd06860cf81a0910b3ec415c881a910715ac1ce487f84e6367a439c0c511d90b6616c896f144d21760d4898e905314cc0f290db04223f4a412c8c7069a22ea408d2591df11eee3d18219044a3a1a3d1c7bb1abd1c6e04c836386c6353233ece87010e357a30cc1f31ca9123666f8cd507e231c21dace071c250e8e8039010838f13cc58441a390422cd20cec1c70aaa0e8c34e86a3002e068c1818105033a0ecc1da853b115a192c306860b1a7a17ac38d43b5820a15544218ac30a8a185c36a841f0ca219f20cec3b5033a08fc0e38017076221fc2c741a38746071c0ce85550d3a1a8c1da91a3002e097c61f862f051e210c36a86190766159c5388ac30c2e12341c38175034518660e383a30d46005c0ce83b505360ec4439858fa17624a21dac1c707461a8c34e819d077a155400b83b7047e0ed418192210c7212e429d8d3d16e50ed634e86a30ace155431782fd0a8a210c2c743a3833a4a740e3c0b7033b17e42fd819d0aaa005c0e385b90d3a299c55091a8838f06742fd91a6833b072c0ce8017038e17e42dc85bf194a1b8c43b83b724262c3a1b1cc6f03e6345a1afc239060906760ce81cb847202820e3c4b9077906760ce8239060d06761de849f076e0b4c00b825f04720c14155836307460ed407481d1051a03f407f8553059612e415d805b0ade0e1c240885b10ba066c0ce861910ea2dac49f835f16622cac8b281cb0e6a1d5c4e88dd5038e27321afca8f20b62e4c1af89a912561dd4030924c8c3308a43d1903d0c322cc44c4461992562bd482d809d1a8d0ed61b1817907470d8c11c8305002e0ed40e8828d23c20ef41db84b90ca20e341d185c10c3221d21d1c3bd076e12e424083a307ce1e8e5e4864f96622a021dac239077a0edc1da864f060a12e4165838d049e) (ReplayFast.packedGroup 6 0x3240388073073e002c0068de9006e01240da83711da22a24764808923b61e2437e873f0486003a006c595037e02547f6915f005642ec1fe88a3231d002e1be80032346144c06580c900e201cc060839f002e002c6e88e6b1cca087c124826903da052490f817d0102056401587a71b11002e1be80032346047c28980c1073e002c8e88ec11bce390c2a68249029205aa005c2190616023408f80cb04760b1c18f8abe8007144c0018d368013162c7cc91468007144c001808d023e0e7c31391f300123b4a001c11f011a01cc1cf80710192032c2898093037e0294040802b214e020c042800d0016000c03b8ed31d323b4471982010f4e228c6cc8ecb0c0a041c6f48a8904de2d3c1248c351d9a05fc39e41079d32032c06488a31d9618143d38ed10ac6152461c81bf04762da44b48a4d23e62ad41848c4b1ffe40e412f8ed5021e0abc3af8b0d13b6161c2c2868b033e062a052c857047603041008107014a1e5c3844107837e215c01a8d990f4e135c57440939da63a647338ed109421f7c3a690dd1d69023608f851301960324038807301820e7c08383b1011a024c1a281b704033b4c0e4c5f51da106de0db91eb1a6e3b4c7338ed11c663b344b78ed50942158c32c84c8836f215c69b8a890391024e0838513011a01c4049841f073a14a48f7840301bb215c04bc62715cd024e03981c100e20324065851301ba00ac083808d0806215c1d8811f0f520e1c0498817091e083406580c9047603044d88dbd0a5a183412f91ef17ae29fc34c40938382066c62580930f52220c16740939362443c29a861109320e72046c093020e070408f80cb019201c403980dd00560234625820d012d02360e080c901960374015823b011a08dc100408d811a107c11687d1070622dc200913310320c9a049c1070382047c06580c900e201cc1a280dd0056024c0db901b01ba08ec163832304023ff41c1d24f101a0c9e57b839c8403037411d8a47183e1ea44d882550a5a19fa0dbc513036e041c1d88b0a836f070408f851301960324038807304760f941f58345036e14b42e68ffd148e080400c8794836f08ec7da41078a26032c064807100e6041c1a283eb020e047c289807100e60e7c0db8326868b070404a928e864f070406580c90182037401580951d6e100c1938d411a72350c68a8f851a750c9e11d8ed31da217d45748225178506de08f851323462a241d985132346047c1cf84b9146611dc76386c31a2a370410f8e30820f047c2898107036e468c69b8a89018207267688de9255e399a0dbc5131a6e144c08391a3129e041c1cf8513023e468c0e481b71c6637a4124c03703da11820e4c5131da106de2898ed10293144c8d18de9023e38cc0f685131d8e468c1cf81490f121cfc28981b70ae607246f441b7847628d20a4c23b0706109c51a41078a26215c08f8513073e041c21e82491cd638e46a08ed71dce3b040db83710aca162c8f58ee902921a3c2a787df1f2e1bb43008fad1db611dc22d42498a2610f41cf80c1049234846a185490bea22248a342498492144c73342498a2610f40608ed3073e162c554410780e601c406480cb023e092412f81c10476037416381070326312c44891b510f9041e12f8323236a041c43e42c78d8a1b341b78a468493144c06580c900e201cc0e080dd0056030442a808115b63b9c6a1921f1be105267e68f8b1dd1047e1148071019608c428980c900e6047c0a4843d0492102420182c11f1a1e1c163902d16b20eca160c1bd01ba0b0478d802a858f10841d88ecc8493144c0a4843d10ae2b9a0a4c11f0a2601c4039823b0196079411b91a3046206f406481490b9a3ad41248c030a6e0ff47854249935a09246259208849312a47684149837a05246ec83f51d6a08044eb85bd0b8a091c2a292cf04920c9a0a4c1bd0d5222dc87382c70586066c15082610292311c8c8420198963fc208fcb99093e01c40f3856d0a6a08dc0648bb7188a40840658231037a144c039805f0476047c9279133116e223c2008dd922ba066c7f88249021a24145a08327133a0d1469a411f9732127c11b80c9188a076c28980cb00e6017c21e8b2b08122acc1ea918b160e28cc28286450402047a1eac0cb00e231140648bb70a2610f459581e70a6a2e640de8073080645740cd8a2b09721744204902109ba2be41ea869f0d4a20ba4e4c1e70a6a26c24deca43139226f2521c0eb1485144e11b89f086b30d642894b71847628cc536895315322a7488381a7213d2db634783528f7f0eb45b846738d8e0ae46a745138ce6144c3df488d80ce069c37085791a0e2db23dece1523411256652849485ef223417682f71311049614582b51f5d00060fc87bd024a0002606c15913b500067d4800096c730fc8024b1d9f1a12f2535c0c514d51d3e2408bc68e17474c151433981923032054c0870e9e1c2c3f18fe701520ce40ef48ed954223b23a8c6e7060d0d4e86e830b0ea21db41a9497d9302008c45c417b82f61b5220ccb631d3a367217cc49f08322c82175c9a905f20bac4be42f996820be458e4c358762450476344dd835601cc03884dc9863363c3584bdf860e2f7a0d4c1a906cd30be3638ff698430c1c930830490470c2c4114be792922f9625592cc97bf25245e5cb2109723b325dfc06311b91abe33d86ae923f22042ac8f4c885f)) (q (ReplayFast.packedGroup 6 0x8a418381ee820301747d983bd075608ac037811120920402088c1af01990406114921a8193032404285cd26b6109c06491830aae000c02f81110202064c0a18315029e08a416482a112922a2c0964111800648fc8ea4101884e03248c18557000606fc065923f16c221041548be681930174094822b019a06bc822805d077a08b40648fed0ec233ca064cc210b99017625f805d020208b425c8b2f23ed017625f805d0b8a04041148237045a109c2ca81bf041a044406482df994a12e2064c8b705be0324150919485bf171493d84b90f521ff40b78a8e841b000c2e28595037e0c1497a880b02221512102cca12619040611b8461020208a492291d500263fe41d09340820308dc02e83a1208a308433d8229045a11842ca81bf1912155c82591d325121f847ff87fd0a8a040445b815d022212f42f38cae82232a3425c410188ce329475e83b681cb06fc16f810080bb08a411b8461084e06fc7d980e50006028491f80cb16c2475402e8e43135a0b7c154405d81ca000c5b080cb247e01747d98229046e118424f8427040a167c10684f702222a62106d1d5014206fc4d6820d05bf0a8418a88408223044454a8a6d0dc22a744e589530626145452f8a45171e0b7a106c9ad08f22702088d2b914da1b847e88a9d1396254c3ba905f0626418408887b1152e297c35c8ab681cb039423082371f6608a4106845b091e07cc27b448f992207b45198f871991116e6518dc503f213da106ce5119ba38340f58a331f0e3bda072c05d1f6608a40608f3f194e336c72783ad008a475c37f8d5a80bb17344068fb3045208b423080c109ce0ff41d0850b00ba01fc8f091d50f1a3a3487c8c89076e310202ec229046e010405981bf091e08343c6881b01ca017422d448fa48a4d045b8447985520a9c125830482bb05744f78d3f02b2366a233cca50979118605981ab07420332220c00300f5109e2138555037e08ac8e3869d0d46110430b85671f360faa220c22d1ead109e2aa8595037e471c213822d046e39a2213c22d0aaa471c351869d0b2a06fc7ab86d51542185c2b591f50251101e950894287d702141b343d59a1e376c10c8e74872b171441e8aa086ff3d8c582436786fe000c1b383950ece0e8600184be86cf000c02f823704764b8c61592570ffa3d9c0d383670eea06141d0810f095604ca1d0c8f9169904b611d8c9d24ae4b8c6158caf168e12c40968b4c867b0cf45de412d821e04b21bfc00306fe467c25e83a086ff000c11d8c2b06fe0f5417d92e287ab000c53b43d3a66e08ec54c437f80be08ec0018c2b07aa08dc92b83d3034e129c82681850eea1f1402f823b000630ac1ea823724ae0f4c0d384a7209a06143ba871f0f5e04445f586b506fd0f4e001823b046e495c02f8c2b034e0f541e9904d030a1dd43e28bb887ab222c5d943d39856128c253888a867b340c5f7412d834e0cf47e3812c878b24fc706438394c22a421b0c5550b910d162a685f507ee1f64220426384c63aba197c04722420e12193ceab1e8e09cc6d943238ac61b0216ec01714490b1e062922c842b3a4c6b982151c4d0abe324907a84df23ec2168b3284933e3424887a8841f05e44ed418180c623220b7ced51d9e119c76540b18162255c52b82e7153d02c60588b5f137102c617d82e51305025e80680438076010c03a8051064a15f480c807d0162379412180970b2a083c0c040979bca090c0b7823f1f063db400b81d70422050c43782c9103642dc87791b7012e15545b585ce812f13c420382dd012d05be834816f0421090e10092010d92015a100c23f0bc208d20c0c2110b3605bc11f9279229905be29d852b18ba18ca021c0b11eda075c01d823b000606ac021807b23963fbc20486f700a247041648003046e0b743138ad4808702c40d58177028a000c91f803b02de1a04021935b0b9905be001807b00a217ac621404381623db401d8003239606ac7f791c1059205dc0a2923f0d024b741f382dd008502c600b816d02de15fc0018b61247e2102021c0430162000c74b40b19eda00ec03d807d239601440588143028a470487788ab08f1010e25f80032032127c02181d723b2097c1008477097101ce3498ec51d7e1a347614043800615fc1fa803b00ea012c02680432032127c7688eb500e638cc69b8ecf1daa1584348854b04863fe46f48a89006e087c0c04243881230c45ec4201873e3b4475a80731bd238cc69b8fad043e47c48e241b795922c2207ac0f5206a43c20c5d10d02e105fe1978a410d12257c19b8343162905f642c836082d72b9c479842915dd05267998f4908d636d208fca691511041e11d91330006278c02a83b68193155c38581d2814b08ec5634093857a4d62046d171148d000e0018085846e0282041c5f50b5d01c65148db4801707b40054049819603241e9400d91522c6a005c00b0446088468b400b9c8a087c68f40038a263b442898d37001a002c00191a3011a144c11d839f00e20f946f483eb07ea00dc74c80730b260f140248ed480e3000c8d185131bd200340468513018200dc0f692af1d32002c289807100e73b341d88ec680e300340f680030a2608ec1cf8e67037e16540248ed50aaa471c34e86a3268a08b4550404984e2358a006c11f0a2638ca005c11f0a2638cc2898d37011a144c74c837d0006468c08f85130196) (ReplayFast.packedGroup 6 0xe6c1cc88ed037e19b411d819d0b86046c11d819d0b86017c2cf82d30472107c1fe832902be271c083418188be0abc1288147047606742e1805f2652108c0c08940855f051c22f805f10ea0abc18a84bb07490c560a3823b033a170c18a823920910c560a3823b055e21d40ce845f05160c5425dc56f16cd0c5643a85c30476017c55c831507fa0f3443b847d0ada3c3449788e0855f051c11d819d08be017c15784b1a6564ca45ba8219075a3572211c06500ce20945ba42af828e08ec0ce85c3055e2dd4083834d072f267c53d42af855e051c11d819d00be0a6414b83971816244c56b8a050e3629d21cbc2af1ff200440a3823b033a12c41cb88750376155c2ed8299052e2b7c25d436380be108c1b180c5122512ee02f85d489630abc0a381bb0aae176c11d819d10ea341425d84a1894a3bca157c14710ea15bc11c82af06090e5611d819d09750ca652c8912848f051c11d819d00be0e947fc80111bc6170c22f8005051612740c9831d16ea041c08d89c7122603b446041479ff2004422f805f0aae0a2c14c81bb048e19fc1948237148e378c23383b70ade12845e0839d072a15142de8146872b14ec4068847072912866bc84668653155c123867f03760a2c22f84d71ff2004c002805f05320a5c1948237148e27dc258841f188a42ec2c98829094217242a29213029a28b477944b1846e19fc5239353060a41fc254c4bf1de512860938c09132d0ca62ab824703760a2c22f84d700be08dc9229328848f06ec145845f0aae135c7fc80130022017c002819d047e0bf41b58c4516ea01a44e68399206612849274069833a167c1698069020e0cd44e388c1122e236c48c88fd1222049c32285d91e39041e52d88cc80d3067423a40079b3e08646c54005800a001c14b8db4800f155c22f8069033a08ec33f8237148e0c1400382bd01cb483435d400780d2067414b800705c20ef41db85570cfe0a2c11d845f0532097c0dd8a47060a079415580e50802164c2e48545242628b40a640e58aae039411d8db70376206405281071782491423b8a591b42112c6c84069800e0a5c03482e1052e001c64182971b660a5c22f828b000e034c0348d9f207a12a414b845f0516001c06980691b3e40f43df80c5123223ac48185770652245c11c890880d30a5c14580070aae117c06981bb048e12c426482fd047231140348b7509ae13c467d8da5138a175c0628577122d13c623a83351429135e4bd924f11c501a66408c8718ca01a463f44c990d241246cf44b18476039411b89f712763692123c247094e12c411d867f203e024c11b8a46896327d46328cfb095333dc67a830b08e9129e4bd913911c511d64c38902848f055c4fa8cfc82af08ec2e5859307ce2ea2069cdb3075a320a034c2191175001e0028297234636d2002c29719fa01a424f84d709920a6414b8db709521a3c253854f0b3e0a2c12f8d931b660fdc2fa84b10a3e02543ef87e70fd21f943ab870f0fd6189427884e701a636a49078c83005e03141d69177000e48b40028157048e47f2069c54f0bea147c3f287eb0c4a195432b862b0fbe06e46128c2306e215847cb85850b0e1f543d6847501a6466a278c40902f21ac438e8a12841b3fb440d904e80d30a5c6d982970532167c2548db70d1e13c46d7828b1b26135c26484a704be08343fa87f70e9a1e843f190dd1b16167404a85f50a3e0f94915917d1b5a20845e84007818a00bc3828711000e01a2278c1790d6211bc38e8a1889bb45f440d8fec89af0a6414b8db70516135a264c299052e36dc14584c909af180c6c944c9852e167c93282991b6e12a434784a70a9e097c264862b0fee1f8c2da85891b55132614b82991b6e167c254868f24ca129c2a7828b19fa364c6d58f7f03720dcc2c488a5081a3e5c3f38da90aba1c3c88a8c83241e2d8c81185631b6512c66c98d8b03bf1a3c2a7858b03be1f7c105c74d0eae180c10544a9852e367a253c2971b3e0a5c1128cfc894712ac26f44a18d422bea24ccc6713b232621d3c357074e0a14815448f8fd6205223cc2b51e2505ae433823b02d503de067860301ed053632592d6803f007c0a641bf8a8606fa233c0030779116e3688672884f46f45c1438b800601ba057c003015d017611d805c862b14a45914313837a34f2177c91521b10abe2e08570829b00440a6413185de04c2123c2e70ec908362a58e56837f14d4157414f8dc6299a096c0c1112504460ca85e28203155412340e5847601747b7897b0b91034601b8b94819726fc4ed8a3111a903261f0874b07b502462ad8bf880bb01742138091022204048e3800301924d6c91f8b612346032c8ea8ff301a203944a4887d0f6d04460428090820308dc04881010142000c5f341018aae024400185950166109c08081ab218e028415480ff1b1e013403d41018122109c2ab80d18006028491f8b6101960aa407291d4812302cc064805d084e0304080825f0122155c2e283bd075601bc08890490452154a048c1010b2a02cc0df91c70cfe04b404886a10d4e430408883048123471c213813d029e024487180c9238e109c09e814f012a0e2c02e812d046e024461081010046117c12f91e117c2326c92280d0829f471c096810123aa08dc3ad8304825b01740944101846e040402e82ff0251040611b80c90202171497a8595037e))) (q (q (ReplayFast.packedGroup 6 0x94400780a5005a001412f8315020e153c3478c7102b20894193835308e632cc66d830b091a0b8466a4327806a05645b743158532029467080a5000a335c7c88c708617132c8be4251851600b4756828b05323abc00780a5000a3aac65c8e9f0bea094475383e905c234c2128ce9f09ba398410d858b0b5e1f9c38787cb1a6103d65d68bab01bf3f1403640a788b2008c21c40779cbe25e4697400f801e00b4923400f814e003c77b800502b23572007c0a701be00140ac80a5051634c418580f50a9601dc1f2829904be0ef42fa800f145a27e206fc0a7061603d403b839f014a00141288cc901be351a185c02d1df200b414b807083bf1dac13940a7814e00146a38ef7005a3be40528cc904a203d403b839f01bf17d4062922d1c7a25e41148e6e814f00140528251005a0a644b780f500ee0a2c14b825f0376029c6988d5f1ab61a3c8dd8b6f1aae11c46ac8403076e120422c80150046037c0718a36814f001405280f500ee00b41458299052e097c0ef8cdf1d5a033c128896f07ca0ef4062830b062a03e40538717066e1d5c1394315945a0522185d1bb145a3cca0efc005014a0944016829912de03d41f2828b052e097c169868f03be313c66e8eab16de11c419342e1844a16240448fcd20de11320efc02d000a029407a8f9100ee100c1de83b708120d8c66b84cb0902115c22a845881eb01dc1cf83e5005a001414582991d5e041c018896f1df63d1c7a48d6102b21d4c74485f5018a1c0c07a4107853202946704077814a0a6403b8ce1020e01dc14c8f46820f0a6401681df00ee0eb47a485f5020e0a5c05282e100ee00b414c8f491df6358411280c511d5041e504823b020d03d61148e5480ef097c14b8005014a077c03b830b05163a7c254854b08e23acc07a430b86521a3c185807703be02940168299052e0eb418a8a0d05c20e5a1b1c68f07ca08941b1439586123fb21b1c5f526ea45da185c32900ee029401680050516332465c868f0bea0d8c3ef875704e60c24185923319650d8e1f2851f044a31c2194c005051600b475680cf014a337c0188077075a3be419481df04be0d8c07c87170eae09cc19b8ad686c701dc194861d005a029466f83ad17750ca603b81df014a00b414c829719be0eb418a8a0d05c2246c0628d5e862b1f1c5034077805a3d140528cdd00ee077c1f2800505160a6414b825f05a60c542388ef71aba0c9e75586030d1e31342a7822522ee1c1c38687110eae1fac3f48327175e18947e6851f061e191436e86690b0a46fa18ac0050062153c0ef828b04be3aac5b7868f1ded003e34786030c561fd400787f6840f033c40f41df85320c546b08315051634c418a8d47005a0a5c03883151a8e081c01683e504be346411487bb03bd081e0528c71005a0a5c03880051aba0f942b181f30d1e17d47c787d70fb6003e3ab87e304e60cd428f40098bea06e41b880470ac208a4737858b00121cc43af8207001d0c56016829912de0f9405280050516097c01a81592652332474f8ef91df63bdc06281b9019e180c2fa82c71c7a0c54776856104522d4c737837100110c567bb93530556102c41642af8c061c8a128c035006231c20efc1df1a49091e9c0815924ce3bea0dfc1ad02e1060e2a78ef883033c7c73d8b6d1aa5055e0ac8035019e180c1858fc901f103d632c80f4814b055c1d080a502ae483c0e5858e82bf04bc1d94157825e051e1d98086825f00f402887ab01cb000c03a40a581420da4016803d03aa14ac043800300ea0134025819b0afa0c940dd87ed1385021e0508069846e01f2016c0690aae00141458299052e3fe48d1845f002200b4052819d01ca33246598c71010e08644ed903d025e39344ae830b04e6239c3ae8433223504be10c8abb061632e2072c00500d2468c664815918e1029611d867f05c208dc5238de3014a039463a40a5999232cc4ed821918e101a614b855700d204bc7fc8013028e2a14052819d02ae17342d687d282af0a5c2ab8069025e3fe4008845f02f22a140af928502ae22da0afc069052e05e43508ff90022117c54288770bf2055e6f18234828f164c34b85030b9d04be14b8069014a155c14c81bb08be3fe4008801502f214041fe8af3150a067402f812f0b7617e42fd88b9028e4ca40ab83631eba29d20abcbcd033a378c4318183037d051e0ce84bf16ea12ac74082191ab104be92785c9047e26542c040a580d2017c14b82e080d301a40ce845f0476051c2ab82371ff2004436d805f05320a5c5238de3203e08ec2ab85cb0b2606ec40c80a5076e0ef41f38bc114b22f22034c06908be017c097823b096104be7fc801103760a2c2ab845f028e129c034805f02ae172c2c99285046e291c6f1901f097e04ba0abc557028e172c2c9859122663fe4008806908be017c1d583a5047e0dac44c839880d3051c2ab845f02be3fe40088069250a08dc5238de3203e055a034c55702be051c2e5859303760a2c22f84d7000a08fc20f82fd00d22dd20afc45f028e155c14581bb0476129c4fa8d4708ea2dd419a8106828f117c15781470bf217ec307815f030222c41238fd2830306ec2ab81470b7608ec0ce818108be0abc12885c3023617ec2fc860f02be0e540dfc4950941057e0a385f9055e17ec307845f04a208ec0ce81810a6a16ec7fc80110aae0a2c14c82970376) (ReplayFast.packedGroup 6 0x4ec50b84ff068204e424f812917ee326c610844512b22dda09cc5770dc2199c86980ab0a2a49245fb86b916ae2cd40aa84c724c2112c09c8b7682cf15dc145413b89ce1b8411d80911792285c27f834102ce04ec5fb428b8bba434c3218bf284f708ec5fc420384762fe413682731062080a139c1a71351080e4d48bb104da4c143ba88030e92061457a80670af222342158b550406076c5f18bf3038a2cd45b3841f1fda2e3c5fd89a91762130c5ab42718daa19e452a426d846e2e4a128cddd0c5209c4435413982720c42119c2330ffd047e544811f078907a612881e903ee396a119c23303d207dc68e42519c4a07c46e642339a1e07c468040f99d5607b4717402d874201f40ce83b101420dac0168fcf217624b2016c3a100fa06741d883250afa028401682fd000a0dac1b484ad045a42ec11580f909a230ec36a89c30336122c7c040f9874201f40ce802d000a12b4050836b045a17f41d8858e81af343c46b8dfe805b028411b807d076242ec050836901f200b4119819b198a0c0a016c02d01420da407c817106d60c9403e819d01ae15f412889dd0daa08bc268819b16320aec26c8f8084a301f4050836b06d203e428d803d04a20674256819d0bfa24b2128c0a106d203e428d803d06d600b4192807d033a035c2be822b033600340ce8a6306d617f418182bf04a2134436a425196e610bc86c937f04a2422c8f44251885e4dfc34f863681f301f40ce832501420dac12889c3080614ac2cb859d01f217f4135c4ad1259035e2048250809301248ec402d897e028401d922706d6000c016819d032a035c25c900d081230cc7f582519f9e24a2123d2130625082e8a68210840f477c002836e83bf09ec6d941dd94ee238421b8a988373069c524418984d609b46db41838d96424a0c0ccf304761f4a0acc19f24b5055e88f8cea82930da41834123868e03ac6cf41218c5e18c42a241138c363012083c2a7000a0a8a07cc0051f9503de5b28a8081eb085c8a340f380060672067c0cf01e6380c1118f1681e7087c1128e28819f34448bc8d74814f03d474a82191ae90296002904a8147000c97a4089919e23bc4ed408388ca30546f54081935201ae49c80f11285019632d8db6808f27f47ce40458d3e1a9444d4031809e47340019012805b02841b4851a801f00145264009921e019403388c2800b09440528603001200140838031019e06e4007802d0532097c4b780811abe05647a280830112055c07c8e870e2e1bb40228f1f06e2011c2b091730dd61ccc20583c30b663ca2022c00500120564083803104be094406780f90e321c0405282af055600b47bb8e53018a01140f9806a811300b4040825f000a003c12881070012029414c8f45040e3cec6af81590062033c0dc82971fd2052404480f31e3e029c2408f2906e62f1c69180c51ca6028c02286f281e7097c6af8fe9029202242358f45040e314c62881590062033c0dc8371008e0cbc37c86ef0dea1d743c085b7175e09cc8b980f30a7a044c186841102461cb2044c67d01120c2c7944083805a020408383ad1e890206016829912de09440528009020e003c002829704be02040418d59040e3572041c68f02b208941938353024211c423788211e460c2c740408180120294347802d053225bc128800f000a0a5c12f80811aba0564112832706a6048480e8e051d0a0c2c793408180120294016829912de0944083800f000a097c07b80811a4a1e8c2c5820b0fbe020a040c68f0062033c0ac82251f220c9c1a984731cfe3a0c0408e7d02430fc417040818c0606e426580a70302020423b845908ae008c29d83e0810315841b8832f070a02043c0858307c1029e24080a681ef00b414c896f01ee097c00280a500120894347825102b2077c1848603020e00c406781b9001e0a2c26e8229024201142b181f3243221243a181dd0f9e02045a24121906e0b8472440f780120294016829912de09443018005020e06e4007829704be0b4c07b84732702356c1858d5506e6162409087310dfa041c11491d71a3104862b085631aa61d3c68c40f78d1e180c01880cf03722dbc07b862b12c604843fa87f7183a306c3ab87e3175e09cc18783350306355c1858d5506e616242d787330be60c6c2af85630565060e3d0860303720dd40c490f7098245f46aa85890b5e1ccc2f9831b0ac60d6a052c02d053202947a440f58436089469640a5814a0024083800f005a0a6435f8d61044a21ca052c02d053203040048005020e094400780311e8e35840ac822510463a2411486bf0c3228ba004c00905323bea004c3151dee029412f8005001e09440838d47005a060c1cb86030062033c14c82071de620442fa82c71c7a00241b18eed1dea0ca423589791de239bc240830b178d029601688111dee0fa4016818304a2180c12f8005014a03b431587fb0f3a041c6a38399072d02961f4825f000a02940078251020e351c0168183072e056c77a803105320a5c07b8c0b048e3bdc0c180c50bea41c407a82c71cde0edc71e830b090239c21f4c689000a003c6a3815b1dea054c2874399818a17d42214397805a3be21b1c54f0062139c239868d07e61ac407b8a8717ba018411d892686530014083803104a2033c052825f0e4603e415587191eee1bc471e918508350c569938107805a029466f80a51992)) (q (ReplayFast.packedGroup 6 0x43e405581d105a600a45989280811737fc6e98df71bf2022c647409b813602744ed41118b860444354813f03661aca09fc5c302221aa405b4111860212fc0888593060216f429d852b002e26840c041118602049c9ad86a9063214a42e2855705ea08ec3fe8651094a1fe409f8111054104fe21882e8822319441628129027e445c08881808633049c9ad801706324d6c17a8126863340243fe43018602000c1db84b9024e4d6c24382f5a41a252214bc2f51649049e14b86a917ca02dc5f286a9024e16f400b85c50a0a000c23384b91cba01fc1f88028824f0c64093899886331aa4093829706020c62093cd37097e1aa41e1829709720f241e288190052049c00183f1945a1e921f4c003070e0eda093c05d0d423c2428480170d4e1aa403f879b23c200649068b2f024e19448bf8905007e2fb21e4c461052e1aa40d943c5863227d216fca111196276a14bc2970b7216fc00b86a105be21da14bcecd0b7216fc00b86a1052e21da1e1c43f07533b341d48ed0876b2a2c1ccc22918890e5e3a2807f1b3109e603f8745135e366213bc27904ee36da1c5c5fb049100be0178549075a29aa1c2c86d1d9d00264878009177e2532071c0e324dd0e0612a861504b10dfe1a189d48277097c09d887c86eb262455c8c1686e72a742798a8e85070a041418db6842f085c4d24345969e1cdc1a2437192021a8c456813882bb3dac0ae426384fa098a1b1c87d05522e245a0435b9b3e4d0420343539f0e26ea0dbc1b715e90ce67a98f550a9e1122197c807095e42f2194c381228d0c9e35186d4811744fc206808b0f050bd617082f512790c7e1bf8ad882bb0574508431b897204a218ac5f910a5032683980c902790c461698c5d13e10c3e34f86a50da90c363718679204a3edc06486d4820b1784371806d020a124a0b0c7210e4a1ca43898160861713544be4301800604a2020c07f00810be644383c885eb03b4078897285c303b407789e4858f017c24f83bc857f012c02684f4856f28fc53d833f14c902064de8080856731e4633822118dd0abe00b8edc854f1b542d88980806700cc98b42a391a225c449b4299935a42fc0bf426f84de2c9a13dc67b063e095e11686d483834c744324149846e0a3c183413f867204a208ac60d038214ac31885590292470441c825b04ae008c08a813f04f608440bc8505095a26bc5f28bcb0ca24b9c0b5428b893e323213dc1c10c620524183813f8c1a096c09f91c1037d097624f92db0955052683a81c10c62183412e827b0f1641d40e0863102920adc11588a684f7050c83a81c10c62183412e895b1841097662e8bdf047e08a408b87a90afa09620e0c60d04f61b8c1458505244218e462e8293038241d4125920b0ffa189c7728ae68383183413d86e3051618e414981c10bb61a7c36a922121660a64151825d0dc61a7c36a8651150a14147db823524160be425c8afd18b50a8e00a801d00ea045a14cc2c30ada079c00e88b485171abc8e0817884f748844aa40438d461a742aa80c90daa010c306826c808709ec34e86a301921b5414586a902f2155433f8237060e010c4a5428b8d52379434e86a301921b542aa838b04da183413dc69d0d46032436a855510ee08b485b86a902f2075c6f28f6d04da08c42f5862f20c609ec0d6830306dd09ee18082d514de289c49640c981920a2c354827b1bca1b4459c874712510a2e3548de502f2181c368801721ce223c3c590b725461aa4200427b8d520a6430386d1002e1a740d5817704f616f409c84b3185a100213dc6a9035605e402e829921de3db413d80c90aaa2ce42e5828b05460a9c42684be854f125c1c7805112150a8e59c81d70d5212e48c6902715cd059e0b38a468533181c00b86a9100a1464561864d20f205e213dc01704f615542de8297994a2c8213dc0c90c0e005c2aa86a9230609ec2b58ac30a8a05e40eb828b052e0e4c1c78180852f1e1c7779112851737947858179002e43ec845427b893e0ecc25540c98c0e1b4400b85550b72053c65280170b72170c2aa869d0d5212e40648017100a1f241da81911f35032611d80c915720ecc3e94273802e176a136c0171085080e51683c683ff18bc318885083c323cc56c8437160906d602981e6836702dc25f416793260c120aacbb1179210cc495413b801a18ea09cc5550d4616f461341278c1e11fc8088483099a1b52048ca5900532a3c57a826d040609ec0488bfd0686169c0938be30bb200a45fd41278006107c2f583bf024e481450b412793520bd43e287790f261dbc5fe85a702a6410c5fb883515222f2404f83fa815706ac00192bc8123080c00192ed04da0d744a8823b15ea080c13d82730dd21ddc3f7877510061a24370800301222fec2bb81390156127c094830525b626a450b8be3068217642fb859f0d62127c0948ba31b3e049c66740ab84da08ec57a827b0d120d744a882730dd21dd440187770fde2fec2bb87490dc2199c86980ab142e1af431f86410bee168c2d089a9113a04ec3e787330e861fd431581c523ca07840ff413b836606d40ff41398aee0d744a882730dc2177425c866721a604a435e86430c7e190418385f7112a225c12f85a30b42149a048c26d15ea080c13d8003208a2fec273835d12a208ec13986e90ee21da43bc876f0eea200c001816708ee4bac4d480911792) (q (ReplayFast.packedGroup 6 0x412c11d85cd00d6206402e810305e621f483a807e80d708dc055809d0006029402e823b011a17142de80930d4e0edc82282471fe2291c00c8029139e01fc1ad8d9f268203bc0354093813a024c715808d0b8a000c02e823b148e0cb490983b6865b08ec04e80931c56000c02e8a47011a16f42e28017060e0c140f28545029a28b4233408d80060ef404e805d01260294046809d012602ac1838019065a12e45978003014a47848bf8029145a0f9c327432d813a01741968307003208ec3538166865b027400183bd0d4219e436680ab014a017427784b9165e1bec595408d8476327c046414980064c0204ec0ab065a052411d809d101a024c00183bd076e4e54048432d8a16052600180a505a601741de849f046e4674609928115ca056c33a81f91be9024e00183bd065a005c34e86a30aaa052404985bd06ce0dce11b8306812708ec0494149865a1aa434e86a30006017411d814915c608dc0b34149802e052434e86a30aaa16f41b3830325ea44621b3c0191ce50cb62aa823b24fd0c8600b8d26862b2c8476641018aaa04042e4430d8ce20cb2173c2e71dc1049e35581270d590b7e16f842f086109961f285cd0ded094618683b281e70944079827d04c90c3601883b6832b065452542ef87f60e0a168c55721fd0b2629c842a857f13bc8ce92448193139c1f2918906e60afc37281ad0192188451982c9040e41a40bb814113023bbc8ea83ec8593139c0bc9188857f2a3c8c4837309d22a5c0a28519061a06ac059819b12a629b454d887106662a54242811d05450ace1b580a085471ff41828ecc85132e1c66d427b884608d2108c68f06a906260c4887e83fb4ddc140937a83d33f8c1dc8ecc83770894606402f9c623b0465e802f1d8501b618a806c8333098c74d41978dca09ea07ac55101e9060e3628182832b09dc20c41158b32065a02bc005080d010e02181148073065402b401f833200e200ec01d003d06360eb829b00fe18dc02184b9180e0c1c11b81150606047416886e51f6e43bc11484ad097e4b9c11c8db110f2102484583e307ce283a0bdc027064103f60dd891e8153086c05440e983d20a2203ac0fd246d015e0c689d08073063c5154031a3460acc050817b0062047c01c837502f600c407491a3056617e401d80030afa015c2ca8325042217ec001803b00ea013401880a103fa25243fe824b059107f601d8075057e15f4050908d151e12e48b5816f0542120c556417b856603a48d180a102f6468c15980a1023e00e4001857d07620dd415980e923462b0405082a312a2076c00191a300be069457a8b9317f6454c3ba874903fa07141548b34854717ec2fc82a305de0d9c4ba840105ed0dd601c8003056608fa1b3c5fb0bf2183c22e844121b100e65c082b3047e017401c8b6707d500e61b382b3047e08c401882b30142468c07480390a2e0a8c0144367856608fc02e80e906ce00c4118803907d622cc28b87f301210d9e11f80a116ce0d9a159c4bf01d2000c11c80b685471e9496081f726790996133827f1aed05ee43e82a9148904d61a5885c81e736dc757826504a103a6074929d026a02840798068826b03a425f800302f503a6151823b01d201f48d183b1033a047c09a85550b9e164c1ba42a38b8617ec2fc845084e70a8c23e8437221103a6074823104e617ec5c242738d52203489640e9806205e48f9822904e6367c6a3921101d109ce6ea896313b503a60748ef482f707bc11f4135897e005c34e86a30d5215541d88003033a47cc08f817b0c5e09cc59c813507ce2a0a139c0170b7209cc159417b8aaa05ec2f08944888313342418876887f224c53b44399362041a219c8ad158510c655388f6885f10bc16f409b813623d404f88d2885f026c04f88e4885728e45754423845a084433b86d4861b08fc2f0830c8837227c0724411a0964224358440d8dca301484286aa8817252476642b3961e12e2049c093250d088e15984990446087c6684407807a04a21fdc4f916222a421f9cb5908050fc620084030222142a01cc4b307d500d601c8d09006a35f21ead0e51e35084e4008bc8841f2b3c11d88e882b739d41ea8213043e34aa074c0e909ce056c10743c987d643a21e2c32524e22c821e1ca1501da2bfa18dc02d1c850c6615f80e482330c6408c8e248633088446342f9808a4582072c0e500f509b601e9015009e11020f7c6e5002e04ac2f580b70aaa1a747ab81bd02022a8450f90ba837b164c20f412b846e04ac2e2892882570c9c0de8ffd031e08dc00b8191025616f40f78319016e0be4368826d0c1618bc82582d71d9a12e424e83b11a26218217cc6e51ffa064409585bd016e1a7400b818f03de04440c68c5d046a2a8418d91a3064a47547ff878b09723b3456982f8864f08dc8744319846e06f43728ffd031e064424f86b30632155405b4319802e04ac2de80b70d3a0c645508b208633127c1368b210c16373a0dec237064e06f42de8928837b24a41188229037a1b942e283c30a8a20f445490a1003600741e283690d5a25ec18c8052878b1b9411883c302221ab21e1c8ad111d0c9e2b4856d116e25b417a823722660c9c05b8f890d010c9e11b856f18b10c6627f850502a10bd634e8326858b05e463a8a10827f0dac11f409d833a000c11d82370a3a1004406924f0a62119c1db8ac3093e) (ReplayFast.packedGroup 6 0x12fc25c8f8d070e43f406684090b820e2a066c0cd21220fd457340cd85ee253a05fc22f022d01ce03d908300e601ec00b9227045e02fc42d91df083901ee01481d100f601cc11c80bf045609aa03dc1d1060e0a3416583051b6200a41658229095a102437b8ae680e706b491380cd002e0a8c37286e706d609ec0cd88a71b1e05040398acb21f501ce8ef863704ca01cc03d80b7101a0bcc593407388121e7c313807315d90a8e0d68207240206b400b8029031a09ec618819b1b1e050425f84b9070e0e3c37b840921f61e44067816a84f7122425c407b873e12fc1cf8129007601ec02880ae84f3170c00f802903de21a2033d08300cd036e06d84e31ff5012e072804d0096006c0438003201a13d41e28b210c421b445688dc684e7021c00191d882931b9c0a44247803e02da10ccd7d08e238420dbc6270cbe209a0cec03b0f360392019c0330399019e03f806682cf18e4845860b092902ae055886082b7006c00980e482ab26dc03089368297324c675905118e501c60388ef8827b15448854131800a0c1a073c3851b3102ce0738f9a81572bfc17d90bc814b2f6c20780db08dd028e41d8ecc81230bf421c408ba4062592040c029025101e647a88bf066623c2037cd691a160c8c68d40678c4602046db40298156019c014807d097e0eac05284ab231a08a426f8a7680cf01bc0338079005238d451983cd07fa00a403e85fb0116170c0528c45036e0862045c5df005201f411c90bb0b82005c2dd90c1014a0c1c93e808b16ce137c7f680a3097a12240bd408ba17617042dd85df2182402482381e5057621d430983c71b9d019e20f80790bf601bc2e1802905a6167c71a8067177a022c0488d95034a0d0c18289930cda42e43f88bb0812308e403c408b80521d64052808a80cf00a43ac80670af642e2033c02900de01e42e183cb1c6a024411c87591b2a0d0c059842d00ce2312059c9a700cf019c6674091805201f203cc02921d2107c01481dd03c243a403780a50b260f341fe813d00fa01e4294852d0b8a02441b58369017e42ec920819b016609cc13c40b38bd641a45118dc3057a0f72048c029047d01e61fe8593005217240988869014a1b945628f5f0d5a46b490990ba80df00a429185fb014a00a4291818102c201bc8a2913902aa01e4045c4bf00fa128a03cc5df0052005c20f923b045e2b0c210805b1eee08e46f18993022a066c185807d16622a8c6d881b080df12ac01485230302177c37185bf0b720584052806f00f2022c04882dd096e137a048c41f048e1ef2045c5bf0b721b8c00b8679218212fc11c82a280df00a429181810bbe1b8c2df85b902c2029400b801100de19e455090a1096a01f426f406f8026060434b841e805300a4037823b00ba007c11b827b148e02940508091116e17341f287f307fa4d4c057904915b2056c33a8a7703f2022a048c23b00ba08dc13d86c70d96059a014c01f046e028413d823b00ba291c182802926a60ad4052819c805308ec02e801f046e09ec523830501820284052806f0052097c04890a9248a12fc3cc4091856a017411d919d063a4d9c0a586d90b9900a611d805d046e09ec52382ff057a00a417a8aae805302cc0d380b3003e08dc052823b00ba09ec52382ff056a01bc4f68d9f0c760284048851706ae25cc1708028816701fc037c23701660284037427b846e028497680a5003e08dc11880a104f64d042f5823b24ae32bc1a0831e84f7007c11b85eb014a028402e823b04f647fc18f427b803e29da0d3c46f0051067602e9205188a069c4bd92452652067456c41a780ba48142e6900f208a01ac994847d1de904f605280ab002e077487481e1047e107c05f90bb201e17ac1b5836907fa164c1e8813d010e0eac0d3847d04f31bec10cc229194d04f62e28371048e04f4562827a834f431c0cec93b02b5058621f823b116505762f7881c8207001411140a78206029c6a8414d9cc608646994149845a17f2098c017217610541b84103814e1f72077c3071d9903ae0d3841322a5038e0308347026203ac0b040af873e02bc03e83a4815f08ec1d2839f21760f22055c01f0339028e2cd8b7e813b2ac477940938cd63b32046cd45044a3b12035cc13241226b200fc08d003e01ac049809d07fa028c2808685046e304c4f88eb4814702ac1f8409d8476023404986cb0d9a000c0358129253a007c51683c70146027420040a3800608ec046809300d61b1436582d10d0a4bfc00182371826485c27b8ef48127000c03581290126028c0019045145a1382051c0930006007c1db806b0252023411d929d101a4e5420084b9070e027696e80af0356478404840938006007c0358129011a0ff48228a2d09ca02ac285408d812608dc04640938292007a046c06b000604a403583010972007c2de85c5002e023404e80a301260e342a2883d0ffa053403f8a5905d5028e0018a2c813b000c516806b060202340b780288127007c2de85c5014625fa046c06b060212e400f85bd0b8a005c02e823b12021a8c1b3807f0c7209e4305860d1fbe27ac7c68d9f05aa3afc75d84690051007e00f823b00060ef41db90c5250d007e0358003025208ec25c83e923ee08ec2e6806b011a4d6c180881900060174049877d242e00a459882bf01c6007c03a40938476155c8f185cb0b2627c40bc815c811b))))) (q (q (q (ReplayFast.packedGroup 6 0x268c0dc8133021a21545a88229059d04f604981bd1292092409e8bd8837b024c0de8b43037a024c526823b0c6e25aa0dec06701f607ca0d4c06701f608ec17681a903e62e820d4c23b05da127c049805f0d122e7c969898d037a0a920d1d0830352019c07d81a303e7141493c41a38476024c4d781a50352127c0d181bd9702019c1d883f3081106a65c083b1217605aa093c7871d99024e09390830126127c03690830476069409381bd09721ea420281a3959a2c1c57a8b0922a61dd440181a280db019c03641a38c3a08f45594127824e420c0de81f30f521ff2093c1a3037a07cc3d48b81210608ec033805f04920b448f7852b064a049c97586d70f1e0bb44d181a90eea06140dc8b5085a3019c31342a5834a263c5cf82e71691068e11d801703e6127c19281bd0f52420c3fe8067054a03942e8805103450a9601e862684eb019c21e424980ce215a10cc06715f907ce59084b91702019c1d9812f15f906f6841822900ce09b40de84ad0127424404941bd84da08ec8418b81064a08bc114823100ce0ec421089f110aa05ac20484030f1e2d645db41a3a2ea126a0c1c06722e905fe03384ac82df019c5a5818082cf019c5a5413d8dc6049e11d806717fd037e03380de821300143a841019f4e04f439d8525091d03f601d80e481e7422c07e40db80760c62044c089097e036a044c2790111036e0448279015e005c01485bd0d3a019c35190bb01e6036c0808aa1149e0afa079c067064d036e00b802901b617a409040db802e059c17482be811302bc1288ba880cf02240338250811312fc0f94067821203cc03380db011200a41d8811702d608ec093850f21060bb40d284e7200617e42fd8877172e19b41bf8647126e2fbc2148bd8824f036c0798067228a00a404481090762045c8d58bc10476084c5e9877f02de07ec4c440f3805204249a980f3022d042604480310212177c06d8089005217ec0bf856f208e3ddc43182390452121c12485c1022a049c039806b029f4ca44c58eb4824f411c2b780290bf63ddc12485570b82005c431843301b608e4654887d029e049a0bfc029022d04262fd80290112045c06d8067228a0e242ef8017083e3ddc11485930866173c2ab817f04be21f4179826100e646741618109130105fe03380db0b26173c2ab80890052045c7bb8239024e485c0a782a1049632a40398c12829f00a42c985cf0aae2524600412781b6164c2e785571eee08e4044823b1536049c6548a44824f00a403980cb06a6321206dc017005216fc37185b901b6177c079811700b6484c85040f38062022206dc0890052036c018811681b702242df9003242621da044c0db011203cc0148311062903ce04481f300ce17e40798127227200a484180db002e17ec8d1814f150a16b421982a910fa028a0a7c12703e608ec07990872025049e1de81f281e707cc03391390052036c093408981b607cc033802901e644e40448127873a01440944089805204a48d181f300ce036c07991450052049c2aa80890a1e0bbc052827513ce28ec10c82a88113019c11d80291e2a28842878088824f07cc03380f3037a173a079c1f300ce08ec2fc8017005216fc371814f01e60e24614883d1152049c04091a3054209845a082df20b903ce2fc814f0dc6036c0f98067005204a4028839d0a6a15ac45b8271014a05fa06dc1f3002e0e3406d85f9107d036e0f983870052019c8a291ab01e6143c17780db030608e41b14183a28a08ec0148183011228ec60981a3081e16cc50e408988da02246a541a39476304c1d1840e8307086409440db83e6019c2879145002e155c2e78593030611bc207803f01b5060e2ab85cf0b2605fe1f38bc881e703cc8d1808081e707cc0339145005246ac07982a904763a5a079c029210607cc0339145235603cc43e8ba5081503ce014908303e6019c8a291ab070e0e3c11d8879002e0ef4109894900422f5a033c5fb0b76170c2e08017005209441528067047215bc189818302fe252475a40678b820a942fd85f90b8614fc1288029022e0ec407988a910ea2a340e98b211d9a1444033894881e709440148117076216ec2e0823b002e0a942fd85f90b8614fc0e982d1071a2a842a286131d2e03cc0d142d184a200a408b83b10b820a942fd85f90b8614fc0e9839f05a203cc41d908e85a308ec0148251022e0ec474b42a584a217ec2fc85c1047600a41688117076247bc16e88a9115a3a5c15242dd847617041688029022e09441d891ef0b8646ac74b82a885a309442fd85f90b76170400b80290ade0c4c7bb85450922182415091e3020d086611d9083201907ce11d80290d65076e1e58bbc828f30ec3c7413f827e08640a381f903d9051e6708c8308e2336209fc1db005a11bc41081ed207608c40278de3028e15bc7de8b630c762d042bd857703962ca4001813f0daa13342be88b8827f000c09f4147805a051a0f6cb9b1e71076e0ed81f305a24de416e81ed05c236ca09ec2210d1e04f2170c4711e710b760f681eb005a3372168c1db023d07ce6f48219005a32440f98e0c843308647044297852e367a051c94901450afe25284bd1d990a8e112814c84f7196c54d42659466169c54e40cd93aa0d0c93540bf8d0e041a03dc5750af22a6a039d22725da489c039823f00f6045c7bb81e5045209ec05f8d8f0bc2) (ReplayFast.packedGroup 6 0x2b12097c067101a1b9445440fb805203be09480eb805200c419640e7988a08f2060c9ab152635b204dc09b14222bac04c80c081ab019c18c80670b9a0326033802903de0812062c067253902e60338204813f0ec485d408ba1760b42032c0651b3101e6037823900ce069c572406f80ce03ec0108093022e0ef41db8bc1047208a4039806f09ce10f485f8b09160e2bd4566861d061a2afa037c40901ce084a010c0211af2019c52883bd076604bc0378ecd04324242037c0671af20de459040219af2019c52880a1077604c4169837900420e7c183825f18fa0df403385ed164201e426f8a9b00de022c0628c9319d20d14675408b813e06ac07581c880f32c8403385ed0452372c0a5808b017201e410740b99b960314685815f1ad100862ef801d01fa0ef405c81670d8e177c00e84b9078e0e1c91480208173059c36385df003a035405c83c70043008451640b98172059c371850f05de019c2ef801d17e22c846b38f5307ee268c07e8a8119ce018406440d5a3c202e60b386e70dc6177c06a8013004602e418a85ad070e02541ec801300ce21e459084b9234a2dec5c88b7b0a0e479c002829b038e0ce206ac1670dce1b1c2ef801d067a252406a803b0406177c00e833d02ce1b9c5f880ee81ab177c00e833d02ce1b9c363802b21ea035497383c701df2c8407740b38dc63f3a04bc30115cd005e00b80b28003000404b41db8002076a1adc00107850d5e000841c82eb00040ba415580020552025c017009502ae00080aa80f3000403c408b8002022a090c017024109ae000826a86a7000485c409b8002026a0f7c00103dd0cbe000832e81ef000407b42a7802e0a9a021c001008509be000826e820b005c0824139802e04e20ffc01703fd06ce00081b2868700045ff40cb8002032a0f0c00103c10cf600b90fa867700046ca42f780020bda100c0010401090e00082428667005c476432d80021aca0d0c0010341084e0008212864f0004367432580023a5a191c00106c90c7e0008ede863b000449843198002148a18ac0171dc50c4e000837a8617000457f41dd80020772180c00114050bfe0008adc85eb00043ac42f3800221a2004c00100110bb6000892885d7005c4ff42e9800229ba173c00114290b86000857c85bf000440342dd8002305a16dc01715410b460008860858b000471a42a580020dda14bc0011259008600b8020851300045ba423f802e49c211ec00121d108ee00090b4846f000485e42278002213a111c001202d088600b883c840b000411f41b1800206c20f9c00111f500ae00b802a8393000446f41af800223720d5c00111b1068e00088f2833f000449a4169800224ca0b2c00112390326000892281830004492409f800222f2042c00111fd007e000892a803300044624003926e000600183730001000e00080050031000611b8165003e0e7c0d189530356272c0cf8a3304762a6400180c126c229b437090ab0ef21cac0d78a81013e03242d480851a8635c40008168835f059400f9247034606ac4e59361035d06f64f89280835f29b44a98a8f07822a6a0b2c1a30356272c4a98a33000608ec54c88b314ee0f4c7e081af26c229b4855900f0ef22a5c39581bd02ca03b454741bd8476068c4598a7707a6403c54b81ab139613b454741b99ed248020d5c1ab00064af20c2c185097106a677b81fb1991068e28981a300062bc20d1c0030252068c00f84be8347068c0d3c2290879068e11d8b0503463b9c0d2c577160d068e11d818783922c120c2c1e70ca22112005c00b104d00060008c7880fb000c03e417b85120b1209ec06701f5049e8bd8126826745ec1cb40c398ee089467740b7830e030c41540b5976a2ec42758bbc80eb01fc14b405d80523224033805d00ea16540ee8c1704f20d8405b40758052019c5b3841c80bb08ec0018133003201d400f805d19122a645b3933714ed01d603a80b5021b0434110821f1abd043670782251a1102d600c81330006171a03ac0190266000c03a8205146501d600c81330c4e08dc0018991025100669ac80290266000c97a904500ea0aac17e817b021a00647f680b514650436001823b018249144138223075a4d0454c89471c8a38048cc810c803308ec17e8a4700322b92099c00325ea411403a823b02663ddc09e82b5005208a418e84ad160a0bf49228029095a3bdc2fa8cd11c02057e0fc8a32827b000c97a81331eee411411b8075045204a41f7824b000604a411d84bf003e12b45829091248a3d82099c003076e04cc00192f5208a01d485d823b063e32bc09e834d06820cf49ad9256827b000c90b835714ed04ce11490bb005212b411d8003076e0c7a05ac003208a4bd4182817b005201d44cd866526820fdc20189d6805f00bc69a40858682027c1134003810a02d40018be4816b02d49ad89f0816b08dc00180b513e20afa05ac0b5074227c41d440b587d602d427e8133217604bc001898b259a000c6eb927d05b62a22099d0bb00a2039401d841f0bd6000c369823b0062173440687f31586069a086d33320b1024e049810d21062522086d083021a3b340498b8102be19ac9558ba5067621c40e28de6821b420c5c083b12176024c4a4810d0476068c0498a4d00ce0c940a38854821b08ec0d281a3035204f43298775030a024c526806722ea127c02f89490492)) (q (ReplayFast.packedGroup 6 0x140338afd051100be0128c3f000a12ac25f82ab04be00241f280670bda055c0688c73192633ac0178037042e092c7f68cb4805f00241f280670bda055c0688c73192633ac65d8f95006e2e5410b87350a4a32d43ab83950489009603a81670dce00bc01283070f52027203ac02500ea019c17a807d133619949a08225058902764a482be804b02dc01280df00ea027403a802f02ce1b9c1838261163a3e3405140b78c6e02ce03380b2804b04f40178009056a02dc012835304de0bd49a982f10c6e02e427f8785057d009600485df004a18da05bc0df005e0ad409e807500ce08a411c84ad053226bc75a409d84de019c1a981db058a187c0674075827a01f400480672112074c7be91df01be14ac0088013013a1b9c0a4816704de24343c79033074e01d204ec131027a01f408b82292112037c11c8299029d00be05b807d018e0c0c004802f0732178417a809d004a485c37381db067e0cea017c0c7060600240338c8905ea177c0b380250dce0b5406a82b7005d035665f8eb5075a37bc31b8f2a818f0c0c137839900fa322452240b7860601f47d7811680eb046c03a409780ce02b2036c68f191500260979313012e019c6918239134603dc06a830701aa02dc5c580a10012284409e806d2516198c66440b7860a0352004c23915ce03540988067001202b611484ac8013268c0048b8b01aa0b4c0a98341054a1de4056813101424d02056c715035e02b407b80c68013268c06a82d304722e2c004802102ca2f1453e86df00c22b841a080b70ea9002606a830704be04c40508009025a047404b841e825b29cc09681ae823b025c0338ba7178a15ec6778c7719ca16ac64b40d180ce17b46758c7319c6324c2c480d081ab08e406a410580be018a06ac0d500be04d403140d5820a045c09a83b7023a035403c4135971a04be04b80671a45041604b841f0301025e0978021020a025c56c412f820a05aa084c1b1083504160978105224604d4002823900ce0bdc21e4105825e04140848166820b008403e8067020a27c465f8857001104d609785b3004208e403e81310452045a097c067025e05fc2d9822900421cbc0b0412f80ce01f401085b3095902468688090825722d417e88ae824f33240fc8ef680df27c4037411d9eee045a07ac013231502561db8bcf071e00aa000c001047a02540c683bc812b075c000835700a608a4135409385da014c61d826a8003000414d827280c732fc049807d00c6014c3138095004205aa04ac0530c4e061c769406380a60f947698095023e34dc03182291ccd018e6f480371da217d42ff80f500c6085c3ef874d1fce0cc475a40959da23b4c6f4839f068a34da049ccbf23463b4c0498e67007a075476885470bea025412482751a6e451c3ef874d041102568d18ed31da217d40498e67160a086c75a4093807a01f469b91a31da63b442fa809314022c12049c8570306024c010809505fe05aa04ac4031f7202541758bca81ff0bf47c6824d0f72047432881ad01fe08bc0cd8141028a27ec948823e820b041418c4111897e0cb2082c6e702dd03ee0fc8e5081df0b4c09f40eb86364d0206cc05316f1035609e810481a7014c61840c982963012062c61b031102e60339278816b014c3e340a580a63eda04ec0670bf9022602986e51f6d020e0988c9e8103019c2294063843a0ca202ec0d510bd015612e8b2080a7015407d805300ce0314123405580a6019c06281b280a70354179805501aa014c34e808880a700a47fe819101aa1b942e2811100a60c8427e80a4800f001c6cf405580a6035402a82f301aa014c02a85bd0b8a0324031839104420e4c02e86e50bd60cca031d0bb0191017697580c880ab032497580d280a7014c093808280a7014c03381271f66155c946924f0b92164c02e841f00a901761288053234612dc0404053824e019c406805d02be014a02ec1272355014e077845700a6049c0624053896e12940758127017200a407780d500ce04ac0d69201179e0a8415486c901b2018c2078b01013a05b402e846300a6087c157829680c702e401492010d9203540758bcf035a049c07780671352018c79b816d00ba014c157823c80c702d418e806319b104ae285834b1e6d049e06a8279097203ea077c0d500ce00a410280ef201e04aa077c0ef01a902262e283e50c5e04e404440ef80ce493c25c80ef01d6403c94d40ef89720202041c0d3010635e406440d38c6e019c0f080d317722ef4075831f00522eec30f904b03ba32242bb82290429034e033831f01d6248401491811c9a09f413f8f9320ce034a064c067047a0294033880d215a091a052c06701aa09e411e400792c633f400389da810703ec0148129019200a409780672346029411b82e9010605d40cc40a5a346032409780ef04520354975900f083e0ff47f68067005208140dc8ac5101a029409a8a8e81df00a403380ef160a0c8c975812681df468c064812f01de069c1318de104ce38420d3d1a3019200a45a080830182087c78a40ef8052253a064c02901de0324490414b8052069a097c12f0296096475c825500ce00a406a880d040a069e0888ac4829700a41708128825f03ec05c802902961ea40d38535025e17ac94d41a7819242b40afc067048d052e014812905c203540338231025e096c0a58635048d052e0148111111e) (ReplayFast.packedGroup 6 0x41c0e782c3054d02067d781e7020e14cc2b688b51f620f82022c07b001e01140948067035a02048ef91e30a5214ac25c8f6501fe06d2040c07b008a019c0d68c5d206e05e203fc0a70cb61a6c77b404580ce06b4118836b008a0af40e8811502e101ee02980ac803300644d1407590fa0aa40184019810210d400c4065816a14149798c5c80b71914172857721a50106011807c806301d45a081f30062037c80780cc8063033407b92eb167a033407b8b3b006220ec59a844700822aac85d841f06fa0efc23d84c50f6a27a43bd801d02e62d0a020c4470f821ec423d837d217500c658f8b3b167a03dc06f80530dba2cd422380310c3649a45a186e5007a30144f48b1709da0d642e985ef0be229e47a84031966a20ec59d8643167a03dc06f80530dba00c401e8b4302c619bc2d38aaa807b141400e83fe80632cd441d8b3b0c862cf436e89e909da00c45a1803d0082203c1ac87c10be2492a020cb3b167a2cd42238b1f01be014c58b80c903823d442bb8a44807b2cf459d883b166a111c32186dd0bea198440487b321ae25da018c4ed0c861b7434481630c6e142c3378c6102b9003e007807c801b15ec006402da3c2041a015c62d1479003e8f9802d001e008c018805303d2067401580c103763c52018cbfb0046003c02f802d153609b40ce806303da07c481d402d801e00f40ea852b04da056c17080e500ce02ec121804d035a49b2015cd991b6e019432e8dba8047016c018802d00460ec485d807b005647cc8f7852d0806102413682e1157a04dc05c402b80b600b40208031004601ec1d890bb02b602cc05c8833028e00aa03dc03101b61022020c03104520ec4020402d805a016e1d8808a8047027c068401d80a6019c0d686e50112016c05a8c2f1f8a295408a8981003a004c011808f1d1e0c5443c83870a821a5202dc06700120364029907326361b940d6811502ed015e01580b8808b00147d74021977a169c09f4017886e067a006c07b0269002634f86a50d52002400686310042005c02b83cf03fe048416d80450ace12d425280af027e274c6ac8f191e723cec212919680af008404e401780420274006829d05260084317863100121a7c35283cf03fe048416d8567225612d402b8016805702ac09e8d9880431aa4352869f0012003431884ff004201142b383b3076e413c01584b90bce02ca015d1ef09590086317863102422c0c1e78599016612b431891ef076e43141de400d8012422c44084ff0d4a1aa4010800d00fe0c3c079805b0736121c255802a80b71a9434f800909fe422c010800d014a01fc079805100b602f425a84a509be0092052c3e3003640ca03fc41523664872006c6a5001213fc010800d0d52422c03f83bd1af246dc096407f8ab203cc0ec8415235d003601080090a0a13fc35286a9076243b4052807f06862bf4099832506d204b455585eb082e0034669407f801243b401083b10d521a9434f84ff0a0a029457e91b7045a4bac18788ad14e204cc03f8aab0572334a052d0ed0cd612b48db8097a5d62c82010c02121da002427f86a9209e010685d812c80430024057850509fe1aa41db8021209e12b408d402b95fa046a010c13f0ab218e430684bf041a12ac0108b7b0e822aec4ed83311549002600480dd21161a94052869f0d5205041ef81450a5e22b40a480eb012e042400e8387095a29c47f684dd04a6221401581b715fa027c02041498ee604220a2c0f321da38ec075414187b2034206ec62f0c62002426586a901ba050414980eb01a207fc1eb830f024215ac1db803d002d050635486a50d3e18c431781450282457a06ed0b301b905062b38b0281bb0a7426e814480131aa40a0850900120a6c188829d01b900260a0850900861a943548149053e019c0df80091f750526002920100cd0506845917d0d5205042ac8145895a04220a0c3db0d4a18e42f588ac80130d0c17e83b48003002400040938012024a045c0090115039e00480e6827f00245dc413d80120d6a055c009015504e60048bf8826b002454c413180120b22097c009160904b6004826a823b0024197411b8012078208bc00911750426004832681ef002418f40eb80120c6206fc00906250356004830a81a3002417640cd80120ba2063c00905cd02e600482de816f002416e40b380120a5a051c00924850276004823c812f002411d4095801208da041c00916b5020600489b280f300240b4407580122cfa037c00916f901b60048c0e80d70024608406780120812012c00903b900862ac8021052625ea010cfdf0c7100260598239004206c40048067004a1024201850b09a601bc05083bd00da12e409883051fae066c117822b00d603aa037c06d0042002403380250812100c28584d313e201e408b819d0212366401e80e9046606ec721406d90e200840de40378d1e2c22010c009004a01bc1de806d006e019c2018021081214048db84b91fae01d487283d506d2080203ac00900ce0094204806f077a12e403680370a0202043738131060a0c1c165824d012901be01b800900ce1024280815b05660202036c03703960024012813d006e0b4c03384090a02139c06c83bd076e3ddc7de8239132601cc0988f690106025c30d8acd161203340be40378012009406c823900dd0096088802506bd00be036899a804b009425f84ab005e))) (q (q (ReplayFast.packedGroup 6 0xcac10880128033070c00c937926f610949bb932d002619643478e170f85001e0e1802504be014c0ad800726f6047c195932d0026002c050828f1f2a0d7439d876d06aa0d3c344830901f2070c996937b1436082c716400780a6009412f80071e8a007c6ae40078012009402f81f700c602841b48b63045204bc2bb804f00120be46ec89df000d002e0e1800a804b070c018802500920a0c1434025809200c402f802500c607dc0ef402580620b840e1802508f200bc140843a805f31546cf402b862e095a012c1c303f9004e5fa8f448003004c0298025000204d4519826500062a3c54d88710c3a3d642138afc80272a74000c0b70002004c03280668003019c029801318ba141405a8a330822010c004801b00020c0c5b9802a8027272c0098a3280574d1457e401380ce00ac0298013001e12b40ad840c802700ac029801b0006054c0178129095a0da43728fc5185e103411580f5002500be01580530036000c0178039180a000c664803d1e2a26d201ec003000a42c41638b7a805f006c0018129000a07440174039868e00c400281288057006c0018427005500be09180308057006c001805315fa00ac01790bb023900be029800315fa00ac5908387023900ae04b80d48027004c09d8c051f6202fc0184027805e4d0200bc4bf000635e4059400d873e005c006807d004e0e7c00d8288804f12ac43d402183ea300200fc229003b1f34742401981de01d2001c067000312e4000800325d6031a001c00325d60352008d2eb0129000e011849f002203b40018009068e00c43dc805300322a6c1118b5d0206018a00cc009068e00c43dc834d066a014c0158019021e056438f87270ec620241588241003a01bc03581970d0630143268120803b191402d8f7b153a044c52f401994a6021404180610aee0112008c1a1001204e45fd801f0dba2a3c07180610aee00c408587b916ad000e01180ed002233240008223003236648f080531d8610f469a86270132075c206800280330004029836b06d2367c10391e1031a1634067840d0c3a055454e401180120b4c3d4802b16ba28f2000c4bf00320004002825f035a0074004839f0042009c0088171033612e40eb82910f52122424281b9001e002401c803d13c23bda01ec053001200f4058868f066e32ac54d861d14b900f602989f31a6d00e60298eaf00720234775403980a60024058803d007235cc1128f5a807b3c1477f81a9055a391a01cc337007207ec425403980a6011a008c0190002001490086c7003a00240c98143221a0b3c295803923c64534008402780420064000800524021b2400482348043113c00c400180a612b41158053095a006c0d6801d00424534000895b031500060d68053095a006400d8021003a45348638009052a1e9c14d8d8f0bca06e402c8b130001008602984ad045a0084011807300a6133c045402192b6004a00cc053003212b411581ad0042015c25c402180a60064256822b035a002431382d7130a12e200cc031035a014c84481d323be14ac296895b150a062c3ca8019014d007600d801d083e0344029803c803712fc00d8111010e00fa00dc02500ce044400d8027027e15dc77b8053001202745b3841f097e3fb402e8c052112046200dc02100362ef202ec00900d2001425140578012261418140038006169c03c40479e92089463d404580a6030a01fc053075e2e74112910080230654008402d80a60432013cbbb002f005c036401b804e003c00d402780d2009a00dc0530012001400d402780a600244cd401b80620d248934019818a00641518ea3043a397a00cc0c51a5e0a1467b4015845e0382004c01500a6002420140158012107c068401380ea0dac1b48012801301ec0078009045200b4094801b0d8e006400a81e5004e43f41f7402780a610f4007812901560f441e78027006221140e78be9049e0fba013c00f04be4224013402d80f6014c0078229237a04940e88005014e00c4062802d050a05341128cf6805b332403b8ea2803701ec029800f0452006c018908923be009e21e80a704ee009a00dc00900f6014c033822924020dbc21e818f0032003c00a81e51cda006c01f81cf17d20f3c02b401b801e04a405583d10309006600781e3002b3ddc1db80e6802704ec04880308023041c0184009802a014c1148009237a12b2004c019045e08c4033801500a608a440981d72112156488182930022004c00d8009005a1b9425c907304e213f4153402da2c20fbc0f340098012143a00dd20102f206fc363804680330054213807a802b01ec00780151efa00140228053045210f400d801900a6029c013802d00ba026c02982d9026228848ce850d1add00b6029865b05f644a406586b6804f3bdc0d4827a803701ec03380151efa00141148053087a029c0ea852b0a52011411786c706da006c0f182c1005a0b3200dc0670dca0db4029822903ce06d400d920707c24674171890707f2196c16c401580f60114117823100ce003c11480110026005401f808106d60db40138faf03ce041c2998efd1391009e029843d00ce00640448107004e2284634815109a601fc0bd8a59044d02260478030810301ec01f801500260044117823100ce014c11480190102079404481d30a56027c15d899307c20da426d819a813f00c421e808fa1362582044c03f0026) (ReplayFast.packedGroup 4 0xdc70f401180ce00444ad803106d2001400a84ad03163fb420f8092802b001c01880050cd63822008c031000a019c0098069002a2bf441380a3164215dc0084015800e04bc4ed81a501ad004e0188005099e2cb4002806700160bf481f400b800e045c1448c96800f014c000801504be001c8b281c31832002c0e6873500421d340094015800200c400f8269038a001c00b8015077a045a00aceab002a0004005c0530012002a00ac00700320074018806706d20dac000801f004a00543c5863d046232b200ac03105020a0c00a8d84804b000400c82b50041007e0038126803b070c00c80291832001c12f828f051a00cc39a874d00ce0d7417e8001003e004e1148007003a07e4009401980320002010c02103d603ea010c0071ad5007e00381c31f7e00cc39d876d0fd631f49a0899b004e322c1a88309221e2a8c080852126862f5200ecc7119be08246594019800e070c0104007800e0002009cf45003a3572003c00700fa01041924007804a097c02982e1038600d400382a9020e3efc05082b3187e0da41ae8013001208c411484fb21a204ac39d8739166e0c24097876d13b601c400c83510d1e169450580a91d1100666a387cd1cdd004e0e1937b0082014c012825f000e00640e182a901420d740e18fbf005a13ec39d876d1e8e)) (q (ReplayFast.packedGroup 3 0x1c009836905c2004412f908b12b605c48da910d19a612b43354011800a002c12f8273000e004c1708023001e35fc31d801518d60a2c1c0400780260dac002825f001609cc0078007002a004412f8273001e008c669830300aa0a2c7dc80d0802b0b841b5800f04be18ec22d802b045a22ba003c007095a276c06b8007002a03c46be4015a0da04ba009c0a1001500461708eb9057200ac8da400b802e0ef2002c0310022010400280130036002a009c007002200c4020806700020bf400283b71eee32da008c001000e00c4002806706d20dac00982e1002200ec14d80fd01760134028819d01a6012c70e8dfb15fa) (q (ReplayFast.packedGroup 1 0x390c1128232800f002c519812912ce001c082400b92ce068c5198061008232fc003c2fb160d0016006800500362b62002c00504be002c007802304e6) (ReplayFast.packedGroup 0 0x200a40024001800e000400d80030252003c004805301d2)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok29387 : (runProg 6 (evenMask 217) (s29387,get4 s29387 0) p29387).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1.H3 := by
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
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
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
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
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
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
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
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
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
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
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
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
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
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 0 [15, 5, 29] (by decide))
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
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
  have Z737 := (m.upC 14 0 [10, 46] (by decide))
  have Z741 := (m.lowC 14 0 [15, 12, 10, 6, 30, 46] (by decide))
  have Z742 := (m.upC 14 1 [15, 12] (by decide))
  have Z743 := (m.upC 14 1 [15, 10] (by decide))
  have Z744 := (m.upC 14 1 [15, 6] (by decide))
  have Z747 := (m.upC 14 1 [12, 10] (by decide))
  have Z748 := (m.upC 14 1 [12, 6] (by decide))
  have Z750 := (m.upC 14 1 [12, 46] (by decide))
  have Z751 := (m.upC 14 1 [10, 6] (by decide))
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
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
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
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1031 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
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
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1238 := (m.upC 24 0 [25, 26, 8] (by decide))
  have Z1257 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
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
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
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
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1383 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1408 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1454 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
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
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1522 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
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
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1887 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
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
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1958 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1980 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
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
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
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
  have Z2139 := (m.upC 41 0 [40, 43, 57] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2142 := (m.upC 41 0 [40, 45, 57] (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2148 := (m.upC 41 0 [43, 45, 57] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2155 := (m.upC 41 0 [45, 57, 9] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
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
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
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
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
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
  have Z2341 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2353 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2355 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2357 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2366 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2369 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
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
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2546 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2550 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2572 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2576 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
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
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2705 := (m.upC 52 0 [53, 48, 60] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2731 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2743 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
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
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2984 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2988 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3009 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3014 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3023 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3037 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3061 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3062 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3063 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3068 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3073 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3082 := (m.upC 59 0 [57, 63, 51] (by decide))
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
  have Z3188 := (m.upC 61 0 [63, 57, 53] (by decide))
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
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3242 := (m.upC 62 0 [58, 46] (by decide))
  have Z3244 := (m.upC 62 0 [54, 46] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [63, 60] (by decide))
  have Z3249 := (m.upC 62 1 [63, 58] (by decide))
  have Z3250 := (m.upC 62 1 [63, 54] (by decide))
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
  have Z3255 := (m.upC 62 1 [60, 46] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
  have Z3260 := (m.upC 62 1 [54, 46] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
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
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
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
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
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
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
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
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4108 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4191 := (m.poolC true [19, 21] [32] 0 0 (by decide))
  have Z4212 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4248 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4266 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4278 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4280 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4298 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4300 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4370 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4406 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4408 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4480 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4540 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4576 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [37, 44] [32] 0 1 (by decide))
  have Z4606 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4608 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4610 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4612 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4649 := (m.poolC true [41, 42] [16] 0 0 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4658 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4659 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4660 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [44, 47] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [19, 38, 42] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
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
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6061 := (m.poolC false [5, 33] [30] 0 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6083 := (m.poolC false [5, 43] [46] 0 0 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6129 := (m.poolC false [9, 33] [30] 0 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6151 := (m.poolC false [9, 43] [46] 0 0 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6195 := (m.poolC false [17, 33] [46] 0 0 (by decide))
  have Z6255 := (m.poolC false [18, 33] [46] 0 0 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6411 := (m.poolC false [24, 33] [46] 0 0 (by decide))
  have Z6431 := (m.poolC false [24, 43] [46] 0 0 (by decide))
  have Z6439 := (m.poolC false [24, 51] [46] 0 0 (by decide))
  have Z6453 := (m.poolC false [27, 33] [30] 0 0 (by decide))
  have Z6455 := (m.poolC false [27, 33] [46] 0 0 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6519 := (m.poolC false [29, 45] [46] 0 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6551 := (m.poolC false [33, 43] [46] 0 0 (by decide))
  have Z6552 := (m.poolC false [33, 43] [46] 0 1 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6557 := (m.poolC false [33, 51] [30] 0 0 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6561 := (m.poolC false [33, 53] [30] 0 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6567 := (m.poolC false [33, 57] [46] 0 0 (by decide))
  have Z6611 := (m.poolC false [36, 43] [46] 0 0 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6655 := (m.poolC false [40, 43] [46] 0 0 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6697 := (m.poolC false [45, 57] [30] 0 0 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 18, 45] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 24, 43] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 43, 45] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 20, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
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
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 24, 43] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 29, 40] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [17, 18, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [17, 20, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [17, 24, 43] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [17, 29, 36] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [17, 40, 43] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [18, 29, 43] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [18, 33, 45] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [18, 45, 51] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [20, 24, 33] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [20, 29, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [20, 29, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [20, 33, 40] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [20, 33, 45] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [20, 43, 45] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [20, 43, 53] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [20, 51, 57] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [24, 27, 33] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [24, 27, 43] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [24, 29, 33] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [24, 29, 43] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [24, 33, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [24, 43, 45] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [24, 43, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [27, 29, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [27, 29, 36] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [27, 29, 40] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [27, 40, 51] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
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
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [29, 34, 57] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [29, 36, 43] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [29, 40, 43] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [29, 40, 57] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [29, 43, 53] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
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
  have Z7786 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [40, 43, 45] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [40, 51, 53] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 53] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 57] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h34 h40 h48 h70 h76 h84 h86 h87 h88 h94 h98 h104 h106 h112 h116 h124
  have u34 := negOk (f:=f) (i:=34) (fun eq => h34 ((cell (p:=z) (x:=33) (s:=0) (by decide) (by decide)).mp eq))
  have u40 := posOk (f:=f) (i:=40) ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mpr h40)
  have u48 := negOk (f:=f) (i:=48) (fun eq => h48 ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mp eq))
  have u70 := negOk (f:=f) (i:=70) (fun eq => h70 ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := posOk (f:=f) (i:=87) ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mpr h87)
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u23 := (R u87 Z1129 87)
  have u24 := (R u88 Z1182 88)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u95 := (R u127 (R u87 (R u79 Z1599 79) 87) 127)
  have good : Claims4 f s29387 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3859,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R Z995 u24 24),(R Z5146 u124 124),(R Z995 u24 24),(R Z995 u24 24)⟩,⟨(R (R (R Z1972 u70 70) u98 98) u104 104),(R (R Z5853 u48 48) u112 112),(R (R (R Z1972 u70 70) u98 98) u104 104),(R (R (R Z1972 u70 70) u98 98) u104 104)⟩,⟨(R u49 Z2920 49),(R Z7246 u94 94),(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨Z194,Z4604,Z194,Z194⟩,⟨Z1305,(R (R (R Z5281 u48 48) u84 84) u112 112),Z1305,Z1305⟩,⟨Z2217,(R Z6737 u94 94),Z2217,Z2217⟩,⟨(R u127 Z3164 127),(R (R Z7448 u34 34) u98 98),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R Z506 u76 76),Z4838,(R Z506 u76 76),(R Z506 u76 76)⟩,⟨(R (R Z1443 u76 76) u124 124),(R (R (R Z5408 u48 48) u86 86) u112 112),(R (R Z1443 u76 76) u124 124),(R (R Z1443 u76 76) u124 124)⟩,⟨Z2383,(R Z6901 u70 70),Z2383,Z2383⟩,⟨Z3352,(R Z7707 u94 94),Z3352,Z3352⟩⟩,⟨⟨(R u15 Z730 15),(R (R Z4989 u76 76) u124 124),(R u15 Z730 15),(R u15 Z730 15)⟩,⟨Z1786,Z5706,Z1786,Z1786⟩,⟨Z2671,(R Z7050 u116 116),Z2671,Z2671⟩,Z3644⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3882,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1094,(R (R (R Z5188 u48 48) u112 112) u124 124),Z1094,Z1094⟩,⟨(R Z2028 u104 104),(R (R Z6091 u70 70) u116 116),(R Z2028 u104 104),(R Z2028 u104 104)⟩,⟨Z2981,(R Z7287 u116 116),Z2981,Z2981⟩⟩,⟨⟨Z268,(R Z4664 u106 106),Z268,Z268⟩,⟨(R Z1336 u94 94),(R Z5328 u86 86),(R Z1336 u94 94),(R Z1336 u94 94)⟩,⟨Z2245,(R Z6768 u94 94),Z2245,Z2245⟩,⟨Z3211,(R Z7583 u94 94),Z3211,Z3211⟩⟩,⟨⟨Z567,Z4870,Z567,Z567⟩,⟨(R (R Z1496 u94 94) u95 95),(R Z5540 u124 124),(R (R Z1496 u94 94) u95 95),(R (R Z1496 u94 94) u95 95)⟩,⟨(R u49 Z2511 49),(R Z6934 u70 70),(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨Z3433,(R (R Z7740 u34 34) u98 98),Z3433,Z3433⟩⟩,⟨⟨(R u15 Z760 15),(R (R Z5022 u76 76) u106 106),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨(R u40 Z1823 40),(R (R Z5749 u48 48) u112 112),(R u40 Z1823 40),(R u40 Z1823 40)⟩,⟨Z2757,(R Z7122 u94 94),Z2757,Z2757⟩,Z3697⟩⟩,⟨⟨⟨(R (R Z87 u70 70) u98 98),Z4172,(R (R Z87 u70 70) u98 98),(R (R Z87 u70 70) u98 98)⟩,⟨Z1235,(R Z5226 u84 84),Z1235,Z1235⟩,⟨(R (R u40 Z2055 40) u48 48),(R (R Z6535 u34 34) u98 98),(R (R u40 Z2055 40) u48 48),(R (R u40 Z2055 40) u48 48)⟩,⟨(R u63 Z3023 63),(R Z7349 u94 94),(R u63 Z3023 63),(R u63 Z3023 63)⟩⟩,⟨⟨Z353,(R Z4741 u76 76),Z353,Z353⟩,⟨Z1381,(R Z5360 u86 86),Z1381,Z1381⟩,⟨Z2295,Z6824,Z2295,Z2295⟩,⟨(R u63 Z3244 63),(R (R Z7640 u94 94) u116 116),(R u63 Z3244 63),(R u63 Z3244 63)⟩⟩,⟨⟨(R u79 Z646 79),(R (R (R Z4921 u76 76) u84 84) u86 86),(R u79 Z646 79),(R u79 Z646 79)⟩,⟨Z1514,(R (R (R Z5582 u48 48) u112 112) u124 124),Z1514,Z1514⟩,⟨(R u113 Z2537 113),(R (R Z6979 u70 70) u116 116),(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3498,(R (R Z7764 u34 34) u98 98),Z3498,Z3498⟩⟩,⟨⟨(R u113 (R u65 Z857 65) 113),(R Z5061 u84 84),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨Z1873,(R (R Z5792 u48 48) u112 112),Z1873,Z1873⟩,⟨Z2791,Z7176,Z2791,Z2791⟩,Z3737⟩⟩,⟨⟨⟨Z158,(R (R Z4406 u48 48) u112 112),Z158,Z158⟩,⟨Z1289,(R (R Z5256 u84 84) u124 124),Z1289,Z1289⟩,⟨Z2137,Z6697,Z2137,Z2137⟩,⟨Z3092,(R (R Z7413 u34 34) u98 98),Z3092,Z3092⟩⟩,⟨⟨(R u65 Z449 65),(R (R (R Z4780 u48 48) u84 84) u112 112),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1401,(R Z5382 u86 86),Z1401,Z1401⟩,⟨Z2344,(R (R Z6847 u34 34) u98 98),Z2344,Z2344⟩,⟨(R u63 Z3273 63),(R Z7682 u116 116),(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩,⟨⟨Z692,(R (R Z4942 u76 76) u86 86),Z692,Z692⟩,⟨(R Z1628 u24 24),Z5653,(R Z1628 u24 24),(R Z1628 u24 24)⟩,⟨(R u49 Z2597 49),(R (R (R Z7000 u34 34) u70 70) u98 98),(R u49 Z2597 49),(R u49 Z2597 49)⟩,Z3566⟩,⟨⟨(R Z943 u23 23),Z5103,(R Z943 u23 23),(R Z943 u23 23)⟩,⟨Z1922,(R Z5817 u106 106),Z1922,Z1922⟩,⟨(R u127 (R u87 Z2841 87) 127),(R (R Z7217 u34 34) u98 98),(R u127 (R u87 Z2841 87) 127),(R u127 (R u87 Z2841 87) 127)⟩,Z3811⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3863,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R Z1046 u23 23),Z5154,(R Z1046 u23 23),(R Z1046 u23 23)⟩,⟨(R (R (R Z1976 u70 70) u98 98) u104 104),(R (R Z5863 u48 48) u112 112),(R (R (R Z1976 u70 70) u98 98) u104 104),(R (R (R Z1976 u70 70) u98 98) u104 104)⟩,⟨(R u113 Z2943 113),(R (R Z7252 u34 34) u98 98),(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨(R u1 Z201 1),Z4612,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨Z1314,(R Z5286 u84 84),Z1314,Z1314⟩,⟨Z2224,Z6748,Z2224,Z2224⟩,⟨Z3177,(R (R Z7452 u34 34) u98 98),Z3177,Z3177⟩⟩,⟨⟨(R Z510 u106 106),Z4849,(R Z510 u106 106),(R Z510 u106 106)⟩,⟨Z1447,(R (R (R Z5414 u48 48) u86 86) u112 112),Z1447,Z1447⟩,⟨(R (R Z2396 u106 106) u112 112),(R (R (R Z6907 u34 34) u70 70) u98 98),(R (R Z2396 u106 106) u112 112),(R (R Z2396 u106 106) u112 112)⟩,⟨Z3373,(R (R Z7724 u94 94) u116 116),Z3373,Z3373⟩⟩,⟨⟨(R u15 Z737 15),(R Z5001 u76 76),(R u15 Z737 15),(R u15 Z737 15)⟩,⟨Z1797,(R Z5715 u124 124),Z1797,Z1797⟩,⟨(R u49 Z2706 49),Z7070,(R u49 Z2706 49),(R u49 Z2706 49)⟩,Z3651⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z4024 u106 106),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u88 (R u87 Z1156 87) 88),(R (R Z5194 u84 84) u86 86),(R u88 (R u87 Z1156 87) 88),(R u88 (R u87 Z1156 87) 88)⟩,⟨(R u40 Z2034 40),Z6155,(R u40 Z2034 40),(R u40 Z2034 40)⟩,⟨Z2989,Z7292,Z2989,Z2989⟩⟩,⟨⟨Z272,Z4692,Z272,Z272⟩,⟨(R Z1340 u94 94),(R (R Z5333 u86 86) u106 106),(R Z1340 u94 94),(R Z1340 u94 94)⟩,⟨Z2252,(R Z6776 u116 116),Z2252,Z2252⟩,⟨Z3220,(R (R Z7592 u34 34) u98 98),Z3220,Z3220⟩⟩,⟨⟨Z581,(R (R Z4879 u48 48) u112 112),Z581,Z581⟩,⟨Z1502,Z5548,Z1502,Z1502⟩,⟨(R u113 Z2525 113),(R Z6942 u70 70),(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨Z3452,(R (R Z7746 u34 34) u98 98),Z3452,Z3452⟩⟩,⟨⟨(R u15 Z766 15),(R (R (R (R Z5038 u48 48) u76 76) u106 106) u112 112),(R u15 Z766 15),(R u15 Z766 15)⟩,⟨(R u40 Z1835 40),(R (R Z5757 u48 48) u112 112),(R u40 Z1835 40),(R u40 Z1835 40)⟩,⟨Z2769,(R (R Z7128 u34 34) u98 98),Z2769,Z2769⟩,Z3704⟩⟩,⟨⟨⟨(R u1 Z104 1),(R (R Z4191 u84 84) u86 86),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1260,(R Z5234 u84 84),Z1260,Z1260⟩,⟨Z2104,(R (R Z6552 u34 34) u98 98),Z2104,Z2104⟩,⟨(R u127 Z3056 127),(R (R Z7354 u34 34) u98 98),(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R u88 Z385 88),(R Z4751 u84 84),(R u88 Z385 88),(R u88 Z385 88)⟩,⟨(R Z1388 u95 95),(R Z5364 u86 86),(R Z1388 u95 95),(R Z1388 u95 95)⟩,⟨Z2319,(R (R (R Z6829 u34 34) u94 94) u98 98),Z2319,Z2319⟩,⟨(R u127 Z3250 127),(R (R Z7644 u34 34) u98 98),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨(R u79 Z657 79),(R (R Z4926 u76 76) u84 84),(R u79 Z657 79),(R u79 Z657 79)⟩,⟨Z1518,(R (R Z5604 u48 48) u112 112),Z1518,Z1518⟩,⟨(R u49 Z2542 49),(R (R Z6987 u70 70) u94 94),(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨Z3510,(R (R Z7768 u34 34) u98 98),Z3510,Z3510⟩⟩,⟨⟨Z887,(R (R Z5066 u84 84) u106 106),Z887,Z887⟩,⟨Z1894,(R (R (R Z5798 u48 48) u106 106) u112 112),Z1894,Z1894⟩,⟨(R Z2801 u86 86),Z7184,(R Z2801 u86 86),(R Z2801 u86 86)⟩,Z3746⟩⟩,⟨⟨⟨Z163,Z4470,Z163,Z163⟩,⟨Z1293,(R Z5260 u84 84),Z1293,Z1293⟩,⟨Z2143,(R Z6715 u70 70),Z2143,Z2143⟩,⟨Z3096,Z7429,Z3096,Z3096⟩⟩,⟨⟨Z459,(R Z4788 u86 86),Z459,Z459⟩,⟨Z1405,(R Z5387 u86 86),Z1405,Z1405⟩,⟨Z2353,(R Z6875 u116 116),Z2353,Z2353⟩,⟨(R (R Z3316 u112 112) u124 124),(R Z7686 u116 116),(R (R Z3316 u112 112) u124 124),(R (R Z3316 u112 112) u124 124)⟩⟩,⟨⟨Z696,(R (R Z4949 u76 76) u86 86),Z696,Z696⟩,⟨(R u88 Z1649 88),(R Z5661 u124 124),(R u88 Z1649 88),(R u88 Z1649 88)⟩,⟨(R u113 Z2633 113),(R (R Z7028 u70 70) u116 116),(R u113 Z2633 113),(R u113 Z2633 113)⟩,Z3589⟩,⟨⟨Z972,(R (R Z5111 u48 48) u112 112),Z972,Z972⟩,⟨(R u40 Z1927 40),(R (R Z5828 u48 48) u112 112),(R u40 Z1927 40),(R u40 Z1927 40)⟩,⟨(R u127 (R u87 Z2850 87) 127),(R (R Z7228 u34 34) u98 98),(R u127 (R u87 Z2850 87) 127),(R u127 (R u87 Z2850 87) 127)⟩,Z3817⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3873,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R Z1074 u86 86),(R (R Z5161 u48 48) u112 112),(R Z1074 u86 86),(R Z1074 u86 86)⟩,⟨(R u40 Z1984 40),(R (R Z5870 u48 48) u112 112),(R u40 Z1984 40),(R u40 Z1984 40)⟩,⟨(R u113 Z2953 113),(R (R Z7256 u34 34) u98 98),(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R u65 Z237 65),(R (R Z4636 u48 48) u112 112),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1322,(R (R (R Z5296 u84 84) u106 106) u124 124),Z1322,Z1322⟩,⟨Z2231,(R (R Z6754 u34 34) u98 98),Z2231,Z2231⟩,⟨Z3196,(R Z7486 u116 116),Z3196,Z3196⟩⟩,⟨⟨(R u15 Z519 15),Z4860,(R u15 Z519 15),(R u15 Z519 15)⟩,⟨Z1470,Z5510,Z1470,Z1470⟩,⟨Z2401,(R Z6916 u70 70),Z2401,Z2401⟩,⟨Z3380,(R Z7729 u94 94),Z3380,Z3380⟩⟩,⟨⟨(R u79 Z744 79),(R (R Z5010 u76 76) u124 124),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨Z1808,(R (R Z5728 u48 48) u112 112),Z1808,Z1808⟩,⟨(R u113 Z2731 113),(R Z7096 u94 94),(R u113 Z2731 113),(R u113 Z2731 113)⟩,Z3666⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4080 u76 76),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u88 (R u87 Z1162 87) 88),(R (R (R Z5201 u84 84) u86 86) u106 106),(R u88 (R u87 Z1162 87) 88),(R u88 (R u87 Z1162 87) 88)⟩,⟨(R u40 Z2042 40),(R (R Z6311 u34 34) u98 98),(R u40 Z2042 40),(R u40 Z2042 40)⟩,⟨Z3009,(R Z7332 u94 94),Z3009,Z3009⟩⟩,⟨⟨(R u79 Z331 79),(R (R Z4710 u48 48) u112 112),(R u79 Z331 79),(R u79 Z331 79)⟩,⟨Z1364,(R Z5341 u86 86),Z1364,Z1364⟩,⟨Z2262,(R Z6782 u94 94),Z2262,Z2262⟩,⟨(R Z3228 u94 94),Z7623,(R Z3228 u94 94),(R Z3228 u94 94)⟩⟩,⟨⟨Z589,(R (R Z4894 u48 48) u112 112),Z589,Z589⟩,⟨Z1506,(R Z5559 u106 106),Z1506,Z1506⟩,⟨(R u113 Z2529 113),(R (R (R Z6961 u34 34) u70 70) u98 98),(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨Z3463,(R (R (R Z7756 u34 34) u98 98) u116 116),Z3463,Z3463⟩⟩,⟨⟨(R (R Z810 u76 76) u112 112),(R (R (R Z5047 u48 48) u76 76) u112 112),(R (R Z810 u76 76) u112 112),(R (R Z810 u76 76) u112 112)⟩,⟨Z1853,(R (R (R Z5770 u48 48) u106 106) u112 112),Z1853,Z1853⟩,⟨Z2776,(R (R Z7133 u34 34) u98 98),Z2776,Z2776⟩,Z3719⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z4266 u86 86),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1268,(R Z5238 u84 84),Z1268,Z1268⟩,⟨Z2121,(R (R Z6561 u34 34) u98 98),Z2121,Z2121⟩,⟨(R u127 Z3063 127),(R (R (R Z7359 u34 34) u98 98) u116 116),(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R u1 Z415 1),(R (R Z4764 u48 48) u112 112),(R u1 Z415 1),(R u1 Z415 1)⟩,⟨(R Z1393 u95 95),(R (R Z5371 u86 86) u124 124),(R Z1393 u95 95),(R Z1393 u95 95)⟩,⟨Z2329,(R Z6837 u94 94),Z2329,Z2329⟩,⟨(R u127 Z3257 127),(R (R (R Z7649 u34 34) u98 98) u116 116),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨Z669,(R (R (R Z4930 u76 76) u84 84) u106 106),Z669,Z669⟩,⟨Z1522,(R (R Z5621 u48 48) u112 112),Z1522,Z1522⟩,⟨(R u49 Z2548 49),(R (R Z6991 u70 70) u94 94),(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨Z3522,(R Z7840 u116 116),Z3522,Z3522⟩⟩,⟨⟨(R (R Z911 u84 84) u86 86),(R Z5074 u86 86),(R (R Z911 u84 84) u86 86),(R (R Z911 u84 84) u86 86)⟩,⟨Z1901,(R (R Z5803 u48 48) u112 112),Z1901,Z1901⟩,⟨(R Z2805 u86 86),Z7190,(R Z2805 u86 86),(R Z2805 u86 86)⟩,Z3767⟩⟩,⟨⟨⟨Z174,(R (R Z4498 u48 48) u112 112),Z174,Z174⟩,⟨Z1297,(R Z5267 u84 84),Z1297,Z1297⟩,⟨Z2152,(R (R (R Z6721 u34 34) u70 70) u98 98),Z2152,Z2152⟩,⟨(R u63 Z3128 63),(R Z7439 u94 94),(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨Z478,(R Z4793 u86 86),Z478,Z478⟩,⟨Z1409,(R (R Z5397 u86 86) u106 106),Z1409,Z1409⟩,⟨Z2358,(R Z6882 u116 116),Z2358,Z2358⟩,⟨Z3320,(R (R (R Z7691 u34 34) u94 94) u98 98),Z3320,Z3320⟩⟩,⟨⟨(R (R Z718 u70 70) u94 94),(R Z4968 u76 76),(R (R Z718 u70 70) u94 94),(R (R Z718 u70 70) u94 94)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R Z5676 u48 48) u112 112),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R Z2645 u116 116),(R (R Z7034 u70 70) u116 116),(R Z2645 u116 116),(R Z2645 u116 116)⟩,Z3614⟩,⟨⟨Z979,(R (R Z5134 u48 48) u112 112),Z979,Z979⟩,⟨Z1934,(R Z5838 u106 106),Z1934,Z1934⟩,⟨(R u40 Z2865 40),Z7236,(R u40 Z2865 40),(R u40 Z2865 40)⟩,Z3830⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3878,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1084,(R Z5177 u106 106),Z1084,Z1084⟩,⟨Z2019,(R Z6031 u70 70),Z2019,Z2019⟩,⟨Z2961,Z7283,Z2961,Z2961⟩⟩,⟨⟨Z261,(R Z4652 u106 106),Z261,Z261⟩,⟨Z1329,(R (R (R Z5307 u48 48) u84 84) u112 112),Z1329,Z1329⟩,⟨Z2238,Z6762,Z2238,Z2238⟩,⟨Z3200,(R (R Z7568 u34 34) u98 98),Z3200,Z3200⟩⟩,⟨⟨(R u79 Z555 79),(R Z4866 u124 124),(R u79 Z555 79),(R u79 Z555 79)⟩,⟨Z1492,Z5531,Z1492,Z1492⟩,⟨(R u127 (R u79 Z2443 79) 127),(R (R (R Z6922 u34 34) u70 70) u98 98),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨Z3413,(R (R Z7736 u34 34) u98 98),Z3413,Z3413⟩⟩,⟨⟨(R u79 Z751 79),(R (R (R Z5017 u48 48) u76 76) u112 112),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨Z1814,(R (R Z5739 u48 48) u112 112),Z1814,Z1814⟩,⟨(R u113 Z2743 113),(R (R Z7108 u34 34) u98 98),(R u113 Z2743 113),(R u113 Z2743 113)⟩,Z3691⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R Z4116 u76 76) u124 124),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u88 (R u87 Z1217 87) 88),(R (R Z5207 u84 84) u86 86),(R u88 (R u87 Z1217 87) 88),(R u88 (R u87 Z1217 87) 88)⟩,⟨(R (R u40 Z2051 40) u48 48),(R (R Z6453 u34 34) u98 98),(R (R u40 Z2051 40) u48 48),(R (R u40 Z2051 40) u48 48)⟩,⟨(R (R Z3015 u106 106) u124 124),(R Z7340 u116 116),(R (R Z3015 u106 106) u124 124),(R (R Z3015 u106 106) u124 124)⟩⟩,⟨⟨(R u79 Z341 79),(R (R Z4720 u48 48) u112 112),(R u79 Z341 79),(R u79 Z341 79)⟩,⟨Z1371,(R Z5352 u86 86),Z1371,Z1371⟩,⟨(R (R (R (R Z2291 u76 76) u106 106) u112 112) u124 124),(R (R Z6808 u34 34) u98 98),(R (R (R (R Z2291 u76 76) u106 106) u112 112) u124 124),(R (R (R (R Z2291 u76 76) u106 106) u112 112) u124 124)⟩,⟨(R u63 Z3237 63),(R Z7635 u94 94),(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨(R u15 Z621 15),(R (R Z4904 u76 76) u84 84),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨Z1510,(R Z5571 u106 106),Z1510,Z1510⟩,⟨(R u113 Z2533 113),(R Z6973 u70 70),(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨Z3491,(R (R (R Z7760 u34 34) u98 98) u116 116),Z3491,Z3491⟩⟩,⟨⟨(R u49 (R u1 Z831 1) 49),(R (R Z5056 u76 76) u124 124),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨(R (R Z1868 u98 98) u116 116),(R (R Z5783 u48 48) u112 112),(R (R Z1868 u98 98) u116 116),(R (R Z1868 u98 98) u116 116)⟩,⟨Z2781,Z7163,Z2781,Z2781⟩,Z3729⟩⟩,⟨⟨⟨(R u65 Z129 65),(R (R Z4288 u86 86) u106 106),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1285,(R Z5247 u84 84),Z1285,Z1285⟩,⟨(R Z2131 u106 106),(R Z6619 u116 116),(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨Z3085,(R Z7392 u116 116),Z3085,Z3085⟩⟩,⟨⟨(R u65 Z440 65),(R Z4773 u84 84),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1397,(R (R (R Z5378 u48 48) u86 86) u112 112),Z1397,Z1397⟩,⟨Z2340,(R (R Z6843 u34 34) u98 98),Z2340,Z2340⟩,⟨(R u63 Z3265 63),(R Z7664 u116 116),(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨Z688,(R (R Z4938 u76 76) u86 86),Z688,Z688⟩,⟨(R u63 (R u15 Z1569 15) 63),(R (R Z5643 u48 48) u112 112),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u113 Z2576 113),(R (R (R Z6996 u34 34) u70 70) u98 98),(R u113 Z2576 113),(R u113 Z2576 113)⟩,⟨Z3555,Z7848,Z3555,Z3555⟩⟩,⟨⟨(R Z915 u86 86),(R (R Z5081 u86 86) u106 106),(R Z915 u86 86),(R Z915 u86 86)⟩,⟨Z1912,(R (R Z5813 u48 48) u112 112),Z1912,Z1912⟩,⟨(R u63 Z2814 63),Z7198,(R u63 Z2814 63),(R u63 Z2814 63)⟩,Z3794⟩⟩,⟨⟨⟨(R Z190 u84 84),(R (R Z4540 u48 48) u112 112),(R Z190 u84 84),(R Z190 u84 84)⟩,⟨Z1301,(R (R Z5275 u84 84) u124 124),Z1301,Z1301⟩,⟨Z2191,(R Z6729 u70 70),Z2191,Z2191⟩,⟨(R u127 Z3153 127),(R Z7443 u94 94),(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨Z484,(R Z4819 u106 106),Z484,Z484⟩,⟨Z1413,(R (R (R Z5401 u86 86) u106 106) u124 124),Z1413,Z1413⟩,⟨Z2368,(R Z6889 u70 70),Z2368,Z2368⟩,⟨Z3325,(R (R (R Z7695 u34 34) u94 94) u98 98),Z3325,Z3325⟩⟩,⟨⟨(R (R Z722 u70 70) u94 94),(R (R Z4977 u76 76) u124 124),(R (R Z722 u70 70) u94 94),(R (R Z722 u70 70) u94 94)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R Z5694 u48 48) u112 112),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨Z2666,Z7041,Z2666,Z2666⟩,Z3618⟩,⟨⟨Z986,Z5139,Z986,Z986⟩,⟨Z1944,(R (R (R Z5847 u48 48) u106 106) u112 112),Z1944,Z1944⟩,⟨(R u88 Z2889 88),(R Z7240 u94 94),(R u88 Z2889 88),(R u88 Z2889 88)⟩,Z3847⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3860,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R Z996 u24 24),Z5148,(R Z996 u24 24),(R Z996 u24 24)⟩,⟨(R (R (R Z1973 u70 70) u98 98) u104 104),(R (R Z5857 u48 48) u112 112),(R (R (R Z1973 u70 70) u98 98) u104 104),(R (R (R Z1973 u70 70) u98 98) u104 104)⟩,⟨(R u49 Z2921 49),(R Z7247 u94 94),(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨(R u1 Z195 1),(R (R Z4606 u48 48) u112 112),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1306,(R Z5282 u84 84),Z1306,Z1306⟩,⟨Z2218,(R (R Z6738 u34 34) u98 98),Z2218,Z2218⟩,⟨(R u127 Z3165 127),(R (R Z7449 u34 34) u98 98),(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R (R Z507 u76 76) u106 106),Z4839,(R (R Z507 u76 76) u106 106),(R (R Z507 u76 76) u106 106)⟩,⟨(R (R (R Z1444 u76 76) u84 84) u124 124),(R (R Z5410 u86 86) u124 124),(R (R (R Z1444 u76 76) u84 84) u124 124),(R (R (R Z1444 u76 76) u84 84) u124 124)⟩,⟨Z2384,(R Z6902 u70 70),Z2384,Z2384⟩,⟨Z3357,(R Z7718 u94 94),Z3357,Z3357⟩⟩,⟨⟨(R u15 Z731 15),(R Z4990 u76 76),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨Z1788,(R Z5707 u124 124),Z1788,Z1788⟩,⟨Z2700,Z7052,Z2700,Z2700⟩,Z3645⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3883,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1095,(R (R Z5189 u48 48) u112 112),Z1095,Z1095⟩,⟨Z2029,(R (R Z6129 u34 34) u98 98),Z2029,Z2029⟩,⟨Z2984,Z7289,Z2984,Z2984⟩⟩,⟨⟨Z269,Z4676,Z269,Z269⟩,⟨(R Z1337 u94 94),(R Z5329 u86 86),(R Z1337 u94 94),(R Z1337 u94 94)⟩,⟨Z2246,(R (R Z6769 u34 34) u98 98),Z2246,Z2246⟩,⟨Z3214,(R Z7586 u94 94),Z3214,Z3214⟩⟩,⟨⟨Z576,(R (R Z4872 u48 48) u112 112),Z576,Z576⟩,⟨(R (R Z1497 u94 94) u95 95),Z5541,(R (R Z1497 u94 94) u95 95),(R (R Z1497 u94 94) u95 95)⟩,⟨(R u49 Z2514 49),(R (R Z6935 u70 70) u94 94),(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨Z3434,(R (R Z7743 u34 34) u98 98),Z3434,Z3434⟩⟩,⟨⟨(R u15 Z761 15),(R (R (R Z5025 u48 48) u76 76) u112 112),(R u15 Z761 15),(R u15 Z761 15)⟩,⟨(R u40 Z1824 40),Z5751,(R u40 Z1824 40),(R u40 Z1824 40)⟩,⟨Z2766,(R Z7123 u94 94),Z2766,Z2766⟩,Z3699⟩⟩,⟨⟨⟨Z88,(R (R Z4174 u48 48) u112 112),Z88,Z88⟩,⟨Z1238,(R (R Z5228 u84 84) u106 106),Z1238,Z1238⟩,⟨(R (R u40 Z2056 40) u48 48),(R (R Z6539 u34 34) u98 98),(R (R u40 Z2056 40) u48 48),(R (R u40 Z2056 40) u48 48)⟩,⟨(R u63 Z3024 63),(R (R Z7350 u94 94) u116 116),(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R u40 Z360 40),(R Z4742 u76 76),(R u40 Z360 40),(R u40 Z360 40)⟩,⟨Z1382,(R (R Z5361 u86 86) u124 124),Z1382,Z1382⟩,⟨Z2300,Z6825,Z2300,Z2300⟩,⟨(R u63 Z3247 63),(R Z7641 u94 94),(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨(R u79 Z647 79),(R (R Z4923 u76 76) u84 84),(R u79 Z647 79),(R u79 Z647 79)⟩,⟨Z1515,(R (R Z5583 u48 48) u112 112),Z1515,Z1515⟩,⟨(R u113 Z2538 113),(R Z6980 u70 70),(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨Z3500,(R (R Z7765 u34 34) u98 98),Z3500,Z3500⟩⟩,⟨⟨Z864,(R Z5062 u84 84),Z864,Z864⟩,⟨Z1887,Z5793,Z1887,Z1887⟩,⟨Z2793,(R Z7177 u94 94),Z2793,Z2793⟩,Z3739⟩⟩,⟨⟨⟨Z159,(R (R Z4408 u48 48) u112 112),Z159,Z159⟩,⟨Z1290,(R Z5257 u84 84),Z1290,Z1290⟩,⟨Z2139,(R Z6703 u116 116),Z2139,Z2139⟩,⟨Z3093,Z7421,Z3093,Z3093⟩⟩,⟨⟨(R u65 Z450 65),(R Z4783 u84 84),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1402,(R (R Z5383 u86 86) u106 106),Z1402,Z1402⟩,⟨Z2345,Z6858,Z2345,Z2345⟩,⟨(R u127 Z3292 127),Z7683,(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩,⟨⟨Z693,(R (R Z4943 u76 76) u86 86),Z693,Z693⟩,⟨Z1629,Z5654,Z1629,Z1629⟩,⟨(R u49 Z2598 49),(R Z7004 u70 70),(R u49 Z2598 49),(R u49 Z2598 49)⟩,Z3572⟩,⟨⟨(R u87 Z960 87),Z5104,(R u87 Z960 87),(R u87 Z960 87)⟩,⟨Z1923,(R (R (R Z5819 u48 48) u106 106) u112 112),Z1923,Z1923⟩,⟨(R u127 Z2846 127),Z7222,(R u127 Z2846 127),(R u127 Z2846 127)⟩,Z3813⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3864,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z1048,(R Z5155 u124 124),Z1048,Z1048⟩,⟨Z1977,(R (R (R Z5864 u48 48) u112 112) u124 124),Z1977,Z1977⟩,⟨(R u113 Z2946 113),(R (R Z7253 u34 34) u98 98),(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨(R u1 Z213 1),(R Z4624 u106 106),(R u1 Z213 1),(R u1 Z213 1)⟩,⟨Z1316,(R (R (R Z5288 u48 48) u84 84) u112 112),Z1316,Z1316⟩,⟨Z2225,Z6749,Z2225,Z2225⟩,⟨Z3188,Z7479,Z3188,Z3188⟩⟩,⟨⟨(R (R Z511 u76 76) u106 106),(R (R Z4855 u48 48) u112 112),(R (R Z511 u76 76) u106 106),(R (R Z511 u76 76) u106 106)⟩,⟨Z1452,(R (R Z5415 u86 86) u124 124),Z1452,Z1452⟩,⟨(R (R Z2397 u106 106) u112 112),(R Z6912 u70 70),(R (R Z2397 u106 106) u112 112),(R (R Z2397 u106 106) u112 112)⟩,⟨Z3375,(R Z7725 u94 94),Z3375,Z3375⟩⟩,⟨⟨(R u15 Z741 15),(R Z5002 u76 76),(R u15 Z741 15),(R u15 Z741 15)⟩,⟨Z1798,(R (R Z5721 u48 48) u112 112),Z1798,Z1798⟩,⟨(R u49 Z2707 49),(R (R Z7072 u34 34) u98 98),(R u49 Z2707 49),(R u49 Z2707 49)⟩,Z3661⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R Z4034 u48 48) u112 112),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u88 (R u87 Z1158 87) 88),(R (R Z5197 u84 84) u86 86),(R u88 (R u87 Z1158 87) 88),(R u88 (R u87 Z1158 87) 88)⟩,⟨(R u40 Z2036 40),Z6163,(R u40 Z2036 40),(R u40 Z2036 40)⟩,⟨Z2990,Z7295,Z2990,Z2990⟩⟩,⟨⟨Z273,(R (R Z4694 u48 48) u112 112),Z273,Z273⟩,⟨Z1341,(R (R (R Z5336 u48 48) u86 86) u112 112),Z1341,Z1341⟩,⟨Z2256,Z6777,Z2256,Z2256⟩,⟨(R Z3225 u94 94),(R (R (R Z7594 u34 34) u98 98) u116 116),(R Z3225 u94 94),(R Z3225 u94 94)⟩⟩,⟨⟨Z585,(R (R (R Z4885 u48 48) u106 106) u112 112),Z585,Z585⟩,⟨Z1503,(R Z5552 u106 106),Z1503,Z1503⟩,⟨(R u113 Z2526 113),(R (R Z6943 u70 70) u116 116),(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨Z3456,(R (R Z7747 u34 34) u98 98),Z3456,Z3456⟩⟩,⟨⟨(R u79 Z786 79),(R (R Z5039 u76 76) u106 106),(R u79 Z786 79),(R u79 Z786 79)⟩,⟨(R u40 Z1836 40),Z5758,(R u40 Z1836 40),(R u40 Z1836 40)⟩,⟨Z2773,(R (R Z7129 u34 34) u98 98),Z2773,Z2773⟩,Z3706⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z4212 u84 84),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1262,(R Z5235 u84 84),Z1262,Z1262⟩,⟨Z2107,(R (R Z6555 u34 34) u98 98),Z2107,Z2107⟩,⟨(R u127 Z3057 127),(R (R Z7356 u34 34) u98 98),(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R u88 Z396 88),Z4754,(R u88 Z396 88),(R u88 Z396 88)⟩,⟨(R Z1389 u95 95),(R (R Z5366 u86 86) u106 106),(R Z1389 u95 95),(R Z1389 u95 95)⟩,⟨Z2326,(R Z6834 u94 94),Z2326,Z2326⟩,⟨(R u127 Z3253 127),(R (R Z7646 u34 34) u98 98),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R u79 Z658 79),(R (R Z4927 u76 76) u84 84),(R u79 Z658 79),(R u79 Z658 79)⟩,⟨Z1519,(R Z5606 u124 124),Z1519,Z1519⟩,⟨(R u49 Z2543 49),(R (R Z6988 u70 70) u94 94),(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨Z3512,Z7786,Z3512,Z3512⟩⟩,⟨⟨Z888,(R (R (R Z5069 u48 48) u84 84) u112 112),Z888,Z888⟩,⟨Z1896,(R Z5799 u106 106),Z1896,Z1896⟩,⟨(R Z2802 u86 86),(R Z7185 u116 116),(R Z2802 u86 86),(R Z2802 u86 86)⟩,Z3756⟩⟩,⟨⟨⟨Z164,Z4480,Z164,Z164⟩,⟨Z1294,(R (R Z5261 u84 84) u106 106),Z1294,Z1294⟩,⟨Z2146,(R Z6716 u70 70),Z2146,Z2146⟩,⟨Z3097,(R Z7431 u116 116),Z3097,Z3097⟩⟩,⟨⟨Z471,(R Z4789 u86 86),Z471,Z471⟩,⟨Z1406,(R (R Z5388 u86 86) u124 124),Z1406,Z1406⟩,⟨Z2354,Z6876,Z2354,Z2354⟩,⟨Z3317,Z7687,Z3317,Z3317⟩⟩,⟨⟨Z697,(R (R (R Z4950 u76 76) u86 86) u124 124),Z697,Z697⟩,⟨(R u88 Z1650 88),Z5662,(R u88 Z1650 88),(R u88 Z1650 88)⟩,⟨(R u113 Z2634 113),(R Z7029 u70 70),(R u113 Z2634 113),(R u113 Z2634 113)⟩,Z3598⟩,⟨⟨Z973,Z5127,Z973,Z973⟩,⟨(R u40 Z1928 40),(R (R Z5832 u48 48) u112 112),(R u40 Z1928 40),(R u40 Z1928 40)⟩,⟨(R u127 (R u87 Z2852 87) 127),Z7233,(R u127 (R u87 Z2852 87) 127),(R u127 (R u87 Z2852 87) 127)⟩,Z3823⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3874,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1081,Z5164,Z1081,Z1081⟩,⟨Z1989,(R (R (R Z5871 u48 48) u112 112) u124 124),Z1989,Z1989⟩,⟨(R u113 Z2955 113),Z7260,(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R u65 Z238 65),Z4648,(R u65 Z238 65),(R u65 Z238 65)⟩,⟨Z1323,(R (R Z5297 u84 84) u106 106),Z1323,Z1323⟩,⟨Z2235,Z6759,Z2235,Z2235⟩,⟨Z3197,(R Z7487 u116 116),Z3197,Z3197⟩⟩,⟨⟨(R u15 Z531 15),(R Z4861 u106 106),(R u15 Z531 15),(R u15 Z531 15)⟩,⟨Z1471,(R Z5519 u124 124),Z1471,Z1471⟩,⟨(R u63 (R u15 Z2417 15) 63),(R Z6917 u70 70),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨Z3395,(R (R Z7730 u94 94) u116 116),Z3395,Z3395⟩⟩,⟨⟨(R u79 Z747 79),(R Z5011 u76 76),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨Z1809,(R (R (R Z5734 u48 48) u106 106) u112 112),Z1809,Z1809⟩,⟨(R u113 Z2732 113),(R (R Z7097 u34 34) u98 98),(R u113 Z2732 113),(R u113 Z2732 113)⟩,Z3677⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z4096 u76 76) u106 106),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u88 (R u87 Z1165 87) 88),(R (R (R (R Z5204 u48 48) u84 84) u86 86) u112 112),(R u88 (R u87 Z1165 87) 88),(R u88 (R u87 Z1165 87) 88)⟩,⟨(R u40 Z2043 40),(R (R Z6411 u34 34) u98 98),(R u40 Z2043 40),(R u40 Z2043 40)⟩,⟨(R (R Z3012 u106 106) u124 124),(R (R Z7333 u34 34) u98 98),(R (R Z3012 u106 106) u124 124),(R (R Z3012 u106 106) u124 124)⟩⟩,⟨⟨(R u87 (R u79 Z334 79) 87),(R (R Z4712 u48 48) u112 112),(R u87 (R u79 Z334 79) 87),(R u87 (R u79 Z334 79) 87)⟩,⟨Z1366,(R (R (R Z5348 u48 48) u86 86) u112 112),Z1366,Z1366⟩,⟨(R Z2263 u48 48),(R (R Z6783 u34 34) u98 98),(R Z2263 u48 48),(R Z2263 u48 48)⟩,⟨(R Z3229 u94 94),Z7626,(R Z3229 u94 94),(R Z3229 u94 94)⟩⟩,⟨⟨Z590,(R (R Z4898 u48 48) u112 112),Z590,Z590⟩,⟨Z1507,(R (R Z5562 u48 48) u112 112),Z1507,Z1507⟩,⟨(R u113 Z2530 113),(R Z6969 u70 70),(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3465,(R (R Z7757 u34 34) u98 98),Z3465,Z3465⟩⟩,⟨⟨(R u49 (R u1 Z821 1) 49),(R (R (R Z5051 u48 48) u76 76) u112 112),(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨(R (R (R Z1865 u98 98) u104 104) u116 116),(R (R Z5775 u48 48) u112 112),(R (R (R Z1865 u98 98) u104 104) u116 116),(R (R (R Z1865 u98 98) u104 104) u116 116)⟩,⟨Z2777,(R (R (R Z7134 u34 34) u98 98) u116 116),Z2777,Z2777⟩,Z3722⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z4270 u86 86),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1273,(R (R (R Z5243 u48 48) u84 84) u112 112),Z1273,Z1273⟩,⟨Z2122,(R (R Z6563 u34 34) u98 98),Z2122,Z2122⟩,⟨(R Z3068 u124 124),(R (R Z7360 u34 34) u98 98),(R Z3068 u124 124),(R Z3068 u124 124)⟩⟩,⟨⟨(R u1 Z426 1),(R Z4766 u124 124),(R u1 Z426 1),(R u1 Z426 1)⟩,⟨Z1394,(R Z5372 u86 86),Z1394,Z1394⟩,⟨Z2330,(R (R Z6839 u34 34) u98 98),Z2330,Z2330⟩,⟨(R u127 Z3260 127),(R (R Z7650 u34 34) u98 98),(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨Z671,(R (R (R (R Z4933 u48 48) u76 76) u84 84) u112 112),Z671,Z671⟩,⟨Z1525,(R Z5623 u124 124),Z1525,Z1525⟩,⟨(R u49 Z2550 49),(R (R (R Z6992 u34 34) u70 70) u98 98),(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨Z3524,Z7844,Z3524,Z3524⟩⟩,⟨⟨(R (R Z912 u84 84) u86 86),(R Z5076 u86 86),(R (R Z912 u84 84) u86 86),(R (R Z912 u84 84) u86 86)⟩,⟨Z1905,(R (R Z5807 u48 48) u112 112),Z1905,Z1905⟩,⟨Z2806,(R Z7191 u94 94),Z2806,Z2806⟩,Z3771⟩⟩,⟨⟨⟨Z180,(R (R Z4500 u48 48) u112 112),Z180,Z180⟩,⟨Z1298,(R Z5268 u84 84),Z1298,Z1298⟩,⟨Z2155,(R Z6726 u70 70),Z2155,Z2155⟩,⟨(R u63 Z3140 63),(R Z7440 u94 94),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨Z480,(R (R (R Z4795 u48 48) u86 86) u112 112),Z480,Z480⟩,⟨Z1410,(R (R Z5398 u86 86) u106 106),Z1410,Z1410⟩,⟨Z2365,(R Z6884 u70 70),Z2365,Z2365⟩,⟨Z3321,(R (R (R Z7692 u34 34) u94 94) u98 98),Z3321,Z3321⟩⟩,⟨⟨(R Z719 u70 70),(R Z4969 u76 76),(R Z719 u70 70),(R Z719 u70 70)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5679,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨Z2658,(R (R Z7035 u70 70) u116 116),Z2658,Z2658⟩,Z3615⟩,⟨⟨Z980,Z5135,Z980,Z980⟩,⟨(R u40 Z1938 40),(R (R (R Z5839 u48 48) u106 106) u112 112),(R u40 Z1938 40),(R u40 Z1938 40)⟩,⟨Z2870,Z7237,Z2870,Z2870⟩,Z3832⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3879,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1085,(R (R Z5179 u48 48) u112 112),Z1085,Z1085⟩,⟨Z2022,(R (R (R Z6061 u34 34) u70 70) u98 98),Z2022,Z2022⟩,⟨Z2965,(R Z7284 u116 116),Z2965,Z2965⟩⟩,⟨⟨Z262,(R (R (R Z4658 u48 48) u106 106) u112 112),Z262,Z262⟩,⟨Z1330,(R (R (R (R Z5308 u48 48) u84 84) u112 112) u124 124),Z1330,Z1330⟩,⟨Z2240,Z6763,Z2240,Z2240⟩,⟨Z3201,Z7573,Z3201,Z3201⟩⟩,⟨⟨(R u79 Z556 79),Z4867,(R u79 Z556 79),(R u79 Z556 79)⟩,⟨Z1493,Z5532,Z1493,Z1493⟩,⟨(R u127 (R u79 Z2446 79) 127),(R Z6927 u70 70),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨Z3417,(R (R Z7737 u34 34) u98 98),Z3417,Z3417⟩⟩,⟨⟨(R (R u79 Z757 79) u95 95),(R Z5018 u76 76),(R (R u79 Z757 79) u95 95),(R (R u79 Z757 79) u95 95)⟩,⟨Z1815,(R (R Z5743 u48 48) u112 112),Z1815,Z1815⟩,⟨(R u113 Z2744 113),Z7114,(R u113 Z2744 113),(R u113 Z2744 113)⟩,Z3692⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4126 u86 86),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u88 (R u87 Z1218 87) 88),(R Z5222 u84 84),(R u88 (R u87 Z1218 87) 88),(R u88 (R u87 Z1218 87) 88)⟩,⟨(R (R u40 Z2052 40) u48 48),(R (R Z6455 u34 34) u98 98),(R (R u40 Z2052 40) u48 48),(R (R u40 Z2052 40) u48 48)⟩,⟨(R Z3016 u106 106),Z7341,(R Z3016 u106 106),(R Z3016 u106 106)⟩⟩,⟨⟨(R u87 (R u79 Z343 79) 87),(R Z4733 u76 76),(R u87 (R u79 Z343 79) 87),(R u87 (R u79 Z343 79) 87)⟩,⟨Z1375,(R Z5353 u86 86),Z1375,Z1375⟩,⟨(R (R (R Z2292 u76 76) u106 106) u124 124),Z6813,(R (R (R Z2292 u76 76) u106 106) u124 124),(R (R (R Z2292 u76 76) u106 106) u124 124)⟩,⟨(R u63 Z3239 63),(R Z7637 u94 94),(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩,⟨⟨(R u15 Z622 15),(R (R Z4905 u76 76) u86 86),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨Z1511,(R (R Z5573 u48 48) u112 112),Z1511,Z1511⟩,⟨(R u113 Z2534 113),(R Z6974 u70 70),(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3493,(R (R Z7761 u34 34) u98 98),Z3493,Z3493⟩⟩,⟨⟨(R u113 (R u65 Z847 65) 113),(R (R Z5057 u84 84) u86 86),(R u113 (R u65 Z847 65) 113),(R u113 (R u65 Z847 65) 113)⟩,⟨(R (R Z1869 u104 104) u116 116),(R (R (R Z5784 u48 48) u112 112) u124 124),(R (R Z1869 u104 104) u116 116),(R (R Z1869 u104 104) u116 116)⟩,⟨Z2782,(R Z7164 u116 116),Z2782,Z2782⟩,Z3730⟩⟩,⟨⟨⟨(R u65 Z130 65),(R (R (R Z4298 u48 48) u86 86) u112 112),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1286,(R Z5248 u84 84),Z1286,Z1286⟩,⟨(R Z2133 u106 106),Z6655,(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨Z3086,(R Z7395 u116 116),Z3086,Z3086⟩⟩,⟨⟨(R u65 Z441 65),(R Z4774 u84 84),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1398,(R Z5379 u86 86),Z1398,Z1398⟩,⟨Z2341,(R (R Z6844 u34 34) u98 98),Z2341,Z2341⟩,⟨(R u63 Z3268 63),(R Z7675 u116 116),(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨Z689,(R (R Z4939 u76 76) u86 86),Z689,Z689⟩,⟨(R u63 (R u15 Z1572 15) 63),(R (R Z5647 u48 48) u112 112),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R (R Z2593 u98 98) u116 116),(R (R (R Z6997 u34 34) u70 70) u98 98),(R (R Z2593 u98 98) u116 116),(R (R Z2593 u98 98) u116 116)⟩,⟨Z3557,(R Z7852 u116 116),Z3557,Z3557⟩⟩,⟨⟨Z917,(R (R (R Z5084 u48 48) u86 86) u112 112),Z917,Z917⟩,⟨Z1918,(R Z5814 u124 124),Z1918,Z1918⟩,⟨(R u127 Z2834 127),(R Z7199 u116 116),(R u127 Z2834 127),(R u127 Z2834 127)⟩,Z3795⟩⟩,⟨⟨⟨(R (R Z191 u76 76) u84 84),(R Z4548 u124 124),(R (R Z191 u76 76) u84 84),(R (R Z191 u76 76) u84 84)⟩,⟨Z1302,(R Z5276 u84 84),Z1302,Z1302⟩,⟨Z2210,(R Z6730 u70 70),Z2210,Z2210⟩,⟨(R u127 Z3154 127),(R (R Z7444 u34 34) u98 98),(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨Z485,(R (R Z4822 u48 48) u112 112),Z485,Z485⟩,⟨Z1414,(R (R Z5402 u86 86) u106 106),Z1414,Z1414⟩,⟨(R Z2369 u48 48),(R (R Z6890 u70 70) u94 94),(R Z2369 u48 48),(R Z2369 u48 48)⟩,⟨Z3327,(R (R (R Z7696 u34 34) u94 94) u98 98),Z3327,Z3327⟩⟩,⟨⟨(R (R Z723 u70 70) u94 94),(R Z4980 u76 76),(R (R Z723 u70 70) u94 94),(R (R Z723 u70 70) u94 94)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R Z5698 u48 48) u112 112),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨Z2667,(R Z7042 u94 94),Z2667,Z2667⟩,Z3619⟩,⟨⟨Z990,(R Z5141 u106 106),Z990,Z990⟩,⟨(R Z1949 u34 34),(R (R (R (R Z5848 u48 48) u106 106) u112 112) u124 124),(R Z1949 u34 34),(R Z1949 u34 34)⟩,⟨(R u88 Z2900 88),(R Z7243 u94 94),(R u88 Z2900 88),(R u88 Z2900 88)⟩,Z3848⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3861,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z1023,(R Z5150 u106 106),Z1023,Z1023⟩,⟨(R (R Z1974 u70 70) u104 104),(R (R (R Z5858 u48 48) u112 112) u124 124),(R (R Z1974 u70 70) u104 104),(R (R Z1974 u70 70) u104 104)⟩,⟨(R u49 Z2932 49),(R (R Z7249 u34 34) u98 98),(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R u1 Z199 1),(R (R Z4608 u48 48) u112 112),(R u1 Z199 1),(R u1 Z199 1)⟩,⟨Z1307,(R (R Z5283 u84 84) u124 124),Z1307,Z1307⟩,⟨Z2219,Z6744,Z2219,Z2219⟩,⟨(R u127 Z3166 127),(R (R (R Z7450 u34 34) u98 98) u116 116),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R (R Z508 u76 76) u106 106),(R (R Z4845 u48 48) u112 112),(R (R Z508 u76 76) u106 106),(R (R Z508 u76 76) u106 106)⟩,⟨(R (R (R Z1445 u76 76) u84 84) u124 124),(R (R (R Z5412 u48 48) u86 86) u112 112),(R (R (R Z1445 u76 76) u84 84) u124 124),(R (R (R Z1445 u76 76) u84 84) u124 124)⟩,⟨Z2394,(R Z6905 u70 70),Z2394,Z2394⟩,⟨Z3359,(R Z7722 u94 94),Z3359,Z3359⟩⟩,⟨⟨(R u15 Z732 15),(R Z4991 u76 76),(R u15 Z732 15),(R u15 Z732 15)⟩,⟨Z1789,(R Z5710 u106 106),Z1789,Z1789⟩,⟨(R u49 Z2701 49),(R (R Z7058 u34 34) u98 98),(R u49 Z2701 49),(R u49 Z2701 49)⟩,Z3647⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3885,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1096,Z5191,Z1096,Z1096⟩,⟨(R u40 Z2031 40),(R (R Z6131 u34 34) u98 98),(R u40 Z2031 40),(R u40 Z2031 40)⟩,⟨Z2987,(R Z7290 u116 116),Z2987,Z2987⟩⟩,⟨⟨Z270,(R (R Z4678 u48 48) u112 112),Z270,Z270⟩,⟨Z1338,(R Z5330 u86 86),Z1338,Z1338⟩,⟨Z2250,Z6774,Z2250,Z2250⟩,⟨Z3215,(R Z7587 u94 94),Z3215,Z3215⟩⟩,⟨⟨Z579,(R Z4874 u124 124),Z579,Z579⟩,⟨(R Z1499 u95 95),(R Z5544 u106 106),(R Z1499 u95 95),(R Z1499 u95 95)⟩,⟨(R u49 Z2518 49),(R (R (R Z6936 u34 34) u70 70) u98 98),(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨Z3436,(R (R Z7744 u34 34) u98 98),Z3436,Z3436⟩⟩,⟨⟨(R u15 Z763 15),(R (R Z5027 u76 76) u124 124),(R u15 Z763 15),(R u15 Z763 15)⟩,⟨(R u40 Z1825 40),(R Z5752 u124 124),(R u40 Z1825 40),(R u40 Z1825 40)⟩,⟨Z2767,(R (R Z7125 u94 94) u116 116),Z2767,Z2767⟩,Z3701⟩⟩,⟨⟨⟨(R u1 Z91 1),(R (R Z4176 u48 48) u112 112),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1257,(R (R (R Z5231 u48 48) u84 84) u112 112),Z1257,Z1257⟩,⟨Z2083,(R (R Z6547 u34 34) u98 98),Z2083,Z2083⟩,⟨(R u63 Z3025 63),(R Z7351 u94 94),(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R u40 Z366 40),(R (R (R Z4747 u48 48) u76 76) u112 112),(R u40 Z366 40),(R u40 Z366 40)⟩,⟨Z1383,(R Z5362 u86 86),Z1383,Z1383⟩,⟨Z2317,(R Z6826 u116 116),Z2317,Z2317⟩,⟨(R u127 Z3248 127),(R Z7642 u94 94),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨(R u79 Z648 79),(R (R Z4924 u76 76) u84 84),(R u79 Z648 79),(R u79 Z648 79)⟩,⟨Z1516,Z5598,Z1516,Z1516⟩,⟨(R u113 Z2540 113),(R Z6981 u70 70),(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨Z3505,(R (R (R Z7766 u34 34) u98 98) u116 116),Z3505,Z3505⟩⟩,⟨⟨Z875,(R Z5063 u84 84),Z875,Z875⟩,⟨Z1892,(R Z5794 u124 124),Z1892,Z1892⟩,⟨Z2796,(R (R Z7178 u34 34) u98 98),Z2796,Z2796⟩,Z3741⟩⟩,⟨⟨⟨Z160,(R Z4444 u106 106),Z160,Z160⟩,⟨Z1291,(R Z5258 u84 84),Z1291,Z1291⟩,⟨Z2140,(R Z6713 u70 70),Z2140,Z2140⟩,⟨Z3094,(R Z7423 u94 94),Z3094,Z3094⟩⟩,⟨⟨(R u65 Z452 65),(R Z4785 u86 86),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1403,(R Z5384 u86 86),Z1403,Z1403⟩,⟨Z2347,(R Z6860 u116 116),Z2347,Z2347⟩,⟨(R u127 Z3294 127),Z7684,(R u127 Z3294 127),(R u127 Z3294 127)⟩⟩,⟨⟨Z694,(R (R (R Z4945 u76 76) u86 86) u106 106),Z694,Z694⟩,⟨(R Z1630 u24 24),(R (R Z5659 u48 48) u112 112),(R Z1630 u24 24),(R Z1630 u24 24)⟩,⟨(R u49 Z2610 49),(R Z7011 u70 70),(R u49 Z2610 49),(R u49 Z2610 49)⟩,Z3578⟩,⟨⟨(R u87 Z961 87),Z5105,(R u87 Z961 87),(R u87 Z961 87)⟩,⟨Z1924,(R (R Z5821 u106 106) u124 124),Z1924,Z1924⟩,⟨(R u127 (R u87 Z2847 87) 127),Z7226,(R u127 (R u87 Z2847 87) 127),(R u127 (R u87 Z2847 87) 127)⟩,Z3814⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3866,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u87 Z1063 87),Z5156,(R u87 Z1063 87),(R u87 Z1063 87)⟩,⟨(R u40 Z1978 40),(R (R Z5865 u48 48) u112 112),(R u40 Z1978 40),(R u40 Z1978 40)⟩,⟨(R u113 Z2947 113),(R (R (R Z7254 u34 34) u98 98) u116 116),(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨(R u65 Z232 65),Z4632,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1317,(R (R Z5290 u84 84) u124 124),Z1317,Z1317⟩,⟨Z2229,Z6752,Z2229,Z2229⟩,⟨Z3194,(R Z7480 u116 116),Z3194,Z3194⟩⟩,⟨⟨Z512,Z4858,Z512,Z512⟩,⟨Z1453,(R Z5416 u86 86),Z1453,Z1453⟩,⟨(R Z2398 u112 112),(R Z6913 u70 70),(R Z2398 u112 112),(R Z2398 u112 112)⟩,⟨Z3376,(R Z7726 u94 94),Z3376,Z3376⟩⟩,⟨⟨(R u79 Z742 79),(R Z5003 u76 76),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨Z1799,(R Z5723 u124 124),Z1799,Z1799⟩,⟨(R u49 Z2719 49),Z7077,(R u49 Z2719 49),(R u49 Z2719 49)⟩,Z3663⟩⟩,⟨⟨⟨Z35,(R (R Z4036 u48 48) u112 112),Z35,Z35⟩,⟨(R u88 (R u87 Z1159 87) 88),(R (R Z5198 u84 84) u86 86),(R u88 (R u87 Z1159 87) 88),(R u88 (R u87 Z1159 87) 88)⟩,⟨(R u40 Z2037 40),(R (R Z6195 u34 34) u98 98),(R u40 Z2037 40),(R u40 Z2037 40)⟩,⟨Z2991,(R (R Z7297 u34 34) u98 98),Z2991,Z2991⟩⟩,⟨⟨(R u15 Z309 15),(R (R Z4696 u48 48) u112 112),(R u15 Z309 15),(R u15 Z309 15)⟩,⟨Z1343,(R Z5337 u86 86),Z1343,Z1343⟩,⟨Z2257,Z6778,Z2257,Z2257⟩,⟨(R Z3226 u94 94),(R (R Z7595 u34 34) u98 98),(R Z3226 u94 94),(R Z3226 u94 94)⟩⟩,⟨⟨Z586,(R (R Z4887 u106 106) u124 124),Z586,Z586⟩,⟨Z1504,(R (R Z5555 u48 48) u112 112),Z1504,Z1504⟩,⟨(R u113 Z2527 113),(R Z6945 u70 70),(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨Z3460,(R (R Z7754 u34 34) u98 98),Z3460,Z3460⟩⟩,⟨⟨(R u79 Z787 79),(R (R (R Z5040 u76 76) u106 106) u124 124),(R u79 Z787 79),(R u79 Z787 79)⟩,⟨(R u40 Z1837 40),Z5760,(R u40 Z1837 40),(R u40 Z1837 40)⟩,⟨Z2774,(R (R Z7131 u34 34) u98 98),Z2774,Z2774⟩,Z3713⟩⟩,⟨⟨⟨(R u65 Z116 65),(R (R (R Z4238 u48 48) u84 84) u112 112),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1264,(R Z5236 u84 84),Z1264,Z1264⟩,⟨Z2108,(R (R (R Z6557 u34 34) u98 98) u116 116),Z2108,Z2108⟩,⟨(R u127 Z3061 127),(R (R Z7357 u34 34) u98 98),(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R (R Z401 u70 70) u104 104),Z4758,(R (R Z401 u70 70) u104 104),(R (R Z401 u70 70) u104 104)⟩,⟨(R Z1390 u95 95),(R (R (R Z5369 u48 48) u86 86) u112 112),(R Z1390 u95 95),(R Z1390 u95 95)⟩,⟨Z2327,(R Z6835 u94 94),Z2327,Z2327⟩,⟨(R u127 Z3254 127),(R (R Z7647 u34 34) u98 98),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R u79 Z659 79),(R (R Z4928 u76 76) u84 84),(R u79 Z659 79),(R u79 Z659 79)⟩,⟨Z1520,(R (R Z5613 u48 48) u112 112),Z1520,Z1520⟩,⟨(R u49 Z2545 49),(R (R (R Z6989 u70 70) u94 94) u116 116),(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨Z3517,Z7807,Z3517,Z3517⟩⟩,⟨⟨Z889,(R (R Z5071 u84 84) u124 124),Z889,Z889⟩,⟨Z1899,(R (R Z5800 u106 106) u124 124),Z1899,Z1899⟩,⟨(R Z2803 u86 86),Z7186,(R Z2803 u86 86),(R Z2803 u86 86)⟩,Z3763⟩⟩,⟨⟨⟨Z166,Z4484,Z166,Z166⟩,⟨Z1295,(R (R (R Z5264 u48 48) u84 84) u112 112),Z1295,Z1295⟩,⟨Z2148,(R Z6719 u70 70),Z2148,Z2148⟩,⟨Z3124,Z7432,Z3124,Z3124⟩⟩,⟨⟨Z472,(R Z4790 u86 86),Z472,Z472⟩,⟨Z1407,(R Z5389 u86 86),Z1407,Z1407⟩,⟨Z2355,(R Z6878 u116 116),Z2355,Z2355⟩,⟨Z3318,(R (R (R Z7688 u34 34) u94 94) u98 98),Z3318,Z3318⟩⟩,⟨⟨Z704,(R (R Z4951 u76 76) u86 86),Z704,Z704⟩,⟨(R u88 Z1652 88),(R (R Z5668 u48 48) u112 112),(R u88 Z1652 88),(R u88 Z1652 88)⟩,⟨(R u113 Z2635 113),(R Z7030 u70 70),(R u113 Z2635 113),(R u113 Z2635 113)⟩,Z3602⟩,⟨⟨Z974,Z5128,Z974,Z974⟩,⟨Z1932,(R (R (R Z5833 u48 48) u112 112) u124 124),Z1932,Z1932⟩,⟨Z2859,Z7234,Z2859,Z2859⟩,Z3828⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3875,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1082,(R (R Z5168 u48 48) u112 112),Z1082,Z1082⟩,⟨Z2015,(R Z5872 u124 124),Z2015,Z2015⟩,⟨(R u113 Z2956 113),Z7267,(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R u65 Z239 65),(R Z4649 u106 106),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1324,(R (R (R Z5299 u48 48) u84 84) u112 112),Z1324,Z1324⟩,⟨Z2236,Z6760,Z2236,Z2236⟩,⟨Z3198,Z7488,Z3198,Z3198⟩⟩,⟨⟨(R u79 Z550 79),(R (R Z4864 u48 48) u112 112),(R u79 Z550 79),(R u79 Z550 79)⟩,⟨Z1490,Z5521,Z1490,Z1490⟩,⟨(R u63 (R u15 Z2420 15) 63),(R Z6920 u70 70),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨Z3397,(R (R Z7731 u94 94) u116 116),Z3397,Z3397⟩⟩,⟨⟨(R u79 Z748 79),(R Z5012 u76 76),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨Z1812,(R (R Z5736 u106 106) u124 124),Z1812,Z1812⟩,⟨(R u113 Z2733 113),Z7102,(R u113 Z2733 113),(R u113 Z2733 113)⟩,Z3689⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R (R Z4106 u48 48) u76 76) u112 112),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R (R u87 Z1181 87) u95 95),(R (R Z5205 u84 84) u86 86),(R (R u87 Z1181 87) u95 95),(R (R u87 Z1181 87) u95 95)⟩,⟨(R u40 Z2046 40),Z6431,(R u40 Z2046 40),(R u40 Z2046 40)⟩,⟨(R Z3013 u124 124),Z7338,(R Z3013 u124 124),(R Z3013 u124 124)⟩⟩,⟨⟨(R u79 Z335 79),(R (R (R Z4716 u48 48) u112 112) u124 124),(R u79 Z335 79),(R u79 Z335 79)⟩,⟨Z1369,(R Z5349 u86 86),Z1369,Z1369⟩,⟨(R (R (R Z2289 u106 106) u112 112) u124 124),Z6788,(R (R (R Z2289 u106 106) u112 112) u124 124),(R (R (R Z2289 u106 106) u112 112) u124 124)⟩,⟨(R u63 Z3233 63),(R (R (R Z7633 u34 34) u94 94) u98 98),(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨Z591,(R (R (R Z4899 u48 48) u112 112) u124 124),Z591,Z591⟩,⟨Z1508,(R (R (R Z5568 u48 48) u106 106) u112 112),Z1508,Z1508⟩,⟨(R u113 Z2531 113),(R (R Z6971 u70 70) u94 94),(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3488,(R (R Z7758 u34 34) u98 98),Z3488,Z3488⟩⟩,⟨⟨(R u49 (R u1 Z827 1) 49),(R (R (R (R Z5052 u48 48) u76 76) u112 112) u124 124),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨(R (R Z1866 u98 98) u104 104),(R (R Z5779 u48 48) u112 112),(R (R Z1866 u98 98) u104 104),(R (R Z1866 u98 98) u104 104)⟩,⟨Z2778,(R (R Z7135 u34 34) u98 98),Z2778,Z2778⟩,Z3724⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z4278 u86 86),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1282,(R (R Z5245 u84 84) u124 124),Z1282,Z1282⟩,⟨Z2125,(R (R Z6567 u34 34) u98 98),Z2125,Z2125⟩,⟨Z3073,(R (R Z7361 u34 34) u98 98),Z3073,Z3073⟩⟩,⟨⟨(R u65 Z434 65),(R (R Z4768 u84 84) u86 86),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1395,(R Z5373 u86 86),Z1395,Z1395⟩,⟨Z2338,(R (R Z6840 u34 34) u98 98),Z2338,Z2338⟩,⟨(R u127 (R Z3263 u95 95) 127),(R (R Z7651 u34 34) u98 98),(R u127 (R Z3263 u95 95) 127),(R u127 (R Z3263 u95 95) 127)⟩⟩,⟨⟨Z676,(R (R (R Z4935 u76 76) u84 84) u124 124),Z676,Z676⟩,⟨Z1526,(R (R Z5628 u48 48) u112 112),Z1526,Z1526⟩,⟨(R u113 Z2572 113),(R (R (R Z6993 u34 34) u70 70) u98 98),(R u113 Z2572 113),(R u113 Z2572 113)⟩,⟨Z3531,Z7845,Z3531,Z3531⟩⟩,⟨⟨(R (R Z913 u84 84) u86 86),(R Z5078 u86 86),(R (R Z913 u84 84) u86 86),(R (R Z913 u84 84) u86 86)⟩,⟨Z1906,(R (R Z5811 u48 48) u112 112),Z1906,Z1906⟩,⟨(R u63 Z2808 63),(R (R Z7192 u34 34) u98 98),(R u63 Z2808 63),(R u63 Z2808 63)⟩,Z3774⟩⟩,⟨⟨⟨(R (R Z188 u76 76) u84 84),Z4512,(R (R Z188 u76 76) u84 84),(R (R Z188 u76 76) u84 84)⟩,⟨Z1299,(R (R Z5270 u84 84) u106 106),Z1299,Z1299⟩,⟨(R Z2158 u34 34),(R Z6727 u70 70),(R Z2158 u34 34),(R Z2158 u34 34)⟩,⟨(R u127 Z3151 127),(R (R Z7441 u94 94) u116 116),(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨Z482,(R (R Z4797 u86 86) u124 124),Z482,Z482⟩,⟨Z1411,(R (R (R (R Z5399 u48 48) u86 86) u106 106) u112 112),Z1411,Z1411⟩,⟨Z2366,(R Z6886 u70 70),Z2366,Z2366⟩,⟨Z3323,(R (R (R Z7693 u34 34) u94 94) u98 98),Z3323,Z3323⟩⟩,⟨⟨(R Z720 u94 94),(R Z4970 u76 76),(R Z720 u94 94),(R Z720 u94 94)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R Z5683 u48 48) u112 112),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨Z2664,(R Z7036 u70 70),Z2664,Z2664⟩,Z3616⟩,⟨⟨Z984,(R Z5136 u124 124),Z984,Z984⟩,⟨(R u40 Z1939 40),(R Z5840 u106 106),(R u40 Z1939 40),(R u40 Z1939 40)⟩,⟨(R u40 Z2871 40),(R (R (R Z7238 u34 34) u94 94) u98 98),(R u40 Z2871 40),(R u40 Z2871 40)⟩,Z3842⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3880,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1086,(R (R Z5183 u48 48) u112 112),Z1086,Z1086⟩,⟨(R Z2024 u104 104),(R (R (R Z6063 u34 34) u70 70) u98 98),(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨Z2977,Z7285,Z2977,Z2977⟩⟩,⟨⟨Z263,(R (R (R Z4659 u48 48) u106 106) u112 112),Z263,Z263⟩,⟨Z1334,(R (R (R Z5309 u48 48) u84 84) u112 112),Z1334,Z1334⟩,⟨Z2241,Z6764,Z2241,Z2241⟩,⟨Z3208,Z7577,Z3208,Z3208⟩⟩,⟨⟨(R u79 Z557 79),Z4868,(R u79 Z557 79),(R u79 Z557 79)⟩,⟨(R (R Z1494 u94 94) u95 95),(R Z5535 u106 106),(R (R Z1494 u94 94) u95 95),(R (R Z1494 u94 94) u95 95)⟩,⟨(R u127 (R u79 Z2447 79) 127),(R (R Z6929 u70 70) u116 116),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨Z3418,(R (R (R Z7738 u34 34) u98 98) u116 116),Z3418,Z3418⟩⟩,⟨⟨Z758,(R (R Z5019 u76 76) u124 124),Z758,Z758⟩,⟨Z1817,(R (R Z5747 u48 48) u112 112),Z1817,Z1817⟩,⟨(R u113 Z2745 113),Z7117,(R u113 Z2745 113),(R u113 Z2745 113)⟩,Z3694⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4142,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u88 Z1228 88),(R Z5224 u84 84),(R u88 Z1228 88),(R u88 Z1228 88)⟩,⟨(R u40 Z2053 40),(R (R (R Z6495 u34 34) u94 94) u98 98),(R u40 Z2053 40),(R u40 Z2053 40)⟩,⟨(R (R Z3017 u106 106) u124 124),(R (R (R Z7343 u34 34) u94 94) u98 98),(R (R Z3017 u106 106) u124 124),(R (R Z3017 u106 106) u124 124)⟩⟩,⟨⟨(R u79 Z344 79),(R (R Z4734 u76 76) u84 84),(R u79 Z344 79),(R u79 Z344 79)⟩,⟨Z1376,(R Z5354 u86 86),Z1376,Z1376⟩,⟨(R (R (R Z2293 u76 76) u112 112) u124 124),(R Z6818 u94 94),(R (R (R Z2293 u76 76) u112 112) u124 124),(R (R (R Z2293 u76 76) u112 112) u124 124)⟩,⟨(R u63 Z3241 63),(R Z7638 u94 94),(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨(R u15 Z634 15),(R Z4911 u76 76),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨Z1512,(R (R Z5577 u48 48) u112 112),Z1512,Z1512⟩,⟨(R u113 Z2535 113),(R Z6977 u70 70),(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨Z3495,(R (R Z7762 u34 34) u98 98),Z3495,Z3495⟩⟩,⟨⟨(R u113 (R u65 Z853 65) 113),(R Z5059 u84 84),(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨(R (R (R Z1870 u98 98) u104 104) u116 116),(R (R Z5785 u48 48) u112 112),(R (R (R Z1870 u98 98) u104 104) u116 116),(R (R (R Z1870 u98 98) u104 104) u116 116)⟩,⟨Z2787,Z7166,Z2787,Z2787⟩,Z3733⟩⟩,⟨⟨⟨Z139,(R (R (R Z4300 u48 48) u86 86) u112 112),Z139,Z139⟩,⟨Z1287,(R (R Z5251 u84 84) u106 106),Z1287,Z1287⟩,⟨(R Z2134 u106 106),(R Z6663 u116 116),(R Z2134 u106 106),(R Z2134 u106 106)⟩,⟨Z3087,(R Z7396 u116 116),Z3087,Z3087⟩⟩,⟨⟨(R u65 Z446 65),(R Z4775 u84 84),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1399,(R (R Z5380 u86 86) u124 124),Z1399,Z1399⟩,⟨Z2342,(R (R (R Z6845 u34 34) u98 98) u116 116),Z2342,Z2342⟩,⟨(R u63 Z3269 63),(R Z7679 u116 116),(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨Z690,(R (R Z4940 u76 76) u86 86),Z690,Z690⟩,⟨Z1606,(R (R (R Z5648 u48 48) u112 112) u124 124),Z1606,Z1606⟩,⟨Z2594,(R (R (R (R Z6998 u34 34) u70 70) u98 98) u116 116),Z2594,Z2594⟩,Z3560⟩,⟨⟨(R Z940 u23 23),(R Z5085 u86 86),(R Z940 u23 23),(R Z940 u23 23)⟩,⟨Z1919,Z5815,Z1919,Z1919⟩,⟨(R u127 Z2837 127),Z7215,(R u127 Z2837 127),(R u127 Z2837 127)⟩,Z3799⟩⟩,⟨⟨⟨(R (R Z192 u76 76) u84 84),(R (R Z4574 u48 48) u112 112),(R (R Z192 u76 76) u84 84),(R (R Z192 u76 76) u84 84)⟩,⟨Z1303,(R Z5277 u84 84),Z1303,Z1303⟩,⟨Z2212,Z6731,Z2212,Z2212⟩,⟨(R u127 Z3162 127),(R (R Z7445 u34 34) u98 98),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨Z491,Z4828,Z491,Z491⟩,⟨Z1421,(R (R (R Z5404 u48 48) u86 86) u112 112),Z1421,Z1421⟩,⟨(R Z2370 u48 48),(R (R (R Z6891 u34 34) u70 70) u98 98),(R Z2370 u48 48),(R Z2370 u48 48)⟩,⟨Z3328,(R Z7700 u94 94),Z3328,Z3328⟩⟩,⟨⟨(R u15 Z726 15),(R Z4982 u76 76),(R u15 Z726 15),(R u15 Z726 15)⟩,⟨Z1765,(R (R Z5702 u48 48) u112 112),Z1765,Z1765⟩,⟨Z2668,(R (R Z7043 u34 34) u98 98),Z2668,Z2668⟩,Z3620⟩,⟨⟨(R Z991 u24 24),(R (R Z5144 u48 48) u112 112),(R Z991 u24 24),(R Z991 u24 24)⟩,⟨Z1958,(R (R (R Z5849 u48 48) u106 106) u112 112),Z1958,Z1958⟩,⟨(R (R Z2906 u104 104) u116 116),(R Z7244 u94 94),(R (R Z2906 u104 104) u116 116),(R (R Z2906 u104 104) u116 116)⟩,Z3854⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3862,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z1031,(R (R Z5153 u48 48) u112 112),Z1031,Z1031⟩,⟨(R (R Z1975 u70 70) u98 98),(R (R Z5859 u48 48) u112 112),(R (R Z1975 u70 70) u98 98),(R (R Z1975 u70 70) u98 98)⟩,⟨(R u113 Z2940 113),(R (R Z7251 u34 34) u98 98),(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨(R u1 Z200 1),Z4610,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1308,(R Z5284 u84 84),Z1308,Z1308⟩,⟨Z2223,(R Z6745 u116 116),Z2223,Z2223⟩,⟨Z3175,(R (R Z7451 u34 34) u98 98),Z3175,Z3175⟩⟩,⟨⟨(R (R Z509 u76 76) u106 106),Z4848,(R (R Z509 u76 76) u106 106),(R (R Z509 u76 76) u106 106)⟩,⟨(R (R (R Z1446 u76 76) u84 84) u124 124),(R (R (R (R Z5413 u48 48) u86 86) u112 112) u124 124),(R (R (R Z1446 u76 76) u84 84) u124 124),(R (R (R Z1446 u76 76) u84 84) u124 124)⟩,⟨(R (R Z2395 u106 106) u112 112),(R (R Z6906 u70 70) u94 94),(R (R Z2395 u106 106) u112 112),(R (R Z2395 u106 106) u112 112)⟩,⟨Z3372,(R Z7723 u94 94),Z3372,Z3372⟩⟩,⟨⟨(R u15 Z735 15),(R Z4992 u76 76),(R u15 Z735 15),(R u15 Z735 15)⟩,⟨Z1796,(R (R Z5713 u48 48) u112 112),Z1796,Z1796⟩,⟨(R u49 Z2705 49),(R Z7065 u116 116),(R u49 Z2705 49),(R u49 Z2705 49)⟩,Z3649⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3886,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R Z1102 u24 24),(R Z5192 u124 124),(R Z1102 u24 24),(R Z1102 u24 24)⟩,⟨(R u40 Z2033 40),Z6151,(R u40 Z2033 40),(R u40 Z2033 40)⟩,⟨Z2988,(R Z7291 u116 116),Z2988,Z2988⟩⟩,⟨⟨Z271,(R (R Z4680 u48 48) u112 112),Z271,Z271⟩,⟨(R Z1339 u94 94),(R Z5331 u86 86),(R Z1339 u94 94),(R Z1339 u94 94)⟩,⟨Z2251,Z6775,Z2251,Z2251⟩,⟨Z3217,(R (R Z7589 u34 34) u98 98),Z3217,Z3217⟩⟩,⟨⟨Z580,Z4875,Z580,Z580⟩,⟨Z1501,(R (R Z5547 u48 48) u112 112),Z1501,Z1501⟩,⟨(R u49 Z2524 49),(R Z6941 u70 70),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3437,(R (R (R Z7745 u34 34) u98 98) u116 116),Z3437,Z3437⟩⟩,⟨⟨(R u15 Z764 15),(R (R (R Z5032 u48 48) u76 76) u112 112),(R u15 Z764 15),(R u15 Z764 15)⟩,⟨Z1828,Z5753,Z1828,Z1828⟩,⟨Z2768,(R Z7127 u94 94),Z2768,Z2768⟩,Z3703⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4188,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1259,(R Z5232 u84 84),Z1259,Z1259⟩,⟨Z2084,(R (R Z6551 u34 34) u98 98),Z2084,Z2084⟩,⟨(R u63 Z3037 63),(R Z7352 u94 94),(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R Z374 u24 24),(R Z4750 u76 76),(R Z374 u24 24),(R Z374 u24 24)⟩,⟨Z1387,(R Z5363 u86 86),Z1387,Z1387⟩,⟨Z2318,Z6827,Z2318,Z2318⟩,⟨(R u127 Z3249 127),(R (R Z7643 u34 34) u98 98),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨(R u79 Z656 79),(R (R Z4925 u76 76) u84 84),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨Z1517,Z5599,Z1517,Z1517⟩,⟨Z2541,(R (R (R (R Z6982 u34 34) u70 70) u94 94) u98 98),Z2541,Z2541⟩,⟨Z3506,(R (R (R Z7767 u34 34) u98 98) u116 116),Z3506,Z3506⟩⟩,⟨⟨Z885,(R Z5064 u84 84),Z885,Z885⟩,⟨Z1893,(R Z5796 u106 106),Z1893,Z1893⟩,⟨Z2800,Z7183,Z2800,Z2800⟩,Z3745⟩⟩,⟨⟨⟨Z161,(R (R Z4456 u48 48) u112 112),Z161,Z161⟩,⟨Z1292,(R Z5259 u84 84),Z1292,Z1292⟩,⟨Z2142,(R Z6714 u70 70),Z2142,Z2142⟩,⟨Z3095,(R (R Z7424 u34 34) u98 98),Z3095,Z3095⟩⟩,⟨⟨Z455,(R Z4787 u86 86),Z455,Z455⟩,⟨Z1404,(R (R (R Z5386 u48 48) u86 86) u112 112),Z1404,Z1404⟩,⟨Z2348,Z6874,Z2348,Z2348⟩,⟨(R u127 Z3299 127),(R Z7685 u116 116),(R u127 Z3299 127),(R u127 Z3299 127)⟩⟩,⟨⟨Z695,(R (R (R (R Z4948 u48 48) u76 76) u86 86) u112 112),Z695,Z695⟩,⟨(R Z1631 u24 24),Z5660,(R Z1631 u24 24),(R Z1631 u24 24)⟩,⟨(R u113 Z2632 113),(R Z7027 u70 70),(R u113 Z2632 113),(R u113 Z2632 113)⟩,Z3579⟩,⟨⟨(R Z967 u84 84),(R Z5108 u106 106),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨(R u40 Z1926 40),(R (R Z5824 u48 48) u112 112),(R u40 Z1926 40),(R u40 Z1926 40)⟩,⟨(R u127 Z2849 127),(R Z7227 u94 94),(R u127 Z2849 127),(R u127 Z2849 127)⟩,Z3816⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3868,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u87 Z1064 87),(R Z5158 u106 106),(R u87 Z1064 87),(R u87 Z1064 87)⟩,⟨(R u40 Z1980 40),(R (R (R Z5869 u48 48) u112 112) u124 124),(R u40 Z1980 40),(R u40 Z1980 40)⟩,⟨(R u113 Z2952 113),(R (R Z7255 u34 34) u98 98),(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R u65 Z233 65),(R (R Z4634 u48 48) u112 112),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1318,(R (R (R (R Z5294 u48 48) u84 84) u106 106) u112 112),Z1318,Z1318⟩,⟨Z2230,(R Z6753 u94 94),Z2230,Z2230⟩,⟨Z3195,Z7481,Z3195,Z3195⟩⟩,⟨⟨(R u15 Z518 15),Z4859,(R u15 Z518 15),(R u15 Z518 15)⟩,⟨Z1454,(R (R Z5417 u86 86) u124 124),Z1454,Z1454⟩,⟨(R (R Z2400 u106 106) u112 112),(R (R Z6914 u70 70) u116 116),(R (R Z2400 u106 106) u112 112),(R (R Z2400 u106 106) u112 112)⟩,⟨Z3378,(R (R Z7727 u94 94) u116 116),Z3378,Z3378⟩⟩,⟨⟨(R u79 Z743 79),(R (R (R Z5008 u48 48) u76 76) u112 112),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨Z1800,Z5724,Z1800,Z1800⟩,⟨(R u113 Z2727 113),Z7095,(R u113 Z2727 113),(R u113 Z2727 113)⟩,Z3665⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R Z4056 u76 76) u84 84),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u88 (R u87 Z1161 87) 88),(R (R Z5199 u84 84) u86 86),(R u88 (R u87 Z1161 87) 88),(R u88 (R u87 Z1161 87) 88)⟩,⟨(R u40 Z2040 40),(R (R Z6255 u34 34) u98 98),(R u40 Z2040 40),(R u40 Z2040 40)⟩,⟨Z2998,(R (R Z7322 u34 34) u98 98),Z2998,Z2998⟩⟩,⟨⟨(R u79 Z328 79),Z4708,(R u79 Z328 79),(R u79 Z328 79)⟩,⟨Z1356,(R Z5339 u86 86),Z1356,Z1356⟩,⟨Z2258,Z6781,Z2258,Z2258⟩,⟨(R Z3227 u94 94),(R (R Z7596 u34 34) u98 98),(R Z3227 u94 94),(R Z3227 u94 94)⟩⟩,⟨⟨Z588,(R (R Z4890 u48 48) u112 112),Z588,Z588⟩,⟨Z1505,Z5558,Z1505,Z1505⟩,⟨(R u113 Z2528 113),(R (R Z6960 u70 70) u94 94),(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨Z3462,(R (R Z7755 u34 34) u98 98),Z3462,Z3462⟩⟩,⟨⟨(R u79 Z792 79),(R (R (R Z5043 u48 48) u76 76) u112 112),(R u79 Z792 79),(R u79 Z792 79)⟩,⟨Z1838,(R (R Z5764 u48 48) u112 112),Z1838,Z1838⟩,⟨Z2775,(R (R Z7132 u34 34) u98 98),Z2775,Z2775⟩,Z3716⟩⟩,⟨⟨⟨(R u65 Z117 65),(R (R Z4248 u84 84) u124 124),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1265,(R Z5237 u84 84),Z1265,Z1265⟩,⟨Z2109,(R (R (R Z6559 u34 34) u98 98) u116 116),Z2109,Z2109⟩,⟨(R u127 Z3062 127),(R (R Z7358 u34 34) u98 98),(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R u1 Z414 1),(R Z4761 u106 106),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R Z1392 u95 95),(R Z5370 u86 86),(R Z1392 u95 95),(R Z1392 u95 95)⟩,⟨Z2328,(R (R Z6836 u94 94) u116 116),Z2328,Z2328⟩,⟨(R u127 Z3255 127),(R (R Z7648 u34 34) u98 98),(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨(R u79 Z660 79),(R (R Z4929 u76 76) u84 84),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨Z1521,(R Z5615 u124 124),Z1521,Z1521⟩,⟨(R u49 Z2546 49),(R (R Z6990 u70 70) u94 94),(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨Z3521,Z7833,Z3521,Z3521⟩⟩,⟨⟨Z910,(R Z5072 u84 84),Z910,Z910⟩,⟨Z1900,(R Z5801 u106 106),Z1900,Z1900⟩,⟨(R Z2804 u86 86),Z7187,(R Z2804 u86 86),(R Z2804 u86 86)⟩,Z3765⟩⟩,⟨⟨⟨Z167,Z4496,Z167,Z167⟩,⟨Z1296,(R (R Z5266 u84 84) u124 124),Z1296,Z1296⟩,⟨Z2149,(R (R Z6720 u70 70) u94 94),Z2149,Z2149⟩,⟨(R u63 Z3127 63),(R (R (R Z7434 u34 34) u94 94) u98 98),(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨Z475,(R (R Z4792 u86 86) u106 106),Z475,Z475⟩,⟨Z1408,(R (R (R Z5393 u48 48) u86 86) u112 112),Z1408,Z1408⟩,⟨Z2357,(R Z6881 u116 116),Z2357,Z2357⟩,⟨Z3319,(R (R (R Z7689 u34 34) u94 94) u98 98),Z3319,Z3319⟩⟩,⟨⟨Z710,(R Z4966 u76 76),Z710,Z710⟩,⟨(R (R Z1655 u94 94) u95 95),Z5671,(R (R Z1655 u94 94) u95 95),(R (R Z1655 u94 94) u95 95)⟩,⟨(R u113 Z2636 113),(R Z7032 u70 70),(R u113 Z2636 113),(R u113 Z2636 113)⟩,Z3613⟩,⟨⟨Z978,Z5129,Z978,Z978⟩,⟨Z1933,(R (R Z5834 u48 48) u112 112),Z1933,Z1933⟩,⟨(R u40 Z2862 40),(R Z7235 u116 116),(R u40 Z2862 40),(R u40 Z2862 40)⟩,Z3829⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3876,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1083,(R (R (R Z5174 u48 48) u106 106) u112 112),Z1083,Z1083⟩,⟨Z2016,(R (R Z5991 u34 34) u98 98),Z2016,Z2016⟩,⟨(R u113 Z2958 113),Z7278,(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R Z244 u70 70),(R Z4651 u106 106),(R Z244 u70 70),(R Z244 u70 70)⟩,⟨Z1328,(R (R (R Z5303 u48 48) u84 84) u112 112),Z1328,Z1328⟩,⟨Z2237,(R Z6761 u116 116),Z2237,Z2237⟩,⟨Z3199,(R Z7567 u94 94),Z3199,Z3199⟩⟩,⟨⟨(R u79 Z551 79),Z4865,(R u79 Z551 79),(R u79 Z551 79)⟩,⟨Z1491,(R (R Z5528 u48 48) u112 112),Z1491,Z1491⟩,⟨(R u63 (R u15 Z2421 15) 63),(R (R Z6921 u70 70) u94 94),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨Z3412,(R Z7732 u94 94),Z3412,Z3412⟩⟩,⟨⟨(R u79 Z750 79),(R (R Z5014 u76 76) u106 106),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨Z1813,(R Z5737 u106 106),Z1813,Z1813⟩,⟨(R u113 Z2738 113),(R Z7107 u94 94),(R u113 Z2738 113),(R u113 Z2738 113)⟩,Z3690⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R (R Z4108 u48 48) u76 76) u112 112),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u88 (R u87 Z1216 87) 88),(R (R (R Z5206 u84 84) u86 86) u124 124),(R u88 (R u87 Z1216 87) 88),(R u88 (R u87 Z1216 87) 88)⟩,⟨(R u40 Z2049 40),(R Z6439 u116 116),(R u40 Z2049 40),(R u40 Z2049 40)⟩,⟨(R (R Z3014 u106 106) u124 124),Z7339,(R (R Z3014 u106 106) u124 124),(R (R Z3014 u106 106) u124 124)⟩⟩,⟨⟨(R u87 (R u79 Z340 79) 87),(R (R Z4718 u48 48) u112 112),(R u87 (R u79 Z340 79) 87),(R u87 (R u79 Z340 79) 87)⟩,⟨Z1370,(R (R Z5350 u86 86) u124 124),Z1370,Z1370⟩,⟨(R (R (R Z2290 u76 76) u106 106) u112 112),(R Z6790 u116 116),(R (R (R Z2290 u76 76) u106 106) u112 112),(R (R (R Z2290 u76 76) u106 106) u112 112)⟩,⟨(R u63 Z3235 63),(R Z7634 u94 94),(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨Z618,(R (R Z4900 u48 48) u112 112),Z618,Z618⟩,⟨Z1509,(R Z5569 u106 106),Z1509,Z1509⟩,⟨(R u113 Z2532 113),(R (R (R Z6972 u34 34) u70 70) u98 98),(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨Z3489,(R (R Z7759 u34 34) u98 98),Z3489,Z3489⟩⟩,⟨⟨(R u49 (R u1 Z830 1) 49),(R (R (R Z5053 u48 48) u76 76) u112 112),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨(R (R (R Z1867 u98 98) u104 104) u116 116),Z5780,(R (R (R Z1867 u98 98) u104 104) u116 116),(R (R (R Z1867 u98 98) u104 104) u116 116)⟩,⟨Z2779,(R (R Z7136 u34 34) u98 98),Z2779,Z2779⟩,Z3727⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z4280 u86 86),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1283,(R Z5246 u84 84),Z1283,Z1283⟩,⟨(R Z2130 u106 106),Z6611,(R Z2130 u106 106),(R Z2130 u106 106)⟩,⟨Z3082,(R Z7389 u116 116),Z3082,Z3082⟩⟩,⟨⟨(R u65 Z437 65),(R Z4772 u84 84),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1396,(R (R Z5375 u86 86) u106 106),Z1396,Z1396⟩,⟨Z2339,(R (R Z6842 u34 34) u98 98),Z2339,Z2339⟩,⟨Z3264,(R Z7657 u116 116),Z3264,Z3264⟩⟩,⟨⟨Z685,(R (R Z4936 u76 76) u84 84),Z685,Z685⟩,⟨(R u63 (R u15 Z1563 15) 63),(R (R (R Z5634 u48 48) u106 106) u112 112),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u113 Z2574 113),(R (R (R Z6995 u34 34) u70 70) u98 98),(R u113 Z2574 113),(R u113 Z2574 113)⟩,⟨Z3553,(R Z7846 u116 116),Z3553,Z3553⟩⟩,⟨⟨(R Z914 u84 84),(R Z5079 u86 86),(R Z914 u84 84),(R Z914 u84 84)⟩,⟨Z1911,(R (R (R Z5812 u48 48) u112 112) u124 124),Z1911,Z1911⟩,⟨(R u63 Z2811 63),Z7197,(R u63 Z2811 63),(R u63 Z2811 63)⟩,Z3793⟩⟩,⟨⟨⟨(R Z189 u76 76),(R (R Z4538 u48 48) u112 112),(R Z189 u76 76),(R Z189 u76 76)⟩,⟨Z1300,(R (R (R Z5273 u48 48) u84 84) u112 112),Z1300,Z1300⟩,⟨Z2189,(R (R Z6728 u70 70) u116 116),Z2189,Z2189⟩,⟨(R u127 Z3152 127),(R Z7442 u94 94),(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨Z483,Z4817,Z483,Z483⟩,⟨Z1412,(R (R Z5400 u86 86) u106 106),Z1412,Z1412⟩,⟨Z2367,(R Z6888 u70 70),Z2367,Z2367⟩,⟨Z3324,(R (R (R (R Z7694 u34 34) u94 94) u98 98) u116 116),Z3324,Z3324⟩⟩,⟨⟨(R (R Z721 u70 70) u94 94),(R (R (R Z4975 u48 48) u76 76) u112 112),(R (R Z721 u70 70) u94 94),(R (R Z721 u70 70) u94 94)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R (R Z5689 u48 48) u106 106) u112 112),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨Z2665,Z7040,Z2665,Z2665⟩,Z3617⟩,⟨⟨Z985,Z5138,Z985,Z985⟩,⟨(R u40 Z1940 40),(R (R (R Z5843 u48 48) u106 106) u112 112),(R u40 Z1940 40),(R u40 Z1940 40)⟩,⟨(R Z2881 u24 24),(R Z7239 u94 94),(R Z2881 u24 24),(R Z2881 u24 24)⟩,Z3845⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3881,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1093,(R (R Z5187 u48 48) u112 112),Z1093,Z1093⟩,⟨(R Z2027 u104 104),(R Z6083 u70 70),(R Z2027 u104 104),(R Z2027 u104 104)⟩,⟨Z2978,Z7286,Z2978,Z2978⟩⟩,⟨⟨Z267,(R (R (R Z4660 u48 48) u106 106) u112 112),Z267,Z267⟩,⟨(R Z1335 u94 94),(R (R Z5312 u84 84) u124 124),(R Z1335 u94 94),(R Z1335 u94 94)⟩,⟨Z2242,Z6767,Z2242,Z2242⟩,⟨Z3209,(R (R (R Z7578 u34 34) u94 94) u98 98),Z3209,Z3209⟩⟩,⟨⟨(R Z562 u76 76),(R Z4869 u106 106),(R Z562 u76 76),(R Z562 u76 76)⟩,⟨(R (R Z1495 u94 94) u95 95),(R (R Z5538 u48 48) u112 112),(R (R Z1495 u94 94) u95 95),(R (R Z1495 u94 94) u95 95)⟩,⟨(R u49 Z2510 49),(R Z6930 u70 70),(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨Z3432,(R (R Z7739 u34 34) u98 98),Z3432,Z3432⟩⟩,⟨⟨(R u15 Z759 15),(R Z5020 u76 76),(R u15 Z759 15),(R u15 Z759 15)⟩,⟨Z1818,(R (R (R Z5748 u48 48) u112 112) u124 124),Z1818,Z1818⟩,⟨Z2753,(R (R (R Z7118 u34 34) u94 94) u98 98),Z2753,Z2753⟩,Z3696⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4146,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u88 (R (R Z1234 u84 84) u86 86) 88),(R Z5225 u84 84),(R u88 (R (R Z1234 u84 84) u86 86) 88),(R u88 (R (R Z1234 u84 84) u86 86) 88)⟩,⟨(R (R u40 Z2054 40) u48 48),(R Z6519 u94 94),(R (R u40 Z2054 40) u48 48),(R (R u40 Z2054 40) u48 48)⟩,⟨(R u63 Z3019 63),(R Z7348 u94 94),(R u63 Z3019 63),(R u63 Z3019 63)⟩⟩,⟨⟨(R u87 (R u79 Z346 79) 87),(R (R Z4735 u76 76) u86 86),(R u87 (R u79 Z346 79) 87),(R u87 (R u79 Z346 79) 87)⟩,⟨Z1377,(R (R (R Z5359 u48 48) u86 86) u112 112),Z1377,Z1377⟩,⟨(R (R (R (R Z2294 u76 76) u106 106) u112 112) u124 124),(R (R Z6819 u34 34) u98 98),(R (R (R (R Z2294 u76 76) u106 106) u112 112) u124 124),(R (R (R (R Z2294 u76 76) u106 106) u112 112) u124 124)⟩,⟨(R u63 Z3242 63),(R Z7639 u94 94),(R u63 Z3242 63),(R u63 Z3242 63)⟩⟩,⟨⟨(R u79 Z645 79),(R (R (R Z4917 u48 48) u76 76) u112 112),(R u79 Z645 79),(R u79 Z645 79)⟩,⟨Z1513,(R (R Z5581 u48 48) u112 112),Z1513,Z1513⟩,⟨(R u113 Z2536 113),(R Z6978 u70 70),(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨Z3496,(R (R (R Z7763 u34 34) u98 98) u116 116),Z3496,Z3496⟩⟩,⟨⟨(R u113 (R u65 Z856 65) 113),(R Z5060 u84 84),(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨Z1871,(R Z5789 u106 106),Z1871,Z1871⟩,⟨Z2790,Z7173,Z2790,Z2790⟩,Z3735⟩⟩,⟨⟨⟨Z141,Z4370,Z141,Z141⟩,⟨Z1288,(R (R (R Z5254 u48 48) u84 84) u112 112),Z1288,Z1288⟩,⟨Z2135,Z6695,Z2135,Z2135⟩,⟨Z3091,(R Z7412 u94 94),Z3091,Z3091⟩⟩,⟨⟨(R u65 Z447 65),(R Z4778 u84 84),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1400,(R Z5381 u86 86),Z1400,Z1400⟩,⟨Z2343,(R (R Z6846 u34 34) u98 98),Z2343,Z2343⟩,⟨(R u63 Z3271 63),Z7681,(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩,⟨⟨Z691,(R (R Z4941 u76 76) u86 86),Z691,Z691⟩,⟨(R Z1627 u24 24),(R Z5652 u124 124),(R Z1627 u24 24),(R Z1627 u24 24)⟩,⟨(R u49 Z2596 49),(R (R (R Z6999 u34 34) u70 70) u98 98),(R u49 Z2596 49),(R u49 Z2596 49)⟩,Z3561⟩,⟨⟨Z941,(R (R Z5086 u86 86) u124 124),Z941,Z941⟩,⟨Z1920,(R Z5816 u124 124),Z1920,Z1920⟩,⟨(R u127 Z2840 127),(R Z7216 u94 94),(R u127 Z2840 127),(R u127 Z2840 127)⟩,Z3810⟩⟩,⟨⟨⟨(R (R Z193 u76 76) u84 84),(R (R Z4576 u48 48) u112 112),(R (R Z193 u76 76) u84 84),(R (R Z193 u76 76) u84 84)⟩,⟨Z1304,(R (R Z5278 u84 84) u106 106),Z1304,Z1304⟩,⟨Z2214,Z6733,Z2214,Z2214⟩,⟨(R u127 Z3163 127),(R (R Z7447 u34 34) u98 98),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨Z502,(R (R Z4834 u48 48) u112 112),Z502,Z502⟩,⟨(R (R Z1441 u76 76) u84 84),(R (R Z5406 u86 86) u124 124),(R (R Z1441 u76 76) u84 84),(R (R Z1441 u76 76) u84 84)⟩,⟨Z2382,(R Z6896 u70 70),Z2382,Z2382⟩,⟨Z3351,(R Z7704 u94 94),Z3351,Z3351⟩⟩,⟨⟨(R u15 Z727 15),(R (R (R Z4987 u48 48) u76 76) u112 112),(R u15 Z727 15),(R u15 Z727 15)⟩,⟨Z1770,(R (R Z5704 u48 48) u112 112),Z1770,Z1770⟩,⟨Z2670,Z7048,Z2670,Z2670⟩,Z3642⟩,⟨⟨(R Z992 u24 24),Z5145,(R Z992 u24 24),(R Z992 u24 24)⟩,⟨(R (R Z1971 u98 98) u104 104),(R (R Z5850 u106 106) u124 124),(R (R Z1971 u98 98) u104 104),(R (R Z1971 u98 98) u104 104)⟩,⟨Z2912,(R (R Z7245 u94 94) u116 116),Z2912,Z2912⟩,Z3858⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p29387 ok29387)
