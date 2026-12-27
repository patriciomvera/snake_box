import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H1_R1_H3_R1_H1_R1_H4_R1_H3_R1_H1_R1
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
private def s30866 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3473761) (lf 93463857561642) (lf 90117)) (node (lf 1564833) (lf 1080949679992307736) (lf 1564833) (lf 1564833)) (node (lf 125357547602052) (lf 860268901815189512) (lf 125357547602052) (lf 125357547602052)) (node (lf 16175177957) (lf 7969876220142187741192) (lf 16175177957) (lf 16175177957))) (node (node (lf 79791760605864921497911300) (lf 107212852920344) (lf 1062950674914705464) (lf 79791760605864921497911300)) (node (lf 10994520702000933650442) (lf 1134992876326158364) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 1071978770998050958) (lf 105015708942372) (lf 1071978770998050958) (lf 1071978770998050958)) (node (lf 2023641) (lf 945832893065330700) (lf 2023641) (lf 2023641))) (node (node (lf 44531361898505) (lf 1135002774548742190) (lf 120954064437328) (lf 44531361898505)) (node (lf 33538661834789) (lf 102259413696552) (lf 33538661834789) (lf 33538661834789)) (node (lf 729113) (lf 14966227004) (lf 729113) (lf 729113)) (node (lf 1958111) (lf 891794097865015316) (lf 1958111) (lf 1958111))) (node (node (lf 48932092846101) (lf 864770297587499024) (lf 48932092846101) (lf 48932092846101)) (node (lf 12953526455) (lf 1135019268364009524) (lf 12953526455) (lf 12953526455)) (node (lf 1876131) (lf 7231790284410349322248) (lf 1876131) (lf 1876131)) (node (lf 3375401) (lf 945866977925742628) (lf 3375401) (lf 3375401)))) (node (node (node (lf 1204363) (lf 3457393) (lf 882803388063383602) (lf 1204363)) (node (lf 2214797329) (lf 819754091852234776) (lf 2214797329) (lf 2214797329)) (node (lf 48933703852103) (lf 1062954524547579912) (lf 48933703852103) (lf 48933703852103)) (node (lf 7449731119) (lf 74774575972360) (lf 7449731119) (lf 7449731119))) (node (node (lf 10403029131) (lf 117660831105048) (lf 115456506216508) (lf 10403029131)) (node (lf 1433647) (lf 918834390011133980) (lf 1433647) (lf 1433647)) (node (lf 5839151123) (lf 12818743332) (lf 5839151123) (lf 5839151123)) (node (lf 16980598971) (lf 945837291111481364) (lf 16980598971) (lf 16980598971))) (node (node (lf 3422773267) (lf 1080963977066709046) (lf 3422773267) (lf 3422773267)) (node (lf 93089501971846011145191444) (lf 113263388508200) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 138003407855771) (lf 909835989198389318) (lf 138003407855771) (lf 138003407855771)) (node (lf 3219847) (lf 828753594659684388) (lf 3219847) (lf 3219847))) (node (node (lf 85232590957988797898440714) (lf 864770297587630096) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (node (lf 1126004372998078634) (lf 1080976072969682998) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 7852564517) (lf 74772159692808) (lf 7852564517) (lf 7852564517)) (node (lf 3473719) (lf 7453250308979743342630) (lf 3473719) (lf 3473719)))) (node (node (node (lf 4630814725) (lf 3408255) (lf 882806686598266936) (lf 4630814725)) (node (lf 1400995) (lf 112162668757016) (lf 1400995) (lf 1400995)) (node (lf 129207314784459) (lf 1004418175020449804) (lf 129207314784459) (lf 129207314784459)) (node (lf 1657395039200706640) (lf 666609718449569804) (lf 1657395039200706640) (lf 1657395039200706640))) (node (node (lf 86321394720907) (lf 927848736091652124) (lf 1062957271447371844) (lf 86321394720907)) (node (lf 1974447) (lf 1080949679992668188) (lf 1974447) (lf 1974447)) (node (lf 7852417093) (lf 122606687518758) (lf 7852417093) (lf 7852417093)) (node (lf 68727329235005) (lf 6789203541226405904404) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 29139004465171) (lf 927848738507571264) (lf 29139004465171) (lf 29139004465171)) (node (lf 65424633258023) (lf 9297996778346138517550) (lf 65424633258023) (lf 65424633258023)) (node (lf 8389369885) (lf 129755190755408) (lf 8389369885) (lf 8389369885)) (node (lf 3326221) (lf 891810587452260388) (lf 3326221) (lf 3326221))) (node (node (lf 51131384569877) (lf 7084369458605781860368) (lf 51131384569877) (lf 51131384569877)) (node (lf 11658900734477227950108) (lf 1135012667535720512) (lf 11658900734477227950108) (lf 11658900734477227950108)) (node (lf 15503777959) (lf 6789167505832317108232) (lf 15503777959) (lf 15503777959)) (node (lf 3195205) (lf 7969822193439333613606) (lf 3195205) (lf 3195205)))) (node (node (node (lf 11208351879) (lf 107212047712272) (lf 8117459206319666413624) (lf 11208351879)) (node (lf 88859811120682653817520134) (lf 113263388508184) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 130305886822541) (lf 882810540257738772) (lf 130305886822541) (lf 130305886822541)) (node (lf 68727329300533) (lf 747674511742386188) (lf 68727329300533) (lf 68727329300533))) (node (node (lf 1140973575) (lf 113262784528424) (lf 108859436433478) (lf 1140973575)) (node (lf 102816619602099) (lf 1080959575597105192) (lf 102816619602099) (lf 102816619602099)) (node (lf 119311441748167) (lf 882810542673657912) (lf 119311441748167) (lf 119311441748167)) (node (lf 1056879) (lf 882786895388966932) (lf 1056879) (lf 1056879))) (node (node (lf 1237015) (lf 113263389204558) (lf 1237015) (lf 1237015)) (node (lf 9076653868811560468630) (lf 837768491569725492) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1585337443753328720) (lf 129755190820972) (lf 1585337443753328720) (lf 1585337443753328720)) (node (lf 3490077) (lf 5369200676) (lf 3490077) (lf 3490077))) (node (node (lf 8117288054694580748428) (lf 927853683088670736) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 11806492703664705568800) (lf 963883575726948424) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 16040943787) (lf 8117396129536604045320) (lf 16040943787) (lf 16040943787)) (node (lf 3490127) (lf 882796794214907942) (lf 3490127) (lf 3490127))))) (node (node (node (node (lf 90119) (lf 3162467) (lf 7969876238833885413418) (lf 90119)) (node (lf 1564827) (lf 100059182333976) (lf 1564827) (lf 1564827)) (node (lf 98531217785703672605851654) (lf 860285394489851912) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 139104127590605) (lf 891787498379329544) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 79174032212100) (lf 98966985670680) (lf 972885277557686332) (lf 79174032212100)) (node (lf 12550791339) (lf 918829991964557340) (lf 12550791339) (lf 12550791339)) (node (lf 62127843434569) (lf 107764957872164) (lf 62127843434569) (lf 62127843434569)) (node (lf 1777849) (lf 76973599227916) (lf 1777849) (lf 1777849))) (node (node (lf 10035389081661512728588) (lf 878307492533633076) (lf 972892976018292818) (lf 10035389081661512728588)) (node (lf 64324987412517) (lf 105557948629032) (lf 64324987412517) (lf 64324987412517)) (node (lf 1794139) (lf 107757508788287) (lf 1794139) (lf 1794139)) (node (lf 1056893) (lf 990873288056635412) (lf 1056893) (lf 1056893))) (node (node (lf 84628054144109948558278664) (lf 981863889643962384) (lf 84628054144109948558278664) (lf 84628054144109948558278664)) (node (lf 33539064487979) (lf 9298140896832749518900) (lf 33539064487979) (lf 33539064487979)) (node (lf 1892515) (lf 7748299118475156291592) (lf 1892515) (lf 1892515)) (node (lf 3260715) (lf 120952453726244) (lf 3260715) (lf 3260715)))) (node (node (node (lf 1597587) (lf 3277173) (lf 1062947375842558002) (lf 1597587)) (node (lf 270353) (lf 112162266054680) (lf 270353) (lf 270353)) (node (lf 44535120437257) (lf 1004384090159480844) (lf 44535120437257) (lf 44535120437257)) (node (lf 16175194287) (lf 8117540244724680163336) (lf 16175194287) (lf 16175194287))) (node (node (lf 13624270987) (lf 138549404860440) (lf 120954064437308) (lf 13624270987)) (node (lf 11142112669538808283150) (lf 8855274910680699322396) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 1089990970954113218) (lf 860288695038050342) (lf 1089990970954113218) (lf 1089990970954113218)) (node (lf 16846250171) (lf 6789149498030877360148) (lf 16846250171) (lf 16846250171))) (node (node (lf 10134659219) (lf 878307492936286266) (lf 10134659219) (lf 10134659219)) (node (lf 101167217918100) (lf 1080977167783411752) (lf 101167217918100) (lf 101167217918100)) (node (lf 9224371956933029675162) (lf 1004423676470984774) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 3293443) (lf 91264834125860) (lf 3293443) (lf 3293443))) (node (node (lf 14698127515) (lf 1080943082922639376) (lf 14698127515) (lf 14698127515)) (node (lf 35738222026805) (lf 8855301948771138011194) (lf 35738222026805) (lf 35738222026805)) (node (lf 15906676933) (lf 1062924286098178056) (lf 15906676933) (lf 15906676933)) (node (lf 3506491) (lf 8707628905994274553894) (lf 3506491) (lf 3506491)))) (node (node (node (lf 10000375941) (lf 89619861889040) (lf 1062950674377441336) (lf 10000375941)) (node (lf 10773132748219717271556) (lf 112163071459352) (lf 10773132748219717271556) (lf 10773132748219717271556)) (node (lf 8043708269824413548682) (lf 1062954524816015372) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 2105585) (lf 882782497342259212) (lf 2105585) (lf 2105585))) (node (node (lf 86321394720901) (lf 1135014318951071772) (lf 8707809066472044118084) (lf 86321394720901)) (node (lf 1974417) (lf 1080976071224852508) (lf 1974417) (lf 1974417)) (node (lf 7852499033) (lf 972882534281707562) (lf 7852499033) (lf 7852499033)) (node (lf 114852675792889672121417788) (lf 7969795161945964691476) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 3556974613) (lf 981890277923381312) (lf 3556974613) (lf 3556974613)) (node (lf 93696104730989123407855638) (lf 8855301942174068244526) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 139103053766813) (lf 990907379560972370) (lf 139103053766813) (lf 139103053766813)) (node (lf 3490065) (lf 97864319909924) (lf 3490065) (lf 3490065))) (node (node (lf 85837127663781805736280084) (lf 918839886764048400) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 516151) (lf 1080976073640771648) (lf 516151) (lf 516151)) (node (lf 1925227) (lf 6789203534629336137736) (lf 1925227) (lf 1925227)) (node (lf 3162439) (lf 891803990382575654) (lf 3162439) (lf 3162439)))) (node (node (node (lf 13356032135) (lf 837759150552727568) (lf 945857082321141816) (lf 13356032135)) (node (lf 1035927981531652258) (lf 138552156323864) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 1062962225558880396) (lf 105013293219860) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 7986896951) (lf 7231952416195958210572) (lf 7986896951) (lf 7986896951))) (node (node (lf 3154239495) (lf 131954482479144) (lf 972888576092667978) (lf 3154239495)) (node (lf 133603213615283) (lf 98960878764072) (lf 133603213615283) (lf 133603213615283)) (node (lf 9076798002144061571270) (lf 1062954527768805432) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 14093889000144529899582) (lf 945837291111677972) (lf 14093889000144529899582) (lf 14093889000144529899582))) (node (node (lf 5838659603) (lf 138552156643452) (lf 5838659603) (lf 5838659603)) (node (lf 31339772813337) (lf 918839889179967540) (lf 31339772813337) (lf 31339772813337)) (node (lf 1585337443484827680) (lf 6789032397843495747592) (lf 1585337443484827680) (lf 1585337443484827680)) (node (lf 3440927) (lf 129749620326436) (lf 3440927) (lf 3440927))) (node (node (lf 990879889489035404) (lf 7896134284241535614992) (lf 990879889489035404) (lf 990879889489035404)) (node (lf 565315) (lf 1135024762163740744) (lf 565315) (lf 565315)) (node (lf 9224444023324234301610) (lf 891787497708158984) (lf 9224444023324234301610) (lf 9224444023324234301610)) (node (lf 3408215) (lf 990883183661285414) (lf 3408215) (lf 3408215))))) (node (node (node (node (lf 1138821) (lf 3178861) (lf 972870983906623530) (lf 1138821)) (node (lf 1564815) (lf 13690535960) (lf 1564815) (lf 1564815)) (node (lf 1035945575865442498) (lf 891817738707189768) (lf 1035945575865442498) (lf 1035945575865442498)) (node (lf 9298240007368016167116) (lf 909801896888844296) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 1138699) (lf 105564055535640) (lf 108857020432444) (lf 1138699)) (node (lf 15772115115) (lf 6862999529118679597084) (lf 15772115115) (lf 15772115115)) (node (lf 62127843434513) (lf 12818448420) (lf 62127843434513) (lf 62127843434513)) (node (lf 8389615723) (lf 972854493111320588) (lf 8389615723) (lf 8389615723))) (node (node (lf 9731956873) (lf 1135006073083625524) (lf 1062968267100749912) (lf 9731956873)) (node (lf 64325524332597) (lf 981890277923356712) (lf 64325524332597) (lf 64325524332597)) (node (lf 12765696388745191309338) (lf 1004418178778546244) (lf 12765696388745191309338) (lf 12765696388745191309338)) (node (lf 1056833) (lf 8117513229723985657876) (lf 1056833) (lf 1056833))) (node (node (lf 84628054252200188107194376) (lf 6641530507245635469328) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 67623924883483) (lf 864791188845625398) (lf 67623924883483) (lf 67623924883483)) (node (lf 1990851) (lf 666607519426314248) (lf 1990851) (lf 1990851)) (node (lf 3457327) (lf 115456506216484) (lf 3457327) (lf 3457327)))) (node (node (node (lf 1409359877) (lf 3219847) (lf 882803391284674610) (lf 1409359877)) (node (lf 12953329809) (lf 837769590141796376) (lf 12953329809) (lf 12953329809)) (node (lf 12101460473106039095304) (lf 860288693293219852) (lf 12101460473106039095304) (lf 12101460473106039095304)) (node (lf 16040911023) (lf 1062924286635638792) (lf 16040911023) (lf 16040911023))) (node (node (lf 7453250302387237781643) (lf 819744752848519196) (lf 7969885260326791331908) (lf 7453250302387237781643)) (node (lf 11745452175) (lf 7600923335263932383260) (lf 11745452175) (lf 11745452175)) (node (lf 8929206034056095482002) (lf 891817740720455718) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 68727732084845) (lf 7748380189865518874644) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 12013723795) (lf 981886984287633466) (lf 12013723795) (lf 12013723795)) (node (lf 12148162708) (lf 6715425586424339398702) (lf 12148162708) (lf 12148162708)) (node (lf 761947) (lf 1004421477716131914) (lf 761947) (lf 761947)) (node (lf 3227913) (lf 91267250044964) (lf 3227913) (lf 3227913))) (node (node (lf 14698111115) (lf 6862999522521609830416) (lf 14698111115) (lf 14698111115)) (node (lf 68723570860085) (lf 1080976073238118458) (lf 68723570860085) (lf 68723570860085)) (node (lf 1958119) (lf 6789149491433807593480) (lf 1958119) (lf 1958119)) (node (lf 3375425) (lf 7453286337776762372134) (lf 3375425) (lf 3375425)))) (node (node (node (lf 1105927) (lf 105564055560256) (lf 882806687403638840) (lf 1105927)) (node (lf 10773348927598900822020) (lf 1080969471201902616) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 121509793849541) (lf 122605478903828) (lf 121509793849541) (lf 121509793849541)) (node (lf 7986896947) (lf 6272640659568023879692) (lf 7986896947) (lf 7986896947))) (node (node (lf 13758505101) (lf 107214597963816) (lf 972885279436898372) (lf 13758505101)) (node (lf 32439284441139) (lf 9298140883638609985564) (lf 32439284441139) (lf 32439284441139)) (node (lf 7852466197) (lf 122607492366386) (lf 7852466197) (lf 7852466197)) (node (lf 1153060609606910172) (lf 7305739396888977145876) (lf 1153060609606910172) (lf 1153060609606910172))) (node (node (lf 99516339626131) (lf 1135012670153392192) (lf 99516339626131) (lf 99516339626131)) (node (lf 101717107859607) (lf 1080976072432812078) (lf 101717107859607) (lf 101717107859607)) (node (lf 138553297944732) (lf 990910678095855704) (lf 138553297944732) (lf 138553297944732)) (node (lf 3424537) (lf 909828284765110308) (lf 3424537) (lf 3424537))) (node (node (lf 86322065875085) (lf 8855301925681393827856) (lf 86322065875085) (lf 86322065875085)) (node (lf 1564855) (lf 8855401031261475225664) (lf 1564855) (lf 1564855)) (node (lf 7449960491) (lf 801715508247674888) (lf 7449960491) (lf 7449960491)) (node (lf 3539273) (lf 990883183661121574) (lf 3539273) (lf 3539273)))) (node (node (node (lf 22541666164743) (lf 878307490117713936) (lf 101162855039032) (lf 22541666164743)) (node (lf 31338833174565) (lf 783712100156768284) (lf 31338833174565) (lf 31338833174565)) (node (lf 1695823) (lf 1004423673115541524) (lf 1695823) (lf 1695823)) (node (lf 2023655) (lf 76971183144972) (lf 2023655) (lf 2023655))) (node (node (lf 13892722831) (lf 837765199141748782) (lf 972892974139195472) (lf 13892722831)) (node (lf 8929043885775664726162) (lf 1135006070465789992) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 9076798001593970114710) (lf 122608700391484) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 2105567) (lf 81371645575188) (lf 2105567) (lf 2105567))) (node (node (lf 14429642899) (lf 1080983768276009050) (lf 14429642899) (lf 14429642899)) (node (lf 35737953542185) (lf 112162266218548) (lf 35737953542185) (lf 35737953542185)) (node (lf 942183) (lf 7969624018563054534664) (lf 942183) (lf 942183)) (node (lf 3178789) (lf 945863679390810148) (lf 3178789) (lf 3178789))) (node (node (lf 221207) (lf 9298140877041540218896) (lf 221207) (lf 221207)) (node (lf 1614019) (lf 1080983771027472474) (lf 1614019) (lf 1614019)) (node (lf 13429788193594314408036) (lf 972852292208787464) (lf 13429788193594314408036) (lf 13429788193594314408036)) (node (lf 3440987) (lf 972868786762481702) (lf 3440987) (lf 3440987))))) (node (node (node (node (lf 1138823) (lf 3342701) (lf 828760191998033970) (lf 1138823)) (node (lf 2214830105) (lf 138546786926616) (lf 2214830105) (lf 2214830105)) (node (lf 8486466157489704943750) (lf 945860934235734024) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 7584211023) (lf 945830694042075144) (lf 7584211023) (lf 7584211023))) (node (node (lf 2885804043) (lf 13691543576) (lf 120952453726268) (lf 2885804043)) (node (lf 1941675) (lf 8043591149838238384156) (lf 1941675) (lf 1941675)) (node (lf 7583965201) (lf 122610042732580) (lf 7583965201) (lf 7583965201)) (node (lf 8255135803) (lf 81367887282196) (lf 8255135803) (lf 8255135803))) (node (node (lf 720655664502898824) (lf 878307492667850806) (lf 720655664502898824) (lf 720655664502898824)) (node (lf 33538661720085) (lf 113254932742184) (lf 33538661720085) (lf 33538661720085)) (node (lf 138003542139083) (lf 1062957277017636932) (lf 138003542139083) (lf 138003542139083)) (node (lf 2105585) (lf 990873289667346452) (lf 2105585) (lf 2105585))) (node (node (lf 3959660571) (lf 918820095554453520) (lf 3959660571) (lf 3959660571)) (node (lf 138001260109995) (lf 112162400436278) (lf 138001260109995) (lf 138001260109995)) (node (lf 7852630117) (lf 828737101985251336) (lf 7852630117) (lf 7852630117)) (node (lf 3227955) (lf 129750157590564) (lf 3227955) (lf 3227955)))) (node (node (node (lf 2483134469) (lf 3506557) (lf 8117540267814424346674) (lf 2483134469)) (node (lf 319523) (lf 1080963973643681816) (lf 319523) (lf 319523)) (node (lf 12175328519691862294538) (lf 891817738975625228) (lf 12175328519691862294538) (lf 12175328519691862294538)) (node (lf 1657395039200723052) (lf 666609714691473420) (lf 1657395039200723052) (lf 1657395039200723052))) (node (node (lf 1206973497100812292) (lf 89620667236380) (lf 7969903274725300846660) (lf 1206973497100812292)) (node (lf 96218744414351) (lf 112160655605788) (lf 96218744414351) (lf 96218744414351)) (node (lf 5973368853) (lf 990896932522786854) (lf 5973368853) (lf 5973368853)) (node (lf 70926889558077) (lf 6789167512429386874900) (lf 70926889558077) (lf 70926889558077))) (node (node (lf 14161436819) (lf 107215269199936) (lf 14161436819) (lf 14161436819)) (node (lf 65424767508531) (lf 918833291707449390) (lf 65424767508531) (lf 65424767508531)) (node (lf 6241869853) (lf 115461539381328) (lf 6241869853) (lf 6241869853)) (node (lf 3195149) (lf 93466273333284) (lf 3195149) (lf 3195149))) (node (node (lf 33537319477269) (lf 7600869285471334072336) (lf 33537319477269) (lf 33537319477269)) (node (lf 68723839311901) (lf 112163071524928) (lf 68723839311901) (lf 68723839311901)) (node (lf 16040911047) (lf 747672310303211528) (lf 16040911047) (lf 16040911047)) (node (lf 3506497) (lf 801732000922091558) (lf 3506497) (lf 3506497)))) (node (node (node (lf 9597689991) (lf 734172510832263184) (lf 8707746009480191049784) (lf 9597689991)) (node (lf 56628003282983) (lf 117653516124184) (lf 56628003282983) (lf 56628003282983)) (node (lf 121509793849485) (lf 860285395295158292) (lf 121509793849485) (lf 121509793849485)) (node (lf 16577880243) (lf 7231871351402665394188) (lf 16577880243) (lf 16577880243))) (node (node (lf 13758603405) (lf 105557613084712) (lf 945864778902536262) (lf 13758603405)) (node (lf 92484965266054652776169490) (lf 95662343831592) (lf 92484965266054652776169490) (lf 92484965266054652776169490)) (node (lf 7852302357) (lf 1004423675128807474) (lf 7852302357) (lf 7852302357)) (node (lf 139105000063196) (lf 7969822183543728963604) (lf 139105000063196) (lf 139105000063196))) (node (node (lf 98966516703378) (lf 113262784528456) (lf 98966516703378) (lf 98966516703378)) (node (lf 7010591510958326464662) (lf 918834391621746740) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1827035) (lf 122610042962008) (lf 1827035) (lf 1827035)) (node (lf 3375389) (lf 101162854842404) (lf 3375389) (lf 3375389))) (node (node (lf 121506840682645) (lf 963849490866438160) (lf 121506840682645) (lf 121506840682645)) (node (lf 11806208975238779568160) (lf 113263388508232) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 16846266603) (lf 7453313342881852227592) (lf 16846266603) (lf 16846266603)) (node (lf 3293515) (lf 7748515307749944885286) (lf 3293515) (lf 3293515)))) (node (node (node (lf 40134926016521) (lf 1080953530431176720) (lf 8707836081472738623544) (lf 40134926016521)) (node (lf 1333096278779019272) (lf 864776894657396764) (lf 1333096278779019272) (lf 1333096278779019272)) (node (lf 131405532717255) (lf 105014500835364) (lf 131405532717255) (lf 131405532717255)) (node (lf 16577880247) (lf 7969876222341210996748) (lf 16577880247) (lf 16577880247))) (node (node (lf 13892706439) (lf 107214061240366) (lf 990910671452045392) (lf 13892706439)) (node (lf 33538930286643) (lf 112162400288808) (lf 33538930286643) (lf 33538930286643)) (node (lf 5973401625) (lf 122610042732604) (lf 5973401625) (lf 5973401625)) (node (lf 2056415) (lf 8117450179329202356244) (lf 2056415) (lf 2056415))) (node (node (lf 963870385950048390) (lf 702640708586242064) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 11511056563710617616424) (lf 1135006070465953844) (lf 11511056563710617616424) (lf 11511056563710617616424)) (node (lf 1892581) (lf 6124985639985762959368) (lf 1892581) (lf 1892581)) (node (lf 3309861) (lf 108857020432420) (lf 3309861) (lf 3309861))) (node (node (lf 10551816850932691550222) (lf 864776894657298456) (lf 10551816850932691550222) (lf 10551816850932691550222)) (node (lf 1613893) (lf 9298239990318203011150) (lf 1613893) (lf 1613893)) (node (lf 1639378441600868452) (lf 7305793433487435923464) (lf 1639378441600868452) (lf 1639378441600868452)) (node (lf 3318163) (lf 801734199945347114) (lf 3318163) (lf 3318163)))))) (node (node (node (node (node (lf 155653) (lf 3490145) (lf 990885382684377130) (lf 155653)) (node (lf 1826977) (lf 1134992876326060056) (lf 1826977) (lf 1826977)) (node (lf 1026932878448541828) (lf 1004384089891045384) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 139104396091597) (lf 8117450172732132589576) (lf 139104396091597) (lf 139104396091597))) (node (node (lf 79791760605869319544422404) (lf 10939072536) (lf 891820483057057852) (lf 79791760605869319544422404)) (node (lf 10994736881380318601250) (lf 6641611578635998052380) (lf 10994736881380318601250) (lf 10994736881380318601250)) (node (lf 1071978770998018190) (lf 122607894986788) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 2023609) (lf 972854491232206860) (lf 2023609) (lf 2023609))) (node (node (lf 44531361882121) (lf 819754099167117364) (lf 129750157590608) (lf 44531361882121)) (node (lf 33538661834773) (lf 112162668757032) (lf 33538661834773) (lf 33538661834773)) (node (lf 5973286937) (lf 1004411581708681284) (lf 5973286937) (lf 5973286937)) (node (lf 1958079) (lf 909808496374530068) (lf 1958079) (lf 1958079))) (node (node (lf 48930482233353) (lf 79169669234704) (lf 48930482233353) (lf 48930482233353)) (node (lf 12953526453) (lf 8855364995867386429492) (lf 12953526453) (lf 12953526453)) (node (lf 1925351) (lf 7305577260705321746440) (lf 1925351) (lf 1925351)) (node (lf 3424553) (lf 972888576092618788) (lf 3424553) (lf 3424553)))) (node (node (node (lf 1335435) (lf 3482023) (lf 97861904072754) (lf 1335435)) (node (lf 4362346521) (lf 837768490630152216) (lf 4362346521) (lf 4362346521)) (node (lf 44535120453641) (lf 105012488208392) (lf 44535120453641) (lf 44535120453641)) (node (lf 16175194347) (lf 7969939270536971042824) (lf 16175194347) (lf 16175194347))) (node (node (lf 11476770955) (lf 119857706909720) (lf 990910671452045372) (lf 11476770955)) (node (lf 25841409253391) (lf 7084387479601361141788) (lf 25841409253391) (lf 25841409253391)) (node (lf 7718264915) (lf 14966226980) (lf 7718264915) (lf 7718264915)) (node (lf 16846315739) (lf 972858889278357524) (lf 16846315739) (lf 16846315739))) (node (node (lf 5570256915) (lf 1080971125167358006) (lf 5570256915) (lf 5570256915)) (node (lf 93091568025198314593337364) (lf 117661435084840) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 138003407790235) (lf 108864469598278) (lf 138003407790235) (lf 138003407790235)) (node (lf 3227907) (lf 91263491948580) (lf 3227907) (lf 3227907))) (node (node (lf 10537361555) (lf 79169669365776) (lf 10537361555) (lf 10537361555)) (node (lf 1126004372998078618) (lf 8855364996966898057270) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 6778560549) (lf 945830694041714696) (lf 6778560549) (lf 6778560549)) (node (lf 3277113) (lf 765703201487142950) (lf 3277113) (lf 3277113)))) (node (node (node (lf 9463472261) (lf 3473791) (lf 101160438956088) (lf 9463472261)) (node (lf 1466531) (lf 963872580610506776) (lf 1466531) (lf 1466531)) (node (lf 120410282221707) (lf 972882532268441612) (lf 120410282221707) (lf 120410282221707)) (node (lf 16175194349) (lf 747674506507878412) (lf 16175194349) (lf 16175194349))) (node (node (lf 9731940491) (lf 981874339434151964) (lf 107759924805700) (lf 9731940491)) (node (lf 16174669969) (lf 1134992876326420508) (lf 16174669969) (lf 16174669969)) (node (lf 5570600981) (lf 882810541734133802) (lf 5570600981) (lf 5570600981)) (node (lf 68726792364093) (lf 801722101559345172) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 29139004497941) (lf 963877535526600768) (lf 29139004497941) (lf 29139004497941)) (node (lf 65424633258007) (lf 864786790799114286) (lf 65424633258007) (lf 65424633258007)) (node (lf 8389369885) (lf 12818743376) (lf 8389369885) (lf 8389369885)) (node (lf 3375377) (lf 97861903990820) (lf 3375377) (lf 3375377))) (node (node (lf 51131384569869) (lf 7084387473004291375120) (lf 51131384569869) (lf 51131384569869)) (node (lf 1564735) (lf 927853686309896256) (lf 1564735) (lf 1564735)) (node (lf 1974503) (lf 765686707470549000) (lf 1974503) (lf 1974503)) (node (lf 3227973) (lf 8707691956389057855526) (lf 3227973) (lf 3227973)))) (node (node (node (lf 13355835527) (lf 783715955024183312) (lf 891813889074315320) (lf 13355835527)) (node (lf 100617059360903) (lf 117661435084824) (lf 100617059360903) (lf 100617059360903)) (node (lf 130306960629901) (lf 1004410478975811604) (lf 130306960629901) (lf 130306960629901)) (node (lf 8389566517) (lf 801717704855011340) (lf 8389566517) (lf 8389566517))) (node (node (lf 3154255887) (lf 117660831105064) (lf 8117513257211776352326) (lf 3154255887)) (node (lf 100617462112403) (lf 819754091852234792) (lf 100617462112403) (lf 100617462112403)) (node (lf 135804250415315) (lf 1004410481391730744) (lf 135804250415315) (lf 135804250415315)) (node (lf 1007735) (lf 891794094777925652) (lf 1007735) (lf 1007735))) (node (node (lf 3691192343) (lf 119860458971226) (lf 3691192343) (lf 3691192343)) (node (lf 1515577) (lf 918836590645035060) (lf 1515577) (lf 1515577)) (node (lf 1585317652275527712) (lf 129757338304620) (lf 1585317652275527712) (lf 1585317652275527712)) (node (lf 3522845) (lf 115454224334884) (lf 3522845) (lf 3522845))) (node (node (lf 990879889489084564) (lf 981896878617214992) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 12953526433) (lf 981897974504865864) (lf 12953526433) (lf 12953526433)) (node (lf 16846250187) (lf 8707691939896383438856) (lf 16846250187) (lf 16846250187)) (node (lf 3539279) (lf 891803991053746214) (lf 3539279) (lf 3539279))))) (node (node (node (node (lf 155659) (lf 3228003) (lf 882798993238163498) (lf 155659)) (node (lf 1826971) (lf 102258474024984) (lf 1826971) (lf 1826971)) (node (lf 98531217821732469624815622) (lf 860288693024784392) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 16980484325) (lf 7748524298456525225992) (lf 16980484325) (lf 16980484325))) (node (node (lf 9195012228) (lf 100066497314840) (lf 990899676335603772) (lf 9195012228)) (node (lf 11745452171) (lf 7600842270470639566876) (lf 11745452171) (lf 11745452171)) (node (lf 44535523123217) (lf 122608700391460) (lf 44535523123217) (lf 44535523123217)) (node (lf 140753998905528) (lf 7969939272735994298380) (lf 140753998905528) (lf 140753998905528))) (node (node (lf 10035389081661512728584) (lf 107214463893556) (lf 990907374527807570) (lf 10035389081661512728584)) (node (lf 64324987412501) (lf 112163071459368) (lf 64324987412501) (lf 64324987412501)) (node (lf 51133398278219) (lf 107764957970500) (lf 51133398278219) (lf 51133398278219)) (node (lf 8658067521) (lf 1062930883168305172) (lf 8658067521) (lf 8658067521))) (node (node (lf 84628054252200188107210772) (lf 1080943082922508304) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 33539064422427) (lf 9298239976024551850036) (lf 33539064422427) (lf 33539064422427)) (node (lf 1990891) (lf 7969660047360073564168) (lf 1990891) (lf 1990891)) (node (lf 3309867) (lf 129749620490276) (lf 3309867) (lf 3309867)))) (node (node (node (lf 7158066364012550996100) (lf 3252619) (lf 97864319991858) (lf 7158066364012550996100)) (node (lf 532513) (lf 963869282075574296) (lf 532513) (lf 532513)) (node (lf 48933166948361) (lf 105012755988492) (lf 48933166948361) (lf 48933166948361)) (node (lf 16040943823) (lf 8707836055084459556872) (lf 16040943823) (lf 16040943823))) (node (node (lf 11476885643) (lf 89620666974236) (lf 129750157590588) (lf 11476885643)) (node (lf 11142328850567594852366) (lf 9297996768450533867548) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 981902380672499858) (lf 105014501015590) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 16846119099) (lf 747678906030800916) (lf 16846119099) (lf 16846119099))) (node (node (lf 10403094675) (lf 102265520717882) (lf 10403094675) (lf 10403094675)) (node (lf 12349513906) (lf 1080981565829988392) (lf 12349513906) (lf 12349513906)) (node (lf 9224371956933029609626) (lf 122608835002438) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 3318163) (lf 972868784883023908) (lf 3318163) (lf 3318163))) (node (node (lf 12550627475) (lf 1134986279256391696) (lf 12550627475) (lf 12550627475)) (node (lf 35738222026781) (lf 9298023806540972556346) (lf 35738222026781) (lf 35738222026781)) (node (lf 1892455) (lf 74774575611912) (lf 1892455) (lf 1892455)) (node (lf 3244349) (lf 765703203903062054) (lf 3244349) (lf 3244349)))) (node (node (node (lf 13221601413) (lf 89620667195420) (lf 101162854875192) (lf 13221601413)) (node (lf 10773348927599102173218) (lf 927847081589604376) (lf 10773348927599102173218) (lf 10773348927599102173218)) (node (lf 8634004080183119200394) (lf 105012756643852) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 1990771) (lf 76971182948364) (lf 1990771) (lf 1990771))) (node (node (lf 9731940485) (lf 95668450738216) (lf 945863681672626244) (lf 9731940485)) (node (lf 16174817425) (lf 1135019266753396764) (lf 16174817425) (lf 16174817425)) (node (lf 6241853461) (lf 1004423674591936554) (lf 6241853461) (lf 6241853461)) (node (lf 114852675792886373586534460) (lf 801722105317441556) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 29139004465157) (lf 981891934036115520) (lf 29139004465157) (lf 29139004465157)) (node (lf 101717107957927) (lf 9298023799943902789678) (lf 101717107957927) (lf 101717107957927)) (node (lf 139103053652125) (lf 1004423677276291154) (lf 139103053652125) (lf 139103053652125)) (node (lf 3522833) (lf 101159096746020) (lf 3522833) (lf 3522833))) (node (node (lf 85837127663781805736280076) (lf 7600923328666862616592) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 516143) (lf 1135019269169315904) (lf 516143) (lf 516143)) (node (lf 7449976939) (lf 801715504489578504) (lf 7449976939) (lf 7449976939)) (node (lf 3211591) (lf 909818389160493094) (lf 3211591) (lf 3211591)))) (node (node (node (lf 7305658333200028598407) (lf 864770297587589136) (lf 972878680488017976) (lf 7305658333200028598407)) (node (lf 1035923583015338118) (lf 1080977167783411736) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 1062970472097464460) (lf 945860935041040404) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 7986798647) (lf 828739302619283468) (lf 7986798647) (lf 7986798647))) (node (node (lf 5301985295) (lf 138549404860456) (lf 990902974870585418) (lf 5301985295)) (node (lf 102816619585683) (lf 112162266054696) (lf 102816619585683) (lf 102816619585683)) (node (lf 8191327264458147414166) (lf 105015709433912) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 2105595) (lf 972858889278554132) (lf 2105595) (lf 2105595))) (node (node (lf 3691175943) (lf 1080977173353726030) (lf 3691175943) (lf 3691175943)) (node (lf 35737953558569) (lf 7600923348458071916596) (lf 35737953558569) (lf 35737953558569)) (node (lf 876645) (lf 630578718649188360) (lf 876645) (lf 876645)) (node (lf 3473695) (lf 7785119780) (lf 3473695) (lf 3473695))) (node (node (lf 270363) (lf 8043708236831480463376) (lf 270363) (lf 270363)) (node (lf 581699) (lf 1135026961187029064) (lf 581699) (lf 581699)) (node (lf 1941613) (lf 909801896486076424) (lf 1941613) (lf 1941613)) (node (lf 3424599) (lf 1062940778772955174) (lf 3424599) (lf 3424599))))) (node (node (node (node (lf 1204357) (lf 3244397) (lf 990885382684540970) (lf 1204357)) (node (lf 1826959) (lf 113254932480024) (lf 1826959) (lf 1826959)) (node (lf 963883583311200390) (lf 909832137216704520) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 1957999) (lf 7969903241739952013320) (lf 1957999) (lf 1957999))) (node (node (lf 1812045835) (lf 107215269134360) (lf 972886377069330492) (lf 1812045835)) (node (lf 15771984011) (lf 7084360458003596869660) (lf 15771984011) (lf 15771984011)) (node (lf 7583965257) (lf 115461539381284) (lf 7583965257) (lf 7583965257)) (node (lf 8389615707) (lf 747678904554389524) (lf 8389615707) (lf 8389615707))) (node (node (lf 9731940489) (lf 1135006070465912884) (lf 9731940489) (lf 9731940489)) (node (lf 31339638464533) (lf 1080969471201902632) (lf 31339638464533) (lf 31339638464533)) (node (lf 12765696388194831515674) (lf 1004421477313478724) (lf 12765696388194831515674) (lf 12765696388194831515674)) (node (lf 2105597) (lf 945837293393559572) (lf 2105597) (lf 2105597))) (node (node (lf 1269787) (lf 6862891436130552741904) (lf 1269787) (lf 1269787)) (node (lf 94905178124558541550665754) (lf 918839889314185270) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 1990819) (lf 747672307484622856) (lf 1990819) (lf 1990819)) (node (lf 3506479) (lf 990910671452045348) (lf 3506479) (lf 3506479)))) (node (node (node (lf 2483101701) (lf 3375485) (lf 891810590539431986) (lf 2483101701)) (node (lf 105563922071696) (lf 864791188308672536) (lf 105563922071696) (lf 105563922071696)) (node (lf 12101460473106039078920) (lf 105012756185100) (lf 12101460473106039078920) (lf 12101460473106039078920)) (node (lf 16040714415) (lf 666609713080860684) (lf 16040714415) (lf 16040714415))) (node (node (lf 1155085) (lf 837759151358033948) (lf 8117459212916736180292) (lf 1155085)) (node (lf 16040452267) (lf 8043645193033766928412) (lf 16040452267) (lf 16040452267)) (node (lf 6241853523) (lf 909832139229970470) (lf 6241853523) (lf 6241853523)) (node (lf 68727732019293) (lf 7969741118750436147220) (lf 68727732019293) (lf 68727732019293))) (node (node (lf 14161207443) (lf 1080966176089964602) (lf 14161207443) (lf 14161207443)) (node (lf 12349513876) (lf 6862999539014284247086) (lf 12349513876) (lf 12349513876)) (node (lf 8389369947) (lf 1004423676739420234) (lf 8389369947) (lf 8389369947)) (node (lf 3293449) (lf 93462515236900) (lf 3293449) (lf 3293449))) (node (node (lf 14698373275) (lf 7084360451406527102992) (lf 14698373275) (lf 14698373275)) (node (lf 68723570860061) (lf 1135019268766662714) (lf 68723570860061) (lf 68723570860061)) (node (lf 2023655) (lf 747672308961034248) (lf 2023655) (lf 2023655)) (node (lf 3408193) (lf 801731998506172454) (lf 3408193) (lf 3408193)))) (node (node (node (lf 2617319431) (lf 13691543619) (lf 7748515317645549535288) (lf 2617319431)) (node (lf 1368103) (lf 1135012667535654936) (lf 1368103) (lf 1368103)) (node (lf 130305886871749) (lf 860278798225293332) (lf 130305886871749) (lf 130305886871749)) (node (lf 8255332403) (lf 6567788564747913576460) (lf 8255332403) (lf 8255332403))) (node (node (lf 10537246853) (lf 102265520603176) (lf 990899677946413124) (lf 10537246853)) (node (lf 32439150206995) (lf 9298239962830412316700) (lf 32439150206995) (lf 32439150206995)) (node (lf 7852499013) (lf 882810542271004722) (lf 7852499013) (lf 7852499013)) (node (lf 140754468946156) (lf 7453313349478921994260) (lf 140754468946156) (lf 140754468946156))) (node (node (lf 99516339626117) (lf 1135014321366990912) (lf 99516339626117) (lf 99516339626117)) (node (lf 135802102669479) (lf 6863008549512073887796) (lf 135802102669479) (lf 135802102669479)) (node (lf 1135028616763637916) (lf 1062968272133914712) (lf 1135028616763637916) (lf 1135028616763637916)) (node (lf 3473689) (lf 101160438923300) (lf 3473689) (lf 3473689))) (node (node (lf 121506572230805) (lf 9298023783451228373008) (lf 121506572230805) (lf 121506572230805)) (node (lf 1564847) (lf 8855419045659984740416) (lf 1564847) (lf 1564847)) (node (lf 8255266859) (lf 828737102253850632) (lf 8255266859) (lf 8255266859)) (node (lf 3162443) (lf 1062940778772791334) (lf 3162443) (lf 3162443)))) (node (node (node (lf 22541129293829) (lf 107212047974416) (lf 7969939296925250109496) (lf 22541129293829)) (node (lf 22542605918217) (lf 810733698323644444) (lf 22542605918217) (lf 22542605918217)) (node (lf 44535523139655) (lf 1062954525352886292) (lf 44535523139655) (lf 44535523139655)) (node (lf 2023639) (lf 990868890009960460) (lf 2023639) (lf 2023639))) (node (node (lf 11745222795) (lf 864786796906020910) (lf 990907372917112912) (lf 11745222795)) (node (lf 8929061900174174208146) (lf 837769590141796392) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 1777753) (lf 12818448444) (lf 1777753) (lf 1777753)) (node (lf 2105535) (lf 882786896194338836) (lf 2105535) (lf 2105535))) (node (node (lf 12282159239) (lf 1135026963804553306) (lf 12282159239) (lf 12282159239)) (node (lf 35737953542169) (lf 927840484519903284) (lf 35737953542169) (lf 35737953542169)) (node (lf 843811) (lf 8117197971152999383048) (lf 843811) (lf 843811)) (node (lf 3195173) (lf 972885277557686308) (lf 3195173) (lf 3195173))) (node (node (lf 221199) (lf 85764591550488) (lf 221199) (lf 221199)) (node (lf 1630403) (lf 1135026966556016730) (lf 1630403) (lf 1630403)) (node (lf 1639371844329750628) (lf 990866690986704904) (lf 1639371844329750628) (lf 1639371844329750628)) (node (lf 3473755) (lf 8707854085975643488294) (lf 3473755) (lf 3473755))))) (node (node (node (node (lf 1204359) (lf 3285391) (lf 7305739413381651562546) (lf 1204359)) (node (lf 2214830097) (lf 810743593928343576) (lf 2214830097) (lf 2214830097)) (node (lf 44535120453701) (lf 1004418174752014344) (lf 44535120453701) (lf 44535120453701)) (node (lf 7584210991) (lf 972852292208951304) (lf 7584210991) (lf 7584210991))) (node (node (lf 2885902347) (lf 13690757144) (lf 129749620490300) (lf 2885902347)) (node (lf 15906201741) (lf 8855247889082935050268) (lf 15906201741) (lf 15906201741)) (node (lf 12396716465226540187664) (lf 120959097602084) (lf 12396716465226540187664) (lf 12396716465226540187664)) (node (lf 16980599027) (lf 882786895388770324) (lf 16980599027) (lf 16980599027))) (node (node (lf 3422724115) (lf 107214598111286) (lf 3422724115) (lf 3422724115)) (node (lf 64325524299813) (lf 117653516124200) (lf 64325524299813) (lf 64325524299813)) (node (lf 121510733373595) (lf 1062972120760156228) (lf 121510733373595) (lf 121510733373595)) (node (lf 2105537) (lf 1062930883705405460) (lf 2105537) (lf 2105537))) (node (node (lf 6107144219) (lf 9297861653864642740240) (lf 6107144219) (lf 6107144219)) (node (lf 138001260109979) (lf 927841584031531062) (lf 138001260109979) (lf 138001260109979)) (node (lf 7315693637) (lf 74770817515528) (lf 7315693637) (lf 7315693637)) (node (lf 3277107) (lf 6567806593440074252326) (lf 3277107) (lf 3277107)))) (node (node (node (lf 4630618117) (lf 3539325) (lf 972875383832248370) (lf 4630618117)) (node (lf 352291) (lf 1135007169977434136) (lf 352291) (lf 352291)) (node (lf 120410416455883) (lf 909832137485139980) (lf 120410416455883) (lf 120410416455883)) (node (lf 1657386792662171728) (lf 7231790286609372577804) (lf 1657386792662171728) (lf 1657386792662171728))) (node (node (lf 1206980094371930122) (lf 112161126055964) (lf 945863679390908484) (lf 1206980094371930122)) (node (lf 8781505959233624260750) (lf 927827290380369948) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 6241804357) (lf 1004423674323501094) (lf 6241804357) (lf 6241804357)) (node (lf 70926889492541) (lf 765693304540315668) (lf 70926889492541) (lf 70926889492541))) (node (node (lf 1220629) (lf 112163072270400) (lf 1220629) (lf 1220629)) (node (lf 31339772698647) (lf 7600869301964008489006) (lf 31339772698647) (lf 31339772698647)) (node (lf 68725718605853) (lf 122610042732624) (lf 68725718605853) (lf 68725718605853)) (node (lf 3244301) (lf 828760191729549348) (lf 3244301) (lf 3244301))) (node (node (lf 33537319477261) (lf 7896017190651223769104) (lf 33537319477261) (lf 33537319477261)) (node (lf 68723570810909) (lf 927847081589669952) (lf 68723570810909) (lf 68723570810909)) (node (lf 16040911015) (lf 7969741112153366380552) (lf 16040911015) (lf 16040911015)) (node (lf 3522881) (lf 828753594928267302) (lf 3522881) (lf 3522881)))) (node (node (node (lf 10134560903) (lf 702640711203520528) (lf 882806689819557944) (lf 10134560903)) (node (lf 30239724199943) (lf 119852807815192) (lf 30239724199943) (lf 30239724199943)) (node (lf 130305886871693) (lf 1004400583371014164) (lf 130305886871693) (lf 130305886871693)) (node (lf 16846315731) (lf 7453232280287582666764) (lf 16846315731) (lf 16846315731))) (node (node (lf 7526974222789667537028) (lf 107215269134376) (lf 972886377069412422) (lf 7526974222789667537028)) (node (lf 92487031319406406334308386) (lf 112161863352360) (lf 92487031319406406334308386) (lf 92487031319406406334308386)) (node (lf 1761367) (lf 105015306780722) (lf 1761367) (lf 1761367)) (node (lf 140754468831452) (lf 8117396136133673811988) (lf 140754468831452) (lf 140754468831452))) (node (node (lf 98966046916740) (lf 117660831105096) (lf 98966046916740) (lf 98966046916740)) (node (lf 9076653869361651925158) (lf 8855256909476329340980) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1827031) (lf 1062972122370768988) (lf 1827031) (lf 1827031)) (node (lf 3391773) (lf 107756703416356) (lf 3391773) (lf 3391773))) (node (node (lf 121506840682637) (lf 981863889644355600) (lf 121506840682637) (lf 121506840682637)) (node (lf 11806492703664705601592) (lf 119860458373192) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 15906726091) (lf 828737103596027912) (lf 15906726091) (lf 15906726091)) (node (lf 3359055) (lf 7969876236634862157862) (lf 3359055) (lf 3359055)))) (node (node (node (lf 40134926082057) (lf 1080971122617221136) (lf 972878682367131704) (lf 40134926082057)) (node (lf 1400875) (lf 85766739132444) (lf 1400875) (lf 1400875)) (node (lf 113813078204559) (lf 105014769303588) (lf 113813078204559) (lf 113813078204559)) (node (lf 16577781975) (lf 882782500563746828) (lf 16577781975) (lf 16577781975))) (node (node (lf 13892968591) (lf 112161864310830) (lf 1062968266563715152) (lf 13892968591)) (node (lf 31339638579237) (lf 1080963973643681832) (lf 31339638579237) (lf 31339638579237)) (node (lf 5973401673) (lf 122610311200828) (lf 5973401673) (lf 5973401673)) (node (lf 2056383) (lf 882786898610257940) (lf 2056383) (lf 2056383))) (node (node (lf 48929945346069) (lf 783705503086870544) (lf 48929945346069) (lf 48929945346069)) (node (lf 11511025036863824265240) (lf 927853685504589876) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 1925349) (lf 6567707497755597504520) (lf 1925349) (lf 1925349)) (node (lf 3326245) (lf 972886377069330468) (lf 3326245) (lf 3326245))) (node (node (lf 1319067) (lf 85766739034136) (lf 1319067) (lf 1319067)) (node (lf 11953940559313576148996) (lf 9298239996915272777818) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 139104127639757) (lf 7453367386077380771848) (lf 139104127639757) (lf 139104127639757)) (node (lf 3375457) (lf 7231952432688632627242) (lf 3375457) (lf 3375457)))))) (node (node (node (node (node (lf 286725) (lf 3514795) (lf 1062942977796046890) (lf 286725)) (node (lf 1269911) (lf 95660598951960) (lf 1269911) (lf 1269911)) (node (lf 1630279) (lf 105012487553032) (lf 1630279) (lf 1630279)) (node (lf 16980517101) (lf 8707745983091911983112) (lf 16980517101) (lf 16980517101))) (node (node (lf 79174032212100) (lf 13086556184) (lf 107757508788284) (lf 79174032212100)) (node (lf 10994736874783047434250) (lf 6862972507520915324956) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 8781650092016033906830) (lf 12818284580) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 2105561) (lf 990868890010124300) (lf 2105561) (lf 2105561))) (node (node (lf 10035172900632860393480) (lf 837768497676632116) (lf 8117540285406610391122) (lf 10035172900632860393480)) (node (lf 64325524299827) (lf 1080966172666970152) (lf 64325524299827) (lf 64325524299827)) (node (lf 5973286937) (lf 909834889686761540) (lf 5973286937) (lf 5973286937)) (node (lf 9445859000902036996286) (lf 945837291111841812) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 48932092846089) (lf 112159849906192) (lf 48932092846089) (lf 48932092846089)) (node (lf 105565532897460) (lf 9298086853637220974644) (lf 105565532897460) (lf 105565532897460)) (node (lf 1990887) (lf 7453151213295266594824) (lf 1990887) (lf 1990887)) (node (lf 3162411) (lf 115454224498724) (lf 3162411) (lf 3162411)))) (node (node (node (lf 1597579) (lf 3506545) (lf 972875381952970802) (lf 1597579)) (node (lf 270361) (lf 864790088797028376) (lf 270361) (lf 270361)) (node (lf 48933166964745) (lf 122604674252808) (lf 48933166964745) (lf 48933166964745)) (node (lf 16175194343) (lf 8117513223126915891208) (lf 16175194343) (lf 16175194343))) (node (node (lf 13624254603) (lf 131952334995480) (lf 118755041148988) (lf 13624254603)) (node (lf 61026049810471) (lf 837755297430192156) (lf 61026049810471) (lf 61026049810471)) (node (lf 50033618214931) (lf 860280998456541222) (lf 50033618214931) (lf 50033618214931)) (node (lf 16846315707) (lf 990873288056274964) (lf 16846315707) (lf 16846315707))) (node (node (lf 5570453523) (lf 1135007172595253302) (lf 5570453523) (lf 5570453523)) (node (lf 93091568025198314593222676) (lf 131955086458920) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 9224371956933029675210) (lf 122608834707526) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 3252619) (lf 882796790993436708) (lf 3252619) (lf 3252619))) (node (node (lf 10537361547) (lf 112159850037264) (lf 10537361547) (lf 10537361547)) (node (lf 1126004372998013082) (lf 864793387868880954) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 1941733) (lf 972852292208590856) (lf 1941733) (lf 1941733)) (node (lf 3359035) (lf 7748398214159633039398) (lf 3359035) (lf 3359035)))) (node (node (node (lf 10000343173) (lf 3506559) (lf 972878680487854136) (lf 10000343173)) (node (lf 29139809902597) (lf 1135009369000722456) (lf 29139809902597) (lf 29139809902597)) (node (lf 120410416439435) (lf 1004421473555382284) (lf 120410416439435) (lf 120410416439435)) (node (lf 1974511) (lf 828739301008506892) (lf 1974511) (lf 1974511))) (node (node (lf 10537246859) (lf 1080953531236483100) (lf 7969939303522319876164) (lf 10537246859)) (node (lf 1581201) (lf 927853683893977116) (lf 1581201) (lf 1581201)) (node (lf 7852417045) (lf 1004410480452206634) (lf 7852417045) (lf 7852417045)) (node (lf 114852675792889672658419804) (lf 7231925398996240449556) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 1946361877) (lf 981890277923356707) (lf 1946361877) (lf 1946361877)) (node (lf 93694038668630720082395158) (lf 918839888777314350) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 139103053766861) (lf 14966227024) (lf 139103053766861) (lf 139103053766861)) (node (lf 3408145) (lf 972875381952888868) (lf 3408145) (lf 3408145))) (node (node (lf 85835946946058649289785356) (lf 9297996761853464100880) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 532543) (lf 963882483328925760) (lf 532543) (lf 532543)) (node (lf 1974501) (lf 7231889363602151653384) (lf 1974501) (lf 1974501)) (node (lf 3293509) (lf 828753598686363686) (lf 3293509) (lf 3293509)))) (node (node (node (lf 11208417415) (lf 810737552788455440) (lf 909828285167910968) (lf 11208417415)) (node (lf 127005875364007) (lf 119860458373144) (lf 127005875364007) (lf 127005875364007)) (node (lf 1062970472097464516) (lf 1004411578487455764) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 13724936101522781798452) (lf 801717707270930444) (lf 13724936101522781798452) (lf 13724936101522781798452))) (node (node (lf 5301739535) (lf 119857706909736) (lf 8117540278809540624454) (lf 5301739535)) (node (lf 133602945179827) (lf 837768490630152232) (lf 133602945179827) (lf 133602945179827)) (node (lf 119311441649815) (lf 891817741928415288) (lf 119311441649815) (lf 119311441649815)) (node (lf 1007727) (lf 909808493555843092) (lf 1007727) (lf 1007727))) (node (node (lf 5838675991) (lf 119860459233370) (lf 5838675991) (lf 5838675991)) (node (lf 35737953558581) (lf 9297996781644673400884) (lf 35737953558581) (lf 35737953558581)) (node (lf 1585337443753328672) (lf 5460866824533992112136) (lf 1585337443753328672) (lf 1585337443753328672)) (node (lf 3359007) (lf 118753161871396) (lf 3359007) (lf 3359007))) (node (node (lf 990879889489084556) (lf 1080976070419546128) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 17248559289) (lf 1080977167783411784) (lf 17248559289) (lf 17248559289)) (node (lf 16846250155) (lf 828737106011947016) (lf 16846250155) (lf 16846250155)) (node (lf 3211601) (lf 8707773021182350671910) (lf 3211601) (lf 3211601))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3309923) (lf 891806190077001770) (lf 77978150488493595035746308)) (node (lf 1237135) (lf 105557411561496) (lf 1237135) (lf 1237135)) (node (lf 98531217821735768159698950) (lf 105012487749640) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 15906676941) (lf 7969885227341442498568) (lf 15906676941) (lf 15906676941))) (node (node (lf 9664798854) (lf 107214597963800) (lf 1062957271447273532) (lf 9664798854)) (node (lf 15772016811) (lf 7895990175650529263644) (lf 15772016811) (lf 15772016811)) (node (lf 7583965263) (lf 108864469516324) (lf 7583965263) (lf 7583965263)) (node (lf 2056315) (lf 945832895347048460) (lf 2056315) (lf 2056315))) (node (node (lf 10035389081661512712200) (lf 112162266964020) (lf 1062964968565866578) (lf 10035389081661512712200)) (node (lf 33538930286629) (lf 927847081589604392) (lf 33538930286629) (lf 33538930286629)) (node (lf 12765696388745191374922) (lf 122608700489796) (lf 12765696388745191374922) (lf 12765696388745191374922)) (node (lf 1056881) (lf 81371645739028) (lf 1056881) (lf 1056881))) (node (node (lf 84628054252196339615170568) (lf 1134986279256260624) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (node (lf 32439015923739) (lf 7084387493895012302902) (lf 32439015923739) (lf 32439015923739)) (node (lf 1925315) (lf 8117233999950018412552) (lf 1925315) (lf 1925315)) (node (lf 3359023) (lf 7785283620) (lf 3359023) (lf 3359023)))) (node (node (node (lf 1089541) (lf 3449251) (lf 882803388868755506) (lf 1089541)) (node (lf 10805813393) (lf 1080962874132037656) (lf 10805813393) (lf 10805813393)) (node (lf 48933703852041) (lf 860278797688422412) (lf 48933703852041) (lf 48933703852041)) (node (lf 16040943791) (lf 972852294088065032) (lf 16040943791) (lf 16040943791))) (node (node (lf 13624369291) (lf 783715955829489692) (lf 891820483728162884) (lf 13624369291)) (node (lf 11142328850567594819598) (lf 864776895194464284) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 1089988771729391762) (lf 882810541465698342) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 9298289549712696230074) (lf 7231871355800711905300) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 12013707411) (lf 112162669617210) (lf 12013707411) (lf 12013707411)) (node (lf 101167217918100) (lf 1080983764853276712) (lf 101167217918100) (lf 101167217918100)) (node (lf 9224371956382669815962) (lf 111063492853834) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 3178761) (lf 990883183660941348) (lf 3178761) (lf 3178761))) (node (node (lf 14698111123) (lf 6641611572038928285712) (lf 14698111123) (lf 14698111123)) (node (lf 68723839311931) (lf 112162668871738) (lf 68723839311931) (lf 68723839311931)) (node (lf 7986798663) (lf 6272640657369000624136) (lf 7986798663) (lf 7986798663)) (node (lf 3277117) (lf 801731997163995174) (lf 3277117) (lf 3277117)))) (node (node (node (lf 13221666949) (lf 10939293736) (lf 7305793459875714990136) (lf 13221666949)) (node (lf 10773348921001831055364) (lf 963875879145439256) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 8634058123378647646346) (lf 122604942688268) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 7852679251) (lf 945832893064970252) (lf 7852679251) (lf 7852679251))) (node (node (lf 10537279629) (lf 107214061027368) (lf 8117540277710028996676) (lf 10537279629)) (node (lf 131954281660560) (lf 8855364982673246896156) (lf 131954281660560) (lf 131954281660560)) (node (lf 7852466245) (lf 105014769909802) (lf 7852466245) (lf 7852466245)) (node (lf 139105067180253) (lf 828743699323617300) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 3557007381) (lf 1080969474624847936) (lf 3557007381) (lf 3557007381)) (node (lf 101717107957911) (lf 112161863565358) (lf 101717107957911) (lf 101717107957911)) (node (lf 138553297944780) (lf 115461539659858) (lf 138553297944780) (lf 138553297944780)) (node (lf 3424531) (lf 882806686598234148) (lf 3424531) (lf 3424531))) (node (node (lf 85837127663780156267462668) (lf 7896071233846752313360) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 1581247) (lf 8855365002464456196160) (lf 1581247) (lf 1581247)) (node (lf 7315742795) (lf 7231925392399170682888) (lf 7315742795) (lf 7315742795)) (node (lf 3424585) (lf 91264834306086) (lf 3424585) (lf 3424585)))) (node (node (node (lf 1122313) (lf 864780748316999696) (lf 990893079265935416) (lf 1122313)) (node (lf 1035927981061849222) (lf 1080981565829988376) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 8707854107422429315212) (lf 1004418175557320724) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 7986667575) (lf 7969822179145682452492) (lf 7986667575) (lf 7986667575))) (node (node (lf 9731956875) (lf 810743601377476654) (lf 1062960569982255178) (lf 9731956875)) (node (lf 6863008549520194945170) (lf 927840484519739432) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 9076798002144061571222) (lf 122607895478328) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 2105591) (lf 990873288056471572) (lf 2105591) (lf 2105591))) (node (node (lf 5838921751) (lf 1135020366734786638) (lf 5838921751) (lf 5838921751)) (node (lf 35737953558553) (lf 8855301945472603127860) (lf 35737953558553) (lf 35737953558553)) (node (lf 942181) (lf 7231754255613330292744) (lf 942181) (lf 942181)) (node (lf 3490079) (lf 891820483057057828) (lf 3490079) (lf 3490079))) (node (node (lf 270359) (lf 8855364976076177129488) (lf 270359) (lf 270359)) (node (lf 614467) (lf 1135039055815114824) (lf 614467) (lf 614467)) (node (lf 68727060930667) (lf 74772159889416) (lf 68727060930667) (lf 68727060930667)) (node (lf 3359067) (lf 91267250389030) (lf 3359067) (lf 3359067))))) (node (node (node (node (lf 1335429) (lf 3260781) (lf 93466273644586) (lf 1335429)) (node (lf 8191210140627507527822) (lf 117653515862040) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 1035941177349128326) (lf 105012487913480) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 7584211051) (lf 8117477194329896861704) (lf 7584211051) (lf 7584211051))) (node (node (lf 2885787659) (lf 13086818328) (lf 111056043720764) (lf 2885787659)) (node (lf 8633913991695749628042) (lf 810733699665920028) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 5436416017) (lf 122609640030244) (lf 5436416017) (lf 5436416017)) (node (lf 8389615675) (lf 801722100888141844) (lf 8389615675) (lf 8389615675))) (node (node (lf 10805715085) (lf 837769597188259894) (lf 10805715085) (lf 10805715085)) (node (lf 64325255864357) (lf 1135012667535654952) (lf 64325255864357) (lf 64325255864357)) (node (lf 121510733439179) (lf 990899682979577924) (lf 121510733439179) (lf 121510733439179)) (node (lf 17249050865) (lf 8117540251321749930004) (lf 17249050865) (lf 17249050865))) (node (node (lf 1946378259) (lf 7084252365015470014480) (lf 1946378259) (lf 1946378259)) (node (lf 94905178124558541550600218) (lf 8855301946572114755638) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 8929278100447367282850) (lf 765686706262540296) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3522863) (lf 118755041148964) (lf 3522863) (lf 3522863)))) (node (node (node (lf 4630585349) (lf 3391869) (lf 909824989048946738) (lf 4630585349)) (node (lf 1335331) (lf 100060390408216) (lf 1335331) (lf 1335331)) (node (lf 1663051) (lf 882810539720867852) (lf 1663051) (lf 1663051)) (node (lf 8855513644349823500462) (lf 6124985642184786214924) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 9887580933094851559428) (lf 864780749122306076) (lf 891820486144081988) (lf 9887580933094851559428)) (node (lf 11745419407) (lf 8855301932278463594524) (lf 11745419407) (lf 11745419407)) (node (lf 5973368901) (lf 105014501179430) (lf 5973368901) (lf 5973368901)) (node (lf 68727732019261) (lf 8707610881700160389140) (lf 68727732019261) (lf 68727732019261))) (node (node (lf 12013756563) (lf 1135009371618508858) (lf 12013756563) (lf 12013756563)) (node (lf 1499191) (lf 7084360467899201519662) (lf 1499191) (lf 1499191)) (node (lf 6241869853) (lf 1062960575552520266) (lf 6241869853) (lf 6241869853)) (node (lf 3326217) (lf 93463857414180) (lf 3326217) (lf 3326217))) (node (node (lf 8043618171440365453450) (lf 810727102596153360) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 35738221977629) (lf 9298140900131284402234) (lf 35738221977629) (lf 35738221977629)) (node (lf 1892551) (lf 7231871349203642138632) (lf 1892551) (lf 1892551)) (node (lf 3440961) (lf 8117369124431514189862) (lf 3440961) (lf 3440961)))) (node (node (node (lf 4764803079) (lf 89619861536784) (lf 7969876246530466807864) (lf 4764803079)) (node (lf 30239724216359) (lf 13690798104) (lf 30239724216359) (lf 30239724216359)) (node (lf 112713566560397) (lf 860280997248581652) (lf 112713566560397) (lf 112713566560397)) (node (lf 7718199347) (lf 6789149493632830849036) (lf 7718199347) (lf 7718199347))) (node (node (lf 112710479093893) (lf 105557411561507) (lf 1062957271984472132) (lf 112710479093893)) (node (lf 32439284424723) (lf 810743593928343592) (lf 32439284424723) (lf 32439284424723)) (node (lf 6241689621) (lf 1004410480989077554) (lf 6241689621) (lf 6241689621)) (node (lf 140754468946140) (lf 828743700665794580) (lf 140754468946140) (lf 140754468946140))) (node (node (lf 810733704834072708) (lf 13691543624) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 100617327796375) (lf 7084369478396991160372) (lf 100617327796375) (lf 100617327796375)) (node (lf 1135028616763637916) (lf 1062972122102333528) (lf 1135028616763637916) (lf 1135028616763637916)) (node (lf 3490073) (lf 972878680487821348) (lf 3490073) (lf 3490073))) (node (node (lf 121506572230797) (lf 112159850299408) (lf 121506572230797) (lf 121506572230797)) (node (lf 1581121) (lf 9298140903429819285568) (lf 1581121) (lf 1581121)) (node (lf 7181262891) (lf 7231952413996934955016) (lf 7181262891) (lf 7181262891)) (node (lf 3195211) (lf 91267250225190) (lf 3195211) (lf 3195211)))) (node (node (node (lf 22541666230281) (lf 112161125957648) (lf 945857084602859576) (lf 22541666230281)) (node (lf 31338833174537) (lf 819740897712603164) (lf 31338833174537) (lf 31338833174537)) (node (lf 12322920481182758551566) (lf 105013293514772) (lf 12322920481182758551566) (lf 12322920481182758551566)) (node (lf 2023607) (lf 882782498147827724) (lf 2023607) (lf 2023607))) (node (node (lf 13892706443) (lf 878307492130979886) (lf 1062964968028782672) (lf 13892706443)) (node (lf 8929061901273685835922) (lf 864791188308672552) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 729175) (lf 122609640030268) (lf 729175) (lf 729175)) (node (lf 2056439) (lf 7748515297854340235284) (lf 2056439) (lf 2056439))) (node (node (lf 14429642887) (lf 1135026965952036954) (lf 14429642887) (lf 14429642887)) (node (lf 31339638497305) (lf 981883680853655604) (lf 31339638497305) (lf 31339638497305)) (node (lf 942187) (lf 630578722407284744) (lf 942187) (lf 942187)) (node (lf 3227941) (lf 1062957271447273508) (lf 3227941) (lf 3227941))) (node (node (lf 188431) (lf 810733698323546136) (lf 188431) (lf 188431)) (node (lf 1663171) (lf 1135039061183922288) (lf 1663171) (lf 1663171)) (node (lf 1639378441600868458) (lf 1062924286098374664) (lf 1639378441600868458) (lf 1639378441600868458)) (node (lf 3490139) (lf 990883185271996454) (lf 3490139) (lf 3490139))))) (node (node (node (node (lf 1335431) (lf 3375473) (lf 828760193340211250) (lf 1335431)) (node (lf 4362346525) (lf 864786790262095896) (lf 4362346525) (lf 4362346525)) (node (lf 48933166964805) (lf 1004421473286946824) (lf 48933166964805) (lf 48933166964805)) (node (lf 7449960495) (lf 990866690986868744) (lf 7449960495) (lf 7449960495))) (node (node (lf 5033517067) (lf 113262784528408) (lf 7785283644) (lf 5033517067)) (node (lf 1941645) (lf 9297969746852769595420) (lf 1941645) (lf 1941645)) (node (lf 1728595) (lf 122610311200804) (lf 1728595) (lf 1728595)) (node (lf 16980599019) (lf 891794094777729044) (lf 16980599019) (lf 16980599019))) (node (node (lf 5570207763) (lf 112162401181750) (lf 5570207763) (lf 5570207763)) (node (lf 64325524299797) (lf 131948912115752) (lf 64325524299797) (lf 64325524299797)) (node (lf 138003407855819) (lf 107764958265412) (lf 138003407855819) (lf 138003407855819)) (node (lf 3162371) (lf 765703198936973348) (lf 3162371) (lf 3162371))) (node (node (lf 3959644179) (lf 810727101253877776) (lf 3959644179) (lf 3959644179)) (node (lf 138001260044443) (lf 1080963973643829302) (lf 138001260044443) (lf 138001260044443)) (node (lf 7315693605) (lf 882780298319003656) (lf 7315693605) (lf 7315693605)) (node (lf 3424565) (lf 765703200144965670) (lf 3424565) (lf 3424565)))) (node (node (node (lf 2483200005) (lf 3359103) (lf 990889782341763122) (lf 2483200005)) (node (lf 417827) (lf 864793387331960856) (lf 417827) (lf 417827)) (node (lf 129206509478091) (lf 105012756348940) (lf 129206509478091) (lf 129206509478091)) (node (lf 13577380161132323242064) (lf 666609716033650700) (lf 13577380161132323242064) (lf 13577380161132323242064))) (node (node (lf 1206980094170578948) (lf 112163273539612) (lf 972885277557784644) (lf 1206980094170578948)) (node (lf 1581231) (lf 963856087936204828) (lf 1581231) (lf 1581231)) (node (lf 7852499027) (lf 1062954526560845862) (lf 7852499027) (lf 7852499027)) (node (lf 68727329366109) (lf 7305676346494193844244) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 29138736029715) (lf 112163273834560) (lf 29138736029715) (lf 29138736029715)) (node (lf 65424767508519) (lf 8855247898978539700270) (lf 65424767508519) (lf 65424767508519)) (node (lf 1024093) (lf 120959097602128) (lf 1024093) (lf 1024093)) (node (lf 3260685) (lf 97860561813540) (lf 3260685) (lf 3260685))) (node (node (lf 33537050976269) (lf 8855247882485865283600) (lf 33537050976269) (lf 33537050976269)) (node (lf 11658630518499585720348) (lf 981890277923422272) (lf 11658630518499585720348) (lf 11658630518499585720348)) (node (lf 16577781959) (lf 8707610875103090622472) (lf 16577781959) (lf 16577781959)) (node (lf 3547567) (lf 7231952430489609371686) (lf 3547567) (lf 3547567)))) (node (node (node (lf 11208302727) (lf 878287698908119056) (lf 891813886658396216) (lf 11208302727)) (node (lf 56628540203047) (lf 131948912115736) (lf 56628540203047) (lf 56628540203047)) (node (lf 130306960629957) (lf 860288693830090772) (lf 130306960629957) (lf 130306960629957)) (node (lf 16846315699) (lf 747674509326467084) (lf 16846315699) (lf 16846315699))) (node (node (lf 1171471) (lf 13086818344) (lf 990900775847329862) (lf 1171471)) (node (lf 92487031301390908245950482) (lf 927837185984806952) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 12618104419557713788950) (lf 122607492825138) (lf 12618104419557713788950) (lf 12618104419557713788950)) (node (lf 1056891) (lf 8707691946493453205524) (lf 1056891) (lf 1056891))) (node (node (lf 810733704834072708) (lf 131952334995528) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 9076653869361651925142) (lf 9297978767246163886132) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1827023) (lf 120959097798748) (lf 1827023) (lf 1827023)) (node (lf 3440925) (lf 108856349261860) (lf 3440925) (lf 3440925))) (node (node (lf 121506572181645) (lf 1080943082922901520) (lf 121506572181645) (lf 121506572181645)) (node (lf 96718788228421268288241696) (lf 131955086458952) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 15906726059) (lf 7748461248061741924360) (lf 15906726059) (lf 15906726059)) (node (lf 3440975) (lf 8117450189224807006246) (lf 3440975) (lf 3440975)))) (node (node (node (lf 79790579942186610048679940) (lf 1134996725959720976) (lf 8707854095871248138296) (lf 79790579942186610048679940)) (node (lf 32438747488267) (lf 112160655343644) (lf 32438747488267) (lf 32438747488267)) (node (lf 1071978770998051014) (lf 105015306240036) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 16577781943) (lf 891789697402585100) (lf 16577781943) (lf 16577781943))) (node (node (lf 7600842263877932630150) (lf 981880387217866798) (lf 118755041149008) (lf 7600842263877932630150)) (node (lf 31339638579221) (lf 1135007169977434152) (lf 31339638579221) (lf 31339638579221)) (node (lf 5973401625) (lf 129755190755388) (lf 5973401625) (lf 5973401625)) (node (lf 2023663) (lf 891794095449096212) (lf 2023663) (lf 2023663))) (node (node (lf 31337759285257) (lf 810727101253746704) (lf 31337759285257) (lf 31337759285257)) (node (lf 106115288719541) (lf 981896881033134132) (lf 106115288719541) (lf 106115288719541)) (node (lf 1990885) (lf 6789068426640514777096) (lf 1990885) (lf 1990885)) (node (lf 3162407) (lf 108859436351524) (lf 3162407) (lf 3162407))) (node (node (lf 1319063) (lf 112160655245336) (lf 1319063) (lf 1319063)) (node (lf 125358017388738) (lf 122610311200831) (lf 125358017388738) (lf 125358017388738)) (node (lf 16980484331) (lf 882780299124572168) (lf 16980484331) (lf 16980484331)) (node (lf 3408225) (lf 828755795293700138) (lf 3408225) (lf 3408225)))))) (node (node (node (node (node (lf 548869) (lf 3539297) (lf 882798990822244394) (lf 548869)) (node (lf 1269903) (lf 98959536488472) (lf 1269903) (lf 1269903)) (node (lf 47834058006599) (lf 860278797419986952) (lf 47834058006599) (lf 47834058006599)) (node (lf 16175177933) (lf 882780301540491272) (lf 16175177933) (lf 16175177933))) (node (node (lf 79174032212100) (lf 95668450738200) (lf 945863679390810172) (lf 79174032212100)) (node (lf 10994736881380117200906) (lf 7084333436405832597532) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 5436465225) (lf 14965768228) (lf 5436465225) (lf 5436465225)) (node (lf 2105529) (lf 1062926485121794060) (lf 2105529) (lf 2105529))) (node (node (lf 10035389073414974177288) (lf 864790095440904244) (lf 8707836095766389784658) (lf 10035389073414974177288)) (node (lf 29140480991253) (lf 1135009369000722472) (lf 29140480991253) (lf 29140480991253)) (node (lf 1777878) (lf 1004413780731969604) (lf 1777878) (lf 1777878)) (node (lf 8658067569) (lf 972858889278717972) (lf 8658067569) (lf 8658067569))) (node (node (lf 84626873552489231146975240) (lf 927820693310210064) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (node (lf 1531963) (lf 9298122882434240004148) (lf 1531963) (lf 1531963)) (node (lf 1892547) (lf 666607517010395144) (lf 1892547) (lf 1892547)) (node (lf 3244331) (lf 118753162035236) (lf 3244331) (lf 3244331)))) (node (node (node (lf 1335443) (lf 3539313) (lf 990889780730888242) (lf 1335443)) (node (lf 4362346513) (lf 98960878764056) (lf 4362346513) (lf 4362346513)) (node (lf 48933703852101) (lf 860268902083624972) (lf 48933703852101) (lf 48933703852101)) (node (lf 16175194319) (lf 945830696323792904) (lf 16175194319) (lf 16175194319))) (node (node (lf 11476787339) (lf 131954482479128) (lf 1062970465587003452) (lf 11476787339)) (node (lf 61026049810447) (lf 918836589034422300) (lf 61026049810447) (lf 61026049810447)) (node (lf 102158438020456222074355730) (lf 860285396503117862) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 16846250203) (lf 81371645378580) (lf 16846250203) (lf 16846250203))) (node (node (lf 82814444134824463330082835) (lf 864793393975787578) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 101716973740181) (lf 138552156323880) (lf 101716973740181) (lf 101716973740181)) (node (lf 8191345281055680184474) (lf 1004421477447696454) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 3285391) (lf 909818389160312868) (lf 3285391) (lf 3285391))) (node (node (lf 12550643867) (lf 927820693310341136) (lf 12550643867) (lf 12550643867)) (node (lf 9224227823600260169882) (lf 918839889582620730) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 1876165) (lf 990866690986508296) (lf 1876165) (lf 1876165)) (node (lf 3391803) (lf 8117333095634495160358) (lf 3391803) (lf 3391803)))) (node (node (node (lf 13221568645) (lf 3539327) (lf 990893079265771576) (lf 13221568645)) (node (lf 55528894308389) (lf 105557948629016) (lf 55528894308389) (lf 55528894308389)) (node (lf 8634058124478226456770) (lf 1004423672578670604) (lf 8634058124478226456770) (lf 8634058124478226456770)) (node (lf 1974509) (lf 76969840771084) (lf 1974509) (lf 1974509))) (node (node (lf 13758472331) (lf 1134996726765027356) (lf 8117513256112264724548) (lf 13758472331)) (node (lf 1974465) (lf 981896879422521372) (lf 1974465) (lf 1974465)) (node (lf 6241853509) (lf 105014769614890) (lf 6241853509) (lf 6241853509)) (node (lf 114852675792889672658288700) (lf 7305712375291212873748) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 1677893637) (lf 981890282822516800) (lf 1677893637) (lf 1677893637)) (node (lf 93696104730989123407855654) (lf 7896071250339426730030) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 121510733389981) (lf 972892981051457618) (lf 121510733389981) (lf 121510733389981)) (node (lf 3457297) (lf 990889780730806308) (lf 3457297) (lf 3457297))) (node (node (lf 85837127537679366701088780) (lf 864770298124697616) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 516155) (lf 981896881838440512) (lf 516155) (lf 516155)) (node (lf 16108011748) (lf 765686708812726280) (lf 16108011748) (lf 16108011748)) (node (lf 3342661) (lf 882796790993616934) (lf 3342661) (lf 3342661)))) (node (node (node (lf 13355901063) (lf 819744752043212816) (lf 7969903268128231079992) (lf 13355901063)) (node (lf 819750800901554310) (lf 131955086458904) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 990904631520952460) (lf 1004413777510744084) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 2023543) (lf 828739301277106188) (lf 2023543) (lf 2023543))) (node (node (lf 3154239499) (lf 131952334995496) (lf 990900777458040902) (lf 3154239499)) (node (lf 102816485367955) (lf 864790088797028392) (lf 102816485367955) (lf 102816485367955)) (node (lf 135804116164807) (lf 105015709139000) (lf 135804116164807) (lf 135804116164807)) (node (lf 974959) (lf 81369229656084) (lf 974959) (lf 974959))) (node (node (lf 3691175955) (lf 131955086876784) (lf 3691175955) (lf 3691175955)) (node (lf 31339772813353) (lf 864790089333997620) (lf 31339772813353) (lf 31339772813353)) (node (lf 1585337443753263136) (lf 630578717038575624) (lf 1585337443753263136) (lf 1585337443753263136)) (node (lf 3408159) (lf 120952453562404) (lf 3408159) (lf 3408159))) (node (node (lf 990878240020267148) (lf 1135019265948090384) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 1153027620231119008) (lf 1135020364117164104) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 15772246187) (lf 882780298319200264) (lf 15772246187) (lf 15772246187)) (node (lf 3162451) (lf 972868784883367974) (lf 3162451) (lf 3162451))))) (node (node (node (node (lf 1106053) (lf 3342691) (lf 891806192492920874) (lf 1106053)) (node (lf 1564823) (lf 4832165912) (lf 1564823) (lf 1564823)) (node (lf 118211393151111) (lf 882810539452432392) (lf 118211393151111) (lf 118211393151111)) (node (lf 16980484301) (lf 891787500795248648) (lf 16980484301) (lf 16980484301))) (node (node (lf 9664798852) (lf 102265520603160) (lf 107759924707388) (lf 9664798852)) (node (lf 12550758539) (lf 6715425576528734748700) (lf 12550758539) (lf 12550758539)) (node (lf 5436465169) (lf 111063492804644) (lf 5436465169) (lf 5436465169)) (node (lf 8389615731) (lf 8117540246923703418892) (lf 8389615731) (lf 8389615731))) (node (node (lf 9731956877) (lf 1080962877555081268) (lf 990910673062690904) (lf 9731956877)) (node (lf 33538930286613) (lf 963875879145439272) (lf 33538930286613) (lf 33538930286613)) (node (lf 12765696388745191374874) (lf 945863686705791044) (lf 12765696388745191374874) (lf 12765696388745191374874)) (node (lf 8657969217) (lf 7969939277134040809492) (lf 8657969217) (lf 8657969217))) (node (node (lf 84628054252200188107210760) (lf 702640709391581200) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 67623924949035) (lf 918836590779252790) (lf 67623924949035) (lf 67623924949035)) (node (lf 1925283) (lf 8707529810309797806088) (lf 1925283) (lf 1925283)) (node (lf 3440943) (lf 972892974139195428) (lf 3440943) (lf 3440943)))) (node (node (node (lf 872488965) (lf 3187075) (lf 7969876243231931924530) (lf 872488965)) (node (lf 12953329821) (lf 1135006070465789976) (lf 12953329821) (lf 12953329821)) (node (lf 99135164195684672269221896) (lf 860285394758287372) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 16040911055) (lf 990866692597579784) (lf 16040911055) (lf 16040911055))) (node (node (lf 13624500363) (lf 810737553593761820) (lf 7748524331441874059332) (lf 13624500363)) (node (lf 11745452199) (lf 918839887569354780) (lf 11745452199) (lf 11745452199)) (node (lf 1089990970752647314) (lf 1004410480183771174) (lf 1089990970752647314) (lf 1089990970752647314)) (node (lf 2072701) (lf 747678907372978196) (lf 2072701) (lf 2072701))) (node (node (lf 14161191059) (lf 927843788759089210) (lf 14161191059) (lf 14161191059)) (node (lf 101167217918100) (lf 1135039055815114792) (lf 101167217918100) (lf 101167217918100)) (node (lf 1810525) (lf 972888583004946506) (lf 1810525) (lf 1810525)) (node (lf 3211529) (lf 1062940778772611108) (lf 3211529) (lf 3211529))) (node (node (lf 12550627467) (lf 6715425569931664982032) (lf 12550627467) (lf 12550627467)) (node (lf 33539064504349) (lf 1135009369000837178) (lf 33539064504349) (lf 33539064504349)) (node (lf 6912794663) (lf 6567788562548890320904) (lf 6912794663) (lf 6912794663)) (node (lf 3350935) (lf 7231925408891845099558) (lf 3350935) (lf 3350935)))) (node (node (node (lf 882786900221427845) (lf 102265520676922) (lf 7453367412465659838520) (lf 882786900221427845)) (node (lf 88255274414891845003001860) (lf 981890277923356696) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 8634058124478159274122) (lf 105013292859412) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 7852679219) (lf 76973598867468) (lf 7852679219) (lf 7852679219))) (node (node (lf 112710479126669) (lf 98966985670696) (lf 8707836088069808390212) (lf 112710479126669)) (node (lf 1466419) (lf 8855401011470265925660) (lf 1466419) (lf 1466419)) (node (lf 5973254165) (lf 122606955954218) (lf 5973254165) (lf 5973254165)) (node (lf 141304224653533) (lf 7231952420594004721684) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 83417800140907063963435012) (lf 1080971125838446656) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 135802102669491) (lf 927853685101936686) (lf 135802102669491) (lf 135802102669491)) (node (lf 121510666272924) (lf 122609640308818) (lf 121510666272924) (lf 121510666272924)) (node (lf 3293461) (lf 891813885987192868) (lf 3293461) (lf 3293461))) (node (node (lf 85837127663781805736230924) (lf 8043645186436697161744) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 1564859) (lf 9298086860234290741312) (lf 1564859) (lf 1564859)) (node (lf 7315742763) (lf 801715505831755784) (lf 7315742763) (lf 7315742763)) (node (lf 3457353) (lf 972868784883204134) (lf 3457353) (lf 3457353)))) (node (node (node (lf 22541129293831) (lf 864770297789153296) (lf 1062950674377605176) (lf 22541129293831)) (node (lf 8486322024707295297670) (lf 1135024762163740696) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 1062970472097415308) (lf 972882532805312532) (lf 1062970472097415308) (lf 1062970472097415308)) (node (lf 2023667) (lf 8117396131735627300876) (lf 2023667) (lf 2023667))) (node (node (lf 9731956871) (lf 819750800632234030) (lf 111058459689034) (lf 9731956871)) (node (lf 8929061901273753084066) (lf 1080962874132037672) (lf 8929061901273753084066) (lf 8929061901273753084066)) (node (lf 9076798002144061472918) (lf 107764957872188) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 2105583) (lf 1062930883168141332) (lf 2105583) (lf 2105583))) (node (node (lf 12282159251) (lf 1135024764781297750) (lf 12282159251) (lf 12282159251)) (node (lf 31339772715033) (lf 9298023803242437673012) (lf 31339772715033) (lf 31339772715033)) (node (lf 876647) (lf 630578719991365640) (lf 876647) (lf 876647)) (node (lf 3522847) (lf 107757508788260) (lf 3522847) (lf 3522847))) (node (node (lf 270351) (lf 9298086833846011674640) (lf 270351) (lf 270351)) (node (lf 680003) (lf 1080977173957705806) (lf 680003) (lf 680003)) (node (lf 68727060930661) (lf 945830694041911304) (lf 68727060930661) (lf 68727060930661)) (node (lf 3391835) (lf 945847188998209574) (lf 3391835) (lf 3391835))))) (node (node (node (node (lf 1597573) (lf 3309933) (lf 8117540263416377835562) (lf 1597573)) (node (lf 1318945) (lf 131948911853592) (lf 1318945) (lf 1318945)) (node (lf 1035945575395639430) (lf 122604673957896) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 7584211047) (lf 909801899304763400) (lf 7584211047) (lf 7584211047))) (node (node (lf 5033271307) (lf 13690495000) (lf 118753162035260) (lf 5033271307)) (node (lf 1400973) (lf 918833290499489820) (lf 1400973) (lf 1400973)) (node (lf 62127843385361) (lf 118760074313764) (lf 62127843385361) (lf 62127843385361)) (node (lf 8255332411) (lf 828743699055018004) (lf 8255332411) (lf 8255332411))) (node (node (lf 10805715081) (lf 864791194952532022) (lf 10805715081) (lf 10805715081)) (node (lf 64325255864341) (lf 13690798120) (lf 64325255864341) (lf 64325255864341)) (node (lf 138003542139091) (lf 1004423676336767044) (lf 138003542139091) (lf 138003542139091)) (node (lf 17249050817) (lf 972858891157831700) (lf 17249050817) (lf 17249050817))) (node (node (lf 1946378251) (lf 702640711539064848) (lf 1946378251) (lf 1946378251)) (node (lf 102816351084699) (lf 9298023804341949300790) (lf 102816351084699) (lf 102816351084699)) (node (lf 1876069) (lf 801715503818375176) (lf 1876069) (lf 1876069)) (node (lf 3162419) (lf 120954064437284) (lf 3162419) (lf 3162419)))) (node (node (node (lf 1409392645) (lf 3416479) (lf 97864320155698) (lf 1409392645)) (node (lf 303139) (lf 112162400288792) (lf 303139) (lf 303139)) (node (lf 12175328513094792527882) (lf 1004410478438940684) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 1974385) (lf 6789068428839538032652) (lf 1974385) (lf 1974385))) (node (node (lf 9887580933094851559428) (lf 878307490923020316) (lf 909834882237677636) (lf 9887580933094851559428)) (node (lf 16040452263) (lf 9298023790048298139676) (lf 16040452263) (lf 16040452263)) (node (lf 7852466259) (lf 945860936248999974) (lf 7852466259) (lf 7852466259)) (node (lf 70926889558125) (lf 747678909788897300) (lf 70926889558125) (lf 70926889558125))) (node (node (lf 14161240211) (lf 105564055601216) (lf 14161240211) (lf 14161240211)) (node (lf 31339772796967) (lf 810743595270570030) (lf 31339772796967) (lf 31339772796967)) (node (lf 8389369947) (lf 122609103437898) (lf 8389369947) (lf 8389369947)) (node (lf 3178765) (lf 972870983906312228) (lf 3178765) (lf 3178765))) (node (node (lf 1286173) (lf 918833289694183440) (lf 1286173) (lf 1286173)) (node (lf 68723839311925) (lf 9298239979323086733370) (lf 68723839311925) (lf 68723839311925)) (node (lf 1892519) (lf 7305658325498614562824) (lf 1892519) (lf 1892519)) (node (lf 3473729) (lf 8707664934791293583398) (lf 3473729) (lf 3473729)))) (node (node (node (lf 4765048839) (lf 107212047581200) (lf 8117450199120411656248) (lf 4765048839)) (node (lf 25841275035655) (lf 113254932742168) (lf 25841275035655) (lf 25841275035655)) (node (lf 130306960629963) (lf 1004396185324437524) (lf 130306960629963) (lf 130306960629963)) (node (lf 16577880275) (lf 747674507984289804) (lf 16577880275) (lf 16577880275))) (node (node (lf 13758472325) (lf 105564055535656) (lf 909835981749305414) (lf 13758472325)) (node (lf 63225878470707) (lf 864786790262095912) (lf 63225878470707) (lf 63225878470707)) (node (lf 7852498965) (lf 972882534818578482) (lf 7852498965) (lf 7852498965)) (node (lf 1153060609606910172) (lf 7748461254658811691028) (lf 1153060609606910172) (lf 1153060609606910172))) (node (node (lf 85771907383428) (lf 113260637044808) (lf 85771907383428) (lf 85771907383428)) (node (lf 135801968418983) (lf 819754093060210740) (lf 135801968418983) (lf 135801968418983)) (node (lf 138553297830044) (lf 118760074543192) (lf 138553297830044) (lf 138553297830044)) (node (lf 3277083) (lf 1062950674377408548) (lf 3277083) (lf 3277083))) (node (node (lf 88521223348365) (lf 927820693310603280) (lf 88521223348365) (lf 88521223348365)) (node (lf 70922862567481) (lf 9298239982621621616704) (lf 70922862567481) (lf 70922862567481)) (node (lf 16040960235) (lf 7305739390291907379208) (lf 16040960235) (lf 16040960235)) (node (lf 3244363) (lf 882796791798988838) (lf 3244363) (lf 3244363)))) (node (node (node (lf 40133852274697) (lf 981874338628845584) (lf 8117540271112959230008) (lf 40133852274697)) (node (lf 31338833158153) (lf 837755296490520604) (lf 31338833158153) (lf 31338833158153)) (node (lf 12322920481182758518798) (lf 122605479559188) (lf 12322920481182758518798) (lf 12322920481182758518798)) (node (lf 16577880279) (lf 7748515293456293724172) (lf 16577880279) (lf 16577880279))) (node (node (lf 11745222791) (lf 95662344003630) (lf 115456506216528) (lf 11745222791)) (node (lf 1482805) (lf 100060390408232) (lf 1482805) (lf 1482805)) (node (lf 5973401673) (lf 118760074313788) (lf 5973401673) (lf 5973401673)) (node (lf 2056431) (lf 7969876226739257507860) (lf 2056431) (lf 2056431))) (node (node (lf 14429905047) (lf 1135039058432458864) (lf 14429905047) (lf 14429905047)) (node (lf 35737953443865) (lf 1080962874132201524) (lf 35737953443865) (lf 35737953443865)) (node (lf 106994141370981130044981282) (lf 666607514057605128) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3260709) (lf 107759924707364) (lf 3260709) (lf 3260709))) (node (node (lf 516119) (lf 837755296490422296) (lf 516119) (lf 516119)) (node (lf 1728707) (lf 9298122896727891165262) (lf 1728707) (lf 1728707)) (node (lf 1639378441399517284) (lf 74774575808520) (lf 1639378441399517284) (lf 1639378441399517284)) (node (lf 3539291) (lf 801734196187250730) (lf 3539291) (lf 3539291))))) (node (node (node (node (lf 1597575) (lf 3408241) (lf 828760195756130354) (lf 1597575)) (node (lf 270365) (lf 112161863352344) (lf 270365) (lf 270365)) (node (lf 40136939708425) (lf 1004423672310235144) (lf 40136939708425) (lf 40136939708425)) (node (lf 7449927727) (lf 1062924286098538504) (lf 7449927727) (lf 7449927727))) (node (node (lf 9597722763) (lf 117658683621400) (lf 972892974139195452) (lf 9597722763)) (node (lf 15839084684) (lf 6863008536317934354460) (lf 15839084684) (lf 15839084684)) (node (lf 6107619411) (lf 129755190755364) (lf 6107619411) (lf 6107619411)) (node (lf 16980599003) (lf 81369229459476) (lf 16980599003) (lf 16980599003))) (node (node (lf 3422740499) (lf 981884785264377910) (lf 3422740499) (lf 3422740499)) (node (lf 64324987297813) (lf 138546787188776) (lf 64324987297813) (lf 64324987297813)) (node (lf 120410684874907) (lf 122608700784708) (lf 120410684874907) (lf 120410684874907)) (node (lf 3187075) (lf 801731996492808228) (lf 3187075) (lf 3187075))) (node (node (lf 6107389979) (lf 837748699420753936) (lf 6107389979) (lf 6107389979)) (node (lf 855786745484361882) (lf 927853685638807606) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 7852564549) (lf 891787497707962376) (lf 7852564549) (lf 7852564549)) (node (lf 3424567) (lf 7231889380094826070054) (lf 3424567) (lf 3424567)))) (node (node (node (lf 4630683653) (lf 3383707) (lf 1062947376379822130) (lf 4630683653)) (node (lf 1368227) (lf 102259413696536) (lf 1368227) (lf 1368227)) (node (lf 113813212455051) (lf 945860934504169484) (lf 113813212455051) (lf 113813212455051)) (node (lf 1657395039200723024) (lf 7748299120674179547148) (lf 1657395039200723024) (lf 1657395039200723024))) (node (node (lf 1206980094371930116) (lf 927831143905607708) (lf 990899676335702084) (lf 1206980094371930116)) (node (lf 1433745) (lf 981870486714122268) (lf 1433745) (lf 1433745)) (node (lf 6241804309) (lf 105014501474342) (lf 6241804309) (lf 6241804309)) (node (lf 68727329366077) (lf 765693308298412052) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 1677893651) (lf 927847087293972544) (lf 1677893651) (lf 1677893651)) (node (lf 30239992635415) (lf 9297969756748374245422) (lf 30239992635415) (lf 30239992635415)) (node (lf 761885) (lf 122610311200848) (lf 761885) (lf 761885)) (node (lf 3293453) (lf 882803388063301668) (lf 3293453) (lf 3293453))) (node (node (lf 51129237020685) (lf 9297969740255699828752) (lf 51129237020685) (lf 51129237020685)) (node (lf 11658900736126696767540) (lf 1080969471201968192) (lf 11658900736126696767540) (lf 11658900736126696767540)) (node (lf 16577781927) (lf 747672312719130632) (lf 16577781927) (lf 16577781927)) (node (lf 3178821) (lf 828753596270444582) (lf 3178821) (lf 3178821)))) (node (node (node (lf 13355786375) (lf 89619861667856) (lf 7969885253729721565240) (lf 13355786375)) (node (lf 88859811084653856798556166) (lf 138546787188760) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 121509793800333) (lf 105013293056020) (lf 121509793800333) (lf 121509793800333)) (node (lf 16309182643) (lf 8117315066942334484492) (lf 16309182643) (lf 16309182643))) (node (node (lf 1140973579) (lf 13691543592) (lf 1062958370958999622) (lf 1140973579)) (node (lf 92487031319405306755432466) (lf 981880382318559272) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 12618104419557713690646) (lf 122607895019576) (lf 12618104419557713690646) (lf 12618104419557713690646)) (node (lf 1056887) (lf 828743703081713684) (lf 1056887) (lf 1056887))) (node (node (lf 98966516703364) (lf 131954482479176) (lf 98966516703364) (lf 98966516703364)) (node (lf 9076653869361651826838) (lf 7084387492795500675124) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 6241853521) (lf 122610311397468) (lf 6241853521) (lf 6241853521)) (node (lf 3473693) (lf 111055640952868) (lf 3473693) (lf 3473693))) (node (node (lf 720662262378037388) (lf 1134986279256653840) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 11806492703664705601568) (lf 138552156323912) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 16040943819) (lf 7969822176946659196936) (lf 16040943819) (lf 16040943819)) (node (lf 3457359) (lf 8707745999584586399782) (lf 3457359) (lf 3457359)))) (node (node (node (lf 79791760533807327459983364) (lf 89620666875928) (lf 990893080876646456) (lf 79791760533807327459983364)) (node (lf 58827831894059) (lf 1080949679992406044) (lf 58827831894059) (lf 58827831894059)) (node (lf 999912930287337614) (lf 122607492284452) (lf 999912930287337614) (lf 999912930287337614)) (node (lf 16577650871) (lf 909804095912099852) (lf 16577650871) (lf 16577650871))) (node (node (lf 1187857) (lf 1080959579020197934) (lf 1062970465587003472) (lf 1187857)) (node (lf 64325255864371) (lf 864793387331960872) (lf 64325255864371) (lf 64325255864371)) (node (lf 729161) (lf 12818743356) (lf 729161) (lf 729161)) (node (lf 2023615) (lf 8117459186528457113620) (lf 2023615) (lf 2023615))) (node (node (lf 48929945329673) (lf 837748699420622864) (lf 48929945329673) (lf 48929945329673)) (node (lf 12416639157) (lf 1080976072835465268) (lf 12416639157) (lf 12416639157)) (node (lf 1876163) (lf 666607515668217864) (lf 1876163) (lf 1876163)) (node (lf 3211559) (lf 111056043720740) (lf 3211559) (lf 3211559))) (node (node (lf 1319055) (lf 963856087935844376) (lf 1319055) (lf 1319055)) (node (lf 112163408068740) (lf 860264503768612872) (lf 112163408068740) (lf 112163408068740)) (node (lf 15906726093) (lf 7748515291257270468616) (lf 15906726093) (lf 15906726093)) (node (lf 3440993) (lf 7969822195638356869162) (lf 3440993) (lf 3440993)))))))
set_option maxRecDepth 524288 in
private def p30866 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x161c00f91969fb31c442b24eb38e22140429f8145243a46749154af795ee12dc26884cd1de92bde57b84c509823bda57bcf0f09b2431251aceb3146a283c1b68af6946b0ddc51a4eb3948e2e441b78b08895b0fdc2564ead9d5a3f6c26c8eb29d5b13442668eac9d6348bc75884d91fb148be26284c11d5948b629f920aa45708741d5922983320722913c4c5218d489640381c90ec71ef43b1520b8456482a911c19f0d32488624f850ea43f1a841d04401808e1002312c6250c46165290ec21f0a7e159290dc0cd03cd486690c921b0382070c6b2521b9b1a06f46b952199afe35ac0df8df2a42f011404252159df6434425c90caa4273c6486984c3221512b632f84aca423069406281dea41f1c5430286d2a41b3adc7f784c31fc112b609c84aca4171c442b2918107bd48261fa85e70b29455e025915687470f3c1d1440388a2100a903c12f095d481600b801f0109480e00d8084a403017413651ff8b7e16ec38242dd847a0b728fec3f7025e12b28fdc6a107450f9e38b83e6a3f30fdc2564a35946a0dac52347338ff21cca8fbc8e1113a0ddc4a051f5808a022a8f9c35f02e6022a8f8c23f0b6e09a28a1c0e30792186c386849923161e3631f91430f1947be07182ac874b0f3c1d251ed879e1a841d251eb834e07928f4d1e123c9479e11d8095050118b6318862d0b29479611d8095050d478e2e7823b012a46ec14391e1a26e1cda89ec3ed0baa44f48efc23b013a0a1a3e2c7f90f891d3e3fc874ea3bb19243228704a3b7389471784c11c0547668ec84d7097e389a8ecce25098a38ba8ebc5830b0a1ab2893c5c1224d47560a681c8a3a716942db919a84cb1bec37b86f504ca0d8410682baa3a31c5c36b51cf89321c348e6c61b239720048e4c823104218fa8e3c61b0796038c15551c5906a20dc40f51c38e160f728e0c70d0932159a36dc0d9019a031436d8061005546fe1f4859b07f546f62cc803322dd46ee04a91769027166435f85f68f0b16744088813105e20ac3c287750f9645ba8dcd1370ee146de8cd87130e0946d634186870e0946ce04e82848f2f20bc3cb51b181e204627decfbd04ee09d47924fbd9f7a09cc7a64f759eea16842ce90d49eeb3dd42cc8f76a35f46bc860859f220546be2cc859b218546b609c84b086930f241a451ab8b2e1f028bec3c522f946a601a83fa84d708fc03482b704d5469e1a59126a34b029422451a38f62468641f878ca33f08041088118a33b1ff43adc8370eb5466e34e869b0b2946662ef8634a32f08fc1355127847e449a8cac2731f15464e1e683e6a3231a7c2a486d6a31f066c288518d8c3618fa8c5c61b04aa0ab2240c55d01f612028c4c0a50899461e2a486d8a30b08ac8be91838ace46063dc8803900a200a8bfc3c906d645f611583e0a2f71a640cf8392a2f315641e786ab0e0907a632f813905e1079e0f381fb03d145d62bb91750bed45961bb836f1725102e2d78057081541ce139872f849a0204392c7730b2f20c439742518b2e169c7aa9055046e0104392916504a11c9682287750e4a204c2d3905520f6169483c85970d7e17dc83985cd20cd45967aa916520f5457e8b38774a0e7136426984c11db241dc839812f22bd45de01781030171457e2bf857d0982457a8bac811105e2022125c237049545ce11b803904a145c62e685f2a2df08dc8b6c31b04a145ae2e785f2a2d31afc2fa51679056204a8b2c31b2089458e33f817706b9458611b8250a2bf41cc28a84ae8fa71f4c41787bea2bb00640088088a2b71f4c4178770a2b307740ab515788be100a8aac65d0d560bca8a9c5a1063e09420afc67f02ee13b20acc7d3105e1cda047c15f00260562046c08f001e02328a8c6810d0a1c12225c3f5089517e62db835100ca09b22fac5f90ad617d28a7d14b02a945362e685f68897179c057844aa29704ac0948214890318cc24051198aba18cc24243ff87e20ffa36dc1d103ae031410a812922311b6636c86eb0db5446611f80db005607440eb9118a293157424051478be6451631b85c6a28720fc40e513f905e1f4a3e4c3f108051c7e38f87c88f3704b40ad4005800a000c182879aa26f20bc3c25135804205723ecc7210fa91f2e00280010b9e0a12395c45d08050406071810101ca00cc89b87cb22860fc489b8033000e001400085a7053a3e2c2e782850f161cac3ec911322691f2e080913e8f370e2432782de8e4f1c9c3cd47218e421f2a8a1c2971e6945061f88400a27f00d40198f6ea27b10dc898d1310f1544ee2fb91398fa620bc408477f90621dfa89bc033005e392a89ac4371efd44ce096815ca2631cac3ec477d905e1df23ccc7990f0f20ac3c3512f90021d1e4118746a25b05c40ba802aa25705cc0b7802aa253038c085512780d209b21efc3c507bd449605382b10529448e193812d05e144860fe820503c9447e0d281a9089944760ff820703c9093611b824ca033447488f901885f3407489082f9061a3d0a890d02305f63d8288fd11f1ed60bec815511da23a0c4417c830d1e91447e17f83151e79406680c911da23a0c1418d8f3aa23b3d64180901ea0333d2c80c83092095446e24c89d4a03b40747a98301208544660328214a227012c88951178092057288ad115222e00bc0198e32a22f44546bb80391ac944560188037007a359a889c4550805) (ReplayFast.packedGroup 6 0x4b963f787fca5c70884970c07502154b7e1ef81cb25bb1d843dc52db81ca0422955c19925554b660d181a500554aae1d992aaa5af058c0c747d1835207923a5c74b0fa14b5628784b70d894b4e10a835505751d963a38764a5a301e490a52cf834e47b2966c569259748dc0c852c98bee4b1e3a08818a58b183c36c52c3852a0a7a960d1cd23814afe33b8704a57b188423a46598cb21c1295dc62105554ae63dc88030ad14ade01d80bca56b179414a52b38ee245828a9c0e30c36454a958c1990756072a937c3b924dd4abe0718108a55b15043848566a51f0ee494752ab8d2a0e52954c70b254f0f7c364881b0f65137e3f584dea54b01dc08551838456460a951d2470c794a8611480770a0a4a7e2b49237031d474e38691d323814a7602583fea4fb1c3c93e529b8ef61f1a94cc0770a0a043494bd12f0ad14a568d087428eab1d540c75293a2560d7a948c0eb08ed4a3e10e8541250d4a36355852ca51706540e452898196030c01552878932460a942c43508d54a0e071927ea503012406d527f87be4944084527da4aa209c31e47678eb61d9a93dc763107549e60cf8510a4ef16dc93ac05d232d49ce2db9196a4e316a41fe526f8e160f7a936c5b508f949ae03c810aa4d3170420b5267840e0462932c19b0a76498e3498510a4c310ec295525f8b3a49768b9925ba2be17da926c21f2499496621d8480a4af06cc355852a8c8305140e4463b8c821b8431d5255843a494e38783dea4a31d243dc524f8e220f7a926d1c1233b46740e551838e22460c1ef524b8e8e042a924c70d0c32491c31f48278f76209a923d2410ad11d563aa87b8a48b45fc044524383361a4c9105241900620923edc7db0e8548fe162808ca467188415652018b6e480290ac10b23e744f431f51ef8d26143a8e9c6c92387206c3fe51b3a38246a6897810aa31f033c0f0518588de11a421d8550a2ff016402d82148ed300343b4516f83f220228a9c1090c7a44f63a58826a253189c24150738d26463a7f8c0e50215211e38485410ac9211609c865f05e5210e007801b02b91b6e02486da908308fc7f8483f87a247ca41ec03320e520de57b9214878b0f148c24835879e48ca418c09d2279100e1fa8402905f0f2c8f7482d847e474a415c3c5238520a61f491a8904717548d94805807a454a3fcc5a122dd1fd6388917e85b308f416c4249846e09221f0c3c507c10aae1e582aa850708ec141428784760a1a142c23b05091ef6113912884c308e4130425f8472097a156c3cb05590aa61e582a8886f0fb421b434787920d1a1a2c3c90689093e11b824e850308ec14042df847a0b7a16dc23d05b50f761e283dc87b70f141ed43d9878a0f621fdc3e907f510261f58408881b0fac20644a787de129a3abc7bd0ead1eee3de87ba8f2b1ef43ca474b8f7a1d2a0fcc80503f11d8640287608fc320143f047af900a1fd23a4c8050e911d5640287548ef71ebc3bd47418f5e1d0239ac7af0e6900363fc800c8e7f1fe439f4821904620823efc8230fbd1f3e41187ce8f23208c3c84127905a049a3cec82d0f391fae41687ea8f9b20b43e6481b906e20d23f7c8370fdd1e9e41b87a68edf20fc3b74729907e1ca23f6c83f0fd91f6e41f87da8f4b20fc3d241a190360682407c81b10511eb640d87ac8f47206c3d147d790561f5a3d5c82b0f551cee415873a8fcb20c43f2476d905e1db238ec82f0e391f9e41787e68dd3210c374480d908e1ba2405c8410dd1202642286e88edf20f43744577901615da3b6c8090aed1dae40785768ed320342bb41f98eda07e23b2c76b03f11d5e3b781f88e9b1da40fc47298eca07e20d0c7570341049e3a68126801b1ca400647238e46003238ec71d001945b611b859922d90f1e02687c887270f1c1c94395878e0e5221cc3ed08711cae1f8872a9fb308ac7ec521f879e487a200c3f108010f9e1e683e6a40308fc900515787e2455a904c241241147ee1e791faa40f0fdc90351a78b82469a8e0c229238148f6388917ca3bf17548ef51a587ea46928d6c65f235946261fa9188a2e716748b95155848645528bdc3c722f5102e1f5840aa477169c8a042bb87a60aea242c55d0909444e1fa91128a4b156429243fd87e20ff2227c3f5089d11261fa8448888f0fd422351238486448a23fc55d08fd11f62ae847c89071574241435b87a20d6a1afc3d106bd0d861e8836089530fdc25443a7879e0e9a1d0c3cf07410e7e1e7839e84db08fc1364269847e09a2137c23f04dd4496120912485db090c17642f184860bc2258c3f7096112ae1fb84aa84cf08fc133441787e6105a278c55b09e113be2ad84ee89db156c276435987a20d621aec3d106b90bd612182f485df090c17742f384860bca14ac241052910561f9841488230fcc208441387e6104a226c3f5089912be1fb84ae89d3156c27444eb8ab613aa296c5590a5914a62ac85288a4f1564293452b8ab214aa88fc3f5223d10661f9841882bf156c0af41e9848607a28b1c3d122c517e611f85f8a473062c91bc7ff0ea320b43a852359e9a13647ac4ff18b6e09b2135c5c104d51d9e3b381f89d5b3ab475b8ff1099e3f823c1c82d0f051e7e416879ea4670a241cf520d834e077a758ceb124191e068d087808e5716a4395441980d2170420c523184861a8434d82f481e703dc079802aa45f)) (q (ReplayFast.packedGroup 6 0xf3c1e883cd16a62d541d58a8e971f2a845c983ab171d4f861b1832a9abb459c4094c6b8efa097a616cc2d1aba31ac26c93a1098635329efc0130042036a9eec3b915fd31ae9d08c6b098231d26aecc2d18c24e8468784c51a39345614b8cc2985b4e840968c2d186a343c0248d1d097a456468a4d49875a199261fc2c90b8d30b69d08c2d187e130462540a3879e0f4c0514c2da74204b40248c2d0092130426991591a9130b66a684bb22b2357222dc45b18594f6e02193d98226021a2eec3cf07a6177405153d787a60f341664ca5994a4e329eac24b27a7457c2f953d181a20b329e7c097086d1e3604a87710ef21dd489b873f22ce0a1405c91770be617dc30d87070f1a20ba9e6c38927251f663ec8436a797003c8a053c987a60f348cf82cca78f107c2148d22a78b162c14a53c38236047463e93a119254f0604a8097198632cc68253bf86660cac9ddc3cf07a24dd609682f4a6cf4dd45714cbf808232fa97fc30119dd44ee007801b02b532fe1278cbd8ef21f141fd426f85de0bb42c2801b04dd028e05182949973025405c4cb7a6ce0fea659c3cf07a632c62f380af0529301e6298c06995b003c3e44cab8baa10da653c2f70709329669e81bf18d131e6392824c98a70f441e991f0985b176c8c44c07997e314c97f8cad180e01343e492ff0b4e32b2603d2ff195a31e46538039185a118465e859d194a32ac89d92ff195a31e46538039185a118465e8ca5041232c437d84550a5632cc0198c07000232e465f8c530872142c65b92070afa1002653d2ff195a329c65e846125fe32b42d483d3079a191c1668401233d329e97f8cad18f2329c17b93bb185a11546598cab0b3a45848af914c995732c46558cb8a777329463c859d196232e465382f722e61dd48b385f719571b0c6554cb58032036a658ccbf18a631e465382f7196a4eec6588caca77b017c04553bb997e314c9db8cb5197e314c63c8ca705ee4bfc656804d0e56114422f8cbd196630b42ce8ca5007245cc04b93b98ee21de43ba913f0e7e459c21b80b9092217ca97fccb5197e314c63c8ca705ee32c62d1804122c21de43e283fb083610a465892ff180d4ede2d383c6a76b025c9d4c7790e7e02f29d2c515231132fe65f84d71972136465693a90ef21cfc9d253b389c24ec602f8416a75f02742ea8438a75b025c8bb53ab812e02f29d4cc79046e201465f53a7879e0f4c2ee872b00220a529d2c5a7274a455c2288c2d196a32cc9bb809722ee301a9d2c4d9195a4e8e2d383fca7430f3c1e8939f8272197c17a539d8bb618429cdc04d24754e2e3bb880f0cc932962e7938b19494e668b385f0a72f4e44124539588c21f229c9c00100060a1c3cc82dea7231de439f80b8a71f0eac5b2538d812a02f29c5c3cf07a617242e68295015e32ca9c4c389270f173c8f253858e761dd29c1c1dd222d4e060ef81bd26ff2a4c54883ad15394df62d4845d07f94dee27091fca6f313849b8c5b5082d32a6097815a994f0f3c1e88ca9194e07a49888cb718a6131465f4ca998f20f441e69371195232ac1e883cd16aa0f3c5a986fb0de60e241d683ab194a2d7454782990dae152c5ac4ca987a20f341c28ca8a6df1dec8b04ca9a6de0f349ba8ca8a6ef169c2005375a6ea0dac1b78a24a6eb281c1b68ae6a6e70f441e68384a6e30bec9b8536fa6de329c1e883cd197e0bfc9b8c38519514dbe1e783d12622314c65f831f18f14db602e8266a6d7186c31e5369a6d22d9c1d68b60a6d30ec41db8ba4a4ff1c3c5f2c22724fd27764ee8499091a275a4eec9dd091e2f929b3d29b049927a624a848713d1196632e8658a6cb1a543645363807a09229b0c61b092e18fa9afc07515fd4af607592bca62708a407293130ad14d76067822d03c94d6e01982770b420c549acc0830e4a093a9abc1b30d5614a2966c22500ee1254966535581da03bc0155251a4a20f829a9c19926a31a541c9534f8e1214cc2b3534d8e224d2a96dc229091e4b6a9a5c229092a15a29a4c54103954d1e895802b05c60d729a2c493090e2b329a1c48d1581467610f819b0a6a46742b2534182ee13c294fc225253d4cfe112818e8347068c0ef4137826e04cc10a533d94d215044fe52cb8e1a4b2a99dc223076e1c2c1b983dca6730f3c0d38214a66f069c1d252d780ee4b5a99ac53d0a02482a999c63301f6120a998c2f726224062997c04d02b54cb61ca932b8f4e1eca994d1a30555493e115924ea64f1a6493c5325834e47ea960c707093214f4960532389321c3429f92c0a64344bc084531f85120e923b2c765021105ee114810b0e861d1c394880102f615a23a6c74d0ea2061a98ad315035a0bb298ec077031d4c560f4931505dd4c6e0f88186a633050c10c81c8a62f1a4c36453158cba14a28aac6f522aa0d72989c4750fbf1f7c4005311825a0bb2987c17709dd1f761fb83f50a4d137e26f87dca61b1d5c3f1530b85e60d72984d27b03954c1e103852aa60b02e4981c7410f8d4a2e006878a8283050494553018a023f6297fc05f23e94bf6022815aa5f71aa414883a4a5f301148bf802aa5ef429477584d921114bd60229244a387470c2b252f39be63f441398f66a5e310ec23352ef808e0ffa976c7510f6a0f82930c69f24c14bae7e982731ed14b2e10f8501028a4b2c90e52e9a296056a973c145038d) (ReplayFast.packedGroup 6 0xbd236dc23f0db531e60198c78a7ab16749ea46b58caa1ad2613c303184d4a661109298a67f141499f54578a62515aa41c09528714f9601793e4a59b14149665313891e4c4a9a4c21f26914b5e11092d6a507089c94152a1892a4a82a34c5b128d14c861149320a8a714d4a29548180720932a3fc59b22994abe11392aea50f08a494352438a72490a8c5c3cb231551ee2d1947a8ed701043b5535387664d4a937c21d24dd4ab610f92aca4c31514930547d8e220f6a894c0f1225151ee02083faa8f351e4a3d89350756231aa3dc3ad077222caa3cc92712a20ecc45a54779e623a4c26c8f24a8eb02542e78284a8e7145422653018a624c0221fc43f01ea11fa987c67f261d4f9e2d885b30e09474e2db93e693db15048e949eb85124a9a4edc9eb13b6123c5f149dd93da2772294c1a90a5127ae24a848713d551c618983171b554cfe03d836f267d51be0338412a8db51b42148423216151b6706841b1c0151ae2ef844ea8d3175c2d2859493db1254249848713d9519e031821493c3125424389e093cb125424989e4a8cb13fc2808982a8c713fc2808a5e8f1b173c3c64ec79d8e0c241838f009d8f3b1c18f903298f309cc63c807ca8c3196417948a18aba03c410a489f913e22842ca462b8c561652990c0e309324c848e043c58e220f12a2fc22d019e46c2a2ec22f2325516e30c93fca8b313442678d1ea8a7066ca29545789ea488c9728562a8ab087c0e45453843e072a958c21d256131066208c36a8a3201ca27c7bb2479333e69b940d199d513632782dca8970c7c1858c7ea88b14cc534482380865112402c237100a46e44115449855e0e92223c453088d511e27a8a14a88b01749ec544386960bc400d8cfea8830c9c3cd543f98f2020aa1ec327025a01240ad535980a64d62a1dc04b228150e60e180bc907b014c41e54378f8e1d0465c543581660a7aa19c473283150c698180bca85f1e5c16d5409836e5022668c31b19a150b6115871107c246047ec530d8ab6141a23ad30d08e950ae24780e504524a5c0855429a7ee3442a13c045284b01740455423825a0bca668c30919a1508665d84191a51507e920863ca83b115c9f94cbd997a4582a0dc4592349506602b85af08114e5602585a92729505e39187d722b1505691c8564a827156c2ae9342a82311742d483c6a81f162c258540d8ab21574a05c0af0bce113aa04c6af0aa1111e2ac855d0892111c008857b0f91501e2468a66a80b156c2ac91ac8de31be437886d4a57703ac95d4be1843e27a68e5856693b315742ad89e913b2123c5f053298e2245f407586212651500e39d8730a8031c3c30c822709224ffe8e483e0a7fb1c3424c91cb23814fee05c93f98e761c8a8e4d1c90f6d4fde2ad855927ed31062608c40a7ef04bc25551ad87ee46b29fac31f049d4fce2ac855d268b176c223534380be104a365c7090d954a9e35581b3074949a61dc83b31479499e3858693254d47660349268a28f4d149a18aba9c6307ec933425f80ae097a405c5b719fd1e9e40587a7072535ee6bd8309061635da6bdcd7b063e365a6c7c047005a12749d18d8f228e36ac25c91d91c5a11742288e211c62385c2ce93b922e60c4c3448de4a773025c2e693b8a7e316d420a5147898a363e9d185a7008e013400783ef1aee364411b85a10c9a4fc422e84511b0e363c6c285cd27e6451c8ac847108e610546c15147a27e20448a353f38b9a16ac2da85771b061f5c2399158a7e301340238d91097a36329f7c69f0a494fb633984e8a7d708dc40253e98bce11329f3c2af232d4f9608180bea7c7025c05c412387de048c049871ca7bb15340d48556a72706a429653418ce6141a8acc09722b14b7e0db8554a2b3173421b4d15852a3cd267fc34b04d9333635086d299271bd437686d298ab19fc9a047aba2c20f043d587748ed700e40198d6c8d6b049418082df0d6a45822b6cc550ada092c3b891370f2e1daa62ac2db27261c9c3bb8248984f00f41c4811b050e1e2489b87270ee20b7c2b691608eff168c020824c8ee7093c130877f0ee52cce28a92068ed70b6c16c857500160a1a35dc5a30082458235ac7970ee1068610e92de8147028c6778c5f09b233fa051c0a3186a06846134651980e08e41e783d304ba096c3b5871d0b92024414a41a189b2312a051cc7d185a028c0d08c2d19a60c0460383cf07a20f4c14b8b3319850686630803d19a60c04194829d1a3216748b087710ef21ddc3ba91370f2e1d3c8b38d150f5a0d8c08d8c0707860e242e78c9305be0b6414182870d761ad4328833f04aa0a94151809b101231540fc82190341324e08d8c0707860e242e78283050e0b7c1df83c105b217c415282a301361944329870f03720cfc8b740a38662028a62cc00b05bd06861c487ad077a088c38583e10f721ec40fc876f0242026c34981a098ab0bdc1e783cd27ba053a051c0a318b2136466d45dd8b9e17da051c3011926028c26c82971999028e2d1804118aa17740518c730b9245843ba9167102631d2649c301180e0f3c1e883d316670e24599915916a531f66168c8518fa324c1828ca099270f3c6428c2d18fa32246158c93052e31ec1c483d116a6301c1e98b3322b309545724c93a7c6313c65080490982134c6498c9b025e45629f1c13b06614e9622c93a4953f2a7c12a8a76951f))) (q (q (ReplayFast.packedGroup 6 0x3c42ad7c4d11b01389e26984bb1c4d56b611883e69f8b09dc1398fc4ab5709d479855a9896a3e42591cb2309fa284276bcecf1dbe130476b529b8d764a6ca3d55a7866655cc19555a586660d2c1984725806601fc3929160ab4716ec8cb55a18b760adc8cb559fab3e13642619074ab3f416c2629052ab3b15140da559bab3636046c484c11b21566eacd84d90986389aacdce07098a37faaccc4c31f21565e7b88e9b098a3ddaacac5b12b2716942e35591960a0eac53f558f9bbe3d541398fc0ab1b140452355838756560a888c9550926259a4f4c70d13d1443670d8f8704e63f9a794cf292219441e5dc837714a93ca679491071b413ca613a82771e5144367df8f5304e6376a883c2711b71435625a84cd1c4d432688390cf21aa12dc8645107a20e12d4266910ca20f44442609106ab17173492e55498cbe55229cbc095272d4b262e78095259202e2ac4c59b1ee93f8e02a80531fc5561e38691caab0b2f242498bb8a3931c3c8e492548fbf1f7c95e558383320682ac0c137095555fe78884c11df152860cd853528a92eeea508bbb177d528624994a0aafb11cc4ac557b8e1e0f82abcc5a3196d55de2468bd8973b1c3c31e4b9b973a12345cd55759d8e4906920863aa5734ae491e5573825a055a5ddc48d177555c611587110ad24604927556f8e1e18e2ab6c70f0c7255ae4139252aad307f41068118aacf0344234556585124cdaab1c693033614ec287527ba4f61b22ab0c2f50661547e4e189d28e031c0c38085e1052a547c0538214aabf0ec45d3555d9372121c4da555b891e2eeaaacc9d3077626caaabc05704c119062a186409387264c4ca83b3138555561d783b1156d1e863c887a0839f050c0e74993875a0ee44c9555386323c32aa8c5331565553e1158568aa9b183c8e8554b8c161652aa4c139095d551e6f2841f20b55516a4883152a87430c870841f1c4155064f089d4aa1f0b84a8783a2aa7f54fc1db83b9132154fe4cd83b5137d54f6207806a93df121c4f7553b9b4a108c7bd5539802a008c06d4cb5801e32d2a8ece1b2a3a41aaa9bcddf20d6108c82f553582a2077aa6ac6f70dfa5352a81c4932a0554ce1d78ba4a38715048e1551f8156547aa98c3ad154d54be81b83011f1954b67b0902306124272a95c12f02ad54a60b18344aa4f0eb4552552581e211fa077c0ef00d5548e02a872f80661cbaa90c22b043e08944fc50e5a19a38a420f90e496eb2de42998b74aa3f178414a546da8da386c85e841f21b554760be8f06aa3716e4208548b8af2522a5d4cbd7156a0ecc5d45519956e14d45ea54d7a9c2535aa8bc3a9076a0edc55554f9a17a43c425d90f8839f0ed4a7c92dd039d522e2bd86348143166ca45409f8142027c10a40fd801e004407e49a7890e269aa8ac0630829544e9208ec6aa230b848fd950f840a0d72a86c17729be0d82a85c02102ad54260a285430e1252b628094acaa0f14cc5be550580b605e2a81c48d14ad540629f94aca9ff090c1b054158e125052a7ec5b10b8d11de29f81450a02088403b84950ac6539c3fe81f108ed53ee00e8414a9f308741da83dca9ef08a42478568a9eb16142c586348317051411183b90a8620ac3da87b90ea21d840c554f38c061192a78c35d06b605cc8cb54d38a86534aa77c163247147560cc83af23a950561128501029214f4a0a54ed85c20e8aa75c23f04860d6aa56c2190aca1ffc3fe87510eb6062ea56818a8c5718bc31554e985d20e8aa73c53f028a158c91bd237031153960248156a9c713b42748175082953861fb83f309d1537e12183f70cbe1652a6ec2e506b9536e18e8f94a9b30c2c7a252398a0208940a292392439535e89684eea44b121c27f821f0a7e4892a65c4ef299613a2a6ac52d040a13c299fc163267d11de3ad945482db03ac0b68476a9a71b1c93dd27b0391470e8e1936488ef101c3368476a7f34fe405e5225a44a158aa68c2e122c552760bb83609af705140a48a9a89bf35eca4e447789be11daa67c49f09b9228611688a09fb315041dc8fd8a99b123411292a2a99705c425754c982c64a7aa63c20506c1531638685689d8f1c342b04e9d9d8e3a72a61c487017d52eea5d8e1ea5471c3495154938e22524a83fc6c30d7e41faa60c1b3035612baa5fc17706bd52f6020824e98d731ac3b8534b8a0a4d2a65bc041196d4e669cc87748f97204440c91370ef61f2c12654bba182107c86f425f8b5e097aa5cd0511bb6107c82e500da00e403420f8dc6a96f0ee441554b58fde1ecaa59c039295e32e2a58c039017652be9c2824c9af735ec6c883071ba1456e8ad8438839b07340f581ce83231bdc37786d2831b06440f6818ca95b07c40e4519d9706123c4de4f7d8e1a46727a0ca1716260db457d4e9d9efa3a741858f40a95721141b054a98a02285aa53c5450da15296a5294a7085a109c6ce54a79ede10ac6d054a59b4a3e1c2148f72a94701a48cb54a1890e2f32a4fc053291552766bd8daaa9233684a488f6ea937019c2728416a9331cb4040549780220064045549580ba016c1b054938a0a4a7a05fc22b017d524620f8f78a91f04b41784fd99fb24604a3e40bf8e224ae4a3e40bb817e000405d548b806a522aa46c05f27e1522e04091aba35620a2a44c22d03bd521e02f8414a90b046ca264cff8afa15e41a58cff0036) (ReplayFast.packedGroup 6 0x15740ce8c1f188e00e4a468d2925de047469f8c471a66025c239846b024e02e439b913f19560a6466541278aba03fc32389dc823b067460f8c470072011c2ae948d1a520fac11b8559086a50342238ccb1ab634fc04a859d0b9e16b48b986b10c6e45ac4088817226e1cfc14380b9017a03fc0cc89d90112276c02886990e3a144408e82d302d2129409387f08d63067460f85a70aba15642e38583292e113a2d6c0950aba1de43ba873f22ce02e48b580ff089318dc4ee44199abe13642608cd918e106766238d5f0b425504699819d281a332cb3994b2833b503466580952cde1684a108039046e2ff42ad855d04e632ec20c8d2907d659d468b96730892114cb3c80b91ab634fc39b85cf25921e348f195b3033a1db435f86b70d6245cc169861f0b5a1e9a224c5b7281a332c2ac855d27e611246ad8019232e0a84ad98d3eaceb503466580950b4200e4b3b5305a60a20a2aa0cd5f0b42311c01c80972cea09cc65d85b72a8259dc68b5541886a01b462385a72ce6084c101855d0b8e191c69f811908d65502b3ac097007209343bc873f2ce950862ad855d00a60154a105679807208dc391873b2ce959deb3888290f8e1d04b3ac0b92ce7040c69f405d88e651ec3df871f227e506465d85b700ba465c65582af199559c62ad855d083e590c6944d4b8aba34fc20d84291a52523460f4cd9a7ee352a08ec11d02363362b37c64f0c9a336666c94051a9559b62d4939cacd7115402580da996f168c2158cb698d731ac1265223abf64604abd47ef8a6e488a3f4c07703111d9607187648dbf1b7c36e849f09ba143c3f787e88c630f4c3188704acd308b406681e48363036423741ad836206b2b33d1412ccb003c9f85663a28201340f35309a6121b1ab27d64f090559861c0945cacbb06cc94684ad2cb9597e0d9965d8d560e8a41dc83b0f760f7a0e7c373039d4ec62da93b0acb7115cafb41ad835a00aab2cc67329c5595e11691b0abef57dc2ca56558ce613b2b29c0d90aa1594623e847f0dfa593e10684f0a60f11f423f86f7260d59360678466ac974ee48b9528d83664a32b24c38323251a8e35186a70b29591e3139148ac8b03c424156438b6a1042b20c62729f958fe00a802702ad542e008950aac7b16cc33b8594ac770abca515639857e528ab1bc6bd0be958d601c87f8ac671f943ea56318036055ab17c811229958b6089808cac57571c0ab5629803647e2b13c04d228131e61398033049a1de439980530106125c63c419da26e026c143819d0e39589632a82dcac47173421c5621805e0202b0fc70d0acd50be35f85990be115b61388337049215b43b88575285d5876aa0848f17b1586e1e886750e094fa605793e8ac2701a4b0956198b8a170c2ca560dac1a0c7c1848ec4ac2f267403b8a06ac2b289c03a89b4ac27170420a561180f601e44be560f8cf613ba74ec4251d39583674d830b1e7d582e32c82eeac1329ec03a89faa6c7196c32b87049d4b134c26c8ea4827b01f409e9362ac0f29544ea8075162d49ae113848b24d558160a8815301e548ce0759232a9430ee4a5056038c42095441752b98e1e08ac24992b88ce319c43378594a27b125c38787bd227a4d8296bc22706da4bb496b554b8bfa552ab00c405266557fe38d838328b9491e1139246abfb4f8c0ac9158a4a3089c03a9247a4a2042a8c6d24723194c76110931cabf71c3411484990ad157e62fa92c7017557de011844cabeb19cc27755f387720682af8d46d2bdf012c91d55eb8b06162caf555ed8af215f4a7194cb2bd712bc00d84148bb7176c22755dfa6d2577aaf4c46b08ce551e2d49140a0c7551c83155e7802a007404455e589aa3c5aaf1c0630825578611383deabbf2f041d48baeabbb576c23e54fb8b1253ea02fc08900b2017c241527f892249faaedc41700c64522a9ac1ff040e0334a44953502a64d523b9c37306da1dcaa55c177261e057ca5194aaabb317142e1919a8fc34aec95e87e10f25575e2da85c6abab17648da4be18e1a2f82ae9c3ad14ed4f769ee94890aad57462d4845d0c212c065808a7b07562c22ae7ca79162a0ecc57f4ad3875a2b4aae6c70d0e122f5a0d7c28f035d56262f59588a9bb19e4a6e52918c424a42ae5c59d290152fe33f94bea9471704a5152d1892e4b42969c3d325a557262a592c4ab2b1bdc37786430da5561eac394c48c87190caca5437a86e0fea91bc225246d571e009801b011557162d885a70b8d570e13c87838f061ed25d8cbc917620eac56455c194fa2c0c1d58b0aaa1b54340af4bef8926121c5f755bf802a0074045495d891a2572adec5b10c69521e41b8af7099e12d478945b98b52100223cc5b908f2521aaddc05d2b4532fe2d18cbeab33131473b541f86fe0bd20d7c1af07493a8675095991d4d3a8626084d91d413b1e386941f1d8d16ee2dd8268aadf55bcabd4a6d89ea29b25cacb9506de29427e7cfcf1be209cc7b255b99f76374c1398f4a973b2e74abd55b78e1a507c2b34fc3878a2c226dec07b14a12be65088b0b06da2be26d4cdbd1eae56dc6d44dbd9f8656dc1388dbc9f87378c1398fc2ab6f09dc13a8f2e8e4b05fc39251959fd6465470f55b5878a2c2aad9d1bb23c251d2ab7c8272add56c6a818a5caaef55dc5ee4b9d904e2e72655c09d195512e625c84cb22153c4626884c9096e)) (q (ReplayFast.packedGroup 6 0x1bcc36a86d30b52455c37d86f30da61b541de8c6f1aae0c7414d812102460f3c10082091886077c0de8a91098a351c9d08cd7274e0e246644651877a31bc14d83cf040208241e6938118850ef61de8c968ba703640f243bd879e0a6c1e8931119ae0c040908123009a1bec37982010412355c1de8d47025e05742e98d510daa079436080d91701174e0908123077a351c0978d570b420f3c14d83d12622335c32783010df61bcc1e994112706354c3698c430d7e2d9401c87f91a66244c5ae8b3f05aa1dc43bd84038ca233221decd57079e0a6c1e8931119ae0c040908123041e1bec37986ff07a60f3424e84ed097a3544a088d530da61afc5b28b6f170e0eac24f85d3153a2e24658939285370a6c66b93a11a8e0ef46a884bd1aad0ef667b8d570536335c9d08d470242048c1de8403277615f422d466582424e5409143bd9aae0a6c66b93a11a8e04840918c43077a354ca088403898a31ba1decd570536335c9d08d4705ee048409186bf0b321314637804d2776325c2be84032b1634ba14dcc97059e0ef414d83310ba704840919411053e17462d39156853717446a8820119ee0ef46648389079e08241e98c6f03c6070414d45d18ba200cc09d8d510de633dc1de8cc907120b3c37d83cf079a355c19586d50d820d8c5d58a450e22276a2e8cd5119ee0ef4664838905ee355c3fc86c10eee1eb429f83c0877b0ef401c82971885116e22f83c6877b0f4c1e78cb11a5e0a646a985cd07790f0e04b9438877b33dc17b859d22c21dd48b388131aad0a6e3d38a848243325c69f8cd70082168c6ab83090c9e0a6c67b87f90eee203c09086af0cc904865a08d5302420a64664412180821fe43bc84d31aa21ddc3d6873f0ee21e5c89b8d3f19ae193c1848b411aa6301c1e18095071231848f291e723be0b7c19f83410ba2174c1518d2f02420ef422b8d2925bd0a6e64b8c4319ee2d046a9829b199234fc66b80410ff20e243b8913723be34bc694845a9a7f4e846a384c11aad2d065a08d569a674e2418091370ee245ca5a0ccf7192e01042608d472742335c699864f0b3617ac1f48c0704721bec1e786f307a61afc8b686d30ee21dd43cb916728fe34bc6598cc90b9e0e24630876d04ba2d02699c30519ed34a626084d31a8e14546a84d1d8ab64afa68cc65905e9345e2be86109a1f16dc086c2b5232d041e08381ef02191d5e1e481630ead342ea038a609a0b08141d14cfb8e16066c29d81a099df039493f4ce18ace4b942884cd9875649540cc932c99a71b8c1c94ccb8d4a53a2661c71b28b932ee24c92412381327638d9660991306a42a49191053a079263cc54b0db131c612a80e30c3620bc94a810a98c3193c1c482da988f14142b44c358c361c34afd84992395307e28b84a887af16741eb4c0fab3e3b5a5fec5830b160bcca784ae3aa92315254fc93d127600aa4edc18d04464bb24ecc1252c49267e37e95bb06bd20265248b9306d22da235cc241053d1ade23385db08dd1ac6aa4832a8adb02ec981947a8893583481883071df50fbe25a84cd1d1902d601c9161270a02d21ebc0392c950de62c785810c210cf62c6857f0c210b8e98794a3297d0a0633a835c84b70b8c1ac41bba5b2077a091ccef0d620bdc64483cf07a6048c6618cb105320a5c6828d19186a17342ce925d0d7e3472091cd1d02460e246698c2d191200e41e883cf273e343c35882f7180e16843fc864d0eee203c3d184c518c20c9c6708271037635241bc41bb9912048c1c48cd3185a0f441e7939f1a1e00e43fc84c518c21ac417b832719c2301c1388777101e1dc489b864d0b420fbc9e082391a9206ec3b6825d050906ee1e983cd04fe2b5a091c6b1079e0f442248cd3273e343c09183270d6d048e1e883cf0892334c9cf8d0f191230b401c93c10d620bdc60382390786338413882490ee21de43bb91370e7e1eb41408287054a0a8c2e9856d04b60cf419d81231a3a0ef40dd81f910120f5c35c83be877b0f0405a83bd0d72089c8b7456d9912301c6708271079e0f4457944498ada32241e983cd089220444cf8039006630d4607829d022634641668d1d0b9e18dca17499f99121fe468e44498d620bdc6448797089215ac2ba916100060b7a2b6c6b105ee32246038771226e1e5c2b68ce10892267c2ba82df05b6002c12a82808adb0cdc2b6800305b1267e3b884490ad6267a224c797226e1ac417b82870016112416f499f86c61dc43cb91370d620bdc60383cf07860f342ba85d10ba6173c16f82db0016059c08d812106820a041518aff133e282c111874c933f0f341e78aff1a320a7461a8c89180e0f0c4ec8b050592267c0818d0a93b31c3c3748809104207e431e822318f11ac63588c8925fe1ac46448c0707a24dcc6708271066e2b8a358c3cf07a2334c68e939f26221ac468747a7980e0f3c1e88a9e8f1b00dc0de80bc8d6f3474358c4c518c116b61d98ba6894b0f3c1e8832705d911263278d1c82db18840b64447aa961b4a02ec05d1939106611d80950e3906762ad855d2c85049e2db85c6823b11cc58c405d823a0174af78d1680bb017460f96710b4620a43e3877b0d76357c18d8cfa80bb04740898d4b1a7e15742d18041023a156402e8d33281a116c6658d5b07f61f0c8b3844922d501766a58d3f0aba523402e8d28823b047420c8d16823b) (ReplayFast.packedGroup 6 0x1ada301c7ef0c061fec36f47ef83c6254c00f801700520094292866d153e1b144a583f10a5e14d435b80cf116d1b7e44984fd02ca007c00b8029004a2a7c3ee81e312a61b144a586df0ac9180e00f801700520094292866d153e1f7426e88f5128203ac1e586030e511f760f189530d8a252c2928193033622dc2a5935c8d8b1514701466d87e60fd4a92460382ca224a292c4dd059a078c4a98029003e00941f8801707ea2a7c301846910e2078c4a9801f002e00a40128a9f0a4a19b42a588b7043614bc26e88f501c602cc9a0894111b604243a1874723422004b018563123219d43ee452583c6254c00f80170052009454f860324490cf6279948683d708a408441e383c60cf46c488b70a5e14cc29241e383c617ac1f883f50cda21c40f58469127919b624c848f129e4d044a0433d8e120cf443882290ace20043a384dd11ea038c42e810a867b078c2f58029003e00941f8801707ea07ac2348a9e83d7362406688b683c7362419e81eb129e078c49c433d927a3be43848d89116e22f426e88f507960fcc1fb852f0a8e252c40f86c50cc6242419e87ff0ff61d443f6876f0cda250c62a891912ca224a336c4dd0cda1fbc48c892906fe0b84976433d8a5e22f4384881f0d8a0cf41f883f70ac2133425b90ba903f14bc19e8ef90e1222f426e88f5079620e441988030ede158433387dd89e613d4a708942867b24f40f5894f1b1222dc1f883f5268225042478871019e181c23441eb927a0cf42979243251a137447a861b0e12362445b88bd0a8e252c31e95b71d8e209440f81eb0f5e206c96a433d8c6e362445b86af0fba252c2999243251a0fc41fa90ff2c9a0cf2946c3f307ea1234996524389ba23d430d887104521264adb522587e20fd42324eff87e60fdc62a891902c6224a45ec3f507ee1a5445e4ef989ba23d41f983f50c26188423e89409b13150410f870907ea0fdc77c928d125206641d98eff128613d42b287fd0eb6362277fc3f707ea4a34494819907e619cca6a84f1112608340a28485127248944a04ef98a82087c0db86af00520fc400b83f307ee252c2a8924312863154339891929c2224c0ab816309e6051477f8ef91272106c20f94e6a487150410f870909ea490c9728564a6830fcc1fa92baa65b54944a044dd857e1372981c5eb0c06253c30c92ff891a56da973c507268213c290ac7a70cc9439e1a9826ca1cb44bc8e047678ece4b9a871c1fb232542ce11492a29c4b08bc1f344dd857a1372701c3f507ee4fba6c6c61925453626320889292eb19cca70496592724cfc46d45258fba252a26ec2c10a4912860a6866329a505a60b484a109b914964408941129e1864438849101ca14944a9870710ba259490a452590e221744a7888112821244072852492cb088444945258a4a252c114810b0e8e200429891c08a4b0fd41fb869f0a4a151449e48818c66220245ec9290d264a344a5488187e60fd407d848490bb21c4449807511b5078e42e888103c613fc00f83f1002e0fcc283808b21c9078e44083f307ee19cc278820503fa448445e81e291930fcc1fa8627090922f600f83f107e60fdc46488bd21ce107c8fa91da91930fc41f983f7216623248ed8423217d232600f93da917b0fcc1fb84c11179230688290cd0982443a45ed0e3083643ca440c7dd07e20fd429e853112ca53cc4ba485d87e20fd442e853d117a53cc464485d87e600a400b815710ba44a4460848707e242fc1fb8f09098643ca42ec881003e0fc400b885d010e01dc6c48e251c06130c6c64e25897e12ec6c04d8987e20fdc6c48e2509aa37fa3eec1a90fb94aee313847ca52b4b6c94a92baa23303ec88c52f785c20a027a2c31b1e894bb633a835b0b6e53c296fc65b09514b261dc829aa57f0a6ca8b938ea4ff41c47c6830d213949761bf94d0a1573bbc7b4831f2155495692a831b0cc9495692a8ea7060a3a5292ac303063a3d22920c7050a3a244a8f3c6cf0d9a1c128e5c48d1631471685e90fd09b23c1a8c6cf0d098643da8b5c3ad26c91126b06844895eb0dcc1b48af4a0a7175c2ec8704a02314f45934ed78cfe5432764cf171d460c247644bb78c1a17fc2ca4ba9a1fa3c1c8748f87100a4042569c5150aa12aa65d48ad315520ee45db4ad387562b4a748cc430272057a745c1712ca9357e52983b11479356e97b8d571dc213347784d57899e13448474bab87762eaa6a9c17109d9333638b8ccc9aa3414c25b905a9a973bec2648ef89a930fbc74584c11d21351e01d83fa9a7f19d41b04d33818a542a62cc38918b20a1a697c457273934a601d809501721cdc3a091370f8e0a142b583fa9a1f0a2415d4cf7843e14d42b34cd79ec209dc6f64c97892653143ff87cd192d332638684930a0a463264bc493086131be3628c61a38a18e2621c67f293911262248f7696cb1454aa44b4180c2343a551c5e30a321132548c5c50ce12a161d18cb092274d8c257480f8a2a12ba3d3c30906360c7c76146658cca0c1c18c902a8ccb3bc41808eca8ca314fc1e2440386da2e721dec1990766072a090c12119ed0a6e9bf95172aaa2a8a090c3bd18de0a6c1e783d107a6355c18e8c97007a168409091610ee21dec3288d530d7e13145b2891316ba2cfc6a393a119ae046c3278389080519461de8c6f1aae0c7409086650ca1048609081230df6)))) (q (q (q (ReplayFast.packedGroup 6 0x406443dc32b11d907260e4838311d9061e1108075030d07260e4831b060a0b1443188cb0486007400a8887010a01d46cb41c9858a07244768243003a08fc00a88cb10f60c247d68273010a372a43dc8cb10c6007400a8887010a01d46cd41c983921126aff88ac8393221447681c90693050c44341c9802a06dc013888502ba23b443088f10332090c2c08887069208640e484d3228211221a4c7590f4a1d743cf88ed10c223c40cc81b7004e0054443815510f60d8c1c088ef02c60b446698348910b090c1c1832a90f7090c11f82df065e23bc476836905a2050c760486184860904430839f03f60e84375964890c3090c12088b7115a23b490f839f120207ec103820b0776218443d8881848619947b5487b879a00548a748739faa3dac1398df690c322b447683bb0486009c00a888702aa050c42ec7a71d310e9e0d983a690af0ee42a0821f153e5284a2a88f111fa064c1d348378a82087c09d8241070623cca5b87b90ec22a7ca5088f1254e23f23eec2430482487a3edc2250a0215a23a9c0172bb2477236fc6f50dda438c1d142dba3564d32130c2610ae20b6a354c4e123b10cf60ee80a52501078e57b8837067a078a2c8c3c516cd13dea3684dd89ee1374213841d1c11163600b86a50d5258622c3c8d310d215fe03c892a89ef13746fc84211bf91376212842d085642b2259c4cd096e431a203c4c9098e12cc86543f587662dba1f9ce71213206fc77343a78486090435583a687e3087410d886c8597150436442c38e1e4ffa043c5a50c21005e2bf8587228a005a014cf4f1ea211cc7a940258452007e24c9152802f021c0148753080e0fd401282c3003e005c045858c85870fcc48d887322520b0c4ac88f901d6188412a82ad23421ec43fa4025804a0fc4165887287e3009400f84f7002e0b2c04483f0810f257c014887b07ea248c20388a702c6021c4718024810f00a4162887a805303fc203801f07ea005c04480290b1a246a014c017003e03fc0448753080e0fd42c3826d010e1b7c4af80291b62095416088f88053005c00f80ff0112161c136859100521f6c26e802511f20e0c12a82f1121636fc6c983091b5d1f6e07f87da8dbf101c00b801f01fe02242c6c4f707e31b7c04383f107e61a242c64753880e0fd447488d10fba218446e87530916380a3a9c8dd110a021c27b8163263a08843a9874702163fc406e88c911c11f761f9912911c213dc00f801701161b7c34491f6880f101c1649224880f101c442885711290fd61fa801709ee007c04586890dbd101e203887300ea2372203c07b00ee21821fbc7111c190fd6912888d0592101c84a922f110248141f983f718aa1f741fa885d00f6215e03c885690bb021c1f883f30b1b375442e8dd687eb22544ad816507e9101e90283f307ee315404385910afe16342c38161041a23243ee83f5113e215c44e889500f2101a1fac22307ea01ec03a887287eb021c27b83f107e60fd46ea8dd71bb2063c3a9874710ba25642398ff110e51f76902808707e6221443088dd0fba25aa8fbc08707e60fd46eb8dd908e6376a4b5c0771bad238e04383f307ea25aca494407880e375a446c8e30049217620d8dda810f16342c380870afe16441f983f710ba22141b5888d18aa227c8fb8017003e022c914922526820b2444e8857080e122c70452258afe4892914c0870b0e15fc44291f700f230fc42b496baa4a25aa8eac53f23a921762bf885d244b161c2e34e03a68223823edc873044e13dc70187110ad21f6c40089590e8e22043de88f8a3ef2254043c57f0b0e171c1648086a1431c6c118919291c71c6c26e90a0919b07f48c947db81ca123c8d494f6810f15fc2c38087004a0b1c2e34087810e48bc1b183d506da0ddc16688e310c2237446688d109b601dc84a820d119247dc3ee848b25221f6c3de4087803e005c04383f3110213741ea836d06ee47dc471886111ba122c20380771c1146ae89787bca143464c0fe922f212b19d41af4e03892a380a83ac7090ac9020e01a80829dff43bc35f90949df339d4763ce8109823a2273cc29d08cd3836a28954e9b1b12346c64e0390e6123c24c89592682257a4b5c487092625aa6c4c61b17c1354689083609a0b08a48d44a9f876648a2471c3f307ee238c62a88d092eb03640f34965877233ea4a9cd51099a12d483a41258caa04924a7c27b053d252e387863e89ef252c27c84f71129252e27989750b2215fc2c68587113e140c4ad494387724c6496e933a9283428425a908e927b01d463849398cea1a2a494c6930e161b1a48cc0970baa0a1a484d32b26a523d6105870491b7352473c48bd86c60b7a3ccc5a329790b7e33a835a824b04941c482df0f32477a3e9c41b08e6351c3e99158916f069c1cf4893861a1aea438c31b06323c5a42ec2c70049207e96492be8fdf00cc2ce93d304991f76471840711c11b7e1f883f328da1b7a3b3c2e106b60d6437a8d048dbf1b7c1fa8e1307e638342bf85870b8e4d04abe8e1a8dbf23742bf8587187e21cc03a8894810746ac04146c58dea1bac345466d8e261a2a301c22306ee55ea292c5af2aad078e78b84c32211009629281e312a6137447a83cb0052007c01283f1002e0fd4336894101d62a7c3ee87ef0d8a22dc10f93030c0611a44a180b31dfe1d9c44946c58d8a00941f8854b019e) (ReplayFast.packedGroup 6 0x23b478e8f271c86477c49d878b08ba1cfc792803b112923b61dd8243047e09044768e531ca2396c45485d5013a44dc61387711c6a1aeca088e5891db0ee40e480391276181c44a894d0e7e186c38387790ff231ba454c23f048239448ef8e5a912b0724150823f0482181c16680ff197202e404b8fa090f3005c2c985810b1e1624b2d487784820ee414f83a7128e14ec1dd81c904860e7c0d3874d0942217412a8387047e3e9c7968e5f012a00e43b187710ef244dc39f891923ca41cc30e87f30f2220bc05c4763847e3cb410381fb03920a8435d8fdd0c8e4ddc08c82cc8eaf0a74287c3a7070e090c2c0823f04823cbc7db8fa91fe6143c7f285d5013a477c61391371d6a1dc422d86bb1fbd071e1d383790772251c29d83bb0942090c120839f034e21742f586bf053e19540e383f101a224ea32ac23f04823eaa0e3c23f038e3cc2287c0170b2616042c785890a1d071e2e782410bd60a7c0598243047e16740e38fb88a1f1164afb41c7874e0de44a3824304820e7c0c983a10d1a0e1c0e486550a1e1fdc3b181c7184e039c3ab88908cab19549e686b490bb245c1dc88b08e9b235c1dc88aa87b70de40e4874d07b6095442e474d848609041cf81a707421a3425083a7122e247c3a688b087b708fc250837910ba0f6c17b8367070a3eea42ec24304820e7c0d383a10d1a0e9c46b88e511561d3610e853b19f623ec95443db86f20e1c1d3824304820e7c0d3823f1f3a064c0e4874d116a230c385836b07b61ee43d887af234248cc29b883124c51d3611f8f2304823e7412183a10d1a0e1c1bc874d1fa6150c7e888551276115c22e8fcb1f8e477c8dc86ba90ab0874954474d8a860de41d3824304820e7c2f5829f0166064c3a689470e1657ca3a6c23f1fa20de41d3824304820e7c0d385eb053e1d34059819303960fc4412c0d10aa91d360598cfb0482090c1cf820707421bdc0e4875923421fb49199073127e10d48a44379858a0de2250c243047e09041d0839f0dea531a1bcc1c9048608fc16388f906f221f44bb822909321c348e695fb115201d427e8c7112de310c492437991f2579c163837910f212844b883a71266090c44288a5121e01d41ba83b11b9623b41688920894308a40e480e3048608fc44288a5121e01d41ba84a11b620b7c12a89208943243c45281c90796090c01380150702137c490813b02aa058c3a68895033e24ca1bcc8f9104a0de443b85330d26072430d87090486009c1208015110a21544778865044a21d425085eb053e02cc06c885902aa066c0a1885d26111286630931686f3579c47c88250e120b1c12083a710d21a5447e88ff09420a7c2f5837908ba151c42c821f0766066493d8d572385128641283a710d21a54384888510aa23bc432822510ea036442c8199094123fe11f888511de4bca47ec52f0a82216443a88a381b21f42412c1c90c361c240718229093247348e092ad269e14bc41280b323e60422412c1c901c6186c120829f0bd618f4412874925c6228c43f87d1845e1f4247cc2c70392090442f88e711d608a430d849911f2234c47e88ab045e23fc99088fb2b6d23fe297853311ca237c0d485d291fb1a5412083b30a8206644f6924d11f717aca1a48f9893207241218241116e473c95688aa91e708fc1208f9d04e63cca478c07511511e0612a918b0f0209e2477c243048221941d883bb10d222dc42c48ed8702374a474c36307b1238e13a8f2a91c30dfc1e4c243047e0b7a1a0c3c9048608fc120902320023f341c6833f871e0cfc1a0916e91bb2584246896691a321b443483ab10b1232e2a09182919308ac97f48ad8a7e14c446148a784460ddc161489d844e55ea0e4c89d0391227e03a8890913b0b04446c5810b12171a443ce551c8a09cc6b44857875a5782415c37724a11ae618381c48693191c35c41c990ae22b41a481c911e60904388882b12021f7438a860511e20a7c05995830a5e14d436b869f11f920ae0e488f30e22215c456821d048609041dc8541105623c41d383a111fa1a3467d92a9016617ac35c482b839223cc42b88ad043a20ac059958290af0d2447d883781b2181c35c482b8692072447986b90bd6181448083ad0d2a4aa21a4c349115a20acae488fa8893090c1eed0a91ece0c24813434990561f7447881c911e623fc3878243043a0d241d58331065604ec1b183dc869323b41a4882b0fba23c40e488f311da0ed410e88ff0e1e22341eec3dd0f721d84915852f1056112436c482b839223cc480882b115a0ee441b88ed113a1ee43d887610f4a221c47e83a711e24d4c42b888182760c2c4404887839223cc0cd853b1286221a41bc901105622b4121887b066220dc195487b84864f82415c24310560d8c43d888d839223cc1b988869057240444a88f10d2a072447983ad11fe1c3c4468887044620ac3d9881b0a7a1b2244ec1c911e64cec44348958486090445b48618c1e036435c44498c1e23ea0e4c86311de11240e4886111e2090c81582d1110a23b2446c2410bd60a7c06c88fa90c70e04121823f06b60d6437688cc8893221c2248863070223ba431c86111e22234476801d002a0b1404288cb10c601d40e4824305a23742446c383089321844788243111a23b4194889512020ecc22448959c4a58fa446c86111e20ebc1d888ad1c4a24020e4c2430392)) (q (ReplayFast.packedGroup 6 0x14006819506f251e40e482a1029614bc1ac82cd2cd206a41d383ad08910e9e49a853312610d661bc9479106e0f244b4414b832a0de4a3c8241074e20dc0a5829f06b20f261d6892c829725a41d6814a874f065422d837903920a84166837928f216042c78241019a0a7c3088259074e0eb41d489730792244222dc8eb075a234a1e4c3ad0d3249e43fb87bb0fea238449243a7911e0ddc0e3c501285906561bc94790392090c2c0858f04822544493869507621c240ca8907074e0a7c2f581c7059218444a6861b04b2251c93c87f10fe61d44410863d091a24fc198832b28be04ec1b1806d112214040c642598352151cb3441c783920a8422d82cc801b00340028379038e254445a892704b206560e482a10a5e14cc4a3893b035220dc0ca425986f22544384869503920a8412083a7053e17ac9b288390f5e49e44a381a9079259a412c43c986f2151c49d43a781b224ea0e3c00d038e231c1e4822b039209041d344498a6225ca1e4c0d912d10c9611f92ea838f493c3d9881b0a7a071a165c37706d6222a12cc6470599071e385800d000a0de40e386c90d8e09042f5829f0456493c3dc874904ae0aac12c80d11175096645580b3039208fc42c953901c6041412c84591f9609cc7af42ab848217ac14f81c90542036406682cd0c6e0aac7b390030892096413f93d48557090c0ee83310cc6243212cc01d047e00547e88f6704e602246f94257829622ca0e3c37903920a843498695126222cc0d4892d106e151c0cad35d0599052e06c892c801b00141bc81c9046a06dca3c81c7059607cc0cc8197032a249c469884f24de15043da87b90f621ecc3ce87612342206c23a86e50d221a3c15682ab04aa096412b8287122a1e2c3c383c911c200342bb8363120a0914330814b064911d638582430482215436385eb053e02cc0e6813b0a210b2e1bc8005036e51e40e380270482005423a87a90f7220e493788d7124e1a549a987090a820b2c36385eb053e144c29b89070612143a29bc1c9047e238448b82551f963f4422c893a8a27090c09d830b0662241a23ac379000a06dca3c81c70ec211d43d287b1106649bc12089270d2a1c249a488fb059511d63d7876110060de400281b728f2071c0e482a10b02163c11a823f0482144c42888d7124e4d4c9558541255a4d2413e945520e602cc23a80370236251c14f82cd0c22253407f848d197224fc39b843b0e3a095c7e545138ec2090c120926f0f66206c0d0854126925154059813b053e17ac3658511866224143d388811e79143e0aa8e9889430724150824127a20a7a23ac379048202cc14f845b8c0e24ea0d0c54303410f6e323829e834349bc3d9881b0e160664120916b11f606820e3c379000a06dca3c8935038e06641bc8951043a07241208711034202cc1d3c29f0bd60d644bb861b2ad90d663038968838f06641bc8951043a090c11f81c7124a310c29a897312d20e9c4b68359091e123443e82c912ed0e9e297801d0b1210ec20b930686b3072407586210796090c11f92bd08ea1f8c0b087bb11d20d620e3c37912a2087447581c9047e09541b58fcb07b21ec48d0923312da14e44b9843b12d100161bc824304820e9c1d0839f09421a340c981a7038e2544475892512e6231c1b5800507b614d428843dba89e1fda002c1c9038e23ac250892504aa0de44a8824304820e7c0d388c7074e25cc1c38581047e10d4002829f0a260ed448885350a1e0f6c7968877226e2044a3f8f2508b60cc21edc50f048609041d383870b26160411f83db1f4e1954198845b240e3e7c2608fa48a2708fc1208f9d1e463f4c1edd1df0b3a44dcb174005870e071c47584a1124a090421a81c904aa0de411f829d000a3e747918e5723be47842894005838e23ac2508925048609041cf81a7118e0a7421a81c904aa0de44a8823f076a001478e8e510386144c7d3873f0e561de435d8f9e800b071c1bc838711d61284492829d086a072412a823f23be1e2c39f800507b63984289c039112a25a21edc23f1e6100161c391df226e1dc43c487270f161cfc0e3837912a2090c120839f034e231c1da88eb0942249414e8435039209541d3823f07b63c7c7218005038622542aa876287b7090c11f87f9000a00e472941c7848609041cf81a7032612841bc81c907b61d3442e8255038e22d41b585130c3a0a74121824107421bdc1cf81a706f222d43858435076e0e9c10385370d6a07243ab83e10f6246849199149117d1d5e113882510b11ad611f850f0d7e3fd230ec3a70c3a230a289c379048609041cf81a707b61d34250885d038e22d40e483a7118609540c983a10d1a0e1c14f8513086a187629987f5296a498a289c243047e09042898e431ca639444548789226e1c9c3b88e61000a1fe2289c8b5076e07244618243047e09043ab8877007221e47d08fb1012a47942b5861d0d6a02d4289882f0f2a1fda43cc039047e09048ef80970a6e3e9c3958f9f27521aea29bc537118521de11f82411e3a477c7934757918608fc3c5873f0eae1cac43b85371e5921de01c889511751d5e3c5873f0b02163c3ab8039112a191c3084757847e090478e87571e491cae00a872a8eaf00ec9c641c783920de41218241073e069c1ed874d0942217412a83a10d1a0e9c1c3823f07720eec4a3853b038e1d5c14f887710f2) (ReplayFast.packedGroup 6 0x904002921f0112001c48a88b101d2245c38880eb0e2a181414f80b32b0614bc29a86d70d3e247a075c005032a2472074c00511620ef40e482c5058e219c49084990e1a47342b38cf70a5e247c48e869f2a99001e1de805f04860904002921f0392001c45980eb01d2249c16282c710d224cc8a188d281d3090c1208005243e0724074825511a503a61218241000a487c0e4924f04ba1ee449681f301c603a40738761038903ae1218241000a487c459805f039208fc30d8621054a24cc49782c70c0a0b24493829f249e02cca9c87b90ec220c4a298fcb087624c2003c3bd00be001435781c90796090c11a823f04fe052c7d68f23071a0b5c16880eb0c36187c15382a3249e1ee40fc8163114a18147e9859d0bee45d440c800726dd0a8e155823f1e4600143578235058e181442883f11fa503ae121823f02963eb4168805f071e0e340e4827f077a0f2c15180eb055a1e4c16a81f9074e058c163889085ab1e4c3c881f906861ba2075c0050392038c075860f055324ec162887481d708fc0e4805f01d63c8c00286af0046090414f8fd30b3a17dc4088819227e1dec65586bb22c23f2c7e380332cd6044c6d942a3848608fc0a58fad05aa0b5c02f838f071a072413e827f07961c44927825d0f721ec407180e90ec21dbc33582a31fa608fc791859d077a017c00286af046a45d442581c510a50a8e11f8f23000a08d4307829d1cae00e442993fa84bb493c8d182ac8297017c0e4827f077a001435783cb048608d415282a304ba0cfc79e834102961c4492787b107260aa40cc83910c1e212c3b790290cd20fc62ce91748727493c3d887a50392097412a800507261a5c1f8860f11bd0fc61218f3d000a1abc11a90290b3a21348ba4341839209541de82c5058e239c42f870d09320d0219fc1c904aa0a8c15283cb071a0b4419f8711074e0b1c46b43bd845608a410f88b5058a21621d3c7110e1a0aae4a681ef910a243a044c86304860904002921f0112064c0f782a90c1e0a7c05980d1249e1ee43a482ab116621640cf92db1186498445f42ab8326090c1208005243e06640cd886912624b6c930892e8553090c1208005243e24b40cc88ba83df249c0cc88b48113218c0e4808901c607bc43682c9034107be0e4808901c6218c0f7885905920aa20f7c1c900be022492787b90ec21ec438882a301ce03a407181ef038a08fc02f81c90546090c7d682a70482001490f83cb0542009c2c48015125a0e3c3b7866729e20dfc0aa8899121a050c75541c5847e3c8c1218fad000a1abc11a82410c1e0a7c7e980b301a2173c2ce81c5109217dc08d803d0397459c39141618d3e22b2044c863048608fc00281c907960224307893b0456493c3dc81f902c234fa044c863000a07241e58243047e090414f80b30cea00341b086d902c214bc39487590f62072c92788b480bf017c163805f000a072404488ab11ce0b1430d870d10be12648e387932342200c40e91c119ee18f429788e50bd61a7c8e8408980be090c1208005243e0b14155893310d2126404442ab803a005404281c9047e09041558dad1b2a370c12a82711b820e0412bc88504ad0aae0e48243047e0904479888510c6095c12a8f9b05a2219403a888884af22c41d789028113007411f8241002a3cd47d18273010a371a02fc08900be068612b893a80bf235c00281c904820054164860510da0a7c0599295127e189c02f893700f212546e340898342090c1208005243e02241d588ab04561c4415582c90c0a234414f80b3074e125445c43a78392038c11f824102123cd47d1874704e21edc1f042ab834202241d582a984ae22ea044c1a103920a842c085890456493c3dc8761011230fc1664257832a0012044c2411e66090c7fb80050d5e18dc1648605053e4014059859d0bea20643bd80891156092c0cc86b88113090400e801511e602246e141a184860904002921f0342249c0e482a1059a090c1208005243e234c0e4886901c622cc10f8605053e02cc12b82a904aa245415583798f721d242bf81048557090c11f88bd2479095e0e4886901c61e4c3a48587020906861218241000a487c164892d032b183c250414b8392095446b4005832a0012006c22b044a2242002c257000a0de40e482a104820b3441b860728f20a7c05982ab001a22d446388590e16038c11383df0f721d240a5400d800a07241508379059a095c41b82ab0482181c14f80b328f218dc00683f1034224d443e819901c60e9c1de810511e60c949d783c9a27217d21dec37912a2090c3a287470eb61edc0e283d902760d8c1b8832912210e9e0e481a110fa038c002893506f225441f882a1059a095c1208607053e02cc1d381050e8a1d6c29c92b0874f00140d0887d03920a841bc82cd04ae20dc47882aa83430de400281c905420b3412b883705560684436889f039221b4071892707e20a8412082cd0c0e0a7c05981050e8a1d6c2a183bc83430de41f8800503920a841668257106e0aac1208607053e02cca3c800d24de33ec3dc8749034221a4071810511e6175404e93af22620a1a155c37928f2235c47588d3034222aa12bc379127622344b4800505920de412083a7053e54e40db8257075a493c3d9881b0d2a0eb4385853d26ca0aac36343a7853a0d221acc83712750656164888c8297041403a887e801b))) (q (q (ReplayFast.packedGroup 6 0x2fc2351c53d0a622fca34cd44514c91a5e34b8acb0a662b1a34bc5350a822fca34ad50717011a466a7831f19291a3e3478c7718a20c2462d468fa89633741838ca28ce314fc2988ac68cd719343278d11280a3352334c6630a861b1a333c6fd0dde1a2a330c70925411956a938aac8c8349a44fb83ad13f118f61be86df2a1e0d7437588cc8c131c6c46682808bf71564aca87130d3e1b4438285fb0c120e32316c043248918ae11281430a824c6c98c4625a9464c3a310c5b10b4e4f2c20a461fa54e0bd2259c4b302e213aa30ec31f1d81184634f94a68b2b19cc34545938e1a18fa2c7c0e3097115de2a381a90aed162603394668b0f06cc35594ec8b030cfc0f0457f872607822bbc22d231d159e7b5830b1e79155607c802a831f07d40c745378892324a289c0d3018a0aa2288d4a30902584a287c19b043e338225cc499045246ca259c4e9261e19dc17844b1858232c2252ce2b219e10a487d44a18b1216dc2da806b005511d634f86d288b701346544017802e2eda224c0172a95111e00b8a9087e3005c22343bd802e1a8a1d3c0172c7906b600b81ac8377005c0dd4393802e4b621c8c0172a690e3e00b95d8871b005c338438b802e58121bcc01725250d6600b96188693005c3154347802e51a21a2c01726a90d0e00b93468683005c316433f802e4be2194c01725110c9600b862485af005c36d42d5802e20b2168c017236d0b2e00b919a8557005c89542a9802e44b2015c01700550a9e00b8594854b115c9a240278cb6145c2584015804e00540ad42a3a70a32e213fc43b010909f601b95fc84bb25744ab400d801a11a212dc20911e9095e121823f1a7d052e280814a848f1c2c42b4245843e4752120c4c9096508d630d894a83f3166c3e941ef87aa207a0f6c225188d073e1128cc8839708ac91141c993c258720e2c0e524d506861bf92f6833f196c60f419582de096a0b5c4532cd9059e38895cc82c304b425240f3802e0a840e480f282970864a73411f80724e5a082c2190c8103ae11181ce81d31864a6640738b3a1f2a02fc4952531007e26884b8803b0ea4aaa400d88de151c22740079f4609cc6e34005803e003400e8005111a1c54003860523220b241638241053e02cc4b18699033e18dc35781c9079608d443a893b10a6237c0718229249e1ee43d8874903f21e94082917b072a01cc0378325023e09f40e585f4803b001c4308004801b017c0068007003a03340028241053e183c2f582c901fe090c90f81c9125a0aa44b383a90c362e7443d890c80bf007402f80050482001c066829f0c1e0b24aca88dd010b03c48a4405f802e00141208007019a0a7c30785930b02163c2c4911f2bee00962a49668801b0074162800c803b001c00e8025106e237a012c025003a001c1ac8243047e017c1b182df0595017e02f81c9247a1ee43a48085255e02cc1a4801c810b017c24a8955010a0072044c2270e861d1c8d087b7105e1b841f04085906e001a02fc01d000e20dc43a4025858e007600e801f84860904002921f000e5724496401d803e2214003801f003a0094473805f193a248202fc1c9048608fc02f4025803e00740e48243047e009442f886310ce017e16882551e3e0c6c7dc4025800e001400f801d2b92001c0028717045e32240128c9d1239009600b81c901c6164c2c485810b1e57dc00280071c4a0d8c168802511be0b440e483cb048608d411f824104aa462c7cd8f1f1f621e3c3c9827f04fa0e2c123824507da1e7c0fc834702d6059c33586690ed100960e480e3000a001c712836303da0884441825523161e841a2401d83922194071890f000a001c00f8e2506c6233c431801d1205008e3868024803f072415082cc803b462c3c7879f0392233c12a80ff003a00540428889003e0e24a94401f839208fc120825500ea36b2003c05f058a001c1218241000a487c011801f093203a2011c05f0046001c1218241000a487c49988c5075e07ba00fc05f058a001c1218241000a487c0e4801f053e02cc044932101d321a442c83af110a2192044c05f058a090414f9539000a14bc0b0954c803f1c340e4861b077a017c1ea8007000a17ac30795b7055222ec0e1801e80bf017c00388b504860904002921f004625340e48089053e02cc49d80d111a214fc99040898c1e24ea02fc00704860904002921f00be0a7c30788bb075624b202fc2430482001490f800700460724059805f075624cc04488d1053a4c8429786d88113090c1208005243e0344496405f84860904002921f000e008c044805f1166231407483890392090c11f88ab04aa3eca011c089000e017c1218241000a487c0e482c70c0a0b2414f88d10166008c07588b311560e2412a836b0fea1ed43d8879f23420d1c373882e81d7089c0e480e30756234c1bc87f480470b2412080050c0a0a7ca9c82c70c6e0224003805f0486487c35781c9004608fc45a892711ae0e241d782551f6e3c7c2fa8811103244fc3bd86bb1f5e59ac22f8fb11f6a14d49d74089800e090c1208005243e022407582c70c0a245c45a8927053e0ebc483837f0486009ca72832881d702240d0800704860904002921f10c6095c48a40e9893222ec06888d08113090400280070486487c04488b311620ea447088ae8113090400280070486487c1d583b5122a238448240078486) (ReplayFast.packedGroup 6 0xc7c7734859863e429242bc5d305e120ce41984871066124c5c148558a462142429c64529f921462f1844e8a43148412d484f9fd63f343618fe8909b3e2c7c486c31ec1212eae183e09093268c2478b1884f30dac12a8278838b556c4e340898112071241cc49513dd14ae1de852a873b0e7414a458d879e163416e4837812e1d320d6c1ad088602c2183cec9063e0c1c81d483396ee12345b94831892a269a417cdf1083e424a416c5a51a5d1f7e3ef92ac81130dac12a8088904b12541fb481f868a046240ed2a72a911fde112807b192d159e90a85671d311e0e2148fbc84f309e43c1923c8feb1fd424989a32c8a472a3facb1d1352121cb228b288fe70e9ca6b47f18a0205241b98711076a540231ec2e10c791f961a080f381e60aea3f1c06500c208523e9d1d3053d1a4601a86908f970e5c10a47c1a97e12b23d9c30b29091ea6010815a8f4f011433547a18f421e9c78984d31de91e9e25d84bd1df51e86abf8f188f3f02ac10a479381ca1864968458985aa021a125c59d0495010e02185888c5b010c3164581808616023a9c0430ea51e46021960a8f1f010c829478b808649023c4c04312251e1e02191e68edf010c9744769808645423b1c0431a3118c602186308eb3010cac047578086518204fc043013d1ca602193628e4f010c922470580865752378c0432c3519ae021914e8cb3010c9f34657808647722e9c0430cb115c60219338826f010c09b433f80860cfa2b7c04325e9157602192d28ab7010c8bf4559808647fa16bc04305ad10de02191b485a3010c16843fb8086452a16ec0430e0908560218214854b13d4526423b8a02511a109c38d0d15080e02181d1229d067602185890829000e0058003017105762c2865724ea0d82021c043261a0b7202ec56f086d010e10985a3008600ec0ae930d197a15740ce948d0476084c20d84271a4d010e152821307f2010c61493f718823132021c2a50476084c0ce855d040652340218c6718ca106c239805d28f61efc89f8cab052e315a02ec2a518a1010e2e9805d03ba067402194e500364f6216ec2a504261ca425a8c98854b084c261855b042600fc1fd82a5237e1efc2ac8d371a9e0b74378455b842600fc1fd82a5237e1f1c3a08559086a080c6678c4d012a1e3468042a58ab20a942ac83fb0426353ca028cdd05ba1efca3d8ca285bb046c11d85590aba0674a468d2b08e60fec0ae871f0f2e44fca19855b198219ac16e455b8aea15c42ad466b866a48022adc437001210222acc4d904250a962e9805d0ab215746b182a51a6d0fee109823b033a156c2ae841b26861364695423b84764c3469d423b84260fe4393421387f606743938d132826340c2ae8d0d0426341c239823b0cd61d5c34485a51916338c2e385b7195e09c42498b288eaf08ec335819d0e4e344ca098d031a1a084c68384730aba1a242d28ce319162c642e382710b6e32ba335c64704770674b16823b1a1a084c2ae846907d30b240e4423b833a504c6818d0d0426341c239855d13ba044c2348bef17b1084ea068cc50ba60174a0e8d1b0b9e347c11d8811042508eea068cc50ba60174a0e8d1b0b9e347c2cc823b040630dc0ce94131a060fa433591370eda51d42d585af054249d4657474da2e600e49c84745859226d2374c5850afa171a365c5af0ed91a8e53783ad14850fee9bb819c849f4e2c1274213902633c2101c5d300ba15642ae941a833b4c343748c9902ba174c02e855d1a761d143bc819d0392080c68985d108ba31148b98d548407057435d419d8e8a1de469d8c99183a1b2c0ce8d270066174c02e8213040615642ae80ff023202cc2e88d130b4635641fd87c10fca1a8c23180cf08b2355469891bd08e62f8c55d8f7d09351a8e2ac855d234a1a8c5ec47459a76326460e86cb0066174c02e821304061f146ac85a10e8a04642e8947b1a251d160ae85d300ba15744ee81c90c8e0fec6aa8d130ba2114462283d71a611b2e0ce86cb1a4d1ba63748c250e8a13446014745a7ee12dc60d472b855e0a7a394cc9527ee3142393d4590e4e347c63b84b527ee353a393d459099a12dca148c628dd31ba42ad86f989ea140452c46e9884a10b40ce8d248db700cc13993588d1f183c2a8449d938e264c4ef43e987d20fac681420b84e609320aec6db05ee174c02e849d0d1e328c66e8d01063231dc09687291ab24e0c62692fd184a082c374815d036e12d468f94111ac635142ce810329611ba602684b51a3d082e3478ca31a020c6463b86db19ba1ba417b86f9041609cc3938cc08e531a24374468f8dd21a3c394868919f11ca625b849c8d1f127418d868f0982322a393c34b23e25124988468f86360c7462886db18fe04b417b932e893b127464a8d4f063633d224ec49d27ee1a3a378d40519b91ba63748ced19be0c6c64146db8db60c141808ca28db70b3c36d8c868dd31ba418a830d1a011ba66518311190d1b8657680e915dd1b7e36f837506e2291a36fca0f06e62c22365c6cb183a108c69d46db99a234041808cdc8daf1ae452f46cb884a108460b46c9a81e113a348c10326091a3e2ac855b0d1e46b43488c6c8cab195456146b989fa14145f446a388e634c22e9c6b90ba614c42ac853f0a7a2b422e9c6a30a5e080c10585d28d471ae42ac86a28d8f13d42808a628d7314bc37846b58a62)) (q (ReplayFast.packedGroup 6 0x33161a48482998300eca1b4cbda10a39c46949000995f2b245e48fd917e9328e5648bf507722f2264cc58b1a2d3256009920299170c6c94d469183fa077a2c6c7190b1914d621486908a1f14d42874669877619a2201c223080506ee00281ba91a7134446947f78a0a1fda45cd4fb117116262ec858882bb197c0ae4c898b3a1772628c6a518a1211e10f88468c130e04304433d88b20cf24bbc65d12ed232628a84510af61134010857d095d156612985588ee709c43b944038c36100a382c619119119fe33f94aa8baf175c3824343a9d60d0a5c9cb45161609545c94c8786320c6c76f490f898e243a468cc8711a2352a643d0cd21a2135c77b409da01242e47ed90b1013a42f22eacf370baa3e1a2f4c0050bd1243e266890e85b7125416d4c83a13a421426c8ee698ff414476a84d920e125764ae8468986f459461b4c77a92a25ca638c31b060a3d1a637c4ff0df131b61bb8a2698cf0d74a7582aa98cb291c0a18aac91db12fc47690ca98c71b7c5744379a9d60de2630d05720c2107c6f04c5b8e5213b262bc0bf1615315609a821497e70ddc3208bf298a30ba41d04c4da0aa417c736907920d607e48334c47a7c64b1c8b84c458e323106223868a986f29241b58a3688431084828841d20b930a6002834494f729ec58f83b916112eae57583b7164d2c1e5838baa92e325c45294bf386ee2fcc52248f191e22862583d5cf07720eac5834bab9502574c53c4b5f85ce0e7a2a7c6d908ea153a1fac3f516bd007600e8baa984f0aa42764baf87562eba2f4c3250bd130961128a4897232c245a182551721307e055829491d7484c47592270f41307654a8b6707722de260dc2a909c201aa60bc4cd1ac1300e09b878897e70eac4954bf18a7a14fc5654be9a7ba486a5ecc42320992f5693b94bf276119ee33d82dc97a30e3c21b4bb79f9a3d841398dec974718a42dd4b9d81820324015478f83521e3a5ccc21d07c1249e1c78926972f1a7c16e4b8386ee0fda5a3c15102a600aa3c7c20904b6069c3c74b29845a033c08c4b1ba6ba033c7184af7aad24252576cd9b2536379a569cad304ee09d47914ad39b3609c46d94ad19afe3aac1398e98959f301c60682731909256e4ad842d0846424a54fd097212210748424a6f980e29bc13a827118092a4613b949108522a362118f6c94df301c6058273190129967de8dd494c70114b154a4da7324582210c42708424132521c27704e236ea4fbc25304d21566603855893df1c6432286830b1918963128c4293db081405882aa93c32ee45ef8fd91571269e1988993895a078a4bbc39b026a0bd24b9c3d1055600ac10a813506c125c658a836f172d25be71888f492db0fec0ab48a98ab622a24b5c53f0a7a2a024abcb1712ae2d3201fc03f1c6525a602393bc92cf0e342c64963879e08524b0c53115a1257e1fd94e492bb113c28d846e92a325447bc8f87084a36823ecc4290fb1028621480a092b737a42108df092b336ec2108db68fb3168c139949e8bab3cac7bd8f83013b175404e84730fb250ca050c05304e602824abc255173125568838b1692a354ec21684211b3d253602a80531f91252e1e882a7119e174ca784947a85a2da24a1cb0b16424ca456d449b88e64564b19849a927f387c13b8f8a927755c4584493787ee2c2249ad20b16cd24ce50784fd163524c6ab88b0a925f153c23a8556925b0e64195492b8c82280a493c7150da524962e9833092471974195492194be291c4fd896514b5247e1fb8bb8923b08348a4491b809a551a48cc4c5215d245e4678360922b139c16e45e98bd20a9a489c5b70fc60e4a488c59f0b4656247cc490f91a23c6245fc8bf1bc524362da960e92171bfc10784ee894b12944858e05084e387a485c42b085a4302483c9051baa109c6ed4905885610b482849038a8255423c7c78f0d5924068b191d891ff1ca48fc48fd8086105a47cc7e304cd23d611681e086173d6479d830b1d2d23ce38986f091e30db457e44b383d212ca477c4d509b23e5a476c4d50f4123ae3d084d9242519ee68e867b054d0c1e764830729b23e52152c501054923a6298853d17a9239e112898091cb1454a0548e18986136474648df826e47e246ece3b1c82130471f48d78aae2b4c23448d389b2135c86648d1899e134426590d2919f19f433c82a6919b178c16e48c7a46e07b2462c5d32245230e32e86ac913f227c4618de90836379a461c4230852420a45fd059085241ba45ec005059622ca45dd0431ba610a482048b9855251ba45ac6a1116516fe2df90e686af094c60385d306ae1e3c15348b38e261b4a1c9c26d07260aac10a48b1890e272a457c1db03aa08522afc55f1ecd22b6173802a91573d7c44a93ce915305e410a48a5a0960c7c766485d90ba427244fd0911bda107c84248959ebe11cc7ae4891862e3daa447c12d0055222e08a810f042922268f48cb8910b05bc84a4883855213c243dc49310f522060e086c3153921fe098817890fb4ea4124487b890e2e8a43cc6c30d82440a43bc5a1007a4fd243ac1bf0b3a52c2436d1672c6d1cf63d6873c90d3457cb1b48678b3a168478d4865807252bc43144eb855213aa431c03927c521862e6915a8d7313ec430886307721ae45374863949a2d1c0e78bd090c327fc54681cf159d106665c84190e6d217e1cb829e90bb) (q (ReplayFast.packedGroup 6 0x6c70649719bb605fc76a48f192e228ec47846ad8bca1ab22ded6130b7939c637a866f0bd123f62da88fc9cc30ef43c44e5f84e236d272dc2dd0cb218d272cc4bb09aa388c9038d8a9caf16d427b4e559eaa4a6c82a4e53890603e49394e519a763b3c268905a91c7238cac74e45919e0d7a2ded4bf082251bc2de835e9c7f18cc71f4e438d8a1bc271fc0fb057538ee214906a9c6b040c24d4e33ac4e11a2706c019036a1f8a6d2c00f2c610d6e467835a9a8b13dc51a4d3fa9e247c269dc4cd099e3b7a698c8b30dea19b2695c2070575348e1398fba95eb0c6c8214a438a664d3c25c87fb03e61fb48f74a2195ea34fa1b3c367148628941b58a2094870ddc1b78b5491c7290c4714d1d9bca33de7e28f5899db09c46bc4cb38fc649ca5fed27300362ff2515c4fb0a0a28aa657cde10d7a378a63bc501141d238e4718da498ab04d41d248a5914a3d2a5f4c13105e5258629f853d12c12eceaaf8bca8b3f0ea41db8bb288f311e45e083bb1559011e023820f0e06167c046811317d20a7c65980850d120484a4695f50d8d2fa62cf808d0592011c10786890b4a575cafa86c70241167e023808d0226167c14f8cb326ee559a2cfc04707a2023416480ff070a0bdc14c860d0d120484aeb93770246167c20e84271a45167e091929b17d2167c6504be982464a6c63e8cc118f51946280892b0c821944529490f921e2342428c46f08d214644284acb97be2ee41dc8ab890bf2ecc5e583ab1595187ea168bb888f30edc1da8ac2808f187c04682bf022e044408995c7292e56fc23c83850cea011c02287a7284e0aac2b88c7705e64f1414f415d978214cc5de40478c3e023415f8113292e011c389829f0da6179468e404788f20e1404682bf022e0444344804702be05dc33f815d29820852023c08d0d12187c23c83850cea011c65782bf05920d8c036885f0d8e31546988d4490bf023430f8479070a19d40238caf02262fa2023c08d022e044408995c7292e56fc02384010056509463b857d0ab6217c1794caf88f20e1430f808d057e044c16495c7292e11bcab38caf0d1233b438985451a561ba4257815f2762591437b86d299db33b40f14cafaace31b44b4ccb1053d11e61bf861f2b8e38345318cf70c3e0dfc3448e0d14c6023417b82c906c611e4977855711de13fc6578493238911e604686890c3e0dfc7068113292e56fc69d8e3312d211bcab3855108f2146421b4e338ce64fb4a6b804719d934ee531808d057e045c08881132b8e525c4548d3b053d383604682bf022e044c16495c7292e56fc14f8e0d067e069c52c82949c1b077c69dc397066133de67b83308c3f0234164861f1c1a34ec6a54e0d8c16575a6a5c2c91a2d34ee046861f05921834aeb4b75a54e154230fc5b90c3d24d69b495df16f1187eae3861f06fe4bf4344861f261e023416495c70dd247e40f147598eb2078a42acb7916ea4da449a461f8532023416495c7292e56fc1c286e90d12190c3438683086e21549f694d7008a0cc430f954890ab02341648d3b0c860afc9b68299022e0444ae39497115225dc42a8331008a023408b811102260b247068d4b14c6074caf484ff17de53e2706c2f7011a044ca4b89a714c6074c0d486b70bb61b1c6db4beb8a6214f45f54e03801a33b26fcc31b2aa5217642e8f609b8313647c64dbb9d42565a6dbc09d2536175267bc37f19ed36ce0228daf83b2074c39344cb899613247864dada1860c248164a8b8c3618645454d959b2a0c6c18090309b2b3ddc1828f3e9ac7358c7bb4d93896e39da6b1cf73096e3dc26b0c4cd096e421a2b3d2550acd20167c48f0921d6404c40291008d2308143484c5595722f749658a5491db09c4abc48eb85e653d43ab4131826231523d0c8eb0f42135c4764d598d42196269fca0906ca283257ac37515e926ee4be84fd137534de69b8d3e9aaf0fdc5734d5589fe4ae26a7d4730b16203a6a5c521180535165bf8a29039e2ce269fca2906ee2da248fc6c7123d258e09a813112c60bba519c8cd08990d9e1ba837106ce28ca2efc5df0bc610da68fcd1f1f0d34ee2d286432bae591269bc37506e229225cbc717172d23362ef88cc9a63264c1834d2f933a12645774b25962e124c5924d2b90a251ac3784a6bab62540c2438a6a831b050c0c6434986925912693c51509552fbe5f795769373467424c848d137131b6116920c98c70c1418d8f428dbf318c36f8c6d16cd23ce47983849a4b00141684d1faaf242f2380c47f08fa4ccc0ff820d0e0134763508294830f1d440c34d1b930a12645334d1996fe12644db4cfb808233ea68bca59010d1b5638986d49a27426474281bd1e1128ee1bb836b147534462fe88cf1a1b56543c345498a92079a478c8f112e10e5e1cb8d07a78a0bd21a1c67506852c0e5818b0b075a2c9a681c6c3038657e252cc5830af6171a499c933054a0ddc27a8a5894db14045364d018a7e14f4561403f807600fa67dc039007a38ea67cc1a7183d33de91888b299c7338c6584cf5a7d2597c6584cf19e0e3a0c0de909699db235c2374ce3acbe502a472c46911ca11ba66fc4bb2211337650583ad1431335611681e703be08243c3878e974b0ee45d24c37a12a2be661b8af899a74a6c2698f9491df234494d8ea511de3a9a668c20103bd333e866929b1f25332685e929b1f0d) (ReplayFast.packedGroup 6 0x17ac1328aa90c8214047148e8f202e43347c980950b4614d4aba42658d12090447780050532182c3f2838513761b54165869f25be099431243a1a54e55241d042419182090486984b5221534ae85190a9099a422a3f2c2991a561f941984d2b8bfa183c3058689000a0e3436a869b05961a7c2da920729961b1c4604c518a7e14f454b860f15390e861d0839f0cb65302338c60f0ce21a7c36a4a9ba1e6440426090be8fcb0dfc54d4341800a31441cf83411a550b9e17387e49a5f1a7c33848ef870623ba638cf771c0e09cc7f0467b8dea1bf433d4a9b864e20743d049bb98e25522477c2bd07ca0b141f18ef505320a7434485eb0702365c4778a070a0234ba477c8ef03ce07940d491211cb2595454d840713752a6e54d88c09cb31ba49034a9b9db258443748e591c0123be04788ef2c2248644fa8a83039e2a6a6cbc3cd1b2e3c742b383dd011e101c0f281a9223a190c6014c71a54e21121eecc7107b934be6978aef133a2b5430d90b29b2f20743d0808f23d64c423b2cdab060a365a1e5c3cb0ec9209e413863a9e570bbca7a8790824b401c81690b7024a42ea793c383008d3c9601d8e4a967f2cfc4df8b8b22862d72631cc632a5d31c66388f97060240f278ecf1d1e3f3c7c1828f449e3f40ec1808f949e3b429481283091ec9258e4b182f09e334ccc8938e3e9def38fc89391189deb48fc0234ed999a64344764c4bd2189207640e939e9bf33d9c74c81bf1c8d21766fc885c9d83159c65dc1e903c526ee5368cbb137537e66fc8f8d063a3a7a75ad0c309a23bca752c0af07320a52750d155272539de5728a7307562b9a738c3bd0a592386322858c91bb237447095991cf52aee2478aba9c9f414426090689c1712544d24a9393a615044ca47df96de2a4c5b587df166936c616586d28f3f14fca1640a7814e1e7a6cfc5f522be092a546cd9f151a36726cfc41b0852367a6c1c12d0ead354e6a984c11c32106c7054d539c1e3882674ce4f253639ea3c5c4e30f15316e20d8d829757106c6eb4b91892a26ca5c6d1f9181d28c603b8229235207b24c7d07f21021b0483e494797ce123c4ef48bb91760ddc1b78b8c917728f41b58a30915b0e64356486dacbe153242ac719000a16343ab417582ea2eaa34ac0771419019e32380671b1e0b041638647115a18dc62d8e8d0d2a301c0918ce719d2302c675859b085220a45c887c310da50b234ac2c718b63a3432382c9115a1c6403386810c8a00142c682c10b8a170c168879105ba0ef442a829f203232c4234869490ab406442a88bb131e036434ac695128d263e5838d53131d316e16386470b8a170c17b8c5b1b62048c7388a3511e239dc2148d411a861afc6794e77981a308c35f8c209ce3048c6738c0b08524a6c6404e0f8836383a6d8c0050c8a1c6432380670d020b742c68923924621a26c7d4bf0a0d362e2e78a209aa712547944c1d9b16136471640bf817e26825d5c0f92a79263ea9f9559132911e623c8c1c909326844c783b9135520c6418884893db2eac585487f841a27b23e5c87f0f9535168288cbf1ea522b632384f300cd06be0d788ad074134ee16094a29a074f7c88b42f585ea4e7c6a94cdd81a603141bc4c5b800a0b2c9074c4599ba283261bc90d054e0e9c62d4a218b3a4f4c8b049599bca0c7c6be49338e5212a248ec91d062a0bfc6cb491d9ba20bec6d54907a14a4224260909e90d30cac9ba8332905f20bc844444782a20b5a1e4c06906f1019e16382c105920f242e285c307fa21a42238907123a13dca51841700ce30da48ec2c907920b1c2e283fd10d22554223490785c62be2434c2c1058e0f242e283fd0b86191432480051266528c434895907a219d44a585bd06be233448e486985820f242e283fd1266528c48382c105921b1cb0382e312ae36c2223d0551bbe41ac21496068793191432482c707924e6c4348a21088e13dc49c8a349443001431b90551bbe41e4835859b006a10a48df87c322ce17cc2e48c4490d30f249cd88691265256627f8a34926713dc37c95f5041e170c2e286450c9200144ac8e7690d3192432284478d16170c00286731882111a2f1c59d10d209321e4c005188a178c2d39141001e34ec1e482c124e619241638933066624e45104959abea083c6814933858e29bc4718f291a0624cc4a8842d04e22562681c58b0b86192400286732bea532c68188cd040a14aa69dc5c30c9239c21e4c6490c8a178c16085a72282003c9398d3b0c6e0f242ca823a9a77169c8a0801328760b2453788e31e52221c69d868b1b1e19cc47f8ddc9a77040ca324d038ce64fb4a6585170cad310620b964300c610f48a443c9aa6e0f222f1c6450c920b1c00285c31a06310462285e31d421bc46a24c41858e192468185c3000a34ec75284f718823a8621e84411d413a9663b8b0920aa3b6426a942c9d431044af596589ce3165420b4d3b8b86191432482c10d8a1bc413488e31a762992681c5c30b8a1914002846908ca02cc14b80d9014639c41688d030cad3a361b38a2194424d9a71ad5db2c85340e1de85508793377c83c906b20be38d483b83c9222639b40818cab9a0641121e4d07720d641e42359067052e11cc8228fff0d860f246554e3588be11447368e3520cd39de15383a70e5213a2706d0552af23d52320c6411256294c1d58a449477)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x270e189830d062a3bc2165c2cb23b521c66f28dd509823772098c13105d9216642c887129b63a8a4cdd51f138627141d5899a975349c404e440394522d645b48b3908062dfa415c013009a558236dcee7212e37b40bf86da830f1c3c1f0882b0f6a07d40c348058c860aea265c09d053216a41fe914108a61174026897509960b34150848113ba2f9a265c37f059a096415089dd0d122ea426588048db721747b08ded213a1b6c7e648599dd621647b24be7986e2012495ccd312562dda26fc4df1d3a0c1a55ecd1109ae12f478244fb89f62af427e89fa81f31204a5180f887e72f9c1f94d2b9d3e3e142628f8c9a53344487984c51e11344678690f7097e4402674cf15221e131488242b98572099a36dc5a10db5326e64d81bf189d03d607a848299bf36b47b74cd3892612544de4c63879e0bb2628cf610386392a61bc85d18a128ee51d91969823048c61b841b0852304261bc123278e30525fdc10329651c06658870097cf07040e18e3c976b38b42608e228553054c1548914845f0e2c1fa41bb845e06ea5d7c4a903c525066b089408ca31ca43284ba5864e597a5c4c08f1ab52dd60f291eb183d29de48a8da480570314069802a888f094c603844684df0d2c1374a4596c22d9c1d58a948f430ea453b465596f22d9c7ec8a9481f311fc23e80f92b45127600e83a10f410fd610381ff03bd0e6e3d4815b055604b41b0434d869a0d3c1cd825b04290a6e32a849d174a0e1c1d9865483df357c1d483b7148900761fa829b03de00724ffcbed091a2f9a27dc50509f627fa5abc3c515cd0fd60f783f505352b764d1849916392a2e24a84931351155654592a281eb03d42aa4aa596d22abc1d78ba693e33f1c1398de693cb38841398fec91730ea4552482d93ca446c5ee467190ba508c318456d82621d8a05acbb9076a2ae2058c61b0c322b7204ecef50d1215b4344809d016202d414c88b9058a0af45ab89f11d8219c431889dd0b4a214c2e3882d24d92d5e1e6860b0d9a214c21b4aab966e289c5bb89b516ae2ba449ec221127919c63388b75262127c65bb8b37136a4b045bc492b893226d245cc0b1013a0e1225ad0d5096a133445c48ef9f1e13047ca48b99fde09cc7c8463198c654b204ec09d0d123bd42b645d58b4a575a04ec09d057e0af434480b1016a3bd400282990c620d8c2d285c7105a16dc24088ef13ba1be48868936813b0e043448ef5013a15b62d2819f9cae171a04ec68907a202c405a8299053a169442985c7059a22e433a84370b6e16d407f86f90f0e067c41681e3011e02742ea81b70ada352248ac1d903a60852477cc431376057a45cc67f0742057a3d4c0110f5102c61c180b0916f37347d782731e7d19469038517122a09021a0c3d10c163442058c2f7016a3bd40028299053a0dfc344892b0682074c0a88153116e194416683d30c6223bc68b845701622aac240802b117201945d74651816a0a641bf868912560d040ec800502a6054477a829d103d0d0614c837f0d1224ac19382f7016a3bd414e83631b4a2e24307860d08ae2ed416682a1090221049f8834109ee277466489f10ca242125dac0b508ae17fc3068ef5000a0a6414e82bf2ad2467c13388530b8e1a1c61b85b5175f13dc37c8db68c63182c2fe86cd0e260e3431885c697130a641bf8689125602d42ab860b0d9a565421b86e90b8e083c09181210b6a583c25a84cd23fa3532555c1d302a622dc51188ee947b0e4408c4a2381620aa24f8c4cd253633a46d58f391f1a040c69449618b424e2c8b0492b866220740f148ef83b2074c10a88b787220e2c16647e5820630123c7c1231a86130469c46a3a1f243f426990bc8cf73d6c8108309211d19c698891230cbb197499b439b842a0e6c5f4458985560d82263ce4702063d82120c72923f9072e0e58240893b2ebc5e044078c822c1c1eec07b00ea127216acf672536422a165ce271bfe12f470342599dee0b320e5c4070396134c76441cb880e337c86841a58a6214f45c440b58d1202d416581a511de0a641b1838507a20b544dd81e3080e023c09683dd0a6214f412c92a7034e23a45fd9669039627c212cc53d0a62508c32e8c990a52096447483a917690f7638986d5259e1bdc3ab42d585960a6416a83dd116e14c429e858904b23c7c26384c90a02402c8188389148909665b78b8b171228bc12c8501039626fa2c4cb8114d2140478f43dd811e159c62842d58cea0a7430786d51a5e0b546a841a5816a1a240d2832711a2134c26395e4834b0bdc19881a511de0d8c14c8689016a04ec2c4829d223a0f742d2812687bb169434186870dd2214c3c782bb07b9162616589610a7e14f40b3896b254e24ac55b8aab0a02276c03d8cd320120e2481741a5816a069433842cb8596131c264908e859742942699088834b183c305833111de3bd40028299053a448488e815102a61b5437b82cb0b120aec25082cd034a59a21eed66905990996376867a816b1f940db82990d1209041d08d2b11de3bd414e836304ca1a8c4dd83dd016a1404460ca23145e0eb451246a384ca0a743f281e7036e0a643448241074234ac4778ef506c60bdc19380b50a0213d446086a3054902d67148e8f202e43347c9942d207202542d18389016a4d7c51e48c1a242169448685c68fcb0a643448241074234ac4778ef5053a) (ReplayFast.packedGroup 6 0x52fc275835b005a0f4416486850dd203fc3b4802711d60e1c6dd88dd023e15ac2d085a31c9d04ce0029377022606cc23485a50266127428f844f05922964321838d0f0e15420d9c133087e06b616481ac82670b1402384430d5612742a2852f0a3e113c057843f26ee146c22b81332bea081419984b3074634bc6ad41338bd65484023811702220b241528a6d026608540d98d2f2ada1b9430c92a909ea2fda099c1170222081402d852d0266237c2568179057e229228dc49d0a8a147c057843f26ee044c23488d727da0afc14f899319c5110e162844f022e044424e9377022610fc057851f0a8a1bbc234851b0ab6110422188d7059203fc0238759254e597c8e986b127da1f2c3b3830f10651d6608982bf25851bbe9bb82c9058a027414c92a7066600745c446ab893a1514297851f015e10fc9bb811305921bd434685190a2e1aac23484e90bd60b1404e82bf053249dc377875917761fcc5838bf328591fce77590890986427a3acd521054a34bc95494628ddf548416480ff0d620a945368d2f19a62a7c65e46b1a17a41ac7418fe71f0e33c42d182712961127628f80af26ee044c23782c5008e1ac414c8333093a356a358d3770226183c237451f815e113c9bb81170222044c2bb86912bea1d62227c0af26ee045c08983cd0412011c0ef812102460f3c37f83cd0cda34bc2678c5e815f1bbc05783cd07a20f3c02382c90dd221a2057c2c5022e04441fd86ef008a10fc1648047057e49dc05795bf292e388c3408769067e20fc4bb832a835b525c52c844e815f045c089804702220fec3778045087e4ddc16480af035a22a4a8294970dd22964045895d0a3e29dc233451f8bb6147c22b935710d106b615f9277008e06b2275d5670b4a0a6464341ad808a19d441f40af800a044c02386ef008a10fc9bb8111015e0a7c2d285ff0fe60e9c00c81ad0d6213a2057c29911ca11a405784ea8ddf011421f9377022e044408980050f521bbc1e683d126e6048c7468b9b1902339c672880f88364a6a377c3fb0f4e0cfc0d481d30d6d00fe67d803e887f3bd408884830dde1bf499992770d16363c21f411f971a36ec46e8eb122c209c43b8811f0efa149475e8919201d1956484926e887f10fc02283330222120c164843f008a044c9bb86430dd2571c2379525101e303c1628e8c887f044c9bb81110906190c23782c90dd2571c4468703266610fca92808b00b6203c53b88831dea267c19982c51d1a2e320e7ce8d0caa0b246ff8b6d144a073c59a4cd3aad608d2612c22b18492e6e17b8cd290f70b245358bbb06da21ec5cd48838ce6220a73dc36d06e62d6272fc60b0b8e16cc336458f933a281c56a8aef15d201dc2c74dff884250b26d6c033287d1f063e0881c8a97152c0f34d938c0a02725f3c35304d10fbe1f78be71cf5358e32789609a930afc05594888b7f1f8c2df4a45845a07940a8815314892afe9808abe9a53124c5644ceb8b52027255ecabd1a5131763488570915b174c45682dc9853296444685a50c86345c1c6878690db4c944364a45985224521cec2bf0739246626c891891df29144778d62983f167492d95ca97cf35246c9495391c6254c52284b504ee397a5b8c47923f622e2522cbe71ac522e65228dad076a22e2291c4b71bfd096e62e84d919d502b6056852304b524ee53d893a873b307c14f40ab8156096c2f2839c816b02d45b84e71812e588a733c32902312f665468e6717b20c5448e82fb085240c25ecd06317b20c2420d901a9ccf551480e4e59998a2fba571cae322c5395e8b385dc9c9f2224805491192223dd2713d20b15cd25ce07789729a4b1b6490f959c8c6b18d46924e23a91653f2291c523089936de1d384f092e753fc4b94dadaa662ab26cbc41f1df936562628e188ecb1d94180831b1ba135869b884f697b32f646ea46c985921b226afd1d9057638fca8d46c9a3622fba28fc0ad0a3e1b226abc5a10e5d318e42e8d568da71bec36948e78456239a5d9d179069e597a2cfc59f1765240e481951889674c3c259467b9b2a19ea5c3ce4b1d120c7c71e48e78452239a42bcc6310ad13f627e8b869aa341b482884bb20d1351e29e8b8087bb0f743204af595ea351a6a6c207263d34e673885508dc31b845034ae595ca2bc41d68ae69a5f1404320487f90fe4252689c04d2b4d344618794232031049694d8124918f171446342038412080a546ca8d292131b6998830e921f13cc487422f800a08ba1cbc0ab072d00960d4802486870dfc1a142b980c20ae22f3c5e71d492e5e1e68b9698370334636488f8486223a489c23f12250e4e11f839292cf003c60d462b877618aa463c71912cd1f7628288c686af090c1ab420383f6080a2fdc5450bf514de3ee853687e300141f8476d8c2a185c3b6487d812e21f2669c30f0f364062643c87f1c89288e06c94e485d308141068a22838330dc0e181c11c6d0b9e17482e690fb00e443e4c55802244d2178c2f118aa0bba1f9c3f31a2530de7669047037e399a176c12d05d919767a9929b20a10bb6a47865d05d92f9e26695a8830306040c28d86914b161433c94f09123393c83842d784a6301c16b431197022da41d68b62861f22944e1830f11223a62187c311061e3a9a452c8a5190e3d6418e8e9695eb00eca1849c5938a49fc18883151ec1271693f8af51ea5)) (q (ReplayFast.packedGroup 6 0x56cc81b402d873a02cc14f94a3206649cc00d800f005a0e7481f823f08420b3431b83f5206e338c0818423093640d2210c5b7070209a21fac64501e900b6059823f00da0afc162927329461a24819903b084a00b404b8095206a3fe467a902b19c6517c7188b70805b006c028800f01fe02cc7a4803301721ce42cb802d00fe08b40bf88431d950e762db835f8c8e564a168c1032376500cb1042a98c0e0272146c28d07760ee4573428d94e60edc53c41d3908a310a0ddc7ad078101ae33a8cdd22424252027c60f24e10116022829d008a1b640ea81db019a0e8c9eb862d03ba461c06280d301b2108452c882d0e2622cc8c486f500d615e40dd82cd0902067402782b5122506ee02286d903ba0e8c06680d9105a21740ea81db27ae18b42978e25057a57fc64e86891966163c55584ff221901ae02283a3019a0364416885d0e2603140698421024e171c2da804f1c4a0af4aff8c9d0d1213dc555404f8dd2013c199868b06f23ca42798e8d18c5013e344840e808b01142d2857b11661a840e9804f073a5222027c08d03a61a4402285a5230e572414f84210746013c0358019051606ec166406b905a169414f857b11661a8489293e90322452437a857d000a0a5415e82af00d64fc4b2195ed12ce1a241af8af9112101ae02786d90a5e01ac24e834306660cc434482f5134d074e02285a5053e15ec2bc88b30d42449437d91872b924fa436c819108420e8c00281d903a60b441fd828d059a4524145819d067e0aa2146c0450b4a0a7c2bd88b30d42449436c81d90347007408c4045834610841d180050e2601142fe8d93071a0fd42e386e927ae196472f869f05190fd61d1801d2792001402285fd071a10846c98713074608b4345801d057e00940d1828d0b0a46c431a428d800a11241a392070b6a1e1c283912109e101160d1829f008a0b44146822d11661a8434e912502310b4615e95ff0f5222cc666869d05290a361d193d7008a0a7c0d18421000a0b3414682b3071a0b442da82a9853e0a2c158871323220e8c00295c90db24fa4416852f093a0bdc15486c70a0e13dc6644045874600749eb81a3008a00746d786d883470e8c2a581e70a920fd421f852f089e068c00e95d718520a7c9f4849d91660644350869b090a20b43388b7f16f6516c4db41a3887e079c2a583a31852108402787130d220fd4002849d045a48440d184a11b611276210849d0d0612ca24ec54b053e113c348849c89671c4c2a480050d1222cc6d8869b0b6a103a24ec4210746001471282cd051a0abc7228e8d105a31fa227c42107460ccc6c98191053e0d8c348854b0e2657fc79388bd0d121a0c6a485b5105a243427b891e88870074046443f84123342210c5a708424e8cb13854a8843036406987c8882f0b04939440fa9962eba201c71f08190fbeacd8dbb04e63ac21d1c60506b70014493434d80ee269213cc5a7024d096e01c93b52901093e2d08315049d09561f788da841f3f5479183091f5907de8fc81ca82a7054c02741f1869a258a0e7c57d0af2510a0d9c1e926ae4c520d6c0050c92169c2da8729054e23342738417188232b20c5c2891e3105ee0cd922082e313a448582dd02b7145c601411f8e12198408f92cc826320040fa924a823f07d40f881f702f504461bb83e0811750b45df402d803a207a014cca91d16056a013c85108d2466416e401d9dea009c00e948d2762103c04580450592575c9bb82c506663a34014801d26ee0b14013948d2762103c045804506663a342da93b3181d00a67288250804f007415f8bd4803b0444164801d004e00b40028029261e045c37486c720d6094472c41178702011a014c02905ee009c08b95f502e212cc97e8566822f045c00e86c6822f00a417b8027022e044409088591e3a0fec3d384b3026254142b84029a4020074013811f005a4ddc088811303163c9c85081ad05920afc14f827b0896250c62684210cba06cc0e780291e4209545cf41cfa53639a482c83d7209d06ce5a8848d169d06b63338482831700740368aeb16b20b145b48279057e2ce208fc11f004e4ddc00287130b4a0b2404e81338bfa084a08fc01d1a9500b600e802d0cea047a016c2bf24ee0d8c013801d0d161c6c57c802d212a016c8fa8332823f0b1457c40af919a396a013c11702260afc93b82c5004e0b243448a59292e571cadf84f3003a04440578295023e04cc97e830f18ba28a45b48b8103162a5a099c3cf06560ccc3b38397067d047e57c8767005902be08982c914b200740138087053d00b669b8b0b14220dcc57540278222009caca8482804f009c1648a59292e044c15f95bd005a1da435092c2805b009c34286d2804f0b2434486e92b8e56fc00e9377022216941628cc5004e0f4409193bf1d1a4bf412d40278592044c15f85a5024e190c16285eb0d021a243b487870d422fbc4e28027008a20fc4918402804f27140f3833307e62a5a00ec43f02661a1400e860f26ee044c23486110359007609982c90d022964a4b843f26ee044c00e88511c06141c278820f0ed20afc711401d82660b2434286810d121ba4a4b95c72b7e13cc057843f26ee044c3218cd5058a0afc199830f004e119c35b8435106645e43ef801d2ae1009e164868914b20c3c1998299058a1a1434086e90c8633542d2812709e614bc22b81cf066a) (ReplayFast.packedGroup 6 0x14cc5ed456b8e1a08a4b0f880110424dac15e8b4c890f27fc243849317f115669ca809c8a9f14bc23586968a9700cc01e8d868a930e0c166452d9306126452e41eb84524a5c0f5452589322efa28dc99b092a0a6a168c2d10e1e1c2c5fa42d197921c1c5e5425f95162b72057c01f19d101767868ea70886364402e8efb0a5a55e413982771d6e152476f405d888636442d3851b1e1a017478b842d1d4e153c2e395c50b6a02bc4d1810305a102be07f87f480bb3c342d3851b0d0a1a0402e95d71e0101763448edf04be110c6c885a700aa108c0578f0300ba0b46a1d8e4084bf110c6c885a70a3609d42a540af888636449d184551c82040c21180550a3631d4b1082d10e5a3afc38f877d015e09e475b40afa832149412f8471066e0a8401685e7015d153e2218d910b4e146c139854b824e3ada29dc0972b9621842e6825b0a76307a02ec097005e040c02e94988a37152c3238f1b0886364416486370a3639040178ea710ce09343bc87750e7e459c78693e5020606dc2fa86af058e2124778451b8a36191c78d85cf0a96110c6c886370fde3a9a2a5c4431b22152c76f82771d4d152e2218d910a923adc1398ea68a931524160854a8a9316dc134834b005a156478d86470532153c2a48ebe8ab315642db8269069600b419a92730036528c7808be7047e110c6c88c750c8a192432b8f0d08463a9c2b380330b3a45843b887790f2e1f144ec91bf1e263bec2d38e608a9731d415b82af1d7e153c1c3854b0a9200b22a7c5b70a9e564c78d454f8a9e1566a5185f9024e110c6c88f010b4e3bec20f86892bea1be478b454f8bd6110c6c882a1055e3afc2e78ea70066219c14191370ee2458417b8127039e159a2a5c34b1016006c34387628a930e24778452d8852110c6c8451f91ca112a28dc2971d7d13d6081842d0e5d07be0f788c089e3094c6038cb500c2019445744eb98d213646a14409892a557202ed13f0e3e0154239805d081113a68ec8e3f2bc6357a250c1dd0db1127638c868a893704bc9c140a1893602840ee86f307a60f3414e93d1125d028625080b3093a048c24d80a118f9044e6a184d31a79028660386fb079e1bcc1e693d701fe044c066829d0da22c1c6798cfd01423032250c49b079e0f349eb8113019a0344250449d893a12ce068929c89430444567449da7ae126e9cd86f3053a126c09086ff0166048c63e89110d16010424e87c70ef6458417b9372893b305c2668d43084e46fa24dcc0704a6110c9cd844f8d12019a224c2c9011910e64c7904b208e1af482444218e0e1c3c1df43f58d0223821d5c2b32b7903a616480e914190e366f283091b9107c62e981f0869f00e465c40e9962603a458642e585ca22921a0c6f50dda15645f342658dda0d3c42b413d8e360e0449c4111827a04441d582648223044452042358c0a2ea2088c13d04ca0eac5d6813d04ca08642818711243a201c3dd81112b8104f609e899913fa08d409e899913fa2ae42818aaf04460b245d8870f06820d8c1bf8aa12b82058c088807b0ea908d615f838c827b04f442f83a32b822abc11a837713f908d65578bb1154e04f442f83b1113a500411a8ac48763125c55c42358e261edc41087b90f5e08d431d8a890bd6120436c8475086a14bc9938ac6875301ec111870f2b8604421c6ca89027a217c557838d0db234c429784f32b820ddca16438d844604f442f85eb0c0a2ec430d956f06ee57021a0caa506822a9c1d48a9686830eac1da8b6284cb04f442f800504ca22cc36a860b0bfa0e341a08d0d07a62e4c6034265827a217c34f8bc704ca2f14557821f027a217c3898ba70a9e515c302958484cb04f442f8bb9155e087c34d8713000a153c27f860524e211245d89585013a16dca6294bf0ffe29245c78751267e570209ec13d2a622aba09ec3b90b5902de8b987790e7e1dc489f80390b9a025c21c925f017a1424a04408384ca13a2028c1030fb100b60168fb9088637447a48273206e014481884292af101469cd805108863742028cecb206e00b47dc8f4904e6014c04183f5005a3ee40298f4904e63b2c81b813d206a014481e845f0761014676583f5027a40d41f6802d1f72014c7a48273007a40dc11b95ef1cca040c04b81bf00a202da09ec02d1f723d24139903708a6115409e43f5805a3ee40298f4904e63b2c81b93a3010740c421485a30106052465f43b19cca040c03942038c8e175209ec4511cca40fc81e810310e901ce1f6803d046e025c43180518e6e1ce439f871d0b2e1de409e402d9e9200b415082af1ff216dc16082bd2b2640fc0288dd1040639941d88279206201cc344903b085651ea039d02b0b9e3d242ce901f20320cac13b80730bee2bac06c828c876316dc01682c12b2640fc0288dd120563d2401982af1ff2173c2ce82a10f7e1f1c3e191370ef6459c141916107623222101c3f50059014601682bf011900b6028802d1cca49cc00d8331088e5392028cf49005a399414e903f0b3a528c819927300c20194028800f24ee37442db8269047e336c1408689070240ec212902b04060b343228bd113de24d2101cf4919b603fc44582031d96159c392402da4ee3744016927300ca16dc134837f050100b67a4839d207e16742109273294600b40289033203e09dc81b810308461cba210c39d207e0fd615082af1ff2))) (q (q (ReplayFast.packedGroup 6 0x5846c18bb31159045e1938687026a045c14b812d04ca0d2c1d591b1059a0e043749122869701cc3228854826b01cc14482b31b05045e039801d008e485c08b83e3026a156a10ec21d14910b4e5148365146d0a4673d880884df18645e1426b80260bac633421188f611a20f2c4cd099e01720d6c319007a1eaa050c82f0142109420e8de68143420c2158de88103189c9998e528007079477085a7287607947708e3900064ddc6bf40039dce01cc03680811dde3a6400195cb15a209dc76685f903ca3b840508ee30a22048413591d90d1206b4b2a40a19d32020477780032b9609dc766806d15a245cc05082111d75028602a83eb020602047778e990006572c13b8ecd22e60bdc0368ad10072173c8f195b301420e1c150826f1d85084615791f10696159a001c7790e7e02047778ee723763aec74c91770012167401c93b91dca040c00193e50ee21f9c0f28ee10b4e084427a872f1dd6108c77185b52412192c9e581e51dc24dc49bc84db1dd2129c29c93a308a23bb2108c06d03ca3b842d38e99000a09dc5688ecd04f21a0c429858d096107960f284431afd07960f28e988413134c02e41e583ca10a477341e583ca55e413b8ecc83cb1a241fc8d5a83c3107ca9141218b4e575a040cee701023b8432385a5013a3b3474c95d71dc6049c20d88ed1d550206773864726ee35fc2d481271d56014c56893951c72048474c803302060204398873b069e0a6475d4121a6ee0482091c04f02d504866bf82031dc6108c773411d945e0ee44fa40a38c4e179c95d408985120a44ade407382460b4c8cf82d30246022405181e504120f340f0807317fe30841e78451182604841eb4073879a02241008073024602242d387030422452408e966718710476108870303ca452403981231876028c603827308460472039c0a300e61674603827300a60f341698123041244540f280890b4e1c0c10881032b960f3c39793b908a2108c8a091492cca3482039c1e10246312460380a304e6014c1e6820903ca022408183cf08ba114463980731a690f3e9d18088879b02249d193d707a60f3c091864712d211aa0f2c0a307a60f340f282cd0c6e082460382d3182a09cc0918c3d2b961dd48b380330b3a02241e893a3011211448b88d2c87a330f4ae587790e7e34f429d8d2d079e0f4c6588ca5198d08269cd8088840311449d141e59a82078632393d681470784169812301120f3c1008209079a30ac64f80a3190a013c4cd843f282207920f0c2d3024602242d38c0704721c0c1088c91273645040f08c4f222a30ac602800f2292323c9e1805327e20f442398c8c87a30fb404b941685a74ddc04441e187a60f3c65881230112169c60382010412589c9d18c2b0146301463d8c4f222a114402993c303c2326c42d8418824757bc044412198020c64606411388a21982050c88905a61062044c0890142301c12981130e7a4f22089c2c9011a019a044c12301121a2409084cd194102260508c07079e0f441e68089189630cc6168c2f0612044c618832b066e2a3c5aa8b53075a01145ae41138112028462581230d12133409040898142048c60383cf0e0608441e883d3079a13ac6368113003a1cf4323829f196211a48a4929b1726457464a8d0706562bac5bd89b716b2022459c411389d6044c0918c0704a6019c1e883cf18da29bc3cc87790e7e1dc43cb8c0d1816308c60383d3079a322c2608c1927420cac6048337166251345aa8b5b227a000a275c11302461d14275868902411d161e6804689d7133461141138246301c028827300da1c0cabc8cb702423044089878f09d613840978d270bcd1cf61e983cd003a0b32051c7e51921028605980a101451ce66298cb28e6b16dc69f472d847e0c9431488a517451c963878b988c3f2954280861e8e3f581c03c807b13091bfe1648a168dfb14549f446fb9be611446f544bf8b9a025c40992c70f1902be6f88e2d0d7e38aa00fc0af003e135c25f91088de72344469890f09aa443a377d609132d1b0636081c329061cf41e046ed8dda10a46cb46ed98b6361a03fc103005e1cd43a0807f001245da2eec6bf0b32173c2ee88110d9744dc3cb86ca8da710a441446cb8c9e31622a5c3eb0d950d461a888f88063152c74f80311b411b1e27b86f88d6302c495146ab8c360ab2338c37f2129198646487c90022004c6a7416182c2231229dc59d0a750eae2f083aa8cbb166c8b8417b8a7205ea2dfc6ff0b7d18e62d396668b1f14f42c740b58c1e02d2132c6fd04c90436030810c807f0fe401f41ab83562d7a1cbc01d165104d609a83968c6b1804675439b8932290a173cbfd23e1090e12182e6802b00541cd462d8f1623fa308c2f70ce106be00281ae8bef0f545f945e9a1aa2ed22f3c5b51c69167e0028db08a1b1a4c299850c8623167c18845ad8a8e228a220c2a7088217a22cbcb731066123c3a2458f844a140483a456b95a656e21efcad514e6281c577861b04324a8a146c28d162a2bc41da8a808383070461b8e6f037a3b6a05ac23507be15ac302860b0e2601142e386e9022202d49df8d5887bf15ac1ef89552c0e165a1efc56b177218145ee870f008a2ae410e83df0f6e20842f5858e8b2f02346e9458f97ba18e430d82bf169915ae16382c513aa17ac5ee8ba9105a15ac14e852f0a7e2ae471287d117be) (ReplayFast.packedGroup 6 0x1b43108e0c841739b47aa906b0206419c431873f0ef2082c2d0907a907f046c945482fa0d6377c7aa8033105e0a5c14e90451ffe41e483d87f90d7e1dd48b38c88905f377c73681031eaa20fc090905f00aa1884128907b105e355a41fc83f10aa39b241fd06b0c8e41e441f90671bbe00bc31b8103188e16747aa483fa0d6191c83c82c90c6e18846ef810313aa114465590768fdf238c3dfc2c10c92191472191f08c43377c3df800510ae39b4017906b0846040c82f81210c6e188432390790582528c7aa88e30b3a52cc3f78c471ffe172483388c719611efe6ef9055083e20fc3df905e90af377c42a8e3b20a92156128943a907f094420f95d720bd20be09388e28eb31afc92f857512c10ca62f5894e832b19c40b98195065255a2330c065082e1d6410681fd105e05dc28382790cc215f4093482f80ca210240fc48313711d662db806524e6474c094820d03fa08fc1609593053e00ac3ac438d871a3662406ca4914ce26146778a60869b581c38f834d142117062e09542901735ec04780028fe726cc5b68c3516691f9e8eb84188fcb5844b0b478f859204822e9c631288227120abc2f70f1e0c3a095c157025204ac2e993de86330c6418d805c8aff08b42bf4701a6661c023cad09b0d7a426223ed64108f905b65098a0f140a285411d816d141118b61dc88ca88e71e5440641c19daa18b476785a7038250ec71b41c1838235f431693771d9d07063f28edd1d2e11cc769862d1d9e040c0598ecd0fce1de439f80bb040207023f3c02f22da0172239c7e51dba3a5c081802f0c5a3b3c2ce8c472bfa18dc23981211da11f963168ecf1d2e191c2d381271d5209cc02e85a117f60a6475c462d888635f4214862c8a6b02542d185348c5b3a5c7668c8b00b900d601d80350082359a255c4ab13862562255cd9928e235da0a6c4ab029a27ea2e0c62d0852383a1c9c5c100d20e4a3c8d0ff0d7e44021abc5b70b4a0d5a149c6450c9200141b185c30b8a1f942c6829305821e4417385398c8a00142c686490a7222141a5479186c60b1c16094f11d190a4e32280050fca163432482dd0b8a170c1b187e705821e444a5829325691e462e18363008a191c32486450b8a1f9400282dd077a1f9c3f982c1232e003c00c86470f220a7a3f9c2df0eaa337414f47e78fca0d8c32280050b1a192449182dc8fcb0b24046864906c61bd433a82c705823a344fb80670fc74e6c19947df82ca533a1d8c7e70fca2b243f183b10fbd1f8e4fe82250fc61f9c3f28ac90e1a531415e91cd15111f9e3f287e71a522ae23f3caaf0fc627f41fb837714f91f961638ab90fc62abc1648999058229f4544807905b51f8e55c850513f90e3e1c784d48fbf0b144cc4731845236320a6c145029a289a255c14502922a5202dc4ab235a1cc400d816f2b460d8202cc05900b61cf23eccb0918ee482a3e8ca0b06da2bca3e5d5130b25198633081e28f87561cab88bc8879300641e442e784d20b9c4a547bf9a76019a310c6270c411ede75184d91f29188ea7184ed041a591a09cc0050272537c31184e28f571af4361908e8c5b430c85a84231c0d148671086bd1c3d138e316872f09ea14ac2718520814f029c0da47a1809204b416b9572881310242cb43af9cee1e8453c83af15fd1e861da87a085d7008417582948f4f2aec4cb4325800a0c923ccc88f18cd09b62eb826c8f230ccc22383788de7243c46886f304123c523c7c1f10acd1e2e0028346841700cc105433782b24eaa17dc59523f9098619b82fb04c11e2633a83788f0f0abc658476f8d2242521b3c01d045a0334002876f058a28f41b3476f8ede0afc066822d1c621ce23b7c363019a2bda392ca5f06ee2f02337c2c9172a0b241bb836b1471077e14b8cf903bd19963078ba88c3b07d4181449d8dd219bc24e448980864fc21bac619091249f20c6c07b06ea06321a8c6ab23461c9200fc351003e3c4402e430b86161994184861c86a3007c674805d097a3c3a039c07306a11da603988a08ecf01cc4b640a780e6029a0adc07302b5009e0398026810701cc041476380e629120f8c07303e11d66039895e8eaf01cc614475580e622b23a9c0731e551d160398a3a848301cc120473d80e629da328c0730ca11cee03989148adb01cc2b6462d80e618b2398c07312651cbe03988fe8e5301cc5f4472780e636ca381c07311f919ae0398a328bbf01cc2ef466180e6237a32cc07311d5195e03988cc8c0301cc5e845fb80e624922ebc0730fc50e4e03983928ba701cc445419d80e606722c0c0730bf5010e03980428adf01cc393455b80e6160229dc0730ea514e6039879089eb01cc3c444eb80e61dba26ac0730ed1133e0398762894f01cc3ab409f80e6027a21fc0730e5110de03985d6884b01cc335441980e619621fec0730cad0fee03985d2826f01cc09b433f80e60cfa1f5c0730add0fa6039843687a701cc1fd42dd80e60b7210ac07304290f4624c9570838b0f4445881c487a312540e243cf80e607445a381d70085082626a8208879b47e41b2c07329ea1ca2181c221254906060c0951c84cb0c0c182805c83f7180430383fc82c3292403a8b0a826b0fa45f7411780e60584096832704ca0d2c1d58687026a045c0fd81fd07c60b34450808e822f045c0b0c0730d0e0c9c21b8d830d4201cc193812d04ca)) (q (ReplayFast.packedGroup 6 0x12406c83fe802b1a24002828500521a240ee8015025257bc37481f6802b1a0c02481d703a200a434481dd042a0f3c00a81d703a20854002804902a20e2c1a282cc879f16148fe939b03950a16289800503ae0124afa809f2caa0f3c6544015870a043400a40298d12012414280290d120a1400280490ce634cc1e794d6850b0124a20800503ae0a1427587a9058e0e1433a85890b860432142c2c903a2075c1f58689088a0a740e881d7050a4a7438186c6850b128400281dd00920a1469983ce850b0bdcaf883ff050a333a222c151144511062f48522860b0c142ee43c98396246c00f430380ee0c0c3a58432830f0ddc0c343ab89f21f7a039c20500e50ea611c854a82b71bac0ad439b86ee0ea2056c6570159087600783c88433086410e426b804209aa1cac64507550e4e63c8d24867f0014220411f892a047a0c3c223030d0c5e114839a82b71bdc0ad42ff8ec6522217ec2ff062e3a5216dc05d005a0bf4185425989b20702123c05923e903c67058b16808709641648247026a0b6c0d480f12c8a02142229111045a010c2978769067e004c09480cd0afd0cfe5ce833e81e314bc123825905b606a437b80f10a510cfe116855b2cad03c6116813501e204dc29780cd2cae23d4002833e85b714fc1d84259848e14bc41682590d3e1c5430286d084b3096424a82858a7a2f7a12cc53d13cd091e12c82c9048e124c35a4259848e125429889e2848f14c45ed4235aa2219f433c8536834f0c0c07182bd15c1040650b89a900ee2c7207dc7e52c2a2ba2064c7092695008e11a8023267a20945248a6907620ee416d8a672306124c52a402385b6008c0d38d0a804708d45348825149203ec01183ad14820a2450f80c9184a0b6c53383c52c3e473c0808984834f0b6c0608d1a81f703244128a4905b6299c9439183130a342c060c22d01e203340d14023846a29a429e80fb045a0304011882514920b6c5338705105e2982080c367142103ee0608825184a292411a8a6905b6299c4c28d1b01924a1cadb83c5076e186c5148a1f0f022be2064c2350a7a29a2060c5eb053e008e4128a4905b6299c11a8a690e0e225c44d80b3004617b406689851a360304064924f25064a1c5f287b90f62287c34c86b301ba07cc07080df0e921e9471f89eb020e111c520810100060e549a8883f050903260598023046a29a416d80cd018203144128a49076e0eb45148a41034e4a9c97d839f089a0b8412c40c1930a209411a8a6905b6299c530880d25b61b0c8724023904a292411a8a6905b6299c0118a610a7a1c12011c0b305b6299c0608a1f004603344c240c181f618cc71f8247045a032406083932c89091e71f80fb048e111e069844703ae13aa123c2db1a3620d45148247104a292411a8699078a0d8c199424785b6346c4c28825149208d45348a6713d629044138246906b0b6c4c288251492299c11a8a69076e14f49434825858a08d453482db130a299c15e92c1143d0cfea4b833e8f0308d453483ad077229041d88375834e0b8441a423594aa1e0452482db14ce08d41b18d54846b08d445986a10db214bc3c08a49008a34c408884f3241508d616d8a6714aa1c4c3c08a49113217ac022860b0bfa08d41d882132b2a049c26a821d0d1a1a84520811119b20dd4ab6827b14c2186c71f8a1e8f032844412836305b6299c1c082c5069a28dc4c282bd143e038c3c048259c4a0ec416d8a672b5a261499182bd143d0b6e16382c9069a29545248985113213fc24a9571104a0b6c1498af9143e044433a86290b19215e02a935a90ab4044ada48098b42167488145239c02148c70342d3892a2efa148c80905220b4a421c92b16ce2ddc6698b3685bf240416f45e18bc217941f447d191761f4457f483b85120a7a3dec7bd008200e473a47bd9e4a3dba347c2bf046500d601a876b1b3a00bc724446788ce1a3c234403f807e20ec9bb911487b3089c1ec87b90e923fc43de8b3a907733ec72480371d3520be00e91b08b6710b421490cc87e319b438986f50b660fc21b2c365095d072641692bb03911d9e00984f48ea71c2c41d89288e2f528c2dd84828e030c3c199892a87cf1c0414f4063a6f61614a4d937900c61cf21efc5b509c24de4208801b23f215f432d964109a90d7e2da949a830354740c0897082670f9c0ff81330c861754241413393ba169409383e703fa42542218e250e2e17ac099959308321a8415e8f2912460f7c3a982f8826713cc38b85a5000a04ca05bcad3073a2b4c13b8df5105e0d7c6f38df7062a13643b38003098237cc3748def025e02da417c2771bea2b4c1af86371bee0c546f3804115da362c44f963b1b851fbe2698df2816f1aec3b8913f166612bc6f58509016e4ebc6b582971b851f1e26c800286bf4e8c6fb831506be57bc6b5435f8b6e1f1c1af8df48f8f45cc3ba91670f8e37cc2288deb07ae37b23e3c5a7228a58da3b3c4d31bed18865698d231ba514d60fe820d22421d9a128c8951ec1082e5718511297d048e84a8e8c80ff023c0a681c080a301442218dde80a30144af7905520d610a403682511c1a238c3f7812680a301fc3238f551cda09440938fc120d6082c028812320a901fe036882f20f23d54736802f00da415442a88e30c4246fc72a87c705ee1d04835853500fe4f947ff81b70286474c42181c090ab) (q (ReplayFast.packedGroup 6 0x4342d286d901ea01142fc8cff06620d6c11f8545046608541e980a7053e031c1c9406981b601a40aa40db8afa03d42d28191192613e42db810d008a036c179872900361a3c93940db8b4a324c39a82c1026501a603485a5057e15f407a8191192613e4022823280d3073c2fc85a5055e0a7c15f82c10afa03d40c88c9309f216dc08686d90b4e01140da83d3026e036c2b3845900d203e44dc8c83024a36ea0dac09f042a064427d81b482ab15f407a85a50322324c27c85b7008a49cc8f8801b00ca0bcc1ae81550e8a13ee34f88f282ab169464991f10afa03d4939801b05e601941ae83630af6006414a829f001e06442db810d2946120c27c86d90a5e01a4022811502aa159c204859089f316dc02282bd172e49cc8f88745003601941f1930a89970af41be91f086b70d6c1958331008a036c2d286d901ea15ec11f84cb09e30abca72829e899749cc00c84f1258508fe2fc823e86b703d467f85a5192615f402280db05e60d6c265866c847f16dc08682bf0e7a49ca06dc5a50026008400d927323a60afc06d829e81eb169445a4069874609e422183a301ea476489394a300d214440bb8a590db204cc3449655274a1f4a07ac3a30e2608fc27b86890d02132c27d800f0036064445984f901ea1a8432c873489f749cc27cc3a309ee13ae344813289971a2402283331b4a49cc099c2bf026511de93984a1003221421c7c005071d0bd617a8330886f001430043d589b21bb21ddd6010fed07b62838050826308a424a81ed02621f721dac0b325090e5e0028391072d0ece1bb8024875f1b74372863e86d3027420043438756558c2859266864b4e542d4937d2cc50c2e270830a85cb07948e242a9948e195451f4235919e1d5448b41f79ade070c70e40e987c608ca04ec647013a03a422e875681d303a42658383013a4ddc2ac823503ee0e1c14c82a910ba0bf431842a981f635bc70e8ded1b4238846e380390d8107de07484cb07060e04343809d26ee1ba43449593086e08d433280870fce16b415e8611155603ec70d8e1d0a0a07da152c015011d08d611a863501d20aa4303845302ca277211ac0e90c8e20b2074c2e5058a08d402382c9013a11742ac8e3126ba548415f95690c1e114c31a83630bd61a242ea8279187e583ca9282a5004a02c411d956f01d10a965db910d09f61ae415283b90dad0b961628235008e0b2404e845d0ab238c49ae860f08a603fc2ea95c504f254943fa8267228e121c2a092f284cf2eec8a383b9090d08d61648ba881e303c40e3c2c9164904ce02280b511661b64350871308ea24bc36284f30a5e1ba415e86af038e0ccc3808235011a04ca11ac2bd054209e4157829f08b2208c2888c8311721704546900d29761e1464441c78a5e1b1415e800500b2481c0e382af053e0cf406b80c70a22220c28341c789e604cc6c78922826734444958f29075e389a05ac0450e261754ac984190d42110c099860f009e044444f80b4834f148470e41a3a3e21c6417283250de1018613380610e2d05962ea847c82c71c6c1094101a94a20a2012c165142e040457d8163004a2bbc1b49414820305940128aef142e163c40387bb26762c4c08083bb193a29fa080ca1702ca0094577858f100e1eec99d8b13193a202a012c165004a040453f8a172bfe4cd4589417b81a603141a14025820229fc0b2802502f62c4c1d68b0503460dd416641a3942e068c2818b1c8347285c57d817b02ca2c4c385802513524b5c58e417b820257fc53f410182ca00944d48a17044205140bd83b907662c4c582863d29522bec2c781630ffe1d44080818882f7285c01289a908ee2c720b2c16516262cbc0228a7f142e05ec57783b5101505ee0b28b13165e011453f8a1729523acc3cf8b0506c608d47a04165965e011453f853f295200944d48a1704422c7412f8563225e069a012c025058a2c4a012c3d50dfe1c44280802506c60dcc7a08aef02f629fc759921d160a1ffc3fd94d10fd61fb40b28b2a82f71bfc012837315de001411680cd0722068a012c17b0a7a14fc298802482f7071c37f41658dfe059438883d50fe23acc0bd923915de2c1459685871e8100965978a7f004a2cb21bcc00f0032098c1bc405980b2485a25cc6190e1a4c4a250d4a30101113600286830b19111624a84931315104e4a08906882335dc26c8daa87430e849384401824e3ca21d0c29d080216e415f82c50822114ca92829d080216e422e8b1b2ad2183c2ff85a9053217ac15f82c52c4e0fcc2798005059254842838db70742104c2aa8ab5158229fc5548acd06ee530a209c2c90aaa2802208c45d1636548422995250b5217ac164962703020fcc50089fb09fe1552200c5a9080216a414e82c5059203fcab4812714b253f402790952ba259140438b1b07ff451c43d87f51776121c1dc95b885df21a417743eb85ee34421e7cda506650c2e20884130b0a58a217ec12d265d0b6e18582db062a0bf21d5d26f296a49921a3c2c9058a0eac53f86ff16260f3c1a38b2e879f2c4c53f860f295248b445a959087570b1429784930756183c3ec88b516010eae162852f06890d1e1dc9334868b29ec3ec414b8932052c0fa84b885db07d40a5417b82f61b8c1d54285868e13520fbc9f50a8228ba0a8c795213900a664e811705d9005602480152bfe1a2465481dd0396) (ReplayFast.packedGroup 6 0x47c400d8065066609e414086750695002e019800100fa3ca493991f100ca00c404d800b19ae410a04dc93f20dd00c62d3864706d1002e04c833310ba16640188d871b8e36842e7800b1b9e26ec6ca403181320ccc42e8031013634ac4dd828081371afc2cc916104ee1dd472b8ffc81333e34710827720e101f6000809d03d500f62688e9e80674ddc000d0c31ede00cc82883150002401c14c8297210a00f48604033813a430401990c30002401c7b78297210a00f673a87bd0eb100ce8618001200e3dbc18f8cdf022e3bca004c63722d10006842800900024304002803300521b5435080450c1e0442019c6af218602748288f6f0d9e1b342218dfd006609dc127864b0c9a0a1485d82fb01f9002600090c100120a7473a40098002430401e8f6f218658d43bc873f007201f468b8457001101f600090c1007a3dbc86196350ef21cfc3b8913f007242dc1e190bf0eae025405980bd275e06dc2848466807b000432390c08013520c85f40019ede092c842800920a20c3486185cf0b3a099489b8287000245846ae87748017193c9e686cb256500260048dfd065200f400a8a62801342147b7824b00661674073905104ee09343b8913700fa173c141861b0eee1eb43cb877d007a026c73a8d09061a1084004902d025a41447b7830d0066167413b824d0eee1eb486180f50d7e0f040db911680130c341438099001600241418c5905b2098419c865308e60ab207ad0511ede0c34019859d04ee09343bb87ad21861afc1e081b70689039e7b78033007a173c2ce908501ce0bdc1939161205a430c365877081cf430c01e809b1cea421400a80491ede00cc2e787f906361dc436591332059026e7b7803304964e1c89b87710136430a03ecf6f0066173c03e90c281371fe4842407d9ede01f409b831b210901f635f9084807b092c2e78f6f0b3a3bcc01e84431bfa06b4828831301ea09dc8b087710ef21ddc3ba91370e9e1ccc3d19167270e0a1c14180090016039c04d807d029e086c1e581090e8646842f986ab06760dea0d6cef306c6092c2e78f6f0b3a430c18f93eb0ee21ddc3ba91370f5a459c14190850d7e50bc0d683bf0c3606e416141e9866a0ccc0f4424b870e0aa4183824b04f642ec199884484f7430c2628ef2849709ec73a8049060e41447b7824b04ee09c46fe94251fad0d1602490c3068a54ac85f84bd2175092e7b790c3060e414418a824b0eea459c2e7881321090d160ee80492b4d0c1e154827b1cea50f477990c305520e1c26290bb108a0dfc9cf42a9a05a0e24842427b84f623ea132c8111025096e4d086951611089650c83b7140d040e0f28e9b09a23dda02cc29d1cd23d3414c8ffb2082040c3bc873f00b1040eb1a905a80b300e404a834f29061e3407f90570382016482881031ba9077e938845d08a6118404e81df123612ac11282650b420aa490c825a8553385426b8d8484cb49c422e84531c5e017470b81bf10f90896938891b08ba35dc6d584d71b4d077e9cd927108c235d422e8d7309ae359207ed1c505ca3ad2014c2c703be428401480fd08860ccc18780fb125637f471084d91b0d077e1c183810d1200a407e8cbb03bd07de6ad830704ca0794016831d1d89077e16283830052159c07d82c708861a2407e892b05ca37f20d3d5ab19ed05c600a9116805300a41c195ff065604b4a72802907060af4163871b214205c409e859523e202340d3882d1e5208ec1a68e1a834f00a41c190a10e360cac0b88667027a0fec04686c508320b1cac988b3057a47c42ca95ff05ee03f4234846f166636948c28d6112a6277463b8cc882e300a41c182bd058e428419595ff01fa110c0b8829903be22cc26a8395230a155c1d8882d069a069a0efc3992a164ad20d3c1f71bd905c61c1844309e60af4163871b232607fc10b90a1053e17ac2d286430baa120c4ee84010d620092014c1a7058a05c407e809d0d120e0401483e3058e0af4152829f0bc2023c5ba8cf90e4e077c2348cb1150a1a9407d892b166617a46fe41df9a3226dc5ac8b7f15d62ce449e802282e305c401481a79986023a014c029011d05e608b829e82e3182480c82bd23e20b1c162863101fa19ec3448f1d08861ba412f882d011e16b490384b481fb0b1c07e809d057a05c207ec2bd01fa4e6c0b8868907020e0c0bc856703d2007a0bcc171070247c407e86d907061a249cd9377058a05e40ef8b3f034e2134139884e83bf00945038ad515e20aa4112861b0a0a27a443c86da82f30e0c162892a82e304849cd93770e360b148c981ff061e0ccc0b8813d0cce47c440f818106b505c6199830f26ee169c1a240fd86ba1a0c1c08689013a4e6c38d82c50b4e455c14f85e1058e0af41f1812103be24bc228923b10a611f4007801301fa02ac0b8817904290d769cd9377058a169c16382bd0fc60c3c1ae834589e60d14380840086bb1c6c163800514b2084a1adcf29140d0d1601282a995aa30d44ce423f8552297a079c28b01e507aeaf7829e836b195c23440a1814228d468095b9068905560fe820d02de399a09bc59d14990496072848f03d503d66fe817d1de5036e2d38ddb1ad24e8c22e84511bc63764b138d9909560f5a063c051014f018c6eb4069818e01a426580a6818f01a41ad85a50b4e03d406380d7008a569a063c29f0f0e11a2053c0690b6e))))) (q (q (q (ReplayFast.packedGroup 6 0x79c49581be82d705ac04e832f02da16a401b8833010a18bc61f41bf87e6002c53941839072251a0b6c09d12360b6a098c9b707b22da2079c92b00162d5a030d33300c102c6010801101e502564e389a306ee260a046c4d909823c1202dc44300ae3ab404a85b7021a078c37980b10d0e04c41a9930f011a0adcad0805b0036145423f83cc82631a1c0f191f110820adc00d808d0ce61cba058c6490c8a1a0c0464095a24e469ca5180952b4a07dc15f80fa812b02547038d8109a23802046c1e30de610fc16e8517081d015e129808d04e602c402b8689088604c20a7c6bf026d04c670095af18e102c6046827304a602c40988443012904c622183ef07be040e1ea85c08163023402b868903ca216494d405784a6015a04ac1e518390236046868900d9023691a81c080db040c3db8f7280af015c046844300da02541388db509b235e204ac4111b3901b6046806d18e1023613b827528ed01b6208805d84e236fa02bc1c100ba023402b405d8382007402bca6509b2347201bc037029e01742978057057e0b14098800100da0254215823b1f860b8c51a40958592199c00080250a5e1ba487e80b1010a13048788b33238901b602b809500da0b1415f805d029e0b24012852f09e602c48d89657042e05b404284d5086a1a3428c818315ae362453c41838e1e1f2c30d8a710a1e2b7a0b6c2c9029e00943099586816302c43e54131806e053c02e805700da025416482bf2ad20484ae2964504f242541fc803d2b8a0484098868509aa48ec97380130a2e0d92098c1812bea05b201bc05700da0254164814f004a017429782bf058a55a407f83630d123f0c09883f9024209e42d395c5007a3f8cafa8951187e591411d85ab016243f47f38e83006e3c1a098c2c900ae0174297814f058a0d8c3448fc3013a00943748001085643f409891c52ace130459990f0829f002c1fc805d0a5e015c03680950592296415f82c52ad203fc0de891103063ca4b1c927323e200640df814f04ee1b7c72581a1198234520dfc00b07f201b454894b88307002c1fc805d0a5e015c03682bf058a0d8c344814f085613dcb1c910c829f053c084861b078a2d0a084c1090f95053e1e2814e82130424523818313d1042611582c280bb015c0368095057e0b14164805d021206f604e85a50801042600583f908de042403d802280bb03fc02b806d012a0b141648025037a048413c85a72b8a591415f80b1187e16ac1fc803d12de3f8c130805d04ca392c0df8e9e80bb3a2402e81bf837e29e44f9822302fa0b0a132c0ff012a015c16282c9004a06f413c83f9007a04847f195c52c8a169c61f85ab057e02c413085a109ae03fc04a81bd07f200f471e83f3296109867428f8922023fa401b8f08837b015c00082c90dd206f47c481e189a63e320dec00100da168cabc8cb70d4606f40f083df153506f600084bb09a6082487b937b0b81025615f81bd2946025416280d1019a032c02b806d253a16d413094a529361a247a995a70245098606882c5057e04220dec095058a0afc068805700da4a745468108812b015c04a81bd2c720b1415f800b07f209dc068806d021213dc34494b8837b09cc13b800b00da3efc3448fed099a443204ac0d1019a0b241d882bf058a0a7456d80251616186c04a8111077222d4593409581a203348e483b080af025400084b3012a002c164801d004a35bc01e8d87057e0b1400080ff04f204842d38c3f2b8a36e47108e090b56591402b80b11b4200de01b85a118d62194a5994b10fc206f48e48b0c812b00746d08e21012a0c6c6f6409584c20fe41328e1f1ade0afc7188e211b4203fc8b988370e9a1de470880950982134c39f8dc71c32387405d8cb10a3e2d9437e81b723f64612132c2611ade368402080ff013a0a646ed8dc71bda0a8c44942618196033471084c11c321364a958d8683c303fc7c481e121b9093e86c84c121c109366e08e9e84970fe48d7421b858a086c078893084370b1401182c900f637b410d9584831b008c0c68bb9049606345dc80230a0255c2125c5010437010c905418d80460b2407f844304360d8c34484a5006a52941258b252b0a04d403d947d08e2595c3da83b10ea209342138e131ae206341eb424d9ada57f46fd424b86c6008c000824b0a06386a125c42b00f6315a10dc4430046092c8d7824d1bb601ec10d424d8496110cab48c2500460b2457c85050f864254ab880f904de2f22125c2c9088603fc09a84712a4a00d412588bf2c722c943c188872bfa3762125c2c92b0a008c1bb80f0846b124c5d0421b81fe3d4c735886520c905360a6800283d731945b341b991e20eb43e841ad8a02022a0a7c2c91b7a2efa098d2b9161504261648023162e2d345dc8bdd0c36229a07ec077026103d629a965481cf542c14a409b90f21e4203ec3852ad20d82032c4fd145d002e005803da7360002019c6bf1ac500c697691f0801700049bb800b000200c40198f28806300c47c68689007a3e1a018c00b000200cc344910d0062019413984d11fd901962688e208067169c16081268063361c74f82731d5d002e0008033001600c4008923a8063001401880650b4e214c2f0868700521a0c1f4923b052a1a84025839922f227bc19882cd070a55a411a40658b4e214c8e9834104f200641fe85e1118e4ad2018cf2923a6) (ReplayFast.packedGroup 6 0x2be463089e0814300dc00e82c92c8a135413380a08203007415f95691c620bfc1e7919681cf071c01b40d39a260cca048c585003a02447188ccb0b1655a417f82c90666564c15f80e7053d0246069801d1c62332c2be858b0b0a0afc162956905fe03fc17b8005013a0a7c65882950a5611ac04888bd0a9e04447398f670e9a429a069c585003a0afc2c58e311996034c04e829f052a55a4658857d05fe001445e950b0662537c69c40d38b0a0b240699593053d034e00e82bf1c62332c2c5956905fe0a5400895a6818b007411680cf28be38c40ce40ab81560b2416280c3019a032c3c4812700d2094c01b82c900460ec41688219017b03c4ac2807b06ee212a055c01d059255a484a82530b6e049c0868119045a08c401b963900d203c4ac284dd0046086c1cd8ca2814b19d410e94eb003a58e40aa9094813708fc4fd405582220632029d3771b36014c7b280551ed202747a581851ec210b452a845d0abd01560298f6526ee366c04d80531eca4ddc6cd85a7014a1744b138055098e000c0bf878f130502960298f651ed613247b3409b885a3d8202acf6100a63d949bb8d9b1c8e131c02a81131ec612dc7b54055805e3d7c44a95fc80a7014caf78e4680a74e8c9cd805308ba026a029cf6b2736000c05993771b363da402984511ece079c6fc86d90d7a280c344817d1e95014e9cd800326ee366c05980531ec613147b540539ed23d7c2e68e4700a64564238830b11563d82029c0531c8e3d7c04b802f0faa1f5c39080a502363cf425684db09c23d7491d800f0fa63c8c20584231ec1014e02980551e461aa47ae40a59ebe0fb43918239047a15cc7918f3d0d5212b47ae84db04a2103204dcf670006135c7b5409985620a24394408d8c8e05b2020c135000d0026046918c800f110c0808009000e02ac04740098136002c32380091e16136488140098136002c42e81310d761dd48b386370cba010400487c680830b0404d80bd2202026487789e50682029422c8aa307f9002604d80090015001e04d800b07f2191c8d7863705ee03148ca8f29176e040414b80071f1a3cd435f85cf0be220443658f43064e0932003c101052e026c0628bb70c8e465417b800b0c6e010400389e50b9e053a062c2c124e602ac2db82691b4a5692055c6470156040406980c501b2026c00580bd059218dc42e81a30d761dd48b381c32202440c0ea81db0cba43bc551856f013602644f285bf07f9070e04d800b015607840e187c683c3026c00586470156136478541c38136002c055885d0346002635d877522ce00220d1c0ab0263026c126800a8203026c0d1800a8157026c00581a3052602f40ee801520d9026e04d8647015604043228649026257bc2fd829f037700142f0835882630b1c08083630136217405e8b56820302ac08084f307f2026c16482c110ba0ccc4ce8ae915aa038c1818a0682034ddc04d818110ba0ccc50340ab8002026c17281a30746320c34482c706660a3406c89ec8137026c09880aa813706ec0988647020246bc22180010136205c40c87c50ef61dfc7c68da11052130454683df1f09026e32382c90c6e19742fa809b067a3bfa0ddc6470202110c09880011f16440cabc94bb09820f7c87a410182620004024864702023e2c87d9579094a10749de90de820304c4000859b03760774164833d009218dc0e1865d102e20643e2877b0efe298c00081011b41070e7bf90e92af232dc20e8e11277a435a0ddc1310002012405e8f8921f255e465b841d1c3a4ef486e413187f200f205ec131000257bc05e41318c8e082405e804903c2010431b829709a6440c80a85d31b1502f60278449026e04c4323852f013618dc05e8f8d2206068c0058d9e826f00e40178da0817b04c4323852f013618dc09b80bd0e821cfc40c877909a658dc00582491f1504de02786470c6e070c628909b0346002c2f140bd8262191c14f82c1009e4eac05e8091026e0e1c0f28f610376078a0f2c1310c8e18dc0d1880922c2002c3bb8d9f0f5a0f0484d41378c8e18dc25882951efe43b42e4813683c7013c32386370eee2054b1a91691f1504c6323829f026227120a8d2a7266e154a04dc09b02a1068e1fc80aa8263217408b863081570b0422482c90c8e02ac8f880670d1204c42348023069a36e470d850312ad04c622480ab23e2019c00289ef19620f6a055c5c50e32170c002867501560d8c344838106fe14ec1fe89ef077a19fc1ed86450c8e0b24258875508d2028c318834d062204c2055c6750892019c055927300360d2c224806724e600642e280ab03460b8495a83da815700c4033404f809e02ac741404f809e0f7c0f4404f9cfa392c0f1804f0d123a2473581e5088635ba0f2c41f10ad078e22180ab1ade078c735817d1c7a392c73581e51d0507a6763804e83cb3a2418a8277009e0fe42698ef91d0a018c73e841f197d078e05586891d0502ae74484cd009f3a240278e83007a134471e404f9c963a2473a804f1d024e6c2628e3c809f39d49cd8e89001638f443b8771170e1ddc02793771ade1e8c3448e6b02fa07a41bd404fa476003c9bc8e7d0f2e4e6c71e85a11cc6013c32787b31d0e135c19a8e85022639fc2e683a910823972039c073015608520dfc4450a5905b604e891b0e0105ae48d804f809e07ec9be816b272a0274197816d07f2)) (q (ReplayFast.packedGroup 6 0x21600280210d120154af7807f0d061a1c06180cb01a20fa40508085015a19ac28e8c27022a1c0a050c05501a204d401b408b8042027401b95950db222cc55180850269022601082c90d120224b1c827900fd0226010868900aa043c0658115084a0b141c280c3000a0aac33a806906c600744b9878f00b501fe00e84f7008501a601b80f101a2015602a82c9004a00dc249804280ab01a4077802100aa01c61b1805a80ab007402182c90dd20b140028055006e1e3c2d3834904ce256a02ac71300e20b1415f8021013a01541c2807f032222cc253869d05d60a7a03fc01d00420b1402a83850cea55a4164814d06c101c6010809d116901a6344802080870084164808b00420b141b180370592010c5358bbb044655ec3dc8803091a00dc09a82c904ba01a424382c5177629ac2c0930117c501a616480370b1e29aa021c01d0086595c01082c506c61c34034808900e22ab452381eb0a7e52b2038c01d008638c4b2b8069004202241b1923d0f72200c03883b113f601fc5619261157d01fe00e9657266a27ea038c02106c601a415f807f1fb201c42798021058a0e1431286f880e300841b1923d0f721d84162801d0086595ca908069011201fc2a080a102820afc23882cf00e2295405286af00420d8c91e87b90f5e1d8416280ff14b624841d594a104fa0d0a052c021013a0b2421d827f2b8a559a038c54100420d8c91e87b90ec21ed43ce87510e1a03fc07593190c56050c0f98197005e0c8419180b9046e168441e873706a223dc56c80710e39028601083632a12289a044c021058a027423c88b5117101fe010809d00fe02243f88b79116a2d82044c021013a297c45a8a3e80ff01fc7598a2680ff00841b1923d0f721d84122406980aa010e01082c506c600dc0688042804f009c13a82771d25009e6768d76804300841648121004e008400e80a101a20b1403f8037059203fc1d085a7111a1ba4ae283490fea29ac03d8de501b632bc9628486804f008400e80a101a255a4162807f059201a413c90948043007405080d12ad20b1403f82c9004201a412b90950dd216dc00b802680d3022408d4027858a01fc01b82c901560284068801d05920b1403f85c700420afcab48367011219d484a80a500d249cc27b80190d0a009a044c037092619ba010c021058a01fc00e82c9006e223407f85790b6a16c404487f514d601ec5d58dd480430b1403f8037018200843c18429084658e48264021858a01fc01b801d014203446ea8de5083613646eb81c1018a58e4010808e818300dc16480ab89260092050c2c500fe0b2401b958500464e8c05580a106da08d2050c2c500fe4e8c01b813501820ec41649585014213cc3cf40a1806e014421380a081130b2437495d7069101fe01b807f01a20224021c0430c3d022601b82c92b0a29541bb8b2480ff0b2402b8037003a001403f822d008a595c08c9503090e2eec1c880890b2d04c663781ec80ff04c402a807e829b01a4093413180aa1b7a077c055011d039e35f856a80bb039c6f2805d1b55039e7e281a6816f0f4c0b8404b853226ea01ccd9b0072379c6fb87ef0072379c6fb80ef09b2000c05b8dcb06124a6c26684c1113e012c6f840b78072379c07380b71ba637dc26c81790005040632f8b3281df00e46f38df709b2000c02481dd098254ac6f740e7813a374c05bc0b70072379c6f68df709b255e40018427113e134c2608df11be6012e0318dee807300e46fa809d1ba602dc0ef40399bee00e46f6804b0b4e0f1c6fb8003063e03ba01cc04b1ad637b42ce80392736000c9f593b901ce1bea025d3951bea012c2d38df70f92167422f84551be637ac35e914d10321dec9f5939b000501ce1578341059a0df41f183e5057216ec03940ef800635ac1eb8deb01ce08046f940e789ae37da05ec221148d0246047814c80af00a40488a5d0a022efc0d6879f0a7a015c560409194ba00a41d98bbe8117022c5f68a5d017a02741b183830121022e52e80bd06c6140429e8383011502f65bb8a5d00522efc05e808917d902f604e836301231b6429781ac81130edc99a4057808a2fb202ac089057e00841bf91f0804302240488021013a0a7c00e82bf058a55a471882ff000a178415385a700ae32c4ab3805480af001404e829f0bc20a9c2d386870d061a24073837f003a0afc16295691c620bfc01b828f116a03bc02b8acb12ae010c2ab8fd080af0074ab48e3105fe548400e85a706c600dc164802305a201ec05e805708822e9490340ef8592009e8c2802681cf027414f801d2ad238c417f8037000a178415385a701ce0d1c23740218b06022404e829f01220afc077829500420074ab48e3105fe542ca0f833081df16c42da9645013a00dc14783e9073204d4198939b10a1022604882c5003a55a471882ff000a04042bc85830b6e16d42d88e4510d2022414c91ed2c8a00dc00e82c901fe0ffa044c091020215e42c18005003a55a42db8e4510d216d4077832b06660a7c147888f009a022208dc2c9004a00dc2498a3482030b24ac9801d000a04040ca8091058a55a471882ff006e0ccc43488b525f60a9c2d380891b4a4fc48c280e70aae2fc49798acb15f21e0c6f040a1803a01444828dd48113007414f892d1c6200140ca956905fe22d414f82c5003a0b2405080890cce4614279855717e2) (ReplayFast.packedGroup 6 0x1c4c04c80f303e2129c07b8e9100e503ce0a6844306c2310c0b980739ac201ca04cc15101d20d8c29783f9011e174414f80f30132159a0a9c153005213ac0a84153826e06441c7404b8096007209ed2e1004902a632380a88247189c226411f8c8e024205ec2270179040e003815081ff005410e40f5802e474206ac5b7043102a60bc833e810f24741c6408382c2010a032c077023d015635f8c70802f191c2d295d7002e169404e8647026e0014199962700aa021c2ff81c7024e52fc221829901aa0bdc041815500ca4b9cb2796510052081437b843b074a02a40fb889e8107015404e85a50c8e049ca5f81370532005c03280050666110c27980d50bd6020c02b8d012ae9020e0eb803c802f01540438647002e05dc14c85ff0c1a01942ea8082802f015404382032c1e13bc33b801680cb207403240d5810e001414e83250886035404e80550bfe18340e382990c8e049c19980650f8203d40818457224203fa081c08700aa0a6414e80050bfe18340e383250886035404e833300ca191c09387c101ea078407fc5d525cd03d607a84ed08ae078202ac0050c8e1ba407f84a90a0e015409b80ff2bfe15441e440558c8e01540a840a997d6154414d82d480ab02742d280552c4e0cca02ac6470b4a049c09b829900aa02a422180ff010e027408184630aa203540ef80650dd2090c17741039cf2021a054c64701fe502c2ed80a90b4a049c4024055a666476402a40d581aa054a07fc087053a03fc323810302da4bc40aa41038886021c307860d0c8e0274200823b02060c94283819f1a3d040e11d896b0a0e43e207fc0870a8a115c22e854701fe1834081864702c9040e22180870c1a0a64323809d02aa100411d8139057a13a4583889f127503fe04384572cb9019604e832b000b021c3238029000a1834093815100ab0a6471f404b893e0152008c10f092e2db2002c0050c8e0552004c4431e51001614e8011000a217403240058022001407f804b15790016002937d000200440818008802303fc323809d0022091c01e879b138a003c14c89bb0b4a048c0938f2903ae2ba2091c5bd082a1614a47401181fe001417e8647013a1e6c00880870c1a1adc0d981271b1d040e1858443020503fe1ce864708860014279809d0bd60be479486e080cb001427986470bd6015c07f873116e50016032816b0b4a191c0938443013a199c14c8a59000a40640a881db057608340cf81bd0246351209bc60f010d019614c80650c8e027437486c505e1019614e8443010e191c04e82990c1a183c0939095297e08140fe820d0e06199c362813d0aba120c1d281e502aa07440278137045a01945159369046108b6323809d00a23e1c87e8e1b1fce436c84b822d0b423f8c2d7877303dd08d678c8154816b126468295fa810f191c043809d0169021e11a86471932021c3c585d909a908d63238d17013a17f430587130425086e29280c280c3449c0304103820600020ebc24f083e354a0e8c09d1389014e0298f5a827300a40a8412f85a602aa048c6890121027e52f8b1f00ea0302048c4432736019c3408091025e01242db81d703a21984136809f0bae1e62097cda5082d02462e286850d02110c9cd80670b6e0244234865702e204bc26a82c108ed04be5d186290e5a0d54a6e913b232d0246048939b0b8a1a1422180670b6e167c2db8557021a198439d4091a7361714342844300ce16dc2378197059604bc09c872d043501ce45c8090801b0034039408d801a0232119c00d0f4d06fe00681be81e700340794183801a060a0b6c00d02d90256006809482c7003412d40fb801a03ea002c00502c503a600680e8816b003405a41c9801a0722118c00d108508b600687f284270014109421d801a340a10dc00509c500ae002802a843300141734217801a102210ac005168d071600681c48413003438f41fb801a1bba0fbc00d0a3507b600283f483d700342a441e9800a1622041c0050105079600688e683c700341ee41e1800a0ba20efc00510fd076e006892a83ab003441641c7800a0e9a0e1c00d04bd06be0068406835b00345c840bf801a02fa0d3c00d1525068e0068830833b00344244197801a0d320cac00d1335063600289ee82fb00142c64017800a005a0bcc005077905d6002838a82e300141ac4155801a27720a8c00d0599053e0068232828700344c54141801a21ba08dc00d10d5046600689b0822b00344df410f801a26ca07fc00d136903be00689ae81db00344be40eb801a269206dc00d13410346006897e819f00344d640cd801a261a065c00d13950316006898c818700344e340c1801a277a05cc00d134502b600689d6815700344e840a5801a26f2050c00d12f5022e0068990811300344d54085801a270203fc00d132901f6006897880d300344c04055801a2732021c00d139100de00689d2804300344c4401d939e003601b800d008601140678021058a007416486870d0609e4ae2939b00aa296416e85771836230c03e400d803a010c59480ed28be033c010809d001900de021822d006e007406686c8801b00342ef846880ab0e5c021c05501a200dc09a80850c661bdc02a80d101860224045802106fe1a24af7807f224e032c1628069006e00741648043052e028408892a7035e054434b81750b661ae471440a1806e007401c842d1f9d))) (q (q (ReplayFast.packedGroup 6 0x20e00380aa8103001c0524067800e2ad2032c007145901860038a3880b7001c5e9404d800e2e2a020c00714a100fe0038bd68063001c0a8402d800e04e2013c14f0849007e180802c803300641318294800f0b1c003401b941a019406d40078c8a006c00f80b70c8e009c003829f0b8617141f481790e32010405b86470376502c71985fa800f001c00f82170b86171400d8719004e0fa40bc84370d06010405b864701aa1d54a058e330acd009e00381a30892191c3df8da900ba12741f880e70305006e00d801f071e1a0426a817d00621a2405b844900ce001c0d185c52c4e170c0bc86810e3200fc02d853911860bdc2e48657004d00c62e2803105824f2c93940318b86171426a81790d0205f4344838f009a230c1608030809b1a0438c8041016e191c0da401b816e1c640208647087e05c400d804d0d0206d2026c01b0e3210fc0b880b7089201043238061009a019a030c719087e05c402080b70c8e1efc026c6830369006e00d8719087e05c42e285c3008213542f2923b002602a200dc01b0e32165438c801b0d1619d42e296270099016e19682db042d01361998e8d0261006e2e28719087e006c2e186830d120fa40bc94cb0951006e2e285c3003e1c649f89643003619cc16e817909ea584cb2184490b86596431c844e803f1c6431385c30b8a01341f4817900c2016c040804d00c21a2434185c30c4e007c31185e6803f010434484512736007a040c04d031a02dc32383e680c3010432380b708d201340c684b101a9013605b8041089217142e186270c8e020c1c784d503da05e4026846900ce10f4040806111860d7c140404d8e32170c2e28627010613540bc805b0099020e38c80410b8a1654109843d0145013638c80412476004c2e185c50c4e13540bc81ed0d02191c048838f0892001c283964f06be0134140820b087a230a026c4cf065a0b6c74680fb0099016e3b3923a804f02dc323863700ba36a42cc85f31442205c39f805b098a009c0e0405b9f0239349d68da28083001c3248645010603a402d811f0082170c34181c90bce1944311404180b64edc07480412c8e001c0e480f300b6047c3248645016e191c0e5843f09ce481c1fe92570d4e449414f40f380b6047c32486450482072a02dd3a30892001c322808301d2072407885110bce0d8c02d84e107dd020e00380e90886020c07c80f28107110c04140e9888604040418d3b010203a2084c0db00f601a2080c0e9016e191c14f8123096103ce16381970086008c026837712aa2c8424580ea81d302dc22583da81cb1d9401c40e181c2042a06ac3db016f112406a8689016e039416094a32bde13da072c2c1058e03541b180b70942039400380b30082071406c870b22fa03a411987b90e720ee43b081932691039600383a3030502de16380d5031a035434185c30b8a1c6400383a30c8a0ff40728385016e177c08080f3009201ce00a913300e504060e9815e81e7001caee821718de216205bc17911863b5c1b0820503fa083438180b70906055c10b40e581aa1a0c1fe86450e32001c1d195ef01ca05c432d85fb002a07dc20940e581aa0dfc34180070b16177c072813501e6028c00a82f481cb035434185df2bde170c2e283fd02f20e8c323965308c90356080811f0d021914072833302fa171438c82c101a904063df80e5abde019a063ca2f022a01d457840a9815212ba053c151055e023606c829e810f27ac0a84063888601466ed804d809a0704028939b1ba901360288dd52bde00e46f2831d00a237540468de3009a1b646f0813b03ce0ccc440404d80a237542e8806300a2375402680a705ee1e6c04340a79b3235a40288dd5011a378c1eb82011bb1018e0e08de500a2375403180a71bb2044c2628ddc814f35a40288dd5011a378c25f803880c701442e88dd480a301446f18063000a0bdc6cc8ddb1bca0fe494d84d9099a21c420d80c70381014602880639bc2134c6f2405182020fe40848ddb1bca133402880e51ad2018c6ec81f9014d04061fc887080c7376c1fc80e51b323794266887100a2018c0808dd7010e203a072c3f901c904266cc8de51baa03942698de11bb621c4266849b00a20bdc0318bab253503966f282591ba9032628187e881074e8c033404381062c2c011804304522ee424a850500022f2c38480c9285620045e187470216038c5a2800717720eec5e44011944a043c0848b6d00221244072870d0fb620043a3811080230424099801116cd04ce5b5810f16ce28940848b6d00022dbc38381330f9e20849b08b35021e01dc99984050a0610c2099c10f16ce04245b6800116de1c1c400934a821304245b34111a5c62b9a084c1ad000d034e03f84951559026638994a680e731540f4400180020e8c014813302a100d694d8da08003026404e807307063c9c45986d9116a011434d869d0d1205c40f58191029a1c4c1b1837f08ea324c0698297224a14bc17b86af01d2056c2208035122223bc12a90c922e6497c3bc87750aea172c3e2916712c217d400081c30da631c2000c00121fa10ac08440f38222065c01c40d38a5e38fc15d820703fe122427b94cb046a3f0c637910c813301cc04c804501a50266039809d06fe22cc45a869b105648ea039c13711661a6c34e815302e21b14014814d02a20e1402280e908861b6435081911926) (ReplayFast.packedGroup 6 0x33840f992e313f1012ea90856500ce47342408a868083035401d9521005e240c2b287fb0fda499421a801d007e20043a3801b006e01048e6945b1496287488c8405148e028464b403780ea052c1768132803b035401d9521005e240c2b287fd10361d6c3fd87ed003600dc00e807f2ac6066c3498669009600440108105032a4974045836f010900fe06a803b2a4200bc48185650ff61fb40e280d3007e126401b8071003900fe0e2803b01a60354a90802f120615943fd87ed007e01c402d403b808600bc474807d014606dc01780d5003615843ff88010f9a1fac3a3804f00b600744a28949045201e43c980650122561c05a8c9708661b9c30b80df00764adc9fc873702d2100a027c1e5014601f40db808301b2028c027409180f2041a041c0d50ac220043a387ff0f9a006c0498083007e01e43498ff10216024406e81f301c6338405284350c6612142028430812703542b0880110421fec3f6801b0c76561c30c80970282046c01b80bb01261cdc89f876d22b2128c2864097ab0e185430c8561100220841d787ff0f9a01e405a843303e6037c67092b702b24f3a03ec0a3036e00bc06a80170036030c05e80c102ba2ef4349804301b201f2049c5ef0c7501f6005804f04962bd4049809719c100be0628031014e006c03a802f01aa0494064402f806201f401780a7003602a403a89f914a60104525854128b502a60e2808300fe069c065861917c100be053801b015206dc017850901aa01d402080c7019301f452540c7845218649898d8d066e39c2053c0d5018a50ac01880a700fa0242053c0a7018a00c406380d5285608a4afd80b50ffe07d43a880430a8e4964525813d0311031e06a942b00fa2ac2062c0310153020c021925903ca071492480ca814f010c0538037108e20044108083006249640e280cb0c32164a053c0a9038a029c08840a981aa50ac10f85691002010c3a3810b01c602a45e79259169502a608180d5008650ac92c80910a82052c525402b82de05cc0158690814704c424981268143006c03c81088133343c0184071a4ca10d409c405f80e201a200dc01b014206dc0128001162a1c1c06d8a0d0442235446c858f10021d1c584816301fa28c402f80e1028e04fc06f93f88037036c012809901b6283400d8aff00022c5453c8b0703320514082875d0ebe1d443a38b0904421874064401b806227ac50680db004a2c44386850100022c540b183172856127c586801b161d028606d80250133125c584401b804a026458480db00022c54202802509321c3450681630886006c282934b01fa0d8c3ff813b0f9a10bc0c084e10986386204ccb0901b612643868a0d1462038c9998ad6811701fca77808481031cac018407da4b2010a037c32b20320042034c30f06660042010c023005201a4040802100de01f404580170d5e0eac4b285510769020609780a90002031404080a100de01f401480692a420ee466940818116020407c925900450206037807d0c5a0af4034406f80020314040806f0b5a008a037c06f01170004062406f804200a404580110cc614cc03481e500de1d4a045c08b008a0312045d5ff010301bc034853d025e460a037c0a903ca14f403780f9019a18644f4406f80d20eb406883b7002200c41ba818a809b03dc015822e802301bc0518011013202040878017000201340678115078a460c1d6808b0231013604c804d021e028c008822b2c3e201c3dd8081018e286c3018ad4818f0264026810f01460044115961f100e1eec44e928700de000400b808b15ca0ddc0f7408b86c655941448e8d0dea09ac1bc802b053d01be04c804d021e028c008822b2c3e201c3dd806f01164a1c000811d0c0629ca051c08100de028c15e8a8281470af404c8081009a033c50d91c10a0220043a38ad5009a1c34087807525c607d46618363253d026605185310a7a01bc00b80c7153a2a641d8869f0131031e02680170002351c08a81a501b2052421a843b09722e12040c06f010214bc2988137018e03d434f8b7d2b922a62063c137010214f40378d47153a16b40d240a38a0214f40008a2e81030a84018804d00de1c3408780810116330c0768c9d06c6140407780fb29910206026861b27f901be29f806f009a186c10f810f13d101be0378001057a004410f804d021e14fcb0f88070f7606dc040928724de0474063814a81030044937811480df033c56a806f00ea286a037c04d0a7e033c0a58a1a80cb01bc070404d821e05340088081009a038c15e80a2809b0004026870900ca020411481330e8e20043ed414d80ca14045c180248293151c0d481e70a4e116c2364143851200c209ec13b12e904e62408030826f0a8401840c1813e04dc52f8057018212641149463298a02d43ff81f50ea206240a28149158657fc5bc4137826e1c9458f41378182015c24c8bc128c60fda09ac22307c21ed43a8818f248d029e92c8030800f001c0534087800e021a099c007027904c6003821a801b001c0064057800e015a097c007037d00960038024824f001c0974121800e0482091c00705a1047e00381ea8227001c13c4111800e5612087c00703b5040600381d481f3001c53540f3800e049a074c0070385039e00386e881ab001c0b340b7800e2aa2055c00702a902a60038142814b001c5a440a3800e2cf2048c0071799)) (q (ReplayFast.packedGroup 6 0x5402480331682009a006c003013a00a40058ca70d12020414f81171e3a310c637400b813a0094014804701ce1a2400580010006003400a829f0056008c01d83e90d5a00bc00e803d0202082401a400d80061a24005800d009254ac018400d800604ec04e8001004a00a400d8689053e00ec00681f7003d0036009800d099a003a001c6890016000a013c2f7004d007e00f802c803b0074016403385ee01ca001c00300d900460168375002100c600188ee805f000ca52402b856600b2011c28b005900860018f4a8033000c7ab401380063daa007c0031ec9003600180528013000c6d0400580360dc4012400380060274010400380421a240028011000600341988015001200440018331009204aa006c00b000a004401283630012000c221829f0ed600341c18001066204ec00780190036008c091929b0026140c4ed40198006110c45b8043006631c2007c443007e3f3c2668872800b0094004800308860bdc01580ff053e178400280e504e6083c15791d30b6e17e4040810d23e2003c00c83e30ae21092015c00324290026001806f0012035c06c82970166000c1b1802b05ee00041c19521003657bc018805725360304abd87b90ec20cc409d8039077207ec0174039888600e484681fb0f560732018d5ef0006110c0098689066254ac220402f8006110c6e68e051b8a0c14703402b8012004400182a50acd00260048021800601ba004c443053e002401082f7001a4a6c00580010182009401f8055008500860048003088600440058029000a19ec07280812af209cc1074009853e0004004811f05120acc145800b01ce0fa400e86ac803f00bc0ca81870c81007692c8850801300440048013806e0092004c00308860392002c0030636007a001c00b004a00240018013005a0024002872b056a01a40968447222d000e0048005002200740018117287a0a7a001c4430632000c18f8872803b110c310831b00b9004e0e780f280130024193802500be1a24004c013005a002415e8333093a199c36282ef2aca00c46d2884080270b84012802d0886002415e801b06660b3c00086670cea0de400b8013009600dc0f1809f266a026a009c2bd025a004c0158670801301140128333003a0bdc01480e700020bbc0048a35018210e494d8058801300b4144801b088600dc028837706d60084030849700121e84026404585c20094199801d005a110c014801b000201140258277006e06bc04f81fb0a86411a025c0390bee0142022c67506f21a14199801d02f601ac027829f056e0d5a021c4431c0a09cc7ef403f888627c201ec101007900960148001008a00fc00d8223004a010c1b9836d0022016c0ce804b2302494a02dc01b004a25ac9438b070076016c57e928f14e9016e17081a1040a0e7a021c01b04460094abd87b91006010c025c58f011100fe0228501007e03a406c804b0286013600b829e80970004025801b008a00fc06c801707ee0d8c1b981b90022023433a802d06f20abc14582150edd012e074802500360114387804b009a02fc09a8077126d0136022850318ed012e022804b030a110c01c404baae2006a01fc01b00020094078804d002203ac593804b251e2be41d8803f160640448c1403f86ea4974591803e80770a24016402b80560d5401d8214809f0abc199801d00d50136022801b06e6012e078800110a901160148a0f0036005c01080250002286494789f309fe0f446228225005a0a24ab281ab0dee013415d80070045010e4b591c080830eb494340318062353404c401385ae1caa005c043001601049cd9377008a0044009812109bd004e022809d0b4e00b407395ef2282004c41d82f2808b00a42d38044801700a42d3804300160116af7837f01ce027414f8031051220ac8a0400b80020304021809d001600a4089939b26ee0fe4008812100360edc01c800300a642ac4a6817f063e16744398dac80874e6c034400b80824e6c9bb800b00020304034809d015d002e02b8029273601a41b181210036002c05c940116324ccc016400b8086015c09083f900ea00b4999800b091a02b2021d39b005201a400d812106c6015c016802128024ccc52b4041a7361a24034403b816200c200ec689000200a401880e7003a15440438017007601bc434812d09e2363a00ec685005200c43448017007607740ba873b0a0e05dc00e403b8d12010c04780410a0e139439d84e1002e01140ee939b198600ec2de82df08f604b42348ea10a9900ee0ee80170022012ca4789c50b0a00ec080404b8022012c23d80ab05f1012e00b846910da040414883112085010e04780410a0e13849cd80110d12005c0d880230202330c6a8837300850106047804108b64cbc09492e680831a240208443002200140738cc30062012c5ec812d2846523c144806b05ae0a7a025c045000a030421c8cc30dbd01060ee801101ce1a2401483eb0062001441d403f804a03ac61a8ada80770844a8a403780f201ec010402f851202da00ec22f053e0ccc03782b3051207642b6401b803613fcac6401b8002007401f80d50076548401789030aca20043a3801b00822adc01b8a52808300ec01780d52a42240c2b288010e8e006c01f801d00822acc01b8a4e8083007401f80d50076548401789030aca20043a3801b0082019c02784350096516c558404f8d26) (q (ReplayFast.packedGroup 2 0xdc0008021076e0302003c02900020024060801b004a110c00180170016018c00c80210d7e0ee40cb805d000e07ea005c0010182015c00d8025146a02541bb800b002228fc29e80408013009400d8003006e018c1bb8443025e0022005c0570036009404a8377251e27ea001c6830052002c6538003001a) (ReplayFast.packedGroup 0 0x148007004a000c00d800500c6)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok30866 : (runProg 6 (evenMask 217) (s30866,get4 s30866 0) p30866).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H1_R1_H3_R1_H1_R1_H4_R1_H3_R1_H1_R1.H2 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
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
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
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
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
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
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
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
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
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
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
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
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z583 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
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
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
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
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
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
  have Z752 := (m.upC 14 1 [10, 30] (by decide))
  have Z754 := (m.upC 14 1 [6, 30] (by decide))
  have Z755 := (m.upC 14 1 [6, 46] (by decide))
  have Z757 := (m.lowC 14 1 [15, 12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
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
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z923 := (m.upC 18 0 [19, 22, 2] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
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
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1241 := (m.upC 24 0 [25, 28, 8] (by decide))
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
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1345 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1350 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1357 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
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
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1408 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1416 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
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
  have Z1619 := (m.upC 31 0 [29, 27, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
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
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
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
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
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
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2037 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2087 := (m.upC 40 0 [41, 42, 8] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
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
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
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
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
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
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2399 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2400 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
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
  have Z2540 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2546 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2549 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2550 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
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
  have Z2647 := (m.sepC 51 (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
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
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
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
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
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
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2927 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2930 := (m.upC 56 0 [60, 48, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2952 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2953 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2955 := (m.upC 56 1 [60, 48, 40] (by decide))
  have Z2956 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2983 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2984 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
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
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3126 := (m.upC 60 0 [61, 62, 52] (by decide))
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
  have Z3185 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3186 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3188 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3190 := (m.upC 61 0 [63, 57, 29] (by decide))
  have Z3192 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3217 := (m.upC 61 1 [63, 53, 45] (by decide))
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
  have Z3259 := (m.upC 62 1 [58, 30] (by decide))
  have Z3260 := (m.upC 62 1 [54, 46] (by decide))
  have Z3261 := (m.upC 62 1 [54, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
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
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3405 := (m.bitC 8 2 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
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
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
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
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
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
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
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
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3895 := (m.poolC true [7] [16, 32] 1 0 (by decide))
  have Z3903 := (m.poolC true [13] [16, 32] 1 0 (by decide))
  have Z3907 := (m.poolC true [19] [16, 32] 1 0 (by decide))
  have Z3927 := (m.poolC true [28] [16, 32] 1 0 (by decide))
  have Z3931 := (m.poolC true [31] [16, 32] 1 0 (by decide))
  have Z3939 := (m.poolC true [37] [16, 32] 1 0 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3979 := (m.poolC true [7, 13] [32] 0 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3984 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3994 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z3998 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4005 := (m.poolC true [7, 31] [16] 0 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4030 := (m.poolC true [7, 44] [16] 1 0 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4056 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4066 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4070 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4072 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4074 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4085 := (m.poolC true [11, 37] [16] 0 0 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4087 := (m.poolC true [11, 37] [32] 0 0 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4102 := (m.poolC true [11, 44] [16] 1 0 (by decide))
  have Z4110 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4112 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4122 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4134 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4150 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4178 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4198 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4204 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4209 := (m.poolC true [19, 31] [16] 0 0 (by decide))
  have Z4210 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [19, 31] [32] 0 0 (by decide))
  have Z4212 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4218 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4224 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [19, 44] [16] 1 0 (by decide))
  have Z4242 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4244 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4314 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4331 := (m.poolC true [22, 35] [32] 0 0 (by decide))
  have Z4332 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4350 := (m.poolC true [22, 44] [16] 1 0 (by decide))
  have Z4358 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4366 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4370 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4380 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4386 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4410 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4418 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4419 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4422 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4428 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4434 := (m.poolC true [26, 37] [16] 1 0 (by decide))
  have Z4450 := (m.poolC true [26, 44] [16] 1 0 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4460 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4474 := (m.poolC true [28, 35] [16] 1 0 (by decide))
  have Z4478 := (m.poolC true [28, 37] [16] 1 0 (by decide))
  have Z4482 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4494 := (m.poolC true [28, 44] [16] 1 0 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4533 := (m.poolC true [31, 44] [16] 0 0 (by decide))
  have Z4534 := (m.poolC true [31, 44] [16] 1 0 (by decide))
  have Z4535 := (m.poolC true [31, 44] [32] 0 0 (by decide))
  have Z4536 := (m.poolC true [31, 44] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4552 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4554 := (m.poolC true [35, 37] [16] 1 0 (by decide))
  have Z4558 := (m.poolC true [35, 38] [16] 1 0 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4580 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4590 := (m.poolC true [37, 38] [16] 1 0 (by decide))
  have Z4602 := (m.poolC true [37, 44] [16] 1 0 (by decide))
  have Z4604 := (m.poolC true [37, 44] [32] 0 1 (by decide))
  have Z4610 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4618 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4646 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4690 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4698 := (m.poolC true [44, 55] [16] 1 0 (by decide))
  have Z4706 := (m.poolC true [44, 61] [16] 1 0 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 44] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 44] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [19, 22, 44] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 44, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 44] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 44, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5938 := (m.poolC false [45] [30, 46] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [30] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 18] [30] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 29] [30] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 36] [30] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 39] [30] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 40] [30] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 43] [46] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 18] [30] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 29] [30] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [30] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 36] [30] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 39] [30] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 40] [30] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 43] [30] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 43] [46] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 53] [30] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6122 := (m.poolC false [9, 27] [30] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 29] [30] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6142 := (m.poolC false [9, 39] [30] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 40] [30] 1 0 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6150 := (m.poolC false [9, 43] [30] 1 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 53] [30] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6170 := (m.poolC false [17, 18] [30] 1 0 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6188 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6190 := (m.poolC false [17, 29] [30] 1 0 (by decide))
  have Z6192 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6198 := (m.poolC false [17, 34] [30] 1 0 (by decide))
  have Z6202 := (m.poolC false [17, 36] [30] 1 0 (by decide))
  have Z6206 := (m.poolC false [17, 39] [30] 1 0 (by decide))
  have Z6210 := (m.poolC false [17, 40] [30] 1 0 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6214 := (m.poolC false [17, 43] [30] 1 0 (by decide))
  have Z6216 := (m.poolC false [17, 43] [46] 0 1 (by decide))
  have Z6218 := (m.poolC false [17, 45] [30] 1 0 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6234 := (m.poolC false [18, 20] [30] 1 0 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6250 := (m.poolC false [18, 29] [30] 1 0 (by decide))
  have Z6254 := (m.poolC false [18, 33] [30] 1 0 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6258 := (m.poolC false [18, 34] [30] 1 0 (by decide))
  have Z6262 := (m.poolC false [18, 36] [30] 1 0 (by decide))
  have Z6266 := (m.poolC false [18, 39] [30] 1 0 (by decide))
  have Z6270 := (m.poolC false [18, 40] [30] 1 0 (by decide))
  have Z6278 := (m.poolC false [18, 45] [30] 1 0 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6286 := (m.poolC false [18, 53] [30] 1 0 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6322 := (m.poolC false [20, 39] [30] 1 0 (by decide))
  have Z6330 := (m.poolC false [20, 43] [30] 1 0 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6346 := (m.poolC false [20, 57] [30] 1 0 (by decide))
  have Z6348 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6408 := (m.poolC false [24, 29] [46] 0 1 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6430 := (m.poolC false [24, 43] [30] 1 0 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6452 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6458 := (m.poolC false [27, 34] [30] 1 0 (by decide))
  have Z6466 := (m.poolC false [27, 39] [30] 1 0 (by decide))
  have Z6486 := (m.poolC false [27, 53] [30] 1 0 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6506 := (m.poolC false [29, 39] [30] 1 0 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6514 := (m.poolC false [29, 43] [30] 1 0 (by decide))
  have Z6516 := (m.poolC false [29, 43] [46] 0 1 (by decide))
  have Z6520 := (m.poolC false [29, 45] [46] 0 1 (by decide))
  have Z6526 := (m.poolC false [29, 53] [30] 1 0 (by decide))
  have Z6530 := (m.poolC false [29, 57] [30] 1 0 (by decide))
  have Z6532 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6541 := (m.poolC false [33, 39] [30] 0 0 (by decide))
  have Z6542 := (m.poolC false [33, 39] [30] 1 0 (by decide))
  have Z6544 := (m.poolC false [33, 39] [46] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 40] [30] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 43] [46] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 45] [30] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 36] [30] 1 0 (by decide))
  have Z6574 := (m.poolC false [34, 39] [30] 1 0 (by decide))
  have Z6576 := (m.poolC false [34, 39] [46] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6602 := (m.poolC false [36, 39] [30] 1 0 (by decide))
  have Z6610 := (m.poolC false [36, 43] [30] 1 0 (by decide))
  have Z6612 := (m.poolC false [36, 43] [46] 0 1 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6622 := (m.poolC false [36, 53] [30] 1 0 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6630 := (m.poolC false [39, 40] [30] 1 0 (by decide))
  have Z6636 := (m.poolC false [39, 43] [46] 0 1 (by decide))
  have Z6638 := (m.poolC false [39, 45] [30] 1 0 (by decide))
  have Z6640 := (m.poolC false [39, 45] [46] 0 1 (by decide))
  have Z6646 := (m.poolC false [39, 53] [30] 1 0 (by decide))
  have Z6650 := (m.poolC false [39, 57] [30] 1 0 (by decide))
  have Z6652 := (m.poolC false [39, 57] [46] 0 1 (by decide))
  have Z6654 := (m.poolC false [40, 43] [30] 1 0 (by decide))
  have Z6658 := (m.poolC false [40, 45] [30] 1 0 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6674 := (m.poolC false [43, 45] [30] 1 0 (by decide))
  have Z6682 := (m.poolC false [43, 53] [30] 1 0 (by decide))
  have Z6684 := (m.poolC false [43, 53] [46] 0 1 (by decide))
  have Z6686 := (m.poolC false [43, 57] [30] 1 0 (by decide))
  have Z6688 := (m.poolC false [43, 57] [46] 0 1 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6698 := (m.poolC false [45, 57] [30] 1 0 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6710 := (m.poolC false [53, 57] [30] 1 0 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 24, 27] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 27, 40] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 29, 36] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 40] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 40] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 36, 45] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 39, 40] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 40, 43] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 40, 45] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 43, 45] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 18, 45] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 24, 39] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 39, 40] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 40, 43] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 24, 43] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 29, 36] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 29, 40] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 39, 40] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 40, 43] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [17, 18, 45] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [17, 24, 43] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [17, 24, 45] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [17, 29, 36] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [17, 29, 40] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [17, 39, 40] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [17, 40, 43] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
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
  have Z7321 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [18, 24, 36] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [18, 24, 39] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [18, 24, 45] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [18, 29, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [18, 29, 36] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [18, 29, 43] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [18, 33, 45] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [18, 36, 53] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [18, 39, 45] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [18, 43, 57] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [18, 45, 53] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [18, 45, 57] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [20, 29, 45] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [20, 34, 57] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [20, 39, 43] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [20, 39, 45] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [20, 39, 57] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [20, 43, 45] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [24, 27, 34] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [24, 29, 33] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [24, 29, 43] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [24, 29, 45] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [24, 33, 39] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [24, 33, 43] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [24, 43, 45] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [24, 43, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [27, 34, 45] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [27, 39, 40] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [27, 40, 43] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 40] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [29, 36, 39] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [29, 40, 43] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [29, 40, 57] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 39, 40] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 40, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 39, 40] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 40, 45] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 45, 57] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 39, 45] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 39, 53] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 39, 57] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [39, 40, 43] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [39, 40, 45] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [39, 40, 53] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [39, 40, 57] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [39, 45, 57] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [40, 43, 45] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [40, 43, 53] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [40, 43, 57] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 57] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  intro h38 h42 h48 h76 h82 h84 h86 h88 h94 h100 h104 h106 h116 h122 h124
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u42 := posOk (f:=f) (i:=42) ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mpr h42)
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u22 := (R u86 Z1076 86)
  have u24 := (R u88 Z1182 88)
  have u112 := (R u48 Z2454 48)
  have u49 := Z2507
  have u113 := Z2508
  have u52 := (R u116 Z2647 116)
  have u60 := (R u124 Z3071 124)
  have u63 := Z3230
  have u127 := Z3231
  have u47 := (R u63 (R u48 (R u15 Z2411 15) 48) 63)
  have good : Claims4 f s30866 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3761,(R (R Z7437 u94 94) u104 104),(R u1 Z4 1)⟩,⟨(R u79 Z745 79),(R Z4918 u76 76),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨(R (R Z1762 u100 100) u106 106),Z5958,(R (R Z1762 u100 100) u106 106),(R (R Z1762 u100 100) u106 106)⟩,⟨(R u86 Z2792 86),Z6843,(R u86 Z2792 86),(R u86 Z2792 86)⟩⟩,⟨⟨Z164,(R Z4052 u76 76),(R Z7687 u122 122),Z164⟩,⟨(R Z1044 u22 22),(R Z5072 u84 84),(R Z1044 u22 22),(R Z1044 u22 22)⟩,⟨(R Z2027 u104 104),(R Z6186 u82 82),(R Z2027 u104 104),(R Z2027 u104 104)⟩,⟨(R u124 (R u116 Z3105 116) 124),(R Z7016 u104 104),(R u124 (R u116 Z3105 116) 124),(R u124 (R u116 Z3105 116) 124)⟩⟩,⟨⟨Z360,Z4366,(R (R Z7829 u104 104) u122 122),Z360⟩,⟨Z1293,(R (R Z5248 u84 84) u100 100),Z1293,Z1293⟩,⟨(R u48 (R u42 Z2255 42) 48),(R (R Z6532 u94 94) u122 122),(R u48 (R u42 Z2255 42) 48),(R u48 (R u42 Z2255 42) 48)⟩,⟨(R u127 Z3260 127),(R Z7144 u122 122),(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨Z581,(R Z4740 u76 76),Z581,Z581⟩,⟨(R u124 Z1427 124),(R Z5558 u38 38),(R u124 Z1427 124),(R u124 Z1427 124)⟩,⟨(R u113 Z2529 113),Z6738,(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨Z3508,(R Z7266 u82 82),Z3508,Z3508⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3829,(R Z7578 u94 94),(R u65 Z28 65)⟩,⟨(R u15 Z763 15),(R Z4966 u76 76),(R u15 Z763 15),(R u15 Z763 15)⟩,⟨Z1823,Z6022,Z1823,Z1823⟩,⟨(R u63 Z2826 63),(R (R Z6868 u104 104) u122 122),(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨(R u65 Z225 65),(R Z4100 u76 76),(R (R Z7722 u94 94) u122 122),(R u65 Z225 65)⟩,⟨Z1129,(R Z5118 u38 38),Z1129,Z1129⟩,⟨(R u42 Z2087 42),(R (R Z6230 u82 82) u122 122),(R u42 Z2087 42),(R u42 Z2087 42)⟩,⟨(R u127 Z3154 127),(R Z7047 u82 82),(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R u1 Z423 1),Z4458,(R u1 Z423 1),(R u1 Z423 1)⟩,⟨Z1309,(R (R Z5277 u38 38) u84 84),Z1309,Z1309⟩,⟨Z2340,Z6570,Z2340,Z2340⟩,⟨Z3320,(R Z7176 u82 82),Z3320,Z3320⟩⟩,⟨⟨Z643,(R Z4773 u84 84),Z643,Z643⟩,⟨(R Z1495 u94 94),(R Z5622 u38 38),(R Z1495 u94 94),(R Z1495 u94 94)⟩,⟨(R u49 Z2550 49),(R (R Z6757 u82 82) u104 104),(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨Z3577,Z7299,Z3577,Z3577⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3882,(R Z7633 u94 94),(R u1 Z45 1)⟩,⟨(R u113 (R u65 Z856 65) 113),(R (R Z4993 u38 38) u76 76),(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨Z1905,Z6080,Z1905,Z1905⟩,⟨(R (R Z2885 u24 24) u52 52),(R Z6900 u122 122),(R (R Z2885 u24 24) u52 52),(R (R Z2885 u24 24) u52 52)⟩⟩,⟨⟨Z275,Z4160,(R Z7752 u104 104),Z275⟩,⟨(R u88 (R u86 Z1212 86) 88),(R Z5154 u100 100),(R u88 (R u86 Z1212 86) 88),(R u88 (R u86 Z1212 86) 88)⟩,⟨(R u42 Z2144 42),(R Z6292 u122 122),(R u42 Z2144 42),(R u42 Z2144 42)⟩,⟨Z3196,Z7095,Z3196,Z3196⟩⟩,⟨⟨Z465,Z4524,Z465,Z465⟩,⟨Z1356,Z5453,Z1356,Z1356⟩,⟨(R u48 Z2364 48),(R Z6646 u104 104),(R u48 Z2364 48),(R u48 Z2364 48)⟩,⟨Z3380,(R Z7218 u82 82),Z3380,Z3380⟩⟩,⟨⟨Z690,Z4827,Z690,Z690⟩,⟨(R Z1525 u22 22),(R Z5716 u100 100),(R Z1525 u22 22),(R Z1525 u22 22)⟩,⟨(R u113 Z2636 113),Z6781,(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3633,Z7338,Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z3984 u84 84),Z7656,(R u65 Z126 65)⟩,⟨Z941,(R (R Z5021 u38 38) u76 76),Z941,Z941⟩,⟨Z1969,Z6130,Z1969,Z1969⟩,⟨Z2983,(R Z6931 u122 122),Z2983,Z2983⟩⟩,⟨⟨(R u15 Z305 15),(R Z4224 u84 84),(R (R Z7781 u104 104) u122 122),(R u15 Z305 15)⟩,⟨Z1262,(R Z5219 u84 84),Z1262,Z1262⟩,⟨Z2217,Z6454,Z2217,Z2217⟩,⟨(R u63 Z3234 63),(R Z7118 u94 94),(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨Z512,(R Z4590 u38 38),Z512,Z512⟩,⟨Z1393,(R Z5522 u100 100),Z1393,Z1393⟩,⟨(R u48 (R Z2475 u47 47) 48),(R Z6710 u122 122),(R u48 (R Z2475 u47 47) 48),(R u48 (R Z2475 u47 47) 48)⟩,⟨Z3456,(R (R (R Z7241 u82 82) u94 94) u104 104),Z3456,Z3456⟩⟩,⟨⟨Z719,(R Z4868 u38 38),Z719,Z719⟩,⟨(R Z1631 u24 24),(R Z5762 u100 100),(R Z1631 u24 24),(R Z1631 u24 24)⟩,⟨(R u113 Z2739 113),Z6825,(R u113 Z2739 113),(R u113 Z2739 113)⟩,⟨Z3686,(R Z7361 u122 122),Z3686,Z3686⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3765,Z7448,(R u1 Z8 1)⟩,⟨(R u79 Z749 79),(R (R Z4924 u76 76) u84 84),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨Z1788,Z5978,Z1788,Z1788⟩,⟨Z2796,(R Z6849 u104 104),Z2796,Z2796⟩⟩,⟨⟨(R (R Z190 u84 84) u100 100),(R Z4066 u76 76),(R Z7692 u94 94),(R (R Z190 u84 84) u100 100)⟩,⟨(R u86 Z1051 86),(R Z5093 u38 38),(R u86 Z1051 86),(R u86 Z1051 86)⟩,⟨Z2036,(R Z6194 u82 82),Z2036,Z2036⟩,⟨(R u124 (R u116 Z3117 116) 124),(R (R Z7021 u104 104) u122 122),(R u124 (R u116 Z3117 116) 124),(R u124 (R u116 Z3117 116) 124)⟩⟩,⟨⟨(R Z377 u24 24),Z4380,(R Z7836 u122 122),(R Z377 u24 24)⟩,⟨Z1297,(R (R Z5258 u84 84) u100 100),Z1297,Z1297⟩,⟨Z2295,(R Z6541 u104 104),Z2295,Z2295⟩,⟨(R u63 (R u48 Z3267 48) 63),(R Z7154 u104 104),(R u63 (R u48 Z3267 48) 63),(R u63 (R u48 Z3267 48) 63)⟩⟩,⟨⟨Z587,(R Z4746 u76 76),Z587,Z587⟩,⟨Z1452,Z5580,Z1452,Z1452⟩,⟨(R u113 Z2533 113),Z6742,(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨Z3522,(R (R Z7274 u82 82) u104 104),Z3522,Z3522⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3847,(R Z7586 u94 94),(R u65 Z32 65)⟩,⟨(R u48 (R u15 Z767 15) 48),(R (R Z4970 u38 38) u76 76),(R u48 (R u15 Z767 15) 48),(R u48 (R u15 Z767 15) 48)⟩,⟨Z1831,Z6032,Z1831,Z1831⟩,⟨(R u127 Z2841 127),Z6874,(R u127 Z2841 127),(R u127 Z2841 127)⟩⟩,⟨⟨(R u65 Z233 65),(R Z4118 u76 76),(R (R Z7729 u94 94) u122 122),(R u65 Z233 65)⟩,⟨(R Z1150 u24 24),Z5135,(R Z1150 u24 24),(R Z1150 u24 24)⟩,⟨(R Z2130 u106 106),Z6246,(R Z2130 u106 106),(R Z2130 u106 106)⟩,⟨(R u127 Z3165 127),Z7056,(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R u65 Z434 65),Z4472,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R (R Z1335 u82 82) u94 94),(R Z5289 u84 84),(R (R Z1335 u82 82) u94 94),(R (R Z1335 u82 82) u94 94)⟩,⟨Z2344,Z6588,Z2344,Z2344⟩,⟨Z3325,(R (R Z7181 u82 82) u104 104),Z3325,Z3325⟩⟩,⟨⟨(R u79 Z648 79),(R Z4781 u84 84),(R u79 Z648 79),(R u79 Z648 79)⟩,⟨Z1501,Z5660,Z1501,Z1501⟩,⟨(R u113 Z2573 113),(R Z6762 u82 82),(R u113 Z2573 113),(R u113 Z2573 113)⟩,⟨Z3595,Z7305,Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3895,(R Z7641 u94 94),(R u65 Z66 65)⟩,⟨(R Z885 u22 22),(R (R Z5003 u38 38) u76 76),(R Z885 u22 22),(R Z885 u22 22)⟩,⟨Z1919,Z6094,Z1919,Z1919⟩,⟨(R u116 (R u88 Z2903 88) 116),(R Z6907 u82 82),(R u116 (R u88 Z2903 88) 116),(R u116 (R u88 Z2903 88) 116)⟩⟩,⟨⟨Z284,Z4188,Z7757,Z284⟩,⟨(R u88 (R u86 Z1224 86) 88),(R Z5162 u38 38),(R u88 (R u86 Z1224 86) 88),(R u88 (R u86 Z1224 86) 88)⟩,⟨(R u42 Z2148 42),Z6330,(R u42 Z2148 42),(R u42 Z2148 42)⟩,⟨Z3201,Z7102,Z3201,Z3201⟩⟩,⟨⟨(R u42 Z475 42),Z4535,(R u42 Z475 42),(R u42 Z475 42)⟩,⟨Z1364,Z5461,Z1364,Z1364⟩,⟨Z2384,Z6658,Z2384,Z2384⟩,⟨Z3397,(R (R Z7226 u82 82) u122 122),Z3397,Z3397⟩⟩,⟨⟨Z694,(R Z4850 u38 38),Z694,Z694⟩,⟨(R u63 (R u15 Z1572 15) 63),(R Z5722 u38 38),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨Z2700,Z6806,Z2700,Z2700⟩,⟨Z3642,(R Z7344 u94 94),Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4002,(R Z7667 u104 104),(R u65 Z130 65)⟩,⟨(R Z965 u84 84),(R (R Z5028 u38 38) u76 76),(R Z965 u84 84),(R Z965 u84 84)⟩,⟨(R Z1973 u104 104),(R Z6142 u104 104),(R Z1973 u104 104),(R Z1973 u104 104)⟩,⟨(R u63 Z3031 63),Z6972,(R u63 Z3031 63),(R u63 Z3031 63)⟩⟩,⟨⟨(R u15 Z317 15),(R Z4244 u84 84),(R Z7798 u104 104),(R u15 Z317 15)⟩,⟨Z1268,(R (R Z5225 u84 84) u100 100),Z1268,Z1268⟩,⟨Z2236,Z6486,Z2236,Z2236⟩,⟨(R u63 (R Z3247 u47 47) 63),(R Z7122 u94 94),(R u63 (R Z3247 u47 47) 63),(R u63 (R Z3247 u47 47) 63)⟩⟩,⟨⟨(R u15 Z525 15),(R Z4618 u38 38),(R u15 Z525 15),(R u15 Z525 15)⟩,⟨Z1397,(R Z5533 u38 38),Z1397,Z1397⟩,⟨(R u48 (R Z2479 u47 47) 48),Z6719,(R u48 (R Z2479 u47 47) 48),(R u48 (R Z2479 u47 47) 48)⟩,⟨Z3463,(R (R Z7246 u82 82) u94 94),Z3463,Z3463⟩⟩,⟨⟨(R Z723 u94 94),Z4877,(R Z723 u94 94),(R Z723 u94 94)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z5778 u100 100),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨Z2750,(R Z6830 u94 94),Z2750,Z2750⟩,⟨Z3718,(R Z7379 u104 104),Z3718,Z3718⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3810,(R Z7469 u104 104),(R u65 Z20 65)⟩,⟨(R u79 Z754 79),(R (R (R Z4928 u38 38) u76 76) u84 84),(R u79 Z754 79),(R u79 Z754 79)⟩,⟨(R Z1812 u100 100),Z5994,(R Z1812 u100 100),(R Z1812 u100 100)⟩,⟨Z2800,(R Z6856 u104 104),Z2800,Z2800⟩⟩,⟨⟨Z194,(R Z4078 u76 76),(R (R Z7698 u94 94) u104 104),Z194⟩,⟨(R u86 Z1058 86),Z5103,(R u86 Z1058 86),(R u86 Z1058 86)⟩,⟨Z2040,(R (R Z6206 u82 82) u104 104),Z2040,Z2040⟩,⟨(R u63 Z3126 63),(R Z7030 u122 122),(R u63 Z3126 63),(R u63 Z3126 63)⟩⟩,⟨⟨(R u88 Z385 88),Z4418,(R Z7848 u122 122),(R u88 Z385 88)⟩,⟨Z1301,(R Z5263 u84 84),Z1301,Z1301⟩,⟨(R Z2319 u47 47),Z6548,(R Z2319 u47 47),(R Z2319 u47 47)⟩,⟨(R u63 (R u48 Z3274 48) 63),Z7159,(R u63 (R u48 Z3274 48) 63),(R u63 (R u48 Z3274 48) 63)⟩⟩,⟨⟨Z591,Z4754,Z591,Z591⟩,⟨Z1467,(R Z5598 u100 100),Z1467,Z1467⟩,⟨(R u113 Z2537 113),(R Z6747 u122 122),(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3540,(R (R Z7282 u82 82) u122 122),Z3540,Z3540⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3868,(R Z7596 u122 122),(R u1 Z37 1)⟩,⟨(R u79 Z792 79),(R Z4979 u76 76),(R u79 Z792 79),(R u79 Z792 79)⟩,⟨(R Z1843 u52 52),Z6054,(R Z1843 u52 52),(R Z1843 u52 52)⟩,⟨(R u127 Z2850 127),(R Z6883 u122 122),(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨Z244,Z4138,Z7736,Z244⟩,⟨(R u88 Z1158 88),Z5140,(R u88 Z1158 88),(R u88 Z1158 88)⟩,⟨Z2135,Z6258,Z2135,Z2135⟩,⟨Z3182,Z7062,Z3182,Z3182⟩⟩,⟨⟨(R u65 Z446 65),Z4494,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R (R (R Z1339 u82 82) u94 94) u122 122),Z5418,(R (R (R Z1339 u82 82) u94 94) u122 122),(R (R (R Z1339 u82 82) u94 94) u122 122)⟩,⟨(R u48 (R u42 Z2349 42) 48),Z6612,(R u48 (R u42 Z2349 42) 48),(R u48 (R u42 Z2349 42) 48)⟩,⟨Z3353,(R (R Z7187 u82 82) u122 122),Z3353,Z3353⟩⟩,⟨⟨(R u79 Z659 79),Z4814,(R u79 Z659 79),(R u79 Z659 79)⟩,⟨Z1507,(R Z5677 u38 38),Z1507,Z1507⟩,⟨(R u116 (R u113 Z2621 113) 116),Z6767,(R u116 (R u113 Z2621 113) 116),(R u116 (R u113 Z2621 113) 116)⟩,⟨Z3614,Z7324,Z3614,Z3614⟩⟩⟩,⟨⟨⟨Z88,Z3931,(R Z7645 u104 104),Z88⟩,⟨(R Z889 u22 22),(R Z5009 u76 76),(R Z889 u22 22),(R Z889 u22 22)⟩,⟨Z1955,(R Z6104 u82 82),Z1955,Z1955⟩,⟨(R u49 Z2927 49),Z6917,(R u49 Z2927 49),(R u49 Z2927 49)⟩⟩,⟨⟨(R u86 Z289 86),(R Z4204 u84 84),(R Z7762 u122 122),(R u86 Z289 86)⟩,⟨Z1236,Z5186,Z1236,Z1236⟩,⟨(R u42 Z2152 42),(R Z6408 u94 94),(R u42 Z2152 42),(R u42 Z2152 42)⟩,⟨(R Z3224 u122 122),Z7109,(R Z3224 u122 122),(R Z3224 u122 122)⟩⟩,⟨⟨Z491,Z4550,Z491,Z491⟩,⟨Z1375,(R Z5478 u38 38),Z1375,Z1375⟩,⟨(R (R Z2397 u106 106) u112 112),Z6674,(R (R Z2397 u106 106) u112 112),(R (R Z2397 u106 106) u112 112)⟩,⟨Z3434,(R Z7230 u82 82),Z3434,Z3434⟩⟩,⟨⟨Z702,Z4856,Z702,Z702⟩,⟨(R u127 (R u79 Z1598 79) 127),Z5740,(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u49 Z2713 49),(R Z6817 u122 122),(R u49 Z2713 49),(R u49 Z2713 49)⟩,⟨Z3660,(R Z7349 u94 94),Z3660,Z3660⟩⟩⟩,⟨⟨⟨Z149,Z4008,(R (R Z7672 u104 104) u122 122),Z149⟩,⟨Z972,(R Z5058 u84 84),Z972,Z972⟩,⟨Z1977,Z6156,Z1977,Z1977⟩,⟨(R u127 (R u124 Z3049 124) 127),(R (R Z6985 u94 94) u104 104),(R u127 (R u124 Z3049 124) 127),(R u127 (R u124 Z3049 124) 127)⟩⟩,⟨⟨(R u79 Z335 79),Z4322,(R Z7818 u104 104),(R u79 Z335 79)⟩,⟨Z1285,(R Z5234 u84 84),Z1285,Z1285⟩,⟨Z2241,(R Z6496 u94 94),Z2241,Z2241⟩,⟨(R u127 Z3251 127),(R (R Z7127 u94 94) u122 122),(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨(R u79 Z551 79),Z4698,(R u79 Z551 79),(R u79 Z551 79)⟩,⟨Z1405,(R (R Z5542 u38 38) u100 100),Z1405,Z1405⟩,⟨(R u49 Z2515 49),Z6726,(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨Z3488,(R Z7251 u82 82),Z3488,Z3488⟩⟩,⟨⟨(R u15 Z731 15),Z4897,(R u15 Z731 15),(R u15 Z731 15)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z5808 u38 38),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R Z2775 u22 22),(R Z6834 u94 94),(R Z2775 u22 22),(R Z2775 u22 22)⟩,⟨Z3737,(R Z7391 u122 122),Z3737,Z3737⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3817,(R Z7567 u94 94),(R u65 Z24 65)⟩,⟨(R u15 Z759 15),(R (R Z4936 u76 76) u84 84),(R u15 Z759 15),(R u15 Z759 15)⟩,⟨Z1817,Z6006,Z1817,Z1817⟩,⟨(R u63 Z2814 63),(R Z6863 u104 104),(R u63 Z2814 63),(R u63 Z2814 63)⟩⟩,⟨⟨(R u1 Z206 1),(R (R Z4086 u38 38) u76 76),(R (R Z7714 u94 94) u104 104),(R u1 Z206 1)⟩,⟨(R u88 (R u86 Z1106 86) 88),Z5110,(R u88 (R u86 Z1106 86) 88),(R u88 (R u86 Z1106 86) 88)⟩,⟨(R u48 Z2050 48),(R Z6216 u82 82),(R u48 Z2050 48),(R u48 Z2050 48)⟩,⟨(R u63 Z3140 63),(R (R Z7042 u82 82) u94 94),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R Z401 u104 104),Z4428,(R Z401 u104 104),(R Z401 u104 104)⟩,⟨Z1305,(R (R Z5269 u84 84) u100 100),Z1305,Z1305⟩,⟨Z2329,Z6562,Z2329,Z2329⟩,⟨(R u127 (R u124 Z3295 124) 127),(R Z7169 u122 122),(R u127 (R u124 Z3295 124) 127),(R u127 (R u124 Z3295 124) 127)⟩⟩,⟨⟨(R u15 Z621 15),(R Z4759 u38 38),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨Z1491,(R (R Z5608 u38 38) u100 100),Z1491,Z1491⟩,⟨(R u49 Z2546 49),(R Z6752 u82 82),(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨Z3557,(R (R Z7292 u82 82) u122 122),Z3557,Z3557⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3878,Z7623,(R u1 Z41 1)⟩,⟨(R u49 (R u1 Z827 1) 49),(R Z4988 u76 76),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨(R Z1896 u38 38),Z6066,(R Z1896 u38 38),(R Z1896 u38 38)⟩,⟨(R (R Z2881 u24 24) u52 52),(R Z6890 u94 94),(R (R Z2881 u24 24) u52 52),(R (R Z2881 u24 24) u52 52)⟩⟩,⟨⟨(R (R Z270 u22 22) u38 38),(R Z4150 u100 100),Z7743,(R (R Z270 u22 22) u38 38)⟩,⟨Z1167,(R (R Z5148 u38 38) u100 100),Z1167,Z1167⟩,⟨(R u42 Z2140 42),Z6278,(R u42 Z2140 42),(R u42 Z2140 42)⟩,⟨Z3190,Z7070,Z3190,Z3190⟩⟩,⟨⟨(R u65 Z452 65),(R Z4516 u100 100),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1345,(R Z5422 u38 38),Z1345,Z1345⟩,⟨(R u42 Z2355 42),(R Z6630 u104 104),(R u42 Z2355 42),(R u42 Z2355 42)⟩,⟨Z3373,(R (R Z7201 u82 82) u122 122),Z3373,Z3373⟩⟩,⟨⟨Z683,Z4818,Z683,Z683⟩,⟨Z1516,(R (R Z5708 u38 38) u100 100),Z1516,Z1516⟩,⟨(R u113 Z2632 113),(R Z6772 u104 104),(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3618,(R Z7331 u122 122),Z3618,Z3618⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3978,Z7650,(R u65 Z115 65)⟩,⟨Z924,(R (R Z5015 u76 76) u100 100),Z924,Z924⟩,⟨Z1959,Z6118,Z1959,Z1959⟩,⟨(R u113 Z2953 113),Z6922,(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R u86 Z293 86),(R Z4211 u84 84),(R Z7776 u104 104),(R u86 Z293 86)⟩,⟨Z1256,(R (R Z5212 u84 84) u100 100),Z1256,Z1256⟩,⟨(R u42 Z2156 42),Z6436,(R u42 Z2156 42),(R u42 Z2156 42)⟩,⟨(R (R Z3228 u94 94) u122 122),Z7113,(R (R Z3228 u94 94) u122 122),(R (R Z3228 u94 94) u122 122)⟩⟩,⟨⟨(R (R Z508 u76 76) u106 106),(R Z4560 u100 100),(R (R Z508 u76 76) u106 106),(R (R Z508 u76 76) u106 106)⟩,⟨Z1388,(R Z5512 u38 38),Z1388,Z1388⟩,⟨(R u127 (R u79 Z2443 79) 127),(R Z6688 u122 122),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨Z3451,(R (R Z7237 u82 82) u122 122),Z3451,Z3451⟩⟩,⟨⟨Z710,(R Z4862 u100 100),Z710,Z710⟩,⟨(R Z1627 u24 24),(R (R Z5753 u38 38) u100 100),(R Z1627 u24 24),(R Z1627 u24 24)⟩,⟨(R u113 Z2731 113),Z6821,(R u113 Z2731 113),(R u113 Z2731 113)⟩,⟨Z3668,Z7356,Z3668,Z3668⟩⟩⟩,⟨⟨⟨Z160,Z4038,Z7680,Z160⟩,⟨(R (R Z995 u24 24) u52 52),(R Z5062 u84 84),(R (R Z995 u24 24) u52 52),(R (R Z995 u24 24) u52 52)⟩,⟨Z2015,(R Z6170 u82 82),Z2015,Z2015⟩,⟨(R u127 Z3057 127),Z6996,(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R u79 Z344 79),(R Z4332 u100 100),(R Z7823 u104 104),(R u79 Z344 79)⟩,⟨Z1289,(R (R Z5238 u38 38) u84 84),Z1289,Z1289⟩,⟨(R u42 Z2246 42),(R Z6516 u94 94),(R u42 Z2246 42),(R u42 Z2246 42)⟩,⟨(R u127 Z3255 127),Z7133,(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨(R Z562 u76 76),(R Z4733 u76 76),(R Z562 u76 76),(R Z562 u76 76)⟩,⟨(R Z1416 u60 60),(R Z5550 u100 100),(R Z1416 u60 60),(R Z1416 u60 60)⟩,⟨(R u113 Z2525 113),Z6732,(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨Z3495,(R (R Z7258 u82 82) u104 104),Z3495,Z3495⟩⟩,⟨⟨(R (R u15 Z741 15) u47 47),(R Z4910 u76 76),(R (R u15 Z741 15) u47 47),(R (R u15 Z741 15) u47 47)⟩,⟨Z1712,Z5836,Z1712,Z1712⟩,⟨(R (R Z2779 u22 22) u38 38),Z6839,(R (R Z2779 u22 22) u38 38),(R (R Z2779 u22 22) u38 38)⟩,⟨Z3756,(R Z7422 u122 122),Z3756,Z3756⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3762,(R Z7440 u94 94),(R u1 Z5 1)⟩,⟨(R u79 Z746 79),(R Z4920 u76 76),(R u79 Z746 79),(R u79 Z746 79)⟩,⟨(R Z1763 u106 106),Z5960,(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨Z2793,Z6844,Z2793,Z2793⟩⟩,⟨⟨Z165,(R (R Z4054 u76 76) u84 84),(R Z7688 u94 94),Z165⟩,⟨(R Z1045 u22 22),Z5088,(R Z1045 u22 22),(R Z1045 u22 22)⟩,⟨(R Z2028 u104 104),(R Z6188 u82 82),(R Z2028 u104 104),(R Z2028 u104 104)⟩,⟨(R u124 (R u116 Z3106 116) 124),(R Z7017 u104 104),(R u124 (R u116 Z3106 116) 124),(R u124 (R u116 Z3106 116) 124)⟩⟩,⟨⟨Z366,Z4370,(R (R Z7832 u104 104) u122 122),Z366⟩,⟨Z1294,(R (R Z5249 u38 38) u84 84),Z1294,Z1294⟩,⟨(R u42 Z2257 42),Z6536,(R u42 Z2257 42),(R u42 Z2257 42)⟩,⟨(R u127 Z3261 127),(R Z7151 u122 122),(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨Z583,(R (R Z4741 u76 76) u100 100),Z583,Z583⟩,⟨(R u124 Z1433 124),Z5563,(R u124 Z1433 124),(R u124 Z1433 124)⟩,⟨(R u113 Z2530 113),Z6739,(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3510,(R Z7267 u82 82),Z3510,Z3510⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3830,(R (R Z7581 u94 94) u104 104),(R u65 Z29 65)⟩,⟨(R u15 Z764 15),(R Z4967 u76 76),(R u15 Z764 15),(R u15 Z764 15)⟩,⟨Z1825,(R Z6026 u122 122),Z1825,Z1825⟩,⟨(R u127 Z2834 127),Z6869,(R u127 Z2834 127),(R u127 Z2834 127)⟩⟩,⟨⟨(R u65 Z226 65),(R Z4102 u76 76),(R Z7723 u94 94),(R u65 Z226 65)⟩,⟨Z1141,Z5127,Z1141,Z1141⟩,⟨(R u42 Z2089 42),(R (R Z6232 u82 82) u122 122),(R u42 Z2089 42),(R u42 Z2089 42)⟩,⟨(R u127 Z3162 127),(R Z7048 u82 82),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R u1 Z424 1),Z4460,(R u1 Z424 1),(R u1 Z424 1)⟩,⟨Z1311,(R (R Z5279 u38 38) u84 84),Z1311,Z1311⟩,⟨Z2341,(R Z6574 u104 104),Z2341,Z2341⟩,⟨Z3321,(R (R Z7177 u82 82) u94 94),Z3321,Z3321⟩⟩,⟨⟨(R u79 Z645 79),(R (R Z4774 u84 84) u100 100),(R u79 Z645 79),(R u79 Z645 79)⟩,⟨(R Z1496 u94 94),Z5629,(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨(R u49 Z2551 49),(R Z6758 u82 82),(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨Z3585,(R Z7300 u104 104),Z3585,Z3585⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3884,(R (R Z7636 u94 94) u104 104),(R u65 Z62 65)⟩,⟨(R u113 (R u65 Z857 65) 113),(R Z4996 u76 76),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨Z1906,Z6082,Z1906,Z1906⟩,⟨(R u116 Z2886 116),(R Z6901 u82 82),(R u116 Z2886 116),(R u116 Z2886 116)⟩⟩,⟨⟨(R u86 Z276 86),Z4170,(R (R Z7753 u104 104) u122 122),(R u86 Z276 86)⟩,⟨(R u88 Z1218 88),(R Z5156 u100 100),(R u88 Z1218 88),(R u88 Z1218 88)⟩,⟨(R u42 Z2145 42),Z6310,(R u42 Z2145 42),(R u42 Z2145 42)⟩,⟨Z3197,(R Z7096 u94 94),Z3197,Z3197⟩⟩,⟨⟨Z471,Z4532,Z471,Z471⟩,⟨Z1357,(R Z5454 u100 100),Z1357,Z1357⟩,⟨(R u42 Z2367 42),(R (R Z6650 u104 104) u122 122),(R u42 Z2367 42),(R u42 Z2367 42)⟩,⟨Z3392,(R (R Z7220 u82 82) u104 104),Z3392,Z3392⟩⟩,⟨⟨Z691,Z4838,Z691,Z691⟩,⟨Z1553,(R Z5717 u38 38),Z1553,Z1553⟩,⟨(R u124 (R u116 Z2678 116) 124),(R Z6782 u94 94),(R u124 (R u116 Z2678 116) 124),(R u124 (R u116 Z2678 116) 124)⟩,⟨Z3635,Z7341,Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3990,(R Z7659 u122 122),(R u65 Z127 65)⟩,⟨Z960,(R (R Z5023 u38 38) u76 76),Z960,Z960⟩,⟨Z1970,Z6132,Z1970,Z1970⟩,⟨(R u42 Z2984 42),(R Z6964 u104 104),(R u42 Z2984 42),(R u42 Z2984 42)⟩⟩,⟨⟨(R u15 Z308 15),(R Z4232 u84 84),Z7783,(R u15 Z308 15)⟩,⟨Z1264,(R Z5222 u84 84),Z1264,Z1264⟩,⟨Z2218,Z6456,Z2218,Z2218⟩,⟨(R u63 Z3237 63),(R Z7119 u94 94),(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨(R u15 Z518 15),(R Z4602 u38 38),(R u15 Z518 15),(R u15 Z518 15)⟩,⟨Z1394,(R Z5523 u38 38),Z1394,Z1394⟩,⟨(R u48 (R Z2476 u47 47) 48),(R Z6712 u122 122),(R u48 (R Z2476 u47 47) 48),(R u48 (R Z2476 u47 47) 48)⟩,⟨Z3458,(R (R Z7242 u82 82) u94 94),Z3458,Z3458⟩⟩,⟨⟨(R Z720 u94 94),(R Z4871 u38 38),(R Z720 u94 94),(R Z720 u94 94)⟩,⟨(R u88 Z1649 88),(R Z5763 u100 100),(R u88 Z1649 88),(R u88 Z1649 88)⟩,⟨(R u113 Z2743 113),Z6827,(R u113 Z2743 113),(R u113 Z2743 113)⟩,⟨Z3688,(R Z7363 u104 104),Z3688,Z3688⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3769,(R Z7452 u122 122),(R u1 Z12 1)⟩,⟨(R u79 Z750 79),(R (R Z4925 u76 76) u84 84),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨Z1789,Z5982,Z1789,Z1789⟩,⟨(R u86 Z2797 86),Z6850,(R u86 Z2797 86),(R u86 Z2797 86)⟩⟩,⟨⟨(R (R (R Z191 u76 76) u84 84) u100 100),(R Z4070 u76 76),(R Z7693 u94 94),(R (R (R Z191 u76 76) u84 84) u100 100)⟩,⟨(R u86 Z1052 86),Z5094,(R u86 Z1052 86),(R u86 Z1052 86)⟩,⟨Z2037,(R Z6196 u82 82),Z2037,Z2037⟩,⟨(R u124 (R Z3120 u122 122) 124),Z7022,(R u124 (R Z3120 u122 122) 124),(R u124 (R Z3120 u122 122) 124)⟩⟩,⟨⟨(R Z378 u24 24),(R Z4384 u100 100),(R Z7839 u122 122),(R Z378 u24 24)⟩,⟨Z1298,(R (R Z5259 u38 38) u84 84),Z1298,Z1298⟩,⟨Z2300,(R Z6542 u104 104),Z2300,Z2300⟩,⟨(R u63 Z3268 63),(R Z7156 u104 104),(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨Z588,(R Z4748 u76 76),Z588,Z588⟩,⟨Z1455,Z5585,Z1455,Z1455⟩,⟨(R u113 Z2534 113),Z6743,(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3524,(R (R Z7276 u82 82) u104 104),Z3524,Z3524⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3854,(R (R Z7587 u94 94) u122 122),(R u65 Z34 65)⟩,⟨(R u48 (R u15 Z768 15) 48),(R Z4973 u76 76),(R u48 (R u15 Z768 15) 48),(R u48 (R u15 Z768 15) 48)⟩,⟨Z1833,(R Z6034 u82 82),Z1833,Z1833⟩,⟨(R u127 Z2846 127),Z6876,(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨(R u65 Z237 65),(R Z4122 u84 84),(R (R Z7732 u94 94) u122 122),(R u65 Z237 65)⟩,⟨(R Z1153 u24 24),Z5137,(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨(R Z2131 u106 106),(R Z6250 u94 94),(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨(R u127 Z3166 127),(R Z7057 u94 94),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R u65 Z437 65),(R Z4474 u100 100),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R (R (R Z1336 u82 82) u94 94) u122 122),(R Z5300 u84 84),(R (R (R Z1336 u82 82) u94 94) u122 122),(R (R (R Z1336 u82 82) u94 94) u122 122)⟩,⟨Z2345,(R Z6600 u122 122),Z2345,Z2345⟩,⟨Z3326,(R Z7183 u82 82),Z3326,Z3326⟩⟩,⟨⟨(R u79 Z656 79),(R Z4783 u84 84),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨Z1503,Z5662,Z1503,Z1503⟩,⟨Z2594,(R (R Z6763 u82 82) u122 122),Z2594,Z2594⟩,⟨Z3601,(R Z7306 u122 122),Z3601,Z3601⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3903,(R (R Z7642 u94 94) u122 122),(R u65 Z68 65)⟩,⟨(R Z886 u22 22),(R Z5004 u76 76),(R Z886 u22 22),(R Z886 u22 22)⟩,⟨Z1920,(R Z6098 u122 122),Z1920,Z1920⟩,⟨Z2912,(R (R Z6910 u82 82) u104 104),Z2912,Z2912⟩⟩,⟨⟨(R u86 Z285 86),(R Z4194 u84 84),(R Z7758 u122 122),(R u86 Z285 86)⟩,⟨(R u88 Z1228 88),(R Z5164 u38 38),(R u88 Z1228 88),(R u88 Z1228 88)⟩,⟨(R u42 Z2149 42),Z6336,(R u42 Z2149 42),(R u42 Z2149 42)⟩,⟨Z3203,(R Z7106 u122 122),Z3203,Z3203⟩⟩,⟨⟨Z476,Z4536,Z476,Z476⟩,⟨Z1369,Z5463,Z1369,Z1369⟩,⟨Z2394,Z6660,Z2394,Z2394⟩,⟨Z3399,(R (R Z7227 u82 82) u94 94),Z3399,Z3399⟩⟩,⟨⟨Z695,Z4851,Z695,Z695⟩,⟨(R u63 (R u15 Z1573 15) 63),(R Z5724 u38 38),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u49 Z2701 49),(R Z6807 u94 94),(R u49 Z2701 49),(R u49 Z2701 49)⟩,⟨Z3644,(R Z7345 u94 94),Z3644,Z3644⟩⟩⟩,⟨⟨⟨Z139,Z4005,(R Z7668 u104 104),Z139⟩,⟨(R Z966 u84 84),(R Z5033 u76 76),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R Z1974 u104 104),Z6146,(R Z1974 u104 104),(R Z1974 u104 104)⟩,⟨(R u63 Z3036 63),(R Z6975 u104 104),(R u63 Z3036 63),(R u63 Z3036 63)⟩⟩,⟨⟨(R u15 Z320 15),(R Z4250 u84 84),(R Z7799 u104 104),(R u15 Z320 15)⟩,⟨Z1273,(R (R Z5226 u38 38) u84 84),Z1273,Z1273⟩,⟨Z2237,(R Z6490 u122 122),Z2237,Z2237⟩,⟨(R u127 Z3248 127),(R Z7123 u94 94),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨(R u15 Z529 15),Z4640,(R u15 Z529 15),(R u15 Z529 15)⟩,⟨Z1399,Z5534,Z1399,Z1399⟩,⟨(R u49 Z2510 49),(R Z6720 u94 94),(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨Z3464,(R (R (R Z7247 u82 82) u94 94) u122 122),Z3464,Z3464⟩⟩,⟨⟨(R u15 Z726 15),Z4878,(R u15 Z726 15),(R u15 Z726 15)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z5782 u100 100),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨Z2753,(R Z6831 u94 94),Z2753,Z2753⟩,⟨Z3719,(R Z7381 u104 104),Z3719,Z3719⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3813,(R Z7470 u104 104),(R u65 Z21 65)⟩,⟨(R u79 Z755 79),(R (R Z4929 u76 76) u84 84),(R u79 Z755 79),(R u79 Z755 79)⟩,⟨(R Z1813 u100 100),Z5998,(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨Z2806,Z6858,Z2806,Z2806⟩⟩,⟨⟨(R u1 Z199 1),(R Z4080 u76 76),(R Z7700 u94 94),(R u1 Z199 1)⟩,⟨(R u86 Z1059 86),Z5104,(R u86 Z1059 86),(R u86 Z1059 86)⟩,⟨(R u48 Z2047 48),(R Z6210 u82 82),(R u48 Z2047 48),(R u48 Z2047 48)⟩,⟨(R u63 Z3127 63),(R Z7037 u82 82),(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R u88 Z391 88),Z4419,(R u88 Z391 88),(R u88 Z391 88)⟩,⟨Z1302,(R Z5265 u84 84),Z1302,Z1302⟩,⟨(R Z2321 u47 47),Z6552,(R Z2321 u47 47),(R Z2321 u47 47)⟩,⟨(R u127 (R u124 Z3291 124) 127),(R Z7162 u122 122),(R u127 (R u124 Z3291 124) 127),(R u127 (R u124 Z3291 124) 127)⟩⟩,⟨⟨Z618,Z4756,Z618,Z618⟩,⟨Z1470,(R Z5599 u38 38),Z1470,Z1470⟩,⟨(R u113 Z2538 113),(R Z6748 u82 82),(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨Z3542,(R Z7283 u82 82),Z3542,Z3542⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3873,(R Z7604 u122 122),(R u1 Z38 1)⟩,⟨(R (R Z810 u76 76) u112 112),(R Z4980 u76 76),(R (R Z810 u76 76) u112 112),(R (R Z810 u76 76) u112 112)⟩,⟨(R Z1844 u52 52),(R Z6058 u94 94),(R Z1844 u52 52),(R Z1844 u52 52)⟩,⟨(R u127 Z2852 127),(R Z6884 u82 82),(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨Z247,Z4142,Z7737,Z247⟩,⟨(R u88 Z1159 88),Z5143,(R u88 Z1159 88),(R u88 Z1159 88)⟩,⟨(R u42 Z2137 42),Z6262,(R u42 Z2137 42),(R u42 Z2137 42)⟩,⟨Z3185,Z7063,Z3185,Z3185⟩⟩,⟨⟨(R u65 Z447 65),Z4502,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R (R (R Z1340 u82 82) u94 94) u122 122),Z5419,(R (R (R Z1340 u82 82) u94 94) u122 122),(R (R (R Z1340 u82 82) u94 94) u122 122)⟩,⟨(R u48 Z2351 48),Z6616,(R u48 Z2351 48),(R u48 Z2351 48)⟩,⟨Z3357,(R (R Z7191 u82 82) u94 94),Z3357,Z3357⟩⟩,⟨⟨(R u79 Z660 79),Z4815,(R u79 Z660 79),(R u79 Z660 79)⟩,⟨Z1510,(R Z5679 u38 38),Z1510,Z1510⟩,⟨(R u116 (R u113 Z2622 113) 116),(R Z6768 u94 94),(R u116 (R u113 Z2622 113) 116),(R u116 (R u113 Z2622 113) 116)⟩,⟨Z3615,(R Z7325 u104 104),Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z3939 u38 38),Z7646,(R u1 Z91 1)⟩,⟨Z917,(R Z5011 u76 76),Z917,Z917⟩,⟨Z1956,Z6106,Z1956,Z1956⟩,⟨(R u49 Z2930 49),Z6919,(R u49 Z2930 49),(R u49 Z2930 49)⟩⟩,⟨⟨(R u86 Z290 86),(R Z4206 u84 84),(R Z7765 u122 122),(R u86 Z290 86)⟩,⟨Z1241,Z5191,Z1241,Z1241⟩,⟨(R u42 Z2153 42),Z6410,(R u42 Z2153 42),(R u42 Z2153 42)⟩,⟨(R (R Z3225 u94 94) u122 122),Z7110,(R (R Z3225 u94 94) u122 122),(R (R Z3225 u94 94) u122 122)⟩⟩,⟨⟨Z502,Z4552,Z502,Z502⟩,⟨Z1376,Z5509,Z1376,Z1376⟩,⟨(R Z2398 u112 112),Z6682,(R Z2398 u112 112),(R Z2398 u112 112)⟩,⟨Z3436,(R (R Z7231 u82 82) u104 104),Z3436,Z3436⟩⟩,⟨⟨Z704,Z4858,Z704,Z704⟩,⟨(R u127 (R u79 Z1599 79) 127),Z5744,(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u49 Z2718 49),(R Z6818 u94 94),(R u49 Z2718 49),(R u49 Z2718 49)⟩,⟨Z3661,(R Z7351 u94 94),Z3661,Z3661⟩⟩⟩,⟨⟨⟨Z153,(R Z4012 u100 100),Z7673,Z153⟩,⟨Z973,(R Z5059 u84 84),Z973,Z973⟩,⟨Z1978,Z6162,Z1978,Z1978⟩,⟨(R u127 (R u124 Z3050 124) 127),(R Z6988 u94 94),(R u127 (R u124 Z3050 124) 127),(R u127 (R u124 Z3050 124) 127)⟩⟩,⟨⟨(R u79 Z340 79),Z4326,(R Z7819 u104 104),(R u79 Z340 79)⟩,⟨Z1286,(R Z5235 u84 84),Z1286,Z1286⟩,⟨Z2242,(R (R Z6506 u94 94) u104 104),Z2242,Z2242⟩,⟨(R u127 Z3252 127),(R Z7130 u104 104),(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨(R u79 Z555 79),Z4706,(R u79 Z555 79),(R u79 Z555 79)⟩,⟨Z1406,(R Z5543 u100 100),Z1406,Z1406⟩,⟨(R u49 Z2517 49),Z6727,(R u49 Z2517 49),(R u49 Z2517 49)⟩,⟨Z3489,(R Z7252 u82 82),Z3489,Z3489⟩⟩,⟨⟨(R u15 Z732 15),(R (R Z4904 u76 76) u84 84),(R u15 Z732 15),(R u15 Z732 15)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z5810 u38 38),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R (R Z2776 u22 22) u38 38),(R Z6835 u94 94),(R (R Z2776 u22 22) u38 38),(R (R Z2776 u22 22) u38 38)⟩,⟨Z3738,Z7393,Z3738,Z3738⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3823,Z7569,(R u65 Z25 65)⟩,⟨(R u15 Z760 15),(R Z4952 u76 76),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨Z1819,Z6008,Z1819,Z1819⟩,⟨(R u63 Z2815 63),(R Z6864 u104 104),(R u63 Z2815 63),(R u63 Z2815 63)⟩⟩,⟨⟨(R u1 Z211 1),(R (R Z4087 u38 38) u76 76),(R (R Z7716 u94 94) u104 104),(R u1 Z211 1)⟩,⟨(R u86 Z1112 86),Z5112,(R u86 Z1112 86),(R u86 Z1112 86)⟩,⟨(R Z2053 u38 38),(R Z6218 u82 82),(R Z2053 u38 38),(R Z2053 u38 38)⟩,⟨(R u127 Z3151 127),(R Z7043 u82 82),(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R u1 Z414 1),(R Z4432 u100 100),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1306,(R (R Z5271 u84 84) u100 100),Z1306,Z1306⟩,⟨Z2330,Z6564,Z2330,Z2330⟩,⟨(R u127 (R u124 Z3297 124) 127),(R Z7172 u122 122),(R u127 (R u124 Z3297 124) 127),(R u127 (R u124 Z3297 124) 127)⟩⟩,⟨⟨(R u15 Z622 15),Z4767,(R u15 Z622 15),(R u15 Z622 15)⟩,⟨Z1492,(R Z5609 u100 100),Z1492,Z1492⟩,⟨(R u49 Z2547 49),(R (R Z6753 u82 82) u94 94),(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3559,Z7294,Z3559,Z3559⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3879,(R Z7626 u122 122),(R u1 Z42 1)⟩,⟨(R u49 (R u1 Z830 1) 49),(R Z4990 u76 76),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨Z1899,Z6070,Z1899,Z1899⟩,⟨(R (R Z2882 u24 24) u52 52),Z6891,(R (R Z2882 u24 24) u52 52),(R (R Z2882 u24 24) u52 52)⟩⟩,⟨⟨(R (R Z271 u22 22) u38 38),(R Z4154 u38 38),(R Z7748 u104 104),(R (R Z271 u22 22) u38 38)⟩,⟨Z1181,(R Z5149 u100 100),Z1181,Z1181⟩,⟨(R u42 Z2141 42),Z6280,(R u42 Z2141 42),(R u42 Z2141 42)⟩,⟨Z3192,(R Z7071 u94 94),Z3192,Z3192⟩⟩,⟨⟨Z459,(R Z4518 u38 38),Z459,Z459⟩,⟨Z1349,Z5423,Z1349,Z1349⟩,⟨Z2358,(R Z6636 u104 104),Z2358,Z2358⟩,⟨Z3375,(R Z7215 u82 82),Z3375,Z3375⟩⟩,⟨⟨Z685,Z4820,Z685,Z685⟩,⟨Z1519,(R Z5709 u100 100),Z1519,Z1519⟩,⟨(R u113 Z2633 113),Z6774,(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3619,(R Z7332 u94 94),Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3979,(R Z7651 u122 122),(R u65 Z116 65)⟩,⟨Z934,(R (R Z5016 u76 76) u100 100),Z934,Z934⟩,⟨Z1960,Z6120,Z1960,Z1960⟩,⟨(R u113 Z2955 113),Z6924,(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨Z295,(R Z4212 u84 84),(R Z7777 u104 104),Z295⟩,⟨Z1257,(R (R Z5213 u38 38) u84 84),Z1257,Z1257⟩,⟨Z2189,(R Z6446 u122 122),Z2189,Z2189⟩,⟨(R (R Z3229 u94 94) u122 122),Z7114,(R (R Z3229 u94 94) u122 122),(R (R Z3229 u94 94) u122 122)⟩⟩,⟨⟨(R (R Z509 u76 76) u106 106),(R Z4568 u100 100),(R (R Z509 u76 76) u106 106),(R (R Z509 u76 76) u106 106)⟩,⟨Z1389,Z5518,Z1389,Z1389⟩,⟨(R u127 (R u79 Z2446 79) 127),Z6696,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨Z3452,(R (R Z7238 u82 82) u94 94),Z3452,Z3452⟩⟩,⟨⟨Z712,(R Z4863 u100 100),Z712,Z712⟩,⟨(R Z1628 u24 24),(R (R Z5756 u38 38) u100 100),(R Z1628 u24 24),(R Z1628 u24 24)⟩,⟨(R u113 Z2732 113),(R Z6822 u104 104),(R u113 Z2732 113),(R u113 Z2732 113)⟩,⟨Z3680,Z7357,Z3680,Z3680⟩⟩⟩,⟨⟨⟨Z161,Z4040,(R Z7681 u122 122),Z161⟩,⟨Z1023,(R (R Z5063 u84 84) u100 100),Z1023,Z1023⟩,⟨Z2016,(R Z6174 u82 82),Z2016,Z2016⟩,⟨(R u127 Z3061 127),(R Z7000 u122 122),(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R u79 Z346 79),(R Z4334 u38 38),(R Z7825 u104 104),(R u79 Z346 79)⟩,⟨Z1290,(R Z5244 u84 84),Z1290,Z1290⟩,⟨(R u48 Z2247 48),(R Z6520 u94 94),(R u48 Z2247 48),(R u48 Z2247 48)⟩,⟨(R u127 Z3256 127),(R Z7136 u122 122),(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨Z569,(R Z4736 u76 76),Z569,Z569⟩,⟨(R Z1418 u60 60),(R Z5551 u38 38),(R Z1418 u60 60),(R Z1418 u60 60)⟩,⟨(R u113 Z2526 113),Z6735,(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨Z3496,(R Z7260 u82 82),Z3496,Z3496⟩⟩,⟨⟨(R u79 Z742 79),(R (R Z4911 u76 76) u100 100),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R Z1735 u38 38),Z5867,(R Z1735 u38 38),(R Z1735 u38 38)⟩,⟨Z2787,Z6840,Z2787,Z2787⟩,⟨Z3758,Z7424,Z3758,Z3758⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3763,(R Z7442 u94 94),(R u1 Z6 1)⟩,⟨(R u79 Z747 79),(R (R Z4922 u76 76) u84 84),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨Z1765,(R Z5962 u82 82),Z1765,Z1765⟩,⟨(R u86 Z2794 86),Z6846,(R u86 Z2794 86),(R u86 Z2794 86)⟩⟩,⟨⟨(R (R Z188 u76 76) u84 84),(R (R Z4056 u76 76) u84 84),(R (R Z7690 u94 94) u104 104),(R (R Z188 u76 76) u84 84)⟩,⟨(R Z1046 u22 22),Z5090,(R Z1046 u22 22),(R Z1046 u22 22)⟩,⟨Z2029,(R (R Z6190 u82 82) u94 94),Z2029,Z2029⟩,⟨(R u124 (R u116 Z3114 116) 124),(R Z7018 u104 104),(R u124 (R u116 Z3114 116) 124),(R u124 (R u116 Z3114 116) 124)⟩⟩,⟨⟨(R Z374 u24 24),Z4374,Z7833,(R Z374 u24 24)⟩,⟨Z1295,(R Z5255 u84 84),Z1295,Z1295⟩,⟨(R u48 Z2260 48),Z6538,(R u48 Z2260 48),(R u48 Z2260 48)⟩,⟨(R u127 Z3263 127),(R Z7152 u104 104),(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨Z585,(R (R Z4742 u38 38) u76 76),Z585,Z585⟩,⟨(R (R Z1441 u76 76) u84 84),Z5565,(R (R Z1441 u76 76) u84 84),(R (R Z1441 u76 76) u84 84)⟩,⟨(R u113 Z2531 113),Z6740,(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3517,(R (R Z7272 u82 82) u104 104),Z3517,Z3517⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3831,(R Z7583 u94 94),(R u65 Z30 65)⟩,⟨(R u48 (R u15 Z765 15) 48),(R Z4968 u76 76),(R u48 (R u15 Z765 15) 48),(R u48 (R u15 Z765 15) 48)⟩,⟨Z1827,(R Z6028 u122 122),Z1827,Z1827⟩,⟨(R u127 Z2837 127),Z6870,(R u127 Z2837 127),(R u127 Z2837 127)⟩⟩,⟨⟨(R u65 Z227 65),(R Z4110 u76 76),(R (R Z7726 u94 94) u122 122),(R u65 Z227 65)⟩,⟨Z1142,(R Z5128 u100 100),Z1142,Z1142⟩,⟨Z2096,Z6234,Z2096,Z2096⟩,⟨(R u127 Z3163 127),(R Z7049 u82 82),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R u1 Z426 1),Z4466,(R u1 Z426 1),(R u1 Z426 1)⟩,⟨Z1314,(R (R Z5282 u38 38) u84 84),Z1314,Z1314⟩,⟨Z2342,(R Z6576 u104 104),Z2342,Z2342⟩,⟨Z3322,(R Z7178 u82 82),Z3322,Z3322⟩⟩,⟨⟨(R u79 Z646 79),(R (R Z4775 u38 38) u84 84),(R u79 Z646 79),(R u79 Z646 79)⟩,⟨(R Z1497 u94 94),(R Z5653 u100 100),(R Z1497 u94 94),(R Z1497 u94 94)⟩,⟨(R u116 (R u113 Z2568 113) 116),(R Z6759 u82 82),(R u116 (R u113 Z2568 113) 116),(R u116 (R u113 Z2568 113) 116)⟩,⟨Z3589,Z7301,Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3885,(R Z7638 u94 94),(R u65 Z63 65)⟩,⟨Z878,(R Z5001 u76 76),Z878,Z878⟩,⟨Z1912,Z6084,Z1912,Z1912⟩,⟨(R u116 (R u88 Z2892 88) 116),(R Z6905 u82 82),(R u116 (R u88 Z2892 88) 116),(R u116 (R u88 Z2892 88) 116)⟩⟩,⟨⟨(R u86 Z281 86),Z4178,Z7754,(R u86 Z281 86)⟩,⟨(R u88 (R u86 Z1222 86) 88),(R Z5157 u38 38),(R u88 (R u86 Z1222 86) 88),(R u88 (R u86 Z1222 86) 88)⟩,⟨(R u42 Z2146 42),Z6312,(R u42 Z2146 42),(R u42 Z2146 42)⟩,⟨Z3198,Z7097,Z3198,Z3198⟩⟩,⟨⟨(R u42 Z472 42),Z4533,(R u42 Z472 42),(R u42 Z472 42)⟩,⟨Z1362,(R Z5455 u38 38),Z1362,Z1362⟩,⟨Z2382,(R (R Z6652 u104 104) u122 122),Z2382,Z2382⟩,⟨Z3393,(R Z7222 u82 82),Z3393,Z3393⟩⟩,⟨⟨Z692,Z4848,Z692,Z692⟩,⟨(R u63 (R u15 Z1563 15) 63),(R Z5719 u38 38),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u124 (R u116 Z2684 116) 124),Z6783,(R u124 (R u116 Z2684 116) 124),(R u124 (R u116 Z2684 116) 124)⟩,⟨Z3639,(R Z7342 u122 122),Z3639,Z3639⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3994,(R Z7660 u104 104),(R u65 Z128 65)⟩,⟨Z961,(R (R Z5024 u38 38) u76 76),Z961,Z961⟩,⟨(R Z1971 u104 104),Z6136,(R Z1971 u104 104),(R Z1971 u104 104)⟩,⟨(R Z2987 u60 60),(R Z6970 u122 122),(R Z2987 u60 60),(R Z2987 u60 60)⟩⟩,⟨⟨(R u15 Z309 15),(R Z4234 u84 84),Z7787,(R u15 Z309 15)⟩,⟨Z1265,(R Z5223 u84 84),Z1265,Z1265⟩,⟨Z2224,Z6458,Z2224,Z2224⟩,⟨(R u63 Z3238 63),(R Z7120 u94 94),(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨(R u15 Z519 15),(R Z4604 u38 38),(R u15 Z519 15),(R u15 Z519 15)⟩,⟨Z1395,Z5531,Z1395,Z1395⟩,⟨(R u48 (R Z2477 u47 47) 48),Z6713,(R u48 (R Z2477 u47 47) 48),(R u48 (R Z2477 u47 47) 48)⟩,⟨Z3460,(R (R Z7243 u82 82) u94 94),Z3460,Z3460⟩⟩,⟨⟨(R Z721 u94 94),(R Z4873 u38 38),(R Z721 u94 94),(R Z721 u94 94)⟩,⟨(R u88 Z1650 88),(R Z5765 u100 100),(R u88 Z1650 88),(R u88 Z1650 88)⟩,⟨(R u113 Z2744 113),(R Z6828 u122 122),(R u113 Z2744 113),(R u113 Z2744 113)⟩,⟨Z3690,Z7375,Z3690,Z3690⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3773,(R Z7454 u104 104),(R u1 Z18 1)⟩,⟨(R u79 Z751 79),(R (R Z4926 u76 76) u84 84),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨Z1791,(R Z5986 u94 94),Z1791,Z1791⟩,⟨(R u86 Z2798 86),Z6851,(R u86 Z2798 86),(R u86 Z2798 86)⟩⟩,⟨⟨(R (R (R Z192 u76 76) u84 84) u100 100),(R Z4072 u76 76),(R Z7695 u94 94),(R (R (R Z192 u76 76) u84 84) u100 100)⟩,⟨(R u86 Z1053 86),Z5096,(R u86 Z1053 86),(R u86 Z1053 86)⟩,⟨(R u48 Z2038 48),(R Z6198 u82 82),(R u48 Z2038 48),(R u48 Z2038 48)⟩,⟨Z3124,(R Z7026 u122 122),Z3124,Z3124⟩⟩,⟨⟨(R Z379 u24 24),(R Z4386 u38 38),(R Z7842 u122 122),(R Z379 u24 24)⟩,⟨Z1299,(R Z5260 u84 84),Z1299,Z1299⟩,⟨(R Z2316 u47 47),(R Z6544 u104 104),(R Z2316 u47 47),(R Z2316 u47 47)⟩,⟨(R u63 (R u48 Z3272 48) 63),(R (R Z7157 u104 104) u122 122),(R u63 (R u48 Z3272 48) 63),(R u63 (R u48 Z3272 48) 63)⟩⟩,⟨⟨Z589,(R Z4750 u76 76),Z589,Z589⟩,⟨Z1464,Z5587,Z1464,Z1464⟩,⟨(R u113 Z2535 113),Z6744,(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨Z3536,(R (R (R Z7277 u82 82) u104 104) u122 122),Z3536,Z3536⟩⟩⟩,⟨⟨⟨Z35,Z3861,(R Z7590 u104 104),Z35⟩,⟨(R u79 Z786 79),(R Z4976 u76 76),(R u79 Z786 79),(R u79 Z786 79)⟩,⟨Z1836,Z6038,Z1836,Z1836⟩,⟨(R u127 Z2847 127),(R Z6877 u122 122),(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨(R u65 Z238 65),Z4130,(R Z7734 u104 104),(R u65 Z238 65)⟩,⟨(R Z1154 u24 24),(R Z5138 u100 100),(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨(R Z2133 u106 106),Z6254,(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨Z3175,Z7058,Z3175,Z3175⟩⟩,⟨⟨(R u65 Z440 65),(R Z4478 u38 38),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R (R Z1337 u94 94) u122 122),(R Z5304 u84 84),(R (R Z1337 u94 94) u122 122),(R (R Z1337 u94 94) u122 122)⟩,⟨Z2347,(R Z6602 u104 104),Z2347,Z2347⟩,⟨Z3351,(R Z7184 u82 82),Z3351,Z3351⟩⟩,⟨⟨(R u79 Z657 79),Z4799,(R u79 Z657 79),(R u79 Z657 79)⟩,⟨Z1504,(R (R Z5663 u38 38) u100 100),Z1504,Z1504⟩,⟨(R u49 Z2608 49),Z6764,(R u49 Z2608 49),(R u49 Z2608 49)⟩,⟨Z3602,(R Z7321 u94 94),Z3602,Z3602⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z3907 u84 84),Z7643,(R u65 Z70 65)⟩,⟨(R Z887 u22 22),(R Z5006 u76 76),(R Z887 u22 22),(R Z887 u22 22)⟩,⟨Z1922,(R Z6100 u122 122),Z1922,Z1922⟩,⟨(R u49 Z2920 49),(R Z6911 u82 82),(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨(R u86 Z287 86),(R Z4196 u84 84),Z7759,(R u86 Z287 86)⟩,⟨(R u88 (R Z1233 u84 84) 88),Z5169,(R u88 (R Z1233 u84 84) 88),(R u88 (R Z1233 u84 84) 88)⟩,⟨(R u42 Z2150 42),(R Z6346 u122 122),(R u42 Z2150 42),(R u42 Z2150 42)⟩,⟨Z3211,(R Z7107 u94 94),Z3211,Z3211⟩⟩,⟨⟨(R u42 Z478 42),Z4542,(R u42 Z478 42),(R u42 Z478 42)⟩,⟨Z1370,(R (R Z5464 u38 38) u100 100),Z1370,Z1370⟩,⟨(R (R Z2395 u106 106) u112 112),(R Z6670 u122 122),(R (R Z2395 u106 106) u112 112),(R (R Z2395 u106 106) u112 112)⟩,⟨Z3405,(R Z7228 u82 82),Z3405,Z3405⟩⟩,⟨⟨Z696,Z4853,Z696,Z696⟩,⟨(R u127 (R u79 Z1589 79) 127),Z5729,(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R u49 Z2706 49),Z6808,(R u49 Z2706 49),(R u49 Z2706 49)⟩,⟨Z3654,(R (R Z7346 u94 94) u104 104),Z3654,Z3654⟩⟩⟩,⟨⟨⟨Z141,Z4006,(R Z7669 u104 104),Z141⟩,⟨(R Z967 u84 84),(R Z5044 u76 76),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨Z1975,Z6148,Z1975,Z1975⟩,⟨(R u63 Z3037 63),Z6977,(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R u79 Z328 79),Z4314,(R Z7801 u104 104),(R u79 Z328 79)⟩,⟨Z1282,(R Z5227 u84 84),Z1282,Z1282⟩,⟨Z2238,(R Z6492 u122 122),Z2238,Z2238⟩,⟨(R u127 Z3249 127),(R Z7124 u94 94),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨(R u15 Z531 15),Z4646,(R u15 Z531 15),(R u15 Z531 15)⟩,⟨Z1400,Z5539,Z1400,Z1400⟩,⟨(R u49 Z2511 49),Z6721,(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨Z3465,(R Z7248 u82 82),Z3465,Z3465⟩⟩,⟨⟨(R u15 Z727 15),Z4880,(R u15 Z727 15),(R u15 Z727 15)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5787 u100 100),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨Z2755,(R (R Z6832 u94 94) u104 104),Z2755,Z2755⟩,⟨Z3733,(R (R Z7382 u104 104) u122 122),Z3733,Z3733⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3814,(R (R Z7473 u104 104) u122 122),(R u65 Z22 65)⟩,⟨(R u79 Z757 79),(R (R Z4931 u76 76) u84 84),(R u79 Z757 79),(R u79 Z757 79)⟩,⟨(R Z1814 u100 100),(R Z6002 u104 104),(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨(R u63 Z2808 63),Z6859,(R u63 Z2808 63),(R u63 Z2808 63)⟩⟩,⟨⟨(R u1 Z200 1),(R (R Z4084 u76 76) u100 100),(R (R Z7705 u94 94) u104 104),(R u1 Z200 1)⟩,⟨Z1075,(R Z5105 u100 100),Z1075,Z1075⟩,⟨(R u48 Z2048 48),(R Z6212 u82 82),(R u48 Z2048 48),(R u48 Z2048 48)⟩,⟨(R u63 Z3128 63),(R Z7040 u82 82),(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R u88 Z393 88),Z4422,(R u88 Z393 88),(R u88 Z393 88)⟩,⟨Z1303,(R Z5267 u84 84),Z1303,Z1303⟩,⟨Z2326,Z6554,Z2326,Z2326⟩,⟨(R u127 Z3292 127),Z7163,(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩,⟨⟨(R u15 Z619 15),Z4757,(R u15 Z619 15),(R u15 Z619 15)⟩,⟨Z1471,Z5605,Z1471,Z1471⟩,⟨(R u113 Z2540 113),(R Z6749 u82 82),(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨Z3543,(R (R Z7286 u82 82) u122 122),Z3543,Z3543⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3874,(R Z7611 u122 122),(R u1 Z39 1)⟩,⟨Z811,(R (R Z4981 u76 76) u100 100),Z811,Z811⟩,⟨Z1871,Z6062,Z1871,Z1871⟩,⟨Z2855,Z6885,Z2855,Z2855⟩⟩,⟨⟨(R Z268 u22 22),Z4146,(R Z7740 u122 122),(R Z268 u22 22)⟩,⟨(R u88 Z1161 88),Z5145,(R u88 Z1161 88),(R u88 Z1161 88)⟩,⟨(R u42 Z2138 42),(R Z6266 u104 104),(R u42 Z2138 42),(R u42 Z2138 42)⟩,⟨Z3186,Z7066,Z3186,Z3186⟩⟩,⟨⟨(R u65 Z449 65),Z4510,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1341,Z5420,Z1341,Z1341⟩,⟨(R u48 Z2352 48),Z6622,(R u48 Z2352 48),(R u48 Z2352 48)⟩,⟨Z3359,(R (R Z7195 u82 82) u104 104),Z3359,Z3359⟩⟩,⟨⟨Z669,(R Z4816 u100 100),Z669,Z669⟩,⟨Z1512,Z5701,Z1512,Z1512⟩,⟨(R u116 (R u113 Z2623 113) 116),Z6769,(R u116 (R u113 Z2623 113) 116),(R u116 (R u113 Z2623 113) 116)⟩,⟨Z3616,Z7328,Z3616,Z3616⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),(R Z3974 u76 76),Z7647,(R u1 Z92 1)⟩,⟨Z922,(R (R (R Z5012 u38 38) u76 76) u100 100),Z922,Z922⟩,⟨Z1957,Z6110,Z1957,Z1957⟩,⟨(R u49 Z2932 49),Z6920,(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨Z291,(R Z4209 u84 84),(R Z7768 u122 122),Z291⟩,⟨Z1247,(R Z5208 u84 84),Z1247,Z1247⟩,⟨(R u42 Z2154 42),Z6412,(R u42 Z2154 42),(R u42 Z2154 42)⟩,⟨(R (R Z3226 u94 94) u122 122),(R Z7111 u104 104),(R (R Z3226 u94 94) u122 122),(R (R Z3226 u94 94) u122 122)⟩⟩,⟨⟨(R Z506 u76 76),(R (R Z4554 u38 38) u100 100),(R Z506 u76 76),(R Z506 u76 76)⟩,⟨Z1381,Z5510,Z1381,Z1381⟩,⟨(R Z2399 u106 106),Z6684,(R Z2399 u106 106),(R Z2399 u106 106)⟩,⟨Z3437,(R Z7233 u82 82),Z3437,Z3437⟩⟩,⟨⟨Z706,(R (R Z4859 u38 38) u100 100),Z706,Z706⟩,⟨Z1606,Z5746,Z1606,Z1606⟩,⟨(R u49 Z2719 49),Z6819,(R u49 Z2719 49),(R u49 Z2719 49)⟩,⟨Z3663,(R (R Z7352 u94 94) u122 122),Z3663,Z3663⟩⟩⟩,⟨⟨⟨Z158,(R Z4014 u38 38),(R Z7677 u122 122),Z158⟩,⟨Z978,(R Z5060 u84 84),Z978,Z978⟩,⟨(R Z2001 u47 47),(R Z6166 u122 122),(R Z2001 u47 47),(R Z2001 u47 47)⟩,⟨(R u127 (R u124 Z3051 124) 127),(R Z6994 u104 104),(R u127 (R u124 Z3051 124) 127),(R u127 (R u124 Z3051 124) 127)⟩⟩,⟨⟨(R u79 Z341 79),Z4328,(R Z7821 u104 104),(R u79 Z341 79)⟩,⟨Z1287,(R Z5236 u84 84),Z1287,Z1287⟩,⟨(R u48 (R u42 Z2243 42) 48),(R Z6512 u94 94),(R u48 (R u42 Z2243 42) 48),(R u48 (R u42 Z2243 42) 48)⟩,⟨(R u127 Z3253 127),Z7131,(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R u79 Z556 79),Z4708,(R u79 Z556 79),(R u79 Z556 79)⟩,⟨Z1408,(R Z5546 u100 100),Z1408,Z1408⟩,⟨(R u49 Z2518 49),(R Z6730 u122 122),(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨Z3491,(R Z7255 u82 82),Z3491,Z3491⟩⟩,⟨⟨(R u15 Z735 15),(R Z4907 u76 76),(R u15 Z735 15),(R u15 Z735 15)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z5815 u38 38),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R (R Z2777 u22 22) u38 38),(R Z6837 u94 94),(R (R Z2777 u22 22) u38 38),(R (R Z2777 u22 22) u38 38)⟩,⟨Z3739,(R Z7394 u122 122),Z3739,Z3739⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3826,(R Z7571 u104 104),(R u65 Z26 65)⟩,⟨(R u15 Z761 15),(R Z4955 u76 76),(R u15 Z761 15),(R u15 Z761 15)⟩,⟨Z1820,Z6012,Z1820,Z1820⟩,⟨(R u63 Z2821 63),(R Z6865 u104 104),(R u63 Z2821 63),(R u63 Z2821 63)⟩⟩,⟨⟨(R u1 Z213 1),(R Z4092 u76 76),(R (R (R Z7717 u94 94) u104 104) u122 122),(R u1 Z213 1)⟩,⟨(R u88 (R u86 Z1118 86) 88),Z5114,(R u88 (R u86 Z1118 86) 88),(R u88 (R u86 Z1118 86) 88)⟩,⟨Z2083,(R Z6220 u82 82),Z2083,Z2083⟩,⟨(R u127 Z3152 127),(R Z7044 u82 82),(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R u1 Z415 1),(R Z4434 u38 38),(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1307,(R (R Z5274 u84 84) u100 100),Z1307,Z1307⟩,⟨Z2338,(R Z6566 u122 122),Z2338,Z2338⟩,⟨Z3317,(R Z7173 u82 82),Z3317,Z3317⟩⟩,⟨⟨(R u15 Z630 15),(R Z4770 u84 84),(R u15 Z630 15),(R u15 Z630 15)⟩,⟨Z1493,(R Z5614 u100 100),Z1493,Z1493⟩,⟨(R u49 Z2548 49),(R Z6754 u82 82),(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨Z3566,(R Z7296 u94 94),Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3880,(R Z7629 u122 122),(R u1 Z43 1)⟩,⟨(R u49 (R u1 Z831 1) 49),(R Z4991 u76 76),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨Z1900,(R Z6074 u104 104),Z1900,Z1900⟩,⟨(R Z2883 u24 24),(R Z6894 u104 104),(R Z2883 u24 24),(R Z2883 u24 24)⟩⟩,⟨⟨(R (R Z272 u22 22) u38 38),(R Z4156 u38 38),(R Z7749 u104 104),(R (R Z272 u22 22) u38 38)⟩,⟨(R u88 (R u86 Z1210 86) 88),(R Z5151 u100 100),(R u88 (R u86 Z1210 86) 88),(R u88 (R u86 Z1210 86) 88)⟩,⟨(R u42 Z2142 42),Z6286,(R u42 Z2142 42),(R u42 Z2142 42)⟩,⟨Z3194,Z7073,Z3194,Z3194⟩⟩,⟨⟨Z462,(R Z4520 u38 38),Z462,Z462⟩,⟨Z1350,Z5428,Z1350,Z1350⟩,⟨(R u48 (R u42 Z2360 42) 48),(R Z6638 u104 104),(R u48 (R u42 Z2360 42) 48),(R u48 (R u42 Z2360 42) 48)⟩,⟨Z3376,(R (R Z7216 u82 82) u94 94),Z3376,Z3376⟩⟩,⟨⟨Z688,Z4823,Z688,Z688⟩,⟨(R Z1521 u22 22),(R Z5712 u100 100),(R Z1521 u22 22),(R Z1521 u22 22)⟩,⟨(R u113 Z2634 113),Z6777,(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3620,Z7333,Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3980,(R Z7653 u104 104),(R u65 Z117 65)⟩,⟨Z935,(R (R Z5018 u76 76) u100 100),Z935,Z935⟩,⟨Z1967,Z6122,Z1967,Z1967⟩,⟨(R u113 Z2956 113),(R Z6925 u104 104),(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨Z300,(R (R Z4216 u84 84) u100 100),(R Z7778 u104 104),Z300⟩,⟨Z1259,(R Z5214 u84 84),Z1259,Z1259⟩,⟨(R Z2212 u47 47),(R Z6448 u122 122),(R Z2212 u47 47),(R Z2212 u47 47)⟩,⟨(R u63 Z3232 63),Z7116,(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨(R Z510 u106 106),(R Z4578 u100 100),(R Z510 u106 106),(R Z510 u106 106)⟩,⟨Z1390,Z5520,Z1390,Z1390⟩,⟨(R u127 (R u79 Z2447 79) 127),(R Z6698 u122 122),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨Z3454,(R (R Z7239 u82 82) u94 94),Z3454,Z3454⟩⟩,⟨⟨Z715,(R Z4865 u100 100),Z715,Z715⟩,⟨Z1629,(R (R Z5758 u38 38) u100 100),Z1629,Z1629⟩,⟨(R u113 Z2733 113),Z6823,(R u113 Z2733 113),(R u113 Z2733 113)⟩,⟨Z3683,Z7358,Z3683,Z3683⟩⟩⟩,⟨⟨⟨Z162,Z4046,Z7683,Z162⟩,⟨Z1037,(R (R Z5064 u38 38) u84 84),Z1037,Z1037⟩,⟨(R Z2024 u104 104),(R Z6182 u82 82),(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨(R u127 Z3062 127),(R Z7002 u104 104),(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨Z349,Z4350,(R (R Z7826 u104 104) u122 122),Z349⟩,⟨Z1291,(R Z5246 u84 84),Z1291,Z1291⟩,⟨(R u48 Z2249 48),(R Z6526 u94 94),(R u48 Z2249 48),(R u48 Z2249 48)⟩,⟨(R u127 Z3257 127),(R Z7138 u104 104),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨Z579,(R Z4737 u76 76),Z579,Z579⟩,⟨Z1421,(R Z5554 u38 38),Z1421,Z1421⟩,⟨(R u113 Z2527 113),Z6736,(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨Z3498,(R (R Z7264 u82 82) u122 122),Z3498,Z3498⟩⟩,⟨⟨(R u79 Z743 79),(R (R Z4912 u38 38) u76 76),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R (R Z1759 u100 100) u106 106),Z5938,(R (R Z1759 u100 100) u106 106),(R (R Z1759 u100 100) u106 106)⟩,⟨(R u86 Z2788 86),(R Z6841 u104 104),(R u86 Z2788 86),(R u86 Z2788 86)⟩,⟨Z3759,(R Z7427 u104 104),Z3759,Z3759⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3764,(R Z7446 u104 104),(R u1 Z7 1)⟩,⟨(R u79 Z748 79),(R (R Z4923 u76 76) u84 84),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨Z1770,Z5966,Z1770,Z1770⟩,⟨(R u86 Z2795 86),(R Z6847 u122 122),(R u86 Z2795 86),(R u86 Z2795 86)⟩⟩,⟨⟨(R (R Z189 u76 76) u100 100),(R Z4062 u76 76),(R Z7691 u94 94),(R (R Z189 u76 76) u100 100)⟩,⟨(R Z1048 u22 22),Z5091,(R Z1048 u22 22),(R Z1048 u22 22)⟩,⟨(R u48 Z2035 48),(R (R Z6192 u82 82) u94 94),(R u48 Z2035 48),(R u48 Z2035 48)⟩,⟨(R u124 (R u116 Z3115 116) 124),(R Z7020 u104 104),(R u124 (R u116 Z3115 116) 124),(R u124 (R u116 Z3115 116) 124)⟩⟩,⟨⟨(R Z376 u24 24),Z4378,Z7835,(R Z376 u24 24)⟩,⟨Z1296,(R Z5257 u84 84),Z1296,Z1296⟩,⟨(R (R (R (R Z2290 u76 76) u100 100) u106 106) u112 112),Z6540,(R (R (R (R Z2290 u76 76) u100 100) u106 106) u112 112),(R (R (R (R Z2290 u76 76) u100 100) u106 106) u112 112)⟩,⟨(R u63 Z3266 63),(R Z7153 u104 104),(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨Z586,(R Z4743 u76 76),Z586,Z586⟩,⟨Z1447,Z5576,Z1447,Z1447⟩,⟨(R u113 Z2532 113),(R Z6741 u104 104),(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨Z3521,(R (R Z7273 u82 82) u104 104),Z3521,Z3521⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3832,(R Z7584 u94 94),(R u65 Z31 65)⟩,⟨(R u15 Z766 15),(R (R Z4969 u76 76) u100 100),(R u15 Z766 15),(R u15 Z766 15)⟩,⟨Z1829,Z6030,Z1829,Z1829⟩,⟨(R u127 Z2840 127),(R Z6873 u122 122),(R u127 Z2840 127),(R u127 Z2840 127)⟩⟩,⟨⟨(R u65 Z232 65),(R Z4112 u76 76),(R Z7728 u94 94),(R u65 Z232 65)⟩,⟨Z1145,(R Z5129 u38 38),Z1145,Z1145⟩,⟨Z2109,Z6242,Z2109,Z2109⟩,⟨(R u127 Z3164 127),(R (R Z7052 u82 82) u122 122),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨Z429,Z4470,Z429,Z429⟩,⟨Z1317,(R (R Z5284 u38 38) u84 84),Z1317,Z1317⟩,⟨Z2343,Z6584,Z2343,Z2343⟩,⟨Z3324,(R Z7180 u82 82),Z3324,Z3324⟩⟩,⟨⟨(R u79 Z647 79),(R Z4776 u84 84),(R u79 Z647 79),(R u79 Z647 79)⟩,⟨Z1499,(R Z5654 u38 38),Z1499,Z1499⟩,⟨(R u116 (R u113 Z2570 113) 116),(R Z6760 u82 82),(R u116 (R u113 Z2570 113) 116),(R u116 (R u113 Z2570 113) 116)⟩,⟨Z3591,Z7303,Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3886,(R Z7639 u94 94),(R u65 Z65 65)⟩,⟨Z879,(R (R Z5002 u76 76) u100 100),Z879,Z879⟩,⟨Z1918,Z6088,Z1918,Z1918⟩,⟨(R u116 (R u88 Z2898 88) 116),(R (R Z6906 u82 82) u94 94),(R u116 (R u88 Z2898 88) 116),(R u116 (R u88 Z2898 88) 116)⟩⟩,⟨⟨(R u86 Z283 86),Z4186,Z7755,(R u86 Z283 86)⟩,⟨(R u88 (R u86 Z1223 86) 88),(R Z5160 u38 38),(R u88 (R u86 Z1223 86) 88),(R u88 (R u86 Z1223 86) 88)⟩,⟨(R u42 Z2147 42),(R Z6322 u104 104),(R u42 Z2147 42),(R u42 Z2147 42)⟩,⟨Z3200,Z7098,Z3200,Z3200⟩⟩,⟨⟨(R u42 Z474 42),Z4534,(R u42 Z474 42),(R u42 Z474 42)⟩,⟨Z1363,Z5458,Z1363,Z1363⟩,⟨Z2383,Z6654,Z2383,Z2383⟩,⟨Z3395,(R Z7223 u82 82),Z3395,Z3395⟩⟩,⟨⟨Z693,(R Z4849 u100 100),Z693,Z693⟩,⟨(R u63 (R u15 Z1569 15) 63),(R Z5720 u38 38),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u116 (R (R Z2696 u84 84) u100 100) 116),(R Z6786 u104 104),(R u116 (R (R Z2696 u84 84) u100 100) 116),(R u116 (R (R Z2696 u84 84) u100 100) 116)⟩,⟨Z3641,(R Z7343 u94 94),Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3998,Z7662,(R u65 Z129 65)⟩,⟨(R Z964 u84 84),(R (R Z5026 u38 38) u76 76),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨(R Z1972 u104 104),Z6140,(R Z1972 u104 104),(R Z1972 u104 104)⟩,⟨Z3018,(R Z6971 u94 94),Z3018,Z3018⟩⟩,⟨⟨(R u15 Z314 15),(R Z4242 u84 84),(R Z7793 u122 122),(R u15 Z314 15)⟩,⟨Z1267,(R Z5224 u84 84),Z1267,Z1267⟩,⟨Z2229,(R Z6466 u104 104),Z2229,Z2229⟩,⟨(R u63 Z3241 63),(R (R Z7121 u94 94) u104 104),(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨(R u15 Z524 15),(R Z4610 u38 38),(R u15 Z524 15),(R u15 Z524 15)⟩,⟨Z1396,(R Z5532 u100 100),Z1396,Z1396⟩,⟨(R u48 (R Z2478 u47 47) 48),(R Z6714 u82 82),(R u48 (R Z2478 u47 47) 48),(R u48 (R Z2478 u47 47) 48)⟩,⟨Z3462,(R (R Z7244 u82 82) u94 94),Z3462,Z3462⟩⟩,⟨⟨(R Z722 u94 94),(R Z4875 u38 38),(R Z722 u94 94),(R Z722 u94 94)⟩,⟨(R Z1655 u94 94),(R Z5767 u100 100),(R Z1655 u94 94),(R Z1655 u94 94)⟩,⟨(R u113 Z2745 113),(R Z6829 u94 94),(R u113 Z2745 113),(R u113 Z2745 113)⟩,⟨Z3697,(R Z7378 u104 104),Z3697,Z3697⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3774,(R Z7460 u122 122),(R u65 Z19 65)⟩,⟨(R u79 Z752 79),(R (R (R Z4927 u76 76) u84 84) u100 100),(R u79 Z752 79),(R u79 Z752 79)⟩,⟨Z1809,Z5990,Z1809,Z1809⟩,⟨(R u86 Z2799 86),(R Z6855 u122 122),(R u86 Z2799 86),(R u86 Z2799 86)⟩⟩,⟨⟨(R (R (R Z193 u76 76) u84 84) u100 100),(R Z4074 u76 76),(R (R Z7696 u94 94) u122 122),(R (R (R Z193 u76 76) u84 84) u100 100)⟩,⟨(R u86 Z1057 86),Z5102,(R u86 Z1057 86),(R u86 Z1057 86)⟩,⟨(R u48 Z2039 48),(R Z6202 u82 82),(R u48 Z2039 48),(R u48 Z2039 48)⟩,⟨(R u63 Z3125 63),Z7027,(R u63 Z3125 63),(R u63 Z3125 63)⟩⟩,⟨⟨(R u88 Z382 88),Z4410,(R Z7845 u122 122),(R u88 Z382 88)⟩,⟨Z1300,(R Z5262 u84 84),Z1300,Z1300⟩,⟨(R Z2318 u47 47),Z6546,(R Z2318 u47 47),(R Z2318 u47 47)⟩,⟨(R u63 Z3273 63),Z7158,(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩,⟨⟨Z590,(R Z4751 u84 84),Z590,Z590⟩,⟨Z1465,(R Z5589 u38 38),Z1465,Z1465⟩,⟨(R u113 Z2536 113),Z6746,(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨Z3539,(R Z7278 u82 82),Z3539,Z3539⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3866,Z7592,(R u1 Z36 1)⟩,⟨(R u79 Z787 79),(R Z4978 u76 76),(R u79 Z787 79),(R u79 Z787 79)⟩,⟨Z1840,Z6050,Z1840,Z1840⟩,⟨(R u127 Z2849 127),(R Z6880 u122 122),(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨(R u65 Z239 65),Z4134,Z7735,(R u65 Z239 65)⟩,⟨(R u88 Z1156 88),(R Z5139 u38 38),(R u88 Z1156 88),(R u88 Z1156 88)⟩,⟨(R Z2134 u106 106),Z6256,(R Z2134 u106 106),(R Z2134 u106 106)⟩,⟨Z3177,(R Z7061 u104 104),Z3177,Z3177⟩⟩,⟨⟨(R u65 Z441 65),Z4482,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R (R Z1338 u82 82) u122 122),(R Z5311 u84 84),(R (R Z1338 u82 82) u122 122),(R (R Z1338 u82 82) u122 122)⟩,⟨Z2348,Z6610,Z2348,Z2348⟩,⟨Z3352,(R Z7186 u82 82),Z3352,Z3352⟩⟩,⟨⟨(R u79 Z658 79),Z4813,(R u79 Z658 79),(R u79 Z658 79)⟩,⟨Z1506,(R Z5671 u100 100),Z1506,Z1506⟩,⟨(R u49 Z2610 49),Z6766,(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3613,Z7322,Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R Z87 u82 82),Z3927,Z7644,(R Z87 u82 82)⟩,⟨Z888,(R Z5007 u76 76),Z888,Z888⟩,⟨Z1923,(R Z6102 u82 82),Z1923,Z1923⟩,⟨(R u49 Z2921 49),(R (R Z6916 u82 82) u122 122),(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨Z288,(R Z4198 u84 84),Z7761,Z288⟩,⟨Z1235,Z5180,Z1235,Z1235⟩,⟨(R u42 Z2151 42),(R Z6348 u122 122),(R u42 Z2151 42),(R u42 Z2151 42)⟩,⟨Z3217,Z7108,Z3217,Z3217⟩⟩,⟨⟨Z480,Z4544,Z480,Z480⟩,⟨Z1371,(R Z5473 u38 38),Z1371,Z1371⟩,⟨(R (R Z2396 u106 106) u112 112),(R Z6672 u122 122),(R (R Z2396 u106 106) u112 112),(R (R Z2396 u106 106) u112 112)⟩,⟨Z3418,(R Z7229 u82 82),Z3418,Z3418⟩⟩,⟨⟨Z697,Z4854,Z697,Z697⟩,⟨(R u127 (R u79 Z1595 79) 127),Z5731,(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u49 Z2707 49),(R Z6811 u104 104),(R u49 Z2707 49),(R u49 Z2707 49)⟩,⟨Z3656,(R Z7348 u94 94),Z3656,Z3656⟩⟩⟩,⟨⟨⟨Z147,Z4007,(R Z7671 u104 104),Z147⟩,⟨Z969,(R Z5046 u76 76),Z969,Z969⟩,⟨(R Z1976 u104 104),Z6150,(R Z1976 u104 104),(R Z1976 u104 104)⟩,⟨(R u127 (R u124 Z3045 124) 127),Z6978,(R u127 (R u124 Z3045 124) 127),(R u127 (R u124 Z3045 124) 127)⟩⟩,⟨⟨(R u79 Z331 79),Z4318,(R (R Z7802 u104 104) u122 122),(R u79 Z331 79)⟩,⟨Z1283,(R Z5232 u84 84),Z1283,Z1283⟩,⟨Z2240,(R Z6494 u94 94),Z2240,Z2240⟩,⟨(R u127 Z3250 127),(R Z7126 u94 94),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨(R u79 Z550 79),Z4690,(R u79 Z550 79),(R u79 Z550 79)⟩,⟨Z1402,Z5541,Z1402,Z1402⟩,⟨(R u49 Z2514 49),(R Z6724 u104 104),(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨Z3467,(R (R Z7250 u82 82) u104 104),Z3467,Z3467⟩⟩,⟨⟨(R u15 Z728 15),Z4882,(R u15 Z728 15),(R u15 Z728 15)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z5793 u38 38),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨Z2764,(R Z6833 u94 94),Z2764,Z2764⟩,⟨Z3735,(R Z7387 u122 122),Z3735,Z3735⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3816,Z7479,(R u65 Z23 65)⟩,⟨Z758,(R (R Z4934 u76 76) u84 84),Z758,Z758⟩,⟨(R Z1815 u100 100),(R Z6004 u104 104),(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨(R u63 Z2811 63),(R Z6862 u122 122),(R u63 Z2811 63),(R u63 Z2811 63)⟩⟩,⟨⟨(R u1 Z201 1),(R (R Z4085 u38 38) u76 76),(R (R Z7713 u94 94) u104 104),(R u1 Z201 1)⟩,⟨(R u88 (R u86 Z1105 86) 88),(R Z5106 u38 38),(R u88 (R u86 Z1105 86) 88),(R u88 (R u86 Z1105 86) 88)⟩,⟨Z2049,(R Z6214 u82 82),Z2049,Z2049⟩,⟨(R u63 Z3137 63),(R Z7041 u82 82),(R u63 Z3137 63),(R u63 Z3137 63)⟩⟩,⟨⟨(R u88 Z396 88),Z4426,(R u88 Z396 88),(R u88 Z396 88)⟩,⟨Z1304,(R (R (R Z5268 u38 38) u84 84) u100 100),Z1304,Z1304⟩,⟨Z2327,Z6556,Z2327,Z2327⟩,⟨(R u127 Z3294 127),(R Z7166 u122 122),(R u127 Z3294 127),(R u127 Z3294 127)⟩⟩,⟨⟨(R u15 Z620 15),(R Z4758 u100 100),(R u15 Z620 15),(R u15 Z620 15)⟩,⟨Z1490,Z5607,Z1490,Z1490⟩,⟨Z2541,(R Z6751 u82 82),Z2541,Z2541⟩,⟨Z3553,(R (R Z7289 u82 82) u122 122),Z3553,Z3553⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3875,(R (R Z7617 u104 104) u122 122),(R u1 Z40 1)⟩,⟨(R u49 (R u1 Z821 1) 49),(R (R Z4982 u38 38) u76 76),(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨(R Z1894 u38 38),Z6064,(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨Z2859,Z6889,Z2859,Z2859⟩⟩,⟨⟨(R Z269 u38 38),Z4148,(R Z7741 u104 104),(R Z269 u38 38)⟩,⟨(R u88 Z1162 88),Z5147,(R u88 Z1162 88),(R u88 Z1162 88)⟩,⟨(R u42 Z2139 42),Z6270,(R u42 Z2139 42),(R u42 Z2139 42)⟩,⟨Z3188,(R Z7067 u122 122),Z3188,Z3188⟩⟩,⟨⟨(R u65 Z450 65),(R Z4514 u100 100),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1343,(R Z5421 u100 100),Z1343,Z1343⟩,⟨(R u42 Z2354 42),(R Z6628 u122 122),(R u42 Z2354 42),(R u42 Z2354 42)⟩,⟨Z3372,(R Z7197 u82 82),Z3372,Z3372⟩⟩,⟨⟨Z671,(R Z4817 u38 38),Z671,Z671⟩,⟨Z1513,Z5706,Z1513,Z1513⟩,⟨(R u116 (R u113 Z2624 113) 116),Z6770,(R u116 (R u113 Z2624 113) 116),(R u116 (R u113 Z2624 113) 116)⟩,⟨Z3617,Z7330,Z3617,Z3617⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z3976 u76 76),Z7648,(R u1 Z104 1)⟩,⟨Z923,(R (R Z5013 u76 76) u100 100),Z923,Z923⟩,⟨Z1958,Z6112,Z1958,Z1958⟩,⟨(R u113 Z2952 113),(R Z6921 u94 94),(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R u86 Z292 86),(R Z4210 u84 84),(R Z7769 u104 104),(R u86 Z292 86)⟩,⟨Z1248,(R Z5211 u84 84),Z1248,Z1248⟩,⟨(R u42 Z2155 42),Z6430,(R u42 Z2155 42),(R u42 Z2155 42)⟩,⟨(R Z3227 u94 94),Z7112,(R Z3227 u94 94),(R Z3227 u94 94)⟩⟩,⟨⟨(R (R Z507 u76 76) u106 106),(R Z4558 u100 100),(R (R Z507 u76 76) u106 106),(R (R Z507 u76 76) u106 106)⟩,⟨Z1382,(R Z5511 u100 100),Z1382,Z1382⟩,⟨(R (R Z2400 u106 106) u112 112),(R Z6686 u122 122),(R (R Z2400 u106 106) u112 112),(R (R Z2400 u106 106) u112 112)⟩,⟨Z3446,(R Z7236 u82 82),Z3446,Z3446⟩⟩,⟨⟨Z708,(R Z4860 u100 100),Z708,Z708⟩,⟨Z1619,Z5751,Z1619,Z1619⟩,⟨(R u113 Z2727 113),Z6820,(R u113 Z2727 113),(R u113 Z2727 113)⟩,⟨Z3665,(R Z7355 u104 104),Z3665,Z3665⟩⟩⟩,⟨⟨⟨Z159,Z4030,Z7678,Z159⟩,⟨Z984,(R Z5061 u84 84),Z984,Z984⟩,⟨(R Z2002 u47 47),(R Z6168 u122 122),(R Z2002 u47 47),(R Z2002 u47 47)⟩,⟨(R u127 Z3056 127),Z6995,(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R u79 Z343 79),(R Z4331 u100 100),(R (R Z7822 u104 104) u122 122),(R u79 Z343 79)⟩,⟨Z1288,(R (R Z5237 u84 84) u100 100),Z1288,Z1288⟩,⟨(R u42 Z2244 42),(R Z6514 u94 94),(R u42 Z2244 42),(R u42 Z2244 42)⟩,⟨(R u127 Z3254 127),Z7132,(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R u79 Z557 79),Z4726,(R u79 Z557 79),(R u79 Z557 79)⟩,⟨Z1411,(R Z5548 u100 100),Z1411,Z1411⟩,⟨(R u49 Z2524 49),(R Z6731 u82 82),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3493,(R (R Z7256 u82 82) u122 122),Z3493,Z3493⟩⟩,⟨⟨(R u15 Z736 15),(R Z4909 u76 76),(R u15 Z736 15),(R u15 Z736 15)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5827,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R (R Z2778 u22 22) u38 38),(R (R Z6838 u94 94) u122 122),(R (R Z2778 u22 22) u38 38),(R (R Z2778 u22 22) u38 38)⟩,⟨Z3741,(R Z7412 u94 94),Z3741,Z3741⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3827,(R Z7577 u122 122),(R u65 Z27 65)⟩,⟨(R u48 (R u15 Z762 15) 48),(R (R Z4957 u38 38) u76 76),(R u48 (R u15 Z762 15) 48),(R u48 (R u15 Z762 15) 48)⟩,⟨Z1822,Z6016,Z1822,Z1822⟩,⟨(R u63 Z2824 63),(R Z6867 u104 104),(R u63 Z2824 63),(R u63 Z2824 63)⟩⟩,⟨⟨(R u65 Z221 65),(R Z4098 u76 76),(R Z7718 u94 94),(R u65 Z221 65)⟩,⟨(R (R u86 (R Z1127 u82 82) 86) u94 94),Z5115,(R (R u86 (R Z1127 u82 82) 86) u94 94),(R (R u86 (R Z1127 u82 82) 86) u94 94)⟩,⟨(R u42 Z2084 42),(R Z6226 u82 82),(R u42 Z2084 42),(R u42 Z2084 42)⟩,⟨(R u127 Z3153 127),(R (R Z7046 u82 82) u104 104),(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R u1 Z420 1),Z4450,(R u1 Z420 1),(R u1 Z420 1)⟩,⟨Z1308,(R (R Z5276 u84 84) u100 100),Z1308,Z1308⟩,⟨Z2339,(R Z6568 u122 122),Z2339,Z2339⟩,⟨Z3318,(R Z7175 u82 82),Z3318,Z3318⟩⟩,⟨⟨(R u15 Z634 15),(R Z4772 u84 84),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨(R Z1494 u94 94),(R Z5617 u38 38),(R Z1494 u94 94),(R Z1494 u94 94)⟩,⟨(R u49 Z2549 49),(R Z6755 u82 82),(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3575,Z7297,Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3881,(R Z7632 u122 122),(R u1 Z44 1)⟩,⟨(R u113 (R u65 Z853 65) 113),(R (R Z4992 u76 76) u100 100),(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨Z1901,Z6078,Z1901,Z1901⟩,⟨(R (R Z2884 u24 24) u52 52),Z6895,(R (R Z2884 u24 24) u52 52),(R (R Z2884 u24 24) u52 52)⟩⟩,⟨⟨(R (R Z273 u22 22) u38 38),Z4158,(R Z7750 u104 104),(R (R Z273 u22 22) u38 38)⟩,⟨(R u88 (R u86 Z1211 86) 88),(R Z5152 u100 100),(R u88 (R u86 Z1211 86) 88),(R u88 (R u86 Z1211 86) 88)⟩,⟨(R u42 Z2143 42),(R Z6290 u122 122),(R u42 Z2143 42),(R u42 Z2143 42)⟩,⟨Z3195,(R Z7081 u122 122),Z3195,Z3195⟩⟩,⟨⟨(R u42 Z463 42),Z4522,(R u42 Z463 42),(R u42 Z463 42)⟩,⟨Z1355,Z5430,Z1355,Z1355⟩,⟨(R u48 (R u42 Z2361 42) 48),(R Z6640 u104 104),(R u48 (R u42 Z2361 42) 48),(R u48 (R u42 Z2361 42) 48)⟩,⟨Z3378,(R Z7217 u82 82),Z3378,Z3378⟩⟩,⟨⟨Z689,Z4825,Z689,Z689⟩,⟨(R Z1522 u22 22),(R Z5714 u100 100),(R Z1522 u22 22),(R Z1522 u22 22)⟩,⟨(R u113 Z2635 113),(R Z6778 u122 122),(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3632,(R Z7336 u104 104),Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z3982 u84 84),Z7655,(R u65 Z118 65)⟩,⟨Z940,(R (R Z5020 u76 76) u100 100),Z940,Z940⟩,⟨Z1968,(R Z6126 u94 94),Z1968,Z1968⟩,⟨(R u113 Z2958 113),Z6928,(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R u15 Z302 15),(R (R Z4218 u38 38) u84 84),(R Z7780 u104 104),(R u15 Z302 15)⟩,⟨Z1260,(R Z5217 u84 84),Z1260,Z1260⟩,⟨(R Z2214 u47 47),(R Z6452 u94 94),(R Z2214 u47 47),(R Z2214 u47 47)⟩,⟨(R u63 Z3233 63),(R Z7117 u122 122),(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨(R (R Z511 u76 76) u106 106),(R Z4580 u100 100),(R (R Z511 u76 76) u106 106),(R (R Z511 u76 76) u106 106)⟩,⟨Z1392,Z5521,Z1392,Z1392⟩,⟨(R u48 Z2465 48),(R Z6700 u122 122),(R u48 Z2465 48),(R u48 Z2465 48)⟩,⟨Z3455,(R (R Z7240 u82 82) u94 94),Z3455,Z3455⟩⟩,⟨⟨(R Z718 u94 94),(R Z4867 u100 100),(R Z718 u94 94),(R Z718 u94 94)⟩,⟨(R Z1630 u24 24),(R (R Z5760 u38 38) u100 100),(R Z1630 u24 24),(R Z1630 u24 24)⟩,⟨(R u113 Z2738 113),Z6824,(R u113 Z2738 113),(R u113 Z2738 113)⟩,⟨Z3684,Z7360,Z3684,Z3684⟩⟩⟩,⟨⟨⟨Z163,(R Z4050 u76 76),(R Z7684 u122 122),Z163⟩,⟨Z1038,(R Z5070 u84 84),Z1038,Z1038⟩,⟨(R Z2025 u104 104),(R Z6184 u82 82),(R Z2025 u104 104),(R Z2025 u104 104)⟩,⟨(R u127 Z3063 127),(R Z7009 u104 104),(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨Z353,Z4358,(R Z7828 u104 104),Z353⟩,⟨Z1292,(R Z5247 u84 84),Z1292,Z1292⟩,⟨(R u48 (R u42 Z2253 42) 48),(R (R Z6530 u94 94) u122 122),(R u48 (R u42 Z2253 42) 48),(R u48 (R u42 Z2253 42) 48)⟩,⟨(R u127 Z3259 127),Z7141,(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨Z580,(R Z4739 u76 76),Z580,Z580⟩,⟨(R u124 Z1424 124),(R Z5556 u38 38),(R u124 Z1424 124),(R u124 Z1424 124)⟩,⟨(R u113 Z2528 113),(R Z6737 u94 94),(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨Z3500,(R (R Z7265 u82 82) u104 104),Z3500,Z3500⟩⟩,⟨⟨(R u79 Z744 79),(R Z4915 u76 76),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R (R Z1760 u100 100) u106 106),Z5954,(R (R Z1760 u100 100) u106 106),(R (R Z1760 u100 100) u106 106)⟩,⟨(R u86 Z2789 86),Z6842,(R u86 Z2789 86),(R u86 Z2789 86)⟩,⟨Z3760,Z7429,Z3760,Z3760⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p30866 ok30866)
