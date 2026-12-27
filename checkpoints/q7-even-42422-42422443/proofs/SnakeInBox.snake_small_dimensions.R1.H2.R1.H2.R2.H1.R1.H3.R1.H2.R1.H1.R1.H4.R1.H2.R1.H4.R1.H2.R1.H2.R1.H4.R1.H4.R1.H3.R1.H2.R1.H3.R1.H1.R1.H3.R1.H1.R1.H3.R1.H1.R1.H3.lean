import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H1_R1_H3_R1_H1_R1_H3_R1_H1_R1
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
private def s33661 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3162467) (lf 882806686598234124) (lf 57349)) (node (lf 56628540203047) (lf 138551887888408) (lf 8117459206319666413624) (lf 56628540203047)) (node (lf 102158438020456222141603906) (lf 8265105220901695832128) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 16846315731) (lf 122606687223846) (lf 16846315731) (lf 16846315731))) (node (node (lf 109960827576452) (lf 13087653934) (lf 882786895388966932) (lf 109960827576452)) (node (lf 64325524332597) (lf 981894680399265820) (lf 990899677141106756) (lf 64325524332597)) (node (lf 15101272279) (lf 1008926169741606996) (lf 15101272279) (lf 15101272279)) (node (lf 68727329235005) (lf 122608834625596) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 46732801187861) (lf 117660831105108) (lf 5369200676) (lf 46732801187861)) (node (lf 68723570860061) (lf 13423345728) (lf 68723570860061) (lf 68723570860061)) (node (lf 1843297) (lf 122604674154504) (lf 1843297) (lf 1843297)) (node (lf 3211529) (lf 990902981514461258) (lf 3211529) (lf 3211529))) (node (node (lf 85837127663780156267462668) (lf 927853683088670736) (lf 972878680487821354) (lf 85837127663780156267462668)) (node (lf 8486466157489772093634) (lf 927853685504589876) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 1108016365720617126) (lf 1004418175557320724) (lf 1108016365720617126) (lf 1108016365720617126)) (node (lf 3506491) (lf 7969660047360073564168) (lf 3506491) (lf 3506491)))) (node (node (node (lf 1204363) (lf 3277173) (lf 945863679390810124) (lf 1204363)) (node (lf 10994736881380117200906) (lf 981902372551442456) (lf 9003002001051137835064) (lf 10994736881380117200906)) (node (lf 48933972369429) (lf 1135020369217814606) (lf 48933972369429) (lf 48933972369429)) (node (lf 16443662517) (lf 107758515421226) (lf 16443662517) (lf 16443662517))) (node (node (lf 1206980094371930116) (lf 14631067738) (lf 9002902902068126203924) (lf 1206980094371930116)) (node (lf 134152566751380) (lf 981870486714220572) (lf 1098997064119550032) (lf 134152566751380)) (node (lf 138003542139035) (lf 107764958093380) (lf 138003542139035) (lf 138003542139035)) (node (lf 1056863) (lf 891820491177246788) (lf 1056863) (lf 1056863))) (node (node (lf 5838675991) (lf 810727101253746704) (lf 111056043720740) (lf 5838675991)) (node (lf 1564847) (lf 13826097230) (lf 1564847) (lf 1564847)) (node (lf 1153045214564941984) (lf 122607894986764) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 3178773) (lf 6980100176) (lf 3178773) (lf 3178773))) (node (node (lf 778255) (lf 8265123208911926280208) (lf 990902974870536234) (lf 778255)) (node (lf 58829174300683) (lf 8265105214304626065460) (lf 58829174300683) (lf 58829174300683)) (node (lf 16175161549) (lf 105015306240036) (lf 16175161549) (lf 16175161549)) (node (lf 3162439) (lf 9002812823478508863496) (lf 3162439) (lf 3162439)))) (node (node (node (lf 10000343173) (lf 3539327) (lf 891794094777729044) (lf 10000343173)) (node (lf 1466419) (lf 10469670940) (lf 115454224498748) (lf 1466419)) (node (lf 64327135043605) (lf 1008919579919646798) (lf 64327135043605) (lf 64327135043605)) (node (lf 16577896665) (lf 882803389875388466) (lf 16577896665) (lf 16577896665))) (node (node (lf 13892968591) (lf 112163273736244) (lf 828753594659684388) (lf 13892968591)) (node (lf 7010591510958326464662) (lf 13691633710) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 68725718605853) (lf 74773166325768) (lf 68725718605853) (lf 68725718605853)) (node (lf 2023663) (lf 1004423676336767044) (lf 2023663) (lf 2023663))) (node (node (lf 48932092846089) (lf 8855139796094808195088) (lf 1098999263142838308) (lf 48932092846089)) (node (lf 1630403) (lf 131955757547606) (lf 1630403) (lf 1630403)) (node (lf 1925351) (lf 118760074313740) (lf 1925351) (lf 1925351)) (node (lf 3522847) (lf 990910671653404760) (lf 3522847) (lf 3522847))) (node (node (lf 8191210140627507527822) (lf 1638424) (lf 972875381952970802) (lf 8191210140627507527822)) (node (lf 8634058123378647646346) (lf 8265006138411358617658) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 7584211051) (lf 6375997476) (lf 7584211051) (lf 7584211051)) (node (lf 3244369) (lf 945830694042075144) (lf 3244369) (lf 3244369)))) (node (node (node (lf 13355901063) (lf 13087506460) (lf 1098959680723828756) (lf 13355901063)) (node (lf 8929043885775664726162) (lf 900822190524940316) (lf 7969885260326791331908) (lf 8929043885775664726162)) (node (lf 9076798002144061571270) (lf 1135030265090900064) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 8255266907) (lf 882810542673657912) (lf 8255266907) (lf 8255266907))) (node (node (lf 82814444134824463330082835) (lf 13691846819) (lf 972875381952888868) (lf 82814444134824463330082835)) (node (lf 12953526453) (lf 105565330604086) (lf 12953526453) (lf 12953526453)) (node (lf 139103322218653) (lf 909832137216704520) (lf 139103322218653) (lf 139103322218653)) (node (lf 2105585) (lf 990900776048754758) (lf 2105585) (lf 2105585))) (node (node (lf 14698127515) (lf 7600869285471334072336) (lf 990883183661121574) (lf 14698127515)) (node (lf 1026930679425286276) (lf 837768492375031860) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 7852564517) (lf 1004400583371014164) (lf 7852564517) (lf 7852564517)) (node (lf 3359023) (lf 74769206706184) (lf 3359023) (lf 3359023))) (node (node (lf 15101075617) (lf 109963377033240) (lf 882806686598266936) (lf 15101075617)) (node (lf 1071978770998051014) (lf 109964048367680) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 70926084153425) (lf 134155384815652) (lf 70926084153425) (lf 70926084153425)) (node (lf 3342681) (lf 101158828146700) (lf 3342681) (lf 3342681))))) (node (node (node (node (lf 155655) (lf 3178857) (lf 972878680487821324) (lf 155655)) (node (lf 127005875364007) (lf 119860458373144) (lf 8117477220718175928376) (lf 127005875364007)) (node (lf 102158438020456222074355730) (lf 113263389507662) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 2007157) (lf 1004421475300212774) (lf 2007157) (lf 2007157))) (node (node (lf 5033271307) (lf 13087752250) (lf 945837291111677972) (lf 5033271307)) (node (lf 33538661720085) (lf 927853683893977116) (lf 990900775847329862) (lf 33538661720085)) (node (lf 1794139) (lf 1135030259721961556) (lf 1794139) (lf 1794139)) (node (lf 14020102025499227422780) (lf 115461539381308) (lf 14020102025499227422780) (lf 14020102025499227422780))) (node (node (lf 83418980840616371454885892) (lf 123156241842260) (lf 6979813412) (lf 83418980840616371454885892)) (node (lf 68723570810909) (lf 117660629778496) (lf 68723570810909) (lf 68723570810909)) (node (lf 53332555735073) (lf 81370235961356) (lf 53332555735073) (lf 53332555735073)) (node (lf 3178765) (lf 111057654505546) (lf 3178765) (lf 3178765))) (node (node (lf 87971467575444) (lf 1080976070419546128) (lf 111055640952874) (lf 87971467575444)) (node (lf 8486466157489704943750) (lf 1008918478797406260) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 197919140266084) (lf 990896931314827284) (lf 197919140266084) (lf 197919140266084)) (node (lf 3408193) (lf 828737101985251336) (lf 3408193) (lf 3408193)))) (node (node (node (lf 7158066364012550996100) (lf 3449251) (lf 118753162035212) (lf 7158066364012550996100)) (node (lf 11142328850567594819598) (lf 1008926169741606936) (lf 945863679390810172) (lf 11142328850567594819598)) (node (lf 64327135158341) (lf 131954818023508) (lf 64327135158341) (lf 64327135158341)) (node (lf 16443547829) (lf 122609103093802) (lf 16443547829) (lf 16443547829))) (node (node (lf 5301739535) (lf 16107044899) (lf 990873288056635412) (lf 5301739535)) (node (lf 31339772796951) (lf 8043744272225569259548) (lf 8117540285406610391122) (lf 31339772796951)) (node (lf 138003407790235) (lf 115461539487826) (lf 138003407790235) (lf 138003407790235)) (node (lf 974959) (lf 1004413780731969604) (lf 974959) (lf 974959))) (node (node (lf 12282159251) (lf 79170474541072) (lf 1098989367538040868) (lf 12282159251)) (node (lf 96718788228421268288241696) (lf 16107798640) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 942181) (lf 107758515421196) (lf 942181) (lf 942181)) (node (lf 3326229) (lf 972892981051457618) (lf 3326229) (lf 3326229))) (node (node (lf 1319055) (lf 10469212184) (lf 118753162035242) (lf 1319055)) (node (lf 12175328519691862294538) (lf 9298167918430513791028) (lf 12175328519691862294538) (lf 12175328519691862294538)) (node (lf 1925325) (lf 12818284580) (lf 1925325) (lf 1925325)) (node (lf 3293511) (lf 7969822176946659196936) (lf 3293511) (lf 3293511)))) (node (node (node (lf 1105927) (lf 112163273441296) (lf 972858889278357524) (lf 1105927)) (node (lf 92487031301390908245950482) (lf 138548935098396) (lf 134148203872316) (lf 92487031301390908245950482)) (node (lf 47834326425623) (lf 119860458373204) (lf 47834326425623) (lf 47834326425623)) (node (lf 17248985273) (lf 105015306485810) (lf 17248985273) (lf 17248985273))) (node (node (lf 10035172900632860393480) (lf 1135014320695902262) (lf 4026875940) (lf 10035172900632860393480)) (node (lf 9076653868811560468630) (lf 102266661453876) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 68725718556701) (lf 105012487602184) (lf 68725718556701) (lf 68725718556701)) (node (lf 1958079) (lf 1098986074036666436) (lf 1958079) (lf 1958079))) (node (node (lf 84628054252196339615170568) (lf 102264245534736) (lf 6789203551122010554406) (lf 84628054252196339615170568)) (node (lf 1459221260487139394) (lf 138553095848026) (lf 1459221260487139394) (lf 1459221260487139394)) (node (lf 1990891) (lf 120952655151116) (lf 1990891) (lf 1990891)) (node (lf 3260709) (lf 1098997069152944216) (lf 3260709) (lf 3260709))) (node (node (lf 6509830173) (lf 14362001432) (lf 882803388868755506) (lf 6509830173)) (node (lf 14832738507) (lf 1080973874214862906) (lf 14832738507) (lf 14832738507)) (node (lf 7449960527) (lf 122609640030244) (lf 7449960527) (lf 7449960527)) (node (lf 3195219) (lf 1098953083654373384) (lf 3195219) (lf 3195219)))) (node (node (node (lf 13745036271623) (lf 837759151358033948) (lf 7748434233061047418900) (lf 13745036271623)) (node (lf 33538930286643) (lf 8855274910680699322396) (lf 909834883848290372) (lf 33538930286643)) (node (lf 9076798001593970114710) (lf 1080977167783460942) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 16980599003) (lf 101161445752888) (lf 16980599003) (lf 16980599003))) (node (node (lf 14161191059) (lf 123158725419104) (lf 882806686598234148) (lf 14161191059)) (node (lf 94905178124558541550665754) (lf 12214501430) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 1135030266232520860) (lf 74773166686216) (lf 1135030266232520860) (lf 1135030266232520860)) (node (lf 17248821441) (lf 122608834904134) (lf 17248821441) (lf 17248821441))) (node (node (lf 14698111115) (lf 8855247882485865283600) (lf 7969876236634862157862) (lf 14698111115)) (node (lf 12027736550504854511682) (lf 918839889179967540) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 16443547845) (lf 882810540257738772) (lf 16443547845) (lf 16443547845)) (node (lf 3277107) (lf 74772159496200) (lf 3277107) (lf 3277107))) (node (node (lf 319523) (lf 1135009369000722456) (lf 972878680487854136) (lf 319523)) (node (lf 8781650092016033906830) (lf 927853686309896256) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 1974511) (lf 860288695038050342) (lf 1974511) (lf 1974511)) (node (lf 3473755) (lf 118753161674764) (lf 3473755) (lf 3473755))))) (node (node (node (node (lf 1138821) (lf 3285391) (lf 108856349261836) (lf 1138821)) (node (lf 1035927981531652258) (lf 963883575726948376) (lf 101162049732664) (lf 1035927981531652258)) (node (lf 1089990970954113218) (lf 123158994157664) (lf 1089990970954113218) (lf 1089990970954113218)) (node (lf 68727329169461) (lf 91266445205542) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 111061010333835) (lf 1638595) (lf 1098959680723976212) (lf 111061010333835)) (node (lf 93091568025198314593337364) (lf 1008918477186793500) (lf 990902974870585418) (lf 93091568025198314593337364)) (node (lf 67626072694859) (lf 8855446079352376918102) (lf 67626072694859) (lf 67626072694859)) (node (lf 139105067245789) (lf 118753631862844) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 810733704834072708) (lf 1008923977362178134) (lf 107757508788260) (lf 810733704834072708)) (node (lf 1564735) (lf 1671368) (lf 1564735) (lf 1564735)) (node (lf 106390194929471084095537184) (lf 14965571596) (lf 106390194929471084095537184) (lf 106390194929471084095537184)) (node (lf 3293453) (lf 115461539381328) (lf 3293453) (lf 3293453))) (node (node (lf 120956816408724) (lf 8265069165716397735952) (lf 909834881834975274) (lf 120956816408724)) (node (lf 119310502109321) (lf 8043708256622689763380) (lf 119310502109321) (lf 119310502109321)) (node (lf 7449960491) (lf 81370840555540) (lf 7449960491) (lf 7449960491)) (node (lf 3522881) (lf 990866690986508296) (lf 3522881) (lf 3522881)))) (node (node (node (lf 2483101701) (lf 3391869) (lf 1098997064119549964) (lf 2483101701)) (node (lf 1071961176664227982) (lf 95667980976156) (lf 1098986069003108412) (lf 1071961176664227982)) (node (lf 64327672078421) (lf 1008926176720978010) (lf 64327672078421) (lf 64327672078421)) (node (lf 2023655) (lf 122610042732586) (lf 2023655) (lf 2023655))) (node (node (lf 9731956875) (lf 16912769148) (lf 8117513229723985657876) (lf 9731956875)) (node (lf 65424633258023) (lf 9298140883638609985564) (lf 1098993765584797778) (lf 65424633258023)) (node (lf 9224371956933029609626) (lf 134153237332063) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 2105591) (lf 122608700489796) (lf 2105591) (lf 2105591))) (node (node (lf 14429905047) (lf 85771570872336) (lf 6979977252) (lf 14429905047)) (node (lf 17248559289) (lf 131955220676686) (lf 17248559289) (lf 17248559289)) (node (lf 843811) (lf 111063492804620) (lf 843811) (lf 843811)) (node (lf 3490073) (lf 1004423677276291154) (lf 3490073) (lf 3490073))) (node (node (lf 1269903) (lf 85767544340504) (lf 990910671452045354) (lf 1269903)) (node (lf 113813212455051) (lf 963880283634581558) (lf 113813212455051) (lf 113813212455051)) (node (lf 2072817) (lf 122608700391460) (lf 2072817) (lf 2072817)) (node (lf 3244363) (lf 972852292208787464) (lf 3244363) (lf 3244363)))) (node (node (node (lf 4765048839) (lf 105564055535640) (lf 7231871355800711905300) (lf 4765048839)) (node (lf 133602945179827) (lf 900818891990007836) (lf 1098993765584617532) (lf 133602945179827)) (node (lf 119311441748167) (lf 981902380201885782) (lf 119311441748167) (lf 119311441748167)) (node (lf 140753999134904) (lf 1004421476105519154) (lf 140753999134904) (lf 140753999134904))) (node (node (lf 10805715081) (lf 1135009371618508858) (lf 115454224187428) (lf 10805715081)) (node (lf 35737953558553) (lf 113261777895476) (lf 35737953558553) (lf 35737953558553)) (node (lf 123709890977997) (lf 105012487749640) (lf 123709890977997) (lf 123709890977997)) (node (lf 8658067521) (lf 909835982755938374) (lf 8658067521) (lf 8658067521))) (node (node (lf 1946378259) (lf 113259361976336) (lf 828753596270444582) (lf 1946378259)) (node (lf 11953940565910645915652) (lf 900825490267832366) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 1990819) (lf 14966128652) (lf 1990819) (lf 1990819)) (node (lf 3211559) (lf 120953259155548) (lf 3211559) (lf 3211559))) (node (node (lf 4362346513) (lf 16912449560) (lf 972875381953134642) (lf 4362346513)) (node (lf 44535523139655) (lf 9298086856935755857978) (lf 44535523139655) (lf 44535523139655)) (node (lf 16175194319) (lf 120959097602084) (lf 16175194319) (lf 16175194319)) (node (lf 3342675) (lf 1098953083654569992) (lf 3342675) (lf 3342675)))) (node (node (node (lf 1188963496839159812) (lf 107212853379100) (lf 7231952420594004721684) (lf 1188963496839159812)) (node (lf 33538661834789) (lf 7600923335263932383260) (lf 107759119499332) (lf 33538661834789)) (node (lf 53332287348761) (lf 8855419053356566134862) (lf 53332287348761) (lf 53332287348761)) (node (lf 16846250203) (lf 1004423675531460664) (lf 16846250203) (lf 16846250203))) (node (node (lf 14161240211) (lf 117661435715670) (lf 945857082320945188) (lf 14161240211)) (node (lf 137451705688242) (lf 138550679928886) (lf 137451705688242) (lf 137451705688242)) (node (lf 794719) (lf 1004418174752014344) (lf 794719) (lf 794719)) (node (lf 3219847) (lf 111057050402890) (lf 3219847) (lf 3219847))) (node (node (lf 33537051025421) (lf 864770298930003984) (lf 8117540261217354580006) (lf 33537051025421)) (node (lf 118211393167559) (lf 112163609280564) (lf 118211393167559) (lf 118211393167559)) (node (lf 7047274567) (lf 1004411578487455764) (lf 7047274567) (lf 7047274567)) (node (lf 3424567) (lf 666607514460258312) (lf 3424567) (lf 3424567))) (node (node (lf 1466531) (lf 1008911876090232856) (lf 7305793459875714990136) (lf 1466531)) (node (lf 62128917192721) (lf 8043708263219759530048) (lf 62128917192721) (lf 62128917192721)) (node (lf 7852679219) (lf 882810541465698342) (lf 7852679219) (lf 7852679219)) (node (lf 3318163) (lf 101158828195852) (lf 3318163) (lf 3318163))))) (node (node (node (node (lf 1138823) (lf 3506545) (lf 120952453562380) (lf 1138823)) (node (lf 32438747488267) (lf 119852807913496) (lf 9002956965054864048184) (lf 32438747488267)) (node (lf 8929206034056095482002) (lf 963883583377424462) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 13724904574675183108148) (lf 105015306240042) (lf 13724904574675183108148) (lf 13724904574675183108148))) (node (node (lf 9887580933094851559428) (lf 13826023502) (lf 8117450179329202356244) (lf 9887580933094851559428)) (node (lf 134702591025301) (lf 8043708243428550230044) (lf 115455700910160) (lf 134702591025301)) (node (lf 138003542139091) (lf 9298240000213807661152) (lf 138003542139091) (lf 138003542139091)) (node (lf 17249050845) (lf 12818645052) (lf 17249050845) (lf 17249050845))) (node (node (lf 810733704834072708) (lf 1135030262339436640) (lf 107759119400996) (lf 810733704834072708)) (node (lf 516143) (lf 14631370842) (lf 516143) (lf 516143)) (node (lf 123709890961569) (lf 6375686156) (lf 123709890961569) (lf 123709890961569)) (node (lf 3440913) (lf 122610042732624) (lf 3440913) (lf 3440913))) (node (node (lf 778273) (lf 1008885487811330064) (lf 1098986069003108394) (lf 778273)) (node (lf 972888033719779464) (lf 981883680853753908) (lf 972888033719779464) (lf 972888033719779464)) (node (lf 2056427) (lf 105014500835364) (lf 2056427) (lf 2056427)) (node (lf 3227973) (lf 909801896485928968) (lf 3227973) (lf 3227973)))) (node (node (node (lf 4630618117) (lf 3359103) (lf 801722100888141844) (lf 4630618117)) (node (lf 1581201) (lf 105563585773596) (lf 1098987168514752572) (lf 1581201)) (node (lf 64327403610133) (lf 1135039060915486832) (lf 64327403610133) (lf 64327403610133)) (node (lf 16577880247) (lf 860288695843356722) (lf 16577880247) (lf 16577880247))) (node (node (lf 11745222795) (lf 112163273687086) (lf 9002983966861419020308) (lf 11745222795)) (node (lf 101717107957911) (lf 98967723868206) (lf 101717107957911) (lf 101717107957911)) (node (lf 68725987057755) (lf 860268901815189512) (lf 68725987057755) (lf 68725987057755)) (node (lf 2056439) (lf 972885284470063172) (lf 2056439) (lf 2056439))) (node (node (lf 48930482233365) (lf 702640712344371216) (lf 1098993765584617508) (lf 48930482233365)) (node (lf 581699) (lf 15033172052) (lf 581699) (lf 581699)) (node (lf 1925349) (lf 14965932044) (lf 1925349) (lf 1925349)) (node (lf 3522845) (lf 1098993770618060882) (lf 3522845) (lf 3522845))) (node (node (lf 1564823) (lf 12080021528) (lf 828760194950823986) (lf 1564823)) (node (lf 120410416439435) (lf 918839889582620730) (lf 120410416439435) (lf 120410416439435)) (node (lf 1876173) (lf 111063492804644) (lf 1876173) (lf 1876173)) (node (lf 3359055) (lf 7748515291257270468616) (lf 3359055) (lf 3359055)))) (node (node (node (lf 13355786375) (lf 117660831105048) (lf 9002758786880050085908) (lf 13355786375)) (node (lf 133603213631667) (lf 8264952078723155656732) (lf 120953259130940) (lf 133603213631667)) (node (lf 119311441649815) (lf 1008926176989413466) (lf 119311441649815) (lf 119311441649815)) (node (lf 140753864687800) (lf 122607492726834) (lf 140753864687800) (lf 140753864687800))) (node (node (lf 5570207763) (lf 981890282822516800) (lf 828760191729549348) (lf 5570207763)) (node (lf 1405158271937314840) (lf 123157382692916) (lf 1405158271937314840) (lf 1405158271937314840)) (node (lf 121510733389981) (lf 1004410478170505224) (lf 121510733389981) (lf 121510733389981)) (node (lf 2105597) (lf 945864786217418822) (lf 2105597) (lf 2105597))) (node (node (lf 6107389979) (lf 131951059927056) (lf 882796790993616934) (lf 6107389979)) (node (lf 125907840311429) (lf 900819993112264756) (lf 125907840311429) (lf 125907840311429)) (node (lf 7852597349) (lf 105013292859412) (lf 7852597349) (lf 7852597349)) (node (lf 3195179) (lf 134153237332072) (lf 3195179) (lf 3195179))) (node (node (lf 12953329821) (lf 112162266054680) (lf 8117540267814424346674) (lf 12953329821)) (node (lf 100949364644899552838074382) (lf 9298167921729048674362) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 16040911023) (lf 6980100132) (lf 16040911023) (lf 16040911023)) (node (lf 3211609) (lf 882786895388639244) (lf 3211609) (lf 3211609)))) (node (node (node (lf 900799099506311300) (lf 1008913529384468508) (lf 7969822183543728963604) (lf 900799099506311300)) (node (lf 64324987412517) (lf 9298023790048298139676) (lf 945863680867319876) (lf 64324987412517)) (node (lf 12691792317210438565912) (lf 981902372551442516) (lf 12691792317210438565912) (lf 12691792317210438565912)) (node (lf 2072701) (lf 107764957872188) (lf 2072701) (lf 2072701))) (node (node (lf 29139004465171) (lf 123158994116704) (lf 1098979471933243428) (lf 29139004465171)) (node (lf 35738222026781) (lf 12482936890) (lf 35738222026781) (lf 35738222026781)) (node (lf 1843423) (lf 990866691188293640) (lf 1843423) (lf 1843423)) (node (lf 3318163) (lf 1004418179181199434) (lf 3318163) (lf 3318163))) (node (node (lf 51131384569877) (lf 981894679593959440) (lf 882806686598234154) (lf 51131384569877)) (node (lf 118210990497927) (lf 981894682009878580) (lf 118210990497927) (lf 118210990497927)) (node (lf 16040911015) (lf 105013293219860) (lf 16040911015) (lf 16040911015)) (node (lf 3309881) (lf 7305577260705321746440) (lf 3309881) (lf 3309881))) (node (node (lf 10773348927598900822020) (lf 13422460952) (lf 8117450199120411656248) (lf 10773348927598900822020)) (node (lf 50033618231379) (lf 1008911876090396736) (lf 50033618231379) (lf 50033618231379)) (node (lf 16443662547) (lf 1004411579695415334) (lf 16443662547) (lf 16443662547)) (node (lf 3473761) (lf 97860561813516) (lf 3473761) (lf 3473761)))))) (node (node (node (node (node (lf 90117) (lf 3195235) (lf 891813885987192844) (lf 90117)) (node (lf 10847144907794593103878) (lf 113263388508184) (lf 891813888269008952) (lf 10847144907794593103878)) (node (lf 102157552558725185994768402) (lf 9298140903429819285568) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 16846315699) (lf 945860936248999974) (lf 16846315699) (lf 16846315699))) (node (node (lf 1138699) (lf 13087703092) (lf 891794094777925652) (lf 1138699)) (node (lf 31339638464533) (lf 1008916278163537948) (lf 9003002007648207601732) (lf 31339638464533)) (node (lf 14564384969) (lf 1080983764853276756) (lf 14564384969) (lf 14564384969)) (node (lf 14020102025499227619420) (lf 111057050353724) (lf 14020102025499227619420) (lf 14020102025499227619420))) (node (node (lf 83417800140907063963435012) (lf 119852807913507) (lf 115454224334884) (lf 83417800140907063963435012)) (node (lf 35738221977629) (lf 13691781184) (lf 35738221977629) (lf 35738221977629)) (node (lf 53332555800657) (lf 1098953083654496264) (lf 53332555800657) (lf 53332555800657)) (node (lf 3227913) (lf 990902975072010314) (lf 3227913) (lf 3227913))) (node (node (lf 85837127663781805736230924) (lf 112159850397712) (lf 990893079265738794) (lf 85837127663781805736230924)) (node (lf 7896134315035445444742) (lf 112162266316852) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 1621357445551800420) (lf 972882532805312532) (lf 1621357445551800420) (lf 1621357445551800420)) (node (lf 3277117) (lf 8117233999950018412552) (lf 3277117) (lf 3277117)))) (node (node (node (lf 1335435) (lf 3309941) (lf 1098986069003108364) (lf 1335435)) (node (lf 1433647) (lf 1008923970718318616) (lf 891820483057057852) (lf 1433647)) (node (lf 51132995625029) (lf 117661166649428) (lf 51132995625029) (lf 51132995625029)) (node (lf 139104664576181) (lf 122608700391466) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 1171471) (lf 14631329882) (lf 7969903248337021779988) (lf 1171471)) (node (lf 134152768102548) (lf 1008892084881096732) (lf 120953259130960) (lf 134152768102548)) (node (lf 138003407855819) (lf 122608834625599) (lf 138003407855819) (lf 138003407855819)) (node (lf 1007735) (lf 891820484734795844) (lf 1007735) (lf 1007735))) (node (node (lf 3691175955) (lf 109960826650640) (lf 945866977925742628) (lf 3691175955)) (node (lf 1581121) (lf 1671252) (lf 1581121) (lf 1581121)) (node (lf 1153045214564909216) (lf 6375833612) (lf 1153045214564909216) (lf 1153045214564909216)) (node (lf 3227925) (lf 14966128720) (lf 3227925) (lf 3227925))) (node (node (lf 86441664369572614215221262) (lf 9298140877041540218896) (lf 111057654333482) (lf 86441664369572614215221262)) (node (lf 58829979607051) (lf 8265123228703135580212) (lf 58829979607051) (lf 58829979607051)) (node (lf 1974507) (lf 122607492284452) (lf 1974507) (lf 1974507)) (node (lf 3211591) (lf 828737102253850632) (lf 3211591) (lf 3211591)))) (node (node (node (lf 13221568645) (lf 878287698908119056) (lf 909808493555646484) (lf 13221568645)) (node (lf 32439284441139) (lf 119857237147676) (lf 118753162035260) (lf 32439284441139)) (node (lf 1761367) (lf 1080977173957705806) (lf 1761367) (lf 1761367)) (node (lf 16577896633) (lf 1004410480989077554) (lf 16577896633) (lf 16577896633))) (node (node (lf 7600842263877932630150) (lf 107214463991860) (lf 91263491948580) (lf 7600842263877932630150)) (node (lf 9076653869361651925158) (lf 11677630510) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 68725987057749) (lf 122604673597448) (lf 68725987057749) (lf 68725987057749)) (node (lf 2023647) (lf 107764958167108) (lf 2023647) (lf 2023647))) (node (node (lf 84626873552489231146975240) (lf 9297861653864642740240) (lf 134148204068900) (lf 84626873552489231146975240)) (node (lf 1663171) (lf 138552827412566) (lf 1663171) (lf 1663171)) (node (lf 1990887) (lf 118753631862796) (lf 1990887) (lf 1990887)) (node (lf 3178789) (lf 1004423677678944344) (lf 3178789) (lf 3178789))) (node (node (lf 1318945) (lf 1671192) (lf 990889780730888242) (lf 1318945)) (node (lf 8634058124478159274122) (lf 8855301948771138011194) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 7584211047) (lf 14965932068) (lf 7584211047) (lf 7584211047)) (node (lf 3293521) (lf 972852292208951304) (lf 3293521) (lf 3293521)))) (node (node (node (lf 13356032135) (lf 878297595318222876) (lf 801722101559345172) (lf 13356032135)) (node (lf 8929061900174174208146) (lf 918836589034422300) (lf 909834882237677636) (lf 8929061900174174208146)) (node (lf 8191327264458147414166) (lf 963883575726997582) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 8255135803) (lf 882806688410271800) (lf 8255135803) (lf 8255135803))) (node (node (lf 10134659219) (lf 13423370324) (lf 990889780730806308) (lf 10134659219)) (node (lf 105565532897460) (lf 13423263798) (lf 105565532897460) (lf 105565532897460)) (node (lf 139103053652125) (lf 909801897895477256) (lf 139103053652125) (lf 139103053652125)) (node (lf 2105569) (lf 1004423676470984774) (lf 2105569) (lf 2105569))) (node (node (lf 12550627475) (lf 810727103401459728) (lf 91266444918822) (lf 12550627475)) (node (lf 1026932878448541828) (lf 8264979113515059462196) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 6778560549) (lf 860288693830090772) (lf 6778560549) (lf 6778560549)) (node (lf 3506479) (lf 828737101985054728) (lf 3506479) (lf 3506479))) (node (node (lf 1008911880453062800) (lf 864793387331960856) (lf 891813885987225656) (lf 1008911880453062800)) (node (lf 999912930287337614) (lf 1008916280579457088) (lf 999912930287337614) (lf 999912930287337614)) (node (lf 1657395039200723048) (lf 105014500868134) (lf 1657395039200723048) (lf 1657395039200723048)) (node (lf 3359067) (lf 4026826764) (lf 3359067) (lf 3359067))))) (node (node (node (node (lf 155659) (lf 3211625) (lf 990893079265738764) (lf 155659)) (node (lf 127005338427527) (lf 123158993305624) (lf 945857082321141816) (lf 127005338427527)) (node (lf 133605361377491) (lf 13691846740) (lf 133605361377491) (lf 133605361377491)) (node (lf 68727329415221) (lf 990896932522786854) (lf 68727329415221) (lf 68727329415221))) (node (node (lf 5033517067) (lf 12886237248) (lf 972858889278554132) (lf 5033517067)) (node (lf 64325524299813) (lf 112160655704092) (lf 1098987168514834502) (lf 64325524299813)) (node (lf 51133398278219) (lf 1135039055815114836) (lf 51133398278219) (lf 51133398278219)) (node (lf 14020088513050675216444) (lf 115455096930364) (lf 14020088513050675216444) (lf 14020088513050675216444))) (node (node (lf 83418980840616371656237060) (lf 123158389325908) (lf 134148203708452) (lf 83418980840616371656237060)) (node (lf 11658630518499585720348) (lf 123158187999296) (lf 11658630518499585720348) (lf 11658630518499585720348)) (node (lf 53332287299617) (lf 122605478772748) (lf 53332287299617) (lf 53332287299617)) (node (lf 3195149) (lf 122609103339594) (lf 3195149) (lf 3195149))) (node (node (lf 990879889489084564) (lf 927820693713305616) (lf 5369200682) (lf 990879889489084564)) (node (lf 119310502125765) (lf 1080976072835465268) (lf 119310502125765) (lf 119310502125765)) (node (lf 197919610052710) (lf 990873288258060308) (lf 197919610052710) (lf 197919610052710)) (node (lf 3440961) (lf 74770817515528) (lf 3440961) (lf 3440961)))) (node (node (node (lf 1089541) (lf 3187075) (lf 120952453726220) (lf 1089541)) (node (lf 11745419407) (lf 1135026961187029016) (lf 972885277557686332) (lf 11745419407)) (node (lf 46734814781461) (lf 138551887888468) (lf 46734814781461) (lf 46734814781461)) (node (lf 1135041812513980596) (lf 6375997482) (lf 1135041812513980596) (lf 1135041812513980596))) (node (node (lf 5301723147) (lf 16107462768) (lf 81370840432660) (lf 5301723147)) (node (lf 31339772698647) (lf 8265105201110486532124) (lf 9002984000946279481426) (lf 31339772698647)) (node (lf 9224371956933029675210) (lf 118760074371160) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 909407) (lf 107757508788287) (lf 909407) (lf 909407))) (node (node (lf 14429642899) (lf 981863889643962384) (lf 115454224498724) (lf 14429642899)) (node (lf 11806492703664705601568) (lf 16913105020) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 876647) (lf 122608700391436) (lf 876647) (lf 876647)) (node (lf 3375385) (lf 972892974609006674) (lf 3375385) (lf 3375385))) (node (node (lf 1564833) (lf 837755296490422296) (lf 120952453726250) (lf 1564833)) (node (lf 99740291233317385788735498) (lf 9298239976024551850036) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 16175112397) (lf 14965768228) (lf 16175112397) (lf 16175112397)) (node (lf 3342663) (lf 828737105206640648) (lf 3342663) (lf 3342663)))) (node (node (node (lf 1543577607) (lf 107212048072720) (lf 990873288056274964) (lf 1543577607)) (node (lf 92487031319405306755432466) (lf 6641611578635998052380) (lf 972892974139195452) (lf 92487031319405306755432466)) (node (lf 103366625961301253300994070) (lf 123158993305684) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 16443449529) (lf 97862910869554) (lf 16443449529) (lf 16443449529))) (node (node (lf 10035389081661512728588) (lf 864793393975787578) (lf 107756703268900) (lf 10035389081661512728588)) (node (lf 1515577) (lf 105565196386356) (lf 1515577) (lf 1515577)) (node (lf 12839492374438441861204) (lf 860285394489851912) (lf 12839492374438441861204) (lf 12839492374438441861204)) (node (lf 9445859000902036996286) (lf 1098986069003329604) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 84628054252200188107210760) (lf 105562780467216) (lf 9002812839971183280166) (lf 84628054252200188107210760)) (node (lf 1459212463387459588) (lf 131956428636256) (lf 1459212463387459588) (lf 1459212463387459588)) (node (lf 1925315) (lf 122610311200780) (lf 1925315) (lf 1925315)) (node (lf 3309861) (lf 1098997064119607384) (lf 3309861) (lf 3309861))) (node (node (lf 2214797329) (lf 14630469656) (lf 7969876243231931924530) (lf 2214797329)) (node (lf 14832738501) (lf 1135017069743407162) (lf 14832738501) (lf 14832738501)) (node (lf 7449731119) (lf 118760074313764) (lf 7449731119) (lf 7449731119)) (node (lf 3227987) (lf 8117513223126915891208) (lf 3227987) (lf 3227987)))) (node (node (node (lf 9739988966106397196292) (lf 864780749122306076) (lf 7969795161945964691476) (lf 9739988966106397196292)) (node (lf 31339638579237) (lf 9297996768450533867548) (lf 945863679390908484) (lf 31339638579237)) (node (lf 1777753) (lf 1135020364117213262) (lf 1777753) (lf 1777753)) (node (lf 16980598971) (lf 1004418177973239864) (lf 16980598971) (lf 16980598971))) (node (node (lf 12013723795) (lf 113263389466702) (lf 891813885987192868) (lf 12013723795)) (node (lf 94905178124558541550600218) (lf 117659958689846) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 1135028616763637916) (lf 122604673957896) (lf 1135028616763637916) (lf 1135028616763637916)) (node (lf 3162371) (lf 1098987173548294214) (lf 3162371) (lf 3162371))) (node (node (lf 14698373275) (lf 9297969740255699828752) (lf 9002893904764476096550) (lf 14698373275)) (node (lf 12027664488512300269574) (lf 864790090139303988) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 1892455) (lf 882786897200971796) (lf 1892455) (lf 1892455)) (node (lf 3309875) (lf 990866690986311688) (lf 3309875) (lf 3309875))) (node (node (lf 352291) (lf 109964048203800) (lf 990893079265771576) (lf 352291)) (node (lf 62128917192783) (lf 112163071623232) (lf 62128917192783) (lf 62128917192783)) (node (lf 2105585) (lf 1004403883113906214) (lf 2105585) (lf 2105585)) (node (lf 3244381) (lf 120952453365772) (lf 3244381) (lf 3244381))))) (node (node (node (node (lf 1204357) (lf 3375473) (lf 5369200652) (lf 1204357)) (node (lf 1035923583015338118) (lf 981897974504865816) (lf 1098979471933440056) (lf 1035923583015338118)) (node (lf 981902380672499858) (lf 131955087179888) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 13724936101522781798484) (lf 122606687420454) (lf 13724936101522781798484) (lf 13724936101522781798484))) (node (node (lf 15944059559947) (lf 1671331) (lf 882786896194338836) (lf 15944059559947)) (node (lf 101716973740181) (lf 1135019266753396764) (lf 8117540281008563880010) (lf 101716973740181)) (node (lf 104576584825608357357961242) (lf 9298167937122211463254) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 16980599005) (lf 122610042732604) (lf 16980599005) (lf 16980599005))) (node (node (lf 85771907383428) (lf 1008926174237950042) (lf 945863679390810148) (lf 85771907383428)) (node (lf 532543) (lf 13826064462) (lf 532543) (lf 532543)) (node (lf 106390194929471084095471648) (lf 105014500835340) (lf 106390194929471084095471648) (lf 106390194929471084095471648)) (node (lf 3326221) (lf 115455096930384) (lf 3326221) (lf 3326221))) (node (node (lf 120957017759892) (lf 9298086833846011674640) (lf 107757508788266) (lf 120957017759892)) (node (lf 118760746303684) (lf 8265069185507607035956) (lf 118760746303684) (lf 118760746303684)) (node (lf 8255266859) (lf 122605479460884) (lf 8255266859) (lf 8255266859)) (node (lf 3547567) (lf 1098953083654012936) (lf 3547567) (lf 3547567)))) (node (node (node (lf 4630585349) (lf 3416479) (lf 120953259130892) (lf 4630585349)) (node (lf 1581231) (lf 98966515908636) (lf 108857020432444) (lf 1581231)) (node (lf 51133264076821) (lf 1135026966287581274) (lf 51133264076821) (lf 51133264076821)) (node (lf 2023639) (lf 122610311200810) (lf 2023639) (lf 2023639))) (node (node (lf 9731956871) (lf 16913031292) (lf 945837292588253204) (lf 9731956871)) (node (lf 93696104730989123407855638) (lf 8855446047466539712540) (lf 9003002018643323879512) (lf 93696104730989123407855638)) (node (lf 9224371956382669815962) (lf 105012487356424) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 2105583) (lf 945863686705791044) (lf 2105583) (lf 2105583))) (node (node (lf 963870385950048390) (lf 6641530507245635469328) (lf 134148203872292) (lf 963870385950048390)) (node (lf 1153027620231119008) (lf 138552290541646) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 942187) (lf 111057050353676) (lf 942187) (lf 942187)) (node (lf 3375389) (lf 115461539561554) (lf 3375389) (lf 3375389))) (node (node (lf 1564827) (lf 981870486713761816) (lf 828760191998033970) (lf 1564827)) (node (lf 129207314784459) (lf 927841584434233398) (lf 129207314784459) (lf 129207314784459)) (node (lf 1974477) (lf 108864469516324) (lf 1974477) (lf 1974477)) (node (lf 3260747) (lf 990866690986704904) (lf 3260747) (lf 3260747)))) (node (node (node (lf 9597689991) (lf 13423370264) (lf 747678907372978196) (lf 9597689991)) (node (lf 102816485367955) (lf 918833290499489820) (lf 990910671452045372) (lf 102816485367955)) (node (lf 135804250415315) (lf 1008923977966157910) (lf 135804250415315) (lf 135804250415315)) (node (lf 1153056760913395896) (lf 990896933328093234) (lf 1153056760913395896) (lf 1153056760913395896))) (node (node (lf 87970662170760) (lf 112163072270400) (lf 118753161723940) (lf 87970662170760)) (node (lf 35737953542169) (lf 12080283700) (lf 35737953542169) (lf 35737953542169)) (node (lf 139103322218715) (lf 74773166522376) (lf 139103322218715) (lf 139103322218715)) (node (lf 8657969249) (lf 1004413780866187334) (lf 8657969249) (lf 8657969249))) (node (node (lf 1946378251) (lf 9664364560) (lf 7969822193439333613606) (lf 1946378251)) (node (lf 125907840344261) (lf 112163609231406) (lf 125907840344261) (lf 125907840344261)) (node (lf 1597603) (lf 134153237331980) (lf 1597603) (lf 1597603)) (node (lf 3309863) (lf 122610311299164) (lf 3309863) (lf 3309863))) (node (node (lf 6509830161) (lf 837768490630152216) (lf 990889780731052082) (lf 6509830161)) (node (lf 61028331806791) (lf 1008908577555513402) (lf 61028331806791) (lf 61028331806791)) (node (lf 16040943823) (lf 120952655151140) (lf 16040943823) (lf 16040943823)) (node (lf 3424599) (lf 81366276538380) (lf 3424599) (lf 3424599)))) (node (node (node (lf 110510650499207) (lf 963877533110681628) (lf 7453313349478921994260) (lf 110510650499207)) (node (lf 33538661834773) (lf 864776895999770652) (lf 1098986069003206724) (lf 33538661834773)) (node (lf 53332287332377) (lf 9298140911126400680014) (lf 53332287332377) (lf 53332287332377)) (node (lf 16846250171) (lf 105015709335608) (lf 16846250171) (lf 16846250171))) (node (node (lf 14161436819) (lf 117661435977814) (lf 972878680487821348) (lf 14161436819)) (node (lf 1126004372998078618) (lf 105565599039546) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 778331) (lf 972852292678778888) (lf 778331) (lf 778331)) (node (lf 3227907) (lf 122609103142986) (lf 3227907) (lf 3227907))) (node (node (lf 33537319477261) (lf 112163608985616) (lf 828760191729549354) (lf 33537319477261)) (node (lf 127007486189767) (lf 927851486481334324) (lf 127007486189767) (lf 127007486189767)) (node (lf 7047274535) (lf 909832138022010900) (lf 7047274535) (lf 7047274535)) (node (lf 3506487) (lf 6789068426640514777096) (lf 3506487) (lf 3506487))) (node (node (lf 1315079680977813508) (lf 1135012667535654936) (lf 882806687403638840) (lf 1315079680977813508)) (node (lf 1513271053890756686) (lf 9298086860234290741312) (lf 1513271053890756686) (lf 1513271053890756686)) (node (lf 7718199347) (lf 882796792805621798) (lf 7718199347) (lf 7718199347)) (node (lf 3375457) (lf 111055640805388) (lf 3375457) (lf 3375457))))) (node (node (node (node (lf 1204359) (lf 3539313) (lf 6979813388) (lf 1204359)) (node (lf 58827831894059) (lf 123151745450008) (lf 8117540271112959230008) (lf 58827831894059)) (node (lf 51133264076883) (lf 981897981886939214) (lf 51133264076883) (lf 51133264076883)) (node (lf 112434676543674628493180980) (lf 105015708942378) (lf 112434676543674628493180980) (lf 112434676543674628493180980))) (node (node (lf 1206973497100812292) (lf 1335380) (lf 882786897804951572) (lf 1206973497100812292)) (node (lf 101167217918100) (lf 8265069172313467502620) (lf 1098993765584617552) (lf 101167217918100)) (node (lf 121510733439131) (lf 105012488036360) (lf 121510733439131) (lf 121510733439131)) (node (lf 16980549853) (lf 14966128700) (lf 16980549853) (lf 16980549853))) (node (node (lf 98966516703364) (lf 1135030264486920288) (lf 1098986069003108388) (lf 98966516703364)) (node (lf 1581247) (lf 15034024032) (lf 1581247) (lf 1581247)) (node (lf 1153045214564942040) (lf 105015306240012) (lf 1153045214564942040) (lf 1153045214564942040)) (node (lf 3457297) (lf 120952655151184) (lf 3457297) (lf 3457297))) (node (node (lf 221207) (lf 1080943082922999824) (lf 909835981346619434) (lf 221207)) (node (lf 118760746303624) (lf 1008905279020630068) (lf 118760746303624) (lf 118760746303624)) (node (lf 1925323) (lf 122606686879780) (lf 1925323) (lf 1925323)) (node (lf 3260741) (lf 990866690986557448) (lf 3260741) (lf 3260741)))) (node (node (node (lf 2483200005) (lf 3383707) (lf 828743699055018004) (lf 2483200005)) (node (lf 1974465) (lf 13423050780) (lf 111056043720764) (lf 1974465)) (node (lf 64327672045637) (lf 113263388557390) (lf 64327672045637) (lf 64327672045637)) (node (lf 16577781975) (lf 105015306321970) (lf 16577781975) (lf 16577781975))) (node (node (lf 13892706443) (lf 878301994975412276) (lf 990873288862040084) (lf 13892706443)) (node (lf 135802102669491) (lf 102266258800686) (lf 135802102669491) (lf 135802102669491)) (node (lf 53332555816989) (lf 666607518017028104) (lf 53332555816989) (lf 53332555816989)) (node (lf 2056431) (lf 972885278027612228) (lf 2056431) (lf 2056431))) (node (node (lf 31337759285257) (lf 7895909104260166680592) (lf 990910671452045348) (lf 31337759285257)) (node (lf 614467) (lf 16107044948) (lf 614467) (lf 614467)) (node (lf 1990885) (lf 115461539381260) (lf 1990885) (lf 1990885)) (node (lf 3359007) (lf 1098993765584724050) (lf 3359007) (lf 3359007))) (node (node (lf 1826967) (lf 12214255640) (lf 9002839868166017318962) (lf 1826967)) (node (lf 8634058124478226456770) (lf 7600923351756606799930) (lf 8634058124478226456770) (lf 8634058124478226456770)) (node (lf 2072781) (lf 111057050353700) (lf 2072781) (lf 2072781)) (node (lf 3539279) (lf 9002893888271801679880) (lf 3539279) (lf 3539279)))) (node (node (node (lf 11208351879) (lf 123156241842200) (lf 828743699055067156) (lf 11208351879)) (node (lf 133602945163411) (lf 8855247889082935050268) (lf 1098999263142838332) (lf 133602945163411)) (node (lf 135804116164807) (lf 1080983771027472474) (lf 135804116164807) (lf 135804116164807)) (node (lf 2056315) (lf 1099000916571226162) (lf 2056315) (lf 2056315))) (node (node (lf 3422773267) (lf 1008911880586788928) (lf 97860561813540) (lf 3422773267)) (node (lf 106115288719541) (lf 131953475846196) (lf 106115288719541) (lf 106115288719541)) (node (lf 139103053766813) (lf 891817738707189768) (lf 139103053766813) (lf 139103053766813)) (node (lf 17249050865) (lf 1004418178912763974) (lf 17249050865) (lf 17249050865))) (node (node (lf 10537361555) (lf 138548129792016) (lf 891803990382575654) (lf 10537361555)) (node (lf 1026932878649893058) (lf 819754093865517108) (lf 1026932878649893058) (lf 1026932878649893058)) (node (lf 7047258181) (lf 860278798225293332) (lf 7047258181) (lf 7047258181)) (node (lf 3244331) (lf 134148204068959) (lf 3244331) (lf 3244331))) (node (node (lf 15100813469) (lf 98961684070424) (lf 9002983983354093436978) (lf 15100813469)) (node (lf 131405532717255) (lf 9298239979323086733370) (lf 131405532717255) (lf 131405532717255)) (node (lf 16040714415) (lf 14966128676) (lf 16040714415) (lf 16040714415)) (node (lf 3227993) (lf 81369229328396) (lf 3227993) (lf 3227993)))) (node (node (node (lf 900799099506311300) (lf 1134996726765027356) (lf 8117396136133673811988) (lf 900799099506311300)) (node (lf 64324987412501) (lf 112163609083932) (lf 9002956971651933814852) (lf 64324987412501)) (node (lf 1549287205854937112) (lf 1008923970718318676) (lf 1549287205854937112) (lf 1549287205854937112)) (node (lf 68727732084829) (lf 107758515421244) (lf 68727732084829) (lf 68727732084829))) (node (node (lf 29139004497941) (lf 131955087138928) (lf 107756703416356) (lf 29139004497941)) (node (lf 68723839311931) (lf 123157785346106) (lf 68723839311931) (lf 68723839311931)) (node (lf 1827035) (lf 1004423672310235144) (lf 1827035) (lf 1827035)) (node (lf 3326211) (lf 972888583004946506) (lf 3326211) (lf 3326211))) (node (node (lf 51131384569869) (lf 1008916277358231568) (lf 891813885987192874) (lf 51131384569869)) (node (lf 127007083520135) (lf 1008916279774150708) (lf 127007083520135) (lf 127007083520135)) (node (lf 16577781959) (lf 81370236452884) (lf 16577781959) (lf 16577781959)) (node (lf 3359035) (lf 7453151213295266594824) (lf 3359035) (lf 3359035))) (node (node (lf 10773348927598900822020) (lf 117661166649368) (lf 882806689014251576) (lf 10773348927598900822020)) (node (lf 63227757764691) (lf 1080969471202066496) (lf 63227757764691) (lf 63227757764691)) (node (lf 16443662515) (lf 909832139229970470) (lf 16443662515) (lf 16443662515)) (node (lf 3490145) (lf 882803388063301644) (lf 3490145) (lf 3490145)))))) (node (node (node (node (node (lf 155653) (lf 3260771) (lf 909828284765110284) (lf 155653)) (node (lf 10847144912192639614982) (lf 13690896408) (lf 909828285167910968) (lf 10847144912192639614982)) (node (lf 102158438002440724053245970) (lf 9298167925027583557696) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 16309182643) (lf 1004418176765280294) (lf 16309182643) (lf 16309182643))) (node (node (lf 1812045835) (lf 13087719478) (lf 909808493555843092) (lf 1812045835)) (node (lf 64325255864357) (lf 1080973872201596956) (lf 1098986069003403332) (lf 64325255864357)) (node (lf 15101272265) (lf 1135026961187029076) (lf 15101272265) (lf 15101272265)) (node (lf 14020102025499227619388) (lf 6375997500) (lf 14020102025499227619388) (lf 14020102025499227619388))) (node (node (lf 83418980732527781374738436) (lf 119859854393428) (lf 118753161871396) (lf 83418980732527781374738436)) (node (lf 68723839311925) (lf 113262583201856) (lf 68723839311925) (lf 68723839311925)) (node (lf 53332555800609) (lf 1099000913752653832) (lf 53332555800609) (lf 53332555800609)) (node (lf 3293449) (lf 1004423676739420234) (lf 3293449) (lf 3293449))) (node (node (lf 121506572230805) (lf 963882480107700240) (lf 101162049536042) (lf 121506572230805)) (node (lf 8486430125394151096454) (lf 963882482523619380) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 1621357445551800420) (lf 972858889748545556) (lf 1621357445551800420) (lf 1621357445551800420)) (node (lf 3350935) (lf 666607518621007880) (lf 3350935) (lf 3350935)))) (node (node (node (lf 1335443) (lf 3342709) (lf 990900775847247884) (lf 1335443)) (node (lf 25841409253391) (lf 1080981565829988376) (lf 909834881834975292) (lf 25841409253391)) (node (lf 64327672045651) (lf 119860189937748) (lf 64327672045651) (lf 64327672045651)) (node (lf 16980549861) (lf 122608834625578) (lf 16980549861) (lf 16980549861))) (node (node (lf 1140973575) (lf 15033720928) (lf 9002920916466635718676) (lf 1140973575)) (node (lf 1499191) (lf 1080949679992766492) (lf 1098999263142838352) (lf 1499191)) (node (lf 120410684874907) (lf 122609103093823) (lf 120410684874907) (lf 120410684874907)) (node (lf 1007727) (lf 1004411581708681284) (lf 1007727) (lf 1007727))) (node (node (lf 5838659603) (lf 112159849906192) (lf 972888576092618788) (lf 5838659603)) (node (lf 70922862567481) (lf 14362968150) (lf 70922862567481) (lf 70922862567481)) (node (lf 843877) (lf 14965768204) (lf 843877) (lf 843877)) (node (lf 3277077) (lf 134148203995216) (lf 3277077) (lf 3277077))) (node (node (lf 1319067) (lf 9298167898639304491024) (lf 1098989367538040874) (lf 1319067)) (node (lf 12175256455500754599946) (lf 9298140896832749518900) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 16980467917) (lf 105015708942372) (lf 16980467917) (lf 16980467917)) (node (lf 3227975) (lf 7231952413996934955016) (lf 3227975) (lf 3227975)))) (node (node (node (lf 13221666949) (lf 10939924496) (lf 81369229459476) (lf 13221666949)) (node (lf 92484965266054652776169490) (lf 123155772080156) (lf 120952453726268) (lf 92484965266054652776169490)) (node (lf 48934106587207) (lf 1135020369486250062) (lf 48934106587207) (lf 48934106587207)) (node (lf 16577667257) (lf 891817741525762098) (lf 16577667257) (lf 16577667257))) (node (node (lf 1187857) (lf 1135014320561684532) (lf 972868784883023908) (lf 1187857)) (node (lf 9076653869361651925142) (lf 131953073193006) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 53332555767837) (lf 860278797419986952) (lf 53332555767837) (lf 53332555767837)) (node (lf 2023615) (lf 107759119622212) (lf 2023615) (lf 2023615))) (node (node (lf 84628054144109948558278664) (lf 98965710602256) (lf 828753594659717158) (lf 84628054144109948558278664)) (node (lf 1728707) (lf 123159932829786) (lf 1728707) (lf 1728707)) (node (lf 1892547) (lf 122610042732556) (lf 1892547) (lf 1892547)) (node (lf 3195173) (lf 118754235899992) (lf 3195173) (lf 3195173))) (node (node (lf 2214830105) (lf 13825064984) (lf 1098976173398392882) (lf 2214830105)) (node (lf 121509793849541) (lf 109963645714490) (lf 121509793849541) (lf 121509793849541)) (node (lf 7584211023) (lf 115461539381284) (lf 7584211023) (lf 7584211023)) (node (lf 3342673) (lf 990866690986868744) (lf 3342673) (lf 3342673)))) (node (node (node (lf 7305658333200028598407) (lf 878300893853155356) (lf 7231925398996240449556) (lf 7305658333200028598407)) (node (lf 8929061901273685835922) (lf 837755298235498524) (lf 7748542345840383574084) (lf 8929061901273685835922)) (node (lf 9076798002144061571222) (lf 981897974504915022) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 16980599027) (lf 1004410481391730744) (lf 16980599027) (lf 16980599027))) (node (node (lf 10403094675) (lf 117661167542358) (lf 1098976173398310948) (lf 10403094675)) (node (lf 1531963) (lf 13691699254) (lf 1531963) (lf 1531963)) (node (lf 1135030266232520908) (lf 1004413776705437704) (lf 1135030266232520908) (lf 1135030266232520908)) (node (lf 2105537) (lf 108864469794886) (lf 2105537) (lf 2105537))) (node (node (lf 14698111123) (lf 7896017190651223769104) (lf 882796791798988838) (lf 14698111123)) (node (lf 1630279) (lf 9297996781644673400884) (lf 1630279) (lf 1630279)) (node (lf 2007269) (lf 105013293056020) (lf 2007269) (lf 2007269)) (node (lf 3162419) (lf 74770817318920) (lf 3162419) (lf 3162419))) (node (node (lf 1335331) (lf 109963645501464) (lf 909828284765143096) (lf 1335331)) (node (lf 1071978770998050958) (lf 1080973874617516096) (lf 1071978770998050958) (lf 1071978770998050958)) (node (lf 1657395039200723024) (lf 860285396503117862) (lf 1657395039200723024) (lf 1657395039200723024)) (node (lf 3391835) (lf 107756703219724) (lf 3391835) (lf 3391835))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3309929) (lf 101162049536012) (lf 77978150488493595035746308)) (node (lf 127005875298439) (lf 138552156323864) (lf 972878680488017976) (lf 127005875298439)) (node (lf 133605092909203) (lf 117661436018774) (lf 133605092909203) (lf 133605092909203)) (node (lf 68727329300565) (lf 1004423674323501094) (lf 68727329300565) (lf 68727329300565))) (node (node (lf 13624270987) (lf 13087801408) (lf 990873288056471572) (lf 13624270987)) (node (lf 64325524299797) (lf 963882480913006620) (lf 8117540278809540624454) (lf 64325524299797)) (node (lf 67626206978131) (lf 8265123247394833252438) (lf 67626206978131) (lf 67626206978131)) (node (lf 14020102025498824769596) (lf 122609640030268) (lf 14020102025498824769596) (lf 14020102025498824769596))) (node (node (lf 99516339626131) (lf 138551552344148) (lf 891820483057057828) (lf 99516339626131)) (node (lf 11658900736126696767540) (lf 131954281152576) (lf 11658900736126696767540) (lf 11658900736126696767540)) (node (lf 106390194929471084095537232) (lf 12818087948) (lf 106390194929471084095537232) (lf 106390194929471084095537232)) (node (lf 3244301) (lf 1098989367538212938) (lf 3244301) (lf 3244301))) (node (node (lf 990879889489084564) (lf 7896134284241535614992) (lf 120952453562410) (lf 990879889489084564)) (node (lf 110514274869385) (lf 1135019268364009524) (lf 110514274869385) (lf 110514274869385)) (node (lf 197919610052708) (lf 1004423673115541524) (lf 197919610052708) (lf 197919610052708)) (node (lf 3473729) (lf 909801896485879816) (lf 3473729) (lf 3473729)))) (node (node (node (lf 872488965) (lf 3219847) (lf 972892974139195404) (lf 872488965)) (node (lf 16040452263) (lf 1080987063388209176) (lf 990899676335603772) (lf 16040452263)) (node (lf 64327135158293) (lf 981902379933450326) (lf 64327135158293) (lf 64327135158293)) (node (lf 7986667575) (lf 115461539381290) (lf 7986667575) (lf 7986667575))) (node (node (lf 5301723143) (lf 16107044931) (lf 1098959680724140052) (lf 5301723143)) (node (lf 65424767508519) (lf 8265123215508996046876) (lf 990907373722501202) (lf 65424767508519)) (node (lf 8191345281055680184474) (lf 14966128703) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 115457138689183988937637950) (lf 107764957970500) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 12282159239) (lf 1008885487810838544) (lf 118753162035236) (lf 12282159239)) (node (lf 11806492703664705568800) (lf 13825114190) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 942183) (lf 108858027065356) (lf 942183) (lf 942183)) (node (lf 3408153) (lf 1004421478253002834) (lf 3408153) (lf 3408153))) (node (node (lf 1826977) (lf 864776894657298456) (lf 6979977258) (lf 1826977)) (node (lf 120410416455883) (lf 900825490804703286) (lf 120410416455883) (lf 120410416455883)) (node (lf 1974501) (lf 107764957872164) (lf 1974501) (lf 1974501)) (node (lf 3162443) (lf 882780298319200264) (lf 3162443) (lf 3162443)))) (node (node (node (lf 2617319431) (lf 981891930814890000) (lf 1098959680723779604) (lf 2617319431)) (node (lf 102816619602099) (lf 6862999529118679597084) (lf 990907372917112892) (lf 102816619602099)) (node (lf 103367511432038939215151126) (lf 131955086458964) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 17248755897) (lf 1004418177570586674) (lf 17248755897) (lf 17248755897))) (node (node (lf 10035389081661512728584) (lf 112162669617210) (lf 111055640805412) (lf 10035389081661512728584)) (node (lf 35737953558581) (lf 13423247412) (lf 35737953558581) (lf 35737953558581)) (node (lf 12839366271999406669852) (lf 860288693024784392) (lf 12839366271999406669852) (lf 12839366271999406669852)) (node (lf 8658067569) (lf 1099000917779185732) (lf 8658067569) (lf 8658067569))) (node (node (lf 84628054252200188107194376) (lf 13422952464) (lf 828753594928267302) (lf 84628054252200188107194376)) (node (lf 1459221259480481796) (lf 138553498501216) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 1925283) (lf 12818645004) (lf 1925283) (lf 1925283)) (node (lf 3326245) (lf 1099000919121363032) (lf 3326245) (lf 3326245))) (node (node (lf 4362346521) (lf 15033171992) (lf 9002893911361545863218) (lf 4362346521)) (node (lf 120960038027460) (lf 963882482926272570) (lf 120960038027460) (lf 120960038027460)) (node (lf 16175194347) (lf 118753631862820) (lf 16175194347) (lf 16175194347)) (node (lf 3277139) (lf 9002956938666584981512) (lf 3277139) (lf 3277139)))) (node (node (node (lf 1188959098322862084) (lf 109964250284060) (lf 9002812830075578630164) (lf 1188959098322862084)) (node (lf 31339638579221) (lf 900825489059872796) (lf 972885277557784644) (lf 31339638579221)) (node (lf 53332287348821) (lf 8265105228598277226574) (lf 53332287348821) (lf 53332287348821)) (node (lf 16846315739) (lf 972882535221231672) (lf 16846315739) (lf 16846315739))) (node (node (lf 14161207443) (lf 13690896419) (lf 909828284765110308) (lf 14161207443)) (node (lf 138001260109979) (lf 123157516910646) (lf 138001260109979) (lf 138001260109979)) (node (lf 1135030266232406172) (lf 945860934235734024) (lf 1135030266232406172) (lf 1135030266232406172)) (node (lf 3187075) (lf 1098987168514957382) (lf 3187075) (lf 3187075))) (node (node (lf 8043618171440365453450) (lf 900825488254566416) (lf 1098969576328790054) (lf 8043618171440365453450)) (node (lf 12027736546106338197510) (lf 8265006135112823734324) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 7449944167) (lf 1004410478975811604) (lf 7449944167) (lf 7449944167)) (node (lf 3326259) (lf 666607514057605128) (lf 3326259) (lf 3326259))) (node (node (lf 417827) (lf 105558753935384) (lf 101162049568824) (lf 417827)) (node (lf 53331750412305) (lf 963882483328925760) (lf 53331750412305) (lf 53331750412305)) (node (lf 1990771) (lf 105014501015590) (lf 1990771) (lf 1990771)) (node (lf 3277149) (lf 134148203511820) (lf 3277149) (lf 3277149))))) (node (node (node (node (lf 1335429) (lf 3457393) (lf 115454224334860) (lf 1335429)) (node (lf 1035927981061849222) (lf 1008919572671741976) (lf 7969939296925250109496) (lf 1035927981061849222)) (node (lf 1089988771729391762) (lf 138552156946556) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 13724936101522781798452) (lf 1098983323579875366) (lf 13724936101522781798452) (lf 13724936101522781798452))) (node (node (lf 15944059559941) (lf 1671363) (lf 7748515297854340235284) (lf 15944059559941)) (node (lf 134702591025331) (lf 927827290783072284) (lf 972892974139195472) (lf 134702591025331)) (node (lf 104576584825608357357895706) (lf 9298167939321234718810) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 17249050869) (lf 120959097602108) (lf 17249050869) (lf 17249050869))) (node (node (lf 98966516703378) (lf 1008926176385433690) (lf 972885277557686308) (lf 98966516703378)) (node (lf 516155) (lf 1638484) (lf 516155) (lf 516155)) (node (lf 106390194929471083827036192) (lf 122606686879756) (lf 106390194929471083827036192) (lf 106390194929471083827036192)) (node (lf 3375377) (lf 122609640030288) (lf 3375377) (lf 3375377))) (node (node (lf 270363) (lf 963849490866536464) (lf 972885277557686314) (lf 270363)) (node (lf 972888033719779464) (lf 8855364995867386429492) (lf 972888033719779464) (lf 972888033719779464)) (node (lf 7181262891) (lf 1098959680724262932) (lf 7181262891) (lf 7181262891)) (node (lf 3178821) (lf 6789149491433807593480) (lf 3178821) (lf 3178821)))) (node (node (node (lf 1409392645) (lf 3506557) (lf 747678904554389524) (lf 1409392645)) (node (lf 1433745) (lf 100066027552796) (lf 972886377069330492) (lf 1433745)) (node (lf 64327403610181) (lf 1080987069293920352) (lf 64327403610181) (lf 64327403610181)) (node (lf 2023607) (lf 12818645034) (lf 2023607) (lf 2023607))) (node (node (lf 11745239183) (lf 878301994572759086) (lf 9002956945263654748180) (lf 11745239183)) (node (lf 93696104730989123407757334) (lf 9298167905236374257692) (lf 1098999263142936668) (lf 93696104730989123407757334)) (node (lf 1810525) (lf 74773166129160) (lf 1810525) (lf 1810525)) (node (lf 2105567) (lf 945863680263340100) (lf 2105567) (lf 2105567))) (node (node (lf 13745439023113) (lf 900805697044971536) (lf 972892974139195428) (lf 13745439023113)) (node (lf 1597507) (lf 14362001492) (lf 1597507) (lf 1597507)) (node (lf 106994141370981130044981282) (lf 122609103093772) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3391773) (lf 115455701016658) (lf 3391773) (lf 3391773))) (node (node (lf 1826971) (lf 1008892084880637976) (lf 7231952437086679138354) (lf 1826971)) (node (lf 120410282221707) (lf 1008906378532257846) (lf 120410282221707) (lf 120410282221707)) (node (lf 16980418765) (lf 108858027065380) (lf 16980418765) (lf 16980418765)) (node (lf 3293515) (lf 74773770502152) (lf 3293515) (lf 3293515)))) (node (node (node (lf 10134560903) (lf 13086916632) (lf 7748380189865518874644) (lf 10134560903)) (node (lf 133603213615283) (lf 810733700471226396) (lf 118754235842620) (lf 133603213615283)) (node (lf 119311441748119) (lf 1080981572004216918) (lf 119311441748119) (lf 119311441748119)) (node (lf 135256306548920) (lf 1004423675128807474) (lf 135256306548920) (lf 135256306548920))) (node (node (lf 1204243) (lf 927847087293972544) (lf 120952453414948) (lf 1204243)) (node (lf 1405158271937331252) (lf 117659824472116) (lf 1405158271937331252) (lf 1405158271937331252)) (node (lf 123709890977949) (lf 882810539452432392) (lf 123709890977949) (lf 123709890977949)) (node (lf 8657969217) (lf 108858027147334) (lf 8657969217) (lf 8657969217))) (node (node (lf 3959660571) (lf 117657408552976) (lf 8117396146029278461990) (lf 3959660571)) (node (lf 112713432342661) (lf 981880382318870574) (lf 112713432342661) (lf 112713432342661)) (node (lf 8929278100447367282850) (lf 134148203995148) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3326247) (lf 1098999263142862940) (lf 3326247) (lf 3326247))) (node (node (lf 6510092321) (lf 864790088797028376) (lf 1098976173398556722) (lf 6510092321)) (node (lf 44535523106831) (lf 1135009369000935482) (lf 44535523106831) (lf 44535523106831)) (node (lf 16040943791) (lf 122610311200804) (lf 16040943791) (lf 16040943791)) (node (lf 3490135) (lf 828743699054886924) (lf 3490135) (lf 3490135)))) (node (node (node (lf 110510650499205) (lf 981891931620196380) (lf 828743700665794580) (lf 110510650499205)) (node (lf 64325524299827) (lf 8265006121918684200988) (lf 7969939303522319876164) (lf 64325524299827)) (node (lf 1549291054346977364) (lf 9298167932724164952142) (lf 1549291054346977364) (lf 1549291054346977364)) (node (lf 16846119099) (lf 122607895380024) (lf 16846119099) (lf 16846119099))) (node (node (lf 7748434236364146507923) (lf 119860459233370) (lf 990893079265738788) (lf 7748434236364146507923)) (node (lf 137451705688218) (lf 13423296570) (lf 137451705688218) (lf 137451705688218)) (node (lf 778327) (lf 1004421473286946824) (lf 778327) (lf 778327)) (node (lf 3285391) (lf 945866985240674378) (lf 3285391) (lf 3285391))) (node (node (lf 33537050976269) (lf 927851484065415184) (lf 97860561813546) (lf 33537050976269)) (node (lf 113812943986823) (lf 109963243061300) (lf 113812943986823) (lf 113812943986823)) (node (lf 6912794663) (lf 909808494965243924) (lf 6912794663) (lf 6912794663)) (node (lf 3211577) (lf 666607515668217864) (lf 3211577) (lf 3211577))) (node (node (lf 1315106070263537698) (lf 13691846680) (lf 7748515317645549535288) (lf 1315106070263537698)) (node (lf 1513262256791076880) (lf 963875879145603136) (lf 1513262256791076880) (lf 1513262256791076880)) (node (lf 16577896691) (lf 1004410480183771174) (lf 16577896691) (lf 16577896691)) (node (lf 3408225) (lf 5369053196) (lf 3408225) (lf 3408225))))) (node (node (node (node (lf 1335431) (lf 3178869) (lf 134148203708428) (lf 1335431)) (node (lf 10994520702000933650442) (lf 131948912214040) (lf 972878681561825336) (lf 10994520702000933650442)) (node (lf 48933972369477) (lf 1008919579651211342) (lf 48933972369477) (lf 48933972369477)) (node (lf 13724936101521842143284) (lf 14965768234) (lf 13724936101521842143284) (lf 13724936101521842143284))) (node (node (lf 1206980094371930122) (lf 1597524) (lf 9002893894868871446548) (lf 1206980094371930122)) (node (lf 134152768102578) (lf 8855364982673246896156) (lf 990910671452045392) (lf 134152768102578)) (node (lf 138003542139083) (lf 122606687084582) (lf 138003542139083) (lf 138003542139083)) (node (lf 1153060609606975708) (lf 134148203995196) (lf 1153060609606975708) (lf 1153060609606975708))) (node (node (lf 1237015) (lf 702640708586242064) (lf 972886377069330468) (lf 1237015)) (node (lf 1564859) (lf 16107765872) (lf 1564859) (lf 1564859)) (node (lf 1013431976714764448) (lf 122607492284428) (lf 1013431976714764448) (lf 1013431976714764448)) (node (lf 3490065) (lf 122610311200848) (lf 3490065) (lf 3490065))) (node (node (lf 778267) (lf 1134986279256752144) (lf 111056043720746) (lf 778267)) (node (lf 118760746287240) (lf 1080962874132299828) (lf 118760746287240) (lf 118760746287240)) (node (lf 16040943819) (lf 12818137124) (lf 16040943819) (lf 16040943819)) (node (lf 3293509) (lf 1098953083654062088) (lf 3293509) (lf 3293509)))) (node (node (node (lf 4630683653) (lf 3441023) (lf 81367887282196) (lf 4630683653)) (node (lf 1974417) (lf 13691486236) (lf 972888576092618812) (lf 1974417)) (node (lf 51132995510293) (lf 963883583645859918) (lf 51132995510293) (lf 51132995510293)) (node (lf 16577781943) (lf 122607492366386) (lf 16577781943) (lf 16577781943))) (node (node (lf 11745222791) (lf 878304193998700596) (lf 9003001981259928535060) (lf 11745222791)) (node (lf 101717107859607) (lf 105564793733166) (lf 101717107859607) (lf 101717107859607)) (node (lf 68725718605909) (lf 1004384089891045384) (lf 68725718605909) (lf 68725718605909)) (node (lf 2056415) (lf 1004421477313478724) (lf 2056415) (lf 2056415))) (node (node (lf 48929945329673) (lf 8043483056850111528976) (lf 1098997064119549988) (lf 48929945329673)) (node (lf 680003) (lf 16912449620) (lf 680003) (lf 680003)) (node (lf 1876163) (lf 115455096930316) (lf 1876163) (lf 1876163)) (node (lf 3440927) (lf 1099000918718709842) (lf 3440927) (lf 3440927))) (node (node (lf 1564815) (lf 12482723864) (lf 882803388063383602) (lf 1564815)) (node (lf 8043708269824413548682) (lf 864793388674187322) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 1135039063198040268) (lf 122609103093796) (lf 1135039063198040268) (lf 1135039063198040268)) (node (lf 3178833) (lf 8117477194329896861704) (lf 3178833) (lf 3178833)))) (node (node (node (lf 13355835527) (lf 123158389325848) (lf 81367887331348) (lf 13355835527)) (node (lf 6863008549520194945170) (lf 9297969746852769595420) (lf 134148204068924) (lf 6863008549520194945170)) (node (lf 118211661586583) (lf 1135026966556016730) (lf 118211661586583) (lf 118211661586583)) (node (lf 8389615707) (lf 105015708975160) (lf 8389615707) (lf 8389615707))) (node (node (lf 5570256915) (lf 1080969474624847936) (lf 882803388063301668) (lf 5570256915)) (node (lf 12416639157) (lf 138550545711156) (lf 12416639157) (lf 12416639157)) (node (lf 139103322218701) (lf 891787499385962504) (lf 139103322218701) (lf 139103322218701)) (node (lf 17249050849) (lf 972886377539240006) (lf 17249050849) (lf 17249050849))) (node (node (lf 10537361547) (lf 900818891184701456) (lf 91264834306086) (lf 10537361547)) (node (lf 918844288368394372) (lf 900822192135553076) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 7047258149) (lf 1004393986301149204) (lf 7047258149) (lf 7047258149)) (node (lf 3260715) (lf 134155384815720) (lf 3260715) (lf 3260715))) (node (node (lf 12953329809) (lf 1008905279020367896) (lf 9003001997752602951730) (lf 12953329809)) (node (lf 113813078204559) (lf 112163609378880) (lf 113813078204559) (lf 113813078204559)) (node (lf 8855513644349823500462) (lf 134153237332004) (lf 8855513644349823500462) (lf 8855513644349823500462)) (node (lf 3277145) (lf 945837291111350284) (lf 3277145) (lf 3277145)))) (node (node (node (lf 109960357789828) (lf 1135014318951071772) (lf 828743702276407316) (lf 109960357789828)) (node (lf 33538930286629) (lf 927851484870721564) (lf 8117540277710028996676) (lf 33538930286629)) (node (lf 1549291054346977304) (lf 1080981565829988436) (lf 1549291054346977304) (lf 1549291054346977304)) (node (lf 70926889558109) (lf 122608700391484) (lf 70926889558109) (lf 70926889558109))) (node (node (lf 46731190542357) (lf 138552156905596) (lf 108856349261860) (lf 46731190542357)) (node (lf 33539064504349) (lf 131953878499386) (lf 33539064504349) (lf 33539064504349)) (node (lf 1827031) (lf 105012488110088) (lf 1827031) (lf 1827031)) (node (lf 3350935) (lf 972888576562495562) (lf 3350935) (lf 3350935))) (node (node (lf 85837127537679366701088780) (lf 1080973871396290576) (lf 909828284765110314) (lf 85837127537679366701088780)) (node (lf 127008023109831) (lf 1080973873812209716) (lf 127008023109831) (lf 127008023109831)) (node (lf 16577781927) (lf 122605479264276) (lf 16577781927) (lf 16577781927)) (node (lf 3391803) (lf 666607517010395144) (lf 3391803) (lf 3391803))) (node (node (lf 1368103) (lf 123158724870168) (lf 9002893914660080746552) (lf 1368103)) (node (lf 63228026216531) (lf 1135012667535818816) (lf 63228026216531) (lf 63228026216531)) (node (lf 16577880275) (lf 1004413778718703654) (lf 16577880275) (lf 16577880275)) (node (lf 3514795) (lf 1098976173398310924) (lf 3514795) (lf 3514795)))))) (node (node (node (node (node (lf 90119) (lf 3309923) (lf 101160438923276) (lf 90119)) (node (lf 100617059360903) (lf 117661435084824) (lf 7969903268128231079992) (lf 100617059360903)) (node (lf 102158438020455122562727954) (lf 9298239982621621616704) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 9224480056519836713138) (lf 972882534013272102) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 2885787659) (lf 12483584058) (lf 81369229656084) (lf 2885787659)) (node (lf 64325255864341) (lf 1135017067730141212) (lf 945864778902536262) (lf 64325255864341)) (node (lf 123159866687688) (lf 1080987063388209236) (lf 123159866687688) (lf 123159866687688)) (node (lf 114852675792889672658288700) (lf 14965932092) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 83418980840614172431630340) (lf 123151745450019) (lf 120952453562404) (lf 83418980840614172431630340)) (node (lf 68723839311901) (lf 12885590080) (lf 68723839311901) (lf 68723839311901)) (node (lf 70925010313297) (lf 105013292728332) (lf 70925010313297) (lf 70925010313297)) (node (lf 3326217) (lf 111063493050442) (lf 3326217) (lf 3326217))) (node (node (lf 121506840682645) (lf 1008918476381487120) (lf 107756703416362) (lf 121506840682645)) (node (lf 8486466154191170060422) (lf 981896881033134132) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 1621357445551800420) (lf 1004421474092253204) (lf 1621357445551800420) (lf 1621357445551800420)) (node (lf 3375425) (lf 9002677715489687502856) (lf 3375425) (lf 3375425)))) (node (node (node (lf 1597587) (lf 3252619) (lf 111056043720716) (lf 1597587)) (node (lf 61026049810471) (lf 1135024762163740696) (lf 107757508788284) (lf 61026049810471)) (node (lf 51132995624981) (lf 123158724870228) (lf 51132995624981) (lf 51132995624981)) (node (lf 16980549813) (lf 111063492804650) (lf 16980549813) (lf 16980549813))) (node (node (lf 3154255887) (lf 15033983072) (lf 972858889278717972) (lf 3154255887)) (node (lf 31339772796967) (lf 1134992876326518812) (lf 134148204068944) (lf 31339772796967)) (node (lf 138003407855771) (lf 14965932095) (lf 138003407855771) (lf 138003407855771)) (node (lf 1007711) (lf 909834883244310596) (lf 1007711) (lf 1007711))) (node (node (lf 5838921751) (lf 927820693310210064) (lf 990902974870536228) (lf 5838921751)) (node (lf 11806208975238779568160) (lf 15034056800) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 876645) (lf 107764957872140) (lf 876645) (lf 876645)) (node (lf 3293461) (lf 134155384815696) (lf 3293461) (lf 3293461))) (node (node (lf 1319063) (lf 9298239956233342550032) (lf 115454224498730) (lf 1319063)) (node (lf 12175328513094792527882) (lf 8855446060660679245876) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 2072811) (lf 122607894986788) (lf 2072811) (lf 2072811)) (node (lf 3260743) (lf 828737103596027912) (lf 3260743) (lf 3260743)))) (node (node (node (lf 107762072748165) (lf 13087408144) (lf 945837291111481364) (lf 107762072748165)) (node (lf 92487031319406406334308386) (lf 131951865233436) (lf 6979977276) (lf 92487031319406406334308386)) (node (lf 65426781003847) (lf 117661435084884) (lf 65426781003847) (lf 65426781003847)) (node (lf 17248985305) (lf 1004411580500721714) (lf 17248985305) (lf 17248985305))) (node (node (lf 44531361882121) (lf 107214598209590) (lf 101158828195876) (lf 44531361882121)) (node (lf 9076653869361651826838) (lf 100067638165556) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 68725987057693) (lf 1004393985495842824) (lf 68725987057693) (lf 68725987057693)) (node (lf 1958111) (lf 122608700686404) (lf 1958111) (lf 1958111))) (node (node (lf 84628054252200188107210772) (lf 100065222246416) (lf 909818389160345638) (lf 84628054252200188107210772)) (node (lf 1613893) (lf 131956025983066) (lf 1613893) (lf 1613893)) (node (lf 1892515) (lf 120959097602060) (lf 1892515) (lf 1892515)) (node (lf 3227941) (lf 122610042863704) (lf 3227941) (lf 3227941))) (node (node (lf 4362346525) (lf 688152) (lf 7453367409167124955186) (lf 4362346525)) (node (lf 13758980293) (lf 1008916280176803898) (lf 13758980293) (lf 13758980293)) (node (lf 7584210991) (lf 115455096930340) (lf 7584210991) (lf 7584210991)) (node (lf 3162451) (lf 74773770665992) (lf 3162451) (lf 3162451)))) (node (node (node (lf 1122313) (lf 878301993364799516) (lf 801722102901522452) (lf 1122313)) (node (lf 1482805) (lf 8264979100320919928860) (lf 7969903274725300846660) (lf 1482805)) (node (lf 9076798002144061472918) (lf 1008919572671791182) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 16980599019) (lf 1004411580903374904) (lf 16980599019) (lf 16980599019))) (node (node (lf 12013707411) (lf 119860190535770) (lf 101159096746020) (lf 12013707411)) (node (lf 33539064487979) (lf 113261912113206) (lf 33539064487979) (lf 33539064487979)) (node (lf 1008927827197264028) (lf 105012487913480) (lf 1008927827197264028) (lf 1008927827197264028)) (node (lf 17248952545) (lf 108858631249990) (lf 17248952545) (lf 17248952545))) (node (node (lf 12550627467) (lf 8264952072126085890064) (lf 7748515307749944885286) (lf 12550627467)) (node (lf 47834057990151) (lf 900825490670485556) (lf 47834057990151) (lf 47834057990151)) (node (lf 1876165) (lf 122605479100436) (lf 1876165) (lf 1876165)) (node (lf 3227955) (lf 882780298318807048) (lf 3227955) (lf 3227955))) (node (node (lf 303139) (lf 102260219002904) (lf 101160438956088) (lf 303139)) (node (lf 1071978770998018190) (lf 1135017070146060352) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 13577380161132323209296) (lf 1004400584578973734) (lf 13577380161132323209296) (lf 13577380161132323209296)) (node (lf 3440987) (lf 5369004044) (lf 3440987) (lf 3440987))))) (node (node (node (node (lf 1106053) (lf 3342697) (lf 107756703416332) (lf 1106053)) (node (lf 819750800901554310) (lf 113255335444504) (lf 990893079265935416) (lf 819750800901554310)) (node (lf 133605361344659) (lf 119860459274330) (lf 133605361344659) (lf 133605361344659)) (node (lf 68727329300533) (lf 105014501376038) (lf 68727329300533) (lf 68727329300533))) (node (node (lf 13624369291) (lf 1638563) (lf 81370840268820) (lf 13624369291)) (node (lf 64324987297813) (lf 981896879422521372) (lf 972888576092667978) (lf 64324987297813)) (node (lf 51133398278171) (lf 9298140915524447191126) (lf 51133398278171) (lf 51133398278171)) (node (lf 16980599029) (lf 118760074313788) (lf 16980599029) (lf 16980599029))) (node (node (lf 99516339626117) (lf 1008923975214694486) (lf 909834881834975268) (lf 99516339626117)) (node (lf 11658900734477227950108) (lf 138551351017536) (lf 11658900734477227950108) (lf 11658900734477227950108)) (node (lf 106389051217826615441096736) (lf 6375637004) (lf 106389051217826615441096736) (lf 106389051217826615441096736)) (node (lf 3260685) (lf 1099000918181838922) (lf 3260685) (lf 3260685))) (node (node (lf 120957017759898) (lf 8043708236831480463376) (lf 6979813418) (lf 120957017759898)) (node (lf 119310502125705) (lf 927840484922605620) (lf 119310502125705) (lf 119310502125705)) (node (lf 1925227) (lf 105013293416468) (lf 1925227) (lf 1925227)) (node (lf 3506497) (lf 74772159692808) (lf 3506497) (lf 3506497)))) (node (node (node (lf 1409359877) (lf 3375485) (lf 1098993765584617484) (lf 1409359877)) (node (lf 16040452239) (lf 1135030259721961496) (lf 107759119401020) (lf 16040452239)) (node (lf 51133264076869) (lf 1008923977697722454) (lf 51133264076869) (lf 51133264076869)) (node (lf 2023667) (lf 118760074313770) (lf 2023667) (lf 2023667))) (node (node (lf 5301985295) (lf 16107724912) (lf 7969939277134040809492) (lf 5301985295)) (node (lf 30239992635415) (lf 8855419025868775440412) (lf 9003002015344788996178) (lf 30239992635415)) (node (lf 9224371956933029675162) (lf 12818645087) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 2105595) (lf 107758515519556) (lf 2105595) (lf 2105595))) (node (node (lf 14429642887) (lf 1134986279256260624) (lf 120952453726244) (lf 14429642887)) (node (lf 12953526433) (lf 123159127523406) (lf 12953526433) (lf 12953526433)) (node (lf 843843) (lf 122608834625548) (lf 843843) (lf 843843)) (node (lf 3424537) (lf 990907373118521426) (lf 3424537) (lf 3424537))) (node (node (lf 1269911) (lf 112160655245336) (lf 134148203872298) (lf 1269911)) (node (lf 129206509478091) (lf 864791189650931766) (lf 129206509478091) (lf 129206509478091)) (node (lf 16980517069) (lf 107758515421220) (lf 16980517069) (lf 16980517069)) (node (lf 3195211) (lf 74772159889416) (lf 3195211) (lf 3195211)))) (node (node (node (lf 4764803079) (lf 1597464) (lf 747678906030800916) (lf 4764803079)) (node (lf 100617462112403) (lf 7084360458003596869660) (lf 115455700910140) (lf 100617462112403)) (node (lf 103367511432038939215052822) (lf 138552156323924) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 140753999134936) (lf 972882534818578482) (lf 140753999134936) (lf 140753999134936))) (node (node (lf 9731956873) (lf 981886984287633466) (lf 5369053220) (lf 9731956873)) (node (lf 31339772813337) (lf 13691682868) (lf 31339772813337) (lf 31339772813337)) (node (lf 12839492374438441861148) (lf 1004403881100640264) (lf 12839492374438441861148) (lf 12839492374438441861148)) (node (lf 8658067553) (lf 909835989198389318) (lf 8658067553) (lf 8658067553))) (node (node (lf 1269787) (lf 13691387920) (lf 7231952430489609371686) (lf 1269787)) (node (lf 11953940565910645915652) (lf 138554572243056) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 1990851) (lf 6980100108) (lf 1990851) (lf 1990851)) (node (lf 3162407) (lf 120959097700444) (lf 3162407) (lf 3162407))) (node (node (lf 6509830169) (lf 16107044888) (lf 9002902918560800620594) (lf 6509830169)) (node (lf 1695823) (lf 1135019268766662714) (lf 1695823) (lf 1695823)) (node (lf 16175194343) (lf 122610042732580) (lf 16175194343) (lf 16175194343)) (node (lf 3293523) (lf 9003001974662858768392) (lf 3293523) (lf 3293523)))) (node (node (node (lf 1188963496369373188) (lf 112163273539612) (lf 828743699323617300) (lf 1188963496369373188)) (node (lf 64325255864371) (lf 918839887569354780) (lf 990899676335702084) (lf 64325255864371)) (node (lf 48934106603545) (lf 8265123242996786741326) (lf 48934106603545) (lf 48934106603545)) (node (lf 16846315707) (lf 1004421476508172344) (lf 16846315707) (lf 16846315707))) (node (node (lf 12013756563) (lf 13691805780) (lf 101160438923300) (lf 12013756563)) (node (lf 104466155454618) (lf 131953610063926) (lf 104466155454618) (lf 104466155454618)) (node (lf 1826911) (lf 945830694914506760) (lf 1826911) (lf 1826911)) (node (lf 3195139) (lf 1099000917913403462) (lf 3195139) (lf 3195139))) (node (node (lf 1286173) (lf 7600923328666862616592) (lf 9002956955159259398182) (lf 1286173)) (node (lf 12027736550504384708614) (lf 9298023803242437673012) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 7986815079) (lf 891794096455729172) (lf 7986815079) (lf 7986815079)) (node (lf 3424565) (lf 6124985639985762959368) (lf 3424565) (lf 3424565))) (node (node (lf 1368227) (lf 963875879145439256) (lf 1098979471933276216) (lf 1368227)) (node (lf 62127843434513) (lf 1135019269169315904) (lf 62127843434513) (lf 62127843434513)) (node (lf 7852679251) (lf 122606687060006) (lf 7852679251) (lf 7852679251)) (node (lf 3342685) (lf 828753594659684364) (lf 3342685) (lf 3342685))))) (node (node (node (node (lf 1597573) (lf 3482023) (lf 118753161871372) (lf 1597573)) (node (lf 8486322024707295297670) (lf 1135020364117164056) (lf 8117513249515194957880) (lf 8486322024707295297670)) (node (lf 1089990970752647314) (lf 113263120121934) (lf 1089990970752647314) (lf 1089990970752647314)) (node (lf 13724936101522781667380) (lf 1099000915765919782) (lf 13724936101522781667380) (lf 13724936101522781667380))) (node (node (lf 9887580933094851559428) (lf 13825761358) (lf 7969876226739257507860) (lf 9887580933094851559428)) (node (lf 134702322573461) (lf 7896134290838605381660) (lf 990907372917112912) (lf 134702322573461)) (node (lf 121510733439179) (lf 9298239996915272777818) (lf 121510733439179) (lf 121510733439179)) (node (lf 141304224719069) (lf 122610311200828) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 98966046916740) (lf 1135026965952036954) (lf 990899676335603748) (lf 98966046916740)) (node (lf 516151) (lf 14362935382) (lf 516151) (lf 516151)) (node (lf 141302345474265) (lf 12818137100) (lf 141302345474265) (lf 141302345474265)) (node (lf 3408145) (lf 118753631862864) (lf 3408145) (lf 3408145))) (node (node (lf 270359) (lf 981863889644453904) (lf 107759119401002) (lf 270359)) (node (lf 110514207752328) (lf 963869282075836468) (lf 110514207752328) (lf 110514207752328)) (node (lf 1958123) (lf 1099000914557960212) (lf 1958123) (lf 1958123)) (node (lf 3195205) (lf 882780298319052808) (lf 3195205) (lf 3195205)))) (node (node (node (lf 2483134469) (lf 3539325) (lf 81366679322644) (lf 2483134469)) (node (lf 1974447) (lf 102265050841116) (lf 990900775847247932) (lf 1974447)) (node (lf 48933972254741) (lf 1135030264822464608) (lf 48933972254741) (lf 48933972254741)) (node (lf 16577880279) (lf 14966128682) (lf 16577880279) (lf 16577880279))) (node (node (lf 13892722831) (lf 878304193596047406) (lf 8117540251321749930004) (lf 13892722831)) (node (lf 101717107957927) (lf 9298239962830412316700) (lf 101717107957927) (lf 101717107957927)) (node (lf 53332555817045) (lf 122604673400840) (lf 53332555817045) (lf 53332555817045)) (node (lf 2105535) (lf 1004418178778546244) (lf 2105535) (lf 2105535))) (node (node (lf 31337759301653) (lf 7600761199080276983824) (lf 990907372917112868) (lf 31337759301653)) (node (lf 565315) (lf 14630469716) (lf 565315) (lf 565315)) (node (lf 1892581) (lf 6375997452) (lf 1892581) (lf 1892581)) (node (lf 3490077) (lf 122609640210514) (lf 3490077) (lf 3490077))) (node (node (lf 1237135) (lf 1134992876326060056) (lf 828760193340211250) (lf 1237135)) (node (lf 129207314800843) (lf 900825491073138746) (lf 129207314800843) (lf 129207314800843)) (node (lf 2072805) (lf 122608834625572) (lf 2072805) (lf 2072805)) (node (lf 3342667) (lf 1098953083654209544) (lf 3342667) (lf 3342667)))) (node (node (node (lf 11208302727) (lf 117658683621400) (lf 7969741118750436147220) (lf 11208302727)) (node (lf 102816619585683) (lf 8043591149838238384156) (lf 1098997064119550012) (lf 102816619585683)) (node (lf 135804250415303) (lf 1135024767532761174) (lf 135804250415303) (lf 135804250415303)) (node (lf 140753998905528) (lf 105015306682418) (lf 140753998905528) (lf 140753998905528))) (node (node (lf 3422724115) (lf 105564055699520) (lf 134148203560996) (lf 3422724115)) (node (lf 1405154423445291032) (lf 119858847760436) (lf 1405154423445291032) (lf 1405154423445291032)) (node (lf 139103053766861) (lf 882780300131205128) (lf 139103053766861) (lf 139103053766861)) (node (lf 8657838145) (lf 122608834707526) (lf 8657838145) (lf 8657838145))) (node (node (lf 6107144219) (lf 123154966773776) (lf 828753597881057318) (lf 6107144219)) (node (lf 125907571875973) (lf 6863008549512073887796) (lf 125907571875973) (lf 125907571875973)) (node (lf 1876069) (lf 134155384815628) (lf 1876069) (lf 1876069)) (node (lf 3162411) (lf 1099000919389798492) (lf 3162411) (lf 3162411))) (node (node (lf 10805813393) (lf 109963242799128) (lf 9002956961756329164850) (lf 10805813393)) (node (lf 100949364644900102929432590) (lf 9298140900131284402234) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 16040911055) (lf 12818645028) (lf 16040911055) (lf 16040911055)) (node (lf 3178841) (lf 81367887151116) (lf 3178841) (lf 3178841)))) (node (node (node (lf 79174032212100) (lf 1008895937198424092) (lf 7748461254658811691028) (lf 79174032212100)) (node (lf 29140480991253) (lf 8855301932278463594524) (lf 8117513256112264724548) (lf 29140480991253)) (node (lf 12691792317210438565912) (lf 9298239990318203011150) (lf 12691792317210438565912) (lf 12691792317210438565912)) (node (lf 9298289549712696230074) (lf 1098983324787834936) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 1220629) (lf 123158993854560) (lf 101162049536036) (lf 1220629)) (node (lf 35738222026805) (lf 13691732026) (lf 35738222026805) (lf 35738222026805)) (node (lf 778319) (lf 990896930509520904) (lf 778319) (lf 778319)) (node (lf 3293443) (lf 945866978798223434) (lf 3293443) (lf 3293443))) (node (node (lf 51129237020685) (lf 109960827142160) (lf 101159096746026) (lf 51129237020685)) (node (lf 127008023060679) (lf 963880283500363828) (lf 127008023060679) (lf 127008023060679)) (node (lf 16040911047) (lf 1004413777510744084) (lf 16040911047) (lf 16040911047)) (node (lf 3277113) (lf 7231790284410349322248) (lf 3277113) (lf 3277113))) (node (node (lf 1315106069256880132) (lf 113263120072728) (lf 7969876246530466807864) (lf 1315106069256880132)) (node (lf 1728595) (lf 981890277923520576) (lf 1728595) (lf 1728595)) (node (lf 16846332147) (lf 891817740720455718) (lf 16846332147) (lf 16846332147)) (node (lf 3440993) (lf 828760191729549324) (lf 3440993) (lf 3440993))))) (node (node (node (node (lf 1597575) (lf 3195253) (lf 107757508788236) (lf 1597575)) (node (lf 10994736874783047434250) (lf 138546787287064) (lf 990893080071340088) (lf 10994736874783047434250)) (node (lf 64327403610195) (lf 1080977173689270350) (lf 64327403610195) (lf 64327403610195)) (node (lf 16980549875) (lf 107764957872170) (lf 16980549875) (lf 16980549875))) (node (node (lf 1206980094170578948) (lf 14362894422) (lf 7969885233938512265236) (lf 1206980094170578948)) (node (lf 1098979476296319124) (lf 963856087936303132) (lf 118754235842640) (lf 1098979476296319124)) (node (lf 121510733373595) (lf 122608700391487) (lf 121510733373595) (lf 121510733373595)) (node (lf 1056891) (lf 134155384815676) (lf 1056891) (lf 1056891))) (node (node (lf 3691192343) (lf 9663873040) (lf 990900775847247908) (lf 3691192343)) (node (lf 1564855) (lf 16913072252) (lf 1564855) (lf 1564855)) (node (lf 9445746397716005191840) (lf 105015708942348) (lf 9445746397716005191840) (lf 9445746397716005191840)) (node (lf 3424531) (lf 12818645072) (lf 3424531) (lf 3424531))) (node (node (lf 778263) (lf 8265105194513416765456) (lf 972888576092618794) (lf 778263)) (node (lf 58829979639883) (lf 1135006070466052148) (lf 58829979639883) (lf 58829979639883)) (node (lf 16846250187) (lf 14965620772) (lf 16846250187) (lf 16846250187)) (node (lf 3342661) (lf 8117369107938839773192) (lf 3342661) (lf 3342661)))) (node (node (node (lf 4630814725) (lf 3506559) (lf 882786895388770324) (lf 4630814725)) (node (lf 131954281660560) (lf 113260167282716) (lf 990902974870536252) (lf 131954281660560)) (node (lf 64327672045589) (lf 981897982155374670) (lf 64327672045589) (lf 64327672045589)) (node (lf 16577650871) (lf 882810542271004722) (lf 16577650871) (lf 16577650871))) (node (node (lf 13892706439) (lf 864790095440904244) (lf 1098959680724336660) (lf 13892706439)) (node (lf 100617327796375) (lf 13423198254) (lf 100617327796375) (lf 100617327796375)) (node (lf 51133398294557) (lf 105012487553032) (lf 51133398294557) (lf 51133398294557)) (node (lf 2056383) (lf 990899676537126980) (lf 2056383) (lf 2056383))) (node (node (lf 48932092846101) (lf 8264843985735028801552) (lf 120953259130916) (lf 48932092846101)) (node (lf 1614019) (lf 123159664394326) (lf 1614019) (lf 1614019)) (node (lf 1876131) (lf 122609640030220) (lf 1876131) (lf 1876131)) (node (lf 3490079) (lf 990910678095855704) (lf 3490079) (lf 3490079))) (node (node (lf 1826959) (lf 12885426200) (lf 97861904072754) (lf 1826959)) (node (lf 8634004080183119200394) (lf 7896071256936496496698) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 1957999) (lf 12818448420) (lf 1957999) (lf 1957999)) (node (lf 3211601) (lf 9002920909869565952008) (lf 3211601) (lf 3211601)))) (node (node (node (lf 11208417415) (lf 10940022812) (lf 909808493555695636) (lf 11208417415)) (node (lf 8929061901273753084066) (lf 7084387479601361141788) (lf 891820483728162884) (lf 8929061901273753084066)) (node (lf 135804116066455) (lf 1080987069562355808) (lf 135804116066455) (lf 135804116066455)) (node (lf 8389615675) (lf 122607895019576) (lf 8389615675) (lf 8389615675))) (node (node (lf 5570453523) (lf 1135012670153392192) (lf 97861903990820) (lf 5570453523)) (node (lf 12953526455) (lf 102266795671606) (lf 12953526455) (lf 12953526455)) (node (lf 123709890863261) (lf 1004411577682149384) (lf 123709890863261) (lf 123709890863261)) (node (lf 17249050817) (lf 1004421477447696454) (lf 17249050817) (lf 17249050817))) (node (node (lf 12550643867) (lf 918833289694183440) (lf 972868784883204134) (lf 12550643867)) (node (lf 8412634141899923931268) (lf 918836590645035060) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 7852564549) (lf 122605478952980) (lf 7852564549) (lf 7852564549)) (node (lf 3309867) (lf 666607512983797768) (lf 3309867) (lf 3309867))) (node (node (lf 15100813457) (lf 1135006070465789976) (lf 1098976173398753330) (lf 15100813457)) (node (lf 131405532684431) (lf 927851487286640704) (lf 131405532684431) (lf 131405532684431)) (node (lf 1974385) (lf 134148203995172) (lf 1974385) (lf 1974385)) (node (lf 3293529) (lf 1098959680723648524) (lf 3293529) (lf 3293529)))) (node (node (node (lf 109960827576454) (lf 11678277678) (lf 9002839851673342902292) (lf 109960827576454)) (node (lf 33538930286613) (lf 109961632448540) (lf 9002983993249698086980) (lf 33538930286613)) (node (lf 123709622509769) (lf 1135024762163740756) (lf 123709622509769) (lf 123709622509769)) (node (lf 70926889558077) (lf 108858027065404) (lf 70926889558077) (lf 70926889558077))) (node (node (lf 46732801155093) (lf 113255335444515) (lf 111055640952868) (lf 46732801155093)) (node (lf 68723570860085) (lf 138550948364346) (lf 68723570860085) (lf 68723570860085)) (node (lf 1827023) (lf 74773770788872) (lf 1827023) (lf 1827023)) (node (lf 3178761) (lf 1004421477716131914) (lf 3178761) (lf 3178761))) (node (node (lf 85837127663781805736280084) (lf 1135017066924834832) (lf 101160438923306) (lf 85837127663781805736280084)) (node (lf 118211393151111) (lf 1135017069340753972) (lf 118211393151111) (lf 118211393151111)) (node (lf 15503777959) (lf 945837291984273428) (lf 15503777959) (lf 15503777959)) (node (lf 3440955) (lf 7748299118475156291592) (lf 3440955) (lf 3440955))) (node (node (lf 30239724199943) (lf 131954818023448) (lf 7969885253729721565240) (lf 30239724199943)) (node (lf 50033618214931) (lf 8043744292016778559552) (lf 50033618214931) (lf 50033618214931)) (node (lf 16577880243) (lf 105014501179430) (lf 16577880243) (lf 16577880243)) (node (lf 3539297) (lf 101159096745996) (lf 3539297) (lf 3539297)))))))
set_option maxRecDepth 524288 in
private def p33661 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x12c228ec4f90a39146e27c851a8a4313e4290539586824f029c4c3452711154e2a99394a60313f4980419383e2064a986c31f26194f3e0228766a79b051c3eac7f70e5f20a439742138afe084a3b9c7730ffa1f523b8c8290ee14bc69788248a797057c0c453c98c32208e1a7879d104545ae06b939ea0a341448b553c78312058427253c58afa1942973c56725cd04560b48114a787015c0318398a783018c2bf8388a77f07c4335866504c94ef605e80b900510d3e19b834ea777151400f932aa76713c436b8510a597059c965532d8dae11cc26280fd1eca4cb49d953b9a772107c21c843521294ee69dc842d0852425a9dcd0af088249d29dbcb0113820b4457151678cd2136c34e4415868a1052828d05120aa11048b35051885a10a482853b5898a4e5a9d9c1c705f24ec60aa817ea75f10b493b53ad888210b493c53ab82d202c40e047398f261ce29cbc1d5272d198e0ac866307f2124a36fc6df222640fc21391168a2b13c428a436180860d829d4c5cf0b9a15527b2c4f1039213142884f5f9eca4ea40bc817b1ebd4ea67c181751ed53d967ba8f6502ee3eca9d3c057274b010403b53a3a13a49fc210927aa74342f4941842b255d4e7e19b803d020e4d8c1a744158c0a10529cec15d031145be27e863b06ee119a8b5d05922de10ac8b5539b9b2e3cf42158ecca7334244928842b246110560798414a72f13c436b8511264a0caa9cac545003e0852179c31d05e50d8e1e28362a72703a420b5391802e007c03b538f8082044c9c6c01b00ed4e2e02b8214a71313ec27e8410a70f15f42bc86ca849307b41245385868a03a420a46df8dbe411c211904a8dbf10f4215913686671b7c1995383868a10529c0c571009e1624037937f901a1c163f88704a6fb010403e537b814e08a217ac31d05e94de618e866b05e94dde0af818ea6eb156c2c4537383d6021c10e53718bb217542aa447b888a11ea1a5c33706954dbe0f580870441148e3738522a6db156c1a7536b8d721abc32b5369863a17dc2fd82f0a6cf07ac04582208f3b1fc43ce536581b200ec147842d26064bec08347278fe21c9a9b1c79f0e531e143944fcf9f9e10fc2138fcc9f9f3f2c2168fcea6c315042a18676a6bf14e429d8676a5b715fc96d535d8d7e1aec35c8209059206dc118535b8d7e1aec105823087cb13e405b83e4a6b30c6c37481e106654d5e3748520a6ab0fc436985c726a71fe440b88150bc94d463688328a69f13c436983f10a254d369748742a697199c36c86caa6930d0427f84fd07114d163749344a68f022c10f476590561d929a2c4f903c2148a9a1c0b701a54d062aa861f0b794cfe079841885670c5c159533d8e021e5a99dc46d08e22812991c31326454ce6019834ca66f0d0402e80c10711084e0f78063045a084a99ac46d08e2287a999c3f107d62602998c7870ec320ec3b0532f835606f4069532d8fea1cd641987348ccf199c3328554a65707bc10952db83de4b6a994c31b06654bbe27f80c125dd4c9e27881d52646144c992c78f0ff71ff43fd532383aa0cb2990c66302b20ba298fc31d0ce61734365531d89f60c7433a86ca832718140798260832306440d2819283f315740fc531b8aea01441b7531983ee4c5e03693158e8a1c064168700a62705bc244867909d5196633586ca8cab19643588654a62300b4063809aa61f1bb43ca41f583ce07d20fdc1e7006e07ea984c1e7051607ea3abd3090ead1be63ce86f90e9607da986c63f02620b12985c1e703f51eb63d6930990561e5203dc019002201ea1a8c55f007a11041a853078c0619d41315305885a036408453038ac20a3c0fd53018c7e04c423252ff8392068c288873b10761fca97ec10925f71d24392c8110e49046e0bb80a0822b19a425740818236004c08a407f8102003c03f52f989f2148a97bc0e302214bd633982f0a5e715542ee85f70d95038e07280e303814bc63b2882b10394bbe2ed83e487d313fc2ed83e886bb0cfc1ae52d383e20a5c969475589fe0f9237ec6fd0ea91ea63f887a8a5db20ac3d647a1867e0d8a376c6ed0f414bae07381168ecf0cfc3b352e990561d5a972c7a30f5d1f36404881d25c91bd637a87cca5cf0f2c1b1480b8b121bc6378880aa5cb162429686128ed31bd43b447a38de21e8a3dac33f06c11d7e3ac875e8ecf15a41b147598df21ed23a8c751105a1d623a7c82b0e9d1d6e3b388270eb54b8e2b985888e37205c38d52e1825604bc01452df825a04a401452dd8cd2058425752db80c6085296cc4fb075a0f92195c31306554b5e14980e704c14b5696a841b085e47d296ad1f708464852969c0e70bf60982968c1a7035e063a967c5590c254b1e0af815d258d4b3635b86b5030a061c0e052c5835206c40c75221a4420a2c87a52c38876108c90c41f783ce07da137d2c504de4b0a95fd2bf259a09a413e90dea59b46fc13591009ff33fe47f18279203909be137910b04d64712965c6b70d5e0bd2962d2c5050209a413e90e484df09bc14290daa593122c47a52c3a58a4b0a963c0e70052153c13152c5a58a09d414590d8a58b43e413891baa587439c8d9827923dd4b0660883f112e54afe8db90ef04e2479a95ec41d085e42c295dc337086e0d2a95cd2b9257600b40188fd2a5774ae47b680371ebd4ae6017803500763d8295bc1d50651) (ReplayFast.packedGroup 6 0x51a61a2834309590ace31682b2a8cf0ed40b484b0a8c70eb4a3154658c22040485e47b98f720332a31c6af0d665186258945f83621d523c0c7370f014c6602685732631125624a8686a8bb06c4258545b8de21d02a2cc039069a515e04d94558e261e7aa28c191258a063ca2880d2a8a711cc9c9540f83b6503aa28c04100e650c2a27c041022d513602093270051512e92b908b088248aaa24d32700ed511e9a3851086bb010c1ae54458e5e1e2c19653e78cd24f9aa21c49f0381508e0e4847301fa508c7b25441a5b60e6aa1fc041287b038c08b543b82c213540c7543986ea0f9aa1bc4dd0a4150d63f287f4a8671cdc3c753fda7fa0d3a9d5c6dd27550bae0aa82eaa863056c0ae802885d70c04175542f823e052aa16c161031d50ae2fc9384a853070415f8230a84f204c2f253ffa7fe0332a12c15f26f1508e3ea814ca84318dc365541f8bfe1b2aa0ec58928371bc43a254198f1e1fec28a54178eb21cf2339c67305e95056375874326154fb618393eca8271b041185411898e1b3c28953c9860e4f22175c65f05d5503e3738520a81b15a43da540b8da2502619594078d12501640887889007200c3e9844ea80705849f34819903217929a8c5150faa052a9a7c6d326a24d3aa00c6dd09ba4f029ffc72f0e314ff63a6879ea7f74b7c16353c9838e131c9e453f98cea12ca9fbc5ad0aa94fd627684b0a7af18b4093844ea7930fc49e447398b8e4f5c40d85e4892b1ce441b415982b212529f9c05726554fc69a88512a7df159c1ad53ed8da20caa9f5c57f070d4fa60d880d2a7cf0eb425853e5876202429f1c3ad25dd4f860ed84df0a414f7e0b5867509614f761b883e2a7b703f40bf53d986e20f9c3608466a7af071c9eac6d506554f4e26a85208e3b1c743c753ab89c24eaa9e8c6d706551d8e3fd8762a7931b5c19593250a25179e40a85e690371e1440d53c183be1482396c7350e59206640c8514a757076c29047318e621e3a249c3f909254e8e28988198ff620623dcc7b90e294dee11c807e8b97172c114536d8dea1e6a9b2c65d09254d5e28893518d124d1e40887f4a683076c97c53398f3a1cf2993c05300aa070298cc6f70e794c260d18804a60717441f352ff8abe4f22963c37108cd4aee079860504c54ade2b29340908313c497f483f80624c623e6c5590f9920f69dc93a2823700d408d483b86264c9a41cc1f1258d20ce27d93aa8cc713cc331483180664db21b1c34306c520b618c937a905713e49ab482986264d42413c1e726c9208619b9338902f16549a347fd80764c0a3f8c561261107e60f381f8848b07b412241f383ce07ca196c313065908860f58220843f07ac10f43ab86760eaa289c4f10a250da619c836886df0ce41b742b5862e0ad2102c1e90409080e0f4820284530c6411443a786760e9a10ec1eb0439092e0f6824a848f07b4123479386264ada194c31306510c9e1898326869b0cdc1a64791807a4aea1a4c3370691101619e840486d70ce41b5436d86720db2200c33d0801102619e840888070cf4201449589e6125239dc7930e751e163c9879083471ff40d147378ffa1cda38ec7fd0e391cc63fe8730801b1e14006474d8f0a1d32389c7850e251c1e3c287068edb1e143b646f78fe21bda3efc7f10fbd1f0e3f887c28e231fc438847cf8fe21f3a40ac8171029038641480e08edf20a43b747d390521f4a408c83310611f9641987e48efb20cc3be48019076200237dc83b0df51f8e41d87e28f7320ec3dc477b90761dea403c81110411fb640887ec8fbb20443ee478390221e0a3bbc8110eed1fae41387ea8f83209c3e047b1904e1ec2386c8270e191f6641687d88f7f20b43df4775905a1dd239fc82b0e7d1bae41586ea8f8f20ac3e346ad90821ab2402c83f0d59200e41e86ac900320e43564535900a14d23a0c8030a691cfe40085348e7b201c29a41a38e7e068a39dc74103451c7e39e81a28df71cec0d140e18e3e0382006c6fb00191bde37b800c8de71bcc00646ef8dde0032375c6eb00194ece02287a085d30c5417442eb862a0baa249c4f30925113627a844c889713d4225444f89ea113a1ecc4f707b10f5e27b83d6874b0cec1d243a986760ea2203c33d080d144627885108a1b13c4286450f89e2143a95ec43725794b9e19f92e6822b13ec08a539383aa4eca1b0c33f06c1148e27c852286670c6c199538b83de4e2a9b3c34527254d3e0e9934ea6471b5c991535b8b2a4d9a05ec0bd26b54cfe302933e86a30cdc1a8530783e24c1a990c31526414c6e19c931aa5eb0c7497a52dd89b64b72118c32104610d7e19f835e895713ec255435b867e0d6a1e1c34307850ef61a183bc87770d0c1dd52d783e24b5a1f1c4ff07c50f8627f83e087cf13fc1f342c3863e0b0a163c31f058d0b2618f82c888230d1420842f1863a0bc2177c31d05dd08560f78214842307bc108421783de085a12ec1f104b909860f8826088330d1420c4413868a104a107c1ef041d0e1e1a0838688d313f4234446789fa119a232c4fd08c90b0618f82c0858b0c7c162426583e2099212fc1f104bd098e0f8826287130d041c4438586820e121c0c34107010e0e1a08382877f0d0c1df43c186860f0220bc345082d118627e846088c713f4231451f89f2147a259c4fb096512be27d84ae895b13ec25644b189f6)) (q (ReplayFast.packedGroup 6 0x150c6d08d9d03da013c2b8833710421e54376836d06de0f3c22183bf270636e46e285951be12036703880ca95f52cc563549781d2003c08b516b888245aaa15c03b0276525a722c2672a1e39146d68e3f1d1309c473c4e4584ce52bc72282672a1e36847448da5285635641398da8a85715946ad8db3294e32fc02780331bae15c40dc86c50c96119c6e595130d363744217834f0f2a1bb41b7844528563712744c2691b513916133951b1c8a09c413594af0aca54647445513863e0c84a89862aaa13003c00d81169d1300fc72e864b1d1e529c6689509069e107431585f91d11546601f869b1cba3a543258e8f085e0d3ca8494a719a13916a878d5b1c8a395c01f951903ed546e1338609295d54663a295178de2530aa8ac31d063e0c84107801b04ca544e2a18210aa23013c09d806eaa1f0c7418f832104be09742a1801b042d3bae18e831f1d92534c71f4e45863a0c7c72294d31dd55436043809aaa171e541a646f98df20d32a84c0310df1541e3a681f69bdb2d5c18f83211bda14dc1085505806209e40fc435f801e0d7aa81c595074d5406018802f1ab153fe2a182649bdb37b45ab4e0b8ab209ec70554f58dea1e9aa77c55d299f50740fc4e0b8be237926fdc5611eb11f3e3e7874a9be317cc39f4ded863e0c843d0800f041d366637b874a9ab70c7c190857f00c6085a689c03b050604eca674cc58ace1e825abccc51ab653d46f88b57008a1e84a7a85671be12d5e6cc8b57006e344a5abd4f51be22d5c70583c71a2637ec04494ef0e961c4404f817b1bd953bea778d98a9f70e341b04b579b322d5c13394fb29d637c2a7ec05900f953ee6628d5b29f3011497354f78e9a07d2a7acd9916ae53c613394eb8ac653a601f8e15a616383e3a58e078f3a0d326ffc0891bef1d2c388809e9bd34ff49854de38ae20da2662cde31bd238542208df10ace378c6f48e15088237c4a78874b0e0a10e47038d99007652a46898cc51c1e0d6c1c58df71bfe013c063806c9c1f378c6f48e15088237c421c8e072952331421f8e0b1a2653c43a587111c1d539e22894dd80b20e1a988c08b0b2a0ea26f4d4e716ae099c6f48d99007653c43a5872729d2040a707c3c51bf637fc04493109bd3378c6cc803b01fa37a47038433086e04f47058df1198a53c42b480430e96344c1b187111bf6380e044809e9bd3192c6f180f716ae37a409d813f198a381ca568df10856380ca72829a9bc7539ca788749100e2d5c1338d9900761d2c39381091c1e378ca758e149bc7378c5ab826729ba186c1838deca9d7366401d94e716ae099ca758e0b29e21d2c39381091bc60c7434d8ded29e70be41838bd49c1f383c6cc54eba9ce366401d8b5704ce53c43a5872729d60422a78cd99007653bea778e0f8aba383aa77cd9916ae099c9854de5887218626f1cded1bc603dc0d581b30636344c0c481751471378e5ab8d5b29de0a4c6f28ded063a0c6c6f18af2a9df53bc18e831b15e553be5ab94ed052e37946f18deca9db1adc3628650a9d705e46f654e99a2605d46f654dd8be253746f254e781b2035c7018de529cb0c7418f94e381e6181413254e18b3616f2a6fc04306bd537618e831f0bda17bc13280f31c05536e3a488070c295366a6a81f2a9af000c00282210eb6092aa6ac74b0e22026aa69c5fb04bd2d9617c8b64a9a3021c04f47478e1a1d1a3b9c7730569293e2fc869b0c5529365278a4d05f62972a67c10725f607e2a66c56707960d6aa65c571009e0dbaa64c56906c1531e01d94c5820e4bec98554c38ae24dd2a60c451270952fe2f980df080952f60748116a95b15a4a54c39106c12d665ac89d705a22d9a5abc31f295a2d5c6f294a9158d52ae30c88070e912d5e6cc831f063652aca568ded063e0c745ab8de385ce378a40ec81d0c3152b618f831b05c652b2a5dc61929732094a5bc74d2615113e3b9844ea95b52b418d94b31bd152d62fc9366a96726e41688acaa9630c7c18d82e2a95f1adc18f86c506360b8c32854ada952379418f831b1b3252ae13582e31bd152a618e831f04be51b42fd8d5b1c2a0a3c6cc54a7863e0c84a52c057041d307e2e385e496bb0c144144801862a197c400497d835206c40c4497b92f62d9c17d8b5c92f70bfc1828bb692eb25f44ba8c1d07de25ea4bac3f107d625d24bec97d183e0fb461a54a3807e528637c8348881b1034234541f8c06507aa4fc65f0d11527601d81f2a93706bc259549983ae063aa4bc06f262a4c2a9a3c6cf268d52563718652816302c40598028a9271b8ca4854378dba50da38ec71d06590ba60aa865f05d120ae0f0882aa923076c28f477f83be4be215ac62d024e0ad23b8c7710efd523e2638b3ca91b4b7c014824f0589522e26084bf191152261f58a84a90f04c42345351839e4d42a42c4b9136d4fc632e93f0a907056c0c440f181e203b40e054238da6508aa40c1cd060a1b441698328a87302fc2e89438a8ff057c17a43b382c20ecc258547d898611cc9cb547b8bb603041f353e581764f92159c127056551e6133946d04dd51de02281168efb1df43c453d183aa4f42a13c801284d51d638f94738e5e050aa37d46f02ca0972a37c19328de097a3c0c78102fd51c613193070c0a12baa37c603095d4c861219320a8db039c12e546b8262119a9a3c511268e1a1a9f8c6cf27e1) (q (ReplayFast.packedGroup 6 0x566e25b8a1eab3309f474d55978bf618aaac9c4451dd15646ac885b32b263c8aacac38f1f7d564e27c84fd09fe284451183eb1449564627e8a06ab1f13f427f8c6307da26524c2c4fd130a13f427f958f07da30f2ac7c4f909fa314aac6c44108563d74ac5d4b31e6d562638687028bcf0cb42f3878c96bb075436b865d09720c145ae94050d0d56161c9807ca9871ad4361864e9f3b0a24aab480d9aa2530c2ad880d1f39559e27e84fb2911530e01f8d10a96717e49c454ab8312139aa44c0e9082552161a2933ea81334bc9ca8d14a7d713ec27f93e98b360eea7dfc05907053e762ad84fd09fe530c697939525c634527c8c6cf0d193e365538f8589722a827c0c67502d60bd27bdc3070602278a7bcc6d10cba50227b8c06327d53db6a448a7c936726cca4289b48db71b8432b46598db61962391c1a527d11c3e37193c0875302241d443598a66101a1abc04307ee0d5c1ac870f07963f3a387c0430e463e4c1ac80d900563db47df80891f6e0a240ba809f02121c943874f6f9ede04227b6c3c706ad1c8e1ac8357008600ac2f7842d078e0f2c3918f6c9edf101c3e387209edb03647c78f8d1f2202240bb848b080e1f443e587130f621fac04c83a507da1332391c1e7051e1584a594359808601147c38f6d06ae00ac1e383cb1ef602247ba8f5f0e450d5e021804506b23e1c021804506ae0d6c7ce8f71008a010c20f8f8107163de47c285710bde3db42b081e700560cf47b7873f0e861fc47ba4f6f808601140158f6d083e3e047c2838b1ef215c42128f83197a32e41ab8011001e163c2ca8f7b077e0f0424e83cf28f652ac7ba87f10e861bb41b680511ede4e1c99554ab8d3217ac2de4f9d8bde3e727e8c3f7096a3f427cec043008a3db42b0802b1eea0a2ca5587f08e4715841458df726150d66021802b00223e741ac95671f1a0224ac28f8b260a1c8c386809eab0f1214291558580860d640ba8f8aaacf10b42f780d90b360f0424484070fa21ca47c59305851a05d498253138cd212aa7e8c4ab091631221acc02b03ce0a3c1ac8fd1008601147af4fd183ce00ac3fe8561051e10b42f780d926253e76021802b1f263f44ac1874b0e223e74ab394d0ab0715740fb52fd851205d497e930aab03166c1df557f8c661182989c7430e961d243e38727100e101c98293130c3555f60f387fc86b34c1439287490ff90d5e1ac8357162155ee06380a0aaf3022404d4085867a037404286eaaaef13940b084ecaaeb1394276957382c212caab8c633090d55bea0e81f6a0cf09e4833556d82de13aaab5c571009e0db26adc5711ab555a615b8214aacf05d47db5565856e0982413c13d104d558e04782f4a90f18fca43556187020e2402c839c9ecf00dc0188f66aab7059c177555381be09c412595532615535ea6b852903ea1d0c97487652ab5535e12394d70ed21d240f9475d80760b9c06b82210eba4ba43b48743049614a4985555f9a3653ac133826b2962347aaaec49726cd556e12382450a66002c11055598ac6555e01f930aaaab15842f8930b0492554e3b28742aaa34fb4aa7c6fb0f0d55361c78078aa974ff43fe554581be17cc2034e3b9a1a383caa28e3b1cf1552634d95478aca18aa71dcd651c7609dc01f8b571d3215cca8d81f8aa8b34347078d271a36341c01f856304e2035c98587430e8a1d943789545049614b49ba8d4caa8b0b9c68b5541827a01ba7acc5631bd300fc6f44a4f8aca293a37ec6fd0f3d383e7078d0c9e730c045de4ec382764e7a73bc74f0405383e6e28ec31e72383ca728b5703d2363c799954129ca3ccc215803f1eb252e46f4831d063e099c141825f0bf639da41fc04d107d547e06a951eaa830a3ca59d4b30ff952e618e831f0bf60a5412f4ec39c1e3b0aa59c5ef085a52aa79ccf391a4d528617d86149e730c7c18e946d04ce00fca5c831f063a51b413394b30bda4b4ca728d3b2942354a707c31d063e550401f8f391c1e51b2a50c4290c313ce679c8d069c1f099c7074f39aa823ce401f8e0f9c1e07e279cd541007e539418e831f04ce0a3c12f85fb1e7210aca50554184820c7418f954104ce51b4775828f1ad15506aa081f4aa8715cc2c2554196ae15cca0e553f86420c6c11f43a989160ea2a9ec5710b1154ce2b8804f0b0e01b41f7836c9ab7013ca994b579ab62d5ca53932f06420c6ca9dc5b3047d54e6036937f0b0d54de045859507a20e9aa9ac39b0f6954ce1e8836caa6304fc083552faa5e00cc0168d26aa5f335401c8cb2aa5b15c42c352e5a5ca0e9aa95c00f0f6954a6190952786364cbc11f55258ab654661a695190f2d160e2ef8582aa0300eca808cb8aa4717e49c155218bf21552a8fc0d9063a0c7ca7282650bf63ce2a89c0871c3d3b96142930a9c8b00cc1a7933d00d937b63d4873c9ab737b46ad8dc59b8a15742ad8dac9b8b3b0c2b18dd69ab737b45ab8e451b8a544ca538d5b1dca3b0c67e804f007e0c7c190820f0422545400c85410ad6395c71a930b1d321d0c17392e90dda4d6c1b68f07079e0efaa89cb571bda37147229512aa3b15042de551396ae0c7c19082110ad6544c01f930b2a371d143789374aa331bc42c2551396ae356c6f68ea10ae2543ea0e81f4a9670c7418f8df181ce09926e2cdad1ab636cc6eb831f0642529c65f820f0422545400c801b0a82) (ReplayFast.packedGroup 6 0x52b40698569008a1ed41c594b309f213fc49d848b1e2a33c476d80c707a2262c25b8990927706b49e781b5190a063c49d4c8589f213ec6808c81098e16ec6424d0189f213ec26284c90b76325249ec1ad036a13ec0c7893c954352cc0d681b51b1a35dc0c58d81091624ec50bc17b1acd24ee27c84fb15422ab454784c30b762ac20fdc55d03f5208e24595448f7715ac9a48ee28b9317ec073829704c50d8e1e493ea8273073c39d85c881bb3c8c1b180dd0d6a06b40da86c302723d4c50b8d930cae0a640c780808273208c1b18f4701ba04e476394b31e6e13f427f8d5113ce3c2c3dd8e1502de24ec77493952b22384c680804d005a031cabd958900d924ee22283d11275385627c84fb0102189c27447bb9aa20d8c7a38e9b01ba52cc79b882309f213f40d681b51b2606240ba84210f75376e27c81ad036a13ec9e794aa927713e427e84ff18da241e2398c6286c7037409c8ec70ad252cc79b81bf09f213f40d684ff295a121c1c589071a023c8c7748d93008a24ec7a983631aa2034c7858cad818e0f44504898a927712d409c8ec71e460374a568d011d3652cc79b81bf09fa06b40da84fb1aa2063c06980c702f624ec49e83f9127128a60638998942f037409c8ec729663cdc41184f909fa109c4838f47027a3404ac88ee9088a3c8c2818c7a925f11141e88c62920f04e476380dd104652b4680864b027639d209cce9b1bb6158c01f80dd29663cdc09c841d1e8e192c73a827d1c2904e64838a290271241e2b18dda8f772a7c2388aa28d5b2c1c1688ae8827303741a7879f0e9a04e43258e751bb6566498545c987a6141c35643d98b360f0a1b6c0510aea0db209cc34f0f3e1c4c3ca834701ba52cc79b833d104632b427c84fd09de13ec27f8f471c6e320463d8c67120e04841ff83fd088a02ac4978d930272285c2a0856b0e7e0e7c2e48f0b07b20f0c3dd80830e7635440ab809e925f1b0c35a86570f3e1c4c06e8299010205bc4974e379c6e3d1a72cc5f3080938de4118471145f13f459a40dd81ba3b1c35a86c3145e193c27c84fd0722121a517c0dd1d8e28bc7858e03878e02b2517ce031a02354406e8ec7145e06fc0d68f2301a6031c1e88ee91cb238dc7a983cb130538de25a848b1c6e3cda72cc4fb29860e2c4bc4e379ea635440d681b52ace364c0c581771271380e6808d5101ba3b1c51781bf035a13fc79180d3018e262a517cf5d1c06364c21f8a2f1ea5380e7ae95671e6e1094a7c8f52941313f427d84ff131a0fe44c740dd9eba282406e8a298072354206ecf5d0abe0d3c3cd8807145217bc06e8619051a3a6a497ce3729a2354206ecf5d145217bc06e855f069e1e6c403879f0e26184c30c8e591b2619e47a9892f04ce380c0b780809c070f246a88e031e15396627d84ff09161304785859b07863544041809e94533d742af834f0f36201c27e84fb1e6e0d1499f8e59145217c42af95a081bb3d742af834f0f36201c27e84fb01ba3cdc1a2933f1cb217c4ab38d932b4309ec30c40dd9eba157c1a7879b100e1e543e385ef0802101c06c80dd2b4a568430955a58d6a1b0c1658650ab43208c27c84fb1902567609081cf08e21b3cacdd3cd0a2103767ae855f069e1e543e385ef080e036406e800b10461004090879b100e1e7c3898cad0d6a13e427786c309f613fc6408c65039e11c432886130596131c0a3872b0df635440548098ab2701649a44a09888210a45048d92ab2313f427f8059071a0e0aac6c0c707a2263aac5c1ad036a13ec07b81770316122c2138aa096bb159c9d94a2f89fa13ec220842d1d8e3cdc515d2e70026104a514d5671b25285e27e84ff1e8e5584ac94a0589f213ec5538c85097632224f6c5fb04c5279e1e280ac9257031c49c482393ce3d1cac881bf09f213f40d684fb090e208c79b8d51140a3c2c4f68ee9071e3c8c0698d01018e24ac1fc8928940b28141e48a2a93db56444118f3713da0f4479149ed89f613fc50983f9141d249e06383d1124d208e6a884fb2712152427f84fd082600841e18f0b0676150c00d93491dd2559c6c985f91eba105472c827b03da035429d84f91456208c33c84e902de279c7a380350112040c39087250dd61e6c02783511a0252a476349e7942e562c41184f909f628ac33c84e9035a06d40c486c308d61ad432b959113da285c41189e71d3527b627c84fb145211b450c49e785320b2c30486bd09f206d41fc8a1b13b62d7417f89ed13ce0b7c96982f2942f11aca614a09aace3cda502c8230cf228ac497c4f909f61392056c4fb09fe0ef41dd80110a721e82055c0ab015a1baa411ca2b142e28141e5892f1d8e3544271869b0072559c0408f5d1e6e099c2af85ef0852208c30d4a0589f6282450b95912ace28141fc8f36942f364c50b8e9b1b2606b40da8d51031205d44d74a1794560f2c7638d51125e138cac68e9b02ea26c2497ca2b07923c2c7919591037e13e40d684ff142e28bc1e883ed1dd224bc50080d3071e4cd47a34a2b94563d4c27d959b1ea613e427d959d1451567ea028684ab3712e4acf4a2b9ea613e427d95a11456566c51755a389fa13eca4255a1835a06d40c795a32b420202ad1ce9b1ea606b40da8d93031a05e42dd89aeab431af435a86270d3926ce4d995a11452131c51555a189761304517559f89862862acec4bd1435)))) (q (q (ReplayFast.packedGroup 6 0xd343cb86f1024a1622035c0dd07a601ac6c68d771b2e156404c8d6d007210ec1a787970de24dd4092c4fd09fe15cc2b88d5d272a35c204cc0dd0d6a1b0c32780991b02122c0df81ad09f635f409c83d51ae2564465e80d302490f5627d84ff07a2306a09ccd7d037e06b427d84ff07160e446b88cbd01a6563204cc33f01120cec27e84fb267e35849c4841303da150c29d80d5003652a49a48cbd1ae235f401683d1009e1bbc3d1956a80d70f4c0df84f9035a13ec27f85af0132559c03594c3088e0e2c1c880d302723c5476d8cf107a2031c4c58991096e263a09cc3d30b5e026403594c3088e04e421283d4888f13e427e848687ab3c9c0df81ad07160e4477780d31a0a0d9e1e880c7141104e61e985af013201ac24594c308d603740df86b509f213f40d684ef0d8613ec27f8c8118f2319448186510596159c2438a1929520e2c0e7812101a6051c4cb872f07da02a43fb8f271dae329c675871f0a2a0d9c01680850cfa1f32092c0c712f101ae0358f0f2ace3be42128ca5037e1ad427c84fd035a13bc36184fb09fe193c779848707160e447698ce501a6031c4c589291332265c4ca83d5024219842478447027101aeab385072ace3be478785ef01ba1564212833d0cf601143ac873d0f521c142b38ef3194a06fc27c84fd035a13bc27d87b529520e2c67280d31da600b40638995009e55ac224844707aa01ac4cc8997091e123409c40998b5e0f4c06e89552ace049419b855b007202642b68ef91e1e108c2f7834f0f2a19ec39f875983ce36f233dc4fd09fe15cc2b88dfd272a3b4a2b6c03901ba156c19b956709fa13fc044867b1e7a15b421d88310f2e1bc4a9e8edb272a4b8c702467b8072108c1d487ad069d15b606e855b2ace3cf4678843b0c260d3c76d879525da0e9c1e88f14813316bc1e98955024a00e406e855b2ace13e427d84ff0a6615b477c8f3d011210ec1a7879b100e026467886131db60f3478a83d1187e310425c92ce8133559c04c80c71e29026621d80390ab60d3c3cf8713013205ec74643ff87fe0d9c375461389fa13fcaca456d87a616bc4aa8125084600e406e855b069e1e5c378852b26e904960928ea8880f13f427f85730ae237d49ca8ea4824b3b34ab38eb7084a17bc06e8559193e11ac2778db103ce0494295899f1016207a092c425091617bc2ac833b07521ecc3ac88070dea1cf43098401080e15b42b785710cf619f40928802933f184c3408e7c92ab0f4ca61493daace3ada497c4fd09fe38249ca8ede91db010441ac05700f91eee27e84ff1c2e4e5477747b781ce098a381c2791c7916be1e985af006e37522d7cf572ace3cc42f780dd0ab23c1404487030b5e2d74760842909fa13ec27f8c47189230ec1a783ff073e1eec3ca47039eae559c7988f05037e06b427f87b71d8201142b387b51e3a1c0c7a194a90716034c6564703883e1c0a3dbc347079916be0f38dd487f738349ca8ee287a7037455083d30f6e16bc76083cd07f51eee976833b0f760e9a1fdc03901ba156ca598f3101120cec27e84fb09fe0fec6238c49187623b41a783fd07fe0e7c3ca87bb8dd61cfc02483670f750fee01c80dd0ab652cc798841d07f51246976950a87f752cc7988609125e12441fd8dd4892313e427e81ad036a12441fc8c5318ae1b3c34188350ff63d940c78a8c87f713f427d8c5118ba0fec0d681b509f6063c74b8a8f06020c24aa98b87052e3952497d4b31e6213e40d681b509f613fc0c785b1127a0fe462c8c3f151e24bc62d493d89f213f427f8a8d18a630f462a892f839217141f586d326a6143a2d7c7b701120f34497855b007216bc1a6879f0e26027c49dc4f909f612fc2628c58925f52cc35e84f9035a06d427d8eb709163f4462c84c5031e2a3a3dbd4b31df23c147548423079a16be27c81ad036a13ec6248c4b0976063c54543d3a96613e427e84ff07a6141c2d78f431e623c7438187b7125e5644771844507a231b2497cf1d037e13e427e81ad09f6034c67d80c713420fe44cf47b79e3a3d0c0df84fd035a11cc23687b71dc656440698cfb018e25523dbc4fd09fe0f4450847039e3a022419d84fd09fe1c0c3db892f1dc51ede78e81bf09fa06b427d84ff272a564470680d319f607a4026958f005a031c03689970dfe0ffc37547039e3a06fc27c84fd035a31ec2228ee32b22034c5148cfa8b5f52cc0df84f9035a13fc2d78f2d1e2a140c3818c6707a23b6cac880d3145233c2381cf15011206fc27e81ad09fe1edc1e88edb272a564470280d319e2013401680c700da24ec38184bf0e1a02623dbc4f9035a06d427d84ff18de12fc0c78a9a8b5f4f3c27c84fb09fe122c284841b1e321edc0638cf52b223b7c1e88c6f09860fc463985af18e11ede78c8089037e13e40d684fb09fe24ec06995911dbe373c1e8803718de0e9426287b70e26026249dc4f909f624f426289a08a13122c27d8b368a0f06fc27c84fd035a3be477f8f051de6106c2818c7b088a3b4cac880d3145233921e9c569008a1ed4a5981bf09f213f40d684ef09fe52b41c580d3190a329477c8f051de63394769893b018e123c2468d011332262c4ca85070a120f4c1ea844708924c22680c4f909fa0fe425b899e990b06fc0d694ad01a615a402287b5071652cc27f8c851e623c74656ccfb195a3b8a642c1bf035a) (ReplayFast.packedGroup 6 0x123c4bcc27d1d0104960528285091d041e4bc856b170e15c42b98c5b014a15c41468e80814b15c42b9856b020e24bc0928407170e37e45148a17014a2842514c391008620d2052c5710ae628a43dd856b020e24bc0928407170e37e405285250a5a13f427d802f091e4c2c3a187490eca201c60d8c7105b231542094c71885a18625c3c4fd09fe0e2c1c04a298ae215cc083892f0c960292092c5710ae628a45c38441085604943dd4c5b8c961eea62ac01b0429306e15282b71c8e035c1244b9189fa13fc6519395193928a62b88573020e24bc0528955091e559c325803f05b21eec21485250a5a52ea083c6c308d61ad4083864e931f37e402b9568820f15c42b98107024b52cc16c4107931e13e427e8125020e2e6c2388b96820f2e444c78c1b091e15cc2b88a170ad2263c23585250ad600c4985874b0e4e1c140378a290012041c4aa80452a69306e05285710ae614b42b595911bf24e2c02b9569054a391c24780df04921dac3938a11020f00ec08341259722263c05285710ae6149414c848f024a00ec06c94c5007604f450b95911d024bf44924b91880e263c5c3c5251bd2123a4c7c5710ae6263c5c387ba931f15c42b9841f0872263c16c4b878ae215cca5982d9084228460358924931f559c4aa42a99c8e4e546f340a5814a1b0c35a8656814b15cc2b889910a4a13e427e80a52b460aa450b898f02760b642438a11080e0e2c76b838b0ae615c450b802f0a4a123c9858d2f0e96031c3828070942303642158ec285b313f427f8e05272a3b6a154c0a52b4615c43098edb1422049416c82a90a4a2a8420393fd05521494985848e95431ad436194ad0ca10b662b88573085610b420394ad0f750aa601d848e814b15cc2b889910ad606ec36182c5142204941548df9014a00bc9c58cde814b029424742a98ae614942b584fd09f613fc9ca83812692184c6f38cc70716006c06b813b080e4e7c21584131c09029650881250ae615c44c885250ad613f427f930b0e961c1405293950c26331c09d8a28814b15cc2b889910a4a4c2c3a286f10e921ddc3a587050e4e1d0c3b28a11024a06ec36182c50a5a13bc6518e4701ae092c12482a91542285c09d810302aa163416c807128561b5417c81c7014a553c1954aa18ae615c46fc856b271528a69a4804900dd285e27e84ff19be4e546634a1181ee263e247898f0131282674084fd09fe267e9ca8dee932313f427f8e67272a37aa4bcc06b01ba15cc2b8892589fa13fca04448f89fa13fc247450980d63444284895500d624946a5450980d625e44c789552ace01ac02293cf078e34d469f89910a11265638387aa9323099c3258d21022e09ac0738d1c931f2554ab3856500d626444928d2b1a7e352c02293cf078e34e43da8d35091626541e8898f1a5d265627c84fb09fe2e44637862718ca130c6394991930a03724c7c38b0a13351420d8508930b1574a744979901a34aa4aac06b1a151be601f86f8926f0e2c3da49298dda4c6a492c80d29f234aa481c2d3028e1eb639883288cc31eb455b406b81ba13ec27f806b02220d8c9f5859b078e0f0c0418661120638cc71185071c3a1e7c38988309207240c27d84ff0b360f0c00c801127d60f1c06e8db10a0e1e7c389950d018a01dc6614903a7d60f1c1b180dd037e13e40d681b509fe019c06989030e261e7c2838ec11d62031c73e818f02f624fc49b85b307d62502481c4fb09fe166c1e1808306c654340638f1d1d0e20c60bd809e903f13042638c8090070bd42e447cd8f3e1c4ca8647ad992e12ec64c4111806e03742ae81110f3e0d343d6411189f601ac27f859b07860084041801106c600dc06e87130e9a027c0fd826702de044450b8d8c8f5b13ec03584ff0b360f0c010808300224fac1e3836301ba35b476087ad0e221d2c0fd8267022d1eb601b809f02f639f23acc28b03f51c7e1e8836c8e070d3c377d455013d19f63b282468cf701049c681168adb15cc02682028a0f156c1a640998d6a1b0c328406b80d60264a7c80dd0ada1984283855b1b61198601c8db08a0f01ac04c856d0cc21e7c06e87130cf653e4ab385068cf713e427d869b09d205bc04f94d1011238a2330c56d29f20d346d8456d8ada53e4ab380dd09f213ec2ae80370cc21a6c274816f0cf61e7c1a68ea91c8639f40448271013e1d1c0fd467b806e1574a834661806e03742ae94f90cc21be47664661806e03742ae856d0cc20d343cf874d03f60a2c381466181ba15740f3856d29f23aa475b84071c860cec2f9827903f61d0c39f85af8b2a388a2b6d4f901ba568c224850703ce157401b856d0e861d2c3ce834d1d523b3475b84071c460cec2f785950e7d15b601b95828a0f13f427f8db11bc237246de8d9f066e156c01c85ef08520d3c0f585950f2a1cfc247c5730ae212366cd93951b6d11262fd82972a910f562fd954887a7075436b832d264a4e4a09cd4550699026603580dd1aee022404c81391ada156c01c834d0f2a4bb46be83d1074e16546af435f89f206b40da84fb295504e66be83d1079635f427c84fd09fe30f46208c09027232f41c88d8708da30ea09cc1bf035a13fc03380c701a6260204cc06b037e13e40d68d71013235b4ac88cbd0ace0f2c09c838b1b0e35f406980c7124a26142388986827313f427f835f0705026606e80390ab6)) (q (ReplayFast.packedGroup 6 0xd6613b82731b550ad66348c8707da266a04cc5530222029404c8df50a62156c1a795170f2d06ee24583590751026604c8e05022203dc15a8e09014a13ec27f81bb295a38041d18dfd07a23194245835f1c190e8e7008cc701ee06fc0d681b513ce38340c58d1501a605dc49541bb8132381408882b51c12029419c804b09fe385c2ac85ef1c02380c6fe83d111fe305c1c88cc7037655ac2c78dec837700bc052804f013238142f785590a6a044419c804b09f613fc47f956b18ca1eac3d1800d0e82020c1d183c31bf9026608882b5014a06ec27e86c309f613fc1a283f7267e0b2470094b32712104c04c854900420b2c1e18dfd07a2318c5d9862d024e1dcc22642b5889e14bc6fa85530222123415a8cc68a5f14bc2a9c06b1a2914be298855b089e029427e8111069e1e6c403852f1c0a1114611452f89fa13ec297453589fa13ec06c80d71c0a52146f34531807e366a297c345267e52cc6f38e0b1c2d113e22780a506ca11ac1c9444f9a2a14bc6fe80a500d60444298844f1c1914c603580f706bf0f2c1af452f814a11ac1b2852f13ce0e4a297cd1500d6044407b8e0d09f206b40da8d15031605dc700848f8a062a8a246c04308d61ad4361940d0c9d113e27c84ff1c020f442818c66888f035c2f892f11c150e860f387fd269a205a1b7c2891d250446088836f074252cc22382890506113c75b8e650842192c75e444fa96610ac746444786de00ec2ae930b0e8a1bc42ae804b0b110e861b7803b0aba079c08880a50672012c27e84fb09fe111c6fa8ecd051e10b475b8345267e104c9c48e4301aa00842a185ed0a920f0c75483a119b24e2c15282490ed216bc29a444786de00ec2ae811101ee13f427d84412736385c1a2933f08264e2472d80d50036150c2f68277088e09241528214874315740f38339009e4c2c3a186ed0dd61cfc1d0956a888f381c3b5436f82220dbc6d884411bc10dbe1b794b31b910dbe088842b1b610b661cb84868223159c08894a900864b9c2234111814a13f427d811114560b621b3c01325cd0b6616c8cf1085a04d468242d981ee4ae44f381bf035a0b646888dbd1b92034c1b38dc285b315749c0855d009603fca674111888e113c2468111084e37246788f150062013c16c806f0276192c73542d98dfe1bb4ab583d11c063be2088c447091a012c27c84fb1baa3cc467d8f1d0aba013c16c86ff0e0e1bb4407956b06de161c1fc83eb0222316216cc64b05b112362468f57085a3cc2246c43f084e3cf2227c33f09fa13ec27f933f2966104c9c480210a920f0c246843f1bc2341472d8f0f1e4e1574018827707a2113c985448d9baa3d5c67d8f1d1e0a39541e89505089f55ac225c7a90e95111e22394b308963d5c21c8f42889710fc2198f4c888f111c21984271e59111e79884211e850b667388cfb005e5442088c1bf035a33ec79883c71a963c1478e80d306cd02960528110856b04f44fc426b80964dd2088c4fd09fe1232052c0a5142102ae1c58446814b13f427f8111125e029405582d9085a10ac21387bb04d64e546fa838b0ad254ac1c1426b9d4a3b8c09ac3cb1bb502ae27e84fb2966104c9c487bb0026006c2a1843f08824d2477192e71d4902962478111125e029450b80310aba14bc98587430e921d943e388071a2653142988991026a09ac05582b505b228bc225955529661eea225c77308950ad62f98249080a0ad4316844e84d70adc2a9826a891f036406b848f05b2181405545319bf20d040528a17006215749858749100e344c4c8826b8c961eec13586188a5f0444497828f05061eec3258990880f00c4ac14111814a285c09e84f909fa041e4e689c908da271a052c4071d02101c4928db7080e041c05285430aba0444247803b25fa52cc16c842b08423a94497864b1541123e27e84fb01aa036420c82d8880f13f427f93951b36041ca59840712aa0b6406c84ff09fa4e54ac88df50c2624bc21b855b007a249497e8dee880f041c154c0f70a11041e05285450d6a1b0c3dd826b020e184c327426b89fa13ec2f785f105b24cfc0554107942237e43dd8db7051e15641358ea5145224bc6f288250e9a041a135c03b03ce1104aa5410783ce1ff450840a5ab2636dc05280ab020e2644ac98979014a02ac0839593130a3a9435a86c31542195a092c0d9084254c2052d5931bf2015c0dd86c3048202941628214814b564c6fc938b27e636dc508803b04ee15741118df9124a3894043930b0e864ba43b2821f0a66306a025c56b0ae615c4052804b142e564c2478125015609c474041258ad615cc2b8804b142e564c62d8107ab26263a025c5730ae2012c05580a5091e09dc508404b809611ac35a86c30cae012c23586b50d86193c08380a50bf60494144848e824b15cc2b880a504ce15ac27e84ff133e37e415b8261003655a2083c5710ae62842025c0a50ae215cc02587bb091e0a2c50440ab89fa13fc154404b8ae215cc497864b0ae215cc05281bb09fa1b0c27f8991024a1eec0258955091e09ac62a9395058e4b4c6f3404b8ae215cc4c8813b0ae215cc09287bb125e041c203803317221494297853109f213ec27f94b305b210ac06c834f1436283c50c87950f3e1e5c05587290e0e1bc4082806f0b1a055c25d804b0da62102083c5710ae615ac5c3810718b7264462ac0a50ae2) (q (ReplayFast.packedGroup 6 0x379a6fcc6cf098614426fac24d054137be1fc844c9bdb12143274deb898e0c1c3c94de98256105a6f3c11f26a1379625884ab02ca4e0a286c6d30a19367e2b894ee98fb11c463e4d9b81c604ca6c9c3710bb91eb60e680fb06061eb40a44d8781de07026c0c16b02c6105a6bec031080e013c98b4d7782620b1a6b8c4810cad359e73b87429ac310a48d34d5f834e119a6aec1c71aa30c1c41447e58fca1e220cbc0f1082d065601b81812a19060e01b809d03031d1c0fb414d830206540c14149829a065c0a44ba7833605fa5cac4b309d125a65ca896907da2e9a69fc95912a234e61f589569a6b273c58682d115dd34be95d82c89a4301542344d1d959a270407d8a3a9a2b273c59d84731695344e031932a80e34cf40384d0180be3402685c04d19bd34160308459070d123e07d848e8f53004400c807c8ea3015c02a82c884071d4410147538ea61ea498d4d01857a0852672c1d519c933c69e6851499d7039c1304793a7264c943c94ce58dae50643c940a1a6fe01b204ec0a10006027266fc03300da4cf44104cc783ae062265bc059070932b62f995528ebb09cc3ae4a098c6e282237fce0f0dfd329e0438830994b00e41a64ca3806e4bf264fc4b927e13276141942a8e731b5439c4c8589925192508c43514211ba607786e88b0f07242c34c71806e07da1d1c03b0745111e13d84468cb30c7432c4c69806a4c1262dc039069d315625d948a90f7158c43d4c1b807e3d9a206c63708190ba618082e89767076c9e943b389b20eca5c8c1c727d92e1e0ed943a95430724a084a2f89ae4f9a515c4d92805205e0f588168f271b5c3c948d189f64b7243dc03f069921ae4358a2b11a20be443d4a2b85f60c1c434486b9196237c180886a9453156c4104a1796420fb45934a118abe0d3a507c497078128262a8854f25c200a41bc8466933f12dca29499b83ae51424c8c3b101760f8a4c7c0410ad20e343da497980b20e3c9be492b8ab6555a492c63f28d523fe263934e90b30584257483b8cda20ea42bc061070520ee0b0840b09b212ba3fec4d9082d1eee02e81c08ee730dc3b5cc2b08e628023b4c76920d609c48244769851209cc87040b383ae02cc0e047418e8209dc14791d48e83419c856472996ae39cc71a8e5705ce0a9ca6b46ffaabe349a374c1b503661866a0f82628c2713fc05b81c08b5f07340a34587897614422a9c85710b21552298c473098a42da247c3f9097e42c2246c5d30aa911ee26883ad28c614840d281a909620ffe35d875487af1b5c41d43a981520fbc2e283d686df0784374851e8553023c24f83c0826b1b64327410b83ae4d0a082c1d9265103e62108439086e123476640ad839205fa052c7ff0f0a4c8a04cc0a5067206b40da84fb09fe02b404c94b301f23514796806b006a03dc09a818b1e8605dc082810b05523bfc1de8e31010607ac04f8a8f15120ffc38442a989162a3a082c06b1e86562c1e38efe81f30264a5980f9020a04d479841058552029404c80f9088a04141e58955022203e427e81ad036a352c0c58a9f02ea3a5a082cddb09fa13fc61e8f1d07a24fac78240f9814a03e4082410b89fa2a3207cc41b088a12d427c84fd035a06d407c8a9f031603dc0358c7b0a0634e207cc41b088a13e427e80f9097631ea082c4b5296613e40d681b51a7e01ac0bb80f70222062c2478f1481f313f427d8445083631e204cc5090752156c04c8111007a0d3c3cf87290e9a14c41b7810b2b4611ec06c81051b9203e40fc4535852a098223dd5a30222156c01e834f0f361f74052939f0a6a0a2423d8e8c8a6b11ec6e4410b86de14c41d481110ab600f41a7879b0fba042c9cf85530222029413b85868217035429a810a8b0f52cc23d8e4c8aa702941b783a90222156c01e834f0f2a1f1c6d180d72966154a1b7c53102220ea42ad80ad06de394406b939f04ee373a1b7c53107520444056855b2b463cb46e780d906de4e7a2a9c2771b92111472c410b81b2035c72641058216041413380d501ae14d47268dc90bf6098414182b71cd514d627e84fb0bf21062298c0990a6202b4052836509fa13ec29a85f90832004c02b95848a6b02b429a8f2d01b20ea401e81110ab602b46a28dcf25fa3a4a29ac111015a02941b2839309f213f42a945318752044405680a50ab600f41a787970de21e7c383879506ca13e427e83990a6214d42a9cc2308e2309a29ac6ed007a156c05680a519ea54cc78c4531815a02941b28399022227e21d4c3a9091b52cc75b43a9875202940568ebd088a044427e8c23014a0d941c943a980d634aa056c509015a0ea46d8855d29663adc08880d9007634ac97e8e7c815b1424056802f022252b4a59848d1e2a370c06c855d1a724bf4743448d822202940df81ad01a614c41e88e03091a34d2298c04b09f213fcab58c6713161bb406383f1101234442ae8586815b52b4056806b196d02b6a5994ad19e232dc29a8ddb015a14c229ac3cb078e32dc298ccfb2b163392297cb2d16720fac59d448d818e254a227cf8d15450ea624683a90a12156c088803d01b20d3c3cf87290e9a0e8c6d58d1104fe113a246c64b1b4e348403580350ab604441d480d925fa397a227c17502110ea62ad94b31a7e01ac01a8111069e1e7c3a6806b0ab652cc6e48f9d1d190e8e141930a86b30d646d182891c79) (ReplayFast.packedGroup 6 0x28daaccd577198e13b25f9c567079616f25ddc3412b3129c65388bbb06022fca5e7ca39161e0c045794ab785f62ada533ca67179d56a636986cf180d569e5a28b4d09822912a82c4c52a09569661b8be3060e2a0aad0c55b194938de31c8e36942300cc508559b806207e273bc6e31ced35de31f8d769a2715fc689440d825610321d9c671076550a619094289a43016469055998aee1552494c79522f624a48a247cd8f9a0d32acac0372821564e009801b00f9563e51e8af705f22c0a76dcedb2601563600a801d00f9562e91594eb220940a6896902923524fc494f558986e22492ac2c83d277210dc20e90b4943b2874643557b97ba0f4c593556b80864b9a723c0411c8d55a62b383608297052c3988326aac315dc1ed8cb6aabf015ca6155578fd61e62aaac9290f29554e2169020aa9f4ac421590beaa97461c91283a1210155160b382f4a8a34eb4942538ba7165144826538b885211048235353a7161acc9a9877ea687077c9a15353a6a64e2ca9ad40116214d4e242938a8a1b1b4c9a9850c98fb15e41084a1d98fa2874512c46d144931f62398c7ca7471b4c9d185e49037206c9f6538baa6a4e2a40cc3d7137e206458655358b760b2c11c86bb0d661b0431381350d3a11ac25a9531164d54ce2378b3eaa630f4c5815511aa222ca298bc55d009e4c5aa95c9c316060b44572551796060f5c5935511964e0fac590550b96262c6c1f58b1ca7cf206c9ea49f793ee27fa40dc81b27cd540e0459502aa0f108421992aea16310e4218841f216143461738caca197435c865842921a1045608a95809f9b10ec2118fccaa0b12dc52152ff88764bfaa74cc4d18960fac61d54d98abe450a99dd33b1649533e838907f085241da9cfc0d908564e7aa62c2a327b60a72a61c579265552ae2bc822d2655522e2b994eea8d700cc97f54658bde4bfaa29c45d09654866a29844108564862a29d1fd085a47d27bbd4531eee3dfc2148f86a8a7514c220842b1f99514e7dd842d1f7151462159138a88f17bc30d503fa22640fc216911aa877189c09a542b809a4c5e0189317261501c6410803300e13d760f88f5ca83300f422092fe9fa318147e85411810e5362a06c56303294d362148f589ddf4d347774f158976312240cc6d3039e2062777cf151ddd1b1e36486c7281303c4209540383aa07344fe485b839a216a0cbc6c90d8e065a9fed0b1085242629fac157097602b29e9cbe327a62f929f8c55d0329188e35d86c10c454fb636a832ca7d7158c37c53e78daa17929edc0e702254f4e1f58bdea79b1b4c40c453181fa14c29cdc1af01214e4e0ea86d70a2a4c949e8538b8d661b049c4c6270ca14e0631386528bc71b542f1881b27a94dfe0d381b701a54d3e1a0833f07294d3678a81cd038e26d2533d34d05f60c1c533534d97b20be455a534984ca0a8299fc16527e9364e2bb8d92a67b0fb45ef420580a208125e1c30517854c1626493daa5fb0bf417f8a78a5e3156c37c52dd851242b2967c5970b79469e83791b304ee439a835c1d50a292f0e17f8bc2a0cf16dc2aa4f5d9eba00a27e8c0f3082d3b7e35d86c11abf093476f82f29287357c97c493392860c1418389329287250c181896a9f8706942904f9da5764c02032c37500c93c2e7e18f0b24193e4608681889c3b1aec3608e1c93ef27dc4fe4f8d85ea098a70bc4c71c2d3d9e126955a9ebb1b2436380eb1b0d2f3e53a8bc106023012549cbcf15260bec5314bcf9bd60be45e74bd185f22f427a9d1d504e244ca7a3d101237e09e49244f4381d2044a530c2fb14c13cde2bb83889e5b17ec1304f27816e0f8a791c031262e07ca78ac1d50392073c4d64f0f897613146124f0b8276429a77cc57707013bce0ef851e9dd314dc7744a77980e29dc1808bc29763048408f8bb09c53390c7144a6b85ee0c0c1828a6a9ddf27c40e28a749dd314e42ee459d8b3a0efa50bca17129d3b7e0d782c49db704c471e82c89daf00840894baf823e2eba732c0fd09921b3c2398e649d273a4c39548418976055c4204ed380aa04ca763c0fb01fe2a8a761ca3301fa2b4a4fbc3eb13ed188e31186069d6f13147324eb1aac20e4a73ac6cf1ce93aa600e83849d4b102c3034e9b9f02139a749c1570df52e9e2a185490bb91cde07e81cd060e1324414878b0f1e1cbc39b8ba69d1b0b14161812d26553a1e36780fb098e3992740c6bb0d82096473882c89cfb047c7184e77890a1dfa73ac1cf08e603fc261959a8fab1f542884e71835e0bca735c24d05e5399e0f781f1058539960e285110fee1fd43978735174f2e9c0a34e5f89921e06174830102aa1e0272dc031262e101a246c5d7091939667c7813b2089394612a82f29c9b137c9e04e478d921b1c07181129c870d141a084609c7b07c41a286050aa938de12882c49c6311cc0e780fd279a3d92714d2e108cd38960b084169bd3119c6f484609c474e0c2594e1d896606bc2344e17a88e527a70ac1210d9e4d420a6c0fd02991cb639681429c2709349864e0d82620b220f0c1e1286d285e2808a169c17511c7c84127824e1132704ce0b1c12296a705c0fb01fa2e72704c0ff154937b635986c11bd9381e35986c105c21942575c11f02422baa702c2df0ca138060e781cb12ad1d063a09133208a09ec86f4995809e532c4ca806c9bfb20447c84de78da6))))) (q (q (q (ReplayFast.packedGroup 6 0x3aec21884751b8e1f6a200cebf09e613d42788d4f1d6a17bc21284010f96371e3f584cb0d0239ea6a7cebf1b5e371c7848d291a9e3c32225c44b1bbd353e29d84f709ea353c6ef8ea308a232c42084d4f9a5213cc27887a70fda13340bb8d4e9e1b3d5422883f79d46377c3d5874d07ed3c266e38ea71a520f346ec8f550f5e11443d18dd39bbe3a8a6e3cebf087e353e6b5853b29823a8c6d78ddf0f561d3469483f78eb239ea064c11b1a9e03241fb4cb1875a318a1fbc53b0aae13dc279871719621e543cf86ed25da1d346ef83f71bb20e940018d951a1e55f47764cb190f60d2421d8dd287ef13cc27883f71b6a3b8443d843b0f361fb426586811cfd0fde2ab87171e1a3d2c6a183f7196200fc6ca8d3c996357a47848dc687ef0fdc2ab87170a7632c4410879f0e9a343c7768f5b851e566a7aac4f5188d3d2e27984f11b763c0c43d843b0f361fb426586811d053c362ab871709ee13d427880391b2a0d343cf87970e9a1efc1fa80c71b9a3a4465884511e060f3421d8c469d23371c3ac8e8a9b9b37343ac8e909963114429d853709ea10449c1801b07120e1c1d6838f188e10ec67c40c99a9e046c29d8557019232c401c87171b2a0d343ca86ed25da377c6ec8dc71b6a36ec6e6849708a21042784cd550dea1e6c1a44cb18192343a38bc4f509e210d465883488193353c08d8f09096a57ec2dc8557007e0d343cf874d0d4e06640d086a109ea13c42db84072ab2032414587170e3620443c68689065631845f78c1518ae11fc9a24f098aae00fc6ca834d0f2a1e7c37692ed0e9a377c3ac8dd91d060f2427b84f309ea3a2c73f8497181e30fc1b88c509bb313dc27996109a9f046c6ec8d4e9ddb34f46848d2d2982350a6a7c55719fe3bb47a8843b0f32031c6a74eed8aae00cc6ca8f350a763b2c9b38d9108823a72765c4f709e6125c78488210f2a4bb41d280891a9d37666ec811a9d3b13dc27984f509e230946328c7919020dc423f83929bb3376443d87950dda1e7c3a684f709ea55f46c88e9d009201641b58ee69d3b155c01f8d951e6a010443d879b0fda1e5497684f309e23a747a8843b099a05bc7a14e9d8a7e14f429d84f709e6010407493670052125c04183a51e113656214834f26da355627984f50bde10023ccc4f709e20fd43cc83489a0725e46b54b25ab26044a3e2d37d1ad51e46376836a88ef13d4278813d084211dcb0087c70fad1be600887a082371be476595fd1b2a13dc27987911a063d6c74e87bd0f8a1bb497687131bbe3bb46aa80c7164a046cb088f0c82370f1408d8f54964b13dc27a8b1116420dc45924e9d8f22340c27b84f107ea031c6aa4de3871a01f26efc4f709ea378a3c8cf5b09e213dc37c8ecb008657f46ca84f52b8e0e441c68f4b1dda15c41b487a70fba11d421992e71ea91be6afe8d9509ea13c437c8f4b086e1e44658c79b0fba11d237cd5fd1b2a00f4b0686f90f2a1e7c376874d1eb613dc27a8ddf1962340c1c7960a996357f46ca959b05123a7237cd6071e9632c42ab86f91bbd581eafe8d9509ee13d427884370f221e6c3cb87dd0f7e11dc1fa813d018a01fc6814cb1abfa365401e84f309e232c47aa843d06961e6c3f684cd02f23a7279dc451184532c6afe8d952c123cec27b84f12c1e1e543cb92ed0f7e0fcc2ef8cb109e613bc27a84f12c0e303c6088c0d0932134c28b8453259e1b2ab03c4f709e60f24b038f0cac2302241d2560fabfa365401e960d869a156c7ad5609807a10ac1a5936d2c0313cc27a80d9080557f67ad95fd1d96580478696090f7a13dc27984f509e2159c6aa83f50112031c1d28d030f5e53ec3d1960b9bc63bb2b04c4f709e64bb4b03c3a501123552b02c6e327c1580e027836aac0357f476580450ace57fe1e387a0abf713dc27895faabfb377cafe8d0310f61e7c3a684071eb557f60208ddf09ee13c443d87950f2e1bb43df83f5018a01dc27b84f5009201641b58eecabf721ec3cc83f4abf300c40fb874b0e0a57de026806e849317cc12455f5805a01b2a6bc74d080d144e36985128cfb0a9c0f994d70e8614cc33e4b9387e20fbc5c955f38c3e189424655f1863e18d436553f78b464fda031c0630afe0e12af7c63b08cd57b6a0f825ea9771584a5d45fd8c0217f436555eb884a444aaf4c43b2bcf10a489b47998f821e62737c5f70bea1b2a736c10d021e4ef22e5c0af0b950c9e7378e6d038105fe0bf87350f120c9aaf2c6310c5e1552833c5a720cd578e37282e1020957862e283ef0bc91c760e8871cabbf18ccaeec371258e06dc1f3471d8e3a0332aedc47f06e20e6aaecc73127d9575e33486650d72120c09a86251bd20ddc33345158da6074c1f88514abab008c1e055d38c3e04d2ae8c63308cd103e20784b28f5b0b4c3d655cf8dc6121428d55cd821e0642ae5c3811df257262bd86caab6f25ecadb55c78ace1ed2958c42308764ac2ae2c1ef0461570e5be895d07de2dcaa09d4130591570626f9492ab7f10f485c55bd80ba0e0a5dec2ff060a2ef2addc1d1065556e63a394d0ab6f2f9c17b8bcaa5f700ec98592fb020556d6ada83e0aa9f553c9424ea98a8e3aa2adac38700ba1d52ad9c1a90362331c7c8810f016134be09889252602344c697409981320372ad8c6e325f156be0f3804d1b3336640f955ad835e06dc04855ab85f6) (ReplayFast.packedGroup 6 0x46c1a88d291d4e37643d987af0dea1e8c3df8d55074a3ad466b80ed1ba50d4602e8079023615641a487950dda1f1c6ef8d5506a20fd47208d3287eb0d243cb87bf0f2a4bb427a849119823bdc1c78f3a86a334b42488ed080bb01e43e083510236156427984f1079201741fb83490f2a1e6c37687ed1bbe0fd47708d2d099a05ec73f43f5823615641a487950f8e35543cb87bf0792132c67783f51e5d132e278811b0ab20d243cd87ed09e6132c3408d230ab20d243ca87c71aaa1e640638cd307ea3a2a1fbc11b06a21f0403c805d079213dc27a8d291d7e1e9c75183f719ae0e943de87c71aaa3ad42288cb11d391e9e27984f11bbe1e9c3f6893709990fde1e48ebf09e613c41fa8eb51aaa1f2c3f584cd02ee340a1fac38f09e613d42288fbf075a31e202ec3c90fae3afc2128eb5087e35ac0748d2909ee13d427883f707ea1ef43768ddf1d461144a6084130a860eb4309898d18da077c069805d07110fde0638cd71b5e0fdc076c38f01d91f5e2ac84f709e210ec2208d491b1600e41a687950f2e1bb43df8ddf19de0fd4770804100b21c5e062954c80f31f041a8811b00f20f243ed87171d7610ec7a047178ab21c5c2188ebe80f3156427b84f1079a1f5c38b8d291d4e37643d987af0fba1e8c3df8f0d1bbe0e941fa8439083e3a8c66b80c51ad63ad402080591e8601e426c84df10391f6e3e0811b0ab21f6c75d8d4306921e7c3a68dcc8fb70d441e487c10236156438b8f0d1a523afc3ed87eb1e1224de0bd8e7a8faf3aec6a184911df91f061a880c90f820f2c1e387d71a863bf46ec87af0f461efc1d28cf329f63b723ebc0c902361f5c4ca87bd0dda4bb449b8dd91a9210fc65a4937a95213d47818ce3087e532c6ba8ed1008a24da4cac0c90fae52a408d8cef087e26543d787a3196a0e9465d80450f6a0e2c6ef8cdc996b52a427a8cb51a12532c02289371a592656a54899499df35241d28cf88faf032408d94a90fae35543e487cb0f7e1ec44cac99519830e946ec8ce28faf13d46608d3d0fae34b46ef87a50f622652660d4a909ea33046ec8ef719c60e943de86ed29961f5c7684cc1a9521ecc3d787ed0f7e0e946778cf9295213cc27884cd02de05dc65d80451e850e9627b84f107491f5e1c58f3a8f830d441e583c70192046c27b84f10f8210c46a48f031bb21ebc3d187bf1bbe0fd477080c729f633e23e0c0c909ee13c478687d70fb61bb497687c11bbe0fd44ca8dd9018e3b44a7d8ce2932b346469943bb8dc6146a1a8c351077603243acc0430f410eee1a88b5d07750fce2cc859b09550eee1a883bb07e61d649f7811b0d4e13cc0cc84f509e226546298c4718a24d143e18bed09aa134c5468c57060e502a4cac4f709e20dc462086e326d91f0e6c584391e811d6608d84f709ea13c49f7844b1896311caed8c3a889710c421f8d8487e70eec064839b06b50eee064811b27de2d74a54838b0776342465a8d2d1a1e112c7ad43bba7de0e2c06494a909ee13c41dd8cc11b6a031c6ef83f50f821e921ddcb5d019252a43d0802b27de0e2c1f9811b09ee13c414787591bbe0eec7ad80c70e961f0c1fa47598f561d343ac959b19a50fce27a8cbb1ade031c4ca43bb86b60e2c66e43a5818e0fd21a8c3bb06a200fc01c8d0e86a3046c2ac8717000636ec2cd80c909ee13c46ca834d0f2a1e7c3cb86ed0e9a1efc6ef83f30bbe16f41d28d431a7a0d4469643a5874a3734748835188a20d421d2cdb50eb239fa1a8c4f309ea13c46288c530cd2125c36e869c80071564248871709ee13cc720834d10420d441a4800308520e9469e87af1be61e8c6ef4e418f2a4bb468cc3ab1a31124601c84911bb136ee699855900720d343cf874d1b761d647414e218bd21b2a6f9ceed1a5a32d42a18d430c270e3ca7343bb8c2634a408d83bb1d46377c3d5874d1b5e39ec3f0c0370fe10eee694811b077634a466b802d018e36bc73d8e21051650421ddc38f1d7636bc73d8e210fc21d646b587430e964bb43ef83ab1e1a3a9c218841f0b363afc75a80e9092e104c1b883ba875713dc279808b0b2a0eaa40ec4f709e613d42788c8d06e231ba404c6dd0efd184e6d7861319ae101c3a186ed1bbe3a8c3a286f125d2046c2ac85890a5615cc6f98d131a5238841118087043d184e08d8daf0c263aec3f08d6b008215644768df30ae6162440486ed1bbe53f475147e18ab210e401d828f1e1a52dc3f046138236184c75a881d1ad655f43a186ed1bbe03b4751481d81d203b4a278ea304ce377c3d5874d103a00dc694481d8ab24c2a309c11b0ab213cc27a85ef0c2635ac4bc8ea31bbe1eac3d3874d0dea102400280d501be513c7728e410526398a309c5ef0ab210b41478d550f8e2072076c0591942539c22885431f7e10449c18165002603b403c848703be184aa21c6e126db18cc3274edd9bbe3b726f1c0591bc53d2e00d81129e1313cc2788f089e1b13d427884749e1310c426640c98ace03226e3c4f309e2136426f8c3088030a4c04040c98802032408d8d291cf636bc7628ca10a7614dc27b84f309de13c43ac87430e961bb497687c30fbe377c6ec83f51d463a9c06383c91b8e335c75d838f181230446078d0507ba1464a214dc789ea13c423a8439083e35acaae8eb49a9f004403b440181923b14064811b1d7e13cc27a84f10802)) (q (ReplayFast.packedGroup 6 0x11422587c3092e1f6c21c842d1e551f6e6c2841f1afd0dae19f86f5025603b400080c909ea13c42a1854706e6175c3c0836b07c11bd627b84f10006000437a8c6702363d1421884391ea253e46c847af883e3cd23cdc16500511bd600086f5073a04aa37ac11b0192000c00080ed0dea13dc2788c6707ef0fdc7a246f589ee13c40218f4518ce1e842188439083e3d446c88f3508b713647a1412b89e213dc60e80ed0002000c06486ab09de0664278812b068a1bd420588e9091a1e0422d837d0f8215541db8755036206f425886cb0dc230d46088dc7145e1b945f195a50bc51e0624683e107ce0edc0db95ef0aa91bd627a84f1185d0dae1d68c52825713d4278812b0006032408d836b18f50ffe0d781b707fe12ca095c0ed0002118c09586c106ff1aec1ed949b08c904ae0768781036e1d541dc812b0002118c1bf83410006032408d8f3506d6355437a879b0f5e000c08d84f11d8a23a42af834f005600a23d7c3ad06b51e06000817e88c7118c23081b70d820f9a076c78101da000427984f109ea32343198461103a30c23c0c00109e613d43d787db0f02323a3edc6330fb50ca6a0383288fb700040768465034e56c23e5d5d50aa91ebe00080ed0dba146c97c84dd034e1ebc0bfc63308c903b600084f309ea03b40bf87cb191e1b7428d87d789ba31423e5c00101da05fc3c0c6e308af4d1427a84f317fe4d04554830708ae1cd43c48b9088af13cc27a8a21033a06649828c7882ff00040768457268a13dc279819d03321e041b8845b17e231943e58c732b621b8ca4a81db0a36284c1658a99096a03f4183817e8f9713cc27b8457000203b43c083710dba146c3dec4dd187d1e06ad881a72ba1183627b84f3187d1746371877e88af000422b84f309ea4db461644578dc603b21fbc4351d890e96359864e81db13c42798b44800313cc27a84f101da00041fb8c8c86d73cd4214842d06d500060008003023624dc1d284570f7a0f841f186bb036212ca22bc937000218341f08001126e18344ca834501da0324278845709ae174420588f7091918361d287eb0006046c1c5838f1d8a33fc2af843b1d963d422e8c4f509e21f2c4ca4457874a24dc3f580ed0002000c08d84f509e2120c64986110c1a2e8422b838b1d8a1f6c21d8f5088af17449778f271c0e08fa1d2c93701da000406484f509e2115c3eb8345179a0e9464989190fd90e9649b800101da115c3eb8bcd068a032427883a5132a135c3c088e90fd90e9607687d70fd6000c064811b09ea13c42288c5309ae0e925e6c4f509e21d541f081b108a2324c5178c528faf24dc00080ed08ae26342788c3709ae30423e5c4d718a5115e076848700022f3406480ed126e13c43e5834108ae23a43eb4457800224dc5e687cb08ae0d0447887eb01da03240cc84f10d7655cc4748a83178e123430389fd048203f472f4bcd81920004076893709e20d14243845108160f84474848c932b0f841f186bb28b9263625584ad0d76517a49bc4f709e203b427a8c6d09063072478c16b27f11fae064800101da1fac47884f1184d23c627b84f309e2319c4848c8112160dc43eb8e1d0fdb102c24647eb81da13d42788c7a81db13dc27a848101da1fac631847b188d1fae24280030192046c3f5851907491fae3718521090a03b426884810fbb13d460640ed890203b23edc00302360e3c3de8ec51d9633fa3ebc3e10eaa11441be81b10f8212ca3e5ce1d07c11f0633686710aa91ece2e8875480031f0424087b30002000c08d84f11ea21f2c762843b18951f2e00080031ea21ecc064811b09e2312c3d0843f008a36423e2c561084a1a0414594468f831ecc27a84f118a61ecc7aa84850002000c06483a502351ece27a84f109ee1ecc1d687c118da121460c47c18f660eb400080030192046c240848309ee13c41d28c668f7f02dc1f347b3800203b400180c9023613cc2788483090232041d2cf51087610fc1b5cec51b220d4602287b481db13cc27884f506d5000627984f509e203b4000835106d732342428c2c86a313dc27a84f109a20eb4636400186a2046c06480030f66125c3de84f709ea3b9c79a83a507223b142af84291b2a3554000836a874b3cd43de8ee709ee13d41cb8cff074a013c6aa836ba9ea0daa3dec38b071e33fc7628f350066157c6ca47b381da1ebe27984f518a10d4607684f309ea1e041a88c508f0313d424fc4f118a50d4624e849706a203b425a80c90236145c26984d5068613dc27784f5187a23c46238c57151a0edc3088b852bca281c07e849f091a0f9c0de86ca893f066427a8607048209543c08bcc86a303b427984f509e2314c628849f093a125c07680030192046c27785190a2e0d6c3d783dd07b61ecc68294dd038232841a8803319351ece277857b195e1b2a3d7c4ef195e572a3d3c4f309e230c23ccc6c107b611a2076c0ed099713cc278848107ef120c61840ed890203b21a8c55f1b2a32a2076c11b00060d4424b80ed08523cd2076c3c901d90d461e4835087eb004476b435182360324001849706a23b141d2d3b31e6a10b46c84351890203b62788c4a80f3114424b8a0f0a92104202ec2351a25000e03c87c1023601741a880ed0236000c6dd811a81db34a47538dd90f5e1e8c3df83a519ae377c751838f00b203b475a842d0f890d463e0805d00f2) (q (ReplayFast.packedGroup 6 0x91c005812301ae036c158821d044a2bcc3d389bd039a51d23d3c31b063a2bcc6938dad19422d5c18887a715fa08f44a480c71d591e9e36a880503460734afc46f58dea36b474486f516ae0c7ca588e61054e2b1a37acdad063a0c7c71f8eeb29c6383ca36825f1d6600dc6b485ed085a1bd23d1c31d146d1e6e01a8175013d1e0618e831f05260972386c5f11d911bce0e681d112591a9e5458c4f098e312a088c1111ba90feea2a834a869f00646a74111869e3b040888e031e090ce61f88b2e822304442ae80dc8223352c04483fb19f60d3c76095911dc60ce401b81e703ee1d2c03586a70dee0144379811101b91bce3538ca31d2d0d3e6a580370ac607dc3a5879d069e1bcc7ab94b31e6210ac03546f3888210a43c08d8c87f7352c1fd8f570ac238cc3cd81948d7b515c41043fb8d7a13f427f804d009e0fea35ecd4b0d7a06d4719808729663cc419e86f30d4e037c6c688031ca91bce01b81e70de61c3404d879b818e3c723c0d5671e611a9e06c80d70d4d1bd614794ba8d4f3954ad18f308d431b3c70546638cc641b421490688cc7110421591d68c6f159ca704203810e18dc29385250406087a31bc1f70bb21d0c29592e9043d18362ae8407283654f22eccd6703ed145626381c9268d135e28a932527d90ede25b899f286a198a1bfce93028d000e19085d90d95000600083b7000613dc27a848509023062000c3b7268a000c00086090d4e13dc279819d03321a8426b8bf10c6e1bd46398c650c1a137c54c837f14251836001860c8deb0edc00184f709e61ef231bc3bb076d17d626a949289af0edc26b86dd09a6146a26bc6a10332067427b86a70002000c1db95b1268a1824371851b09a2135c5f48c4514060dfc61d44d7876e076c00184f71511132e0b4879a893f555c26643b7800613dc2788b2e8007135c001849f0256132c2788c1109ae000c24f812b099617d4357800109e2518c51586970dca309c61b84f10996135c001849f02562a0c4fe84d70006127c09584cb00021824353819d03321a8427895a5076d127e26585f500061abc00086090d4e06740cc86a109ea13c424f946314561a5c5558c9318f61b94600837f1445127e27a84cb093d17d600186e3000617d4359800109e613c432395df186117d627984f509e21b8c64644ef83be147226bc0030c8e0002265c6e3000503261c5836a800713c400180c9167112562b285bc88cf0b7c08240c98192120497c81a703524f6400184f3184a11ec60540c9800613cc27a8c790006032222dc2db26b1115e2fb85f910b10da60b5811b8cea0bca001c11b000613d42788b3e8237000c27984f506d212149a2851b2682046c22b87d7191d046e00184f508f6134c08d8a0700060004353819d03321a8427a8a8d0c120edc18383011f022efa1b4c00308b60da2231c1ab0a41116e23d87dc86ff0c1c1db4369800613cc27a8c2c8007000c0d481b706d20dfc27984f11862112e3198483258d0fde1c9875907350da600181a906d20dfe24092f886d30da4001837f0c6606f40db84ef0d960fdc1b884f118210fde23484a307c10dfe1b483ad07c20df41b88341000611ec0de84ef000239bc27886330d9619c42b288e90aa90da600181b70362000430486a7033a066435084f10d821aec2eb85d307be119c23483450bf2120c2408c1111d227f45158a2f0aaa2a0c61b8629076e0c245bd40038006120c1bf836909e20fdc225875487ef0da435d800306fe116c22883db11e22634ab9834100021824353819d03321a84278846309ae30dc4fe8a8307ee2f1a231c8f72be613b222dc4f107c6112e1d68c10876f13241db43f789920c041dbc49526090dfe240800286d715a41ad43698996000a076c5d706fa0f9a001c00109e613c400180ed0d820da42fc846308ca0dc40d392f918610da63608e431bd20dc4000836b0aca1232076c003000213bc3aa83e706d20dc41be80ec86d713cc47340ed868600043d3851b0aca166c1e487ca800703b41b5800286d339bc2fc837e80070f9c1be83710eaa0edc1d68343000213bc278836911c21554001837f8bea06e42324369868617e424b85550a3623da076c36b00020da42fc86c11c86174c2eb80ed0aa90dae2b2800086d31b041bf846281db1aec27880ed035e069c97c88f7075a514c1f140ed8d8213c496388e108f623a2001c7c10d961d5431b83b70aa90006000800326da03b2095c6b30d625772001c6e3000503b600186e3000603b4000851b09a213d46238003000203b428d84d126824d14095819d033213d45f68a8d140e0c1c5c89433260904ae001800101da146c26984d1023713d462b40c988f63d52001c0010006046c1b483f70dea04ac27a84f10896032437a800109ea13c43d140c98dea03b400080c909ea13c41a2845b0dea04ac27a84f108950da637a812b01da000406484f509e20dac1b4844b067e13d4278845b98f6102c484878086d3000437a812b00060dac08d836908b51e8e2318c7a88b713d4278839b08970dc463d436989ee13d41c6947b1dce3cd46aa87c90f460da498d856b27e638421b5c7af0236032400080ed0dea0dac095800308963d1421c8d908897112c19f84f509e2011407487a108b626541b88375121e00a43e0946688b7011422d47af8236000c3d7800100063d12225c3ad0f42) (ReplayFast.packedGroup 6 0xa348724bffaa0a569a5f8c6cb09461d725f6c6990d261b2a5f4c3c90ea92f6e0b38090979b0beca4f4bbf8af618cca6e4b45893219da59fc2d3059e2b82598c4c71aa20c1c6fe8788965f0d041bb952102fd165e2cb85990d952b1e2618b2a926337ac4984abd8ac6528a55bc3770c7e3b6a554c565151317e43154a778b7216a42aa4a69954a2fec6438deb1915297e95090a7251e44b41d091a8949b1b6432b4a2fa5de05ca511ca77144629a41838bda94470be455b4a2196620fb45a54a13856603cc9804a07a22a44d4215904893c711cc648499f8bf2105a4c6c6c10d66195a312c61f0c4a15523d3c6e50f4d25264f982ff13c524dea258937210210d48484937886e10e4918492da13a10c484c421d843a40b42149030923315ec3198388921318d41644831807220962ad85732a311fc61e494e08f8b00e4043809b0e121c4c974879f043e149e293834c8f5f1a6c24a47a39cee01da3b8c6e309021dfa159c63f1c19090e17f824326421dc4159417382e64e523c6c59f093a0f023aec5fd082d1c962fc867d892e105a30dc27905160a3c831436786ce09dc14491c486cf4244138906c864f496c220922c86234fb43c688150daa5782158c4c507ad0abe29c85490c55036e168942e81ab3a3c0d581b301b6360c0c480d502ea350206ac0d51466036c6c182891b9503a65268a6b25fa297a06dcdcb01b6001415780db000a03a49e78569063a035418f946d1c9e09c435f81ab036612d4158862b0bf23ca425783c71a82063c77d817b0916295a158c0db000a03a42dd93ce81d3035406d8005008a06ac0d983111e5203a408c82b1031d0c467a4831d01aa0c7ca368e4f04e2036c0028327055f53e479f40d584ce035472794e51e520abc79f8e8f0622360c14b8dcb1e920c9e3e2856129ee2092188cdcb01aa393ca728f29055e3cfc2138e8f02f20364133803b02121c943a4949c855f3a3c1578f4901aa393ca728f2901b600146a094f91b0600d463487250e921fc46e542af81aa393c06d8005063a0c7c2fd836704c903566e58e8f048238bc15782b11b060a8401d8d41010e0354293875c8563036ca7c8004855f0ac415780371a810ac679f81ab1d1e38bc17381b31b0606340bc87a2855f3cfc0d586b70a3e3a3c71782e704ce2d5c0dc86bf063a06f40d9867d064e0a647a4869d0be21fc42b086810e922f6440387830c3613141874245811220c206dc0db1b962464727803f0ac63a3c6a082451c5e0356138930b0e861d94974808705ce0884656935b0a663ca477d824b0bf2125c06a8416848b3cfc6e589191c9e09c401f856326161d2c3888ca71c5d036e6e589191c9e00fc2b18f4904f217c46a08e8f0fe21d2440380db0cf2185206dc9191c9e09e47ac8e2f0ac600fc3f8874b0f3a24b479f87490f061c443a1876525d2246472785f104f232ac5ab8311010e0b9c3d7936f26e64d6c12582af056216442c982251df6036c12283c9121255b2496c43b18b5246618e831f12323d244968267051e51b46c1492da9ca3ca448c934d1e912466a728f29068e383c2b1831d0c1217246c1951f0856328c747490f8a92105a484c42908763ca424b8f3e91ef1e3440a95e091d3090c8d944fd89fa5082473d41f04c9238629d85bc900b0fbc9f3480384564caa22fc45f07111fb6211856318b51ee606c8ca3051214a47b7473b862e047c39d43a983a202a43dc83a88fd712149a247dd8cde39423edc3711e4d1f5e026855b1c891f2e29b87c38a8618aa3dec6e50209119e37284668f5f17c417382468f4f0b7c3a3c6350cad1cfe24c84108e2f4864a67470d8bae537237fc149039a5112124c0df04911bde2ae81f48deb3ba4967467f8d82557c16343258b360f02186c6ff1a190c2e6cd81c085570f641e642278ac615748fd41398ab6536204bc0390272025a10ec41d086a40ba10dc03726161d1c04b409d82720272100d1f7242a10ac83c4173a6024b6a092c1db2b61048e4928d131aed021618f81291b0e014631a82c4801750c40c440059cf2387c37a82671b5a2d5c0f4831d063e00141738e3f29c6383c7599513006e0cf40058ec9297217242fd8e611ad209940ba80d90026006c0f995af0e861d2c66a86eb0e4e1c440288125012e3a8438b8eb8801700141738e3f1c1e36b401b831f063a538c75986f504ce15843f885ef0e961d2439388070eee31a46b482931cc2002ca5082d4801736b400282e71c7e383c18f831d29c63acc01b87f10dea099c5ab8749100e1d0c97485ef0ac20cf4a8981e92942002c39f8201043d002e190831b04362af2002c6f51b5a0c7418f80051c7e538c7078eb3006e021414994b9001635a4764874b0e4e31a2042c31f063a001471f94e31d660cf46d68e0f006e544c37a826716ae07a465083111cc207cc3a1874b0e924ba43888783043a088411382250b26048c0ff82ad05561bdc04280d504ca17ec764824502e6068c40283250cfe0c32122c30f012e0c2c33f81d12611048e18e831f15bd00160028dad001600dc693400b8dea099c6d68dc52615001637a82671b5a2d5c3a18765000a002c7304005854e19f4002824480171d0c00585270245002e3b292e90dea099c9b782211c76002c14c870d0495048e16587430eca4ba437a826719422d5c18e8311063614cc2c885930496)))) (q (q (ReplayFast.packedGroup 6 0x49e316812682fb14f416b4027867e0d049c88396802f213c0be80171cee224200bc01702fa0c5441c4017804e005c65a8341068a521c243401f8dca07749944017803e005c03e802782fa39dc01382cb046a08e49dd888d05a20c543be8889113a229c226932d076e06bc43088a32932136444a417da72205f465a43178db24e220bec891090a120c01382cb072a0d140be8317111a222444f889d114e4cb41db8861114630fc46884b5117222ca18bc3230dca245c18b450f834e4ca20bec2cb062a245c44687bd02f90c56168888482fb009c44884850906215418a83951112211c44f889d114e2214440886109ea04840538155098a03f439d86fb0ffe1cac399850f028a031c0be453d8eea1d12247c6bb0d39009e01382d1110a009c16982cb110630bc12681af05dd0c4e18981572aa1009e1658917111a1b9499481dd091e009c42380a71101123e3728317a652069c9dd844c804f0b2c48b888d118a1b94082802726b221c418b88c7023e229c1a2834311e222cc1ca836f1145113631a82c686db1b3c2884027859623144468345068623c4013833f002e044c247826726b2230c274836d01fa4264628898520950db61ca8027002e044c4628345068623c4446935909d20db4372932903ba070c48b887d10c621d443c886d108637e424187f70fe621cc3e9876107f2048422686a90c5a20b443381fd1975123e1658345068214f4a438027002e044c462888d068a0d0c478935909d2123a29ec54f0596231429e862b004e005c0898917003e0cfc2a2834504c2085c82888bb059e0a9c432866301fa419245dc54f004e0b2c462853d0c56005c089833f068a232443388bb0c220c249cc48c5911a1b94335880526510dfe279837e9187230c25b84c510e9230e43c84bf12290dfe07e837e9183130c1e948bda45a10a492648b985f64e5a45bc1a50d5e148244cc1cd27d9049e1fc8126814b0294835486f839e33c242ec3eb18e50c5618a8319116d21560e281cb1085214e09085ae9093093414d484186024ec241cc239111920160d282f48efb0d041a2889f290e22123adc42124ed154e2e288048a97106c84a43fd8be60ff21cac54b0eb6152c1ca885308de238a1cac46b0729152e2358c630a96244423588e5072b39dc1ca454b9202153c29e854b0a8a154a3adc75b121630f442a475b88da11bc42e455388e6154a1cac33f06824e441ca473d8cba1b4434342218112165411045878efa0ba22bac1b50d950db619f834506da3114213843d24e9149e14c811686db0cfc1a18345212e428c85790b70916108c1b644e38c6a0b0a25dc74f04090ff606f82e704961d6c9ad43a782be0bba1cfc1e7006e0224a0a436d86860d144828c8728d230fc255890d034a1abc28f8c68866b2d945354119874e149c19f8119245621ec3cf874d066a0db42a7853d0b7618aa1b6c027002e495cabe811721150cd619f922b068a492c19a9257085223ba19ac54f0a7a18ac1a2924b068648f434d9253190e4b2208cc3a70a4e0cd41b6839f05160a241fe82890516153c013853d002e046431590b887fb009c00b81190d3642e21cfc8c10b7621941a18345118a0c0418388bd111a23c49a284e886df1b3c420436d866a0e9c293833f06860d141b688c110ca16ec4628301060e22f444688f106de12eca75927c86db0cd41b6833f06860f321b6c86f06120c0c47e8917111a321c45c823906de23d442485b111f223ec36993550b0d0cd61d38527004e0cfc00b834306da0cd4933887b0f3e1d34aac8289022e428a1b6c027067e005c1a2927510f61e7c3a695590512045c8574335874e149c2a780270a7a005c41c83351182138c461862b022e328a19ac1e70a9e009c19a833f06820d0c1a2827d05160a2444c8cb1212e1da483c909f0ac621ec13182610f2a1e744789487056e1bb447a88f320ae0ff42ba836d073e1cf244cc54f004e14f400b84e30c56045c85c4839867e0d0c61f883909160f3447a4839996a007c19f801724fa21ec3cf874d2ab209c414491d9216e20e4a4c93908a4f226413394eb074f0d0488e8343224a44b41e88899198203147f480390112026c384871325da1e7c29383a699834e4465a4899996a4e4419f834324ce0d049308ca111320f449364203806e080a65dc24d05860b0435c8e70996b4d3c4484cb1804e005c08b4caf89725672655c6b90d5e194a654c6d9270108162ba820499470cfc1a293b924fe22d685c842b25550c5e18b8319116932861a083431e4d326e23595848197029c0e980ca9927171c9d14c6d83a60fc49d144bb98da12ec43e461b87d64e8a1b3c61b06cd32462389350909b0694994484b9096131425b8843187e213248dc1d327990cce0ec8332922f08cc44644bb923612ec48b4c8f85c24d62643c343068a4c4a639c5c5279931b663684c1098e2452636c879097221d2634cc690992131c4854c6990e2130c43c4c638c66390a62bd24f24b2108c9174c51a55a10ac85d4c47a55249f421492b2988b0cfc1a292a924fa10ac85b4c3f82c251a261ec471187a18cc4804c3d88d611c4721890087d303041f44c2f849a0142616c28b21c1123e1a2889d1106227c42788a3091e21825b2c30701d129ae0748a6b16c93076909913304fa492260ccc1905160d9a60ccc19209a09d481c4c1984e6) (ReplayFast.packedGroup 6 0x23542628f1491ab2a3c25b8a8a91a713e454884f91276312a468c4170bf2199434e48cf94c229b2287cf7b13560bec4d642f385f61e4a16dc2db05e6357c16286af0a1d16ae2f58e208b4316842d58554919b16942da8896919711c41f58906919318a43108554880b03642158404918f3e0413248c58c66194a461d41d080d22fe09089028fcb42dc95e90988f7713043f2458b823e04842c5470d80c21eea1f2d34307ca1c3479386b3071e1dfa386c0b726860f9438683e2917705ac33a8e6a9173227c0c548b5a21609ec86d48b3817e00a2458c4b916311f960ab93650fca3572457c3ef1a7122ae36086b30ca1229e13e81f48ea7079c6cc458d808a52f22c5c753040914962c685250b1500be01795408c4b15dcae44017802e1892451c01714ed228600b90668f83005c3e044cb802e132a005c0170015227e00b9430913b005cad9489b802e575a44bc0172bc9225600b8e6c9127005c9fd4891802e57ca447c01727ed223600b8f5c891b005c246488b802e266a058c0170161222600b948c910f005c9b84885802e5132441c0172751220600b934a90ff005c95b4667802e199a43ec01725e521e600b92de90eb005c9704029802e00a22aac0170aa91a2e1838d5d280a1a2a439c3c927d121c609086d7192121b63008499083116be2f885ae804b009400a811690d70eb42a6414b839a052a434c0ff207512be25782aa90cf00e41a548658c66120c36d48638bd217ac2bac1b30ae921860f881ef12111a260e486888a9f10c42a745278082149a19ac3230669135e05b8be887530fbc1d441d583aa135a3bec1630ef9217e16e8c2e8e7f1b5c835445f8af6117a379c6010e7d04e62b181388c6f0754379440f878e18da0b2c165081d216e31795d290ab1b5cad4478181ce1e02428c0011af5213e0008eae909b0004674484b80023c82423c0011e3521160008e68905f00046e04801800234da3f4c0011de11f9e0008f128f0f0004792477b80023b5239cc0011e2d146e00b82230a364ef2344c6cf1c2d1a160e293048bc70c24743456f8872541a2a8c15b1f21019605f80648a9b02dc3aa454789b6526229fc0011c550ba60008e4a83cb4f449988228803b224c2dd801c82b30bdc16688e882370004742401d82b2046c2a3851b03ca1a2444588b1110e1f9c368823d0cbe22ac2e3801d1722071c39c853f0f0e1e242f180010ef62004408856f0d0a1564174401d9162151c445801d114a212c0ea940a8a7f130442242eb8f62540a174c33b0cbe0ba417586850be21654a0b931082b3211c0ac8689003b077c00e853f0046153400a823d10be2e1c2de8e4d09be154435981912926034c03e897907221efc15546898a8e146c111823f0b66224a0acc11b0d1205643f3c8b105f6221a341c47307a505662a3886b0a3607c429f854d11be232c46d865f05fe1b3c42788bf109a08f42de88dd0b8e235c42988d902b21f9c3f487e30e5e205441785e50d060fac30488d505420a7408580f70596019c42884730291214e0b084d92931213628d8223109a08fa344c68910a5213e28d8223096a12e446c88d302c216cc42748538a8e222a344c8b10a8e211c36888530f122044344884b8a36088c42f88a51096224c0eb953a90a70cac9e8885a8d131b44423811b0d12151c28d82230cba197c467886902c223342d984d9109f526411f48479162046c4438547108e222a426c5b311a5211e42284c9113521165c8878910221b445e6411b916207c4177815f0a8e046c445830710bd046e2a381f105de057c178865b0236222c450885f038e1304a0545478472151a41cc1d92859151e11d8547114a146c42288ab1162074c2e383f11072221c423885f03b24e8c425c4b5097250b445048478cbe0c0447f483987e2146c0f883a726aa2a8442f4547a68a1214447451b90fe146c11a88448a37146c43f82331115146e28d887f10721b5c423854727a223dc44b45478a8e0bec45885bb1125211e11b88aa8a8f21fc2a388868a37146c45240a981521c7241ec5c51035186e0ea861a8a3721fc11a851a8aa3137c962451b8dc6146a2a3c1f105de0bc40d886bb2b89146e43f8893111e20f424288390aa2009400e85470a364be41cd84d1034e06a41c484172b8a1b0423248438dc61482420c1b7046120f600e801500ed154e0e88552907303042ed95c48f73197ca05472da4b6441c13c91c28d3f07143968840823705ac08d45d58baa08c2346c3410caa18d4171468b8d1a1a7c34542f38d721ac442682f28efb095c179477588a23dc2399c47110a51cae32086470d951bee61b8a83098230c2354c5730aba1622331cb9b07e2258a1d2c6c1074918b631885808bcf4ee441e8c9b116916be13c94ba8a9f10d420f92768a8b10c4217841b24f50e5625f84c9098a32521a2d013248a05dc843411b83e2046a1a1c343060a0c0c5534343973e0c1c52a433f82ea1ee218acb3914822c1c6f58b3c83bb1b542f341198e46062200bc0171121009e2348486802f0464013888d03aa07746508119004e223418a8017072a0cfc1a183d3068a12d41f583cd11d504661ca8119090a229a013c239004d14f636a86fe876f0734aec85ae83bb0c5400b839507a6135c0ee4345802e0e5405243418dc2193a052c6d701490c56457823d004e22420eec4b51095)) (q (ReplayFast.packedGroup 6 0x131c25c8aae99bb1b04359865284f70c740e0827b19b934664e08b1b147614c458a4d11912e193a10bd3c50ca218d410b4d0f8b2e19da64ac019192934262fe938291ff1b9447f4d039222083a4f7c1d703151df63be89ee99ff32d40e04cfb938628f407d8ace99f30e5c1ce84831e6d0c5e31a82dd062d33d636c86b499e7131cace4947923e0b444a34af185a22bc2678c35f042933be21e890499d3241422093a099c7166466ec66f0aa913f627e863b0aa906d60da89c717ea11c45fc4c0186ee16020dac1b508e611bc6004c03896e130c60148df91be12dc25c899c99b3005c4554cd78642189499b4cd58f823a92669c42b088240ba667c0f12705330e7ec8fdf08523f72660c437087210cc9414cbd8c4a0e1265ac63d0c721552658c7c11947132c2584ca18006005a64dc6430c92070264ac02102653246322864d0381319e6339012990f4af4929843d211531a643a885698cf491491d9087006a4902631c6e11192318644b865098bb16043334c518c6a194246bd225245a420446b9228989f1ae435786509893196498e84e48cc7198c5ce4c4584a600a261fc133037d30f68f7828f20dd30c696d839694d729ac9244c2fa46210949144bf188b20e0a5f6c04d0ae654e2143c28722151b6e36d86550aca225a5e6c89f037d2e860738028951315a4544459f8f82167a5b2c09100512a863e084aa951f1aec3038886951703ac0994a779bee07ca0c0c037030200dcabc4a6b851e421a530c28f24ad290e28382608b3f167c1e144a7894e15d2502d29523a246a492183fd251d12a625483c28e434cf44b640e981d2299c19a84c716dd06ee3e084b0806b03640bb803503761c8408449fb816200a420c89f189960ed404849ef82ce00a24f3d0a7225a09dc8e849ad96fa2dcc1f58b7a9357131c25c8a809337059c4c0c1630051258e04783c092ab47cc09f9092927b04a407a493b8162034a497cf811fa122d67db80c724910d9e1b388b52079249e23980ff05a61b5c1818eb685b7093416d491786ee0e4a48ac51b0461244602f805b037d10162f78404921b1564971490b845606fa484c021022d241e02086a8920b241448390b508764252483c423084a4272482d3fd217923fe31a8e048a2b197c180851483b307649e548fb837e227c35448f58c66120c32b470d8c7e04c46978a13005202c40b381be8097012c38648eb80965122312c04b0c4916ae02585aa8e57012c39548e7809657b22cbc04b0b2d22160258bf08ebb012c3ae488180962fb2185c04b061521f6025943c901b012c47340038096000a3cbc04b287d021602580848d97012ca044619809618622fec04b0bf91b0e0258e6e8d6b012caf846a980964bda059c04b0165196602586588a0f012ca0f40f1809603c227fc04b110913ee025942886c7012c993435f80964e1a1acc04b110109ee025931e84d7012c43e40e38096038a0e0c04b0d9506fe02581c0836b27c423689ee820f041c0d68b3908e22cd20d6c4732a650376025870d070901ae02581ef0d1e1a542d293870aa9012e06e806b101a012a06ec04b007a06b428380dc835b1e5c378804b04d60372088c473174102aea6a81fa813305d410d404b813234ac035809901ba012c1ac88e31b6102660da81112ad623fc47a809905961ad43618657198602640da8111037e06b427f88eb027609ec05589e71b6e34440698dbd124e370a13dc27b01b902661b18d11013236c403580f706bd02661b18d111986026435483590c9601ac6f084fb088251aa1b1c8f511f50d7e0da835f022109ee1ac8db10ab64e7c6e494b32b46378413d8da2813306fc0d6809901a6241475e8f1919ea373c0da81111a8a241c1b18efe920f031c1ac81b5022213fc1e58ddb13023d341e88561285624ba482cdcf06b253aa480c7450de254b204cc09911ff330c47dc35901ba012ca7788e3007e32f466c81b529f2044204cc6a911fe23ec35a86c30132255414c864e8133026407cc13d138d026647d80991bc252cc14c8dc90842255204cc8fb036a044404c829929f203e204cc6b50d86255409e80990c9d23fe35a86c30c12193a07cc0f911fe3b346cb841d2ace3cf247fc0f9086a107c49e8d6c91f70d6435a86c301ba193c02594b311fa3724475813d084223ea47ec03129dd23ee1ac89da91f311b423989fa8d53369c47a8cce81330d6406e80990d52566a13dc55f04f523a62dd84e88697035c1a546a9a62a23ca284c6f10d510d664748267036a044434d850906b223de2fd954691eb037402588ef8aba230a474c8e91bc23a7c144806b1aad23a647788e891e700c4afb48e99b560a3c47448ef85160a34475c06b1a2123a60358d24919f4f0c10a427b84f645aa0ddd2ed0f8e06ea222c445119e53d4a5f48e593820b4c58048d38972290a1a5c03d02124d8c1a548cf888a4c6a40fc4452aa913ee2f785f11b92568c6d144f9919e2a1a0dac8d30b7606d427c881f140913e627c84fb072a239425b84bd1569239627d84f9072a2ac42618aac903f06d427c84fb103e3e14551481f89f213ec40f48e3807653ba45fc1cd117d237e4cb84c3134523761f78c6691a7234c0dac4b5035a06d40c748d991b2316463084bd1895236646c84c3096e317246dc12110dd236662784b91891235e24584271891234e27d88d311ab) (q (ReplayFast.packedGroup 6 0xe469b4c5f806e00ec7ec4c41a6a616041ac4987930e31041f78c5e8b3f324431687bf0b3d1abe35c86af0c9d2b9e21192aa85a3271457382d1160939e617d8afa9ce326f417d89d09cdf39ac5838ce5167139b60eb8191031206cc44085749cd72be458382fb167939a65838b3d060e2902733c55d030536de7b68a82976f13e41808307176d312e20a829a954f312c4c183f118992a7e36c8db69197299c46589c694cb299455382fb14e526c65518a9f08e226c246ec2b51cce0fc446e4e6792e20f4c4cc4e15820e0c52559c6491aad2a7693e94eb22752826504916f1145250654e894107da2aca69fca47169e2d2c3448afc944349b4a75912c867334fc19c8a20915f2d045a78b4b1c2a273a19ccd3f115e0ce2731c48d07cd3986594894f07e22c9a3e6c6b90d761602251c0390f99126625184990799397e2b383c729bd395626885171ca34d841af4e379c6e228a470c54911c1393e009938c9c97495c845843f24a5205e15b850711051d7e40b875f262139165b48b85171221c44ec4d6d80724bfa330c1a7031116d6280866080d716d403540998512026246dc47111b50c4e0e3831280170074005417382e6018a634cea918d119be2fd88c684ab19bc12a45358bf614d22d0c01d0b4114e63018d6c88bf018422f41658cda05921e0c497078a14e41e080210a76105a1afc1fd06bd390e2be81c086ff07141bf4b2f965e574235ec0330d790e7e19d839e862713cc1894903839a240a30dc5c50c352cc60e48b30956f2adc4924dab8ab636aa19fc03b067d34be31f8d2e9117007444548899cce222250bca17164d238e2b988e2910716b400e888f11061602720d16522da50648294e3fa3624a348b8929d0e3e4a4a71dc251053538ce98682091c793306144828b20fd058e0b182f4925b38cc660892c9c6749f493f843f212d38be8ca926722d2498438f926c9c5738ac838842123e9350e8698d43225938ae20e843720ed110692492270882421a708d1f320ea11049094a759c2229d4182830714b13886145827521c5387e5db830117cd349669281ef058133be2138cef24f505ce1c781729c3b43bc55e91f29c2f23945664a7596da0c2453a4e11956a30141818ba89c1b2ff41848a729c1718146c092ba9c0f4e1425948939cce224a4f0cb59059a0b4c4f04653802e194a702c0ef037d2a4e5498a6684ab095417846ad8d5a271a701c9a914660b4c51c4dfd803a02c26fbca3b163e0c1c5804bef959e0c145954a9395262fba57fcaff1bed2bc657889d0979f35446e94aff979e0c1c17c8afe9bef2924ad58a389bb72f8cad28dda9be7365c1784329838e0ca26f5c1cd060a0ca26f0cb6d13ba2ea45b181cd05f60ca26edcc370df60ca23d6cc3713fa2f8c54187ad16f5375661b8c2717c62f1ca018b7b0cbe18446e54737986e27f46138be30e6e2a0a6e9cb4d139a2ce4585873714890ca636883289b9f422c8828277238137366448bd305f62fe26e5c6d12b3e20a26e0cdc11f65280643a846493cb28044f282f313d52f2e27c830705f22f2a5f7cbb914de0c045f74ce9a74233a49d789049b9329445b3830716fd370e19a8bce9b834964883860d246d1d76078875c981b56640c849f5981a27d26decfc5027642a227ec4fd03811a2618086889b77437c8959121219e0ff48804db7912e344434781c0922324449954db5a20a3d64915457582c215d2687cd13072d2f360eb80cf00e601d45e64575836615d40af8d0e85db0bb430c4db183ae034a6d7c723293136b69bf844c9b5700e404e470d863e1c323d6c6d10f59369e3619546951706bc545830b0541368e01b80aa964b01045924d9ba94a0e3c2c0435f96ae0d7a5f6c55917d936667d691e1027642026cbc25504b20b8a6cacb1f1636131c51d4d9183be034a658c01d031e0644020889e86f30ddc1bc8cb09b1b132c2564035884e00d26c5d48f148112a643c84a9037d12862a18169094200a40b193609b0f06bc04888789b0b06bc0b486030591360e04783629aff227c1854d7b8026388a6bac2a11adf10542f34d578c86355a6b6c2ed01de09926b5d1e31f46439c98b91ec9ad30bd40b18a4305e119d633a8e2291af235446b8ce918b105a60b481670ced359e18f8879005206fc07782c89abb0e3c3164caf804256025fac9c1163e2b8c5668b1b162a287e08f8e748d9f1b3c9ab4a1b97ea2fe44e38bfd195e2fda4f7c72313dd286650c8a1b0972287a6abc597119135464e68b0b05a22bb25a1cb4313a211c45a64c5998962fac99d83d2987f038c089436386c630fa548c4c50986292246ac8d518b2312c25f8a909a9f28f42628b229a6f00f47e94cf98086378a31dc63b0b01300631d8c00829704840a54b17938234dc0908b16935713a415540dd809633e406e46fb8df626ac7878a86956312dc5584d4b807e20926a4c3910c9d079632894ad0cad02be05781e49a8b0a147ac4d0b8ac6342a6a1d0c5223a449438fc59501160f44972871e981b11c46064d41863e155465a85071d1934f65c483d316d117c62f891329a732c040528b1a9a6f2c040a589c09a672c6c4e08471162d34b65a69393161d2fc60258bf1037d26de28789b69a571b0c28382a09a532d9c4f580ff17c1349e62583d717d5349665a82c49a470114ae34aaf95f6197c5a646618cc2) (ReplayFast.packedGroup 6 0x33c11e80c5003a0e3c67c805904ce0b7496d821d0532190c32486271566188414a800b06ee15dc1b98e93199e0ea446583488753556c98e89aa86933c3c57f90c921f63f8c88480870ab60d2210ec01d071e0e9410e85a7193508761d082cb071e01d473b82dd04ce0344067823d018a007467c80590762038c014808307ea05bc5e6889f29321544545845d096a0f24a7083710aae0f0c10e83a90436544480f43a98752446a1e1d4e91a4d0ef6a758f0c87631abc1d282671cee08f4062801d00160a8407580292a8a538c13285e70a8617b42a4853b0b7a3c3c75083bd1d620ec42a643bd86e214ba10ec09704390ea688a841f22250e8600e838f19f2016403393a5077a0b8c346823f07520e844c583bb1d920f0a1d0c06719f20e3c1a78e4f00b24e941de868d047e0ea42dd85b905c600741d087c3078719242dd88a315521b0c9808efc874318d41d286af07420d9c15b87410462150c0d88f8c86cf30641b343a185960e842a18377179221c21d0c223003a1d04451860707423ac49f18412874317b41528371081625841e18ea129d60e8493991c92126111c93643a985c6007438e898b07511c763248a1c875318d416583a50d5e04d474987410e3a0ea23a0c2b7046206c499b82f51f391c7660c8741126e2a9a1d4c36512be2da45c58e97075239141b88b808d1b0ef41c786e10bd216c46d3868c886f27645c28b8908e234f21dec059274a393c1a7801d071e33e4165826705ba4b6c1de823f086e182431486430c92189c55985350c42221c0e0837706e608c432d938312fa028c0d881a905de56c438e88cb95fe3c1238ec06714d20c5469b8f15036a26c453388cb16621c744ce443785420e943578231036206dc17a94e304ca05fc2a19336877b0b7496d8267003a177c37085e90b66168c2d68d571a5634442aa85352a460dcc1de8b23086e148c09281a505de563c78244379e0a10dc5038a0ba39649d493383fd2329281e99d8c5308de282a21bd4eb140e10dc20e9055208e352c8594f05ab163c4c7828437083a422278bc57503113c560da86371b9631fe644933518fd3c16917908111c645626abc6e1122e355ca214d378da61b346444a6993c629a21a4cd3728ae0d22124c7cf1e0a53ac3a1874b0eca1c4404d902104923fea789d03d086e43ea054c0a91876260c1f78c4c87434a1493491970742426a787d4eb15fe3c32751cfe3221243ec01c8ea29e1b461caca900e9e13552c918434b9fc6436c81e90fb0696441a782c7cf26153c0e9b086249dff1a543478cfe9b0b0ae407582bb037e00a42cb8d8503813bf62ed8f369df749cc93191930742424a77bd12f21524a448d583a125493bc61b983af0aa931e663f84b918f119860d786609ddb4bbc9ca45d387c61efc2e982a89dd714ec4634ee7974e141a772c6351acd3b8e3228d6705c53b863538c589c0b3544168cd3507d60b423aec6630eb921c65cb8b9b0cc62dac43889da99df1b1435b864e99332c1c75d80a5167128be5178d1298ef098c5d38618934f269c64c83ed18ed03ae0758e0488ab117422a839299d31b1435b86568d3f294c4ec8b8d0d3e2d7a482cce9120a10fc6774edd8d1e0d7c43f47478dc61d1a76dc2e30dc626ee31a864e859b26ec16689be98872b246218ad8943b0c842b28e9d10b60aba4f1c9e31439259659e847313a10d2e0bb834a9243259c490847112c93b5e104862c9dab1574ab74de78592059c4f64c239596029456c475d8eba271a4ebcb7516f62df44eb942314a12e765bd80a516cd19f650785490cf92d6e61189f9184e21c45f0475d97362d6c6f38b9c894f129c3ae4ed1964e270c6f38ae49d9b19dc00140a9930631345f58c3b0daa02a241ecb031652253c4e18acf16420744169883c9d9715942de887f0af22a7a764c5432a913b16268870e9d830824451406ba94e4fcc2a1806b2a8d3afe2078eb702693af6315890f974e1b0a1e1c90f078526264a28adb07e22b624c3c989130d3aee59c8b3b07e2254a3d6c7ad07a62d9c5f389eb0bc629b275cd55f0f7d3ade2b495fe9d6b2e6c1e98b6a892f125c2094c4395ba1a245194989a66626241f68c429d674bbc4b04b93a8a2426a4b4cb8117160fac5c4496192d22e4c4b083eb12cd3abe0eb93ca8fab09d414590de829305240e787d49d5b2b5456c89b910e22b2a754cad915a20fac56d414b98562f846118b7513f20c140a54b8f971e2e6c1f58b9c9d4f3efca6e85d70a990abe15784949d4b1ad4678485b90b6221c54f4ea3a8ae56824fac9f518211c3638681f10565044623781109d434114899941922213a7e99d8b2694eb1d44171498b9bda1b8c32a86af0d6a0b8a4b7c3f1131524ce53a83f107d624cc4b74e9d863e18d42cb4e979716257c1f88b889d2714dca8e4e91a71e4d04966949298bf16dc63047cf807e317a202d08f22124974927922f2afa1f3c2024e8f8db23182745c6d90d3933fe18f8cfe8aa31544744c89f16c93a1e922902b02ea42a2742c85b1141326e2db8a9e8ce31b6468843bd8b3a0efc1de867119353a0e1df83bd0a92231a73fd353259d39ee935842524e530d69a9888097934e0c2f34af195e22c3a516c6351111145658f8af51636145451d4a2597ca30e461a82f31791278e4f18a251459278e23789e28d3f03f434f4d379eb2)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x288c29783eb02f22a6425b8a94915f08d422ac0a901d2115411f486da25610ac822451b8dbe53ac9169081084e48a222ac64b0c860e4c021856900ee115431085fb14e9115603b80571c9e146c00e88870461087650b8b03014a2c9a054c0e90152087422a85e90cf60b8c31a86e10b66205e40b8367159d20f614592dc8c6f29ac8804455843a08fc07486370726121422a46379c9e235a22ac0e9043a08fca3d80a905c61d041a782cb00ce0e4c235867b08aa56041ec85bb07923e040c88315120a4aec1b389611d591156054821d01d208fca3d8455130e20f222ac0a905c618d407483930c9a165c10e867b08d608fca3d82230e82393c1a7801d059616ec2dc83cd096a115443686b5000616fc44385ed1d0218dc71e836712c223aa31bc67b047e51ec111833912de18dc457850d17f6301c5e18440915f2fe46028bc105fe110231bc0670c6e206c457486da8f61aec76b82310f8225f44d544558446015c15b822d1d4a0d9c436896112dd02a6054821d069e007407484830c6655fc71495d100861152478d4f314c9080e9c5903e8153087472782dd1da6080c05448d98c5e18c44474203890a56c40d481a50dc6393c6f686af05ea203474882a08153262c2d8898b0152080c16e821d01d208dc47894a505424e94a1c8b5d04ce0e4c32285ab110619b450b88d911f5262e074821d047e51ec10182dd0596019c4c38e9f1da22ca2478c4ed11960a82054c0a90b620b7405486d9043a393c9df869d0526080c1a7801d01d208fc2d385b728f63a0c44b80031c7a08fc11182672ad6261c4b740a9840603a405483910d1902a6074821d05ba080c14980a9082a23c44828b2291e3393c1a7957709da13940c481a926063a0cab988f10cda0992054c21d047e393c46b841501d20874101898b047e51ec14982cb00ce2414054498b847e51ec16e8e4f069e55dc27284151f0209942a48603077e12ca101c21d1c9e080c2428125271e0a8416e84852b6206943718ded0d5e0bd440648eb92be3a822d0ce2f29d6350a101c5bb043a03a410188eb00860e4403b83a500ae014c316898b0dc2141c2d0498b846208fa475c203052623ac20a890501d20644165839308d60c52475c3cb04060a4c133821d01d216cc20a823f04460f24475896f92be44ac89985ef1d41257ea758efa91d708fca3d833891af010c1c880770a360e9402b8230840716cc10e82a1274a014c02493a711ae099c00e80e9047e088ca3d88eb072216e411888870bda0ce447d895f29d6464c8b28203203d257e88891331ada3f9a47dd26f29d644ba1d8c9a7076226941f78c7487630fac1f88992856b37341d882b491d7087411f93a500a64e9c1d2823088db11b42398a2691af0874150938f119701040c3818511d521c635d82308f871f0c88b904b283245023e1cf590f9e52ec941477d886610c485647418906249238ec8d51d3e38fa386c21b202517c62f890de888f414422387cf0dff53aca458b92888f432c9c59111221a1c7c887421d80ea01cc00e80d1019e087400580e30052222ca7c889f01d202441c98447289d1b1ea75869fa25610a489944478906111a346c3930ace0fda2bbc551077a44022a8c52729d6488c91291590e3e461a297ceef1446299c42a852f10ba29c2297c3d30dfe26ca293d0fd2192430c38f90fe8953417482790830e3e421222ec30717a10ed694b91ab25220ff48e9421d803a01d403980d1019e08f40748e77076a0e442b386af074a0f9c21b92e70f420f1c10e82e3120e33d46c381bf0efa08f422e421d876a01d4074823d019e00741c8843725ce0e941f38e7700e6034416e821d0052044c1b182a102ce203436c845d95fe041c9218e4b0a5d10de31995d11c523afc9cd43b5846a0ed220fced706b10ed611e8e77003a01d403980d1019e03a416583930906193432283b5083e10dc2db869d0cd619a435d86650cce10441f3862d1b364fa415e82b705ba23ec1b3890511ae2d7c52a82f916d510de322864d0b2e007416585bd1d2614ec9f98ccf086e0b8c0408ee3120a008425486bb1dd20f8cab1826308b912a62cb801d059607046c281690a4d10de00e82dd043a111c014811307c62f6c15085dd1019107e00e82cb096a13b461a84e705c6020426581bf05720d9c21b43b58c8a19342cb801d01a2033c16585bb083e0f3422382e3076a020435d83e7095200840478885037e241415c852786ce0bbc19443b5819e03441e684470c8a193400e823d05960704a558e471dc600844c883b52ac61b1c63b890508bb0d9c1944447803a0b7410e8d830051107e00e83c909d2132c04881bf005221e410e82e28203040407f89ae878701d400580e30a4d0ec61f5896e87431a9c1e1421d81c603ac15040e9871e016400e83a1019e034403a821d05c618d407482351a263b9420586491d3a159400e823507520ec2205c0211bce06fa1d8c23d0c923a7424a8565035e18ac9f2890e87533a142bb8a9e81d30e3c10e82e30c6a193c1d0807500b2034400e80cf046a344c77292cb00421c3409a8e7719f20b2c0338117001603a41b382b91ade20cc0df8ee109d2023c1e640e98042045c00e83291ade179c49b82c9082603a408e8d87076a1a7a194cb6b16c22e7c5cd8a55066a197c26383288693446c13a90dc843b0e8473b807501a2) (ReplayFast.packedGroup 6 0x48aa1deca1908e231e21d0c131290e06fc20b849b094a0f321a5c22d05910cd64788a651e722ff2179cb1f16020bec57a42ed860a0c0c54341499e060e1a074cb1f060e28ea054c3d317c101ae054806b00b201f402081490c8619242cb864b2b1a15941d48cf900fe08d407482e30c562aa42a1930129b903a611e86430c92165c3258565075212542e886090596099c3108ab3177618947368eef0cb608f406280e90a9a0eb426b837d05da376c3b981b511f20aa65988a7e81d33bbc68c84b505e501ae0a486430c92165c054807f0c9617442b280cf047a564c3d4958d00d63b2c43f87af092a102c2a1862d0d1e0b8ca278e630b3a24940c88de50e3901ae0a4864b015201fc2e886490c8608d42dd806b053203a2035c56500fe0344067823d0596019c171862b00d6249448785fb0d863a041f183ad0ea2065c1e484371962375447c83c281d316ec0a4864b0aca02a41b0807f0ba208d4067823d018a563416582670c420a5416e8ab31cc6529431685bf0d760bc419a819101d2562c1de8f13069503a677780e92b4a13e415484c70ee50cd603f8235294a16ec2e8823d018a564c03384b5079216842bb83352afe1ff477782f2866b0e840da88f9088d0bce15483bd21923f8c0438ea2855356940a583d717ca324c5a8414ba7a636dc1838b1e829302a403f814b177e052409a805900fa010411a95930f520aa417982e3047a3a4c65b94dd074a15346978f8106490bce2e88bbf05ba0a8417983350db24efc34e4335847a3a4c65b83a50a9a0c9477594e085e730d4acc42a9815201fc0a485d10296016403e8041046a33e406880cf047a56342dd85b90b52344415482e305e632c4165806713ae0d9c15c81bf1c164c042f38fbf28c610da179c5bb07920bcc6978ea6855301fc1d285d100b201f4020959305ba0a84154807f00b201f402080d119623462176c6fb15390aa62dd84d705e653fc65b41498152052c03f87a90c9a052402c93c109023a9c1c383c90f1a18920a4c2a905c6193423580a90296016403e804100fe08d46898cf901a2033cac982cb090e110c09882b308a206fc1769561066a0524202c5bb16210cd648283cd18150bb632682ed1921052603f823d00ce12d4acc82f30dd216fc19a8405144a375428685e113ca1e4c6948148866b01fc11e80c500ce0cd422a894908b221540a4828d051203ec7f691431b56446a22ccbc105fe301222ac2f7060a0f4c5ec433595960cd41e9885317462ea432e8de085e73abc7c084e8855302a40a58bbf0c9a165c03f80d1019e564c16e82f327821204753836307920aa2179c0a90296016403e804105420b74326846b00fe33e406880cf090e116422881bf0a7232f43128c9107b64d4c1799577120a302a179d58d05960f3445184b51be60bca1ecc3d315f60bec5a642f396022c7c58d82f315e9052e05495690295065e4bd95b716fd052e0549593032e0b74a2780a907b2065c49282dd0c6a11547c0813500fe1744067823d0596019c28583a102960f8c1d689f48a1735bc49b836712f62dfa22ac0a907b2065c49282dd0c6a01fc06880cf0d96179c09a807f0ba20b2c0338437829630ac5ba8c2717c22d6c61283050a06142c7bc43d9815201fc21b9535015201fc0678235032e193421b82dd01a21e5c22a83d91d3a08f4ac9852f1d8a3e042de853b04c60d9c566452f815211ac16580670296129c58f8b01060a2c5a253cb7916fe2d9c5bb8a5108bb0fe43dd4455a7823a7411e8cc71d5e4eac9f08b870ba616f4774935f0d6910de054807f019e034411a819705ba193424383d98c6a04c4a4381bf1c16129caaf82c887871bec3d64197815201fc17187a92b1a065c2e886af074a1efc1e186332afe38a4ae88041035e0a8417a94e287870b8c054807f046a529406880cf2b260b2c1b1826700fe08f43d48067074235d4592818502c20aac1ec8e9f0b410e8660b8c2718520fac5ad4197815201fc11a94a505c6034406795930f52563432686450b2e0f0c2408437081614ec2db83a1164a13fc9be81610aea065c69043a1847a0b2c1509599181a231c1928fd11e4e24141d044378786120423582e304ce02a403f8235294a034411e80c52b261ea4ac682cb00ce16ec21b80f7164a13fc0b7885302be11541de91091fc636ac87d445588aa2f8461582fb1789115622a89eb17ca2f9c5f186cd0986052222ac44707a612dc2618c32888f2f1c17d8c36886f16e42dd84810c8a1934133823d054210dc22383cd0b3e11542f68ba70c0a0eb448286fb0f85115624688c70555111e11e83c909d23c9c77388c6886f331c75781af29c611a21e1c64d0c8a0b8c054807f046a034406795930f520d8c21b93c1186a111c1e182a1030a2c92223c07f278203440678267046a52940628e4d1d8a0f2459286cb0aee111c5f08c2b060e29fa21bc0a9090d102e11e8c410b790f0e11e8539192239fc29d8ee9118e0c941f140e99446299c9e683eb1b6e11749e940a9878602a4074864b0b661a321e1c8af015203a432583930ad2192432184551cee01d403980d1019e03142cb8eb725ce00741e18f27086e09ac487852f05c6361c46b840b1acd235e0358eca8a5f192c165806704ce0a64313829505ba529431686bb05e2379408390291a8638fc29792552116238c8af452f94ce)) (q (ReplayFast.packedGroup 6 0x64e0358193268a28742428192944b0a2c14490612142429438f9058943b4dec03549f5a326472493183fd24d527ce170806a93cf279c4fa89f293cf0a244f344a1803a0bc417784a119c5281ea68809f011246224fac27727d646f24f9d03d27d642024f3c27127d641924b1c0391fcd1f563ea8f5287f700dc13c9175237a0feca6849419c42450413891dc927f24fc13ac94104ea30b24a0d1db04e244f249fd257238209e4882492f928224fc1f78a9a89fb1ae436086c509f924862cd8962832701ac16f819287d31bec96d83e8832701ac0c9937a907b0fc461347cf884a49d23aec92f29c5198e31285548a6b441c81e81771fc5064e03382cb00d60c6c1708239066208cc33d8e4f069e529429a846b071e192c32284830b2e064c31b875d0cc614b42f68261270617c44d887cf29dd198e7508e410f9e53aca4592708c6f20f431b419384722624119823906360d9c1308a4304ba064c30185430bba3e0417a81b107c60c941e48631920a3aea29ac06b046608e472782e10cf60cc418d801d0cc614d432783a50c5e18c43198a43114634244f385e7170514d61c9801d0a6a24842dd9547121e0dc44f381071441279e08389e69243159432182af0b2e0ea2331c39300d608cc11c8e4f05c219ec198831b003a27cc2b286430a6a165c1d49547121e0dc44c481070cc51da65da8c7b17a6090c64046638ed248ac9f591048223198c4f1892102220fc44ee49f3803a193c4f9862f0c62228a4f9ce97154e0d9c0c985e6907b20f4899828d208924ce49b9227220218dc7ac476387622584499830912811cfe5818b2715822c8439f87630b9527ae883828321192796134827d1b4127865648a3305f22b2a4dbc9b71595275e5648acb15ba2b6417d9392936f4e4c56c49b1aa9e4eb485984292135269e3e084b293272c9c5638b229323330c66995532045252e8f98429241520ee2648a448dcf2c0c5938b2b147a2c8c18393b48db72e4458243b3876620ec2aa4677a7ae2c221f6d1931ac246ba1dcc4c507a500f656c8ad1128a0fb46114033807a168c00e86db0b5a1b9c630894b0b6216cc01985e9047608dca95831f089a1ad46a086c3035e069c0db862d2a8e14845f88cbb0eaa19dc1dc878c931718cc6b8494b890a0e7247bca7317ee13045fe46e19fca20847b045cf9fda53ac811445388a622122e6c487197a11a201ec03d0dc2173c271844d0c6a17322e7c5cf007a08ec166465996b227844f582cf17591736328812913da23dc2e68658923b4e0c38b4911959e2b944e18b271656047c73a8b2291d736941388e38904b15cca8d84068b9f16c441245cd803a17342e78cd8904b00f411d85df104a16cc48e403d8dc223ac133894b09c6113431a8317049a06bc0d38651052e4ca40c48aff007a24444df89c7139a4ed44d4497b96ae3a64a458da892df0dcc1be848691b32364328494b847600cc2d9952a807b47b48f0914d21ce00f4a454947928e252a4adcd77090d255e14591fc9263252c4ab893112b5253e1768dc88e431c845f140338b6600ca48ecbef160500ce11e85df123a00cc4a742c385860b0465a81b70b36361a4a8cb27165628f43448af6923f06dc6c3403392a200cc0638fa510623e52019cf63200200cc48f8fee92a33eac063900c811b02340df491f8ae64034a9290008eaf1d5c9ad491da42247cc8a88831200d20968f68fa323c245340198824922f2c1c1e98b388393074c0e4891c92233664a758f8b027640f247cd1f329d643ba478d0eb218e43bc860871f21d9234e26388d291d711ac00e88d78b461b6a457d1a71cba239a447d545188a0bc242bc2371a25203673889be900b138c16644a7894e2dd23fec5fd08211f9614e8df105451f0e4bb8c2707da305a166c2cd295d1eee8f093eb21cd143e28789b713e60be44f447ad929a2c04589855316390e061af891080c7018c1c0477f9ee232ea3b9cabd23c11d6e65a82c6870335dc1c088570af60b1a3a8cc73147d1c764ac891f12ae25447008c728df7176c06082308c7b35dc0db93370c7a0b1a374c00f1e951a3665a82c28cbb1b949948e9d0c532014406403d806600f47b9461d8352175230bca2f073518160d882308bc303ac13245298c3a14a430b45d38516479a166cb3f0599167e246854c8abf157c56641238246083c6898211025e57ba2cec5c7279915d64e08b1b08e62c522afc9c1059e2b8a2a5cc3d21cd14be07582628a471b94994450b88aa13b2252c48d07c1128e40682650a764b3a22ad3c70321111e5e58b00886f0e542618ab086872d8c17d8ba886830d0c7068b6a85db0bb45f3830914d902a60548c26837302248ce40d5a04e1d7c7fa406b80d60c7c171826703721adc1a0864b0c52188406a84370efe111c67c95d1020d10de00e832100fe08fca9d87590356148c06a888f122e3a7a1a0c06b063e0b8c133845506821adc36284371a920d7221bc0c500d60c7c1718267086d0d060de86c506420d3c03f823f06820e3c1c89303000a560424dcb5729d636fc6ce8db30e3e36e222ac06b064254ec2dc845519dd10de00294eb086e157c6ee445580d60c7c17182672952111e0628dc5086f0014a758d0d09463672158ca6708e626dc28782b113e510ce8ec90b704ee44ea205d2bd081610cc2a5440ba57a1d6c3f243c3990e) (q (ReplayFast.packedGroup 6 0xecc5fb43fb93c6320c1d9c9250afe0eca0f6c81b0d4a17042e18dcb0c1e182c1fd8f8b21f6436c410833703da4ce23b5cbfd191631fc3b5881b2b121714635476f85c63a4c4a08235189a2fac74f8983181656242a98c3a8e672ef45fe82f717a91cc613a83990572151404083668a8b2e6c52a84c7170616ec5cf44718a8a11c421d87ce88e31514573927e88b312dc2618ba484eb009c15c84710732056c16582e3063e09d451785e70a8a0204073843108b212dc26187311f02057c6018c97293207544d14731898612dc3db860311c221643b78c0305ee2f5a22cc29105c510c636c8e8b284a1aec30c427588e21cc439983a7068612dc26184590ede09d4217843108e646648e682e713d11dbe5b78bab174a277c429847303aa25aa22ccb8d141a11cc13a43438686116418282f717b11cce04083670c651cc631a813487330ae41cc873105260644373829303221dba398c39904ce0ae4013815b10de1b9c1d38731020e4b4415c802702b6007459c85030a0a39ac59185b9167a327c58a8b3722de0eca398ce6b1b691cb650d8c7926461cc439946e79b162ce2236c5bb0dce0ae21ccc2b9004e0e64149892d087610bcadf43998572009c0ad82a101ee21bc396810d021e0b744b28911098611b40ad82cb004e0ae407b872d12ca2444261819313b6064c96d8399163d244607b810702b624424b2c2cb02b6009c15c872d074e4b4423881932ba24b6c4e984c312ca276e6d78ab093a724442178431233247341738afa92230b2c1db472d88e22a4453a447188e210bc218923088e3495c21d922a85732444013815b0596274c171863507ae1cb451782b908ca11c44ed8917036a0c1463f49db820e494a238ca2f08ca16ec62c43d796d63ad45cd89db07ae11c45c78b972b122dd24e9c91102b6099c4e9819105260e9c4378e6b13a9274e013891104ce27540ad89d31cd127568838f592459274e3578e8a9223009c2a783271222056c165886f153228bc3968343158211cc4e989df05f627521a1c34316d92a664378a990322009c2a783271222056c1658293156a2b04239880c958346c41e991d905ce2bca55ac86f004e153c193891102b62abe5a68e7916152a66013854f064e24440ad886f15fd0c9e7c08fd1064d153e623854f250610749574911a4a6496c21a922c90df169c2db8027003a19c2319c633098a130c52985bb14b918ce52c84c9175216ec5c4432785e20bbc3008d8085b30c9c846402795324b440c880270b6e24440ad81930c9a191474591670d7619949b382d91d16199400e866705ba18cc9ae886e9533009c2dd846b02b60b2c5938d4f2a611dbe2dd86e791aa19a47454027922211ac0ad82cb004e1b9c0c88a990ede0a42438d297254a10a49374633a58a064415b86330f6e075ca3f8871047d2a66373819101ee009c488846b02b60b2c1db876f96062b1c1e946e7804e11ac0ad86e68bc70f4c54c4027922211ac0ad81930596178c0c8802705221dbc1e980a5096e130c5a483cd1b5e0eb419c476f83220a4407b82cb137e2c3c261959d1612120c5804291859627345a68b4b1616073444c878b0ede0a441d38afb155e0bec6e5861105ba2b62148c0f7059609041498ad90c220c141484027832203dc968846b03260b2c17195cd021a193432283b71b5e08fc5588321045a4b6c0134ab1847e1bec48a83390b7e1c7405281d3279a2c321dbcaed139a2d2c585811f076d2a9e0b084ac8bc716a42dc891108d6056c00e82cb1ba6215454883d3137e2c3c51c8a990d1203f42f18e3119e632d45798acb023a2c2412a824d117637d416488a326ce15fca434a99937e28e473e8ae0951708fc37d8605067234fc0528c73160929d65338f81072a29ae55a84bd15591da616e876894cb27c40144605803a095417788870c09281ea8a8a6a910b08d468742d9910a4b6c23482d8910b4b14118886f9b5e08fa013c3cd072e221401342b590aa271c437947b056921be43780a5175d24464888b2292830adc995950906cd24460ad846b03260b2c2dd8911046a3262488c23f08d60b2c6d7831482b70b840ad48d191f61b1c73d476985261d74482449989324d9a319ca2f035a090e0408904835b06449bb87b682b708cc198823902b62b4c12181ac882716dc1dec5a71a2106b63278633137206b43184243847208cc0ad846b0c61056e16f824306620cbc1de841306ce02040c7816102ba0c9420983670102063c0ad8117005605840b7872d059624444688a06877b0b7c19882cb0ed20c6c32786af074a18bc3198e8b1ad2097c49f83670e5a0ef441c80808ed3271c119823908d61672121c5a90b720cc4121801d1a210ef663f83bd0ed1090e2dd823304720cbc0c982428b3b3aec59c8ac3167638042ce472d92821cb2503ca6518ae3fe450387110e96560c538ca4321f529ae1088d030a720d7a48dcf8128dd090e16f846b0596090c318c98915b62b644a28ab90b8e246a209c75d120a02049bb946c848718c4040816f26ee063c0b0946d02b6090c5fa8483082629ac62b8ff914da43ec521910694db4fac7338fad018e489a535c94114cb2994534c27105164fac8e64a658692290e21d84232271090e58a848315d22cdc59a8b3d04862be2318c3670c6e1d743184a2f9fa23e0495d4a27a26a434c89283fd21c1) (ReplayFast.packedGroup 6 0x1a64688435980c20ac60c9839c838b2a94539814983a2206a030c05f00c22c52055c971133a0c1c49c406180be009c23584b50596121448b405f84ce009c00e82dd00c202ac2f38149030a0434087876f056208fc190814710de0fb4ae083c901220714977802918d2017c1ac43ed9d260e9468089148563009c16e80ab0bce05240c3801d021e04340c9893a82930b7405585e7052603dc0308267004e064c16584db0b7616e42d483c9029208fc11192ef003a1abc68882f10dc625d451085cf0562489a0a4c0270b760b2c0a443599a6616820a4c5d1096a15d42f14147864216dc2d3885a8157018416e8267004e064c00e80ab02de05241e484df090e051c11f832125de25d40e292b905421d74101899107da1994adc930a838b0614087876f0dfe21ba0a4c0ab06b2191432682dd04ce009c0c988e1029208fc11183210b2e16f42ab81c525720a843ae82031eee26c498587430e9e15b482887c5045a146478b41c586b2064c01382dd00c202ac4708e93029208fc190846b04ce12d400e82cb01ee0a4c0c2810f0ede21bc68086fb038a21cc5c38910838b00740488875270a20846044149803a051e0eb889d01a502ae1ac806105ba099c013819309b616e42d483c9015608fc111814725720a843ae82031eee26c4332930b0e961e745148df71e11051e1e4823f25de193423582dd04ce12d416580f705261ba40a386050bc6120426885c129121b1c3078bb70aa1051e1e492ef0642099c10a8cf10a8615ac24c86c712ea395417284a100561d5c332930b29d61ff43a192e926b63e5c47e919681570b7413380c5046a4cbc391814725720a843ae820313223ddc4d880ab000e3c8a0a3c64d08d60b7413384b5059603dc14986e905de083c2f1848109a205242bb84f91446143c0e28bb1028e1cbc3c588991c3d136e0308b1086b3191403082dd004e064c00e85bb116e188c1ac84e109b60614087876f090e22fc11f83210df621bc9f486ff812221d2311c8b70dfd0d6634985bb0b6e1914326801d052622fc11f832100060d644508623124a12042699488924b121c66a84e680c3064c1ce82dd03260e5c96d86ff05ba064c1cb92db090a11ac0308027003a0b2c07b8925079224b40c2810d021e1dbc0c38db1012200a411f8321009524b625a85e3876e21542f149259d2613b4abb810d021e061c49d823f06421bec06e8914922354c41db48539d2653844d347c589ca3e0474982dd003a07f4680821516ae214c00d84a30541018600e85b70b4e225c030943a8b9f10d4a7585cf1f26435c89980c70f890186013801d0b6e169c44b88b705ba064c2418911072e22fc11f83210df60e24030892510de1bfa492c6e90dfd244636c8693000608fc45fd32f186922f69f280288bcf0a843ae85e690df061c437485389da55dc0c38852916f07f45ab8c35110208b411f486f830a214e3b781be9043304c4b983ef0d8d1e06938929908524a9a109d2db042633fa3b7c89d112a08fa3abd0cb0f0204e43b7875706991ff68e39265195a4892363c3ed0d8e36ec8e4922724d6306c33290d08f9f031c65f46ff84ce4ae4150875d04061bfc8284781a1f6437488783fd22251b8609c876f2a064bb43ca8ca50dc11dbe8918429225117662b985d88ed700742db86670d3909e687d91bd04f248c23b4d46d25ae1cc6301947e8d4b00742db86a48e5b21e416446a58d3a1aec62e4665827215842ae92848c1f25fc61c83ef1841182e88593eb2461141619a86a708e11006728932a836b10045218504804f06d401381db108506d601381b5077517f62358481160e271c59e8b3b14822b4c59a80fb0d9a22fa2e0c48509020e0a260cc2b14fe130461241b5836a009c2428b148a9f17f49c24471a20e2af491643fb9f963e7c7d98f9b07fa3ef20dac027105606d216cd2b108e10ae651e84c9165506d60da8769145e090a0dac1b5004e0ae416c86e30a3e02040d28367126e0bbc4f042d9810224141b38327090a278416c839996fe132452842b9804e0eec15081b5004e064c1cc83fb0dc61204a4482b90a9e315c53884070e961e745148c2e8a9f2bfc7e182ee8a0b57ac88d4471a4f21094942446d85e222dc17743fb87320a8437481b5004e064c7c082dd090a12041fd938505722bfc62b8a71080e18343a286f108da15ac749937508f60e0c911446d842a0e1c8ad890d24710fee470870f08f62bfc3d64399854206d401383fb090a1204a448df7073110068a095e7222d0fee15086e9036a009c0c98f81090a12041fd8543270a2bfc1cc43fb870e0fa657f8dc087674ad4940842925590e6645e925a84eb441ca75922c836b009c36e869d0cd206d47e88401120906d601386dd0d3a19a42db801d0cce06d435f86bb05c602049ae8905047e1ff42408ef2836b009c36e869d0cd219942dd82a126ce09d40da847085733f347dc84251f7509d601386dd0d3a199433482a126ce16ec2a781b5890a2c420adc3e9047d009e0ad802705720e6413a81b5145e0ecc0c880f701ce0fec59c843105960b8c50c93010e5910c6983885887f706443c080e708610ece13a82b908da1b9a0f6cb9f09722e620dac731074e4b440b7827507320ae4013815b0326007416582e30c6a0b2409a8b3915a624fc28185050e663fe43b785b90ed612e41fd81ed036a)))) (q (q (ReplayFast.packedGroup 6 0x39c16442b192da0c1c49a42a997ca30e41838a84852328f41848b2a84f32dcc4ae8b670aa62df2117c94905ee0c144f4406580ca22f2109d2471f5e44043069232840f253458e83f11635080e1f885b483b327444e584b9139902ee05d88b283272da453782fd177105fe9608c12828f18dc31840618c6e1edc09840478d66123a013c6b30b01000e0c982cb004e192c1ce81d900060b8416f934517e9000e0c9802703b2192c32186490c12000c554954726d217ec02395b10ba2069c0d586c305c60d2c11f4047873a065c02380610a29011e0b7804700c30b8c9808d32808f495480b8a6d2209000e1038193004e076410185a90c96190c3248565003a0a5414c86211192011c00195b10ba213440d2823f05de3b32001c2670fe20e7400e8003028e34cc0bf95ad1401000e13387f1073a0c9c030835f000615d42d042078326009c0ec864b073a182416583bb040e2aa4aa39369032e084c0c8822f08160f0a117cc2717c20aa461542138c960e749b481970c9254a43618081258a36c411f822d045d081e32583bb073a0a640c88d188407190c32484952a52165a0ecc0270c96064c1ce8404828f562c51394eb1415000e2bd86250006549a09ac31b0466243a096ceef15162f3a08ad24d211a10ac91640a9822a4fa202fc37d0c75012e2089383195e3792013c027009602a402f82cb026a4d145fa8331003a104a013c04b0152017c013812d0c9a04d411c8147090211ac1658b1127c213444a689c1157e2c5451d8b1917620c64053837e828f012c02f80a9028e0b2c5fa416592ba0fc45bd41478b76012c588413580be02a4171404b8152017c025812d84660b8a025c04b056103b6040804681872e2423989d88097121423580a900be009c0c9848305c60cbc11c812d072e012ca4181d904ba03b2025c64d05c60c6c23583110ed20614025830b01860f7c1e783dd0a9e04d42ce89c6826b18c409a827927d61b84865413594d2432c370834882631f547a3412d8c9a1914054805f05c60c6c2cb8239065e11ac0138193003a020402383970262142c27485b907923e040968c910c4a2eec2ee816506ea0f7c53241318b2e00742db85bb1102128427383df07b612341ba816509962d92096c6bb11ce03b61b38630815302a411a823301da04b402f8027003a051c76d8131096a0b2c357947f032e08bc15b821306ce24dc1eb41318102253c27684e9126e24cc9f187c281530b7c07680a90ba208fa054c0ed025a0c7c02f8193047e1264054872326fe042c05983830c6a1abc699813528fe065c92a91051f62183491a40a980be03b424c812d004e12d41658d33010218d40548937026a253a076c05f01da08cc0988481004e145c28c8235025a064c10384df09aa4eac4708c0b082219141488203045a3c5a148c311064a4bbc5808b1f159a0c143d64213863e08ac15e8380840f017c0768233026212040138519046a04b418f81930102011c3228213129e081c117c6fb0f59081e18f801d059608ac15b8207057a0d9c0df84cb094d084e2dd84d3110208b411786cb0406302a098c64d004e04b40768235090e04c4119846b063e017c25a819305960a4410983590702011c22086fb0565110611682b7040e1ad41b383a70016196c5bd8b7f032e070c3674381830e06140df435981820ace4ba8d38852311ac0968027096a03b411982cb015208d402f80810426253c39b84ed09d24e5c22093e30e41084e11984b50b7655ea076c2df004e04b407684870a2e017c25a81930596191411f934304260a4426f8b710dea1ad432d8b01163e37ac4e04291a6fe1c8c24385170a320074040894f008e24ec14882c9145e080c2fe4291863e0adc1c086f31279084e0c9812d01da121c11f93430e46191401385170a320c7c02f869309c2134c440838101022e9c2088203162903b624082df0c7e04c4096846b063e017c0138193003a08fc391864d1d3a0a442288213021602dc07680810566566427485b90792269a159c5bb0d26220427387990965084e0c9802700be04b4235864d1d3a0a4468982b308a208fc31f8131063e12d4109835889431a4c44086250bb90d6616582030151084e391846b096a0b2c04080e7016631dc2e694250cb6084c69c89f727a60f4c6f58c36852312d41659487064e28bc03082b306be25045b383d316f5084e4d68b9c825b064c1ce8359046a08cc18f805f004e064c165846b0c9a19142428483072e084c25086fb19320a441018a2f0de60b2435a812d1e6d0a4616584b508d6121437d8c990906020419c80f705960a4442a83d3137e236c58444a1845a08ac9ca8c910eaa12741e484e48427064c0138359046a0e5c3268e9d09061214235823300be12d400e82cb0b6e16ec3498cf519ae084c2ed8f37001e006c0968117282628bc10188dd1a4d0d660c9835907391266697832726010d6602f8027096a064c165846b05be193432284850906245c11f846b063e12d4165839726fe344c1648a2f040603dc04080e7021631dca12829107a626fc587959d16110c460088908840741444d88f77040615cc33288c280c31a4c3008b4480bf0b84013805f09320f241ac8061059608fc9778be11852305c4bb81d106210186013849906b2018402f84b5074a174426b8be11852309c30d8c1689330d6402f8c0a87db) (ReplayFast.packedGroup 6 0xa1c81e43cf850209fc82643b18a96330487c828d20750e9e35884fc869300e4377430b86163074140828522010ca61c9839d00b24e92185cc1d0ba643ba15ac77321cd0ac691091ea8553338c17a4279850609f414290908407214c275416384c2058c12f41e3a04a40cc7f5860d1ed50756075825c8157364c2304047808e02acb0280470156000c2b3835b024b121409240ab808e00740018567015607541e383cb0b761b8c1dd852106c21ed424081a50352003c0098045070e17040f182031b86084c6e0860104f2183c1e78c8528e21302101c6e30a42069423682f50d76180c67195650c59078e1508415047e12b411181e30186370458a86010992183a0f1c1e31dee129c54386810b99078e300860f05520ac418383ef17bd0756055815ba7de000a055c0ab07ba011a055c047090a02aa061d245249248ec920842509160c2a055c003008e030c05540bda032031c7d940ab800602ac02385670b7a02f400185670156238416e815a83774cdc9ca823082b71e8400980452691030e1e583ba817b3e0433984eb034a1472055c047090a011c00185670b4e00741eb40478006011c2b3835b0f6a0f1c1e585bb008a0644055823f04464bbc4ba84f881570b2c15082dd047e056c3ae822312ea02ac77b846b068a0752023c003008e103c05e8483018606ec0c883cb17e64b9cabb84e511c216646bd41bb818602f4001846b0376011c20782cb026208fc97781e3067218da0f1c4710bc63ad20e2cdc1095211044d982031d8d04c61e584ec818702f4001838b072211ac0dd8047081e0b2ca7c804501024bac2c692c5074e2a9c1f183390262084c6dd8ad306860fec0528c02817b06ec0018047081e0b2c06183cb038a06440f18a2f047e088c97780bd01561d8c1d88961051e140c4978c850dcd0a3e8469107051e496a0f1c0c300060f2c0e281910376011c207836708e208fc1118eb31ded07160018567003a030c2d483550376011c207858d05c601ac30b859c818706ec0018047081e00742b382cb0b7a23849d987a10026030c0c881c5145e098c13083f30ce6105c0d88623130d07160c892f506ce370c21c83288187000c2b387a10026011c2de85992766238496781bb081e052432d82630eaa0d9c4b08b83047e088c0618a5e8377000c023840f05ba056c11f8321044627cc0dd81c50c9a19141c5859717e6064419c8ef704260d141be41c585ba06ec150875d0006011c207815b047e088c16581e30796064419c80ab94be3bdc1a2877d0c7602ac5528a950b8a07120f1c003081e159c2de88e1130e1e842cc801302da231c0c884168377000c023840f05ba056c11f89f304ce00742b382cb01ee53e4022829303c611ac1c5848306920e9c0dd8339042636ec2d083fb0b6a1a0421282b519110fee1fd92a30c1a4a221a4c15b0226039417783390691078e0018567003a4ecc2d4889705260114a7c8047081e08fc4f981e3021a4b4496286a5141206ec54786171229078e00e8897052608fc19082dd0596078c089851701c608ac096c10702591b2e91b923f231a1c7c8b045e388e218cc4b08dc3064e178a28ac3730bae0f8205ec0bd0a2910e60c8836708e21b2c846843924b502f63b180bd12c104be2aa8377025d1b2e49f847124a51b1e06384408d4b0574048441f883e097a20bc7a1082e235402190a9254a4a7494b8fc5104e44ba332c599063a4bd420f8d688cb725f4276441f863e0aec2cb416d89da13943ae9572808f011c11f4149a8fe3a6a099c8b5203902f68458a612209011e2d385bb003a000c2b383210db2225c0a480471d161dac334866b113602f442d93b30f420e2c0c8801100261a9420f81e302da04cc48543a588d6308a0a4c5bb0006159c2d3801d112e0c8444085db130e16fc25a82cb074a11ac38e88191696052458543a58ace169c00e8897074a220227cc4f91ded18fe5ae8002870f1d541f185d7070d05960b28b7c8c7718dc633463388e2258492241d59262291452381d51471188e05f87551d02123205fd2ef1a2602fa30dc48d0ea9180649a8a8507de29f22fec421087249422f3d2cb00510d1625383448bc7178c94b842d2151178e856929b084e4a922eed0b7256610b495441bba91205840dd45cf820e2bfc92945cda26616d69458fc90c1a4a9a2d0cfc122564a1c30692988b3b32d4159444191be110209cc6650272446c2ac91188aef37440bb8d588adb02ec1f34551a05644bcaca91aa8a9f132c4d34545a44e2af4880451787ea3d0c5004515a53a13e631b847089cf536c0fa44e183524be21d4c5a70b6e00741d444db8dba4f0226bcbff0dcd134e0638194825f45bc6f48e29036e04bc4f844a782f205ec7ed44a1912a25f224cca35148229244d48a1f1489123e54886e688e318cc2a244419332269425e89a085230a4454e4413821e35fa208c94f032e0f7e0ed84df26ed0f762428eda87af1b8c68843cf81020d9c1cc8b7487873bb41cb4383a07240f4823903707fa410a1bfc4150a9e0a821a4ce6f15fe374c1a48dc086fb2bfc5228a4927be234a1acc3810dd10d2e7498ab2822b045423840bf87c60f8405f94c283774e14a44854303750d2667284c5098629e21a0c3411b860c9c482430b98ca265c5fb855319050af659e8b391676254c58393c914810ace188811710f2)) (q (ReplayFast.packedGroup 6 0x16e463086e31156313c07781050df608c40d880b9095d04169d38c3081eb16e42d485c104a23b02077c5b3047e16ec00e83c925de03bc11881b101721dbc25989aa81df4e9c1e140dd803a07d406e85eb11b1037601e829d0546039c032823f0caa12144558c4f16ba007447080dd053a19542418415090a099c5918e6111a1037614e82a309da55dc0a4876f030e13ec3f240659156313ca7686e511fe18a4994403d807a03bc2dc85a9003a1b9444b865708d600f43de801d01de16a42dc86e501024ca40d381a5112e4d64119831b0b6616ec630954715521f2c2fd81350d863a3407a8c7d01ba04141c8835500c9041604081050dbe2b4c75d92be820b279c31840dd8792269c274403d803a03bc2dc85a9112e00f4052c6e3090a195a01ec10501de16ecaa393690bf62aa42d985a90b7200f4052801d112e08fc4c680dd0322370c0b1840f06aa4bbc1928633059a469a0b1c163234e373c4f5840b0dcd058e238851b13a90376040867b25a24b1469294410461029611f8a4f07920f2c977823f003a1f2c4c6839d07263ac40b988410ce900f611f832108d6191caa385fb26d21b0c2df822d0bb6138c16680dd014a06446e191a700790296166846b01ee020422b83b719320ce40528c0310310376aa385fb09c60b343e583cb01ba18e48d389e70e6621a411740dd810219ec0c3818501ba0e5a082c01d01de16e42d48897020a1214a4a41058caa120c07785b3047e16ec4558c4f020a058c143819108e2262416b4163989e22ac2dd808125a24b14a3f823102c609bc1408a2f01ce10c4a3b81bb08da1eea0ddc28108c2182c0ec828505a606d45834163989e0204a3f801d0b7216a444b85bb02c6150c0dd8441042a525c30341bb8102014412d8a2f086207b41a18add15a62b2c4dc813f28f9058e04085bb11464e142b5820910b20b340f6921f0d3e43d2082c0ef0b6608fc11183c907964bbc082828712c2257c75083fb145e17c2082d2ef010219ec26c947f072e0f0ca4481bb0462150c31e833902c60b3437783fc81df03bc0828565003a235c15785a7112e2932077c3a5020a007424286470c820d041d8831b265208ec19e8597034e1a3c00b861f0e560d7c448844d130e03bc95f43b18aca007415882370b62168c2f495470f9617ec9b486c31a821b8416688ae874b11ac08284850c8e19041a083a5056208cc31843a58b6217a4aa385f726d21b0c43181ab0312310a1a0c1050c82191c9e780810cf61ef4158823702f90ac600e82af047e169c3478ca085030ac41d8828104fa45020e4c3731cc5041608285a3003a16b42f58c6082fb0e5c6898032820b00740be86e5020a169c62f410582fa1b94470810519ba32ac35a8601159d04160be93590dca0414119846b010213b41438e97068a07220bec01d02fa07d62d385b71d1d05f60be81f5050e19540c884851d2e11c416bc2d707220e2c28642d7868249120fac8e1010207d43db826f159d07d6627947e82fb195425a801d08d6120c24284ed09ca55dc7c0817d050e198474b83a5059a014451788530ace07d20bec4b511c253e49c287b704de07d209fcac915ba0bec5654131a11e40f482e8f751fae15742694103a48a421c88091bf04ee11c2037c50f066a11cc533402fa5723a4c207936b04ce159c00e8131098205bc2258987005e48447d3920d21de41d4acd855d027a1d2c97d80098e0a0024037402f82fa04fc16b87790eee1c9c382874903e641147c78103001200ba0bed12d253e3c2c0be81f88bcf095c2f346f5a7d649c434fc55d2a1d170e48f844c8983139427695772ae61a7c625445983224b140868e88867b125432386410b2d07b60f68459175212f45d141eb83c614342e184c103f644dc88f90d5224e44fc2ac833d0ae254f40f5859528b5170e0438089234114369448fc5225e183495143cf850e1edc13741f582723a5c1e783fb03ea1d1437885250b12170c28683428d33169c34c8c5e8687259c4ee81cb17522db45b183430f711bce6dd84a929d627d2377d479050d128600e84a08dc3279447544378a0210da205c46b0815151e0b085468dbb0b74516405f8bae017a367c6e313151b1e0f88ba081bb1b2406e469f8f82381a33ac483165d196e7198d7682d705ac33a463b876a4912227c44f086e29aa31cc96111f107b60f68b9a8c474b1443e81908c1f0a1c975826e8c030a1c675826e8bc7247c3ad45d399c651fa2e0c251196a0b1c44388408b6b030c909920f2416109473545a1a41248048c1871f22a90f861e6838b07c1163680f94eb1fcd152e5228751148d145e1aa94c489fb06bc0db86fe82f3122c0bd81791fa90ff68bf920523ce482c1fe91b683f73e4c8a086c71fd906e60fd8087037107ee01b809f0e121c44974874b043e07ec8d644f9a6364c3c65243fba2220fec89944c1806e29da254d22729d644021a2c3451d0d072652c8a5b0392292a245d06f23d605dc7ff444181ce1102236c733036a4b0c4ab446184fa06d4399444199d61cc412e443989be0642192c91f058904fe09f81411ef907262e381c9279902360468c95064907260e781c881df098412f80ef26f10236490808d06490fee7f3912b0d3e00e4a3243f38a8618e474643d79c3a252c90943cfa4e244c43c08abc8763441c142925a850f0ec413cc279079e) (q (ReplayFast.packedGroup 6 0x192c32183bb0172064405582e1052a232431082dd13e604bc1cd857f025902ae01e802f0b66000c1e585bb0b5216e41e38355014a02e40c8864b0776190c32482cb003a2a24aa387cb0bf62a84061831b04660b7c36180ab01aa037426b810708650376088863081ab06441a284991465030eaa393690bf6064411f8dc325de0ce408140b98532551c05c831b065e188c04040b9803a0a64324823f06421b0c116859d05c50296017803d0b6616a402383310b720074688803d005e16cc001804705c20f2c197831b06aa188c04082df0b7620ac1988233078e11ac1c8838b028e18c41b3891b140e071451281fb051a410c82090350e3e40da01ec02f007a029411d80030172159c18d82e1055e0ea41fb40b9805e029411d80030ace0cc401e801d077a029411d802f066200f432788e105c2000c2b392cf0b7a199420f86af29c20cbc5ae87a106ce003c00983f70fd6246422a850b1d2e518420b40a5814a00f401780b9046e16c42d1856507ee344c2f48649003a01ac1ce8b5d0f424ae400880130186099c14a88c90c4215ac600837327060efc06a9587268206941778aff01ba03941c18f8b2206108407c40e583e653bc3a58fb5211e458c382813d11e503768af91052916495206ac107142e2812061c64905c6551c2fb86b48173190c324801d047e0ac4190943b0695029601780470b5a00f42d1801d0bd63442032d257249610b4845403d805e192c017803d0476000c5ae823308d60b842428e61028d00f6017864b007901861a48ca4807b00f4133802f008e17a42d882370b5a17ac035801d0c8a0b740308b5d0f420e2c15092b9001e083c316888304f6180c2838863035625ec0c48afe80c31214241803d005e011c2f485b10b5a01ac1658061052610540328191120a3b82032c397090a0b2c00e84b509da1394abb8189035632443e08373142e545a030c485090600bc3228267008e17a42d885eb08d60b2c0308065064e0dfc0d981ab2a5e25ec0c78a9280cb00bc02385df02722c8c0da8c1b26161d14378852505b20eca030c02f008e099c2f485b10b5a17ac16584b509ca3124032806106fd019625a8397003a01943e0849d0ad60dcc50b86f51b7501962d58061aa5e25ec1ec8b02807b00bc02385e90b4616c411b85ad0bd611ac171831f0c6a120c01e8b5d0716205a01ec01d0bd217ac1718cff0c6a0c7c1ee806b05960e5c689803d0a0e15541b9821c807b0c7c16481af02520bbc684803d25a2090c282403d89ca19b424e83ff159e285c030402f805e02e41aa83c7079616a42d985bb00ca159401e801d0c42232444b8515014a030caf186e50cae4ca423581c3034a035419c83450a95035613382971e860352061c5b30b76159400e823f110e030c0c88eef06720af41a2854b148a11cc4d440c3847e099c00e82970186044c7a180e501ab12b419c84d70c75030e3b78459041608c205cc02f0b5216cc0328565007a099c00e86211192225c2b580a50172578c37293290cae070c0d4846b0186072419c854b0952163437a81752089030e23586e52652070c47a95e30ad618841338297271e4e141cb83730672152c37984a90b1a1bd41e4817b225d02e600e8065007a00bc2d9823f0b5223242b585bb04ce02e414d80f50eba035437d80c281ab00f4032802f0b7616cc2d4801d119208fc05c829b01ea1d742b28621110e15ac133822b25b60f9c061c3390dea23e4888912b208a10ac35640b9803a159431088870c120a5c05c81050df608c4600860509423bbc19c810715fe2f3c06186a11a59030e2478bce81730824271402f80ca159401e8267003a189c01785eb046e168c11d85e911ae318c242856b01720e441c58b5d0f4218b4007801106be083c42480c303222c8c15c83e881874ae4276878d12fa1ecc50b8213101a030c90894ef21dd030e72c94ef215604ec7e340b98ad6121443286210c4e099c0be838f069e393c316938303fa4e9c1af94a500ae212436e802b017206445918aff0dbe53bc62b40b988d613b43c6897d0f66285c39f402f807a01943138565092a166405c80c306420cf401780d50f42003c06e86e30a3e1d1c678861c81bb01942b2803d0172030c01781910c4e53849778987068a28f206ac03d00ca02e4061802f0c4e0c8419e84951d260354371851f0e8e06a446785d481ab00f405c8065018600bc0c8862706420cf42b2826729c24bbc4c388fb14420d14353842f12aa26ba017c62706420cf414d84950b323a4c3108565003a03543d08013005e1b8c3a384a30cde174c275402faad60a6ca7084ed02da1984152802e81ab0a6c2cc858f29c23a4c00e80d50d9e1d1c20a88cf0baa06c44be820281ab088c133801d09da1394260816f0cc21224225898701aa06e4890875f219d030e14d8627092a16642b292cf29c208fc18d95e326b21b9432e833d09da23d400980f3267e1e8446a8115020e0a4205cc03d00ca189c24a829725ea02e4af193590dca23d40838950817300f40328627279e08fc190833d0651019601e8267003a0a8c14e80e701ba16ec2d985a90b72318432a8c4f115601943718483047e105407a80b90722103ca7c838b0a2e0f84255816f28fe1f942f6833903d616d406185cd0d022bc205cc01d007a0a7406e85b30546039c032823f01ea195424184150b52) (ReplayFast.packedGroup 6 0x1d3c98d820508860a941b14085a1de4544803921100df157401b81f70a121d1200fc01f0a8608d49f9401f81a208d4a5281ef00ea01bc06e8073019e02140148d130e824fcc2a085370c6a007c08987a32956529c01e80af028e045c148847108d60e4475a891d1dfe1f2a057c23d062e0a6c3f88cb1187d01be03a81ef00e603440678235294a021401493f30a6e07242a0801f0f4652aca5381fd007a08f415f81bf1066059c44f852f062e0bdc0b181690e5602bc19a8a6700de10dc90d40af815e47aa089c23500ea07bc03980d1019e5294042802927e614dc2a1863504ce007ca5594a7007a051c08b8291050e191c39587cb0cd618642dd80a1234d00f611c803c81572c345858b05039e2172025c25107e500f616580d1019e01cc03a801d009600f4310865529da0a7415194c509060944209403d80ea01cc1658139007a012c08e8267003a16e42d488970b76034411a87a3019e228c0b686550cae263467480ab004e33e4089829b001603ac096802882270a5c07182c3022505b600e807500e61e8c06880cf071e0e44241862d0d9222ac0b6829b0586104c723416d84ce007406880cf00e601d414b888d001604b60b18aff01e609d208ec01d04aa223c45186bb1aba4daa025c03d0b7216ec2d4801d02720b2c06880cf00e601d411e8805059a0c7c6bb8ee5010a11342e189f10fe24b44354804b0bce09643158c608097521403a89ed1b86070c100403d803a04e403a80730f460b2c06880cf047a012c470803d0aae159432a8c4f115653b4235838f07ce047440282cd0a5e179c35a411d803a0b2c068806704ce223c14e82a3298a039c36380f702de32c40b68083096a0474096823d101a07ec557412d847a0314a88870d220100f600e8075059608f4a70803c8097007409c82cb019e01d411e85a70b6e04b436c8e8f10fe23d4313861f0d1e072402585e3059904e600e8235059608f49f985370a8204e414685bc827301d400e807301a2033c1658235294a021401480831a261d049f985430a8214dc15294a70f4603144f885bb13f607d432a8c6107224b2c09c82f7022e098c14882870492058c6e18471220d0bde14e82a3298a0afc0b68cb083eb01d400e807301a2033c1658235294a0214014808327e614dc2a181c91a2607f43d1823d018a551c1338f670802191c1c992e719622bfc0579019220e368c92c4193805e4fba077c01d0c4e07d2050c1930142298c17b8a5281430be41818b5e812f0f1c9f74071982a2f7418294ea80db4334038806d1f3101c6101807080db02848a38097009e00c4062806d0e0e203c8d1855d2a7901c68be91a300e246448c4827d01de3e647f98cf9006e367c8cd40efa2fa462413e91a30142451c0629317012f01748cd4071a34603bc7cc8ff30ac632943cf874d018a566c66f807104ce001c04b816f01f6020482f40ef864a3fcc2b18ca50f3e1d348d180cf01a2389c1d1892b20be099c3cb40a18142468c07792f1232102867cc91a30062013406285730aba0282077c1fd01de0ca48d240efa33a33e40688043295a4b9c8cf851d2342140c45280ee8653451c8c48ff30fc21d14378890d23450c96101917c846f439411b914b23aa477c1928fa1009a3ff40638e5a864b439419280371ff90c96158826f046e452c8ef857329de439216bc0c71a1508de11b82d7046a00bc14e826f159908de16b8237046a08cc0234311805e01fa16bd1df05ae3e849f9856b21ca157415891bb238a507445342d7a3be439430682d685b31574480840685af344c8e742bd99be001c35e42b98b66000a158ca1d040600ba154c2a906120c1c56542a994660c1451c429186224e72019c033047d02ee05d93dc8487090c202428d8db23b74747427b803a04b2005c1d700ea01cc0054243805e090c34d888a848700742db85a70b62090c0018e8e848716ec5ae8243005e0644ab58118848716ec9f74231aa7e232a031c063290d08be01b8dff18e108561fb835a82570854095421d82ae124a095c47f06e204ac27083e6842b0dc435986c108fe250a106cb0313860b4c567420b84163d6487990eb1fc24304878881f10cd082e8fb91b5229e47c422291f48227104c0894203847201aa100ca3315a626e456a8ad701fa0fe484441fb839e051439787f70a220db43698b4e83db161c5c841eb8db223342d2865283b3158427341c5800a347c6d2940d1c35070e133860e83774b548fc9217083a486a0dccd51076d03ce07986e681e303c439241b589aa52420d8c02f02b506a658f8b15097a2c62087c67715c104360eb818f021a043c0b6417d92d2143208cc1d7023105ce2b38002814302842c4416d9bfa0e020b1c4e913e213b20a4ce2b0401051e32a8a4d0c5504d68e9920f04d20ed2097c2a715bd04b634d869882534a8c7e29289262e44ba057c44f18aa0e545aa8c8318ca320447b85c7015d048e2b48350822b00741544111803a199c74541059ee208c437d8ef8815315ec1c4404b809602a2081c371094903e627295772aea114471140f58b2e198a079c48f10762d32077c10709fa5742072c38b07c5037631a8324804f1ac401340d58d964912061c20d111102e6177955b130102ae0918c00814b084463e93611c8500f62e1952a805f029401e802f0b66000c1aa83cb0b7616a42dc82cb003a))))) (q (q (q (ReplayFast.packedGroup 6 0x5682019c2cb1b8a001418e81ab03660c6c0198e991bae00fc0fb87430e961d943ce806f29ca3ccc70787ed1e9e53b42e4869b1b1e0624215833480df09f471a82cb16ae395c39482a705ce14cc123403380de0b2c062803316ae07f418d812f01560a6c40240aba74a53b405586e8825f0b2c019831d063e53b42fd8e4f04c901be165831d0d921adc0d5831f0d8a0c3409794ed29a617ec31392d31e2e07ec5ab806f1b5107ee18e831b15fd04be09781fa80672d5c0fe8321063600ca0fdc31f0636251a097c2cb29da0b2c18f831b059a07ec6648cd119960b9c5ab831d063e04ba112c31b00d508763e78dbe841b1a4434b835e84171144a91420590f60d342ad90f68403344c75c41fb80160a6c0fac0ab164907ae02b88ed00164e920eac3a71401024e11e89ce80f3114403c408b8676022c98c4079892e008403c400d812601a40064113822615bc21f8427255501de0058076839f08f4001403b87821e8400880130cf9002601d957d298e00243a541c9897e08720e2c00b1d4d05e62618178803f16ec00f41c380b6200a0dfc00b1b6105ce2d6817283770c7c1d041a3896a0df2012c025056506562298d08831f159477f418789ba39520c2c4d9107105fe37186b482f3073c239836c82db10947bf416985522c3c56e83031491059e0bc848b201605d483d41019d8626e200fc5b10052000c2db93b305962c440178243047228f45918101005e090c51e89c310122c9c298869b003d00a6588802f048608e40058167005228f4591839d02032c0c23583b91cee2c9a014c02f0472059c121800b018a16dc9d9802907161c8c9bc958f1ad641bc0808b22805300bc005802882cf083418b952a805300742d885b70b4e54a40144163847608e44b98c1302b64d640bf8163096a4d64608816714f60ccc41c8c150972303a0b3d359182213146054163a6b2304436981d30a261fe440a8c1f04662d4a0b0c23d2a15057611e800b2a15051e4e489c7139627444d4845d137d04e64fe892307e227fa096c5b3162104765f183f117c9045e08b91310ab6444208bc55d0ac649c2089c56f0bb904162ad82bc80e7413403993eb213901ce7ef80731f0e02a40398f8706ba0f2c85e8105214a42fc826855d212205ec117410580e63e1c075c567078e1d62039d061217e4134203874b0e223f7c85680c700e5038e0638bec81bb3dc437d95bd020902be35c86c10e5502ae188856501ba4b44020800b106a075c9bb85c90582063c0d9807d00b24b14057801d0472038c73180ab0c420b32071c0dd25a20104005883503ae4ddc2e482c1031e05840d987a9015e0aaca9580aa81bb02bc00e8041030a061c05982310016564c03e87a9022e13fc02c8267000a090c2b287f1093502ce11e8310815f02a409140aba5a24b1400e804101564eac0ed940f29262e1c29080e3037e25e4359815d067a15b415540aba5a202ac05492d10082564c03e807f106a0164059815f02c21724a5a81170376099c10540ab808225e4054959300fa01fcab88487022e02cc23486211c4902a6005802e811f00e43814085896a1cf45a3408381063e2487b90e90fae4302041c227157a3e9441f914e80eb44bc7ac926e807b08f405589be803f16dc2d3801d07d9002e101803d018a002c00f8cf92406400c87593f122f5007e01e80c5003e403487b91fb10f61e7c389918500e700dca86401f810a00f406880cf00ea007c7fb8fe12002023ca75401f807a031400f90e90072156c1a6879f0e265434863401f818a4fc401e93eb22f1002e042801f007a03140058fef22ae43048a4914d228a09c40438da28017021401e807300ea019c0058082811f347c133827710fa3f52041cfe11fee08f411c801d1ffe3fc405c82e704e22bf44de8af31592162c0e6889905361e2c07b94728017021401e80c5001646e486c93f122e500a64c68a9e801700f406880cf00e601d4062801d0016431c70d918522ee09c46d18e67010605d401480e320b5002e01e80c5001647b49f890e680170b9c00e8085007a21140398075046a08e405c8abb063200f4033823d15fa2aec4de8af3044a162c0e688990f161e3c39781a3028605c407b800b146d02160428cf9071e07c400f803d01a2033c0398075018a023c11a8239038a03ac0148bdb0d4a02440d784cb01520dc42a683e50d821acc35d867f0bc209742fd80af186a1a72057c16301b902a60578d7701520b1a057c5e129c6150c2ff84650711023e06880cf018a00f40428cf900ea01cc0e281f101d600a404781bf015e4f9422f838f079214744f882390b7632c406e92cb0cad037657f82b517fe47aa057c0d1019e031401e808519f201d403981c503e203ac014808f0b3608f411c80af0b7a090c9bc958f0f7502be042838f0aca1952042c07500e600f400f80af0722021406880dd07960f1c28e85a103e219549b5898d0b864b4c651862d117207ac26b40dd80ea01cc01e801f198a02be04281f101a2033c06281c501d600a405781f101d600a4062811301ba0a9408e844306c6266c04781d529e223c208ec113023a43dc87590c10ab613e208ec22710f606544944113a3f643a49f8917881bb037487b90eb2182156c10286fd19490376113887b032a1e548a284bb22f502be7f090031fe23fbc800871f10f640143ca808f0dda) (ReplayFast.packedGroup 6 0x13c454d8aab06e21dec4da87a1008621344178aa3047603fc3d5874d2b36212a019c0010ad213dc27984f509e200cc1aa95cf153621dc5568aab075a0de44ca403389ee13cc2788a7d150611ec5404015879600042b4885109ee1d9c027836b002600540218739109a04f423b87e70bf200cca918103140501e6000856910a213dc278819100f21d9c027836b002600540218739109a04f423b87e70bf200cc4cf95230bea040c50a4079800215a427b84f309ea13c46e383c509b2137c1aa891318de323440e80bb081a040a027c001295a213442880c9105e212c3bd855d009e32743258844805b20040008079109e048c4c7838b109a212c39c802d29f2211c417808f010205bc03d94d70fdd023e00084f509e2099c14c81f9108a1d2c0a087df08f901e63bd8001109e4f3c4258ddf0f4a1ec403c407b800213cc27884cd099e106c33c8a890fcd01e61e38dd90fd10006400811b0f0e0264123808f005e4fbc417800100f21f843a5879d0e864bb4279853f109e21441d5843514220cfc3f4884d0fce166c03d8a0e80f31e1c047802f27de20bc3f0874b0f3a1d0c2b0807880031f843a5879d0e861584017800100f3213c62d92ed0dda10a429f87390fce0eac3f4859b141e01e403d877b04762132000c001086a213a000c0f70fc21d2c3ef84f509e2213c23c87e10e861f1c6aa87490eee201c3a5879d25d20a2c01b8561000206640cf81a1066e28442d794bb0a5214cc29f808726de0334180814327fe086a066d2e9006e079c00086ab033a06640cf81a1010e087c9b7830105f6086c06687190e2a03843b086eb045207fc16a408f805e1e1c9f788010a7e20bc08d8847109e021c2b0808e848f200429f882f023600dc3f087430e964bb43888dd9194e1fa41e4884681331e1c04c823d0006091a04cc0c5100214fc417811b010e1584145821b013205ec42894f9108d091e4178001109e0c2c4c2884a811f10ec0bd808e848b120437188c4847713dc27a9602846f1c8c048405180a20b32044c635112501b6043808900d9044e7d293eb1f11019604b85fd00c903ee3c295ba80e703ec08990b100e505b67e7807302da3e0a07dc1130bba01cc21290ae815f03ec04b4005800a02ba086c005021903c600280f081eb001407a4231800a0cf2046c0050119029600280a4845f00141ac4195800a0652113c00518810896002890e843b001455941fb800a2fc20fbc0051a0507ce002890683d3001431241e5800a1caa0e0c0050b2d06f600286c28367001413541ab800a07020c6c22d2abd036e0e680da8317344ca6187be818715f40614131847a04b6017812c825f08f401785ad0b660d6a084c02f01d7533400140e382e616f206cc55d0bb1035e0028ebc81573bc430d4097812e04c48434097a11e40f42ae8fd7006e417484380972102010c6f1908303ee1d0c97680eb2a6e421204bd08f207a15747eb905d010e516406283108117073c017406f84fa09a413f90388077002c9bf402b800a1a6c19e4005800a00eca6681ab0366022c0c6808b005600ec002831d0d6e0c7c362831b01560794a76856900de1ed407980130c4e187c13282cd1c7236947398d63012e3332055c0d7011636246e8802b000a0c7435b831f0d8a0794a76862719ee02ac30f825e81af0c7418d8aff1d29022e015803b000a048ca76406f8d6e118a015c03b000a00ac03794c9000a00ec09181ab03663434a66857703164cbc10e893480df01bc01594b9000a00ec09194c919fa540465c8ccb1966157413b930b0e961c4466480050076048c65c80870f363342037c02b2972001401d836b0796001401d836b00de101c3a587110062048c0558d071b12022c6b982451ac902ae002803b06d601bc203874b0e2200c404b8e531a3605dca688e18812f101c3a187c7007600141b58097078e00142b4803b1a8e1ed400986bf036634c4258899f1a76109c411409781ae09dc203874b0e4e1574002803b0ad21ed4009836b00622d5c02686bf03660e7c0458f01096205dc4cf8109084e3bd2045c3c7000901be01880050076048c6c78e571a9a09dc0f9874b0e2201bc7a7817729a238d2037c3cb000900ae015803b2b8e0012015c00516ae00ac021812f0bbe01bc6868cbf1bba375c0718dbe80df04bc002803b012e00ac0028043008a177c04581bd0f6601ba045cb571a0e363c65c807301c635e2037c0ab000a010c0158b5700de022c13b80d726161d143789543000a010c5ab8d4d19fa3c1c026839e815715746fd408b96ae346c6658e57046e038c724406f800a010c009800f00762d5c18e831f29ca0974132806f04ce150c0558385009a022c78382d91d9d022e5ab839f01b238b476c871f1e2101be0028045008600ac5ab81e91966354c6a68d071a62345c69d855900de16542f7808a825f00140219528815700141ab8cec80df035c06c8d1b29ca34ea01dc06f00ce00ea037c06f0152339a037c00500de0e3401d406f80de02a466d406f80de02a4664406f837a1b241f38b570e3e01bc0028567078e1be4ac0406f8152338201dd32f005d00ce1e2803a800b00cc0378f1f006601bc0028dbf104a2d5a037c30d000a2d5c16b80c7020a375a019c00516ae00cc03780030bbe02ac67e8831196502ae0028033044a01be6d28e731a3e00fcac1874b0f3a)) (q (ReplayFast.packedGroup 6 0x1f40838dd315fe03cc3c9803c81af002c11e80030c962a2420782390c8619240718617004a0b8a031c53b00c502ae07394768153225c32b409980161c8a02bcb0f16864e5c1e98aff02d2217c578404f847212d42748057009e02641d687da81332ccc51f8b2d160a2714183947c809f37dc02740578da608e477781070a221fdc3ff87d30f0a02641d6805681332ccc36d8a3e80af08e402b8f2710d60d940e286c10d761c8c9bf84b3082a0da41648aff27aa043a016c1c90d460262012c03b00160e741a980fb05ba18d41648025137600b4acb4025807618d4164800b073a0d5407d82dd004a21842e8835307361b6408080a904b6035c05b80aa820316a455b40a980762184005839d06aa02c40df86d901f6192431a82dd004a0b242e882390e460d4c1cd8415059601946e18d970ce602a41bd855480cb019470a40d78472006c5098257071215ac08c8dc3020e035a07dc00b073601746d640d79f6244144779254819b1a1c07d88368173479c7d191e522ee47b406691e281675814040409988de0262054c01d0bcd02260868cc680fb007405c406384ce180202bc3ad017d014e0548a1d00ae01fc11c823d0f52019c235805300c60a8c07b804103d602244e08b1d16024edc29e406380fe033c06895930f52018c02081f303d602249bb81010235018e1438acc80a702a450e805700a60a1c1518acc80a7014c9be4057a95a159402b82b100c602a4059958d00fe08f411c823501a207d432386410d9e14840e082310792137c1f281c501ae06cc133856b0b0201f40148df7025101f6133807f0472031403e818d15fe04f434f8526831b3b7c9db407d84ce01fc11c8df7018a01f4884806d024502ce34d84db00fd018e32380570152063435c86bb003a02cc2fb88a30b0225e403182b100fe034406785f7090e551c4b78d77053614e40fd418d8152018ca5682b100ae159400e80b30b521ea403f9593112e08e40d5895b031a07d414d85fb0cde099424682ab1d5e13a20c6d5931e5a061e178811a8167018c059823080c716ec0c940578152063432381bd0aca07bc32081c10aaa15fc031869b0c56192c02b8077002607aca56807f047a08d406880cf0f5e083c0dd8849030e121a031c05700ee004c0c681ef295a02a403f8a1d047a017411a87bf27e6083c2a0818f1d260f34323870f032a018c243419381522c420afcb91060e50cc342407b82be09341774023804608f40c940238ace01ec9f785670016007c39192cf081e15345ae8cc7147a03842769511068900860118021002202c40058236839f0a0c13e8096818f53e4063407590e201d20d0c1bd2a8d067e3718c50833b384c3bf403f833a00fc01b901e833b258c888419b8dc631820ccc8e9079905de3df815c82b318d49b58d5e80c3131c03040e38382038a0a1cd1318fa0f9a0a0c8b1163d04f68099101248e4fc48c54137868a28ea095c5711da904a687391ed11c6453203ed01b1ffe3f8c807803f025240741428d4500fa53bc21490110ad6184c80a4129a95a403c9f58fe2824f025c8d3828304da436a08dcacd16022b8c0ac8af480fb0a146cf407780ee01f2063c02f018e0ae400e800b047a103c06383550ace1c8c11c85a9046a526404086e907ea4f6c7a180b90e1e046a091cda32b2a463a08dcd8d04ce002c06284d702360e2c16e8129041e2bfc365411b83aa173a063c23d0c7d02b60408d1d005101860cd81370159010e8049181010e43cc01b80c71f52483490e855d022647a4021807d00b2015c8ff91530e3e560c903874b1cbe1e74ad091f68087031c7d48043008247dc014817500c1031e90e9009241a031c87993f12301044e017921d21e6002c7d480c50aba35f441f91ff00ba454a084c13d0225040e7048081012d040612e873104c103d6080809681c339dc01740719e8610541504029a0ea3f5403880291ee501c683e903b0aba134c82d4029815200a406f907080533f5482d8087207600dc83e855d20de00a4030820529d6059c3ca82fd07924ba49ad907280530d748388163005240ec038906e81bf02a4ab440cd9ab60f4417587a4819311ac32a40bb88de049a05ac109105502660908dee811f2b2c1e98ad880f700bc1ad407983a6217202ac20d0f95014e0298055045d013e58d8b010aea4e5a01cc23d016e02d40d9403385421cb4171402d8472073c14a86d90c960b8c15d85690bf607c434785bb01ea085200ac35f265500060009426800f1cec000c4f500661f9c2798015000200b4428800708920ba406f84030f921f643e8876d0be6046c278803908ea1ce2019c0070066212a00ac02d000e046c000885108920ba400a84f309ea037c2f9841d08121ce43e8876d00730004325884504d2092c173853e800f046c0038847002a200401c84f309e205ec26687ef0e26329c29f40078236211c400817b002a108c3f3842f0e7200b442880010bf253043bd882f002a200427b84f50ac621ec0308795000e1e42016c84b005a1f9c00a880109e613c42ad8033108e10f40bb849f18b500ce00a855b0002200401984910fd100ce1e4859b141e0084392402dac12005601688010002213c4288079002a211c0bb803306d620044238177006613dc27a804f00f62a5c23f83ba80f72004423817709ea04ac546404f82ee00042b484f709ea) (q (ReplayFast.packedGroup 6 0xe2006c03d139e2cec0168959039620a43c787fb02f22d2c3c488110f161f4c8f584d5168e1cf4304824501762d02003cb3b007a00ec5a5800d000e291c4e795e328fa2c3201dc00d000e291c01e802d12b2116c58686d100762bf432f8045009e0b2c31a80490c12033202bc4df1651013e01e865f08b62c34368802d12b2273c0e588290f122044343860905ba067a024c6e30ca1011601e8b3b097a2e1c5a3403b800e01ec523400d800e291c01e800d161a0bec57e807b007300f40068b0d167634d401c8b4b1a2a230201cc007148e049458e400d800e578c5234007807a00b44ac89cf03962cec006830706022c3457e803304660b6c5a58d15158a2bbc0bc8319014e047c3fc87ff000e0dbc38d814f02e20b843728b470fba00ec1b48b1d1cc20ce412988f5075a05aa006c03d167613244e780fd02de099c0168959039622b445480970dd20fd401c8033169634540bc8e650d121fdc3fa8afd0e5e1cd4342814d27ea01840a98151012a2d1c0a2836900d2003436387530f3e01148848a2921f500e64e78b3b007a2c3401c8afd02be055c7c08b46807300f44e78b3b00722c3201ecb4f0b762ca201dc02d12b208cc0658ac4806705bc6478adb139e00cc5a78309020500ce0f08b28805b00b411c8b0c805f20ac5a5402d967600b401d8b4a805b0c8c04986d708e600bc16582d31a6a2b6c0198a47265a3d9457e87f70fe6384c3e987e3005a2d02019c093005e0b4c56d8323006634d416584730a02073400e81d704862d3c6fc87ff0f0a227406993d100160bec2438e1315f900be01e84c3098a12dc017403d8d06024a016c09302421b5c1918927265a00b47188adb15fa2d1c45d8d3480772cec0ef86e30126148459493e1286e13445238b4f168e055c0af403982aa057a019c32301260b2c1698d3515b618d46548b4f0066130c59d40338a0234541918043272e0b4c69a82fb15b6056457e402f969e291c2a38b46804b18bc303401b802a00ba00cc567002a0d8200bc70f2a1500560058015002e16ec2d485b90472007401d872300321d6c00d80e1004a00cc45181150bf61bbc32a846b071600e40eb80890882062201cc23d018a03cc57f813d1a7e2f3c13a83eb009d00ce2a18032804b038400b800b047200642dc85bb072e0f2c1e3888b004900ce11c800b0e4600ec1bb8373020e00f4019825f011203cc5e78aff272d00ce0058723047a3e0417a936b189e0e2c315806304ce02245ff8bcf09d223ec16883d280431f9412f401b81c2005400b8239003200742dc85a900761d6c00d85bb0042041c019829d04de0b34569808f15ba130c56c4033802e002c00a8019047200742dc85a900761d6c0108107112e150c11a85bb047a17dc2fc8621059a044c32381e5044a00e4085804906ea0f6c07280ed0a9e0662010c67500c9006e00b800b003a228c39182ef002a16e42d4803b00321d6c11a82390b7608f4062801b0fca022414d86090cea2bfc07b80e1020e06e477780f30d42015a00dc2cd0f960f3c09f8ac915723ffc8bb90e70432048a00cc01700161c8c11a82390b760054010805d07360e5c23583cb078e222c00c8211041e07dc2a1801b0dd2077c03682ef053600ca036c723047a03143ae8261095a099c26b8551007a2f3c70283d28033005c005805d072e0f2c4458355078e1c8c01d801d0b7216a400a8d2527b6006471d824f114602c404880c28033005c02e801900160e5c1e5888b06aa00542dc803b0b5234949ed83c70b76008411c823d018a370c01980b90bf604f413c80e11d5100ceaa38dc3079e03d200cc01700160e5c1e5888b06aa00542dc803b0b5234949ed87230b76212412c82f52a8e313a00bc0230032002c11e8397073a007411886950d1e169c0f4801680330054005823d003208e400f85671d262d7408c828705461c8c08a8dc301e9006611e803300da038400a951106160062036c01500cb120c32a4063818a1ab40414019806608f40058015072e007c749839d01c2544447083890032006c627958101f24e0c4c98074806708f400f88e1002a0264019806529c2018c6278acf05ea1f92032c01511561532024c00b047a3c9c20783968067005400f800b1b5a0086005823d017e103c44240158116008c005823d011600841cd846b002a103c063807d02e60b2c062823902320f2c39182352572038401280331f020c9c17784d7056e078c107806d013601243858701062a57d40b64033801608f40458021073601f400a80c7047205cc20781190796038401284830c9a08d4391835500660b8c0528071095900ce16e82b71b860d9c2388dc0804b002c391803315fe0092019c2f50f9a0452012c0f301a90086045823d002a031c207800b003a01f40b982cb0716038405085a9047204641e583550e46008402e8025112e1abc01982f50eba2804032807306690286011808a802b022c00e807d02e6169c00a838b0ce10056005823d011601f43919379046a169c11c82430b7600740b98b5d0f42003c36c80e1112e028400a820f03161a4c3348317056e23541b3817c8143007411380a119f6025a03ec00b00fa192c1cd407d80fa022c00e868f0d2a0e2c0f48e8480fb035c14c800b047a022c08c840f052a00742b282cb0c86192c0708621043a192417080e30736167c1bb837b06aa) (ReplayFast.packedGroup 6 0x64101800f006900f60cf93b6806b313c0bf40198042002c101800f115605dc32a897900324dec1518e168033080c00786550042057400c800b2b1a564c101800f115615340bb8979162200fc38b8b14801f014c010800f0ba20572007c03500165634ac98235040202dc00785f90b72228c246805f25b21062007c00b26f6011c101804f001e010401e400f801e002c9bd80b704060e1c1d6804d0ba2080c00580571a66010a02bc00b29ba15ec1018a4d1a664edc70b8b1b160206740a082f3272d013e03b8059009b26343df40478016532201fc6130416114429b8060807b002c98093b702922c5201bc93507e22a1201ac00b1621008e51d8af5163e07b4580400580460012004c5cb26620caa002c12f0036533401b801b0006001414f803d032200240b280348013037c00d8191006e000c002829f007a00d44158003032229444ae894f02ce14d47af8133017a025c2b083990276002201bc01b081e000c002829f007a008401b89ad25de15342eb82390d761b041788e8d023500de00d94cd0e1d001600d8004806b0d145194005800a000c14d85e90bd606f42d89546800b000c14d93ef0b762a242b383c7299a001400e87cb154218ac2fb8191007a0bc401a8165105600fc01b403583220d1401a8a5d14aa295c25e8134800b159c00183610e464dfc14d82ef008e001416280030472046a023c56706c21c8c9f782ef00060a6ca6689ef26fe00f427782390b7611c46e1805123d500f6001803d024e01bc014828904e6436201fc1651a3a58145b840238b76008a017d47b005d00ee0b080218042000401f80c500764fac00081051fcd00ee010804d2261008600a94cd002a00fc0338239068e00ec165802113de1c3c69c846b1a3100ee01f8067002a0d1c0108239046a27bc11e8007068a011c5188a391352171c0e6803b0e1e380c07780f2807f00fc00a8021018a013c7be8f6900ae3e3c73381751f5d015e7e3804f807e0054ab48000807f013c01f805680c33efc24383af0335015e00a8a1d00a6195201fc04f002a28740fa8347007e045c06880cf018a015c9f58fe7208a05d404e4057868e031480991010a8a025c0c1818108560d1491d80f1248100ee06290070076077473390ee809f4fac7c7404da7d6000201dc03b0051011e90783451b7a26a201bcdc3012d00866918001a326489c00191f3222209f402692730ac2000433c92710dee07643a2852d1015000680f9111009a49cc2b0800323e609f47558037010e1f843a1874b0e921d149748711100e1ddc378802126de4dcc29585330b22164c93886150b0a1b3400085e510261d8404f950d060e20b415682d480430084172801b2222013493987e10e961c440438037013e05bc223402185ca0b9c8e480472222013493987e10e961c4401b804f00420f2402b402180060082027c2e500064d6417391c9008e444402692730fc21d2c388874325da00dc931804f0043238447f8020809f021c04f931102de12240cc4047a222013493987e10e8a1bc401b85610bbe49c402385850ae6215c8b2404d800647cc888827d24e2045c37b87430e8a4ba4378901f009a4dbc29585832222407c026804f000647cc13e92710dee1d0c974822124c600fc3a587110aca1fc402bcca724dd013e888800323e609f493886f70e921e0c33c869b061e05ec937404da03e021c888800323e609f493886f70e961c4417282e7239217243cd9092808f497c0959270807b159c00d83508077401c0ba91e6806344047d7915d248e00c402680d8806b025c809923b248a00d492040038262000c00d803d0076533432583ba807704c401e803b016a011a024c01b1621011668e8096807b00f4022803b036100f6022803d000e00ec165801b009e2c6c4a680491626074c2e2823310362c02027c01b05720f1c022803b25de01260038b1b129a2afc2dd85c7163e31b425c823f1b2a061458c4045807604b201ec01b162200ec2d9820680770b2c11e8015007608e401e806b00060f2c2dd8723293201143048b01163e28ec6ca868a808b00f411c806b047a000c1e58723293216ec1e3803b008a08e403580c50e4604f40b48aff04ce0bbc2a88293094e068a022c015047200ec01e806b047a000c1e58723293216ec1e38173047201ac1a8801d0e4608f40628d95008a05a40a58aff0fba167a022c28f231a441caca9018807700ec387403d802a08f40ad403b802a08f40754039861202ba019cb13129a0fbc58e402f841e016c0a1402d9a264b6c7b8865b2601003637280a8800f2cec4e7803d000e2b6c0168aef023e0b3c73a8b4b007200f44e78b3b005a2bbc08f800715b60b3c73a8b4b001a2c340198a4700ae0034586803d139e2cec0168aef023e001c56d82cf1cea00ba006c03d139e2cec0168aef023e001c56d82cf1cea2d2c07f83230da2012448182e3148e11aca4984b5001900b659d89cf007a001c56d8045161a0124523802d0076121458e404985a61844264868a807700b437189cf007a001c56d8045161a52043c4881100762cec3089493036a0212022c02d05be4d6201dc02d007a001c56d803986120bfc5238afd07be2ca2016c03d1676001c56d89cf169605e43ff878529022c34016830908ce291a016c9cf007a001c56d8b3b02f21ffc3c29481161a119c0814007800e)))) (q (q (ReplayFast.packedGroup 5 0x6c4158521034e076c056804780060142021c00326b100c600192be804f000c95f800d026211ac0134029801a11ac098800700662dec03c8b72804f001c568803100f22b62009c1310069003602980030026159402485a90019004e00f800326d6009c009801b030d009e024801300064c342b2801b0b52011c6928f71035e069c0db8029003604c400195b1005a009c4c683e72a16065c10940298aca004c00185a9009e011a013c53b0a860452009c02700263cb402940138036004cae380e70006006c01680270abe270402181090051009e00d8026809f04c4027803e804f009c029c0030ca9009e0248131000617ec9b5898d0d6a1e9c01f804f1aee009c06e8034809f082401a401980920f245ca40178032005a004c0091505003e08e800e805f4b6c017404d809a013c87a827f220d013e144828323d5013682581cf005100de4a780208013002401b404b801204e200ec0092b85003600e800c808f0074346404580120592020c009040d00fe00e88a2807b007444b403b803a123201ac009047d00ce004895c806300244a24015801225da007c00912d9002e4bf8009800608e400a800f00160024085803a801300c400480ac8063002470b400f801e077c00586e3108608d46c8805b0386085c0048054801f08e40188e770ee2002c6c893b71622028ca008ec52c0a003a018c63500164dfc163402d801601fa011c8e50159008604080448033002400c8131047e006c098800326b2081c0104019845a08ac11980090092006c001801d0b7216a400c83e70afe4b6c0168d051c6d006600d81310f5a16ec098800700362c04589894d00660bcc07481d10b8a01ec9db881a802f002400d80170262006411f802180064d6400d8131000e007455f894d1636171c0e993cd08d6058c2dc85a900190066004801b002e08cc11180310df6006c0988003000e2c04589894d03a2171440d80ef276e03a403d82f2802f04c4001820726b208fc37d80328013000c004400f828e2bac5808a3b163e0c4c58c40098032002c9bf87230112003c0fe805d0af21efc00a8235047208f40038b11160228ec55f8b130b7603a40e386d50011003e00a80190a8214dc007823900164dfc3918089004208f400e875b162216ec9db80230796103c2cf8016804737dc3dd4019801e007400a88a31621003e2a1800b0006003c39187dd0a7608e49bf80890c420a740888241002a008a007c00300161c8c3ee8549046a08e49bf8089047a012c00a827b17e62bfc9db87ba80170064005937b0406003c033823d007a001c4e08b010daa0734196878b0e5e00d457180c901b500d6101800f1156) (ReplayFast.packedGroup 4 0xc0008007155215942ed803b0d7611ac0989369006a148c3de81a501e6310c04080190099001e0068647034100160028043000a04c40018045000e002c3de8081009600e40044005800a04c40204005800a04c437182af27c200da002c00f000a2dd45f0800313f20b4c0564005801e00540988007000a20f4007c0010262003c0198b7f008a2dc45b381d108f62de425e84111ef1003e00782ed0041003e0988007000a003c0088611001730dc1f8800a802304c4002804b05a6000c8f78305163d0016000800d0262000cb0286e30902076c7498bb31156067c04695b480030004098801b16220074a8580032c0a010c0114001800a006c0008131000e004431b803316e600a40218b670aa62dc400f8439129d004600d83d5032204da002c0050006000400d8449061600a400084490022110404040118006067a002c0010036000c00280490b7216ecacb830b0051001600080ab25d6004404081312756076c0d68b8705562382000c03100362dd401386e3005614840ed8081000a000c0d3882b0002011c708402b801a006ca6680270a32000400182450dc600c4015808126b22ecca44819f0cb20f5a015d4cd00062dd42918e171c210006018802700360034098804f299a00ac527800101662dd4a75886c809f009c00680030c8e)) (q (ReplayFast.packedGroup 2 0x313c0048049000216a42dc803d0ca21b94005800f28f615fc01f800d0eea00940178259000a11ac0408dc3050e26da007c007000601242d485b9007a19443728012801704c437d80348013002400086fb0086004a004c00d09023dc40218001026251ec01a4007800204c400385db0012010c01a4009801a) (q (ReplayFast.packedGroup 1 0x12400180071156003c0608be9002216a42dc803d0ca21b94005800d28f6313c515857f007e1dd4012802f04b2001423589d703520a02008c0070006) (ReplayFast.packedGroup 0 0x3e000400d802d002d000600d80010012)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok33661 : (runProg 6 (evenMask 217) (s33661,get4 s33661 0) p33661).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H1_R1_H3_R1_H1_R1_H3_R1_H1_R1.H3 := by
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
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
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
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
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
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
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
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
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
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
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
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z578 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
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
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z685 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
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
  have Z734 := (m.upC 14 0 [12, 46] (by decide))
  have Z737 := (m.upC 14 0 [10, 46] (by decide))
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
  have Z755 := (m.upC 14 1 [6, 46] (by decide))
  have Z757 := (m.lowC 14 1 [15, 12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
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
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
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
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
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
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1318 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1324 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1350 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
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
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1416 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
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
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1887 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1891 := (m.upC 36 0 [44, 52, 4] (by decide))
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
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1958 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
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
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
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
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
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
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2301 := (m.upC 44 0 [45, 40, 60] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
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
  have Z2369 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2372 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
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
  have Z2399 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2400 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2468 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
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
  have Z2543 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2549 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2550 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2572 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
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
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2718 := (m.upC 52 0 [48, 60, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2731 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2743 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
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
  have Z2876 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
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
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2982 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2983 := (m.upC 57 0 [61, 49, 25] (by decide))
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
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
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
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3138 := (m.upC 60 0 [62, 52, 44] (by decide))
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
  have Z3183 := (m.upC 61 0 [60, 57, 45] (by decide))
  have Z3189 := (m.upC 61 0 [63, 57, 45] (by decide))
  have Z3190 := (m.upC 61 0 [63, 57, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3202 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3217 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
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
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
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
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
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
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3405 := (m.bitC 8 2 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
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
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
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
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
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
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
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
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3984 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4108 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4132 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4136 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4200 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4204 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4208 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4210 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4212 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4218 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4220 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4222 := (m.poolC true [19, 38] [16] 1 0 (by decide))
  have Z4224 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4226 := (m.poolC true [19, 41] [16] 1 0 (by decide))
  have Z4228 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [19, 44] [16] 1 0 (by decide))
  have Z4236 := (m.poolC true [19, 44] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4240 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4241 := (m.poolC true [19, 55] [16] 0 0 (by decide))
  have Z4242 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4243 := (m.poolC true [19, 55] [32] 0 0 (by decide))
  have Z4244 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4252 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4320 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4324 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4336 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4372 := (m.poolC true [25, 26] [32] 0 1 (by decide))
  have Z4376 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4378 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4388 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4420 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4478 := (m.poolC true [28, 37] [16] 1 0 (by decide))
  have Z4494 := (m.poolC true [28, 44] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4534 := (m.poolC true [31, 44] [16] 1 0 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4554 := (m.poolC true [35, 37] [16] 1 0 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [35, 44] [16] 1 0 (by decide))
  have Z4574 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4593 := (m.poolC true [37, 41] [16] 0 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4598 := (m.poolC true [37, 42] [16] 1 0 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [37, 44] [32] 0 1 (by decide))
  have Z4606 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4608 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4621 := (m.poolC true [38, 41] [16] 0 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4653 := (m.poolC true [41, 44] [16] 0 0 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4657 := (m.poolC true [41, 47] [16] 0 0 (by decide))
  have Z4658 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4660 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [44, 47] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 44] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 44] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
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
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [19, 44, 61] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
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
  have Z5548 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 44] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 44, 61] [] 0 0 (by decide))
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
  have Z5763 := (m.poolC true [35, 38, 44] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 44, 61] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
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
  have Z5808 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5875 := (m.poolC false [3] [30, 46] 1 0 (by decide))
  have Z5890 := (m.poolC false [18] [30, 46] 0 1 (by decide))
  have Z5914 := (m.poolC false [33] [30, 46] 0 1 (by decide))
  have Z5915 := (m.poolC false [33] [30, 46] 1 0 (by decide))
  have Z5918 := (m.poolC false [34] [30, 46] 0 1 (by decide))
  have Z5922 := (m.poolC false [36] [30, 46] 0 1 (by decide))
  have Z5926 := (m.poolC false [39] [30, 46] 0 1 (by decide))
  have Z5931 := (m.poolC false [40] [30, 46] 1 0 (by decide))
  have Z5935 := (m.poolC false [43] [30, 46] 1 0 (by decide))
  have Z5942 := (m.poolC false [51] [30, 46] 0 1 (by decide))
  have Z5943 := (m.poolC false [51] [30, 46] 1 0 (by decide))
  have Z5951 := (m.poolC false [57] [30, 46] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [30] 1 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5963 := (m.poolC false [3, 17] [46] 0 0 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 18] [30] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 29] [30] 1 0 (by decide))
  have Z5987 := (m.poolC false [3, 29] [46] 0 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5995 := (m.poolC false [3, 34] [46] 0 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 36] [30] 1 0 (by decide))
  have Z5999 := (m.poolC false [3, 36] [46] 0 0 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 39] [30] 1 0 (by decide))
  have Z6003 := (m.poolC false [3, 39] [46] 0 0 (by decide))
  have Z6004 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 40] [30] 1 0 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6011 := (m.poolC false [3, 43] [46] 0 0 (by decide))
  have Z6012 := (m.poolC false [3, 43] [46] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 45] [30] 1 0 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6020 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6027 := (m.poolC false [3, 57] [46] 0 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6035 := (m.poolC false [5, 17] [46] 0 0 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 18] [30] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6043 := (m.poolC false [5, 20] [46] 0 0 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6059 := (m.poolC false [5, 29] [46] 0 0 (by decide))
  have Z6060 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 36] [30] 1 0 (by decide))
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
  have Z6086 := (m.poolC false [5, 45] [30] 1 0 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6092 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6099 := (m.poolC false [5, 57] [46] 0 0 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6122 := (m.poolC false [9, 27] [30] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 29] [30] 1 0 (by decide))
  have Z6128 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 36] [30] 1 0 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6142 := (m.poolC false [9, 39] [30] 1 0 (by decide))
  have Z6143 := (m.poolC false [9, 39] [46] 0 0 (by decide))
  have Z6144 := (m.poolC false [9, 39] [46] 0 1 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6150 := (m.poolC false [9, 43] [30] 1 0 (by decide))
  have Z6151 := (m.poolC false [9, 43] [46] 0 0 (by decide))
  have Z6152 := (m.poolC false [9, 43] [46] 0 1 (by decide))
  have Z6154 := (m.poolC false [9, 45] [30] 1 0 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6158 := (m.poolC false [9, 51] [30] 1 0 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6160 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6167 := (m.poolC false [9, 57] [46] 0 0 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6170 := (m.poolC false [17, 18] [30] 1 0 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6176 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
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
  have Z6218 := (m.poolC false [17, 45] [30] 1 0 (by decide))
  have Z6219 := (m.poolC false [17, 45] [46] 0 0 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6223 := (m.poolC false [17, 51] [46] 0 0 (by decide))
  have Z6224 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6231 := (m.poolC false [17, 57] [46] 0 0 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6234 := (m.poolC false [18, 20] [30] 1 0 (by decide))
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
  have Z6284 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [20, 24] [30] 1 0 (by decide))
  have Z6302 := (m.poolC false [20, 27] [30] 1 0 (by decide))
  have Z6308 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6316 := (m.poolC false [20, 34] [46] 0 1 (by decide))
  have Z6318 := (m.poolC false [20, 36] [30] 1 0 (by decide))
  have Z6320 := (m.poolC false [20, 36] [46] 0 1 (by decide))
  have Z6323 := (m.poolC false [20, 39] [46] 0 0 (by decide))
  have Z6326 := (m.poolC false [20, 40] [30] 1 0 (by decide))
  have Z6330 := (m.poolC false [20, 43] [30] 1 0 (by decide))
  have Z6332 := (m.poolC false [20, 43] [46] 0 1 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6340 := (m.poolC false [20, 51] [46] 0 1 (by decide))
  have Z6402 := (m.poolC false [24, 27] [30] 1 0 (by decide))
  have Z6406 := (m.poolC false [24, 29] [30] 1 0 (by decide))
  have Z6408 := (m.poolC false [24, 29] [46] 0 1 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6411 := (m.poolC false [24, 33] [46] 0 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6414 := (m.poolC false [24, 34] [30] 1 0 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6422 := (m.poolC false [24, 39] [30] 1 0 (by decide))
  have Z6423 := (m.poolC false [24, 39] [46] 0 0 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6430 := (m.poolC false [24, 43] [30] 1 0 (by decide))
  have Z6432 := (m.poolC false [24, 43] [46] 0 1 (by decide))
  have Z6434 := (m.poolC false [24, 45] [30] 1 0 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6440 := (m.poolC false [24, 51] [46] 0 1 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6450 := (m.poolC false [27, 29] [30] 1 0 (by decide))
  have Z6452 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6455 := (m.poolC false [27, 33] [46] 0 0 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6467 := (m.poolC false [27, 39] [46] 0 0 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6474 := (m.poolC false [27, 43] [30] 1 0 (by decide))
  have Z6476 := (m.poolC false [27, 43] [46] 0 1 (by decide))
  have Z6480 := (m.poolC false [27, 45] [46] 0 1 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6484 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6499 := (m.poolC false [29, 34] [46] 0 0 (by decide))
  have Z6500 := (m.poolC false [29, 34] [46] 0 1 (by decide))
  have Z6503 := (m.poolC false [29, 36] [46] 0 0 (by decide))
  have Z6507 := (m.poolC false [29, 39] [46] 0 0 (by decide))
  have Z6508 := (m.poolC false [29, 39] [46] 0 1 (by decide))
  have Z6510 := (m.poolC false [29, 40] [30] 1 0 (by decide))
  have Z6511 := (m.poolC false [29, 40] [46] 0 0 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6514 := (m.poolC false [29, 43] [30] 1 0 (by decide))
  have Z6515 := (m.poolC false [29, 43] [46] 0 0 (by decide))
  have Z6516 := (m.poolC false [29, 43] [46] 0 1 (by decide))
  have Z6518 := (m.poolC false [29, 45] [30] 1 0 (by decide))
  have Z6520 := (m.poolC false [29, 45] [46] 0 1 (by decide))
  have Z6522 := (m.poolC false [29, 51] [30] 1 0 (by decide))
  have Z6524 := (m.poolC false [29, 51] [46] 0 1 (by decide))
  have Z6531 := (m.poolC false [29, 57] [46] 0 0 (by decide))
  have Z6532 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6541 := (m.poolC false [33, 39] [30] 0 0 (by decide))
  have Z6542 := (m.poolC false [33, 39] [30] 1 0 (by decide))
  have Z6543 := (m.poolC false [33, 39] [46] 0 0 (by decide))
  have Z6544 := (m.poolC false [33, 39] [46] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 40] [30] 1 0 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 43] [30] 1 0 (by decide))
  have Z6551 := (m.poolC false [33, 43] [46] 0 0 (by decide))
  have Z6552 := (m.poolC false [33, 43] [46] 0 1 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6560 := (m.poolC false [33, 51] [46] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6567 := (m.poolC false [33, 57] [46] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 36] [30] 1 0 (by decide))
  have Z6571 := (m.poolC false [34, 36] [46] 0 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6575 := (m.poolC false [34, 39] [46] 0 0 (by decide))
  have Z6576 := (m.poolC false [34, 39] [46] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 40] [30] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6583 := (m.poolC false [34, 43] [46] 0 0 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 51] [30] 1 0 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6592 := (m.poolC false [34, 51] [46] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 57] [30] 1 0 (by decide))
  have Z6599 := (m.poolC false [34, 57] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6603 := (m.poolC false [36, 39] [46] 0 0 (by decide))
  have Z6604 := (m.poolC false [36, 39] [46] 0 1 (by decide))
  have Z6606 := (m.poolC false [36, 40] [30] 1 0 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6610 := (m.poolC false [36, 43] [30] 1 0 (by decide))
  have Z6611 := (m.poolC false [36, 43] [46] 0 0 (by decide))
  have Z6612 := (m.poolC false [36, 43] [46] 0 1 (by decide))
  have Z6614 := (m.poolC false [36, 45] [30] 1 0 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6618 := (m.poolC false [36, 51] [30] 1 0 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6627 := (m.poolC false [36, 57] [46] 0 0 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6630 := (m.poolC false [39, 40] [30] 1 0 (by decide))
  have Z6631 := (m.poolC false [39, 40] [46] 0 0 (by decide))
  have Z6632 := (m.poolC false [39, 40] [46] 0 1 (by decide))
  have Z6635 := (m.poolC false [39, 43] [46] 0 0 (by decide))
  have Z6636 := (m.poolC false [39, 43] [46] 0 1 (by decide))
  have Z6639 := (m.poolC false [39, 45] [46] 0 0 (by decide))
  have Z6640 := (m.poolC false [39, 45] [46] 0 1 (by decide))
  have Z6642 := (m.poolC false [39, 51] [30] 1 0 (by decide))
  have Z6643 := (m.poolC false [39, 51] [46] 0 0 (by decide))
  have Z6644 := (m.poolC false [39, 51] [46] 0 1 (by decide))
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
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6671 := (m.poolC false [40, 57] [46] 0 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6674 := (m.poolC false [43, 45] [30] 1 0 (by decide))
  have Z6675 := (m.poolC false [43, 45] [46] 0 0 (by decide))
  have Z6676 := (m.poolC false [43, 45] [46] 0 1 (by decide))
  have Z6679 := (m.poolC false [43, 51] [46] 0 0 (by decide))
  have Z6680 := (m.poolC false [43, 51] [46] 0 1 (by decide))
  have Z6686 := (m.poolC false [43, 57] [30] 1 0 (by decide))
  have Z6687 := (m.poolC false [43, 57] [46] 0 0 (by decide))
  have Z6688 := (m.poolC false [43, 57] [46] 0 1 (by decide))
  have Z6690 := (m.poolC false [45, 51] [30] 1 0 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6692 := (m.poolC false [45, 51] [46] 0 1 (by decide))
  have Z6699 := (m.poolC false [45, 57] [46] 0 0 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6707 := (m.poolC false [51, 57] [46] 0 0 (by decide))
  have Z6708 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 20, 45] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 24, 45] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 36, 45] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 39, 40] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 40, 45] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 40] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 40, 43] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 24, 43] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 29, 36] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 29, 40] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 40, 43] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [17, 20, 40] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [17, 20, 45] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [17, 24, 43] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [17, 24, 45] [] 0 0 (by decide))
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
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [17, 29, 36] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [17, 29, 40] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [17, 36, 45] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [17, 39, 40] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [17, 40, 43] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [17, 40, 45] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [18, 24, 27] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [18, 29, 34] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [18, 29, 43] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [18, 43, 45] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [20, 24, 27] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [20, 27, 45] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [20, 29, 36] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [20, 29, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [20, 36, 45] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [20, 36, 57] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [20, 39, 40] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [20, 39, 43] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [20, 39, 45] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [20, 39, 57] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [20, 43, 45] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [24, 27, 33] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [24, 27, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [24, 29, 33] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [24, 29, 43] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [24, 29, 45] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [24, 33, 39] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [24, 33, 43] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [24, 39, 43] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [24, 39, 45] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [24, 43, 45] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [24, 43, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [27, 29, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [27, 29, 36] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [27, 34, 45] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [27, 36, 45] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [27, 39, 40] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [27, 40, 43] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [27, 40, 45] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 40] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [29, 34, 57] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [29, 36, 39] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [29, 36, 43] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 36, 45] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [29, 39, 40] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [29, 40, 43] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [29, 40, 45] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 40, 51] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [29, 40, 57] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 39, 40] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 40, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 39, 40] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 39, 45] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [36, 43, 45] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [39, 40, 43] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [39, 40, 45] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [39, 40, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [39, 40, 57] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [39, 45, 57] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [40, 43, 45] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [40, 43, 57] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [40, 45, 51] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 57] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  intro h20 h36 h38 h76 h84 h86 h88 h94 h104 h106 h116 h118 h124
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := posOk (f:=f) (i:=118) ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mpr h118)
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u22 := (R u86 Z1076 86)
  have u85 := (R u118 (R u88 (R u86 Z1106 86) 88) 118)
  have u82 := (R u118 (R u88 (R u86 Z1115 86) 88) 118)
  have u70 := (R u118 (R u88 (R u86 Z1118 86) 88) 118)
  have u24 := (R u88 Z1182 88)
  have u49 := Z2507
  have u113 := Z2508
  have u54 := (R u118 Z2753 118)
  have u60 := (R u124 Z3071 124)
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s33661 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3765,(R Z6972 u70 70),(R u1 Z3 1)⟩,⟨Z935,(R (R Z5020 u36 36) u76 76),Z7656,Z935⟩,⟨Z2104,Z5739,Z2104,Z2104⟩,⟨(R u113 Z2955 113),(R Z6268 u104 104),(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R (R Z193 u76 76) u84 84),(R (R Z4196 u20 20) u84 84),(R Z7118 u94 94),(R (R Z193 u76 76) u84 84)⟩,⟨Z1301,(R Z5152 u36 36),(R Z7763 u116 116),Z1301⟩,⟨(R u124 Z2274 124),(R Z5843 u106 106),(R u124 Z2274 124),(R u124 Z2274 124)⟩,⟨Z3196,(R Z6500 u94 94),Z3196,Z3196⟩⟩,⟨⟨Z478,(R Z4652 u106 106),(R (R (R Z7241 u82 82) u94 94) u104 104),Z478⟩,⟨Z1510,(R (R (R Z5258 u20 20) u36 36) u84 84),Z1510,Z1510⟩,⟨Z2454,(R Z6020 u116 116),Z2454,Z2454⟩,⟨Z3352,Z6614,Z3352,Z3352⟩⟩,⟨⟨Z696,(R Z4868 u38 38),(R Z7429 u85 85),Z696⟩,⟨Z1812,(R Z5551 u38 38),Z1812,Z1812⟩,⟨(R Z2645 u116 116),Z6148,(R Z2645 u116 116),(R Z2645 u116 116)⟩,⟨Z3595,Z6743,Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3847,(R Z6995 u70 70),(R u65 Z28 65)⟩,⟨(R Z1048 u22 22),(R Z5042 u76 76),Z7684,(R Z1048 u22 22)⟩,⟨Z2140,(R Z5767 u36 36),Z2140,Z2140⟩,⟨(R u124 Z2995 124),(R Z6311 u85 85),(R u124 Z2995 124),(R u124 Z2995 124)⟩⟩,⟨⟨(R (R Z273 u22 22) u38 38),(R (R Z4234 u20 20) u84 84),Z7144,(R (R Z273 u22 22) u38 38)⟩,⟨(R (R Z1339 u82 82) u94 94),(R Z5173 u106 106),(R Z7826 u104 104),(R (R Z1339 u82 82) u94 94)⟩,⟨Z2331,Z5915,Z2331,Z2331⟩,⟨(R u63 Z3235 63),Z6534,(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨(R u15 Z519 15),(R Z4737 u76 76),(R (R Z7265 u82 82) u104 104),(R u15 Z519 15)⟩,⟨(R u127 (R u79 Z1599 79) 127),(R (R (R Z5277 u20 20) u38 38) u84 84),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R Z2504 u104 104),(R Z6056 u70 70),(R Z2504 u104 104),(R Z2504 u104 104)⟩,⟨Z3412,(R (R Z6643 u104 104) u116 116),Z3412,Z3412⟩⟩,⟨⟨(R u15 Z739 15),Z4894,(R Z7464 u85 85),(R u15 Z739 15)⟩,⟨Z1887,Z5573,Z1887,Z1887⟩,⟨(R u118 Z2782 118),(R Z6182 u82 82),(R u118 Z2782 118),(R u118 Z2782 118)⟩,⟨Z3642,Z6817,Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3886,(R Z7044 u82 82),(R u65 Z63 65)⟩,⟨Z1235,(R (R (R Z5066 u20 20) u84 84) u106 106),(R (R Z7712 u94 94) u104 104),Z1235⟩,⟨Z2156,(R Z5792 u38 38),Z2156,Z2156⟩,⟨(R u124 Z3100 124),Z6411,(R u124 Z3100 124),(R u124 Z3100 124)⟩⟩,⟨⟨(R u79 Z346 79),(R Z4388 u38 38),(R Z7176 u82 82),(R u79 Z346 79)⟩,⟨Z1388,(R (R (R Z5213 u20 20) u38 38) u84 84),Z1388,Z1388⟩,⟨Z2358,(R Z5963 u82 82),Z2358,Z2358⟩,⟨(R u127 Z3257 127),Z6556,(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨Z585,Z4765,(R Z7289 u82 82),Z585⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R Z5300 u20 20) u84 84),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2530 113),(R Z6082 u70 70),(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3467,Z6675,Z3467,Z3467⟩⟩,⟨⟨(R u79 Z757 79),(R (R (R (R Z4927 u20 20) u36 36) u76 76) u84 84),(R Z7583 u94 94),(R u79 Z757 79)⟩,⟨Z1922,Z5659,Z1922,Z1922⟩,⟨(R u63 Z2808 63),(R (R Z6207 u82 82) u104 104),(R u63 Z2808 63),(R u63 Z2808 63)⟩,⟨Z3691,(R Z6863 u104 104),Z3691,Z3691⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),(R (R Z4124 u20 20) u84 84),(R Z7081 u85 85),(R u65 Z129 65)⟩,⟨Z1285,(R Z5128 u36 36),Z7736,Z1285⟩,⟨Z2236,(R Z5813 u38 38),Z2236,Z2236⟩,⟨(R u63 Z3138 63),Z6454,(R u63 Z3138 63),(R u63 Z3138 63)⟩⟩,⟨⟨Z429,(R (R Z4554 u36 36) u38 38),(R Z7222 u82 82),Z429⟩,⟨(R u124 Z1433 124),(R (R Z5236 u20 20) u84 84),(R u124 Z1433 124),(R u124 Z1433 124)⟩,⟨Z2390,Z5998,Z2390,Z2390⟩,⟨(R u127 (R u124 Z3295 124) 127),Z6587,(R u127 (R u124 Z3295 124) 127),(R u127 (R u124 Z3295 124) 127)⟩⟩,⟨⟨(R u79 Z648 79),Z4818,(R Z7349 u94 94),(R u79 Z648 79)⟩,⟨(R Z1762 u106 106),(R Z5525 u106 106),(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨(R u49 Z2550 49),Z6120,(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨Z3536,(R (R Z6714 u70 70) u82 82),Z3536,Z3536⟩⟩,⟨⟨(R u79 Z794 79),(R (R Z4981 u36 36) u76 76),(R Z7633 u94 94),(R u79 Z794 79)⟩,⟨(R Z2024 u104 104),(R (R Z5710 u36 36) u106 106),(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨Z2876,(R Z6232 u82 82),Z2876,Z2876⟩,⟨Z3732,(R (R Z6905 u70 70) u82 82),Z3732,Z3732⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3793,(R Z6977 u70 70),(R u1 Z9 1)⟩,⟨Z961,(R (R Z5024 u38 38) u76 76),Z7663,Z961⟩,⟨Z2109,(R (R Z5753 u36 36) u38 38),Z2109,Z2109⟩,⟨Z2965,Z6276,Z2965,Z2965⟩⟩,⟨⟨(R u1 Z201 1),(R (R Z4208 u20 20) u84 84),(R Z7122 u94 94),(R u1 Z201 1)⟩,⟨Z1305,(R Z5157 u38 38),(R Z7778 u104 104),Z1305⟩,⟨Z2295,(R Z5849 u106 106),Z2295,Z2295⟩,⟨(R Z3201 u54 54),(R Z6510 u94 94),(R Z3201 u54 54),(R Z3201 u54 54)⟩⟩,⟨⟨Z484,(R Z4658 u106 106),(R (R (R Z7245 u82 82) u94 94) u116 116),Z484⟩,⟨Z1519,(R (R Z5262 u20 20) u84 84),Z1519,Z1519⟩,⟨Z2469,(R Z6031 u70 70),Z2469,Z2469⟩,⟨Z3372,(R Z6619 u116 116),Z3372,Z3372⟩⟩,⟨⟨(R (R Z718 u70 70) u94 94),(R Z4873 u38 38),(R (R Z7436 u85 85) u94 94),(R (R Z718 u70 70) u94 94)⟩,⟨Z1817,(R Z5555 u38 38),Z1817,Z1817⟩,⟨(R (R (R Z2671 u20 20) u36 36) u60 60),Z6154,(R (R (R Z2671 u20 20) u36 36) u60 60),(R (R (R Z2671 u20 20) u36 36) u60 60)⟩,⟨Z3615,(R Z6752 u82 82),Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3861,(R (R Z7017 u70 70) u104 104),(R u65 Z34 65)⟩,⟨(R Z1154 u24 24),(R Z5047 u76 76),(R Z7691 u94 94),(R Z1154 u24 24)⟩,⟨Z2144,(R (R Z5771 u36 36) u106 106),Z2144,Z2144⟩,⟨(R u124 Z3006 124),(R Z6320 u85 85),(R u124 Z3006 124),(R u124 Z3006 124)⟩⟩,⟨⟨(R u15 Z309 15),(R (R Z4241 u20 20) u84 84),(R Z7154 u104 104),(R u15 Z309 15)⟩,⟨Z1344,Z5178,Z7833,Z1344⟩,⟨Z2341,Z5931,Z2341,Z2341⟩,⟨(R u63 Z3241 63),Z6540,(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨(R u79 Z550 79),(R (R Z4744 u76 76) u106 106),(R Z7271 u82 82),(R u79 Z550 79)⟩,⟨Z1629,(R (R (R Z5282 u20 20) u38 38) u84 84),Z1629,Z1629⟩,⟨(R u49 Z2511 49),(R Z6063 u70 70),(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨Z3420,Z6654,Z3420,Z3420⟩⟩,⟨⟨(R u79 Z744 79),(R (R (R Z4904 u20 20) u76 76) u84 84),(R (R Z7469 u85 85) u104 104),(R u79 Z744 79)⟩,⟨(R Z1896 u38 38),Z5583,(R Z1896 u38 38),(R Z1896 u38 38)⟩,⟨(R u118 (R u86 Z2789 86) 118),(R (R Z6190 u82 82) u94 94),(R u118 (R u86 Z2789 86) 118),(R u118 (R u86 Z2789 86) 118)⟩,⟨Z3649,Z6824,Z3649,Z3649⟩⟩⟩,⟨⟨⟨Z88,(R Z4016 u38 38),(R Z7048 u82 82),Z88⟩,⟨Z1259,(R (R Z5072 u20 20) u84 84),(R (R Z7717 u94 94) u104 104),Z1259⟩,⟨Z2204,(R (R Z5797 u38 38) u106 106),Z2204,Z2204⟩,⟨(R u124 Z3110 124),(R Z6422 u104 104),(R u124 Z3110 124),(R u124 Z3110 124)⟩⟩,⟨⟨(R Z374 u24 24),Z4468,(R (R (R Z7191 u82 82) u85 85) u94 94),(R Z374 u24 24)⟩,⟨Z1393,(R (R Z5223 u20 20) u84 84),Z1393,Z1393⟩,⟨Z2367,(R Z5970 u85 85),Z2367,Z2367⟩,⟨(R u127 Z3261 127),Z6566,(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨Z589,(R (R Z4772 u20 20) u84 84),Z7320,Z589⟩,⟨(R (R Z1733 u36 36) u38 38),(R (R Z5306 u20 20) u84 84),(R (R Z1733 u36 36) u38 38),(R (R Z1733 u36 36) u38 38)⟩,⟨(R u113 Z2534 113),(R Z6087 u70 70),(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3493,Z6686,Z3493,Z3493⟩⟩,⟨⟨(R u15 Z762 15),(R (R (R Z4931 u20 20) u76 76) u84 84),(R Z7590 u104 104),(R u15 Z762 15)⟩,⟨(R u118 Z1958 118),(R Z5669 u36 36),(R u118 Z1958 118),(R u118 Z1958 118)⟩,⟨(R u63 Z2820 63),(R Z6212 u82 82),(R u63 Z2820 63),(R u63 Z2820 63)⟩,⟨Z3699,(R Z6868 u104 104),Z3699,Z3699⟩⟩⟩,⟨⟨⟨Z146,Z4142,Z7101,Z146⟩,⟨Z1289,Z5135,(R Z7745 u116 116),Z1289⟩,⟨Z2241,(R Z5820 u106 106),Z2241,Z2241⟩,⟨(R u127 Z3153 127),(R Z6467 u104 104),(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R u65 Z441 65),(R Z4574 u36 36),(R Z7228 u82 82),(R u65 Z441 65)⟩,⟨Z1470,(R (R (R Z5240 u20 20) u84 84) u106 106),Z1470,Z1470⟩,⟨(R Z2397 u106 106),(R Z6003 u104 104),(R Z2397 u106 106),(R Z2397 u106 106)⟩,⟨(R u127 Z3300 127),(R Z6592 u116 116),(R u127 Z3300 127),(R u127 Z3300 127)⟩⟩,⟨⟨(R u79 Z659 79),Z4823,Z7357,(R u79 Z659 79)⟩,⟨(R Z1786 u36 36),(R Z5533 u38 38),(R Z1786 u36 36),(R Z1786 u36 36)⟩,⟨(R u113 Z2575 113),Z6130,(R u113 Z2575 113),(R u113 Z2575 113)⟩,⟨Z3559,(R (R Z6724 u70 70) u104 104),Z3559,Z3559⟩⟩,⟨⟨(R u49 (R u1 Z827 1) 49),(R Z5001 u76 76),(R Z7638 u94 94),(R u49 (R u1 Z827 1) 49)⟩,⟨Z2029,(R Z5717 u38 38),Z2029,Z2029⟩,⟨(R u118 (R u88 Z2889 88) 118),Z6246,(R u118 (R u88 Z2889 88) 118),(R u118 (R u88 Z2889 88) 118)⟩,⟨Z3738,(R (R Z6912 u70 70) u82 82),Z3738,Z3738⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3823,(R (R Z6983 u70 70) u94 94),(R u65 Z20 65)⟩,⟨(R Z965 u84 84),(R Z5030 u76 76),(R (R Z7670 u104 104) u116 116),(R Z965 u84 84)⟩,⟨(R Z2130 u106 106),(R (R Z5757 u36 36) u38 38),(R Z2130 u106 106),(R Z2130 u106 106)⟩,⟨Z2984,(R Z6283 u116 116),Z2984,Z2984⟩⟩,⟨⟨(R (R Z244 u70 70) u85 85),(R (R (R Z4216 u20 20) u36 36) u84 84),(R Z7127 u94 94),(R (R Z244 u70 70) u85 85)⟩,⟨Z1311,(R Z5161 u38 38),(R Z7799 u104 104),Z1311⟩,⟨Z2312,Z5857,Z2312,Z2312⟩,⟨Z3209,(R Z6515 u94 94),Z3209,Z3209⟩⟩,⟨⟨(R Z506 u76 76),Z4680,(R (R Z7250 u82 82) u104 104),(R Z506 u76 76)⟩,⟨Z1553,(R (R (R (R Z5268 u20 20) u36 36) u38 38) u84 84),Z1553,Z1553⟩,⟨Z2477,(R (R Z6036 u70 70) u82 82),Z2477,Z2477⟩,⟨Z3378,(R Z6630 u104 104),Z3378,Z3378⟩⟩,⟨⟨(R (R Z722 u70 70) u94 94),Z4879,(R Z7445 u85 85),(R (R Z722 u70 70) u94 94)⟩,⟨Z1859,Z5561,Z1859,Z1859⟩,⟨(R u49 Z2713 49),(R Z6159 u116 116),(R u49 Z2713 49),(R u49 Z2713 49)⟩,⟨Z3619,(R Z6760 u82 82),Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3874,(R Z7030 u70 70),(R u1 Z38 1)⟩,⟨(R Z1181 u85 85),(R (R Z5058 u20 20) u84 84),(R Z7696 u94 94),(R Z1181 u85 85)⟩,⟨Z2148,(R Z5779 u36 36),Z2148,Z2148⟩,⟨(R u127 (R u124 Z3049 124) 127),(R Z6332 u85 85),(R u127 (R u124 Z3049 124) 127),(R u127 (R u124 Z3049 124) 127)⟩⟩,⟨⟨(R u79 Z328 79),(R (R Z4250 u20 20) u84 84),Z7159,(R u79 Z328 79)⟩,⟨Z1356,Z5186,(R Z7841 u116 116),Z1356⟩,⟨Z2345,Z5951,Z2345,Z2345⟩,⟨(R u127 Z3249 127),(R Z6544 u104 104),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨(R u79 Z557 79),(R (R Z4751 u20 20) u84 84),(R (R (R Z7275 u82 82) u104 104) u116 116),(R u79 Z557 79)⟩,⟨(R u88 Z1650 88),(R (R Z5289 u20 20) u84 84),(R u88 Z1650 88),(R u88 Z1650 88)⟩,⟨(R u49 Z2517 49),(R Z6070 u70 70),(R u49 Z2517 49),(R u49 Z2517 49)⟩,⟨Z3437,Z6660,Z3437,Z3437⟩⟩,⟨⟨(R u79 Z748 79),(R (R Z4914 u76 76) u106 106),(R Z7479 u85 85),(R u79 Z748 79)⟩,⟨Z1901,(R Z5611 u36 36),Z1901,Z1901⟩,⟨(R u118 (R u86 Z2794 86) 118),(R Z6196 u82 82),(R u118 (R u86 Z2794 86) 118),(R u118 (R u86 Z2794 86) 118)⟩,⟨Z3665,(R Z6834 u94 94),Z3665,Z3665⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z4078 u76 76),Z7058,(R u1 Z104 1)⟩,⟨Z1265,(R Z5105 u36 36),(R Z7722 u94 94),Z1265⟩,⟨Z2217,(R Z5802 u38 38),Z2217,Z2217⟩,⟨(R u124 (R Z3119 u116 116) 124),Z6432,(R u124 (R Z3119 u116 116) 124),(R u124 (R Z3119 u116 116) 124)⟩⟩,⟨⟨(R u88 Z396 88),Z4510,(R (R Z7196 u82 82) u85 85),(R u88 Z396 88)⟩,⟨Z1400,(R (R Z5227 u20 20) u84 84),Z1400,Z1400⟩,⟨Z2376,(R Z5986 u94 94),Z2376,Z2376⟩,⟨(R u63 Z3268 63),Z6571,(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨(R u15 Z619 15),(R (R Z4776 u20 20) u84 84),(R Z7336 u104 104),(R u15 Z619 15)⟩,⟨(R Z1737 u38 38),(R Z5454 u36 36),(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨(R u113 Z2538 113),(R (R Z6092 u70 70) u116 116),(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨Z3500,(R Z6691 u116 116),Z3500,Z3500⟩⟩,⟨⟨(R u15 Z766 15),(R (R (R Z4936 u20 20) u76 76) u84 84),(R Z7613 u104 104),(R u15 Z766 15)⟩,⟨Z1978,Z5686,Z1978,Z1978⟩,⟨(R u127 Z2840 127),(R Z6218 u82 82),(R u127 Z2840 127),(R u127 Z2840 127)⟩,⟨Z3706,(R Z6882 u116 116),Z3706,Z3706⟩⟩⟩,⟨⟨⟨(R (R Z167 u20 20) u36 36),(R Z4164 u106 106),Z7108,(R (R Z167 u20 20) u36 36)⟩,⟨Z1293,Z5140,(R (R Z7751 u104 104) u116 116),Z1293⟩,⟨Z2249,Z5829,Z2249,Z2249⟩,⟨(R u127 Z3164 127),Z6480,(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R u65 Z450 65),(R Z4598 u38 38),(R Z7232 u82 82),(R u65 Z450 65)⟩,⟨(R (R Z1495 u85 85) u94 94),(R (R Z5246 u20 20) u84 84),(R (R Z1495 u85 85) u94 94),(R (R Z1495 u85 85) u94 94)⟩,⟨(R u63 (R u15 Z2411 15) 63),Z6008,(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨Z3320,(R Z6603 u104 104),Z3320,Z3320⟩⟩,⟨⟨Z679,(R Z4852 u106 106),Z7388,Z679⟩,⟨Z1796,(R (R Z5542 u36 36) u38 38),Z1796,Z1796⟩,⟨(R u49 Z2597 49),Z6136,(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3575,(R Z6733 u85 85),Z3575,Z3575⟩⟩,⟨⟨(R u113 (R u65 Z857 65) 113),(R Z5008 u76 76),Z7643,(R u113 (R u65 Z857 65) 113)⟩,⟨Z2050,Z5727,Z2050,Z2050⟩,⟨(R u49 Z2921 49),Z6254,(R u49 Z2921 49),(R u49 Z2921 49)⟩,⟨Z3756,(R (R Z6934 u70 70) u85 85),Z3756,Z3756⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3831,(R (R Z6988 u70 70) u94 94),(R u65 Z24 65)⟩,⟨Z1037,(R (R Z5037 u76 76) u106 106),Z7677,Z1037⟩,⟨Z2135,(R Z5762 u36 36),Z2135,Z2135⟩,⟨(R Z2989 u60 60),(R Z6298 u85 85),(R Z2989 u60 60),(R Z2989 u60 60)⟩⟩,⟨⟨(R Z269 u38 38),(R (R Z4224 u20 20) u84 84),Z7133,(R Z269 u38 38)⟩,⟨Z1330,Z5167,(R (R Z7820 u104 104) u116 116),Z1330⟩,⟨Z2327,Z5870,Z2327,Z2327⟩,⟨(R u118 Z3217 118),(R (R Z6522 u94 94) u116 116),(R u118 Z3217 118),(R u118 Z3217 118)⟩⟩,⟨⟨(R Z510 u106 106),Z4718,(R (R Z7254 u82 82) u116 116),(R Z510 u106 106)⟩,⟨(R u63 (R u15 Z1573 15) 63),(R (R (R Z5272 u20 20) u36 36) u84 84),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨Z2493,(R (R Z6043 u70 70) u85 85),Z2493,Z2493⟩,⟨Z3394,(R Z6636 u104 104),Z3394,Z3394⟩⟩,⟨⟨(R u15 Z730 15),(R Z4885 u106 106),(R Z7452 u85 85),(R u15 Z730 15)⟩,⟨(R Z1868 u116 116),(R Z5567 u106 106),(R Z1868 u116 116),(R Z1868 u116 116)⟩,⟨(R u118 (R u113 Z2731 113) 118),(R Z6170 u82 82),(R u118 (R u113 Z2731 113) 118),(R u118 (R u113 Z2731 113) 118)⟩,⟨Z3635,(R Z6785 u85 85),Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3880,(R Z7040 u82 82),(R u1 Z42 1)⟩,⟨(R u88 (R u86 Z1222 86) 88),(R (R Z5062 u20 20) u84 84),(R Z7704 u94 94),(R u88 (R u86 Z1222 86) 88)⟩,⟨Z2152,(R Z5787 u36 36),Z2152,Z2152⟩,⟨(R u127 Z3057 127),Z6402,(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R u79 Z340 79),(R Z4336 u38 38),Z7166,(R u79 Z340 79)⟩,⟨Z1370,(R (R Z5208 u20 20) u84 84),Z1370,Z1370⟩,⟨Z2351,Z5958,Z2351,Z2351⟩,⟨(R u127 Z3253 127),Z6550,(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨Z578,(R Z4761 u106 106),(R Z7282 u82 82),Z578⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R (R Z5294 u20 20) u84 84) u106 106),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2526 113),(R (R Z6076 u70 70) u104 104),(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨Z3458,Z6670,Z3458,Z3458⟩⟩,⟨⟨(R u79 Z752 79),(R (R (R Z4923 u20 20) u76 76) u84 84),(R Z7575 u116 116),(R u79 Z752 79)⟩,⟨Z1912,(R Z5654 u38 38),Z1912,Z1912⟩,⟨(R u118 (R u86 Z2798 86) 118),(R Z6202 u82 82),(R u118 (R u86 Z2798 86) 118),(R u118 (R u86 Z2798 86) 118)⟩,⟨Z3680,Z6842,Z3680,Z3680⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z4100 u76 76),Z7067,(R u65 Z118 65)⟩,⟨Z1274,Z5111,(R (R Z7727 u94 94) u116 116),Z1274⟩,⟨Z2224,(R Z5807 u38 38),Z2224,Z2224⟩,⟨(R u124 (R Z3123 u116 116) 124),(R Z6440 u116 116),(R u124 (R Z3123 u116 116) 124),(R u124 (R Z3123 u116 116) 124)⟩⟩,⟨⟨(R u1 Z415 1),Z4534,(R Z7215 u82 82),(R u1 Z415 1)⟩,⟨(R (R Z1420 u20 20) u60 60),(R (R Z5231 u20 20) u84 84),(R (R Z1420 u20 20) u60 60),(R (R Z1420 u20 20) u60 60)⟩,⟨Z2383,Z5992,Z2383,Z2383⟩,⟨(R u127 (R u124 Z3291 124) 127),Z6578,(R u127 (R u124 Z3291 124) 127),(R u127 (R u124 Z3291 124) 127)⟩⟩,⟨⟨(R u15 Z634 15),(R (R Z4781 u20 20) u84 84),(R Z7343 u94 94),(R u15 Z634 15)⟩,⟨Z1757,(R Z5511 u36 36),Z1757,Z1757⟩,⟨(R u49 Z2543 49),(R Z6102 u82 82),(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨Z3519,(R Z6706 u116 116),Z3519,Z3519⟩⟩,⟨⟨(R u79 Z787 79),(R (R Z4970 u38 38) u76 76),Z7623,(R u79 Z787 79)⟩,⟨Z2003,Z5704,Z2003,Z2003⟩,⟨(R u127 Z2850 127),(R (R Z6223 u82 82) u116 116),(R u127 Z2850 127),(R u127 Z2850 127)⟩,⟨Z3726,(R Z6891 u70 70),Z3726,Z3726⟩⟩⟩,⟨⟨⟨(R Z189 u76 76),Z4176,Z7113,(R Z189 u76 76)⟩,⟨Z1297,Z5147,(R Z7756 u116 116),Z1297⟩,⟨(R Z2265 u60 60),(R Z5838 u106 106),(R Z2265 u60 60),(R Z2265 u60 60)⟩,⟨Z3177,(R Z6494 u94 94),Z3177,Z3177⟩⟩,⟨⟨Z465,(R Z4608 u38 38),(R Z7237 u82 82),Z465⟩,⟨Z1503,(R (R (R Z5251 u20 20) u84 84) u106 106),Z1503,Z1503⟩,⟨(R u127 (R u79 Z2437 79) 127),Z6015,(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨Z3326,Z6608,Z3326,Z3326⟩⟩,⟨⟨Z690,(R Z4863 u36 36),(R Z7424 u85 85),Z690⟩,⟨Z1800,(R Z5546 u36 36),Z1800,Z1800⟩,⟨(R u113 Z2633 113),(R Z6142 u104 104),(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3586,Z6739,Z3586,Z3586⟩⟩,⟨⟨(R Z888 u20 20),(R (R (R Z5014 u36 36) u76 76) u106 106),Z7648,(R Z888 u20 20)⟩,⟨Z2084,(R Z5734 u106 106),Z2084,Z2084⟩,⟨(R u113 Z2946 113),Z6260,(R u113 Z2946 113),(R u113 Z2946 113)⟩,⟨Z3761,(R (R Z6960 u70 70) u94 94),Z3761,Z3761⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3767,(R Z6973 u70 70),(R u1 Z4 1)⟩,⟨(R Z940 u20 20),(R (R Z5021 u38 38) u76 76),(R Z7657 u116 116),(R Z940 u20 20)⟩,⟨Z2105,Z5746,Z2105,Z2105⟩,⟨(R u113 Z2956 113),Z6270,(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨Z194,(R (R Z4200 u20 20) u84 84),(R Z7119 u94 94),Z194⟩,⟨Z1302,(R Z5153 u36 36),Z7765,Z1302⟩,⟨(R u124 Z2276 124),(R Z5844 u106 106),(R u124 Z2276 124),(R u124 Z2276 124)⟩,⟨(R Z3198 u54 54),(R Z6503 u94 94),(R Z3198 u54 54),(R Z3198 u54 54)⟩⟩,⟨⟨Z480,(R Z4653 u106 106),(R (R Z7242 u82 82) u94 94),Z480⟩,⟨Z1512,(R (R (R Z5259 u20 20) u38 38) u84 84),Z1512,Z1512⟩,⟨Z2465,Z6027,Z2465,Z2465⟩,⟨Z3353,Z6615,Z3353,Z3353⟩⟩,⟨⟨Z697,(R (R Z4869 u38 38) u106 106),(R Z7430 u85 85),Z697⟩,⟨Z1813,(R (R Z5552 u38 38) u106 106),Z1813,Z1813⟩,⟨(R (R Z2668 u36 36) u60 60),Z6150,(R (R Z2668 u36 36) u60 60),(R (R Z2668 u36 36) u60 60)⟩,⟨Z3602,Z6744,Z3602,Z3602⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3848,(R Z7000 u70 70),(R u65 Z29 65)⟩,⟨Z1129,(R Z5043 u76 76),(R Z7688 u94 94),Z1129⟩,⟨Z2141,(R (R Z5768 u36 36) u106 106),Z2141,Z2141⟩,⟨Z2998,(R Z6312 u85 85),Z2998,Z2998⟩⟩,⟨⟨Z300,(R (R Z4236 u20 20) u84 84),Z7147,Z300⟩,⟨(R (R Z1340 u82 82) u94 94),(R Z5174 u106 106),(R (R Z7827 u104 104) u116 116),(R (R Z1340 u82 82) u94 94)⟩,⟨Z2338,Z5918,Z2338,Z2338⟩,⟨(R u63 Z3237 63),Z6535,(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨(R u15 Z524 15),(R (R Z4741 u36 36) u76 76),(R Z7266 u82 82),(R u15 Z524 15)⟩,⟨Z1606,(R (R (R (R Z5278 u20 20) u38 38) u84 84) u106 106),Z1606,Z1606⟩,⟨(R Z2505 u104 104),(R (R Z6059 u70 70) u94 94),(R Z2505 u104 104),(R Z2505 u104 104)⟩,⟨Z3415,(R (R Z6644 u104 104) u116 116),Z3415,Z3415⟩⟩,⟨⟨(R u15 Z741 15),Z4897,(R (R Z7465 u85 85) u116 116),(R u15 Z741 15)⟩,⟨Z1891,Z5577,Z1891,Z1891⟩,⟨(R u118 (R u86 Z2783 86) 118),(R Z6184 u82 82),(R u118 (R u86 Z2783 86) 118),(R u118 (R u86 Z2783 86) 118)⟩,⟨Z3644,(R Z6818 u94 94),Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3980,(R Z7045 u82 82),(R u65 Z65 65)⟩,⟨Z1236,(R (R Z5068 u20 20) u84 84),(R (R Z7713 u94 94) u104 104),Z1236⟩,⟨Z2189,(R Z5793 u38 38),Z2189,Z2189⟩,⟨(R u124 Z3101 124),Z6412,(R u124 Z3101 124),(R u124 Z3101 124)⟩⟩,⟨⟨Z349,(R Z4396 u106 106),(R (R Z7177 u82 82) u94 94),Z349⟩,⟨Z1389,(R (R (R Z5215 u20 20) u84 84) u106 106),Z1389,Z1389⟩,⟨Z2360,(R Z5964 u82 82),Z2360,Z2360⟩,⟨(R u127 Z3258 127),(R Z6558 u116 116),(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨Z586,Z4767,(R (R Z7291 u82 82) u116 116),Z586⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R Z5302 u20 20) u84 84),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2531 113),(R Z6083 u70 70),(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3488,Z6676,Z3488,Z3488⟩⟩,⟨⟨Z758,(R (R (R (R Z4928 u20 20) u38 38) u76 76) u84 84),(R Z7584 u94 94),Z758⟩,⟨Z1923,Z5660,Z1923,Z1923⟩,⟨(R u63 Z2811 63),(R (R Z6208 u82 82) u104 104),(R u63 Z2811 63),(R u63 Z2811 63)⟩,⟨Z3694,(R Z6864 u104 104),Z3694,Z3694⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4132,(R Z7096 u94 94),(R u65 Z130 65)⟩,⟨Z1286,(R Z5129 u38 38),(R Z7741 u104 104),Z1286⟩,⟨Z2237,(R Z5817 u106 106),Z2237,Z2237⟩,⟨(R u63 Z3140 63),Z6455,(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R u65 Z434 65),(R (R Z4564 u36 36) u106 106),(R Z7223 u82 82),(R u65 Z434 65)⟩,⟨(R (R Z1441 u76 76) u84 84),(R (R (R Z5237 u20 20) u36 36) u84 84),(R (R Z1441 u76 76) u84 84),(R (R Z1441 u76 76) u84 84)⟩,⟨Z2394,Z5999,Z2394,Z2394⟩,⟨(R u127 (R u124 Z3296 124) 127),Z6588,(R u127 (R u124 Z3296 124) 127),(R u127 (R u124 Z3296 124) 127)⟩⟩,⟨⟨(R u79 Z656 79),(R Z4819 u106 106),(R (R Z7350 u94 94) u116 116),(R u79 Z656 79)⟩,⟨(R Z1763 u106 106),Z5528,(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨(R u49 Z2551 49),Z6122,(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨Z3542,(R Z6719 u70 70),Z3542,Z3542⟩⟩,⟨⟨(R Z810 u76 76),(R Z4991 u76 76),(R Z7634 u94 94),(R Z810 u76 76)⟩,⟨(R Z2025 u104 104),(R Z5713 u36 36),(R Z2025 u104 104),(R Z2025 u104 104)⟩,⟨(R (R Z2881 u24 24) u54 54),(R Z6234 u85 85),(R (R Z2881 u24 24) u54 54),(R (R Z2881 u24 24) u54 54)⟩,⟨Z3733,(R (R (R Z6906 u70 70) u82 82) u94 94),Z3733,Z3733⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3794,(R Z6978 u70 70),(R u1 Z12 1)⟩,⟨Z962,(R (R Z5025 u38 38) u76 76),(R Z7667 u104 104),Z962⟩,⟨Z2121,(R (R (R Z5754 u36 36) u38 38) u106 106),Z2121,Z2121⟩,⟨Z2972,Z6278,Z2972,Z2972⟩⟩,⟨⟨(R u1 Z213 1),(R (R Z4210 u20 20) u84 84),(R Z7123 u94 94),(R u1 Z213 1)⟩,⟨Z1306,(R (R Z5158 u38 38) u106 106),(R Z7781 u104 104),Z1306⟩,⟨Z2300,(R Z5851 u106 106),Z2300,Z2300⟩,⟨(R Z3202 u54 54),(R Z6511 u94 94),(R Z3202 u54 54),(R Z3202 u54 54)⟩⟩,⟨⟨Z485,(R Z4660 u106 106),(R (R Z7247 u82 82) u94 94),Z485⟩,⟨(R Z1521 u22 22),(R (R Z5264 u20 20) u84 84),(R Z1521 u22 22),(R Z1521 u22 22)⟩,⟨Z2472,(R Z6032 u70 70),Z2472,Z2472⟩,⟨Z3373,(R Z6620 u116 116),Z3373,Z3373⟩⟩,⟨⟨(R Z719 u70 70),(R Z4876 u106 106),(R (R (R Z7437 u85 85) u94 94) u104 104),(R Z719 u70 70)⟩,⟨Z1846,(R Z5556 u38 38),Z1846,Z1846⟩,⟨(R (R (R Z2672 u20 20) u36 36) u60 60),Z6155,(R (R (R Z2672 u20 20) u36 36) u60 60),(R (R (R Z2672 u20 20) u36 36) u60 60)⟩,⟨Z3616,(R (R Z6753 u82 82) u94 94),Z3616,Z3616⟩⟩⟩,⟨⟨⟨Z35,Z3866,(R (R Z7018 u70 70) u104 104),Z35⟩,⟨(R u88 Z1161 88),(R Z5050 u76 76),(R Z7692 u94 94),(R u88 Z1161 88)⟩,⟨Z2145,(R (R Z5773 u36 36) u106 106),Z2145,Z2145⟩,⟨(R Z3016 u106 106),(R (R Z6323 u85 85) u104 104),(R Z3016 u106 106),(R Z3016 u106 106)⟩⟩,⟨⟨(R u15 Z315 15),(R (R Z4242 u20 20) u84 84),(R (R Z7155 u104 104) u116 116),(R u15 Z315 15)⟩,⟨Z1349,Z5179,Z7836,Z1349⟩,⟨Z2342,Z5935,Z2342,Z2342⟩,⟨(R u63 Z3244 63),(R Z6541 u104 104),(R u63 Z3244 63),(R u63 Z3244 63)⟩⟩,⟨⟨(R u79 Z551 79),(R Z4746 u76 76),(R (R Z7272 u82 82) u104 104),(R u79 Z551 79)⟩,⟨(R Z1630 u24 24),(R (R (R Z5284 u20 20) u38 38) u84 84),(R Z1630 u24 24),(R Z1630 u24 24)⟩,⟨(R u49 Z2514 49),(R Z6064 u70 70),(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨Z3432,Z6655,Z3432,Z3432⟩⟩,⟨⟨(R u79 Z745 79),(R Z4909 u76 76),(R (R Z7470 u85 85) u104 104),(R u79 Z745 79)⟩,⟨Z1897,Z5585,Z1897,Z1897⟩,⟨(R u118 Z2791 118),(R (R Z6192 u82 82) u94 94),(R u118 Z2791 118),(R u118 Z2791 118)⟩,⟨Z3651,(R Z6826 u116 116),Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),(R Z4024 u106 106),(R Z7049 u82 82),(R u1 Z90 1)⟩,⟨Z1260,Z5088,(R Z7718 u94 94),Z1260⟩,⟨Z2211,(R (R Z5798 u38 38) u106 106),Z2211,Z2211⟩,⟨(R u124 Z3113 124),(R Z6423 u104 104),(R u124 Z3113 124),(R u124 Z3113 124)⟩⟩,⟨⟨(R Z377 u24 24),Z4470,(R (R Z7192 u82 82) u85 85),(R Z377 u24 24)⟩,⟨Z1394,(R (R Z5224 u20 20) u84 84),Z1394,Z1394⟩,⟨(R Z2369 u38 38),Z5978,(R Z2369 u38 38),(R Z2369 u38 38)⟩,⟨(R u127 Z3263 127),Z6567,(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨Z590,(R (R Z4773 u20 20) u84 84),Z7331,Z590⟩,⟨(R (R Z1734 u36 36) u38 38),(R (R Z5307 u20 20) u84 84),(R (R Z1734 u36 36) u38 38),(R (R Z1734 u36 36) u38 38)⟩,⟨(R u113 Z2535 113),(R Z6088 u70 70),(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨Z3495,Z6687,Z3495,Z3495⟩⟩,⟨⟨(R u15 Z763 15),(R (R (R Z4932 u20 20) u76 76) u84 84),Z7592,(R u15 Z763 15)⟩,⟨(R u118 Z1967 118),(R Z5671 u36 36),(R u118 Z1967 118),(R u118 Z1967 118)⟩,⟨(R u63 Z2826 63),(R Z6214 u82 82),(R u63 Z2826 63),(R u63 Z2826 63)⟩,⟨Z3701,Z6870,Z3701,Z3701⟩⟩⟩,⟨⟨⟨(R Z163 u36 36),Z4146,Z7102,(R Z163 u36 36)⟩,⟨Z1290,Z5137,(R Z7748 u104 104),Z1290⟩,⟨Z2242,(R Z5822 u106 106),Z2242,Z2242⟩,⟨(R u127 Z3154 127),Z6472,(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R u65 Z446 65),(R Z4592 u38 38),(R Z7229 u82 82),(R u65 Z446 65)⟩,⟨Z1471,(R (R Z5241 u20 20) u84 84),Z1471,Z1471⟩,⟨(R Z2399 u106 106),(R Z6004 u104 104),(R Z2399 u106 106),(R Z2399 u106 106)⟩,⟨Z3317,Z6598,Z3317,Z3317⟩⟩,⟨⟨(R u79 Z660 79),Z4825,Z7361,(R u79 Z660 79)⟩,⟨(R Z1787 u36 36),(R Z5535 u106 106),(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨Z2594,Z6131,Z2594,Z2594⟩,⟨Z3560,(R Z6727 u70 70),Z3560,Z3560⟩⟩,⟨⟨(R u49 (R u1 Z830 1) 49),(R (R Z5002 u36 36) u76 76),(R Z7639 u94 94),(R u49 (R u1 Z830 1) 49)⟩,⟨Z2038,(R (R Z5718 u38 38) u106 106),Z2038,Z2038⟩,⟨(R u118 (R u88 Z2900 88) 118),Z6248,(R u118 (R u88 Z2900 88) 118),(R u118 (R u88 Z2900 88) 118)⟩,⟨Z3745,(R (R Z6913 u70 70) u82 82),Z3745,Z3745⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3826,(R (R (R Z6985 u70 70) u94 94) u104 104),(R u65 Z21 65)⟩,⟨(R Z966 u84 84),(R Z5031 u76 76),(R Z7672 u104 104),(R Z966 u84 84)⟩,⟨(R Z2131 u106 106),(R (R Z5758 u36 36) u38 38),(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨(R Z2986 u60 60),(R Z6284 u116 116),(R Z2986 u60 60),(R Z2986 u60 60)⟩⟩,⟨⟨Z249,(R (R (R Z4218 u20 20) u38 38) u84 84),(R Z7130 u104 104),Z249⟩,⟨Z1317,(R Z5164 u38 38),Z7808,Z1317⟩,⟨Z2318,Z5859,Z2318,Z2318⟩,⟨(R u118 Z3211 118),(R Z6516 u94 94),(R u118 Z3211 118),(R u118 Z3211 118)⟩⟩,⟨⟨(R (R Z507 u76 76) u106 106),Z4694,(R Z7251 u82 82),(R (R Z507 u76 76) u106 106)⟩,⟨(R u63 (R u15 Z1563 15) 63),(R (R (R Z5269 u20 20) u36 36) u84 84),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨Z2478,(R Z6038 u70 70),Z2478,Z2478⟩,⟨Z3380,(R Z6631 u104 104),Z3380,Z3380⟩⟩,⟨⟨(R (R Z723 u70 70) u94 94),Z4882,(R (R Z7446 u85 85) u104 104),(R (R Z723 u70 70) u94 94)⟩,⟨(R (R Z1865 u104 104) u116 116),Z5562,(R (R Z1865 u104 104) u116 116),(R (R Z1865 u104 104) u116 116)⟩,⟨(R u49 Z2718 49),(R Z6160 u116 116),(R u49 Z2718 49),(R u49 Z2718 49)⟩,⟨Z3620,(R Z6763 u82 82),Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3875,(R (R Z7031 u70 70) u116 116),(R u1 Z39 1)⟩,⟨(R u88 (R u86 Z1210 86) 88),(R (R Z5059 u20 20) u84 84),(R (R Z7698 u94 94) u104 104),(R u88 (R u86 Z1210 86) 88)⟩,⟨Z2149,(R Z5782 u36 36),Z2149,Z2149⟩,⟨(R u127 (R u124 Z3050 124) 127),(R Z6336 u85 85),(R u127 (R u124 Z3050 124) 127),(R u127 (R u124 Z3050 124) 127)⟩⟩,⟨⟨(R u79 Z331 79),(R (R Z4252 u20 20) u84 84),(R Z7160 u116 116),(R u79 Z331 79)⟩,⟨Z1364,Z5187,Z7845,Z1364⟩,⟨Z2347,(R Z5954 u70 70),Z2347,Z2347⟩,⟨(R u127 Z3250 127),Z6546,(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨(R Z562 u76 76),Z4754,(R (R Z7277 u82 82) u104 104),(R Z562 u76 76)⟩,⟨(R Z1655 u94 94),(R (R Z5291 u20 20) u84 84),(R Z1655 u94 94),(R Z1655 u94 94)⟩,⟨(R u49 Z2518 49),(R Z6071 u70 70),(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨Z3451,(R Z6662 u116 116),Z3451,Z3451⟩⟩,⟨⟨(R u79 Z749 79),(R Z4916 u76 76),(R Z7567 u94 94),(R u79 Z749 79)⟩,⟨Z1905,(R Z5625 u106 106),Z1905,Z1905⟩,⟨(R u118 (R u86 Z2795 86) 118),(R Z6198 u82 82),(R u118 (R u86 Z2795 86) 118),(R u118 (R u86 Z2795 86) 118)⟩,⟨Z3666,(R Z6835 u94 94),Z3666,Z3666⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),(R (R Z4084 u36 36) u76 76),(R Z7061 u104 104),(R u65 Z115 65)⟩,⟨Z1267,(R Z5106 u38 38),(R Z7723 u94 94),Z1267⟩,⟨Z2218,(R Z5803 u38 38),Z2218,Z2218⟩,⟨(R u124 Z3120 124),Z6434,(R u124 Z3120 124),(R u124 Z3120 124)⟩⟩,⟨⟨(R (R Z401 u70 70) u104 104),(R Z4518 u38 38),(R (R Z7197 u82 82) u85 85),(R (R Z401 u70 70) u104 104)⟩,⟨Z1406,(R (R (R Z5228 u20 20) u84 84) u106 106),Z1406,Z1406⟩,⟨Z2377,(R Z5987 u94 94),Z2377,Z2377⟩,⟨(R u63 Z3272 63),Z6572,(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩,⟨⟨(R u15 Z620 15),(R (R (R Z4777 u20 20) u84 84) u106 106),Z7338,(R u15 Z620 15)⟩,⟨Z1750,(R (R Z5464 u36 36) u38 38),Z1750,Z1750⟩,⟨(R u113 Z2539 113),(R Z6098 u70 70),(R u113 Z2539 113),(R u113 Z2539 113)⟩,⟨Z3505,(R Z6692 u116 116),Z3505,Z3505⟩⟩,⟨⟨(R u15 Z767 15),(R Z4967 u76 76),(R Z7614 u104 104),(R u15 Z767 15)⟩,⟨Z1983,(R Z5689 u106 106),Z1983,Z1983⟩,⟨(R u127 Z2846 127),(R Z6219 u82 82),(R u127 Z2846 127),(R u127 Z2846 127)⟩,⟨Z3719,(R (R Z6884 u70 70) u82 82),Z3719,Z3719⟩⟩⟩,⟨⟨⟨Z174,Z4168,Z7110,Z174⟩,⟨Z1294,(R Z5141 u106 106),(R Z7753 u104 104),Z1294⟩,⟨Z2255,Z5831,Z2255,Z2255⟩,⟨(R u127 Z3165 127),(R Z6482 u116 116),(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R u65 Z452 65),(R Z4600 u38 38),(R Z7233 u82 82),(R u65 Z452 65)⟩,⟨(R Z1496 u94 94),(R (R Z5247 u20 20) u84 84),(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨(R u63 (R u15 Z2417 15) 63),Z6011,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨Z3321,(R Z6604 u104 104),Z3321,Z3321⟩⟩,⟨⟨Z685,(R (R Z4859 u36 36) u38 38),(R Z7411 u85 85),Z685⟩,⟨Z1797,(R Z5543 u36 36),Z1797,Z1797⟩,⟨(R u49 Z2598 49),Z6138,(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3578,Z6736,Z3578,Z3578⟩⟩,⟨⟨(R (R Z885 u20 20) u22 22),(R Z5011 u76 76),(R Z7645 u104 104),(R (R Z885 u20 20) u22 22)⟩,⟨(R (R Z2051 u36 36) u38 38),Z5731,(R (R Z2051 u36 36) u38 38),(R (R Z2051 u36 36) u38 38)⟩,⟨(R u49 Z2932 49),Z6255,(R u49 Z2932 49),(R u49 Z2932 49)⟩,⟨Z3758,(R (R Z6938 u70 70) u85 85),Z3758,Z3758⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3832,(R (R (R Z6989 u70 70) u94 94) u116 116),(R u65 Z25 65)⟩,⟨Z1038,(R (R Z5038 u76 76) u106 106),Z7678,Z1038⟩,⟨Z2137,(R Z5763 u36 36),Z2137,Z2137⟩,⟨Z2990,(R Z6302 u85 85),Z2990,Z2990⟩⟩,⟨⟨(R (R Z270 u22 22) u38 38),(R (R (R Z4226 u20 20) u84 84) u106 106),(R Z7134 u116 116),(R (R Z270 u22 22) u38 38)⟩,⟨(R (R Z1335 u82 82) u94 94),Z5168,(R Z7822 u104 104),(R (R Z1335 u82 82) u94 94)⟩,⟨Z2328,Z5875,Z2328,Z2328⟩,⟨(R u118 Z3220 118),(R (R Z6524 u94 94) u116 116),(R u118 Z3220 118),(R u118 Z3220 118)⟩⟩,⟨⟨(R (R Z511 u76 76) u106 106),Z4720,(R Z7256 u82 82),(R (R Z511 u76 76) u106 106)⟩,⟨(R u127 (R u79 Z1589 79) 127),(R (R (R Z5273 u20 20) u36 36) u84 84),(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R Z2501 u104 104),(R Z6050 u70 70),(R Z2501 u104 104),(R Z2501 u104 104)⟩,⟨Z3395,(R Z6639 u104 104),Z3395,Z3395⟩⟩,⟨⟨(R u15 Z731 15),(R Z4886 u106 106),(R Z7453 u85 85),(R u15 Z731 15)⟩,⟨(R (R Z1869 u104 104) u116 116),(R Z5568 u106 106),(R (R Z1869 u104 104) u116 116),(R (R Z1869 u104 104) u116 116)⟩,⟨(R u118 (R u113 Z2732 113) 118),(R Z6172 u82 82),(R u118 (R u113 Z2732 113) 118),(R u118 (R u113 Z2732 113) 118)⟩,⟨Z3637,(R Z6789 u85 85),Z3637,Z3637⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3881,(R Z7041 u82 82),(R u1 Z43 1)⟩,⟨(R u88 (R u86 Z1223 86) 88),(R (R (R Z5063 u20 20) u36 36) u84 84),(R (R Z7705 u94 94) u104 104),(R u88 (R u86 Z1223 86) 88)⟩,⟨Z2153,(R (R Z5789 u38 38) u106 106),Z2153,Z2153⟩,⟨(R u127 Z3061 127),(R Z6406 u94 94),(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R u79 Z341 79),Z4372,(R Z7167 u116 116),(R u79 Z341 79)⟩,⟨Z1371,(R (R Z5210 u20 20) u84 84),Z1371,Z1371⟩,⟨Z2352,Z5959,Z2352,Z2352⟩,⟨(R u127 Z3254 127),Z6551,(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨Z579,Z4762,(R Z7283 u82 82),Z579⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R (R Z5295 u20 20) u84 84) u106 106),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2527 113),(R Z6078 u70 70),(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨Z3460,Z6671,Z3460,Z3460⟩⟩,⟨⟨(R u79 Z753 79),(R (R (R Z4924 u20 20) u76 76) u84 84),Z7577,(R u79 Z753 79)⟩,⟨Z1918,Z5655,Z1918,Z1918⟩,⟨(R u118 (R u86 Z2799 86) 118),(R Z6203 u82 82),(R u118 (R u86 Z2799 86) 118),(R u118 (R u86 Z2799 86) 118)⟩,⟨Z3688,Z6847,Z3688,Z3688⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z4106 u76 76),(R Z7070 u85 85),(R u65 Z126 65)⟩,⟨Z1277,Z5112,(R Z7729 u94 94),Z1277⟩,⟨Z2229,(R Z5808 u38 38),Z2229,Z2229⟩,⟨Z3124,Z6448,Z3124,Z3124⟩⟩,⟨⟨(R u1 Z423 1),Z4538,(R (R Z7216 u82 82) u94 94),(R u1 Z423 1)⟩,⟨Z1421,(R (R Z5232 u20 20) u84 84),Z1421,Z1421⟩,⟨Z2384,Z5994,Z2384,Z2384⟩,⟨(R u127 Z3292 127),Z6580,(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩,⟨⟨(R u79 Z645 79),(R (R Z4783 u20 20) u84 84),(R Z7344 u94 94),(R u79 Z645 79)⟩,⟨(R Z1759 u106 106),(R Z5514 u106 106),(R Z1759 u106 106),(R Z1759 u106 106)⟩,⟨(R u49 Z2544 49),Z6106,(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨Z3521,(R Z6707 u116 116),Z3521,Z3521⟩⟩,⟨⟨(R u79 Z788 79),(R (R Z4972 u76 76) u106 106),Z7626,(R u79 Z788 79)⟩,⟨Z2015,Z5706,Z2015,Z2015⟩,⟨(R u127 Z2852 127),(R (R Z6224 u82 82) u116 116),(R u127 Z2852 127),(R u127 Z2852 127)⟩,⟨Z3727,(R (R Z6894 u70 70) u104 104),Z3727,Z3727⟩⟩⟩,⟨⟨⟨(R Z190 u84 84),Z4186,Z7114,(R Z190 u84 84)⟩,⟨Z1298,(R (R Z5148 u36 36) u38 38),Z7758,Z1298⟩,⟨(R (R Z2266 u36 36) u60 60),(R Z5839 u106 106),(R (R Z2266 u36 36) u60 60),(R (R Z2266 u36 36) u60 60)⟩,⟨Z3183,(R Z6495 u94 94),Z3183,Z3183⟩⟩,⟨⟨Z471,(R Z4612 u38 38),(R (R Z7238 u82 82) u94 94),Z471⟩,⟨Z1504,(R (R Z5254 u20 20) u84 84),Z1504,Z1504⟩,⟨(R u127 (R u79 Z2443 79) 127),Z6016,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨Z3327,Z6610,Z3327,Z3327⟩⟩,⟨⟨Z691,(R Z4864 u36 36),(R Z7425 u85 85),Z691⟩,⟨Z1801,(R Z5547 u36 36),Z1801,Z1801⟩,⟨(R u113 Z2634 113),(R Z6143 u104 104),(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3589,Z6740,Z3589,Z3589⟩⟩,⟨⟨(R Z889 u22 22),(R (R Z5015 u36 36) u76 76),(R Z7649 u116 116),(R Z889 u22 22)⟩,⟨Z2086,(R Z5735 u106 106),Z2086,Z2086⟩,⟨(R u113 Z2947 113),Z6262,(R u113 Z2947 113),(R u113 Z2947 113)⟩,⟨Z3762,(R Z6961 u70 70),Z3762,Z3762⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3771,(R Z6974 u70 70),(R u1 Z5 1)⟩,⟨(R Z941 u20 20),(R (R (R Z5022 u38 38) u76 76) u106 106),(R Z7660 u104 104),(R Z941 u20 20)⟩,⟨Z2107,Z5749,Z2107,Z2107⟩,⟨(R u113 Z2958 113),Z6272,(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R u1 Z199 1),(R (R Z4204 u20 20) u84 84),(R Z7120 u94 94),(R u1 Z199 1)⟩,⟨Z1303,(R Z5154 u36 36),(R Z7767 u116 116),Z1303⟩,⟨(R u124 Z2285 124),(R Z5846 u106 106),(R u124 Z2285 124),(R u124 Z2285 124)⟩,⟨(R Z3199 u54 54),(R (R Z6507 u94 94) u104 104),(R Z3199 u54 54),(R Z3199 u54 54)⟩⟩,⟨⟨Z481,(R Z4656 u106 106),(R (R Z7243 u82 82) u94 94),Z481⟩,⟨Z1513,(R (R Z5260 u20 20) u84 84),Z1513,Z1513⟩,⟨Z2467,Z6028,Z2467,Z2467⟩,⟨Z3357,Z6616,Z3357,Z3357⟩⟩,⟨⟨Z704,(R Z4870 u38 38),(R (R Z7431 u85 85) u116 116),Z704⟩,⟨Z1814,(R Z5553 u38 38),Z1814,Z1814⟩,⟨(R (R Z2669 u20 20) u60 60),Z6151,(R (R Z2669 u20 20) u60 60),(R (R Z2669 u20 20) u60 60)⟩,⟨Z3613,(R Z6745 u116 116),Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3849,(R Z7005 u70 70),(R u65 Z31 65)⟩,⟨Z1141,(R Z5044 u76 76),(R Z7689 u94 94),Z1141⟩,⟨Z2142,(R (R Z5769 u36 36) u106 106),Z2142,Z2142⟩,⟨(R u124 Z3002 124),(R Z6316 u85 85),(R u124 Z3002 124),(R u124 Z3002 124)⟩⟩,⟨⟨(R u15 Z305 15),(R (R Z4238 u20 20) u84 84),Z7151,(R u15 Z305 15)⟩,⟨Z1341,(R Z5175 u106 106),(R Z7829 u104 104),Z1341⟩,⟨Z2339,Z5922,Z2339,Z2339⟩,⟨(R u63 Z3238 63),Z6536,(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨(R u15 Z525 15),(R (R Z4742 u38 38) u76 76),(R Z7267 u82 82),(R u15 Z525 15)⟩,⟨Z1619,(R (R (R Z5279 u20 20) u38 38) u84 84),Z1619,Z1619⟩,⟨(R u49 Z2509 49),(R (R Z6060 u70 70) u94 94),(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨Z3417,(R Z6651 u104 104),Z3417,Z3417⟩⟩,⟨⟨(R u79 Z742 79),Z4900,(R Z7467 u85 85),(R u79 Z742 79)⟩,⟨(R Z1893 u38 38),Z5580,(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨(R u118 Z2787 118),(R Z6186 u82 82),(R u118 Z2787 118),(R u118 Z2787 118)⟩,⟨Z3645,Z6819,Z3645,Z3645⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z3982 u20 20) u84 84),(R (R Z7046 u82 82) u104 104),(R u65 Z70 65)⟩,⟨Z1256,(R (R Z5069 u20 20) u84 84),(R (R Z7714 u94 94) u104 104),Z1256⟩,⟨Z2191,(R Z5795 u38 38),Z2191,Z2191⟩,⟨(R u124 Z3107 124),Z6414,(R u124 Z3107 124),(R u124 Z3107 124)⟩⟩,⟨⟨Z353,Z4420,(R Z7183 u82 82),Z353⟩,⟨Z1390,(R (R Z5219 u20 20) u84 84),Z1390,Z1390⟩,⟨Z2361,Z5966,Z2361,Z2361⟩,⟨(R u127 Z3259 127),(R Z6559 u116 116),(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨Z587,(R (R Z4770 u20 20) u84 84),(R Z7295 u85 85),Z587⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R Z5303 u20 20) u84 84),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2532 113),(R Z6084 u70 70),(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨Z3489,(R Z6679 u116 116),Z3489,Z3489⟩⟩,⟨⟨(R u15 Z759 15),(R (R (R Z4929 u20 20) u76 76) u84 84),(R Z7587 u94 94),(R u15 Z759 15)⟩,⟨Z1955,(R (R Z5665 u36 36) u106 106),Z1955,Z1955⟩,⟨(R u63 Z2814 63),(R Z6210 u82 82),(R u63 Z2814 63),(R u63 Z2814 63)⟩,⟨Z3696,(R Z6865 u104 104),Z3696,Z3696⟩⟩⟩,⟨⟨⟨Z139,Z4136,Z7097,Z139⟩,⟨Z1287,(R Z5131 u106 106),Z7742,Z1287⟩,⟨Z2238,(R Z5818 u106 106),Z2238,Z2238⟩,⟨(R u127 Z3151 127),Z6456,(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R u65 Z437 65),(R Z4568 u36 36),(R Z7226 u82 82),(R u65 Z437 65)⟩,⟨Z1447,(R (R (R Z5238 u20 20) u38 38) u84 84),Z1447,Z1447⟩,⟨(R Z2395 u106 106),Z6000,(R Z2395 u106 106),(R Z2395 u106 106)⟩,⟨(R u127 (R u124 Z3297 124) 127),(R Z6590 u116 116),(R u127 (R u124 Z3297 124) 127),(R u127 (R u124 Z3297 124) 127)⟩⟩,⟨⟨(R u79 Z657 79),Z4820,(R Z7355 u104 104),(R u79 Z657 79)⟩,⟨Z1765,Z5531,Z1765,Z1765⟩,⟨(R u118 (R u113 Z2572 113) 118),(R Z6126 u94 94),(R u118 (R u113 Z2572 113) 118),(R u118 (R u113 Z2572 113) 118)⟩,⟨Z3553,(R (R Z6720 u70 70) u94 94),Z3553,Z3553⟩⟩,⟨⟨Z811,(R (R Z4992 u36 36) u76 76),(R Z7635 u94 94),Z811⟩,⟨(R Z2027 u104 104),(R Z5714 u36 36),(R Z2027 u104 104),(R Z2027 u104 104)⟩,⟨(R (R Z2883 u24 24) u54 54),Z6242,(R (R Z2883 u24 24) u54 54),(R (R Z2883 u24 24) u54 54)⟩,⟨Z3735,(R (R Z6907 u70 70) u82 82),Z3735,Z3735⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3799,(R (R Z6979 u70 70) u116 116),(R u1 Z18 1)⟩,⟨Z963,(R (R Z5028 u38 38) u76 76),(R Z7668 u104 104),Z963⟩,⟨Z2125,(R (R Z5755 u36 36) u38 38),Z2125,Z2125⟩,⟨Z2982,Z6280,Z2982,Z2982⟩⟩,⟨⟨(R u65 Z233 65),(R (R Z4212 u20 20) u84 84),(R Z7124 u94 94),(R u65 Z233 65)⟩,⟨Z1307,(R Z5159 u38 38),Z7787,Z1307⟩,⟨Z2301,Z5853,Z2301,Z2301⟩,⟨(R Z3203 u54 54),(R Z6512 u94 94),(R Z3203 u54 54),(R Z3203 u54 54)⟩⟩,⟨⟨Z491,(R Z4672 u106 106),(R Z7248 u82 82),Z491⟩,⟨(R Z1522 u22 22),(R (R Z5265 u20 20) u84 84),(R Z1522 u22 22),(R Z1522 u22 22)⟩,⟨Z2475,(R (R Z6034 u70 70) u82 82),Z2475,Z2475⟩,⟨Z3375,Z6627,Z3375,Z3375⟩⟩,⟨⟨(R Z720 u94 94),Z4877,(R (R Z7440 u85 85) u94 94),(R Z720 u94 94)⟩,⟨Z1848,(R Z5558 u38 38),Z1848,Z1848⟩,⟨(R (R (R Z2673 u20 20) u36 36) u60 60),Z6156,(R (R (R Z2673 u20 20) u36 36) u60 60),(R (R (R Z2673 u20 20) u36 36) u60 60)⟩,⟨Z3617,(R Z6756 u82 82),Z3617,Z3617⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3868,(R Z7022 u70 70),(R u1 Z36 1)⟩,⟨(R u88 Z1162 88),(R Z5051 u76 76),(R Z7693 u94 94),(R u88 Z1162 88)⟩,⟨Z2146,(R Z5774 u36 36),Z2146,Z2146⟩,⟨(R u63 Z3037 63),(R Z6326 u85 85),(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R u15 Z318 15),(R (R Z4243 u20 20) u84 84),(R Z7157 u104 104),(R u15 Z318 15)⟩,⟨Z1350,Z5183,(R Z7837 u116 116),Z1350⟩,⟨Z2343,(R Z5942 u116 116),Z2343,Z2343⟩,⟨(R u63 Z3247 63),(R Z6542 u104 104),(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨(R u79 Z555 79),(R Z4747 u76 76),(R (R Z7273 u82 82) u104 104),(R u79 Z555 79)⟩,⟨(R Z1631 u24 24),(R (R (R Z5285 u20 20) u84 84) u106 106),(R Z1631 u24 24),(R Z1631 u24 24)⟩,⟨(R u49 Z2515 49),(R Z6067 u70 70),(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨Z3433,Z6656,Z3433,Z3433⟩⟩,⟨⟨(R u79 Z746 79),(R Z4910 u76 76),(R (R (R Z7471 u85 85) u104 104) u116 116),(R u79 Z746 79)⟩,⟨Z1899,(R Z5598 u36 36),Z1899,Z1899⟩,⟨(R u118 (R u86 Z2792 86) 118),(R Z6194 u82 82),(R u118 (R u86 Z2792 86) 118),(R u118 (R u86 Z2792 86) 118)⟩,⟨Z3661,(R Z6829 u94 94),Z3661,Z3661⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4032,(R Z7052 u82 82),(R u1 Z91 1)⟩,⟨Z1262,Z5103,(R Z7719 u94 94),Z1262⟩,⟨Z2212,(R (R Z5799 u38 38) u106 106),Z2212,Z2212⟩,⟨(R u124 Z3116 124),Z6428,(R u124 Z3116 124),(R u124 Z3116 124)⟩⟩,⟨⟨(R Z378 u24 24),(R Z4478 u38 38),(R (R Z7194 u82 82) u85 85),(R Z378 u24 24)⟩,⟨Z1395,(R (R (R Z5225 u20 20) u36 36) u84 84),Z1395,Z1395⟩,⟨(R Z2370 u38 38),Z5982,(R Z2370 u38 38),(R Z2370 u38 38)⟩,⟨(R u63 Z3266 63),Z6568,(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨Z591,(R (R (R Z4774 u20 20) u36 36) u84 84),(R Z7332 u94 94),Z591⟩,⟨(R (R Z1735 u36 36) u38 38),(R (R Z5309 u20 20) u84 84),(R (R Z1735 u36 36) u38 38),(R (R Z1735 u36 36) u38 38)⟩,⟨(R u113 Z2536 113),(R (R Z6090 u70 70) u116 116),(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨Z3496,Z6688,Z3496,Z3496⟩⟩,⟨⟨(R u15 Z764 15),(R (R (R Z4933 u20 20) u76 76) u84 84),Z7596,(R u15 Z764 15)⟩,⟨(R (R Z1972 u70 70) u104 104),(R Z5674 u38 38),(R (R Z1972 u70 70) u104 104),(R (R Z1972 u70 70) u104 104)⟩,⟨(R u127 Z2834 127),(R Z6215 u82 82),(R u127 Z2834 127),(R u127 Z2834 127)⟩,⟨Z3703,Z6873,Z3703,Z3703⟩⟩⟩,⟨⟨⟨(R (R Z164 u20 20) u36 36),(R Z4152 u36 36),Z7106,(R (R Z164 u20 20) u36 36)⟩,⟨Z1291,(R Z5138 u36 36),(R Z7749 u104 104),Z1291⟩,⟨Z2243,Z5824,Z2243,Z2243⟩,⟨(R u127 Z3162 127),Z6474,(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R u65 Z447 65),(R (R Z4593 u38 38) u106 106),(R Z7230 u82 82),(R u65 Z447 65)⟩,⟨Z1492,(R (R Z5243 u20 20) u84 84),Z1492,Z1492⟩,⟨(R Z2400 u106 106),Z6006,(R Z2400 u106 106),(R Z2400 u106 106)⟩,⟨Z3318,Z6599,Z3318,Z3318⟩⟩,⟨⟨Z669,(R Z4849 u36 36),(R Z7382 u104 104),Z669⟩,⟨(R Z1788 u36 36),Z5538,(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R u49 Z2595 49),Z6132,(R u49 Z2595 49),(R u49 Z2595 49)⟩,⟨Z3561,(R Z6731 u82 82),Z3561,Z3561⟩⟩,⟨⟨(R u49 (R u1 Z831 1) 49),(R (R Z5005 u76 76) u106 106),(R (R Z7640 u94 94) u116 116),(R u49 (R u1 Z831 1) 49)⟩,⟨Z2039,(R Z5719 u38 38),Z2039,Z2039⟩,⟨Z2912,(R Z6250 u94 94),Z2912,Z2912⟩,⟨Z3746,(R (R Z6916 u70 70) u82 82),Z3746,Z3746⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3829,(R (R Z6986 u70 70) u94 94),(R u65 Z22 65)⟩,⟨(R Z967 u84 84),(R Z5032 u76 76),Z7673,(R Z967 u84 84)⟩,⟨(R Z2133 u106 106),(R (R Z5760 u36 36) u38 38),(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨(R Z2987 u60 60),Z6290,(R Z2987 u60 60),(R Z2987 u60 60)⟩⟩,⟨⟨Z258,(R (R (R Z4220 u20 20) u38 38) u84 84),Z7131,Z258⟩,⟨Z1318,(R Z5165 u106 106),(R Z7818 u104 104),Z1318⟩,⟨Z2319,Z5865,Z2319,Z2319⟩,⟨(R u118 Z3214 118),(R Z6518 u94 94),(R u118 Z3214 118),(R u118 Z3214 118)⟩⟩,⟨⟨(R (R Z508 u76 76) u106 106),Z4696,(R Z7252 u82 82),(R (R Z508 u76 76) u106 106)⟩,⟨(R u63 (R u15 Z1569 15) 63),(R (R (R (R Z5270 u20 20) u36 36) u84 84) u106 106),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨Z2479,(R Z6040 u70 70),Z2479,Z2479⟩,⟨Z3392,(R Z6632 u104 104),Z3392,Z3392⟩⟩,⟨⟨(R u15 Z726 15),(R Z4883 u106 106),(R Z7448 u85 85),(R u15 Z726 15)⟩,⟨(R Z1866 u104 104),Z5563,(R Z1866 u104 104),(R Z1866 u104 104)⟩,⟨(R u49 Z2719 49),Z6167,(R u49 Z2719 49),(R u49 Z2719 49)⟩,⟨Z3632,Z6767,Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3878,(R Z7037 u82 82),(R u1 Z40 1)⟩,⟨(R u88 (R u86 Z1211 86) 88),(R (R Z5060 u20 20) u84 84),(R Z7700 u94 94),(R u88 (R u86 Z1211 86) 88)⟩,⟨Z2150,(R Z5783 u36 36),Z2150,Z2150⟩,⟨(R u127 (R u124 Z3051 124) 127),(R (R Z6338 u85 85) u116 116),(R u127 (R u124 Z3051 124) 127),(R u127 (R u124 Z3051 124) 127)⟩⟩,⟨⟨(R u79 Z334 79),Z4320,Z7162,(R u79 Z334 79)⟩,⟨Z1366,Z5189,(R Z7850 u116 116),Z1366⟩,⟨Z2348,(R Z5955 u70 70),Z2348,Z2348⟩,⟨(R u127 Z3251 127),Z6547,(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨Z567,(R Z4758 u36 36),(R Z7278 u82 82),Z567⟩,⟨Z1659,(R (R (R Z5292 u20 20) u84 84) u106 106),Z1659,Z1659⟩,⟨(R u49 Z2524 49),(R Z6072 u70 70),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3452,(R Z6663 u116 116),Z3452,Z3452⟩⟩,⟨⟨(R u79 Z750 79),(R Z4917 u76 76),Z7568,(R u79 Z750 79)⟩,⟨Z1906,(R Z5634 u106 106),Z1906,Z1906⟩,⟨(R u118 Z2796 118),(R Z6199 u82 82),(R u118 Z2796 118),(R u118 Z2796 118)⟩,⟨Z3668,(R (R Z6836 u94 94) u116 116),Z3668,Z3668⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),(R (R Z4096 u76 76) u106 106),Z7062,(R u65 Z116 65)⟩,⟨Z1268,(R Z5108 u106 106),(R (R Z7724 u94 94) u116 116),Z1268⟩,⟨Z2219,(R Z5804 u38 38),Z2219,Z2219⟩,⟨(R u124 (R Z3121 u116 116) 124),Z6436,(R u124 (R Z3121 u116 116) 124),(R u124 (R Z3121 u116 116) 124)⟩⟩,⟨⟨Z406,Z4522,(R (R Z7198 u82 82) u85 85),Z406⟩,⟨(R (R Z1416 u20 20) u60 60),(R (R Z5229 u20 20) u84 84),(R (R Z1416 u20 20) u60 60),(R (R Z1416 u20 20) u60 60)⟩,⟨Z2378,Z5990,Z2378,Z2378⟩,⟨(R u63 Z3273 63),(R Z6575 u104 104),(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩,⟨⟨(R u15 Z621 15),(R (R Z4778 u20 20) u84 84),Z7339,(R u15 Z621 15)⟩,⟨Z1751,(R Z5489 u106 106),Z1751,Z1751⟩,⟨(R u113 Z2540 113),(R Z6099 u70 70),(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨Z3506,Z6699,Z3506,Z3506⟩⟩,⟨⟨(R u15 Z768 15),(R Z4968 u76 76),(R Z7617 u104 104),(R u15 Z768 15)⟩,⟨Z1984,(R Z5692 u106 106),Z1984,Z1984⟩,⟨(R u127 Z2847 127),(R Z6220 u82 82),(R u127 Z2847 127),(R u127 Z2847 127)⟩,⟨Z3722,(R Z6889 u70 70),Z3722,Z3722⟩⟩⟩,⟨⟨⟨Z180,Z4172,(R Z7111 u104 104),Z180⟩,⟨Z1295,Z5144,Z7754,Z1295⟩,⟨(R (R Z2263 u36 36) u60 60),Z5834,(R (R Z2263 u36 36) u60 60),(R (R Z2263 u36 36) u60 60)⟩,⟨(R u127 Z3166 127),(R Z6484 u116 116),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨Z455,(R Z4604 u38 38),(R Z7234 u82 82),Z455⟩,⟨(R (R Z1497 u85 85) u94 94),(R (R (R Z5248 u20 20) u36 36) u84 84),(R (R Z1497 u85 85) u94 94),(R (R Z1497 u85 85) u94 94)⟩,⟨(R u63 (R u15 Z2420 15) 63),Z6012,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨Z3324,Z6606,Z3324,Z3324⟩⟩,⟨⟨Z688,(R Z4860 u36 36),(R (R Z7412 u85 85) u94 94),Z688⟩,⟨Z1798,(R (R Z5544 u36 36) u106 106),Z1798,Z1798⟩,⟨(R u49 Z2610 49),Z6139,(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3582,(R Z6737 u94 94),Z3582,Z3582⟩⟩,⟨⟨(R (R Z886 u20 20) u22 22),(R (R (R Z5012 u36 36) u38 38) u76 76),Z7646,(R (R Z886 u20 20) u22 22)⟩,⟨(R (R Z2052 u36 36) u38 38),(R Z5732 u106 106),(R (R Z2052 u36 36) u38 38),(R (R Z2052 u36 36) u38 38)⟩,⟨(R u113 Z2940 113),Z6256,(R u113 Z2940 113),(R u113 Z2940 113)⟩,⟨Z3759,(R (R (R Z6939 u70 70) u85 85) u104 104),Z3759,Z3759⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3842,(R (R Z6991 u70 70) u94 94),(R u65 Z26 65)⟩,⟨(R Z1044 u22 22),(R (R Z5039 u76 76) u106 106),(R Z7679 u116 116),(R Z1044 u22 22)⟩,⟨Z2138,(R Z5764 u36 36),Z2138,Z2138⟩,⟨(R Z2991 u60 60),(R (R Z6308 u85 85) u94 94),(R Z2991 u60 60),(R Z2991 u60 60)⟩⟩,⟨⟨(R (R Z271 u22 22) u38 38),(R (R (R Z4228 u20 20) u84 84) u106 106),Z7136,(R (R Z271 u22 22) u38 38)⟩,⟨(R (R Z1336 u82 82) u94 94),Z5169,(R Z7823 u104 104),(R (R Z1336 u82 82) u94 94)⟩,⟨Z2329,Z5890,Z2329,Z2329⟩,⟨(R Z3226 u94 94),(R Z6531 u94 94),(R Z3226 u94 94),(R Z3226 u94 94)⟩⟩,⟨⟨Z512,(R Z4733 u76 76),(R Z7260 u82 82),Z512⟩,⟨(R u127 (R u79 Z1595 79) 127),(R (R (R Z5274 u20 20) u36 36) u84 84),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R Z2502 u104 104),(R Z6052 u70 70),(R Z2502 u104 104),(R Z2502 u104 104)⟩,⟨Z3397,(R Z6640 u104 104),Z3397,Z3397⟩⟩,⟨⟨(R u15 Z734 15),(R Z4888 u106 106),(R (R Z7461 u85 85) u104 104),(R u15 Z734 15)⟩,⟨(R (R Z1870 u104 104) u116 116),(R Z5569 u106 106),(R (R Z1870 u104 104) u116 116),(R (R Z1870 u104 104) u116 116)⟩,⟨(R u113 Z2738 113),(R (R Z6174 u82 82) u85 85),(R u113 Z2738 113),(R u113 Z2738 113)⟩,⟨Z3639,(R Z6792 u85 85),Z3639,Z3639⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3883,(R (R Z7042 u82 82) u94 94),(R u1 Z44 1)⟩,⟨(R u88 (R u86 Z1224 86) 88),(R (R (R Z5064 u20 20) u38 38) u84 84),(R Z7707 u94 94),(R u88 (R u86 Z1224 86) 88)⟩,⟨Z2154,(R Z5790 u38 38),Z2154,Z2154⟩,⟨(R u127 Z3062 127),(R Z6408 u94 94),(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R u79 Z343 79),Z4376,Z7169,(R u79 Z343 79)⟩,⟨Z1375,(R (R Z5211 u20 20) u84 84),Z1375,Z1375⟩,⟨Z2354,Z5960,Z2354,Z2354⟩,⟨(R u127 Z3255 127),Z6552,(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨Z580,Z4763,(R Z7286 u82 82),Z580⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R (R Z5297 u20 20) u84 84) u106 106),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2528 113),(R Z6079 u70 70),(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨Z3463,Z6672,Z3463,Z3463⟩⟩,⟨⟨(R u79 Z754 79),(R (R (R Z4925 u20 20) u76 76) u84 84),(R Z7578 u94 94),(R u79 Z754 79)⟩,⟨Z1919,(R Z5656 u106 106),Z1919,Z1919⟩,⟨(R u118 Z2800 118),(R Z6204 u82 82),(R u118 Z2800 118),(R u118 Z2800 118)⟩,⟨Z3689,Z6859,Z3689,Z3689⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z4108 u76 76),(R (R Z7071 u85 85) u94 94),(R u65 Z127 65)⟩,⟨Z1282,Z5114,(R (R Z7731 u94 94) u116 116),Z1282⟩,⟨Z2230,(R Z5810 u38 38),Z2230,Z2230⟩,⟨(R u63 Z3127 63),(R Z6450 u94 94),(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R u1 Z424 1),Z4542,(R Z7217 u82 82),(R u1 Z424 1)⟩,⟨(R u124 Z1424 124),(R (R Z5234 u20 20) u84 84),(R u124 Z1424 124),(R u124 Z1424 124)⟩,⟨Z2388,Z5995,Z2388,Z2388⟩,⟨(R u127 Z3293 127),Z6583,(R u127 Z3293 127),(R u127 Z3293 127)⟩⟩,⟨⟨(R u79 Z646 79),(R Z4816 u36 36),(R (R Z7346 u94 94) u104 104),(R u79 Z646 79)⟩,⟨(R Z1760 u106 106),(R Z5522 u36 36),(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨(R u49 Z2545 49),Z6108,(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨Z3522,(R Z6708 u116 116),Z3522,Z3522⟩⟩,⟨⟨(R u79 Z792 79),(R Z4975 u76 76),Z7629,(R u79 Z792 79)⟩,⟨Z2016,(R (R Z5708 u36 36) u38 38),Z2016,Z2016⟩,⟨Z2855,(R Z6230 u82 82),Z2855,Z2855⟩,⟨Z3729,(R Z6895 u70 70),Z3729,Z3729⟩⟩⟩,⟨⟨⟨(R (R Z191 u76 76) u84 84),Z4188,(R Z7115 u116 116),(R (R Z191 u76 76) u84 84)⟩,⟨Z1299,(R Z5149 u36 36),Z7759,Z1299⟩,⟨(R (R Z2267 u36 36) u60 60),(R Z5840 u106 106),(R (R Z2267 u36 36) u60 60),(R (R Z2267 u36 36) u60 60)⟩,⟨Z3189,(R Z6496 u94 94),Z3189,Z3189⟩⟩,⟨⟨Z472,(R Z4620 u38 38),(R (R Z7239 u82 82) u94 94),Z472⟩,⟨Z1506,(R (R Z5255 u20 20) u84 84),Z1506,Z1506⟩,⟨(R u127 (R u79 Z2446 79) 127),(R Z6018 u116 116),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨Z3328,Z6611,Z3328,Z3328⟩⟩,⟨⟨Z693,(R Z4865 u36 36),(R Z7426 u85 85),Z693⟩,⟨Z1808,(R Z5548 u36 36),Z1808,Z1808⟩,⟨(R u113 Z2635 113),(R Z6144 u104 104),(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3591,(R Z6741 u104 104),Z3591,Z3591⟩⟩,⟨⟨Z917,(R (R Z5017 u36 36) u76 76),Z7651,Z917⟩,⟨Z2095,(R Z5737 u106 106),Z2095,Z2095⟩,⟨(R u113 Z2952 113),Z6264,(R u113 Z2952 113),(R u113 Z2952 113)⟩,⟨Z3763,(R Z6970 u70 70),Z3763,Z3763⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3773,(R (R Z6975 u70 70) u104 104),(R u1 Z8 1)⟩,⟨Z960,(R (R Z5023 u38 38) u76 76),Z7662,Z960⟩,⟨Z2108,Z5751,Z2108,Z2108⟩,⟨Z2961,Z6274,Z2961,Z2961⟩⟩,⟨⟨(R u1 Z200 1),(R (R Z4206 u20 20) u84 84),(R (R Z7121 u94 94) u104 104),(R u1 Z200 1)⟩,⟨Z1304,(R Z5156 u36 36),(R Z7776 u104 104),Z1304⟩,⟨(R (R Z2290 u76 76) u106 106),(R Z5847 u106 106),(R (R Z2290 u76 76) u106 106),(R (R Z2290 u76 76) u106 106)⟩,⟨Z3200,(R (R Z6508 u94 94) u104 104),Z3200,Z3200⟩⟩,⟨⟨Z483,(R Z4657 u106 106),(R (R Z7244 u82 82) u94 94),Z483⟩,⟨Z1516,(R (R (R Z5261 u20 20) u84 84) u106 106),Z1516,Z1516⟩,⟨Z2468,(R Z6030 u70 70),Z2468,Z2468⟩,⟨Z3359,(R Z6618 u116 116),Z3359,Z3359⟩⟩,⟨⟨Z710,(R Z4872 u38 38),(R (R Z7434 u85 85) u94 94),Z710⟩,⟨Z1815,(R Z5554 u38 38),Z1815,Z1815⟩,⟨(R (R Z2670 u20 20) u36 36),Z6152,(R (R Z2670 u20 20) u36 36),(R (R Z2670 u20 20) u36 36)⟩,⟨Z3614,Z6747,Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3854,(R (R Z7009 u70 70) u104 104),(R u65 Z32 65)⟩,⟨Z1142,(R Z5046 u76 76),(R (R Z7690 u94 94) u104 104),Z1142⟩,⟨Z2143,(R (R Z5770 u36 36) u106 106),Z2143,Z2143⟩,⟨(R u124 Z3004 124),(R Z6318 u85 85),(R u124 Z3004 124),(R u124 Z3004 124)⟩⟩,⟨⟨(R u15 Z308 15),(R (R Z4240 u20 20) u84 84),(R Z7153 u104 104),(R u15 Z308 15)⟩,⟨Z1343,(R Z5177 u106 106),(R (R Z7831 u104 104) u116 116),Z1343⟩,⟨Z2340,(R Z5926 u104 104),Z2340,Z2340⟩,⟨(R u63 Z3239 63),Z6539,(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩,⟨⟨(R u15 Z531 15),(R Z4743 u76 76),(R Z7268 u82 82),(R u15 Z531 15)⟩,⟨(R Z1627 u24 24),(R (R (R Z5281 u20 20) u38 38) u84 84),(R Z1627 u24 24),(R Z1627 u24 24)⟩,⟨(R u49 Z2510 49),(R Z6062 u70 70),(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨Z3418,(R Z6652 u104 104),Z3418,Z3418⟩⟩,⟨⟨(R u79 Z743 79),Z4902,(R (R Z7468 u85 85) u104 104),(R u79 Z743 79)⟩,⟨(R Z1894 u38 38),Z5581,(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨(R u118 (R u86 Z2788 86) 118),(R Z6188 u82 82),(R u118 (R u86 Z2788 86) 118),(R u118 (R u86 Z2788 86) 118)⟩,⟨Z3647,(R Z6822 u104 104),Z3647,Z3647⟩⟩⟩,⟨⟨⟨(R (R Z87 u70 70) u82 82),(R (R Z3984 u20 20) u84 84),(R Z7047 u82 82),(R (R Z87 u70 70) u82 82)⟩,⟨Z1257,(R (R Z5070 u20 20) u84 84),(R (R (R Z7715 u94 94) u104 104) u116 116),Z1257⟩,⟨Z2203,(R (R Z5796 u38 38) u106 106),Z2203,Z2203⟩,⟨(R u124 Z3109 124),Z6416,(R u124 Z3109 124),(R u124 Z3109 124)⟩⟩,⟨⟨Z366,(R Z4444 u106 106),(R (R Z7190 u82 82) u85 85),Z366⟩,⟨Z1392,(R (R Z5222 u20 20) u84 84),Z1392,Z1392⟩,⟨Z2364,Z5968,Z2364,Z2364⟩,⟨(R u127 Z3260 127),(R Z6560 u116 116),(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨Z588,(R (R Z4771 u20 20) u84 84),(R Z7299 u85 85),Z588⟩,⟨Z1712,(R (R Z5304 u20 20) u84 84),Z1712,Z1712⟩,⟨(R u113 Z2533 113),(R Z6086 u70 70),(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨Z3491,(R Z6680 u116 116),Z3491,Z3491⟩⟩,⟨⟨(R u15 Z761 15),(R (R (R (R Z4930 u20 20) u76 76) u84 84) u106 106),Z7589,(R u15 Z761 15)⟩,⟨(R u118 Z1956 118),(R Z5668 u36 36),(R u118 Z1956 118),(R u118 Z1956 118)⟩,⟨(R u63 Z2815 63),(R Z6211 u82 82),(R u63 Z2815 63),(R u63 Z2815 63)⟩,⟨Z3697,(R (R Z6866 u104 104) u116 116),Z3697,Z3697⟩⟩⟩,⟨⟨⟨Z141,Z4140,(R Z7100 u104 104),Z141⟩,⟨Z1288,Z5134,Z7743,Z1288⟩,⟨Z2240,(R Z5819 u106 106),Z2240,Z2240⟩,⟨(R u127 Z3152 127),Z6460,(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R u65 Z440 65),(R Z4570 u36 36),(R (R Z7227 u82 82) u94 94),(R u65 Z440 65)⟩,⟨Z1452,(R (R Z5239 u20 20) u84 84),Z1452,Z1452⟩,⟨(R Z2396 u106 106),(R Z6002 u104 104),(R Z2396 u106 106),(R Z2396 u106 106)⟩,⟨(R u127 Z3298 127),(R Z6591 u116 116),(R u127 Z3298 127),(R u127 Z3298 127)⟩⟩,⟨⟨(R u79 Z658 79),Z4822,Z7356,(R u79 Z658 79)⟩,⟨Z1783,(R Z5532 u36 36),Z1783,Z1783⟩,⟨(R u118 (R u113 Z2573 113) 118),(R Z6128 u94 94),(R u118 (R u113 Z2573 113) 118),(R u118 (R u113 Z2573 113) 118)⟩,⟨Z3557,(R Z6721 u70 70),Z3557,Z3557⟩⟩,⟨⟨(R u49 (R u1 Z821 1) 49),(R (R Z4995 u76 76) u106 106),(R (R Z7636 u94 94) u104 104),(R u49 (R u1 Z821 1) 49)⟩,⟨(R Z2028 u104 104),(R Z5716 u36 36),(R Z2028 u104 104),(R Z2028 u104 104)⟩,⟨(R Z2884 u24 24),Z6244,(R Z2884 u24 24),(R Z2884 u24 24)⟩,⟨Z3737,(R (R (R Z6910 u70 70) u82 82) u104 104),Z3737,Z3737⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3800,(R (R Z6982 u70 70) u94 94),(R u65 Z19 65)⟩,⟨(R Z964 u84 84),(R (R Z5029 u76 76) u106 106),(R Z7669 u104 104),(R Z964 u84 84)⟩,⟨Z2128,(R (R Z5756 u36 36) u38 38),Z2128,Z2128⟩,⟨Z2983,(R Z6282 u116 116),Z2983,Z2983⟩⟩,⟨⟨(R u65 Z238 65),(R (R (R Z4214 u20 20) u36 36) u84 84),(R (R Z7125 u94 94) u116 116),(R u65 Z238 65)⟩,⟨Z1308,(R Z5160 u38 38),(R Z7798 u104 104),Z1308⟩,⟨Z2302,Z5856,Z2302,Z2302⟩,⟨(R u118 Z3208 118),(R Z6514 u94 94),(R u118 Z3208 118),(R u118 Z3208 118)⟩⟩,⟨⟨Z502,Z4678,(R Z7249 u82 82),Z502⟩,⟨(R Z1525 u22 22),(R (R Z5267 u20 20) u84 84),(R Z1525 u22 22),(R Z1525 u22 22)⟩,⟨Z2476,(R (R Z6035 u70 70) u82 82),Z2476,Z2476⟩,⟨Z3376,Z6628,Z3376,Z3376⟩⟩,⟨⟨(R (R Z721 u70 70) u94 94),Z4878,(R (R (R Z7441 u85 85) u94 94) u116 116),(R (R Z721 u70 70) u94 94)⟩,⟨Z1853,(R Z5559 u106 106),Z1853,Z1853⟩,⟨Z2700,(R Z6158 u116 116),Z2700,Z2700⟩,⟨Z3618,(R (R Z6757 u82 82) u104 104),Z3618,Z3618⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3873,(R Z7026 u70 70),(R u1 Z37 1)⟩,⟨(R u88 Z1165 88),(R Z5053 u76 76),(R (R Z7694 u94 94) u116 116),(R u88 Z1165 88)⟩,⟨Z2147,(R Z5775 u36 36),Z2147,Z2147⟩,⟨(R u127 (R u124 Z3045 124) 127),(R Z6330 u85 85),(R u127 (R u124 Z3045 124) 127),(R u127 (R u124 Z3045 124) 127)⟩⟩,⟨⟨(R u15 Z320 15),(R (R Z4244 u20 20) u84 84),Z7158,(R u15 Z320 15)⟩,⟨Z1355,Z5184,Z7839,Z1355⟩,⟨Z2344,(R Z5943 u116 116),Z2344,Z2344⟩,⟨(R u127 Z3248 127),(R Z6543 u104 104),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨(R u79 Z556 79),(R Z4750 u76 76),(R (R Z7274 u82 82) u104 104),(R u79 Z556 79)⟩,⟨(R u88 Z1649 88),(R (R Z5288 u20 20) u84 84),(R u88 Z1649 88),(R u88 Z1649 88)⟩,⟨(R u49 Z2516 49),(R Z6068 u70 70),(R u49 Z2516 49),(R u49 Z2516 49)⟩,⟨Z3434,Z6659,Z3434,Z3434⟩⟩,⟨⟨(R u79 Z747 79),(R (R Z4912 u38 38) u76 76),(R (R Z7473 u85 85) u104 104),(R u79 Z747 79)⟩,⟨Z1900,(R Z5601 u106 106),Z1900,Z1900⟩,⟨(R u118 Z2793 118),(R Z6195 u82 82),(R u118 Z2793 118),(R u118 Z2793 118)⟩,⟨Z3663,(R (R Z6832 u94 94) u104 104),Z3663,Z3663⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),(R (R (R Z4056 u20 20) u76 76) u84 84),(R Z7057 u94 94),(R u1 Z92 1)⟩,⟨Z1264,Z5104,(R (R Z7720 u94 94) u116 116),Z1264⟩,⟨Z2214,(R (R Z5801 u38 38) u106 106),Z2214,Z2214⟩,⟨(R u124 (R Z3118 u116 116) 124),Z6430,(R u124 (R Z3118 u116 116) 124),(R u124 (R Z3118 u116 116) 124)⟩⟩,⟨⟨(R u88 Z385 88),Z4494,(R (R (R Z7195 u82 82) u85 85) u104 104),(R u88 Z385 88)⟩,⟨Z1397,(R (R (R Z5226 u20 20) u38 38) u84 84),Z1397,Z1397⟩,⟨(R Z2372 u38 38),Z5984,(R Z2372 u38 38),(R Z2372 u38 38)⟩,⟨(R u63 Z3267 63),Z6570,(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩,⟨⟨Z618,(R (R (R Z4775 u20 20) u38 38) u84 84),Z7333,Z618⟩,⟨(R Z1736 u36 36),(R (R Z5311 u20 20) u84 84),(R Z1736 u36 36),(R Z1736 u36 36)⟩,⟨(R u113 Z2537 113),(R (R Z6091 u70 70) u116 116),(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3498,(R Z6690 u116 116),Z3498,Z3498⟩⟩,⟨⟨(R u15 Z765 15),(R (R (R Z4934 u20 20) u76 76) u84 84),Z7604,(R u15 Z765 15)⟩,⟨Z1977,(R Z5679 u38 38),Z1977,Z1977⟩,⟨(R u127 Z2837 127),(R Z6216 u82 82),(R u127 Z2837 127),(R u127 Z2837 127)⟩,⟨Z3704,Z6880,Z3704,Z3704⟩⟩⟩,⟨⟨⟨(R (R Z165 u20 20) u36 36),(R Z4156 u38 38),(R Z7107 u94 94),(R (R Z165 u20 20) u36 36)⟩,⟨Z1292,(R Z5139 u38 38),(R Z7750 u104 104),Z1292⟩,⟨Z2246,Z5828,Z2246,Z2246⟩,⟨(R u127 Z3163 127),Z6476,(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R u65 Z449 65),(R (R Z4596 u38 38) u106 106),(R (R Z7231 u82 82) u104 104),(R u65 Z449 65)⟩,⟨(R (R Z1494 u85 85) u94 94),(R (R Z5244 u20 20) u84 84),(R (R Z1494 u85 85) u94 94),(R (R Z1494 u85 85) u94 94)⟩,⟨Z2401,Z6007,Z2401,Z2401⟩,⟨Z3319,Z6600,Z3319,Z3319⟩⟩,⟨⟨Z671,Z4851,Z7387,Z671⟩,⟨(R Z1789 u36 36),Z5541,(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨(R u49 Z2596 49),Z6135,(R u49 Z2596 49),(R u49 Z2596 49)⟩,⟨Z3566,Z6732,Z3566,Z3566⟩⟩,⟨⟨(R u113 (R u65 Z853 65) 113),(R Z5006 u76 76),(R Z7642 u94 94),(R u113 (R u65 Z853 65) 113)⟩,⟨Z2040,(R Z5724 u38 38),Z2040,Z2040⟩,⟨(R u49 Z2920 49),(R Z6252 u94 94),(R u49 Z2920 49),(R u49 Z2920 49)⟩,⟨Z3749,(R Z6920 u70 70),Z3749,Z3749⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3830,(R (R Z6987 u70 70) u94 94),(R u65 Z23 65)⟩,⟨Z969,(R Z5035 u76 76),Z7674,Z969⟩,⟨(R Z2134 u106 106),(R (R Z5761 u36 36) u106 106),(R Z2134 u106 106),(R Z2134 u106 106)⟩,⟨(R Z2988 u60 60),Z6292,(R Z2988 u60 60),(R Z2988 u60 60)⟩⟩,⟨⟨(R Z268 u22 22),(R (R Z4222 u20 20) u84 84),Z7132,(R Z268 u22 22)⟩,⟨Z1324,Z5166,(R Z7819 u104 104),Z1324⟩,⟨Z2326,Z5867,Z2326,Z2326⟩,⟨Z3215,(R Z6520 u94 94),Z3215,Z3215⟩⟩,⟨⟨(R (R Z509 u76 76) u106 106),Z4708,(R Z7253 u82 82),(R (R Z509 u76 76) u106 106)⟩,⟨(R u63 (R u15 Z1572 15) 63),(R (R (R Z5271 u20 20) u36 36) u84 84),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨Z2492,(R (R Z6042 u70 70) u85 85),Z2492,Z2492⟩,⟨Z3393,(R Z6635 u104 104),Z3393,Z3393⟩⟩,⟨⟨(R u15 Z727 15),(R Z4884 u106 106),(R (R Z7450 u85 85) u116 116),(R u15 Z727 15)⟩,⟨(R (R Z1867 u104 104) u116 116),(R Z5566 u106 106),(R (R Z1867 u104 104) u116 116),(R (R Z1867 u104 104) u116 116)⟩,⟨(R u118 (R u113 Z2727 113) 118),Z6168,(R u118 (R u113 Z2727 113) 118),(R u118 (R u113 Z2727 113) 118)⟩,⟨Z3633,(R Z6783 u85 85),Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3879,(R (R Z7038 u82 82) u85 85),(R u1 Z41 1)⟩,⟨(R u88 (R u86 Z1212 86) 88),(R (R Z5061 u20 20) u84 84),(R Z7701 u94 94),(R u88 (R u86 Z1212 86) 88)⟩,⟨Z2151,(R Z5785 u36 36),Z2151,Z2151⟩,⟨(R u127 Z3056 127),(R (R Z6340 u85 85) u116 116),(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R u79 Z335 79),Z4324,Z7163,(R u79 Z335 79)⟩,⟨Z1369,Z5191,Z1369,Z1369⟩,⟨Z2349,(R Z5956 u70 70),Z2349,Z2349⟩,⟨(R u127 Z3252 127),Z6548,(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨Z568,Z4760,(R Z7279 u82 82),Z568⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R (R Z5293 u20 20) u84 84) u106 106),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2525 113),(R (R Z6075 u70 70) u104 104),(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨Z3456,(R Z6664 u116 116),Z3456,Z3456⟩⟩,⟨⟨(R u79 Z751 79),(R Z4920 u76 76),(R Z7571 u104 104),(R u79 Z751 79)⟩,⟨Z1911,(R Z5653 u36 36),Z1911,Z1911⟩,⟨(R u118 (R u86 Z2797 86) 118),(R Z6200 u82 82),(R u118 (R u86 Z2797 86) 118),(R u118 (R u86 Z2797 86) 118)⟩,⟨Z3670,(R Z6838 u94 94),Z3670,Z3670⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z4098 u76 76),Z7063,(R u65 Z117 65)⟩,⟨Z1273,Z5110,(R Z7726 u94 94),Z1273⟩,⟨Z2223,(R Z5806 u38 38),Z2223,Z2223⟩,⟨(R u124 (R Z3122 u116 116) 124),(R Z6438 u116 116),(R u124 (R Z3122 u116 116) 124),(R u124 (R Z3122 u116 116) 124)⟩⟩,⟨⟨(R u1 Z414 1),(R Z4526 u106 106),(R (R Z7201 u82 82) u85 85),(R u1 Z414 1)⟩,⟨(R (R Z1418 u20 20) u60 60),(R (R Z5230 u20 20) u84 84),(R (R Z1418 u20 20) u60 60),(R (R Z1418 u20 20) u60 60)⟩,⟨Z2382,Z5991,Z2382,Z2382⟩,⟨(R u63 Z3274 63),(R Z6576 u104 104),(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩,⟨⟨(R u15 Z622 15),(R (R Z4780 u20 20) u84 84),(R Z7340 u116 116),(R u15 Z622 15)⟩,⟨Z1754,Z5509,Z1754,Z1754⟩,⟨Z2541,(R Z6100 u70 70),Z2541,Z2541⟩,⟨Z3517,Z6700,Z3517,Z3517⟩⟩,⟨⟨(R u79 Z786 79),(R (R Z4969 u36 36) u76 76),Z7622,(R u79 Z786 79)⟩,⟨Z2002,Z5701,Z2002,Z2002⟩,⟨(R u127 Z2849 127),(R (R Z6222 u82 82) u116 116),(R u127 Z2849 127),(R u127 Z2849 127)⟩,⟨Z3725,(R (R Z6890 u70 70) u94 94),Z3725,Z3725⟩⟩⟩,⟨⟨⟨(R (R Z188 u76 76) u84 84),Z4174,Z7112,(R (R Z188 u76 76) u84 84)⟩,⟨Z1296,Z5145,Z7755,Z1296⟩,⟨(R Z2264 u36 36),Z5836,(R Z2264 u36 36),(R Z2264 u36 36)⟩,⟨Z3175,Z6490,Z3175,Z3175⟩⟩,⟨⟨Z459,(R Z4606 u38 38),(R (R Z7235 u82 82) u116 116),Z459⟩,⟨Z1501,(R (R (R Z5249 u20 20) u38 38) u84 84),Z1501,Z1501⟩,⟨(R u63 (R u15 Z2421 15) 63),Z6014,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨Z3325,Z6607,Z3325,Z3325⟩⟩,⟨⟨Z689,(R (R Z4861 u36 36) u106 106),(R (R Z7423 u85 85) u94 94),Z689⟩,⟨Z1799,(R Z5545 u36 36),Z1799,Z1799⟩,⟨(R u113 Z2632 113),Z6140,(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3585,Z6738,Z3585,Z3585⟩⟩,⟨⟨(R (R Z887 u20 20) u22 22),(R (R Z5013 u36 36) u76 76),Z7647,(R (R Z887 u20 20) u22 22)⟩,⟨Z2083,(R Z5733 u106 106),Z2083,Z2083⟩,⟨(R u113 Z2943 113),Z6258,(R u113 Z2943 113),(R u113 Z2943 113)⟩,⟨Z3760,(R Z6959 u70 70),Z3760,Z3760⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3843,(R (R Z6994 u70 70) u104 104),(R u65 Z27 65)⟩,⟨(R Z1046 u22 22),(R (R Z5041 u76 76) u106 106),(R Z7682 u116 116),(R Z1046 u22 22)⟩,⟨Z2139,(R Z5765 u36 36),Z2139,Z2139⟩,⟨(R u124 Z2992 124),(R Z6310 u85 85),(R u124 Z2992 124),(R u124 Z2992 124)⟩⟩,⟨⟨(R (R Z272 u22 22) u38 38),(R (R Z4232 u20 20) u84 84),Z7140,(R (R Z272 u22 22) u38 38)⟩,⟨(R Z1338 u82 82),(R Z5172 u106 106),(R (R Z7824 u104 104) u116 116),(R Z1338 u82 82)⟩,⟨Z2330,Z5914,Z2330,Z2330⟩,⟨(R u63 Z3232 63),(R Z6532 u94 94),(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨(R u15 Z518 15),(R (R (R Z4734 u20 20) u76 76) u84 84),(R Z7261 u82 82),(R u15 Z518 15)⟩,⟨(R u127 (R u79 Z1598 79) 127),(R (R (R Z5276 u20 20) u36 36) u84 84),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨Z2503,(R Z6054 u70 70),Z2503,Z2503⟩,⟨Z3405,(R (R Z6642 u104 104) u116 116),Z3405,Z3405⟩⟩,⟨⟨(R u15 Z737 15),Z4890,(R Z7463 u85 85),(R u15 Z737 15)⟩,⟨Z1885,(R Z5571 u106 106),Z1885,Z1885⟩,⟨(R u113 Z2743 113),(R (R Z6176 u82 82) u85 85),(R u113 Z2743 113),(R u113 Z2743 113)⟩,⟨Z3641,Z6814,Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3885,(R Z7043 u82 82),(R u1 Z45 1)⟩,⟨(R u88 (R Z1233 u84 84) 88),(R (R Z5065 u20 20) u84 84),(R Z7708 u94 94),(R u88 (R Z1233 u84 84) 88)⟩,⟨Z2155,(R Z5791 u38 38),Z2155,Z2155⟩,⟨(R u127 Z3063 127),Z6410,(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R u79 Z344 79),Z4378,(R Z7171 u116 116),(R u79 Z344 79)⟩,⟨Z1381,(R (R (R Z5212 u20 20) u36 36) u84 84),Z1381,Z1381⟩,⟨Z2355,(R Z5962 u82 82),Z2355,Z2355⟩,⟨(R u127 Z3256 127),Z6555,(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨Z581,Z4764,(R (R Z7287 u82 82) u116 116),Z581⟩,⟨(R u113 (R u65 Z1695 65) 113),(R (R Z5299 u20 20) u84 84),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2529 113),(R Z6080 u70 70),(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨Z3465,Z6674,Z3465,Z3465⟩⟩,⟨⟨(R u79 Z755 79),(R (R (R Z4926 u20 20) u76 76) u84 84),(R (R Z7581 u94 94) u104 104),(R u79 Z755 79)⟩,⟨Z1920,Z5657,Z1920,Z1920⟩,⟨Z2806,(R (R Z6206 u82 82) u104 104),Z2806,Z2806⟩,⟨Z3690,Z6862,Z3690,Z3690⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),(R (R Z4122 u20 20) u84 84),(R Z7074 u85 85),(R u65 Z128 65)⟩,⟨Z1283,Z5127,(R Z7734 u104 104),Z1283⟩,⟨Z2235,(R Z5811 u38 38),Z2235,Z2235⟩,⟨(R u63 Z3128 63),(R Z6452 u94 94),(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R u1 Z426 1),Z4550,(R (R Z7220 u82 82) u104 104),(R u1 Z426 1)⟩,⟨(R u124 Z1427 124),(R (R Z5235 u20 20) u84 84),(R u124 Z1427 124),(R u124 Z1427 124)⟩,⟨Z2389,Z5996,Z2389,Z2389⟩,⟨(R u127 Z3294 127),Z6584,(R u127 Z3294 127),(R u127 Z3294 127)⟩⟩,⟨⟨(R u79 Z647 79),(R Z4817 u38 38),(R Z7348 u94 94),(R u79 Z647 79)⟩,⟨Z1761,(R Z5523 u38 38),Z1761,Z1761⟩,⟨(R u49 Z2549 49),(R Z6112 u85 85),(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3524,(R Z6713 u70 70),Z3524,Z3524⟩⟩,⟨⟨(R u79 Z793 79),(R Z4978 u76 76),(R Z7631 u116 116),(R u79 Z793 79)⟩,⟨Z2022,(R Z5709 u36 36),Z2022,Z2022⟩,⟨Z2859,(R Z6231 u82 82),Z2859,Z2859⟩,⟨Z3730,(R Z6900 u70 70),Z3730,Z3730⟩⟩⟩,⟨⟨⟨(R (R Z192 u76 76) u84 84),(R (R Z4194 u20 20) u84 84),Z7117,(R (R Z192 u76 76) u84 84)⟩,⟨Z1300,(R (R Z5150 u36 36) u106 106),Z7762,Z1300⟩,⟨Z2273,(R Z5842 u106 106),Z2273,Z2273⟩,⟨Z3190,(R Z6499 u94 94),Z3190,Z3190⟩⟩,⟨⟨Z475,(R Z4621 u106 106),(R (R Z7240 u82 82) u94 94),Z475⟩,⟨Z1507,(R (R Z5257 u20 20) u84 84),Z1507,Z1507⟩,⟨(R u127 (R u79 Z2447 79) 127),(R Z6019 u116 116),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨Z3351,Z6612,Z3351,Z3351⟩⟩,⟨⟨Z694,(R Z4867 u36 36),(R (R Z7427 u85 85) u104 104),Z694⟩,⟨Z1809,(R Z5550 u36 36),Z1809,Z1809⟩,⟨(R u113 Z2636 113),Z6147,(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3593,Z6742,Z3593,Z3593⟩⟩,⟨⟨Z934,(R (R Z5018 u36 36) u76 76),Z7655,Z934⟩,⟨Z2096,Z5738,Z2096,Z2096⟩,⟨(R u113 Z2953 113),(R Z6266 u104 104),(R u113 Z2953 113),(R u113 Z2953 113)⟩,⟨Z3764,(R (R Z6971 u70 70) u94 94),Z3764,Z3764⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p33661 ok33661)
