import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H3_R1_H2_R1_H2_R1_H2_R1_H4_R1
import Mathlib
namespace Q7.Orbit012556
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
def fstPort (b : Bool) : Nat := if b then 0 else 26
def sndPort (b : Bool) : Nat := if b then 36 else 56
def common (b : Bool) : List Nat := if b then [4,32] else [24,58]
def exclL (b : Bool) : List Nat := if b then [1,2,8,16] else [10,18,27,30]
def exclR (b : Bool) : List Nat := if b then [37,38,44,52] else [40,48,57,60]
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
    (degree : ∀ p ∈ [0,26,36,56], w.countP (adjacent p) ≤ 2) (b : Bool) : PoolCut w b := by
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
end Q7.Orbit012556
namespace Q7.Orbit012556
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

end Q7.Orbit012556
namespace Cert012556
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
end Cert012556
namespace Cert012556
open Q7.Orbit012556
abbrev Assignment := Nat → Bool
def slot (x s : Nat) := 1+x+64*s
def endpoint (x : Nat) := 129+x
def digit (x i : Nat) := 193+12*(odd6 x).toNat + 2*i + (x.testBit i).toNat
def ports : List Nat := [0,26,36,56]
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
  if b then [7,11,13,14,19,21,22,25,28,31,35,41,42,47,49,50,55,59,61,62]
  else [3,5,6,9,12,15,17,20,23,29,33,34,39,43,45,46,51,53,54,63]
def which (s t x : Nat) := if x = 4 ∨ x = 24 then s else t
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
end Cert012556
namespace Q7.Orbit012556
open Cert012556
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
end Q7.Orbit012556
namespace Q7.Orbit012556
open Cert012556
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
end Q7.Orbit012556
namespace Q7.Orbit012556
open Cert012556
variable {p : Path} {t : Cuts}

-- Three nonzero words supply bits 1, 2 and 4 of each column mask.
def encode (v x y : Nat) : List Nat :=
  (List.range 6).map fun i => (v.testBit i).toNat + 2*(x.testBit i).toNat + 4*(y.testBit i).toNat

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem tuple_digits : encode 26 36 56 = [0,1,2,5,5,6] := by decide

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
end Q7.Orbit012556
namespace Q7.Orbit012556
open Cert012556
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
    (ports : ∀ x, x ∈ Ports p a b c d e len ↔ x ∈ [0,26,36,56]) :
    let w := walk (cutsOf a b c d e len hb hc hd) p
    (∀ x, x ∈ w ↔ ∃ i, col p i = x) ∧ ∀ color : Bool, PoolCut w color := by
  have h : Trace (cutsOf a b c d e len hb hc hd) p := ⟨ord,sides p a b c d e len sh⟩
  refine ⟨h.mem,geometry _ ?_ h.nd List.length_ofFn h.pairs ?_⟩
  · intro x hx
    obtain ⟨i,rfl⟩ := (h.mem x).mp hx
    exact pack_lt (p i).2
  · intro x hx
    exact h.degree x (port_double h x ((ports x).mpr hx))
end Q7.Orbit012556
open Q7.Orbit012556 Cert012556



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
private def s18086 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 990888683031461936) (lf 155653) (lf 155653)) (node (lf 130304812884109) (lf 7305703376888051138596) (lf 130304812884109) (lf 130304812884109)) (lf 53332555767837) (lf 3227975)) (node (node (lf 94567463469188) (lf 792708307113869320) (lf 94567463469188) (lf 94567463469188)) (node (lf 4362543157) (lf 8707863122861712195676) (lf 4362543157) (lf 4362543157)) (lf 8120999977) (lf 1135001673426501676)) (node (node (lf 51129237069845) (lf 7305757406889440149516) (lf 51129237069845) (lf 51129237069845)) (lf 12953575601) (lf 2007219) (lf 8855464068462118993960)) (node (node (lf 8412526037914533249156) (lf 120952453791758) (lf 8412526037914533249156) (lf 8412526037914533249156)) (lf 16107815112) (lf 9408965512754617893054) (lf 1080990361923141728))) (node (node (node (lf 1204363) (lf 5682227753418909384712) (lf 1204363) (lf 1204363)) (node (lf 130854635823270) (lf 8781641061171104284708) (lf 130854635823270) (lf 130854635823270)) (lf 69825498701855) (lf 3342685)) (node (node (lf 7748434236364146507923) (lf 999873890375893000) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 1126004373065261234) (lf 16846282987) (lf 7896107267041817853976)) (node (node (lf 12684861581) (lf 8707854071681992327180) (lf 12684861581) (lf 12684861581)) (lf 98530627489893313900199942) (lf 16712114389) (lf 7896107278036934131756)) (node (node (lf 2751766537) (lf 7305703368091958116372) (lf 2751766537) (lf 2751766537)) (lf 14832804051) (lf 3326211) (lf 135798813556744))) (node (node (node (lf 1155205) (lf 990866690986328072) (lf 1155205) (lf 1155205)) (node (lf 434227) (lf 8191345257408394657840) (lf 434227) (lf 434227)) (lf 1053968771944571042) (lf 3211631)) (node (node (lf 10268893331) (lf 1062926485121253388) (lf 10268893331) (lf 10268893331)) (lf 35738221977629) (lf 1135037413930598572) (lf 7084360458003596869660)) (node (node (lf 10671595673) (lf 846761396367736846) (lf 10671595673) (lf 10671595673)) (lf 630851) (lf 136905708437688) (lf 8855301945472603127860)) (node (node (lf 1342130966965370924) (lf 8707854076080038838292) (lf 1342130966965370924) (lf 1342130966965370924)) (lf 66526426882133) (lf 3195157) (lf 98415686647820))) (node (node (node (lf 79791760605869319544422404) (lf 7305604282303086018568) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 9002839869819446395028) (lf 8707863105269526151228) (lf 9002839869819446395028) (lf 9002839869819446395028)) (lf 1108016365720617126) (lf 774702708119928856)) (node (node (lf 10268893321) (lf 8707556834106585333772) (lf 10268893321) (lf 10268893321)) (lf 9298023808193998979228) (lf 7584210993) (lf 8486403086197690269736)) (node (node (lf 88253503491431971867082756) (lf 891809487940616206) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (lf 7315628109) (lf 139105067049149) (lf 8855401035659521736776)) (node (node (lf 33538393350157) (lf 8707709964190497603610) (lf 33538393350157) (lf 33538393350157)) (lf 6376104027) (lf 3162411) (lf 129754385448974)))) (node (node (node (node (lf 286727) (lf 999902483382517820) (lf 286727) (lf 286727)) (node (lf 1062952877965025420) (lf 8707655926492527198244) (lf 1062952877965025420) (lf 1062952877965025420)) (lf 105180088500219139439820828) (lf 3162443)) (node (node (lf 5301985295) (lf 8781442887394336833544) (lf 5301985295) (lf 5301985295)) (lf 12416622761) (lf 8120770601) (lf 1135002771931029550)) (node (node (lf 33537050976269) (lf 8707709956493916209164) (lf 33537050976269) (lf 33537050976269)) (lf 1581245) (lf 2056419) (lf 9150666016837537234984)) (node (node (lf 11745435815) (lf 999920069864292366) (lf 11745435815) (lf 11745435815)) (lf 1966280) (lf 16980517057) (lf 9150666049822886068324))) (node (node (node (lf 872488965) (lf 630578720528236552) (lf 872488965) (lf 872488965)) (node (lf 4362477615) (lf 8191201142220318539824) (lf 4362477615) (lf 4362477615)) (lf 69825364418591) (lf 3318163)) (node (node (lf 83418980840616371656237074) (lf 8781641045777941495816) (lf 83418980840616371656237074) (lf 83418980840616371656237074)) (lf 1548349) (lf 110016824881924623630630956) (lf 963853889584152600)) (node (node (lf 121508719730829) (lf 8781713105571002810380) (lf 121508719730829) (lf 121508719730829)) (lf 963883583378350214) (lf 16443547861) (lf 8486367060699206123566)) (node (node (lf 101716705222821) (lf 8707655917696434176020) (lf 101716705222821) (lf 101716705222821)) (lf 134705007206549) (lf 3293449) (lf 1112519958971924488))) (node (node (node (lf 1105927) (lf 5682263782215928414216) (lf 1105927) (lf 1105927)) (node (lf 1532083) (lf 8781650074967428808752) (lf 1532083) (lf 1532083)) (lf 7315693605) (lf 3342703)) (node (node (lf 10671546515) (lf 6936642381429482881036) (lf 10671546515) (lf 10671546515)) (lf 33538661785629) (lf 69826572574767) (lf 8486403080700132130846)) (node (node (lf 105563720745112) (lf 999883785980035086) (lf 105563720745112) (lf 105563720745112)) (lf 876623) (lf 16980599003) (lf 9298239976024551850036)) (node (node (lf 4094042157) (lf 6493992588950267789338) (lf 4094042157) (lf 4094042157)) (lf 66526426882121) (lf 3490073) (lf 999897532962947084))) (node (node (node (lf 900803497552822404) (lf 8707556831907562078216) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 1564857) (lf 1062958370959065158) (lf 1564857) (lf 1564857)) (lf 6913040457) (lf 837755301926486044)) (node (node (lf 828746454143238280) (lf 738667310608580620) (lf 828746454143238280) (lf 828746454143238280)) (lf 12953575599) (lf 132507192107185) (lf 954855486422417448)) (node (node (lf 95119098552483) (lf 1062946276330831886) (lf 95119098552483) (lf 95119098552483)) (lf 6375989319) (lf 16980353213) (lf 8486529204579442917448)) (node (node (lf 59927477723173) (lf 8707755000186771390490) (lf 59927477723173) (lf 59927477723173)) (lf 14832853203) (lf 3309867) (lf 806241100657721370)))) (node (node (node (node (lf 9518817198302440767492) (lf 990900781685899334) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 7449485359) (lf 8191201135623248773156) (lf 7449485359) (lf 7449485359)) (lf 121510666338460) (lf 3293515)) (node (node (lf 3288457225) (lf 8707709954294892953608) (lf 3288457225) (lf 3288457225)) (lf 12416524441) (lf 1925227) (lf 1135009370007896122)) (node (node (lf 10537361557) (lf 8191246158425383026700) (lf 10537361557) (lf 10537361557)) (lf 581699) (lf 1859763) (lf 6862999537914772619308)) (node (node (lf 15503515811) (lf 1071978764487606286) (lf 15503515811) (lf 15503515811)) (lf 14295916691) (lf 139654890193088) (lf 98415417606152))) (node (node (node (lf 2483134469) (lf 8781280757807751200776) (lf 2483134469) (lf 2483134469)) (node (lf 106114751783081) (lf 8117459201921619902512) (lf 106114751783081) (lf 106114751783081)) (lf 1144036915530088606) (lf 3309929)) (node (node (lf 117108525703317) (lf 666609712007069708) (lf 117108525703317) (lf 117108525703317)) (lf 68723839311931) (lf 110016824881924623227781164) (lf 756690505747988508)) (node (node (lf 34636696870927) (lf 891794094777597966) (lf 34636696870927) (lf 34636696870927)) (lf 5973286983) (lf 1040503) (lf 8855473078959908634670)) (node (node (lf 828759099802173604) (lf 8707709960891962720276) (lf 828759099802173604) (lf 828759099802173604)) (lf 52232775721031) (lf 3244301) (lf 1112473779751305228))) (node (node (node (lf 10134560903) (lf 7305577260705321746440) (lf 10134560903) (lf 10134560903)) (node (lf 33538661720085) (lf 8191246184813662093372) (lf 33538661720085) (lf 33538661720085)) (lf 15906676901) (lf 3424633)) (node (node (lf 14429642887) (lf 8191020978444014092300) (lf 14429642887) (lf 14429642887)) (lf 103916399665325) (lf 110621361578709332567638062) (lf 1080950779504492574)) (node (node (lf 12886196376) (lf 846766893925957646) (lf 12886196376) (lf 12886196376)) (lf 12175328519692063703106) (lf 16846250171) (lf 8855401027962940342330)) (node (node (lf 3020201997) (lf 792718202718519322) (lf 3020201997) (lf 3020201997)) (lf 66526963769417) (lf 3277083) (lf 98416625664014))) (node (node (node (lf 900812294652502148) (lf 7305649318299359805448) (lf 900812294652502148) (lf 900812294652502148)) (node (lf 1466535) (lf 8781641079862801956934) (lf 1466535) (lf 1466535)) (lf 7584145449) (lf 774711504212951080)) (node (node (lf 6862900449933387776138) (lf 8781388846397831544844) (lf 6862900449933387776138) (lf 6862900449933387776138)) (lf 17114325179) (lf 16175177905) (lf 8855401018067335692328)) (node (node (lf 95119098552453) (lf 999902477677985806) (lf 95119098552453) (lf 95119098552453)) (lf 6375989263) (lf 139104127525053) (lf 9150620998433449492552)) (node (node (lf 97318390243469) (lf 1062934181703254042) (lf 97318390243469) (lf 97318390243469)) (lf 16846151899) (lf 3408183) (lf 1062947929356861476)))) (node (node (node (node (lf 1335429) (lf 1071986465699643500) (lf 1335429) (lf 1335429)) (node (lf 104465417232550) (lf 8781541981979301953572) (lf 104465417232550) (lf 104465417232550)) (lf 1826911) (lf 3178845)) (node (node (lf 10134659219) (lf 8191246156226359771144) (lf 10134659219) (lf 10134659219)) (lf 4094124059) (lf 16040960235) (lf 125353654517856)) (node (node (lf 121506572230805) (lf 999876089399148556) (lf 121506572230805) (lf 121506572230805)) (lf 15302459524) (lf 8389599349) (lf 9297969755648862617644)) (node (node (lf 8486285992611741450374) (lf 8781343814799604269076) (lf 8486285992611741450374) (lf 8486285992611741450374)) (lf 1744981) (lf 3227907) (lf 1112473779482869768))) (node (node (node (lf 11074084997) (lf 792708304429236232) (lf 11074084997) (lf 11074084997)) (node (lf 864788446912544936) (lf 990888681219489840) (lf 864788446912544936) (lf 864788446912544936)) (lf 193520556802136) (lf 3260781)) (node (node (lf 7822230218758660702340) (lf 891789696731037708) (lf 7822230218758660702340) (lf 7822230218758660702340)) (lf 33539064438813) (lf 132507057823917) (lf 7084324429206577840156)) (node (node (lf 14966579355) (lf 1062930883167813646) (lf 14966579355) (lf 14966579355)) (lf 1646791) (lf 2023655) (lf 837768493180338228)) (node (node (lf 828759099802157192) (lf 8781541973183208931348) (lf 828759099802157192) (lf 828759099802157192)) (lf 1108003719927611542) (lf 3211535) (lf 1112485874379390988))) (node (node (node (lf 13356032135) (lf 8781316786604770230280) (lf 13356032135) (lf 13356032135)) (node (lf 103915996881045) (lf 1071960072789884988) (lf 103915996881045) (lf 103915996881045)) (lf 131407143526567) (lf 3219847)) (node (node (lf 48932092846101) (lf 6493947545257412608012) (lf 48932092846101) (lf 48932092846101)) (lf 7084401006900703232156) (lf 9372026984762365821102) (lf 783718700582027304)) (node (node (lf 303139) (lf 999889283538255886) (lf 303139) (lf 303139)) (lf 1925339) (lf 68726792364093) (lf 1135012667535917120)) (node (node (lf 7315234829) (lf 8781442897289941483546) (lf 7315234829) (lf 7315234829)) (lf 103972048137830297584173128) (lf 3227941) (lf 108863664209934))) (node (node (node (lf 3020136461) (lf 8707601867903835865096) (lf 3020136461) (lf 3020136461)) (node (lf 2023615) (lf 999920069864292440) (lf 2023615) (lf 2023615)) (lf 8121098341) (lf 864785695783780396)) (node (node (lf 8043618172539877081226) (lf 8117360102938608271372) (lf 8043618172539877081226) (lf 8043618172539877081226)) (lf 9371810785588751483038) (lf 2023669) (lf 1080956277062631464)) (node (node (lf 125906229502117) (lf 990900775847247886) (lf 125906229502117) (lf 125906229502117)) (lf 1958095) (lf 17114816735) (lf 1080981565830070358)) (node (node (lf 130304007577741) (lf 8707863086577828479002) (lf 130304007577741) (lf 130304007577741)) (lf 9224371956933029675162) (lf 3375425) (lf 98418102566960))))) (node (node (node (node (node (lf 286725) (lf 1062947930162167856) (lf 286725) (lf 286725)) (node (lf 846773498580074636) (lf 792723700276658212) (lf 846773498580074636) (lf 846773498580074636)) (lf 68725987057693) (lf 3260743)) (node (node (lf 94568470126730) (lf 8117360100739585015816) (lf 94568470126730) (lf 94568470126730)) (node (lf 4362543129) (lf 8781650099156684619868) (lf 4362543129) (lf 4362543129)) (lf 8121098313) (lf 1144008872681259052)) (node (node (lf 33537051025421) (lf 846753701665669132) (lf 33537051025421) (lf 33537051025421)) (lf 1581247) (lf 2023651) (lf 9150611973642008690728)) (node (node (lf 8412526040113556504708) (lf 122052099637262) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 1687752) (lf 17114833145) (lf 1117024657037197408))) (node (node (node (lf 1335435) (lf 6051162634893771505672) (lf 1335435) (lf 1335435)) (node (lf 1450033) (lf 7305757426680649449520) (lf 1450033) (lf 1450033)) (lf 69825364451415) (lf 3162463)) (node (node (lf 1220629) (lf 1062924286098604040) (lf 1220629) (lf 1220629)) (lf 9224227824150620029082) (lf 1126030764565946594) (lf 900803494800850968)) (node (node (lf 14832345229) (lf 8781641047976964751372) (lf 14832345229) (lf 14832345229)) (lf 98531217785703672605851654) (lf 16712114357) (lf 8486403088396713525292)) (node (node (lf 3288670217) (lf 792714904183635988) (lf 3288670217) (lf 3288670217)) (lf 14295916693) (lf 3178761) (lf 1062924286098300936))) (node (node (node (lf 11074183301) (lf 999873890375286792) (lf 11074183301) (lf 11074183301)) (node (lf 417827) (lf 8707854091473201627184) (lf 417827) (lf 417827)) (lf 1876069) (lf 3244399)) (node (node (lf 10671562903) (lf 1071933684510212108) (lf 10671562903) (lf 10671562903)) (lf 68723839311925) (lf 1135039063399366828) (lf 7896017197248293535772)) (node (node (lf 12953313437) (lf 891797393312530446) (lf 12953313437) (lf 12953313437)) (lf 745549) (lf 8389615707) (lf 9298023803242437673012)) (node (node (lf 1342130966965354530) (lf 8781641052375011262484) (lf 1342130966965354530) (lf 1342130966965354530)) (lf 53332287348809) (lf 3227925) (lf 135799081992204))) (node (node (node (lf 110512261111943) (lf 693629115311538184) (lf 110512261111943) (lf 110512261111943)) (node (lf 9002857884217955877012) (lf 8781650081564498575420) (lf 9002857884217955877012) (lf 9002857884217955877012)) (lf 9076870067985174806694) (lf 837753102903230488)) (node (node (lf 10268876937) (lf 6493992581253686394892) (lf 10268876937) (lf 10268876937)) (lf 4362592303) (lf 7584194609) (lf 8855337967672552390696)) (node (node (lf 88255274378863047984037892) (lf 96762929217550) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 6241755149) (lf 16980549869) (lf 9150548940839411433544)) (node (node (lf 59927477755949) (lf 8781496940485470027802) (lf 59927477755949) (lf 59927477755949)) (lf 6241869851) (lf 3195179) (lf 130853897093134)))) (node (node (node (node (lf 286739) (lf 1112511166368432188) (lf 286739) (lf 286739)) (node (lf 8707709976289488437388) (lf 8781442902787499622436) (lf 8707709976289488437388) (lf 8707709976289488437388)) (lf 105181121531399715726917660) (lf 3195211)) (node (node (lf 9961593105864873598982) (lf 7305757404690416893960) (lf 9961593105864873598982) (lf 9961593105864873598982)) (lf 12416622745) (lf 13282196226605658701896) (lf 1026919680415924276)) (node (node (lf 51129237020685) (lf 8781496932788888633356) (lf 51129237020685) (lf 51129237020685)) (lf 12953526449) (lf 2056403) (lf 7379481350381815316524)) (node (node (lf 11342766215) (lf 1062970465587003406) (lf 11342766215) (lf 11342766215)) (lf 6107619411) (lf 16712081601) (lf 9150666050922397696102))) (node (node (node (lf 1409359877) (lf 8117197971152999383048) (lf 1409359877) (lf 1409359877)) (node (lf 3288703017) (lf 8707709976285125509168) (lf 3288703017) (lf 3288703017)) (lf 105785658228184424664186958) (lf 3342687)) (node (node (lf 83418980840614172431630340) (lf 8707863076682223829000) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (lf 35738222026805) (lf 110016382146554406048989228) (lf 9150548914451132366872)) (node (node (lf 8117414155484147122316) (lf 693635708220506126) (lf 8117414155484147122316) (lf 8117414155484147122316)) (lf 1035941177416278150) (lf 16443547829) (lf 8486403089496225153070)) (node (node (lf 97318121808009) (lf 8781442893991406600212) (lf 97318121808009) (lf 97318121808009)) (lf 16443416725) (lf 3326217) (lf 98415686041612))) (node (node (node (lf 1006706695) (lf 6051198663690790535176) (lf 1006706695) (lf 1006706695)) (node (lf 1466531) (lf 8781713125362212110384) (lf 1466531) (lf 1466531)) (lf 15906676963) (lf 3391859)) (node (node (lf 14429642899) (lf 7305577262904345001996) (lf 14429642899) (lf 14429642899)) (lf 68723570810925) (lf 69826438324327) (lf 8486466131094915432478)) (node (node (lf 10604478616) (lf 1062934181702746126) (lf 10604478616) (lf 10604478616)) (lf 745539) (lf 16980598971) (lf 864793389479493690)) (node (node (lf 3288702989) (lf 738675007189975066) (lf 3288702989) (lf 3288702989)) (lf 48934106505241) (lf 3162395) (lf 1062947927746248716))) (node (node (node (lf 900812293645844612) (lf 8781343808202534502408) (lf 900812293645844612) (lf 900812293645844612)) (node (lf 1515687) (lf 1071965570348023878) (lf 1515687) (lf 1515687)) (lf 6913040425) (lf 1026906486276390940)) (node (node (lf 10404368998033204142098) (lf 8117306059743079727116) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 17114341567) (lf 1974511) (lf 9150539916047970631720)) (node (node (lf 125905424130211) (lf 1071953475719790606) (lf 125905424130211) (lf 125905424130211)) (lf 7449731143) (lf 139104664527069) (lf 8855464086054305038408)) (node (node (lf 59926403915789) (lf 8781541976481743814682) (lf 59926403915789) (lf 59926403915789)) (lf 16846135515) (lf 3326251) (lf 891811142845382682)))) (node (node (node (node (lf 1106053) (lf 1062958375723958342) (lf 1106053) (lf 1106053)) (node (lf 61026184060943) (lf 8707709969688055742500) (lf 61026184060943) (lf 61026184060943)) (lf 138553297944732) (lf 3342667)) (node (node (lf 3288440841) (lf 8781496930589865377800) (lf 3288440841) (lf 3288440841)) (lf 16711622825) (lf 7449976939) (lf 1026926277485690944)) (node (node (lf 10537361549) (lf 8707754992490189996044) (lf 10537361549) (lf 10537361549)) (lf 15369674953) (lf 1728691) (lf 7084360466799689891884)) (node (node (lf 11745419399) (lf 1071986461069115406) (lf 11745419399) (lf 11745419399)) (lf 14698602707) (lf 139654890127552) (lf 74774776758280))) (node (node (node (lf 2483200005) (lf 666607512983814152) (lf 2483200005) (lf 2483200005)) (node (lf 132504104607919) (lf 8191246178216592326704) (lf 132504104607919) (lf 132504104607919)) (lf 1144036915530023070) (lf 3178861)) (node (node (lf 117110136316053) (lf 738667307118739468) (lf 117110136316053) (lf 117110136316053)) (lf 33539064504365) (lf 139104396091627) (lf 9297915703657241051164)) (node (node (lf 52228882915343) (lf 81369766199310) (lf 52228882915343) (lf 52228882915343)) (lf 48933166964745) (lf 974951) (lf 9150620984139798331438)) (node (node (lf 792726454291169416) (lf 8781496937186935144468) (lf 792726454291169416) (lf 792726454291169416)) (lf 122609976631495) (lf 3260685) (lf 792710503654096908))) (node (node (node (lf 11208302727) (lf 666607517547266056) (lf 11208302727) (lf 11208302727)) (node (lf 93091568025198314593337380) (lf 8707755018878469062716) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (lf 16443547813) (lf 3449251)) (node (node (lf 7895918115861830975622) (lf 8707529812508821061644) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 106115557073053) (lf 110621361574202983892762670) (lf 7822194198753371848744)) (node (node (lf 12886179992) (lf 891802890870751246) (lf 12886179992) (lf 12886179992)) (lf 1794255) (lf 16846119099) (lf 1135009369001033786)) (node (node (lf 7315234853) (lf 8117360110635189665818) (lf 7315234853) (lf 7315234853)) (lf 53332287234073) (lf 3293467) (lf 98417296834574))) (node (node (node (lf 1155211) (lf 738665111585325064) (lf 1155211) (lf 1155211)) (node (lf 1466519) (lf 8707863110767084290118) (lf 1466519) (lf 1466519)) (lf 8121016393) (lf 1026913083346157608)) (node (node (lf 8043492070650799079562) (lf 6936768482219049484300) (lf 8043492070650799079562) (lf 8043492070650799079562)) (lf 12819226783) (lf 16175177905) (lf 9150548923247225389096)) (node (node (lf 125905692598437) (lf 1062952873400696846) (lf 125905692598437) (lf 125905692598437)) (lf 7449731087) (lf 9335178535360133824700) (lf 9150666034429723279432)) (node (node (lf 130304007577765) (lf 1071941381092212762) (lf 130304007577765) (lf 130304007577765)) (lf 14967070875) (lf 3178813) (lf 846775148047990832)))) (node (node (node (node (lf 1138823) (lf 1112519965682810988) (lf 1138823) (lf 1138823)) (node (lf 130853696299174) (lf 1062939679261392932) (lf 130853696299174) (lf 130853696299174)) (lf 53332690034775) (lf 3195229)) (node (node (lf 10403094675) (lf 8707754990291166740488) (lf 10403094675) (lf 10403094675)) (lf 67624059232283) (lf 15906726115) (lf 131948912312387)) (node (node (lf 10537312397) (lf 1062926485121859596) (lf 10537312397) (lf 10537312397)) (lf 15302557828) (lf 8121131061) (lf 7084387488397454164012)) (node (node (lf 1384489) (lf 6493992585651732906004) (lf 1384489) (lf 1384489)) (lf 48933972369429) (lf 3260675) (lf 806241099449761800))) (node (node (node (lf 1122437) (lf 846751500762988552) (lf 1122437) (lf 1122437)) (node (lf 1080969475564880044) (lf 999895880608448560) (lf 1080969475564880044) (lf 1080969475564880044)) (lf 15504023779) (lf 3309933)) (node (node (lf 7822230220957683957892) (lf 76971719639052) (lf 7822230220957683957892) (lf 7822230220957683957892)) (lf 68723570860077) (lf 1135039063399416036) (lf 6641611578635998052380)) (node (node (lf 14966579351) (lf 1071938082556772366) (lf 14966579351) (lf 14966579351)) (lf 13490512009) (lf 2023639) (lf 8855274923874838855732)) (node (node (lf 3959808045) (lf 990873288056700948) (lf 3959808045) (lf 3959808045)) (lf 1108007568553853078) (lf 3293455) (lf 846775145632071692))) (node (node (node (lf 891803995751907463) (lf 6051225685288554807304) (lf 891803995751907463) (lf 891803995751907463)) (node (lf 134702859460757) (lf 8191345264005464424508) (lf 134702859460757) (lf 134702859460757)) (lf 1108016365720846534) (lf 3416479)) (node (node (lf 10330573028832560988180) (lf 7305604284502109274124) (lf 10330573028832560988180) (lf 10330573028832560988180)) (lf 9298023808194401697964) (lf 1974385) (lf 8486285992607378423848)) (node (node (lf 6644080675) (lf 1062939679260966926) (lf 6644080675) (lf 6644080675)) (lf 1794187) (lf 16980599005) (lf 9298239982621621616704)) (node (node (lf 33538393350181) (lf 7305757414586021543962) (lf 33538393350181) (lf 33538393350181)) (lf 103971162662587912732344344) (lf 3260709) (lf 135802974158862))) (node (node (node (lf 9887797121271134789636) (lf 8781388844198808289288) (lf 9887797121271134789636) (lf 9887797121271134789636)) (node (lf 1368215) (lf 1062970465587003480) (lf 1368215) (lf 1368215)) (lf 7584129097) (lf 900814492802809900)) (node (node (lf 1286173) (lf 8191147079233580695564) (lf 1286173) (lf 1286173)) (lf 1581121) (lf 2056437) (lf 1116985074618466344)) (node (node (lf 6641602578041397330052) (lf 999907975236206606) (lf 6641602578041397330052) (lf 6641602578041397330052)) (lf 14966972615) (lf 17114816703) (lf 1117010363385905238)) (node (node (lf 103915460010125) (lf 8781650062872800903194) (lf 103915460010125) (lf 103915460010125)) (lf 1810525) (lf 3440961) (lf 135801497911344))))) (node (node (node (node (node (lf 548869) (lf 1071955129416925232) (lf 548869) (lf 548869)) (node (lf 1062952877965025444) (lf 8117360116132747804708) (lf 1062952877965025444) (lf 1062952877965025444)) (lf 68725718556701) (lf 3293511)) (node (node (lf 3154370575) (lf 8191147077034557440008) (lf 3154370575) (lf 3154370575)) (node (lf 8120639513) (lf 8781713149551467921500) (lf 8120639513) (lf 8120639513)) (lf 8121098281) (lf 1026916381881040942)) (node (node (lf 51129237069837) (lf 8117414146134136815628) (lf 51129237069837) (lf 51129237069837)) (lf 106115557171377) (lf 2023635) (lf 8855473075661373751336)) (node (node (lf 8412526040113757855876) (lf 129749620555790) (lf 8412526040113757855876) (lf 8412526040113757855876)) (lf 16107815112) (lf 17114833089) (lf 8855473108646722584676))) (node (node (node (lf 1335443) (lf 6493884492663606050824) (lf 1335443) (lf 1335443)) (node (lf 3288719405) (lf 846773492874969136) (lf 3288719405) (lf 3288719405)) (lf 52232909938719) (lf 3211615)) (node (node (lf 83417800140907063963435012) (lf 1071931485487562760) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (lf 1126003273486450842) (lf 1941613) (lf 8486403077401597247512)) (node (node (lf 14832607389) (lf 8707863078881247084556) (lf 14832607389) (lf 14832607389)) (lf 98531217821735768159698950) (lf 16980549861) (lf 8486313017503677579310)) (node (node (lf 92919941079177) (lf 8117360107336654782484) (lf 92919941079177) (lf 92919941079177)) (lf 16443482325) (lf 3211529) (lf 1062924286836965384))) (node (node (node (lf 1220741) (lf 1062924286097997832) (lf 1220741) (lf 1220741)) (node (lf 417811) (lf 8781641067768174051376) (lf 417811) (lf 417811)) (lf 7315693667) (lf 3285391)) (node (node (lf 10268893319) (lf 6051198665889813790732) (lf 10268893319) (lf 10268893319)) (lf 35738221912093) (lf 1957999) (lf 7084387479601361141788)) (node (node (lf 12953313433) (lf 84668301131790) (lf 12953313433) (lf 12953313433)) (lf 876621) (lf 17114833147) (lf 8855401024664405458996)) (node (node (lf 1417261) (lf 8781650059574266019860) (lf 1417261) (lf 1417261)) (lf 66526963769431) (lf 3277077) (lf 990890333708189708))) (node (node (node (lf 110512261243017) (lf 8117261021547782684680) (lf 110512261243017) (lf 110512261243017)) (node (lf 93696104730989123072213014) (lf 8781713131959281877052) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (lf 7584145509) (lf 1026904287253135384)) (node (node (lf 12416393365) (lf 6936714439023520940044) (lf 12416393365) (lf 12416393365)) (lf 8523341871) (lf 16175194349) (lf 9150485872852442087464)) (node (node (lf 88255274414894044026257412) (lf 990888681219162126) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (lf 7315496973) (lf 16980484317) (lf 1035937872303882312)) (node (node (lf 59926672416781) (lf 891797394520850458) (lf 59926672416781) (lf 59926672416781)) (lf 6376087579) (lf 3244331) (lf 135805658841102)))) (node (node (node (node (lf 548883) (lf 1062952878165819452) (lf 548883) (lf 548883)) (node (lf 1433647) (lf 7305757420083579682852) (lf 1433647) (lf 1433647)) (lf 105181121517887267174711324) (lf 3244363)) (node (node (lf 1006739465) (lf 846751502642413576) (lf 1006739465) (lf 1006739465)) (lf 16711622837) (lf 13282160192310947151912) (lf 102263910301754)) (node (node (lf 51131384569877) (lf 891789697939456012) (lf 51131384569877) (lf 51131384569877)) (lf 1581241) (lf 2056371) (lf 8486285994806401679404)) (node (node (lf 15503532199) (lf 1071977664975962126) (lf 15503532199) (lf 15503532199)) (lf 14430150867) (lf 139654890193136) (lf 806221308240166920))) (node (node (node (lf 2483101701) (lf 8190984947447971807240) (lf 2483101701) (lf 2483101701)) (node (lf 4362477613) (lf 8781496952580097933360) (lf 4362477613) (lf 4362477613)) (lf 105784551419033653416149022) (lf 3440993)) (node (node (lf 83418980840616371454885892) (lf 8781650052977196253192) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (lf 35738222026797) (lf 110016824881924623630434348) (lf 1116976278525444120)) (node (node (lf 1302559) (lf 738671705165299726) (lf 1302559) (lf 1302559)) (lf 1035945575462789254) (lf 16443416757) (lf 8412679163596036030510)) (node (node (lf 101716168319113) (lf 846758099712180244) (lf 101716168319113) (lf 101716168319113)) (lf 1098999269653364884) (lf 3178765) (lf 135799081385996))) (node (node (node (lf 4764803079) (lf 6493920521460625080328) (lf 4764803079) (lf 4764803079)) (node (lf 1466515) (lf 891816086218522684) (lf 1466515) (lf 1466515)) (lf 15369789605) (lf 3424627)) (node (node (lf 10671546503) (lf 666609716570521612) (lf 10671546503) (lf 10671546503)) (lf 68723570745373) (lf 110621361578709332567834702) (lf 8855401012569777553438)) (node (node (lf 105563720745112) (lf 1071941381091704846) (lf 105563720745112) (lf 105563720745112)) (lf 876611) (lf 17114816747) (lf 8855301948771138011194)) (node (node (lf 7315267629) (lf 6936768489915630878746) (lf 7315267629) (lf 7315267629)) (lf 66526426882073) (lf 3195163) (lf 1071955127001006092))) (node (node (node (lf 7379454317793297612932) (lf 6493992579054663139336) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 1515671) (lf 8191345269503022563398) (lf 1515671) (lf 1515671)) (lf 8121098343) (lf 837756401438113822)) (node (node (lf 10404369013426501156891) (lf 8191093036038052151308) (lf 10404369013426501156891) (lf 10404369013426501156891)) (lf 12819325103) (lf 16175194289) (lf 9298113868637915480104)) (node (node (lf 125905692565667) (lf 891816085010481166) (lf 125905692565667) (lf 125905692565667)) (lf 5302181903) (lf 139104664527037) (lf 9150611991234194735176)) (node (node (lf 59927477723149) (lf 990876586591584282) (lf 59927477723149) (lf 59927477723149)) (lf 14832853147) (lf 3424565) (lf 135800021516314)))) (node (node (node (node (lf 1138821) (lf 129754385449048) (lf 1138821) (lf 1138821)) (node (lf 3154436111) (lf 891802892078989348) (lf 3154436111) (lf 3154436111)) (lf 1135028616763703452) (lf 3227993)) (node (node (lf 1204243) (lf 891787498916200456) (lf 1204243) (lf 1204243)) (lf 16711622809) (lf 893035) (lf 1026937272601968724)) (node (node (lf 12684861595) (lf 8781541968785162420236) (lf 12684861595) (lf 12684861595)) (lf 15369576581) (lf 9224480056518695862450) (lf 7896017206044386557996)) (node (node (lf 15503581351) (lf 6493947549655459119124) (lf 15503581351) (lf 15503581351)) (lf 14430134419) (lf 139654621692096) (lf 135798812950536))) (node (node (node (lf 9463472261) (lf 693629111150690312) (lf 9463472261) (lf 9463472261)) (node (lf 132504104607917) (lf 8707755012281399296048) (lf 132504104607917) (lf 132504104607917)) (lf 1144036915261587614) (lf 3195245)) (node (node (lf 6641530511650192507012) (lf 792710503452491788) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 33539064504349) (lf 139104127639781) (lf 6641602571436743295004)) (node (node (lf 10671579287) (lf 990873288056143886) (lf 10671579287) (lf 10671579287)) (lf 4899528713) (lf 2040055) (lf 9298194936729743179822)) (node (node (lf 828755251310133384) (lf 891794095985967124) (lf 828755251310133384) (lf 828755251310133384)) (lf 1108007568553951430) (lf 3293453) (lf 806241099718197260))) (node (node (node (lf 13355786375) (lf 8191020976244990836744) (lf 13355786375) (lf 13355786375)) (node (lf 103916265447589) (lf 8781541995173441486908) (lf 103916265447589) (lf 103916265447589)) (lf 1099008066820260004) (lf 3506553)) (node (node (lf 1253401) (lf 8781316788803793485836) (lf 1253401) (lf 1253401)) (lf 103915996946589) (lf 132507192090855) (lf 8412490009113151242280)) (node (node (lf 1335331) (lf 90165859352590) (lf 1335331) (lf 1335331)) (lf 1925327) (lf 9372081034554964132026) (lf 9298239979323086733370)) (node (node (lf 4094009357) (lf 8191147086930162090010) (lf 4094009357) (lf 4094009357)) (lf 66526963769369) (lf 3326235) (lf 98418102239246))) (node (node (node (lf 1269899) (lf 8117306057544056471560) (lf 1269899) (lf 1269899)) (node (lf 1564839) (lf 8781650087062056714310) (lf 1564839) (lf 1564839)) (lf 8121016361) (lf 783720902490964012)) (node (node (lf 8043618172539944263818) (lf 7305703363693911605260) (lf 8043618172539944263818) (lf 8043618172539944263818)) (lf 17114325167) (lf 1974449) (lf 1026913080728879144)) (node (node (lf 125906229469349) (lf 1071960072789655566) (lf 125906229469349) (lf 125906229469349)) (lf 1695943) (lf 2089087) (lf 1026938369496318038)) (node (node (lf 103915728511117) (lf 8707854079378573721626) (lf 103915728511117) (lf 103915728511117)) (lf 14698569883) (lf 3244349) (lf 1112492473865175088)))) (node (node (node (node (lf 1204359) (lf 630578715562180616) (lf 1204359) (lf 1204359)) (node (lf 130854635831471) (lf 1071946878650351652) (lf 130854635831471) (lf 130854635831471)) (lf 69825498701915) (lf 3244381)) (node (node (lf 14161191059) (lf 8781541966586139164680) (lf 14161191059) (lf 14161191059)) (lf 105016045559963) (lf 16846266603) (lf 1117018061242564708)) (node (node (lf 12684861589) (lf 1071933684510818316) (lf 12684861589) (lf 12684861589)) (lf 1630279) (lf 16980582645) (lf 9297996777246626889772)) (node (node (lf 26940786647049) (lf 7305649324896429572116) (lf 26940786647049) (lf 26940786647049)) (lf 51133264076821) (lf 3293443) (lf 1112485874110955528))) (node (node (node (lf 10000375941) (lf 891787497707782152) (lf 10000375941) (lf 10000375941)) (node (lf 1080969475564880040) (lf 1062946276331159600) (lf 1080969475564880040) (lf 1080969475564880040)) (lf 15369789603) (lf 3342701)) (node (node (lf 1237015) (lf 990868890009583628) (lf 1237015) (lf 1237015)) (lf 68723570860061) (lf 1080994218402152620) (lf 7822203199355556839452)) (node (node (lf 14966841503) (lf 738675003700232206) (lf 14966841503) (lf 14966841503)) (lf 13490512009) (lf 2039929) (lf 9297996781644673400884)) (node (node (lf 1342104577880981538) (lf 1062930883168370708) (lf 1342104577880981538) (lf 1342104577880981538)) (lf 9076798001593970114710) (lf 3326223) (lf 891811141905858572))) (node (node (node (lf 1122313) (lf 6493947543058389352456) (lf 1122313) (lf 1122313)) (node (lf 9002857885867424759972) (lf 8707854098070271393852) (lf 9002857885867424759972) (lf 9002857885867424759972)) (lf 1108016365720846502) (lf 3383707)) (node (node (lf 10268893333) (lf 693631314334793740) (lf 10268893333) (lf 10268893333)) (lf 9298023808194401697948) (lf 7584211053) (lf 7896107275837910876200)) (node (node (lf 15235063971) (lf 1071946878649925646) (lf 15235063971) (lf 15235063971)) (lf 1925259) (lf 139105067180253) (lf 963880277863219272)) (node (node (lf 26941055082509) (lf 846761398247063578) (lf 26941055082509) (lf 26941055082509)) (lf 103972048137830297584074776) (lf 3309861) (lf 120958292295694))) (node (node (node (lf 774704907278172292) (lf 6936768480020026228744) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 2023575) (lf 1071977664975962200) (lf 2023575) (lf 2023575)) (lf 7584129065) (lf 1026915282369413164)) (node (node (lf 15944730714125) (lf 8707655913298387664908) (lf 15944730714125) (lf 15944730714125)) (lf 1441187619047669808) (lf 2007267) (lf 1134999473396383784)) (node (node (lf 8412526040113757855906) (lf 1062958370958917646) (lf 8412526040113757855906) (lf 8412526040113757855906)) (lf 16040714439) (lf 17114718431) (lf 8855473100950141190230)) (node (node (lf 130304812884133) (lf 8781713113267584204826) (lf 130304812884133) (lf 130304812884133)) (lf 53332555817045) (lf 3162439) (lf 990888681219186736))))) (node (node (node (node (node (lf 155655) (lf 891816092325429308) (lf 155655) (lf 155655)) (node (lf 1062946280693858444) (lf 8191147092427720228900) (lf 1062946280693858444) (lf 1062946280693858444)) (lf 105181121531399715726983244) (lf 3342663)) (node (node (lf 5301854223) (lf 8707655911099364409352) (lf 5301854223) (lf 5301854223)) (node (lf 12953526453) (lf 8781713150650979549278) (lf 12953526453) (lf 12953526453)) (lf 7583899689) (lf 1135002772938129454)) (node (node (lf 51131384569883) (lf 8191201122429109239820) (lf 51131384569883) (lf 51131384569883)) (lf 12953559217) (lf 2023603) (lf 9150620980841263448104)) (node (node (lf 11342766243) (lf 130849266401294) (lf 11342766243) (lf 11342766243)) (lf 1966286) (lf 16980582641) (lf 9150621013826612281444))) (node (node (node (lf 729663413244969092) (lf 7305541231908302716936) (lf 729663413244969092) (lf 729663413244969092)) (node (lf 3288719401) (lf 8117414165925346115632) (lf 3288719401) (lf 3288719401)) (lf 69825364451359) (lf 3277151)) (node (node (lf 83418980732527781374738436) (lf 8707854069482969071624) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (lf 1126004372998078618) (lf 110016824881924623630630988) (lf 9150485864056349065240)) (node (node (lf 121506572181645) (lf 8781650055176219508748) (lf 121506572181645) (lf 121506572181645)) (lf 1035945575865450695) (lf 16980549845) (lf 8486340039101441851438)) (node (node (lf 97318121824393) (lf 8191147083631627206676) (lf 97318121824393) (lf 97318121824393)) (lf 14832803989) (lf 3260681) (lf 1071955126732570632))) (node (node (node (lf 1351813) (lf 1071931485486956552) (lf 1351813) (lf 1351813)) (node (lf 1482931) (lf 8707863098672456384560) (lf 1482931) (lf 1482931)) (lf 7852630117) (lf 3309935)) (node (node (lf 14429659287) (lf 6493920523659648335884) (lf 14429659287) (lf 14429659287)) (lf 68723839311917) (lf 69826572574823) (lf 7896107269240841109532)) (node (node (lf 12953297049) (lf 990876586591076366) (lf 12953297049) (lf 12953297049)) (lf 745551) (lf 16980599019) (lf 1135006070466150452)) (node (node (lf 3288703013) (lf 8781713109969049321492) (lf 3288703013) (lf 3288703013)) (lf 53332287348761) (lf 3326229) (lf 1112510063635562508))) (node (node (node (lf 756688309476966532) (lf 8191047997842755108872) (lf 756688309476966532) (lf 756688309476966532)) (node (lf 1515699) (lf 990900775847395398) (lf 1515699) (lf 1515699)) (lf 8121016421) (lf 774704907143184412)) (node (node (lf 12416393353) (lf 7305649320498383061004) (lf 12416393353) (lf 12416393353)) (lf 12953575611) (lf 16175194349) (lf 7896161319033439420456)) (node (node (lf 88255274414894044227608580) (lf 999895880608120846) (lf 88255274414894044227608580) (lf 88255274414894044227608580)) (lf 1695823) (lf 16980484285) (lf 1117002666804510792)) (node (node (lf 33538124849165) (lf 8117459189826991996954) (lf 33538124849165) (lf 33538124849165)) (lf 14967087323) (lf 3260715) (lf 806241100255068180)))) (node (node (node (node (lf 548899) (lf 1112518862949941308) (lf 548899) (lf 548899)) (node (lf 3288719375) (lf 846766895805202468) (lf 3288719375) (lf 3288719375)) (lf 138553297944788) (lf 3260747)) (node (node (lf 3288457229) (lf 8191201120230085984264) (lf 3288457229) (lf 3288457229)) (lf 12953526425) (lf 13282196226605524254760) (lf 1116994971498381370)) (node (node (lf 51131384569869) (lf 8117459182130410602508) (lf 51131384569869) (lf 51131384569869)) (lf 1581233) (lf 1859795) (lf 9150368781461153497132)) (node (node (lf 11745419427) (lf 1062971565098647566) (lf 11745419427) (lf 11745419427)) (lf 14698586323) (lf 1144052860462170304) (lf 74770213355528))) (node (node (node (lf 1409392645) (lf 8707493781512778776584) (lf 1409392645) (lf 1409392645)) (node (lf 4362477609) (lf 891809489148756016) (lf 4362477609) (lf 4362477609)) (lf 1144036915530088654) (lf 3514795)) (node (node (lf 83418980840616371656237060) (lf 8781713103371979554824) (lf 83418980840616371656237060) (lf 83418980840616371656237060)) (lf 35738222026781) (lf 110016824868412175078228012) (lf 7822176177757792567324)) (node (node (lf 17044242358287) (lf 792714901499052046) (lf 17044242358287) (lf 17044242358287)) (lf 1646665) (lf 991351) (lf 8486466139891008454702)) (node (node (lf 101716705222793) (lf 8191201126827155750932) (lf 101716705222793) (lf 101716705222793)) (lf 1761367) (lf 3195149) (lf 806229005090111500))) (node (node (node (lf 4764852231) (lf 6936642379230459625480) (lf 4764852231) (lf 4764852231)) (node (lf 1482805) (lf 8117459208518689669180) (lf 1482805) (lf 1482805)) (lf 16443613413) (lf 3252619)) (node (node (lf 14429708439) (lf 8117234002149041668108) (lf 14429708439) (lf 14429708439)) (lf 95507501207548606221221916) (lf 110620845065368920025317422) (lf 9371909846634584522782)) (node (node (lf 12886196380) (lf 792723697592205326) (lf 12886196380) (lf 12886196380)) (lf 876635) (lf 17114816699) (lf 9298023806540972556346)) (node (node (lf 4094009381) (lf 7305703371390492999706) (lf 4094009381) (lf 4094009381)) (lf 66526963769429) (lf 3244315) (lf 1112519959240359948))) (node (node (node (lf 900812294652502150) (lf 6936714436824497684488) (lf 900812294652502150) (lf 900812294652502150)) (node (lf 1564851) (lf 8707854103567829532742) (lf 1564851) (lf 1564851)) (lf 7584145481) (lf 1026907585788018718)) (node (node (lf 10404369013426366930962) (lf 8707601870102859120652) (lf 10404369013426366930962) (lf 10404369013426366930962)) (lf 12819325087) (lf 1974509) (lf 963862685677174824)) (node (node (lf 99517413531813) (lf 103359999082510) (lf 99517413531813) (lf 99517413531813)) (lf 7449862223) (lf 139104664395965) (lf 8855473093253559795784)) (node (node (lf 103915728511141) (lf 999883785980543002) (lf 103915728511141) (lf 103915728511141)) (lf 14967070931) (lf 3359031) (lf 806241101328810020)))) (node (node (node (node (lf 1204357) (lf 135805658841176) (lf 1204357) (lf 1204357)) (node (lf 7449468943) (lf 8117459195324550135844) (lf 7449468943) (lf 7449468943)) (lf 138553297895580) (lf 3277145)) (node (node (lf 1812111379) (lf 8117459179931387346952) (lf 1812111379) (lf 1812111379)) (lf 1531963) (lf 909419) (lf 1026938372113596502)) (node (node (lf 14832345243) (lf 990868890010189836) (lf 14832345243) (lf 14832345243)) (lf 14228717700) (lf 2007157) (lf 8486313016404165951532)) (node (node (lf 15503515783) (lf 7305604288900155785236) (lf 15503515783) (lf 15503515783)) (lf 981902380739747986) (lf 138555110064320) (lf 806229004821676040))) (node (node (node (lf 10000343173) (lf 738665108095483912) (lf 10000343173) (lf 10000343173)) (node (lf 132504104607913) (lf 8781541988576371720240) (lf 132504104607913) (lf 132504104607913)) (lf 53332690051161) (lf 3244397)) (node (node (lf 7822122132367603810436) (lf 846753699786244108) (lf 7822122132367603810436) (lf 7822122132367603810436)) (lf 68723570860085) (lf 139104396091621) (lf 6862963500321660567580)) (node (node (lf 12819095707) (lf 999880487445102606) (lf 12819095707) (lf 12819095707)) (lf 5973286921) (lf 2089207) (lf 7084387492795500675124)) (node (node (lf 828759099802173576) (lf 8117459186528457113620) (lf 828759099802173576) (lf 828759099802173576)) (lf 1108007568553951382) (lf 3326221) (lf 792710508217499660))) (node (node (node (lf 13355901063) (lf 8707529810309797806088) (lf 13355901063) (lf 13355901063)) (node (lf 103916265447573) (lf 1062952873400926268) (lf 103916265447573) (lf 103916265447573)) (lf 7449927751) (lf 3187075)) (node (node (lf 48929945329673) (lf 6051225687487578062860) (lf 48929945329673) (lf 48929945329673)) (lf 139100905971885) (lf 9372026984762366017742) (lf 9297933724652820332584)) (node (node (lf 2617548835) (lf 990882084149297166) (lf 2617548835) (lf 2617548835)) (lf 1695883) (lf 2072701) (lf 8855401031261475225664)) (node (node (lf 7315365933) (lf 8707655920994969059354) (lf 7315365933) (lf 7315365933)) (lf 66526426767385) (lf 3178789) (lf 103366105989134))) (node (node (node (lf 1155085) (lf 8191093033839028895752) (lf 1155085) (lf 1155085)) (node (lf 1564823) (lf 8781713137456840015942) (lf 1564823) (lf 1564823)) (lf 6912811049) (lf 837764098019508268)) (node (node (lf 8043618171440365453450) (lf 792710506137124876) (lf 8043618171440365453450) (lf 8043618171440365453450)) (lf 17114325151) (lf 111830139851395718072385586) (lf 1035920280117837864)) (node (node (lf 125905424130181) (lf 108857557303310) (lf 125905424130181) (lf 125905424130181)) (lf 1827023) (lf 14093884496544902398014) (lf 1035945568885276758)) (node (node (lf 130304812916909) (lf 8781641055673546145818) (lf 130304812916909) (lf 130304812916909)) (lf 16846119067) (lf 3350935) (lf 891811144321777712)))) (node (node (node (node (lf 1335431) (lf 5460866824533992112136) (lf 1335431) (lf 1335431)) (node (lf 1071961176731410598) (lf 8707854084876131860516) (lf 1071961176731410598) (lf 1071961176731410598)) (lf 53332690034719) (lf 3277149)) (node (node (lf 10403111059) (lf 990866690986934280) (lf 10403111059) (lf 10403111059)) (lf 855787295844221082) (lf 16040943843) (lf 8855220865286147522584)) (node (node (lf 14832345237) (lf 8191345237617185357836) (lf 14832345237) (lf 14832345237)) (lf 98531217821735768226848834) (lf 16712114405) (lf 9298023798844391161900)) (node (node (lf 3288670245) (lf 6936768486617095995412) (lf 3288670245) (lf 3288670245)) (lf 64327403610133) (lf 3318163) (lf 98415418212360))) (node (node (node (lf 11074117765) (lf 74772696383496) (lf 11074117765) (lf 11074117765)) (node (lf 1080969475564863656) (lf 1071953475720118320) (lf 1080969475564863656) (lf 1080969475564863656)) (lf 15504007331) (lf 3162479)) (node (node (lf 2080579607) (lf 999876089398542348) (lf 2080579607) (lf 2080579607)) (lf 35738221977645) (lf 1135039063399415980) (lf 6862999529118679597084)) (node (node (lf 999903581552459926) (lf 792718200033984526) (lf 999903581552459926) (lf 999903581552459926)) (lf 1646729) (lf 13872496543863466033208) (lf 864790090944610356)) (node (node (lf 1342130966160048162) (lf 1071938082557329428) (lf 1342130966160048162) (lf 1342130966160048162)) (lf 53332287348821) (lf 3178773) (lf 1112497969007476748))) (node (node (node (lf 2751668233) (lf 6936669400828223897608) (lf 2751668233) (lf 2751668233)) (node (lf 9002857885867424759956) (lf 8781641074365243818044) (lf 9002857885867424759956) (lf 9002857885867424759956)) (lf 1108012517094375590) (lf 3441023)) (node (node (lf 84122774184073) (lf 8117261023746805940236) (lf 84122774184073) (lf 84122774184073)) (lf 9298023808194401632412) (lf 62129856946225) (lf 900812290893873192)) (node (node (lf 1351717) (lf 846773490995822606) (lf 1351717) (lf 1351717)) (lf 128657491869834) (lf 139105067180221) (lf 8486466154184659615816)) (node (node (lf 59926672416805) (lf 8191201130125690634266) (lf 59926672416805) (lf 59926672416805)) (lf 1794139) (lf 3326245) (lf 122057803939854))) (node (node (node (lf 85771370446980) (lf 7305703361494888349704) (lf 85771370446980) (lf 85771370446980)) (node (lf 9076653869361316282518) (lf 1071986461069115480) (lf 9076653869361316282518) (lf 9076653869361316282518)) (lf 8121000009) (lf 1080958477897957420)) (node (node (lf 33537051025429) (lf 8781442889593360089100) (lf 33537051025429) (lf 33537051025429)) (lf 106115691421873) (lf 2007251) (lf 8486529186987256873000)) (node (node (lf 8412490009117514285188) (lf 1071965570347876366) (lf 8412490009117514285188) (lf 8412490009117514285188)) (lf 16040845519) (lf 17114587327) (lf 1080989262411497568)) (node (node (lf 130303739076749) (lf 6936768495413189017636) (lf 130303739076749) (lf 130303739076749)) (lf 68725987057749) (lf 3211591) (lf 990890336124108848))))))
set_option maxRecDepth 524288 in
private def p18086 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x144029827e887301cc21c426588ae122a091c073024600d403f40718bee16aa037c06f002601c20c2c26509ee192c2f8417d868e146200cc185003205f233bc38f07f119d61f485148cdb17a42e945cd8cb217322d7c6590b5d19a602383188547092415146678ab212b2331c33f07110a8612482a081db0a6407643b98a760ee2330c38d0a29049e03981268cab110c25546518b4a170632c85c08c7703540a846138c26103a250c3a507421282317c0450635184e1d283a10c2518b6017802b104d170e32785c28c370f9c209461389420d7a2f3c53b15a11286250849f0a29146628c82990bce0c0c07645b780e6048c2db45ef80e62aca2e8c03901ce06b4038454b8a960a8228cc3490a31172607180688b6f01fc041803f0409163e19f829e8a8317dc2db453f8cb2186a28cc2990381132603a809b158110e6091807e886b14ec29b842e886309c4288845c86bb04940a9430d849e0602181c6450ba10b7e02a8ae2847307bc11c42d186060c3413f42cd849a092c01342a7951612b214fc045074e0c5a142c03b06310a0e1b2802f00f62a2c255427d8c5218ea12dc43506a610c206dc0cb076d02f627583868043005401080fb01b60a7c05e825701ca02d206ec0fb029d02f605e80fb017e053a05ec27d01b60a7c05f80fb054e146405e82f704f2096c06e427d81b60a7c05f80fb00e60a9c28c8259017a0bbc21c82de842b0e8c28a40bd81b60a7c05f80fb00e60a9c28c8259017a0b7c1038075027e13bc13e825b0a82165a06ec0bf0a82163a05ec2a700ea04fc13d821900e60a14166829f01ba02f406d80bf01f6146412c835d06ae2b2c168821509b212fc56286830cfe19d4264828311fd085605f80fb01b60a7c0398285059a0a9c28c807505a204fc06e827b043202f412c82830f6e1ecc45a821509de2b12141c10512ca20043fe8a0503a2085633c86610cea0a0c10a85ee8a3301d400a802105ba02d417780dd027d0a9e14f80db01f602fc03a813d0a32140427d825b054e0b7228cc5190a5f14d42a0451980e60a7c06d80fb017e165c2c88acb05be0b7412c843989de081a166c35b01f6104a14fc28501f60d6c039829f118e040420988f8857b09b4134813e853f0a1407d835b020a03f420989a4850b03ec1ad807500e6236414289950216104c4e9428581f601d403988d9127e02fc046885d01c6054a0ddc61306a1036e07d835b0376104c06d41bb86b603ec03984130376041c08288f2837723e40818a2681b701d403980da8287023444340db939a236408789d2817f0c2406d80bf00e60d5c0a182850d01050e184829f01b602fc3488357070e13ac10d81bb0d0d036e039835711e6257c1c384ef09d60824515821b145a076406d40bf86120a7c0398357017e050c15e82858256082205fc0bf06120a7c1ad807308260a141668103020e23e2166c2990cd10af615e86690576199a15ec2bd059a19da142c07506ae274c2ac89d7025713bc1c340bf861201d40398357028e02fc49f88d903aa0e1c27584ef0436276410480db842e19d205fc29f06ae0a6405f868f0b160e1a05fc29f01b6146405f40db853219b205fc52f053e01d403982990d1a198c05f83d5050a14fc32886550ca618bc31685c901b6028c09583fb087118d632c863495c70cf41954ae192c6085c51f4adf86ae0e1a56ec3e5026603aa56dc09701d52b662fe863295af15c42094ad581d6172c2d64ad3867e0e0a568c38d077117b632985ec84630ba40c4823104312b3e0c48218959b06241104acb85e201d4564c2490a9e0a9a131c24704c50a7e03a8249053d0a1e123828704bd0b9e2768386853f0b9c14f4ac78876117a12ec24704b90986123826085af01cc0118015030205fc16b8208958b01cc56281d103a623f2562c07314120764471421d843a2b140e9882e958b074410ec0731046076443c421b843609d410e4ac38522031c07445c58c8a1712560c3ed01e52afe29d80c7071a0eda28fc5350a3e1b9a55ec5250ae6142422a4abb84920a7a149c535052517e629385728bdf0b8c17e82650bde17e21e0c535078110fe29c8191087e1172285c4fb0a160eb255cc5650b2e103c149c2930a42150255bc26904ea06d255ac11f074e1042559c123008201fa0b4c29104f603040b481b495630a440db4aaf807e2aaa01ec11b007918c6058803d80e600f403f459f8b3e18c2040c07303fe00fc0404127807a049c03f4aad80820c62379c07300820202377c1f101011bae2be84d906b210ba0dcc18d08c106ce0d9826b03711b9e149854087830a542a043bf87821bcc37d83bf0dd50f0637386ef07821ba2373c3c5079e1b9a555c0730101178632b85e0955316cc30fc6450c3d17a62cf85e8954f038c05a4aa589e60e1a2eec6290bb92a8e1bc82209543139c24c84bc8bc719642f145b98b72178a54fc3f306bd2a762ac84ae8cb7125c10881be8c97196c32545fd8cae17f254dc4df09551b5e24a84aa8cbb156436b45ef8cba17ba54cc1ab00d52a5e2f086570b592a562738a9386f20e12548c45109792a3e070827e8b97195c2e54a8d8b9a16e632c85b8951718ec31485b4951316c42ecc64f0bb10a8e178854f054505de0b58177004d11f6544878b08fa1c1a544c46508d61c22234c46508d21dca0b8c18d08b905a60b48171004d) (ReplayFast.packedGroup 6 0xae439b42c183ae230215ac2c1055e1ad415586b8855f0b0415782b50e251aa65c186e508da1b82160c6b70e220b0438d46a18f5e1f2409987aa87931a841e446a796f623d2258c4b10e3e1c64155871c896312c438d82b70e2512c615882c30e2112a6061813e879b02cc1e640c5825a053a060c0c50182009a1a2c4a9068a12c2351c1250ad2105a350c1e503c1059e0cf825102cd0f5e2728b6487a7012c027882687a3032c01343cd8a5a09820f4c1e911e50f2e0f681eb13fd07860f08a2b03ce28220f0c1e103ba284a1e4c8e51212076c47743c387860f241e586a3078a1a9a1e5c3cd078e1d9a1e4c3c30eba1a841ea876287870f0c1e486a907a21aaa1e4c3d707a61dea1e1c3c307920f2c3564b85809e0db404548e583ca077c0f188e49707121423887708e0f11bc24184870e0d2e0629c853709ad2dfe027804b10fd07a60f488e280af015c19540b5808602d23fcc7f906621fda5bec05b05992dee47d83b111ed2de61bc84eb070103ae08283e301d5033606680c300d107e601a81f895c72b8c2564b7783ea020a5bac01700fd2dce14881b4854f0d94153807a96e30c1c11d4b6f87622db60278320963f122c0354aeb87c62baa0bec33f152902261ce8ae8810f0224043817c960b16b403d430b81c600dc180830706162c7c245809916092dae13580e884af095c05a4b69892a070a2a4c027059a063c13f45478a8e15241af4b678422070228ec5950b2614742c04b65893212fa5b1c3e716c30dfc1af4b4b86222d2a246c48d0b3e181217bc2f70a0d2d7e0e2807a96bb155c2074b5b8922155c25f4b598822105c1ef855716af166c31984ac8a970bbc2a54b55822e0fb420842158756085259bc61f080d194e08881390ca52c8626184bd0a8e2c8258dc3f316350c3657483e1166d02ae18680aa96a7103c5a8c49d09360e945a7c3a10a292d36187823e8bbf177c31e4b4b8a9e124c3064b4982b2058a21ec43d0876009c196832b06f6036a3d9c7b30c112d1e57780ee961b0dac58643ef87e20fbc59c4b45892a07345a1c4ab168309f4304460d8c02183259fc4950c152cf624a81cd037d2cee24a81be83f307e455545b989ba12aa1fbc2170b710fd61fb83f51673112c2278514966f187c1a84b358c6a2a6a599c6010b9d004618180108aef01042bb40cf819e0eea54dc4931535149629284548b8f0dbc2cd424f8b8e1882012c025012a060412780a48d1f046404d80f68ad7125c0df454f86d61a3a178c2f10a9e0a821d4c56b0752105204ec09d0a2913a622884e8966311443274b2f806a01fa596c5c30b9d18fe099863e96570ec418f4b2988ae1d7a593c03b00d12c961d88ae9162e0c7e1b58457063d2c8e24e8b218936145258fc0b5016e14b412e4b1d8a56098a58dc13901e52c6604b80fd15b92c5e300861c962b0ec41904b138bfe178c588c1d11597125c0ac8aca961f19d428a849d06bd2c3624b860a813b02741cb4b0b88a219a2584c1c5097912d6225844f062619d420a84b506bd2b6e07e8ada89d312640f984e88c9700ec3254b0780120c8a582c1a700cd2c0e2b284ba96030a24296825e95ff07e43794afd808e114418d4afb8b2e165457cc5450a0d2bde178854f0a0d2bd621d845c95e70d5425e4af1871a0eda274c4e909792bbe1818350951f039c5474ae987c22ba2576c42d0c4e180a2d1c5fd0b452bae04b810101d5032606480cd004d16e604585b9037d007600e806895d310dc2044ae7862e2b9629484548cbf06fc2f581ba89ef010403f446988d213dc32f4ae3838a1bca56ac30f02a12b4608886529597085c0df464b80aa192a563c619158312542cd4ab3821600bc03d4801889a114c28a47fd8afa164a3dbc0e1034d1ece2f884ce8d03015434046eb8b960f8c37580ea8ddf172c1f180ef0dd700342cd46e787c61a4604b80ee8d1f115c191468d86461a0e26786598be2181232bc0390356019a329c09b01e5146618085188c9f01141d3831a8c9b0c3c0a7464587d20fac2268514835f124c10984d0834f069c0d7827e82d303140b4463f805e1a0a311c37f0dd502f61bc80bc8bef0dfc05e457780e61bba234c5310aed0c961888324863f0c4418f432386220c8a129c46708d10906120825286430c44190454b8492152a27bc65309ed16862fb85a08bd717dc2f545df8bee177a2eac5f70ba9171e2fb85c68b7b17dc2de460b8cb2182a30bc6450c2d166632785988c2b193c30a46018c9e18022cdc6570b35184632b863e8c1f195c31144f78c9a13da1a8c60f06a1183630683508c17182c1a846098c220d422cdc60906a100462cd80108b431684008459d8b3a00422ccc5990021036e1ca80da8d0f14e456345818a6a1b9a0dcc539037103d603a80f481e301d407840f780ea03da07cc07501f10a9612482a48a0f14dc2c040f380ea03ca041c073010501f6039807c81430934050425f848e097a22fc53908bd118e29c846288b714e422d41718a7205c222ec53908b9118629c846080ff01cc03f43b58a760ed21dec53b07790ede29d83b6877714ec1dd44318a0e10c2313c6450c4d1a0e07e809715aa01ea340c33b00d519fe02383a50cf3114c18d467587d619d2325c33b00d1191e1d883510642182c32c85fe8c530d4c20845f18c52191a2d5c49503b20a0a28cc30b0917)) (q (ReplayFast.packedGroup 6 0x1ea3d7c1d3169109fe3d887af04fd206e0e789008bb717142ed43db81aa0f6a40cc819103609fa427c5f109991dce0f5849309ba0a0a2b7c5610add1b8e35487730ede11d437141038206217c07e884e8a9304dc14e8ae08a3718042f243a980aa0cf428d41938a92064c13f426b84d60ea22aec055067a169a1a3c299068d0ea6134822081ef026c08880f6813b0ea420a855d01390d26071811f0616054a1a3c3470692070e077800b038510461f3811f0821146608e830702a50c2e071851906152f2e04688788d1f0db41b88a5085d70bac26c42ff85fe122a2a5c247049605ea264c1a116910466264868f0a9604625e4c5fd0b592f1e1e78b48978b2bec28e858109f6141a582c52b021e2c125e1c30f09ea08ea5d4c36f1751037606e807a803307bc00c4239860e08e2577c61f0819195e1f28aef16310cb602a832c8a33146432b4bc1892613742534bbf86f20b9a5dec387023e18a25ddc5350a6e1652061c1530186053a58ac5570b2d1b9627a83888b8f0ec42164533821e1b92298c5310a66133208cc1191629055607e85c71609052607d81488157002c0aa80aa97730c242c94ae1822e2b820a6c309022a053220bc11f082d2ede0ca8460976b10742664bb3824a105a2e3c36f0b8d2ec606b8101014d2d9e14c8b668f67124c3d94baf9462115c5224bad892e1eca5d5c559020e102a5d4c3e5169501e60268078974f124c1164ba589260dac2cd4ba389260dac3054ba187c22cfa220c15d08812b16123824b030106b622b8ac481bf06b40d2827e81a7030c13f409981be02640694b9f87c6041c3884ac5892e2b125c7c1e30ccd1b5e0e686d6895f12545a485df095d134610884d096af124c26f8b5696df002c0564b478aea10ca58ac3ed08292b861f680f4958b0844267468f87da1a3a170c30705c12b0e1ac84be8207040c084884895670f8c1f088668e2707dc5c7456b82b215aa2e3c3e50b3514ae1f084970b8d00660d480188983093412480f684ab0d64260401984aa006212ec52b04b908d61b582348ddf041c37746e583da1c4a0b3c03302cd10f6281843c8253072409442b986d21b92157c2b9055d18fe1f2863e835f137c0d7413587c604d21a5c00f06951c1e1b68b6e879707941e546a98e0e1aa2311c4eb0c452a661b18ab28dcf04043734a9380820c5a1e6c28b0799036e29d80da8f6f0d5425f469d892e070a34cc307047d1a5e1ba82808d2b0ddc552469386ea0cf41c2468b87da045c209468589be133a216c3e1085919f61ba833d050119ce0e8865e8cdf04dc180814e8cd70dd419e838282e310ec0b8466587ce1042264c1190991194e0178109171917ee19d82848bdb110c2e4c33f0509069e1f58b3881e3045414e813701e101a60d380690f6e01aa0d3c05300a22a3c0d3806e8b7304e41f9811501e5169e01b85c88a4700e454c451b86ea0ca228bc457042e1caa1eac11309ed0f3e2ec85e485fb0dd419c838485db13b454942e38b4e018216bc31107c20da42cd42d5866a2d2a160c3f30ca50a062798384848300ec19d8316846f0ddc1c34235809e0cc45a5423387620cc43af8231871a0ed2116c3e10b8d08ae19a854e843b124c2dc41c189da0cfc549414586ee0e0a05fc097151902ce14c8497168d01e61b48b1480cb17742ce4015802a13bc56f4021824a2e4200ac0210d2601cc1ab8387002a08d41848208802b19f40e08015046e162405f40158cfa07040398023002a05fc0328ac5028e051411983070cd619bc3428079010a0b0445b4021817a0d5c010821b00cf13d41c340658cfa19940398023002a006c339817f00ce017c10e402186ae0e1c34284f505c602f41158023002a2b841168065004205fa032c0bd045608b40af8073004600541ab86990706019434581830502082417e82a90bf617b412085170a36160434e406580ca1a74291858080cb0f141e783d50d2e1a5433280b300ca2b0a116c073158a081c33e422b844608a410d8684844b0bb426c402180e6081c1048023002a060416b82d5004219aa0e0c225045a08ac3428693046219ca0dec5e10b9607040de834f001603ba544ca8902c90a2613d822082eb0a24295817504c10a36291828d0a5d2e762788b9b8ace12fa5ccc35b08212e5e0478093107d2e5604688529727023c4e84b918ad2104a5c7c571097d2b5e0928ad6971b07641b2807a8aff14841e0413d8afe04f42194a8d82662b745468b8482530f8c14c81350cda2d9a03ec12900f92e2e0ac865a8adf15bc28a4b898782054a03ec03f03f601f25b3c49716cd2e1e2c481529707125c0ac81d1099e19240df4b7b809e153a377c299092e1bba5b6c39d07b52d960f3807a803f007c21f832a86470dac191468386d61a0c1914767899e19262f5864885bf0dd416f471f8876116a38ec0610ca202922d1c5a300c11c5e12887168e3700d4555435d860e0d721a5c34b001a0d3409a82990ba7174c38cc5e9038504d614c810701dd027e04f813501e51c4e2ac8493054d1c4624a81d705320d4430483030bd203bc0058b688107080404146e5866601341d88aed06410c8e02683228d731ae44dc836d12751b8619c83168d730d9c35bc33907051ad627783808a4f149c1d643bd86ea0ddc1de46ad80760c6a355c36d16d90b2640082c5808e0c6a15cc2c50592) (ReplayFast.packedGroup 6 0x23cc4ff803103360a3c031818d030e0b7c4af8a230622013c52980cb13c200ec1b284490c7e273403280750129018e19f80510362039c593405180aa288c0318051051e0cb451283bb0762294c10589e106621c82032c15900ca2d22196c03d006a048c512864b144601544ef833b048217ec035838d06520cb41be81708c97257c0918a2717ae273401e899f12e215561b68133086e15521bdc37b0c95296e04688f294af17d44794a53867e294627783888beb02344af45f3944a288c5448a2c859f061c013422782b20a642f982cf044e2f3c2fa424586722252121c243048a16823acc4f505f90fde24b83f68e8f0f8c16a450f8e8e0aac3ac43f98a1e14241fc44c9805a1322381c4f5046d1c065778638891b0da424646ff8a3a08f2238c4710e05119e37f8a510e02119c3824a51890211d43c246ff890a11b423c86fe8f5f0dd41af46d7892e1b5a0e1c1c30c791b5e2708bf08bbf1ebc2ef86d694570e8c1d58b20896712cc1af473d89322d8239bc4d909ae065422f41bb838606ea2aac3b10aa918ae58b80888aab2bac315842c826b04d42df420589ee1bcc090820485970bd457c42bb85960aec39b42bf86a60d542aa42ad855a0b1c15f873c93c3032c47281e111e5192e02a833b0076192c0358abf02e20cb24d8c44b161d01b601d833b00aa01b24b9c1a3033e21ba484c04717a91afe1bc86be920f0d8c595489186222c320d7c373035d203e0e38b8a8983011c260409980a2026238ecbbb15711a06015871c804b0dac5a54017802e00922d4c4970c1a08aa21ec11300fd0b8e2cf85a88197032c44882e3120d01e619980788197172401d880f121201cc38d80cb14a610f40b9868081970b8c5158973101e24245288a6504262cbc07d8b6b051e2f5c06589e1017e26c2528c37915a525c65b5828e901f25cc171808f145520360168b0685c725cc406889105c625c2406ca57101e203401d833f0b9207045b5806914ca0a3c13b827515ea0b7c52983bb14270ec42e2c33116510b8e52b803d09ee1bcc2f789b101f6044c52e89e1012e25cc171889114a207045b58a5314ca0a3c10b8a8c85c7025c2bb8a1300660e7406b8bb10096171419b81a105c52946039803b03e210f24efc2410bf614a41d649af87da2ad24b8c08d1211241e515809112e5223e21b8b6c891b0ccc246468f86222e92147c9af051e223c0488970851f0a3c01d833f062e26bc4b8808f120e2fcc02a8a5106221a3c52d8bd713be0f8c38d81c50b92110c5698bef06f2298453183611683124c5a08a9a97e700f438d85c90a520cfc01d806b02e62fbc1d6850f08a92fc622b82110d052fbe1c484b9155928a61aa84ba935f26bc5144bed842e2f9a508c379070d26be4d7890715fe29842bb8a110dca02f419c833f14c62944191888e89fb143c27e83ac935f25c4046888f06930cfc372428f869226bc14789df17da223c091890701fa0cfc14289710712110c04784db0b5628a42798a6097db25c42f78bec8d6f0dd435b4349869225c2405c3a7101301143704349807a241c405880906912fb6046890695e30c9c02b8af0851f25c408b880b101213dc483808d111e00ec19f8bed0cde01a20a5c14b029e0a3c0744bed811e28a21a4c08d011e223c1a48a2897d709a410c401d802e00725f4c10f15c12f9e5bd86598cb2133e26e845709260dac2674be587c610dc09985ea964b0cc459243cb878a1d920f0c3cb03c112a617984a897c72624520808f123d2f8617482f302a12f7e1398513076d10f62fd833b00aa10f43604bdd8aca104a5edc1ed02120a0a1bdc37b00aa0cac0b8806a872f14541d1839688230e9c20840598026016457a831896d70cfc0a24aed89260d8426f8b8e8d8b13b417e44a189422d8a1ebc56707ad1b062fd8ae504811afe27383868be70a640de85f3059d17ae1b883b115da1aaa15ac4510b910abe15a82af0bd61afc15686c08bd70afc15986c48087010c12c81828bab023c0498834872b09ec5b5411b8aca0f5a065c11b165d02861ca80cb0141070e2ea85eb038500463f987ff0fd20a640084bd982b20a640198011812e0d2c00886e6954f00dc55340f987e6092412680f8976715c45d940838242020a145c11705152f5e0898b2e97ab09c413384c117aa07cc0db4bd58496091c228818081f304e407c4bd3839607443f74bd183961f2a107c211041e1f8a39dc2c305621cea5e7c5d902c12c160398041059905960ac803302c91306125824708a2060a145c3ed098104d62e58134816f02dc14580ba8ddf07545824095812a009a1a3c5cb06c2075c1a386ee81670f8c059484f909e1812024c04906412f360ac8bcc96bb19fc023831b08861134253867516b9017e02f8160834f0fa40d3422b809a08aa5e6c097053216642f2869c9677073c14c869c85ab01341b582d4891b0c441f0860d00f10c8e22b84dd066a0684224848d06452c1e19a804d0342168c2a74ad98a9e2b64255477b87621dea321c49306d6133c32086430bc618045838b3a96cb177c2554b2b82162a64554808895c300c45b24673892e0564339462b8baa18aa375c6eb0c312a261988b2a8ecf125c3b3856a890f11ec2438b488ee711243b940c7818e0eea34ec1590d39174e1f280ff0532056424b81cf0ba61a420b2c25102c91ec608482511512))) (q (q (ReplayFast.packedGroup 6 0x54c0a780c3129a03a440682bd127a0514332831300310b4e35b8942859f0fa41f58b3909750b3607e810b059d0afe1f7873c808707f4021428b84ea09a40db428187ce008213fc53f0c162d6c205418b809e06c2031c09700c501960328349111901964b7804b04fe29640c58903008200f42bb8aff155626b4362807f141e032c0e2802b149a0c440d0844900ca025c08989dc84ff012c1b9808d120601042bb8aab00fe283c0e2815907ee044c4ee81330e060a3a0c5c1c1031509be01d837a84a70fc42bc82bf0865093619c8b0a8497139c26c424988ae08443b3424788ae0844321421f8c92196a107cb370c7107ee24a81d70ccd06c624984dd06622b620bdc5c908761b020bbc4ab0c6e176426440d388ae00c402783111622085c24b81d102b217945c183f70cbe17643008425090e0c82068c33f050102ce17980d281630fc4217409581a20f4201fc03f067e00441c4403f80221444280827104ce09cc126852f05fa117c02d803f065e0e1420f825306ae05dc0da403f84e209cc00882fd00b600fc56f82cc807f1444138845f0a02099c2978011008e06d401f86e280fb01f404a803f06721ef413987c104ce0cfc197827104de1eac02d80b10f8a0b3403a827f17ca02cc3e4403f867e09c41338047062a06d401f40b3802208da058c07d012a0ce43de82730a260ee43e0851104e2117c008850d04de08dc3e483b1177e0a2c3e68507027e1a8436686cf098e1b2a04ac07d00220e141bb87c904e6144c1de82fd04e2144417684630f9a1ef450987c080fb2c1403e801104e209cc1c4833f00b501f600882fc807f0044288850104e2099c19c852f08be0df2008c07d09ea00fc00881c509822f4a03ec03f09ea004403e81d9100501f601f8077002207945e8403f80fa13bc04a84f5002207141388267039a1ed401f87ee812b13d400881c504e2099c3f887cb007f00fc38d81b680fb01f427a8011038e073c3f9407d80fa020c27a8011038e1ed203ec4f5002201f40e3880280fb074c008403f8496091c023817a802313d400840398892177a008c0390faa13bc40184eb100a01f43cd808d0f6a012c1b9803d0fce00ac0588aaf007e07ec04a843d08721fcc07d87e900221ffc04b800f06c202ca058c5110a0209c41398b0500b6115429a407d89d60b6c275803909de1f54402880308620b7c3fb87f917cd00e6138826f09d6099c139807d007213bc40c403980fa00e405884ef08e502c603e84eb0362172c23f820f04e209bc10f8249048e2cbc38d80b108ae1b6c3938725045e1ca416984ef0b12032c15b8734816301f42e5847f05be13bc409407d89d606c42e5847f05be00e4107827104de087c03e837301622cbc24184a50a1a14040918bd7024215cc40887eb100e15641b083e30d122d5a241c45717ce1b6c244822f0e66162c39440b189b602c424985c909061952058c0b10c65120e1b287bd17ce0cc43e040b18c22133c241407d8b7e00d4597833f062e01bc05885048073172c23f82df036209c413784eb043e1f6410784eb0fc6115c26d8249048e1b6c39387250e1a067c3e98039088612e43f084cf0c8218d454d834506ca0d8415b807d0f55172e275843088e7023c3e542db841e201410b87d48363099c13881b7067e13ac218826704e206dc16f81b104de087c2e581730e360b6c40287d50fee115c10b870c85b705cc2758431041e1c2c38684730e1e162c2c382da8b97099c13885c9036d16fe3e6808f0fc500e601c8ac48a0b1414549458d848e0934553453586722ab2282c5010a26048c1d642db8492091c16d84b10f76023c3eb44838f7a023c3ec447f88fe120c3c6808f0f21120e04880930f5511fe01e82710a02144c1398b05008217bc02d83ad0dc101f63e987dd00fa1f5a23ec12109ed11ee1a98382880b014c03544038a0a0eb2073c0e703611006049808f10810ffe200840508060ffc35744018dda1bf420086b2880b1014358447786e2195a238c8250342238a230c08f128d094e129846088df057428a44058dd2101437e44678a6a14dc2c6441f883e1b8c354847309121c120c5c18b1119107e37186a90f1611dc384425384a6107c3b884790edd118623084670f0a120c3c3446788e611bc3c444618eda1da4236876a883f11ec23f878a86fb119c23e878908e21e1a196c08d11090b3e0468946831702344b74187812220ba073c18b059d018e015839d17610146028887d00c60a3c07385ef09ee00f451380fb0226267c4e6802b012e289406b839d014e16fc2e58add12bd039e47980510bea21f204ac03f00fd018e031805110fa00f452b4063933e257c1bb83830672288c5128387012a289c1ce8062812b014443e85ef14b5018e028887d01ae00ac04688f3008213dc21e80fb139a025c05385bf0bfa08ac2758a2c80a32dac0318a230676018c511805500a200ec0354063851e0da4188831d00a20cb4479833f071201bc26d84ef09d6031c0658a2d144a17cc1b2845709260ec419885ff0c0a1d745d185f117690146147832d11e61fd43f9805100720cfc03180cd01be257c09b89cd07ca0e2433584ef09d6288c0658a2d06ca08d4512406392be0cfc02881a5051e0cb4479838909de13ac0658a2d06ca19ac5118461144a115c19882350eca107c3644051867e01442d3899f065a) (ReplayFast.packedGroup 6 0xaec00c89b6835b13840d642d386c212f2124c361173d091e1b582d2839b073412341c7838e092216fc36b05bd0b0e1b084d0815314ec05442af86660b0a0e4c075055d06f60e481bc848f137c123424989c2092216fc3110b510b0e015837a84df0c4c137417b82f60b7a09fc37307ed0326064813e85770adc0828019132d041e15d810f020e236a15dc90113b6041452742b7921e232c08088da844f18541ec4219844e0862050c2bb0e9a1d0415b875a804f028401342b18562143c3a942b185620b0c15b874a85631ce4158873e8433065410c84d885771cec3a482ab0ea90ace2be8594855b0ab425882bb0e860acc3a742ad85f60ab425842f18aa60a82112c2f1044a0a822efc05104a224ba2ebc12d0c751396017899c819b00c41ce82868133139447381d5141900de01b80cd013113960e8881a80170944084800a897303fc25c4425821e2b845548ae8850f094409d8425050e16c2063c4e50ace031a286c331081512e60e384b88017002c056434f8066056414c81cf0a1a025c1a745118066025c14c8159039e14422eac33117c9173e31587068b9701d41fa835e8b7f2cb4575454b92e601420dbc26704e206dc2a5459d88a22a820fec49903fa2a42021c105008502ce0a78153016608ea12cc1ab047102d612c811d016906460c884628b332d44581458d903e01e4468457987c623622b7c67f008e0c6c2208b4e89a30f8c5d544bf87422bf2233c49709a10e4e1c983b4882b1594561846716a612fa0d3c1a7082915b604b80ff0159157e0fb8b7084b70fb401040eb81d604b412d4547825a2b421bfc3e706fe10d4250453988ae130a296ca4301022812288c04f0a1a0d3e2ce834f0e31143607f809702b20a642cc85cf0d21141e0898b1a86170c2c0a940ab800602aa282c2630d85135e2d285c1000110be019842e8993084459e44c78b5e2e32261c04f042e125c14844c1839e2b2a1a6c4490361058e007834d16ca058a25ec34b173d12e60198251037905960e7816488bf19b422f42af8136011401342a985520a94157418d831a1a1a143c5c316dd0a165738284832f14b414340af807a245a054c5290cc101b61d482df0b920b740b88abf00d900060578001015106460c88197004d12d618883e10c8d0ef62e483bd05b906660298198895f0d9410e405986ea0ce41948059064d12a61f0802489130c242cb4487890e290c2708a84890f138c26e8a448907023c440447f812602344b14473812223da237c26d04f606da230c139086510960198424868f041c1a3430b8b1a0c2a22fc1c916cd07ee1b081fa88ab07dc5ce42c7866a1b5a122c33f04890aee16382ba8863019451242dd867e0b72217c1cf179905560178154884b079c3d843478bc20d1a20fc3630ddd0bae5f786f2845f0d845c7422986222e8a0b3c1db02cd089e17482ea8017002c0b041bd85320564113822f045205840de85d6882f048403f440b96322ccc38341d383a612ba06fc0df163d04ee0848ae0816302c409d85e6849712641bc824a87ff20c41f8c09111fd0fbe115891087a324c4115893a81730a3414980b885230dac34640b3852202ca1dec4fd15c9065626b819509b10ee627784bc86f7013406b806085ef2f1c40742f392520bb60478a4a85bb00ec18b404381f6006442482ed10ca0d8c43182f3008621a441a80bd046e0bf44358ab3046a2182059c1890165010e17980fb003221241768865021e217c3cc879705ba114402181fd09850b7600c884905e603ec1768865021e217c42d82f710ba06cc0cf85670612164c2cb83ff051a148429782dd04d22b2217bc695060e14640fb823b0952053a179c4f505e50bb63cc879705da216c19084db074e202c20882f710c2219c434831106d20d940f5849516b10c861d38bbc85ef193c1d38ab5089e2e6431483e913610bb63cb879905b7193c55a867f0c890b361d3841682070fac2a384148087157c2b68afd08a20e8c237804281fb164417b814e81a714845c440c786121ff200cc01901fa042c063886501a60d244e940d38216031c07e8460818f03f406380d3011e2512069c0c705b603f400c810901f600fc43189d10cd60d945df87ed13ba25144f289f306e62dac19f89ef059a034c4e540c781fa006405180fb018e040c05185690c360bcc183835d029e030c15e80e8818f03f433582db02122dac17684c506420dec4a0894912860d741d8833108ae172419f80c706fb1c7c3af437b8bda2dac335894306ca252449f8a8903ca2cd42ff435b8cb22a22190c0fb02120cfc1c1808f06a6104c1a4856900a10bb607e810901f60cfc1c1835306f2104c2b489e285b703f408480fb05b60bb41ad812b01960dec4fe8bbf06410dee33589e9098a023c4eb835d0b922dac19f871f13f2031c509412b8aca104c1a9812a86b703f400c80a301f61e5c081879910d215c4209835306b60d642778381096a12ea190c08f13ad0bb616d80fd021203ec17642f38baa2172176c9f105da0d4c209857113b90bb65528b9285b7042407e8019128203ec41a894b0ae2104c1a98ad2803303f400c808d12890b4e22b884f04550b3633f80470cd20c5c22683a10cea0b3200cc08d00310b362b7841284ab14ec29c8326834f069c12a40198126035c16680fd0212028c07d82d300ba250449f8307177e)) (q (ReplayFast.packedGroup 6 0x3ec05f88dc846713142e4871f067e115c07f87650ee20f141e788bb04262f9a06dc457098a06a4111833f0b92036c23d871f06620084466890311d2082c1e482630e2d06a60d481f5103a0c8c46041f58122084c41785fb105106a645981698122208a06dc223067e172423d871f0042082c1e487228157136c261405f80be02ac06d8a3115fe243a06dc4a50622036c57f8965134a14b40278041010610f4028842f13a5036e26288f9117a233c48b84f3009e1a5422b83310a9e247c30383b100e203fc41580d7055e20340cd88eb03e62d32055c05f015617bc48687bf119622e447a84f307120dec197833f11ce0b84413862d0096035c0d080610b4a178c18240ab8bde017c01f84c508ae036c47b88b5118e1ee41988b7b0bfe181c2e085e300e205a441280d7055e066c238804715fa11441cc8b510156125c10b84c3037e136c584416996d61a9c07f40db80be13cc06d832f071103fe16e833f0b9208c41be40db80be13cc34a803f070e0e241aa84f301b607cc54840db867e13cc1aa871302d2036c45888c5119203fc2c64169905222ec4748903045603fe2ff85e30981036e06d881d075e22ca06dcb7b0bfe178c1a581c515962dec30385bd00e2180c30b86050be2115c1b5882311da035c15783b1092e085c261848509a60f745c2405f80be05a40d4823301b6259451c8a4309ca28c206dc57701b6225c5338979136e285c02580d7066e0f5423e81a113ce03fc52740db8aee010437981f5087a036c32f83350662227a119c233052a28c2119c035098a0a545d78a3914820b7419f831b04650a562bb8277867e0a720d4c8f9117a248448b890f123e0dcc2fd849309ba115c544820d0c0a17c426685750b9505a602f84f10bde0ca448988f509ba22e410b8373104e243446580d7098a13d4033830f052a0d5c04c867f02d209ac13b852f01d22f8457d4169861e13d434f8bc3047a05a40d480e885c70684224806105c6123a332c23d08432adc5e243298cc210841944661866a0cc441444218842246c5f688ba8843115c1b586611182234c492882f16f6035c1d884970986085c30286030c0e17c430b80710b7a134c1578b85090a0f7621083dc8cc31374249845717da207412386830cb315d410685cb89ea172a278c05f0246057e19f815f0dca23d20afc15f067e0cc437288f682bf13142e4871f05ba08c419f84570ebe1b94353405f89e22dac32c80410de613dc0e280fb02be225c5188a6f136e15dc0fa843d0056285c527805f13cd057e11b814509b60cbc330815f0aee14b45f689648cc3115c32f84c31315197e5f688410646255a32ccb6b098a20ac490890f066a0a222edc497048d176619188b289e317bc11b84f109ea23d2278c145065e08dc27a8329865223f2272c2170bf511ae2e98050881f13c45a641978d76065c35e40b3861e2d345dd80b2879f246c0918a7a85ff0bfc11f4289917a248c5f6890e83d323940f4427784ee0a2219dc565081d0a1e50c8a5513720cec14340a18d160282131cb1d04c60e94356433b8062139204cc09911ce232c48088b9060a00cc128821702ca05643b385e508d62f3a182c3051171059626083cf02c90c1648084c111cd0bfe18282fe84df0cec556826f1525128e28583ad09460e3c1af43cd8422261a0b0c5db02c10b8609281f70ae20b841ae83cd1765112e110827701d22f8206dca8113ea287c06585d3138102de0928664814b00c443c409d889602dc33a80db0139017e1288159012e0a645b485e50b86176402f80a48caf068407f4655803216aa2e5c30f0dfd1546135852e882b23444768919075f035c40641a783ee15c409281a686a31594166434b89e2105207fc09701fe094434043038bce0b220ddc10507c606ea075c31107c6124c1a88303045219042ff8457004a0c7c2668007075e15d407542f183a2241a0ddc49703aa0a641a581ba8327130414740bb84d6064a05bc0450c5e02dc17880ba85b3071416c42bb889e172a150c2a10aa20aea325c3a3076d192655b8acc8b972c8c2e542d385a627aa11cc19b04710b4e1698a548c8f2bf42288a2a83af075c1694537861215a401085910a6e19d2322c36b038d190e56085ad171915ee2bd85908c7f09441d887148c771c1c5998adc82cf11240b342ad8b222bdc156422f84a20424052420f8ab2083c117462b952e2a6230ac331098500e60cf803886532fb445a40278652007c013424986220db4124460d912217fa151c4e1051b0cc429c40a18b26165c151828d0141182e10985fb86622f9a2d4c0e30b5117e604b81288beb09fc2d78b5e86371c7c22d84fd063517ce22b83b10ef917b601881dd00f516fe30385bd170916a608e81528aa70764483450f86a6008226cc4dd0a6509ce1b4860d00f109c6139827116f903260648150880713e420144d1889220da25fc449043912f60928309026e034e06986a287ef15141fb44898b7e018a14ec03b152613f414241378ad2122207ac137053a03d20c6c687031a101214ac125061215a406181530b2e0a54074428782120a1a258c43b15c902a628580a8849f093c2064181851a0a4c0c043f78ae617e433c40b581c602d21bdc03f03e619fc22884bf164109062fd826f04810bee22784ba85e3114412e40f5822a03d215dc2f1157601d41af42b7856e) (ReplayFast.packedGroup 6 0x4e02f80450692054419c86e1028a0c64572843b00250546098870307a60a240a883e102b6068421b84c5061e13d41c3835302f6244c26e84210df105ee21b83e106462f942f5854711c1056e417882706c200920a8c82d12220c8c492413b80be04ec1a484f302620bf434a815102b505960d082ae82a310dc1f08289061e2a941aa845502a20e74465881f0bd6175c4064151886e0f8414483d302a2209c4658901005a068406b810d04a2135c030415184be0ec42f58603025a185c1ed815082b720b420a89108277036402f8131077a1d6414483d30276209c48988cb0c5a06841b0844909ba035c03082e30b4a14f431a8bc1061e13d458a413b87a60a241b9825f0c0e01c409d882f06c2124c27a84b5046e20b209dc1a106460abc46941318262059434a88ed09e604ec411833702b610dc1f08be50572235c09681110c99059646281310d2a23b4279813b1046035c19b815b02af097c1d886030c2e223a09dc8ed098a1a4c06d88e6826323bc09888230276055a0adc2fd11cd04ee0ad849306c208d4246813a82af04c441188ef02ae056e3ac88e682af13742498361046a091c24683df07c615d420a88d706ee118209dc3e311da0b0446b413191de05ec249836106e6239c0278331096a2dac476412f86c62fa2081c1d10c562c42055c45701550396047887e81b3036405f83510c9e0b34208880b156a0fa41da858f0366047c1d38b990c52040c4d78bbd0b0e15a42c48b87077e082c072854b04ba0aa206cc3fb00be02341fd805f02ca0364097808f0d6e03bc43f412f811e21b206cc0d909e6131419440ef9626097a06cc165053a03641fd805f011a215c35b836503d611240c5885081b3059414e83fb00be1adc04680d9024a0c1c0a7812d067a226c10b827a81b30784065889b0f4a1e8c08482510622013c12f85ff0c0e16bc2e085cd02760d0c06c886907da045c04f81a916aa0eec45583a50762141206cc251021200c404b8adb0ada03bc2d0822f026204bc1cd839f0536055c0ad80d9030907860f584490ee612bc084863303c2222a117c031045d0a761fd805f0d6e0a741bec08d10e10a76262825f0bfe181c2d785bd053a0df42798329954a0d4c1aa832886fb0df41c6429d824a0c1c0a7812d05390e36046884a86fb023443c865310dd07862fe825e82cb0fec02f834902ca07821a6cb1316f5059619f847b00420cfc1c484ef03a20cfc33584c50b921c7c221820b0476023c0288165134107860f0834b824a0cfc23d8b9083c307841a5833f0b921a2c25b8388869719ac5b5808f133628044e4850d140d078610581e102f6131419f85c90e3e08ec0478a00867b07ac22484af0c661784565432b809e0d940f5834c86531594187833b0e3a2c0c2cb823d0a521542142c03b067e0a142818068861708c4509430590fe1394443427b8b7e097a009c37506562bc400986e081b70cc422b80da84cb0cc4132825e80af0dd419c8669008e0164370844d071a0edc13d845d00ad0b862398828853b085c5c240cf8da2033c3bc428986620cdc41342658c0a167c132425f86622dea11dc45706621c8a119ca1311d9071e0e28aca837b214443085d3111506a61f38117013e04e40a5418781ae195a0b4c8f50122209a0afc18711f9054e0b488e280ab0bf400880ae804f01cc1ba803500aa0cf45eb802681db08fc324823a815f14d402c80410dc202a627e80a880bf1adc02f409980ea0fb4259868a80bf026402f80af007a08ca057c11f0256049c05788b90122163c41340af824e131422b80af0f561eb414e82db035102be093858f03e9026604c803f00be02bc01e88f9117a243c02783310a9e17fc2e6815f09e61a5448f830f154a06f41aa882b08aa24140768153016603540f9880d11d506f607187c70a32241418580ed81f6044446f83e5026603b20afc09900be00f448780af0662131414489208133017c1a8805f024e026447a80bf874e13d45de409980be00fc04c8127017e23043d6881d05b6176205fc1270cc2115c1d380ab1779026602f812716d6057a02fc05f013202fc1708081038e25e44db8a17010602440198a4f112e09445978bd701f606f44f341c786d6020412f81c712ad097e048821306d60204111825f038e21d212fc457098a2cbc01a8bd701f6097c10d8331067e0c6c39542e180be026405f82338446131445e8917121e024422b833110562dac06d8be2817f17bc05f88b90122294c41340bf898a02fc45d88b10662115c14e823310390a7645d833116d603fc1d888be81b70ec407f40bf89c2115c52986610985026602f8099017e0a744bc89b7008213dc23e8091087a03ec527889713ce2dac04b80db14d90a7614e898b1302073619881cc853b088c26284870122084c14e88a70bf6227a14ec457165e2f5c07d861504bf26ec4f68b6b012e2a3453c40bf917a248448b860b121d026602f80bf0bde026206dc45f15b9026611184c5121a1efc45c87bd0122209c16e833f0b922dac1d083a5046211ec0108901013220042e8855b0a5e097c20983c3028e0824156409991720dcc48984dd013102fe2f7805f01b602fc33081f5103a22ec45882338456013401580d70346168a05fc67f05ba0cfc2e48b6b074217441c4847b0a5e004411983310f86233445d89191002084c2ad84130d16)))) (q (q (q (ReplayFast.packedGroup 6 0x4de5198a350aa6268205ac0b50a2e28cc2a98a348263023c0a94103898a172438f8443067e0e2426d80110a6e023c0988331020504c60288a351342124c5ed41038b8a099422b83ca804713145b5802307f6050c046808f017702ec05340b1811a02c205ac9a917da2682058c08f0609029e146887e8047071c5b58377008e008c1338501002206dc297838104120cbc19c8137014d008e046814516d60ddc023832f0672040c098867f07ce0a042218435027a082416282a1074202d4011815d06be14542ad854d0162094a098c08f16fe221c43f836503b206c2072c013007e039208ac4f909fe13ec1d582c881cb131438180dd80ae0c3c27a80e5058a0374149852102b5041e1ce88508207225c5f688a681cb114c18784f502a22f0c0b9823c81bf09ac22540dd808e0c3c27a838706aa02ac2ca859701ba07cc0f783f681bb2eec06e85950b2e08f42a281b90add02d60bf8b010305029e10b80a681570c3c27a80dd1785029e046813081130d8c044400d8026003405382b516160ce40b484c5001a029c15a821b15fa0e645858339065e114402f80ab04620dcc12f86050c0617c430b80b5012223ec3538539086e0f6410b84790e5902ae0538b0b065e02aa05dc4db046d02d60d68824814f003402f84c501be029c05d805711ea244c48884df09260f8421b816906c20cfc16e80e30732007410780b5120102ee5b580df00be003405380ef02d1029e262831d014e041c08180a785822dac0af80a706c202ec11a40df801a017c1fd804706e613140fa80e502ae015c3de891312221efc1b0849302d20cfc2e482dd0ba2114c1d6838f045e045407a809f01bd08be465839d07f60adc46d8ae902661baa072c00d01c907d6006805f07f61314072815700ae23d448988cb1222240426f836109260e741f08437041d055e2628b6b02d2050e023833900b21b8433483b308a60eb2072c05f098a0c740728103020f23f4492833108ae0ec407f81f48207013c1b0860b11f60cc425440e586ee2dac0af8331009e017c1b08493014e009426e80e507be091c09c8b4681cb017c1b0804f004a02ee0488578814f07d4412400d801a01f622881f309e62bcc552400d80fa017c00680a7016707bc08e80b2814f017c006807d008e0dcc26280e50e06015c4888913086e124c0538111013601d43df84c50cde0c3c27a8bc5018602ec11e40a786c224041fd88db020e029a072c05f01ca00341998103028624941f0843717ca17ac18788e1025a04440a7414386662fb2081c05f01ca0ccc055c0ab046d003603e84c501ca0174006870300ae0a24081805d051207bc5f689111196036446d8115016713d4059400d81ca0174262870300ae0a240068103924a234c48980d702ad003602e837309262fb448888cb120218b41f0839d01ae0032072c4c50e06015c1a4882d105e209c1f08361046903660998488814f04cc37582c2801b0d842ac810d081a186430e859b0b86003405340a586c61092042c25f1465004e06c80130206021404780a4812b025432540a581b2004c0818085014a08bc072832d028608ce19c8a508287050c046888703d6241c426804503090396072832d028608cc11fc08d10fd08ce21b83730762097c1f085ff0c0616bc313812f085601442ba84ef0ace2ee20a1c08d10d903965bf832d01ca0cc40a140e5811a03920a1c36306e612d42498142814b02940a9ca41098a090419f85c905ba00ec0c6830b146102160a9805f045e06cc1198091036608cc23888fb07c210dc19b84c50dbe0ce447a82b908ae021437b8bb70db108ce416882507c210dc0cf84e1046620bc27786f8846713840cf837306c2077c2248b4102c700140b1422f898a0cfc528822d84820b7411885c9067e0ef40f0c0e300de147c1e1415382a61314120833f0b920b7411888e7098a1c7c11941038026040c046808f16d608dc0a284db065e0ce429c887e8207040c0e3c4ef046d040e081809116d6054c08188fd064603bc47a410396d6209441782130bf6209c077c33902890296046808f1105022608580888027004c06c810301de13141a48703014a06a609d818b89e60c3c210815b847a05462a880dc8277113c1d5862e814b1c0c05284c509ea04ec17e81c5011a0d8c44d88711132124c22484dd095e10dc319869b045903762ca82cb0b2d029638184f506c6131418786e50276108411e832f038a083406e8be700520292077c34902b6054427982fd01dd04ee1878421169903be09d808d01dd05460228151030b0dd419c86e1063212c4578415b8d2a051419c81508207056c1a48185011a13cc17e84f30d2a062c0188363098a0c3c210823d081e08340e280dd020621420c5c37d011a0cc41b1884b02f621da0c2c185065e1b920c2c75909ea08dc262830f084208f411f820d038a0614018836301ba023442889071131037612f827b0bfe04b42d780dc830b2f2c5f3837c82f7042c2e7415b811a0d240ad84f305fa04ec077c0ef112d056e3ac81518276023444b832b114d04ee04688748263225c5f388a6802704ec00984f305fa017c1a48289026205440d084f305fa1a5402f84c5061e108411e840f176e09ac0ad84370df21bdc232846d0dea1bec227852e82b70fbc28d81c682a31a54413882d07c210dc5f285eb104204b456883531549) (ReplayFast.packedGroup 6 0x193c19082cd05b6110c26d855710f607ac1a24061811a0d9405e8007115a1adc44e83310e0e102c2ff886b0b5e194c449825b02f622a202cc0b100c202f400383fe803f011419c83751012016400f809480c31c0c05e80b1000e20c403088d5017e248c1b08045124e052c0ad89148297015c0c24061817a02c4003883107e202f400380b11062012c41886b7122a052c015c3370056035c3e6841900f2181c038806103420374478414b8e06249a058c349000e02f45b585c9067e0b74120823102f2052c0d78529045a02c40d641af83c223520d6c0bd000e06b20a5c349017a001c17985c902f20d24221833f16d602f412081af0712136c0a5810b0b5506be05e8007122a249c47f892306220db41f0836109c62d120bcc0bd067e001c2c7817911aa1b940d6c08f135505e605e833f000e05e449486e505d905e62c780bd04822dac16e8231000e0d241a5817904c6082c0d68007017a163c12083650b92110c16e8399050e0cc40d741ad922a249c478890b03d218fa0bcc0bd04822dac16e82310b9214a419f80070ba214bc0bc81af066202f400381ac835f2dac05e8241011e01440d78bc90ca505e638f8915124e242c47f83b10662078c3b187210ebe11d40bc401195a60d4c09284130ac20cfc1c4801105ba0e842e48523100209640298279154506c64e186b91366075c4cc41af817a001c51b8707149106b60478a36832f02f4003808f011a22220a5c0bd000e052a0cac33909ce12641bc8b81062a09c415f41938a12151439b418f8b0a08620c1c56306f2139c24c85830a5e092c0ca8bea827b04f417e417f873a093c0314087810e075a0bcc1730db9050e2ac814282d313b411b41638d260044013c03b0aba009c1d4415f8662173a0adc4950919047608e8256827b004429a8339152614a4020807306f20eb4013838f027a0c9a0abc097066218ea09fc38f027d054602283750672202412a805906320e8c5ef82ba8297023c522413f8a4e0bec1d6413d89aa1eba09bc1ef05fd04ce1888510815302a402c40df808214d405786e1089e144c1d640d980ee017a064c71b0b920b7419f81730c6201ba062c377153d02b61b08a9a81530ce41d98012810b2a2c257402786721b84054831880272004334400d83e6191a003c027001a131406480270026020c01e8007009602141fd813700821bcc02a843d038a024402880ad07c210dc0628995134204cc15c40c581b2035c4e4880d139d02b650389a717b22752003c027001a001c06f84c5004e03240098083007a02141fd804100aa10f405680c50c8a06f2062c2a310e102b6436884d08d62172003c0270026020c01e80c9010a04dc262828f0436037c43b8855110a064c0ac839d00660944086821303b617942e1856d015a219c0038113027e065c06240df804e004c19f82ea801b020400640c9819215dc00640c9804e2bfc009409981320e1a042c05f00ee0032013c0df001a01dc02f803d004e04dc020843d01920fec2628055027a052c04880851469052e0488a46827b226c43488ab0aaa215a083c12116ed037e00686f3038a13dc07d8041087a11f403b805f07f600f40138137098a015406480df0122014426e815081bf0d845598107046a21fa064c4c5001a00f4020843d00e6009c09b8577061e13d4210823d01be09d40c78395019102164d4855513ad009e042800d098a00f40138035082e032c5eb807700be1c6c5978123026e172416e833f077a114c0b981790a1615cc03782a5028e0e2415884db086e0a345394085801a01dc02f871b165e00d420b8123007a1314013829506c2124c0e280fb026e172416e833f077a110c22981730732142c2e8852f0ae601bc1c4814709b612ac2c886330c7215d42fe86110c3e06bc5748084826f071c5b5813d028a08dc26d814b0672024409b415386c22bb42ac87008297003403b805f028a2dac0a5803d08fa13dc19c80fb0122041e10981070bf6222a083caed0ab218cc31c85fd0c3e041c1f1825f10c1041e1b0868f020e103209ec00d16d604f41bb8237029611f426d803d00ee017c1fd84c502a62abc2bb81c500a201540a8828d1469054e26d803d00ee017c033805107f6131402a86f3038a054450489a9075e28d20a8c49306c2156425686330c6e17f42e1825f1342018c4e7414b807a04e41f98113013e052a0a1c449005a06840e9413d801a01dc02f83fb16d600f409e84c50aee050c182413d801a0ddc0338204826f0a3444d413189261a1208ac04f0049040e29d830281d70c44139400b83ce002a072c363037503361b485c68047042c01140bb8682058a05ac36b0359029e27381fc801700bc005402386c60332006c013098a00340728023014e015c05a82b5011e2c2c1978b31011a2dfc1b9887f110a220c24b8363096902d604784c500ae00fc08a81030163015c19f82dd01c61744118852f0785029e01180a7011e2c2c19c8b6b011a02ea053c0ef058210445b5808f014e0cdc198887e814f08fc1b9808d110e220c42e836509ba03aa011c047098a008c02b80b108a20ad457e89090436023c11884c5011a21fc44280a7042e115c1d8831b0e5d029e053879d09b61662058c4c500ae086c05a80b08207023418240b5898a015c19f85c905ba1744229844d0e3e08c429781030262023c09b83310169)) (q (ReplayFast.packedGroup 6 0x2a9201bc007001a00dc4148695000e00343e084c509e60bf4486822b01ba2a94474835500d100de006800700fe1a5448c8037092e085c1b98457056a0344474835500d20c9402585e90bc616ec320808b0852134a025c355001a001c0254069801a001c2ff85e30097130422a8902806f0034003804b009e01fc414401182262dd4283400d802200dc006869500d10046008808d006e10440064011806e00440038b94811b00dc003808f011a227a047c08d06c6023c01b800d0022001c42988a30582218c1f18145065e0454122408f806e0272034c09f006f0d2401b8007011e04aa01bc011000e106404789a3067e172416e858f088628e41f0866b0b4e28bc118803700a601a45288a3c80d3001c05e8a3f06c600444d187fb007e1a3c319806908620b442d4400d8022001c0468853008a0274262800d029622540468007013a085c04f88a1023a227c1f083630f3e0dcc26283110ce60374439400d813e001c04687a10f3e0044429809d098a04ec279800c823b001c3d0879f0022214c14f832f048a023c4408bed00c2228a088c1f709e61a64566802a813b023404e40f1808a01d4317880904e20fd204ec111177e027a04ac4dd0b5501a61b1849303da2a72008c08d002100661f189ee8023006419f801080cb04b456a401194a2004200cc019000e047200cc019002200bc04f800709e61a5417e88a1112a1e840328311083e227c1bd838910e60cbc1a6402b89e6157a00cc011013e07dc2798b9b000e00443cf87a10032027c279801b113e0d8c17e88950622157c0fb869903121a54450849106b2126423b822101ea218a00dcb510e2500660088afd013e07dc279855f0d3206240da83d704d5004605e8011000e229419f8095023d0046003801111460cfc372801a802300640038011011e22043728bed048900461b284c5000e004419f809d0482023c0958a39145e0f8408a4011867e004200cc32f0dca00aa008c493007e028c00385c905ba00ec221852900220ef41d684030a460e44034801900ca13745ed4019835600fc09b80f109b61952008c2dd0b9214a42218223007e001c1c484db17b610c40088285060209a40518261026604942a4814f00320bbc16c828282672f6c0324095800e02540e08a7e812b00fc00380bd102e172401d844300d20e2426d85ab01f619bc00c408986ca076404a402b865e00ac04e8007003600bc003808f147204ac085816307c20224517412b96d628ea04ec007028a02741c18379071204ac003801b0cd60d942498133011e001c51789d1062211da099c36509b6001c3458557011e172422184a70c7a15043298569086104ae003811f811e28fa015c32f0dca00aa08ec0bd1149044600388a4810b00c404240e78c06189c216408583d61124042807a81630f9407540a5901e2a5c2f6409f811a00aa04ec08f1475025624a8b4281130d94188836d0c85021e088809e80ff19f40fc890c80b3024451e402b800e120a00dc08f1479001e015808d005601fc0cb808900b201fc0438045005602f4003833f05ba2dac07185a7073201bc00e801b01ce04740478a49141629140528050811301fc043802b0b1e065a02cc07f00b200ac05e8007056a023c444407f8112021c02c807f0d2a04ec05e818a81130cfc02c84f30711021e015808d010e00ac0588196810f016427982fd0d2a00ac05e800706922164456889d07620cc4355840b0bfe21ac29f8087011222a2043c117025501fe03e8058805702f40038087005600f41f88087017a001c015803d00b21f343e7813b00ba13cc34a800d801a062a015c0870096016405e800700562bfc020808108fa10f419b80911356282c028818713b100ae0438059017a001c46a86b7122a00ac493869500fd00ae043804b017a001c01583f0810f016405e8007010e00f404e4087812a0fec00380bd00b2021c05887a71062216443d804108fa02bc21e8893113a04cc43540b194a6016204ac007017a025401e88310b1e248a04ac0bd000e02545b588310bde22a204ac007017a016435b80b11152248c4e184f717ae03ec04a40b18bde02765298830810f020415a883080ff02f400383f080c304ec20883a70c9e047c0d3809c80b302f400380590082018401e8417087a17bc4e380cb13fa2a1404b807f115e04d4031407f817a018400380590bde2a14020843d13fa00f44e3824116d629dc2aa8a8680c3016402080bd000e00f420b843d0bde06c4058804b00b2018411b8145065e010421e8417017a001c06b809100fe13d44ec80510cae282a03fc0590082105c21e8061028a0cbc05885ef02ae024455581c500fe03ec2bb80bd000e2764043805082af035c02580bd000e27dc52f8657144215dc0488a448163018402c81450672010403f80fb0bde10f420b8b6b017a001c449886b115222741f1836106220db4388406180b2010421e803d000e02f40308439016227144dc89990baa270a058c05900822aac0e2807f01f610f420b80bd00c210e404a80bd000e02c453a828f049227ea058c361017a001c1b8815f05a5025605e8007150629c40ab89f680c301040a54059817a001c058805912520234457405980b202c40cb870300b20234058805900c20d9405e8007115a21641b880450296227418883310e0e17fc31a8095174222a204ac7a9007e) (ReplayFast.packedGroup 6 0x2bf4228822f03c2074c25d81830262029c00a847900b611bc14585e7159e188c3bd81ac80b7068c37d40158262046c03e81e309ce1264016845109762bf41bc824d0326075c15a81e1034602440de801506be04fc10a815d0882116437a838f08de0a2c081805b159e188c0e48676814f04c403e81e309ce126401684510976029c57e8379049a064c11281d7056a07840d1823503a608bc2ce8169035a08c40c783b10de21d443ab816f05561d120b4c3790afa1be410c851c8263046c03e81e309ce1264016845109760de40c181d3003210dc0d682b30afa086203ec02d00fa093415a822f0262078203ec07d005904c616381d682370fec05e8294818f0ed41dd84ff04da14ba05bc4eb0ec100b601680bd03c500b635b822f03a60cc401681ad076204c4262805f08ae2a2407f84370c0e07840388323034206bc15784ef050a04ec0c581d70366138437c402d82d2075c35b822f026200b432281e2805b00b45b581e0805b05a40eb8131033e046c04881bd00ba00b40d980c7035e077c0ca8019016e12841038670832b04c41b0803882370ddc0e986b7045e065400c805f03c60cc41738131046a0ddc1f381cf012206f40eb8203033e046c0d78449033a2d8c309837f093e0b7429281b30da9067633d8671067e06ca0cac23503a61adc1178131033a0e641ce82dd050a0784022862f062e06840b481d70366076c14d82030c8a19c40ca81e2853704c411a81d703b60fec0d7820b157a19720cec131046a05a40eb81db16d605140f081b3033a0a6c0e381ae85371294224820b0daa0c4c36941698d2a06bc35b822f026205a45b581e30646078214ac05f03c50a4e19c869683f719b437341c3892a07ec1f181c2800f001c1e6428d800e1342144c0070bbd0a1e00383d0850b001c458427b800e1f7a13cc007128909d6003884484e7001c4234271800e262a135c00712f909a6003896884cf001c41c4265800e258a131c00712710986003893484bf001c49b425d800e24aa12cc007125d095e003897e84ab001c4ba4253800e2502128c0071299093e003893e8497001c41a4249800e250a123c0070fa10916003893c847f001c4a44235800e22da117c007117108b600389308443001c3ec421f800e20f210bc00712ed084e0038978841f001c3ed4209800e253a102c007107507f6003879283f3001c3ca41f5800e25420f7c007106d07a6003895483cf001c49641e3800e230a0f0c0071039075e00388b483a7001c45d41bd800e1eb20ddc007129506de0038980836b001c49d41b1800e24ca0d7c007118106b600388be8357001c4c84197800e25aa0c3c007130d0616003898c82fb001c4b7417b800e25b20bcc007130505c6003897a82c7001c4b3415f800e210a0abc0071311052e003898e826f001c4b04135800e264a099c007106504c600388b28257001c4ae411f800e256a08ec00712a50456003895681bf001c4c240db800e20fa068c00712b102d600387d6813f001c3c8409d800e1f92048c0070f55023e00387e2811b001c3c7403989c600e2045c6530b5a17f42da85f104fa00bc08481ed06ca0cc424984cf06d6115c26e868f043a2a2418f82a7099a150c1c58445088e0b94234408986220da4044407f828a1314036800712c6259c26280db12c101660038964809f001c4204027800e009c420404b8396087c05a4027800e13143ee898105ba0cfc2e4802716d61c7c4bc830b1311006600388bc801b118c0b88404800f012c2f780bd00320034003805f1239012e00c8007009602f453e404b8032003402f40378926137412340198096016401b836d00fe013c197814509260d8400380410de60c6421e81c508860874319868f05ae006203fc037017a001c020847d087a01fa027c037009e0d84003854f17ce17fc10986350116156423e8430811713742498ae280ff27cc0eb8a5880b3012c01b8041017a0fec003803d087a105c02a8a6b13ca29341b981d6809700dc1fd80070096016403f8a6914fe00f409e407f80b2012c01b83fb000e00f405e80df14d501660258059009e0c4401b8041000e00f4040843d082e02f44df8a1d13e60d3c52c4059809e0c440258037000e29fc01e8379137a010423e8ad3087a032c4f8808b000e228c01b857700b1012e01b800700960c44027807f007a26f4020847d087a032c4f88097011a15dc0948a3c811b001c01b8041087a27c423e80cb007a26f4045c34f143501fe22b804f06220c7401b8aff008213141fd8007007a020421e84170636086c03f84e1042613bc398407f80a2268c501834f13a1012e262803707f6001c025804115fe00f4040843d082e037c4f28a15149a26d425c8a2e8097131401b83fb000e29a440a803d015d00de0068007006e02f448e837312360d840258829067e2dac0368919121a0f8411486410dca23dc10984570261012e003800d006e246c1b080bd123a012c48c83e101160ce403f408b801a001c1c1837500ff0b54486404b828a00340038037017a247448d8493065e0ce448684dd17ce091c10682130aea172c47b4037809605f4003800d006e0b82025c007001a01fc474803711ee012c1fd8645012224340b1882880ff0034003803711ee012c15a824d10520b1c486406985d20bd42c9404b801a001c48e4037801a001c01b891d06f2))) (q (q (ReplayFast.packedGroup 6 0x19c2fb813504a2020412a4017838e02f438180170132005c38180ad002e024c0338703014e0b0412c810b07e60ddc09c84330aea01d4062854d086a03e41b18085006e08240548136814f03bc049806706c61c0c1278747026d005e5b5827504e6124c5b5870304ce137c0f28067014e0b0409c8133021600bc54c82830a6616c42218205029a170c2dc807701aa0e545588016814f2dac381826700ce03bc12583e30086124c0f28363043e0c441b5868f0c1216b42f4807b0006196a046c3e302fd019e053808d00320a04000837700ce16da046c0a70e0602341408051016a07641b28b6b0822099c12c81090ca616d42d6827d0bfa02f40cb8085043a08ac1048443016204da05ac08d0e06071c134408d96d62e5c04981c7014e0a040e58b6b082209d41028133011a17dc139408d8ca616d42ee816703de09f41b281fd011a022c54d821f088602c619c8668814f08dc1bb80b1003213d40538058816300041c3827109d600d40c240a796d6100204dc5ef003102660498268810f021c01a8272810f000413a401586220da4186400b8016071c0af400b802a021c1a9800b009e045c5ee400b81b6002c1b1808706ea087c1bc8273013204cc085839d164902660438375043e0ec4003837904e60d4c1b3801515a204b40738a88810f002c0fc809f002a1064043835907be0fb41fa804f06c602642738aa10976071406d8557120e10dc54a8133065e0ce4078821f04620e641d884070ef21dd430e8479044d026600a808707da07e404f83f506b20264099804f0016036c48381c507710266139800b07da013c1b183df00ea106400f80db043e18345444087802a01d41af8499014e126c24e800b03f2027c20c80db010e04cc4838099009d021e0a8813b010e026c1dd8396814f002c0e581d504ce081407a8110802b0054027804b8aca13bc528838706a628a4189833a802b025c0058015040a092c1b780e48037036c4838132802b005401f804b04ce07e402784f30036069a025c04b012f02f4139404b87c200541b78267001607dc279836300860bf406d821f086e0c4413f85ff1511005635f804b15ae010435f80db0446000400a827308320d8c021809703de2bf402b8399164a087a04bc223000200541b180a504e5012e27781f906b21afc20c804b07f60fe41a980db04e61064270838506720e4c10f845b0be5012e04f804f0ae20b3a005c00103c1002602580090521001e1aa837906ea002c21b8097000e13cc1c48001003211541118217030e10c4188841f00520cfc06d4007800200641b183e106ea0de41b38217062209940c3845709c2001c5d6409786ce0de41ba800b086e025c1f080a70032037c1b18187042e099418884dd08ae001c3d940af812604da056c093032d02ae23f80da814f0de406f8035030d025e0c383e10dca025c00c8363067e037c10b82d501b5025e01a80de80170dd41bc837702e206ac13d80970dca002c0a5833f02be0c8c06e80d080170ddc04b830f09ea0de40d5809100320d8c1ba817106220d541a9836708aa0a3c24b81d501ca08fc05381f301a204bc2da85ad0b6217742f4859b0b8615ac34e83fd041a0a5c11e80f70336002c12f40a786f20c3c27a80ab0f6e103c2c1851c812f0ddc0b1837706f206ac048801906ea05c4049815f02f20cc422b80ff067e172416e803b078e0f140c685290d4a0f043b84091800200d40a540838126058a040c299038501f609285690042186c18483eb01fa04942c580d280ef110c2e4828c80e7095c25f811c80b702f412d825480ab1adc12b4041804e22a2000c0bd000201040418254808300040208aff032d010600080810256010425c83d504a1010600080bd006700f40da400195fe0002016c07300310006379820103fe00f4016820900a20964000826717ae048c02c824f053207ec59d400183fe00b4104803d04b200cc0ac8201051201440e2807704ca017c1ce80d7021a06840b08000805b01dc02f81ff040201041ea802c8083294c01e81ff040213bc1c383750082015421e84c5101e016c2f281290c02025c1438132805b07d401685f90489015602a81f480b7191412440558c8a05ea01ac3d5006a036402a805b092601f423e836100a2081427a870305fa0a3c0be80b102f501f606c855906c2124c37981c500fa1374256407d81b20d1c319405b86c2092c1278577020e09140a1825280ab03641fd8035098a01541258247007a11f41298aed0c6617f411580af0491015602a809701b200d402d847d0252081202dc0d9020200f41f1836107f6131416a847d00b6054c1cc839d00821b8410b405b816a02bc0bd4055807a03641f1836107f600d4262813305aa0154116403580ee00d402f803d0e3607c425283fb077900d619f807f098a086c19f8aad08861c6c0e2805b01b202b4319861107f600d40b984c504de06340b6819900de113406484df00fa2a4c2948b2f094a01cc28583ad0806051c251851317ae2a3c0a08367054a0be42ba846680fb0484597405b806a129401e843904ed00b601e81e68033016c0d780bd03c600b411781d3003207340eb401989ea08dc0e9802d045e02f40f1811b0032016c0d78361035a0f8454482290bfd00b605e802d0672051402b405b805a01f40f184e9002b075c03e81e30932139c016824d056a) (ReplayFast.packedGroup 6 0x1fc0cb40298a822e32013c0270309009600c805d003f0084025801e8043007c0018093007e003c02c80210426003c0088003036e002c06e8115101a035c0d482608043007c0018093001e0a4c02c401f8d6e000c0498011001e002c00f815704e201640db821306b6196401b401f8006024c014800b003e09ac09b849309ba13d418784bd064205ec11681ed02120a9c2ab80a0803f000c0058011012600fc00f826901be008426d832104c6035c40680dd023d0086008800b0006176c06f814b0aea13d418785950dfe031c5db85f2803f0c440018029009a002c1158607048618142f8833506d6024c249836509ba009429883df003e099455a80210102096200fc4f50016000c11586050be2133c1068365066a013401283df09260dac26e8531006e0c8c18880290c0e090c0388011156a007c0bc803904be022c15782390065007e213841d0846033a007c02b001e000c00f80190016013c017801101a200a426c828f04f602cc12f810b0052015c0b8822b098e17fa017c02b005e010a027c01f0032003c0f5800b09260d8c00184dd089205da021c01102c500e600880d080670044147402b803e0064001809300160f840078493003e00641b180030056099407586b7026d00ae1b1803f005600e40f481eb09ba11240d08033095d00e626e802b09260f841b180eb0eb20d8c08e81eb08920684039803381762e9c319402b88320372007c03309de003c001800b003e006401c82fd07c20d8c16f80ae801f00cc00784f3022200ac2b38068801f00e41f084190066007c00c8363000600a4005849701260b7c021810f083e0754007807b0b6a17a40df820d009e04dc2778bc3061e07cc332404f846600ca021c36307c20b7c0498051052605ea020c52b0c3100e6019801f0032000c008827b0126058c06e80030016007c00c8039008200440498163045617fc2d784f301a204bc14781f7060e03b2020c01102e100e600f801900060a4c00880828067000c00f800b0066047c01c8011029500e61f0841900320d8c02b82df04d500ce01782690016000c008814b07c2037c21b80330eb209aa019c80d05720354032402f803e002400c401f89ee00040058035022606ec01e82630022024409080cb003e029c134401f806a00042bb85d3023d002e001800b0032007c0c28187005e00cc01c812104a900e607d8001026a0d842ac808d02260942019c00b09ee0062017c00b0066006200fc00b0135006e09380188017002c0c28009032e000c00d80110356061c552837504ae01e4303807109e60274047806106f606d40b2812a8037002c0c28009032e006c05f81b4803700440d58003030e00240058185032e015403c85ff0b5e04d4051865304aa0c1c1ae8125029e030c074805b0579002e0c38009032e000c1b1800b026a00440d5875902b6095a005c1870012065c001800b04aa043c2798363005200440d582fd07c210dc12b831106d201e42fa85fe801700240cb81f709e60d8c0c38003002200ac183869903560bf40c483e1086e095c07582b906220da403c8491025a17fc548827f16e60522004c0930007002c13a807704ce138c0058003009e006c102827500c6006403b826703ca00440af8009012d000e00d8205001609d424a806300320d9403b8267013e07e4001801f026600bc32985b504fa138c01c8b5d03dd007e00d801102be000c08c824b07ca007a00dc0030d46013c008815f07c2002c13a8495003604cc00fc07704ce00440af80630032002c13a8003101218bc10f8443003d006e0318019001609d403b826703ca0d94008815f153216b416b821f00c60064005827500ee099c0f2801102be000c404801a803f138c04440098ab2124c1b18533095a007c319400380ce000c1b28074800702f400580030012125c4574009800602f42498272800702f4139804100060cbc033808509c20022001c01102be02f413980750086019c04281e50022010418e800304620e9c18880db02660ec40aa824b022e1b1c12d8109040901d600582748087010419880da80831adc10f401f86c200145d3400380c6006405e80410022002c1b180970006010c03a808702be036c1f0801f043e2a242ff822904e9021e04380408007025c05e804106c602141cc80110016000c45588a315d2186431085fd0a8217b443c80571512226a001c08503ca02f402083630732000c03d85b30c3e02a457480da815300440af4003812e02f402083630022000c002815f092602141f0836f0c1217a4264408780c600640858132810b01dc13340818116014203bc00b04ea02f403b8759043d01de03b84f500c600641b2801102be09cc04081ef051a07ac2578633071217f4347832f08360c7a040c011013e037203bc4f5017a09cc26e8759043e115c3c0871f037210fc3bf86f900ee120402382c503021e0a004c21108ae0022033c01900c702f4043401783a20472008c06716d6005c00c8001046e004423e84f70de6136c07d81c500c609d412580810409018e00b801909ee03ec23e8011007a0004381806700c609a412c824f00a209941b085590119018e00b8019028a0ce4008803d0002019c0d18063006a0212031c263037609ac06f80630ca20aba053c001006a098c0dd85f90195021600b80190de6071427b80fb046e136c23e80110002)) (q (ReplayFast.packedGroup 5 0x1b8400a4013801a000c005800f06c6024c0088163000201140098319067200560ad813680270c4c5bc400d85ba0cfc0058001008a000400880e30aba01bc00e823101720f0a005c3630002037c132801103ca05e41f080ab0aba0cfc2e4821708860c441b48b4116f2061a003c2dd01550006008800b000202f4009400589c60cc405b4001817a002c007806d00760c6c00081ab001e097c012806d02e2001c002814b0122006412f85c908860252002c09100320d8c01285c908860cfc58580d100460a3c0488019014a07440b181f704750006007806d000e0b74118803b067e002c0148001045a0ec418d85c4800300a40028007001e0b7400585c90a520eb41c8806d046213f401d833f001a00b400c81910002284c135400d801e00942e4806d05ba08c41cc803b067e0d8c483800d002a09ac5858016802b2ba430c860f06de10dc1f083b1002a10ac265877680530014003800f067e06d409a800116160064178812a800b0f8400782dd000e01b41cc8361000a06d412b831106d200945638ae8804b03ec0858b2f003100161b08007086e0f8400782dd0016172429483ad07220e3c03680350032001407d810b020a08b412e822901e6189409680cc800b00d400c849306de0d8400782dd000e0e64574830d0c4200140144013804e00ac012400782f2001c10b8007002600bc01886c500160994049813d003100c6001866b042d00be0078241042d004e00581b6800f02f400983990622002c0db81870362003c1f0833f005e037c000801906c6042c0188409000e1ad2018c00100320d8c020402f87c20d8401a801902162e9c30c8409000e0e0a015c0d90309004e00582dd017a003c0db400b801613ac508800b801601541fd805f003e002c01586b7023a19fc1fd805f041e088410b802f0b02011c00882dd0b920cfc56981a5074208c40ba816b02e60e2400983570786030403e855b05a20ab40bd402f808e007c16e833f0ba201bc03583a10afe004c07080530916156c168857a80571adc005802f026e067c1fd805f026e0774018801f0b92110c17b400b806e002c22b831d005e00441fd805f0056097c12c81b10762024c19880ff000500ae1fd805f08ae0c7401584e10126000c16e85c904621c7c01c83310b8a1d941e383c50d4a15fc3b840398b92110c1c4804b07f6017c06f807d09262f6c0be402b8056007a01bc00b07f60cfc00f805e80170c740178011001606d40d582dd030e08c4198800b067e061c1d885ef00320da4569803b0b92065c025850f026a072c12a87210ca6082c0b985ad00d617f4024402f869217bc0174033800200be00f80188057) (q (ReplayFast.packedGroup 3 0x142c7801f00020014003858f000600345df8098800f0014000858f0006003400383650012002c1888011001e01e41b485ff156a0f7c59f400f977e058a005c009000a00044058bbf026d00260068001000a163c0044005800e002c00881570026084c1d8800f00060b7411880270382016419f800504e1004e007866b0005003e05e805d004200360068000800f002c00081b70036002c0db80df06ca00041d380070b1e000c4058217009a0a7c1978011135e2efc0bc82791752061a005c0010016003601e80188017002c1a480bd001d002e005800d0005002e04c800b001a000c1b180930022058c00080450026) (ReplayFast.packedGroup 0 0x2f40008663000500062778000800700cc000c001001a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok18086 : (runProg 6 (evenMask 217) (s18086,get4 s18086 0) p18086).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H3_R1_H2_R1_H2_R1_H2_R1_H4_R1.H2 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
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
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z699 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z738 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z754 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z760 := (m.upC 14 1 [15, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z833 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z909 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z913 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z916 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z935 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z964 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z973 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z977 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1066 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1097 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1100 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1103 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1104 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1106 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1109 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1110 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1112 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1113 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1115 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1258 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1269 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1270 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1295 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.pinC 26 0 (by decide))
  have Z1361 := (m.pinC 26 1 (by decide))
  have Z1377 := (m.lowC 26 0 [27, 24, 30, 18, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [27, 24] (by decide))
  have Z1379 := (m.upC 26 1 [27, 30] (by decide))
  have Z1380 := (m.upC 26 1 [27, 18] (by decide))
  have Z1381 := (m.upC 26 1 [27, 10] (by decide))
  have Z1383 := (m.upC 26 1 [24, 30] (by decide))
  have Z1384 := (m.upC 26 1 [24, 18] (by decide))
  have Z1385 := (m.upC 26 1 [24, 10] (by decide))
  have Z1387 := (m.upC 26 1 [30, 18] (by decide))
  have Z1388 := (m.upC 26 1 [30, 10] (by decide))
  have Z1389 := (m.upC 26 1 [30, 58] (by decide))
  have Z1390 := (m.upC 26 1 [18, 10] (by decide))
  have Z1392 := (m.upC 26 1 [10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [27, 24, 30, 18, 10, 58] (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1457 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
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
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1874 := (m.upC 36 0 [37, 32] (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1876 := (m.upC 36 0 [37, 52] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1882 := (m.upC 36 0 [32, 44] (by decide))
  have Z1883 := (m.upC 36 0 [32, 52] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1897 := (m.upC 36 1 [38, 4] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1902 := (m.upC 36 1 [44, 4] (by decide))
  have Z1903 := (m.upC 36 1 [52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2121 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2130 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2133 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2162 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2244 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2245 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2248 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2350 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2403 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2436 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2552 := (m.upC 49 0 [51, 53, 57] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2584 := (m.upC 49 1 [53, 57, 33] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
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
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z4062 := (m.poolC true [11, 21] [4] 1 0 (by decide))
  have Z4074 := (m.poolC true [11, 28] [4] 1 0 (by decide))
  have Z4098 := (m.poolC true [11, 49] [4] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [4] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 28] [4] 1 0 (by decide))
  have Z4166 := (m.poolC true [13, 49] [4] 1 0 (by decide))
  have Z4206 := (m.poolC true [14, 28] [4] 1 0 (by decide))
  have Z4230 := (m.poolC true [14, 49] [4] 1 0 (by decide))
  have Z4254 := (m.poolC true [19, 21] [4] 1 0 (by decide))
  have Z4290 := (m.poolC true [19, 49] [4] 1 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [4] 1 0 (by decide))
  have Z4322 := (m.poolC true [21, 28] [4] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [4] 1 0 (by decide))
  have Z4330 := (m.poolC true [21, 35] [4] 1 0 (by decide))
  have Z4346 := (m.poolC true [21, 49] [4] 1 0 (by decide))
  have Z4354 := (m.poolC true [21, 55] [4] 1 0 (by decide))
  have Z4362 := (m.poolC true [21, 61] [4] 1 0 (by decide))
  have Z4366 := (m.poolC true [21, 62] [4] 1 0 (by decide))
  have Z4398 := (m.poolC true [22, 49] [4] 1 0 (by decide))
  have Z4414 := (m.poolC true [22, 61] [4] 1 0 (by decide))
  have Z4415 := (m.poolC true [22, 61] [32] 0 0 (by decide))
  have Z4446 := (m.poolC true [25, 49] [4] 1 0 (by decide))
  have Z4486 := (m.poolC true [28, 47] [4] 1 0 (by decide))
  have Z4502 := (m.poolC true [28, 59] [4] 1 0 (by decide))
  have Z4506 := (m.poolC true [28, 61] [4] 1 0 (by decide))
  have Z4530 := (m.poolC true [31, 49] [4] 1 0 (by decide))
  have Z4598 := (m.poolC true [41, 49] [4] 1 0 (by decide))
  have Z4626 := (m.poolC true [42, 49] [4] 1 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [4] 1 0 (by decide))
  have Z4659 := (m.poolC true [47, 55] [32] 0 0 (by decide))
  have Z4682 := (m.poolC true [49, 59] [4] 1 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 50] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 42, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 50] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 50] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 50] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 28, 50] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 50] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 50] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 42, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 42, 50] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 50, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 50, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 50, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [24] 1 0 (by decide))
  have Z5957 := (m.poolC false [3, 6] [24] 0 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [24] 1 0 (by decide))
  have Z5959 := (m.poolC false [3, 6] [58] 0 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [58] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 12] [24] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 12] [58] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 23] [24] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [58] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 43] [24] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 43] [58] 0 1 (by decide))
  have Z6017 := (m.poolC false [3, 53] [24] 0 0 (by decide))
  have Z6019 := (m.poolC false [3, 53] [58] 0 0 (by decide))
  have Z6022 := (m.poolC false [3, 54] [24] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 54] [58] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [24] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [58] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 12] [24] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 12] [58] 0 1 (by decide))
  have Z6053 := (m.poolC false [5, 23] [24] 0 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [24] 1 0 (by decide))
  have Z6055 := (m.poolC false [5, 23] [58] 0 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [58] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 29] [24] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [24] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [58] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 43] [24] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 43] [58] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 45] [24] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 45] [58] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 46] [24] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 53] [24] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 54] [24] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 54] [58] 0 1 (by decide))
  have Z6106 := (m.poolC false [6, 12] [24] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [24] 1 0 (by decide))
  have Z6122 := (m.poolC false [6, 23] [24] 1 0 (by decide))
  have Z6126 := (m.poolC false [6, 29] [24] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [24] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [58] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 45] [24] 1 0 (by decide))
  have Z6150 := (m.poolC false [6, 46] [24] 1 0 (by decide))
  have Z6158 := (m.poolC false [6, 53] [24] 1 0 (by decide))
  have Z6162 := (m.poolC false [6, 54] [24] 1 0 (by decide))
  have Z6164 := (m.poolC false [6, 54] [58] 0 1 (by decide))
  have Z6186 := (m.poolC false [9, 23] [24] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [24] 1 0 (by decide))
  have Z6258 := (m.poolC false [12, 34] [24] 1 0 (by decide))
  have Z6268 := (m.poolC false [12, 43] [58] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 23] [24] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 53] [24] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 29] [24] 1 0 (by decide))
  have Z6452 := (m.poolC false [23, 29] [58] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 34] [24] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 43] [24] 1 0 (by decide))
  have Z6468 := (m.poolC false [23, 43] [58] 0 1 (by decide))
  have Z6469 := (m.poolC false [23, 45] [24] 0 0 (by decide))
  have Z6470 := (m.poolC false [23, 45] [24] 1 0 (by decide))
  have Z6471 := (m.poolC false [23, 45] [58] 0 0 (by decide))
  have Z6482 := (m.poolC false [23, 53] [24] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 54] [24] 1 0 (by decide))
  have Z6498 := (m.poolC false [29, 34] [24] 1 0 (by decide))
  have Z6514 := (m.poolC false [29, 46] [24] 1 0 (by decide))
  have Z6516 := (m.poolC false [29, 46] [58] 0 1 (by decide))
  have Z6522 := (m.poolC false [29, 53] [24] 1 0 (by decide))
  have Z6524 := (m.poolC false [29, 53] [58] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 45] [24] 1 0 (by decide))
  have Z6590 := (m.poolC false [34, 53] [24] 1 0 (by decide))
  have Z6642 := (m.poolC false [43, 53] [24] 1 0 (by decide))
  have Z6648 := (m.poolC false [43, 54] [58] 0 1 (by decide))
  have Z6702 := (m.poolC false [53, 54] [24] 1 0 (by decide))
  have Z6704 := (m.poolC false [53, 54] [58] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 12] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 43] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 45] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 46] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 29] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 45] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 53] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 46] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 45] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 45, 54] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 46, 53] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 43] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 53] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 45, 54] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 46, 53] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [6, 9, 43] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 53] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [6, 9, 54] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 12, 29] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 12, 43] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 12, 46] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 12, 53] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 12, 54] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 45] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 46] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 29, 34] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 29, 43] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 46] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 45] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 43, 46] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 43, 53] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 43, 54] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 45, 53] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 45, 54] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 46, 53] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 46, 54] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 29, 46] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 29, 54] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 45, 54] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 46, 54] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 53, 54] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [12, 17, 43] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 53] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 23, 54] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 29, 34] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [12, 29, 43] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [12, 29, 46] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 29, 53] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [12, 29, 54] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [12, 34, 43] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 34, 45] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 34, 53] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 43, 45] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [12, 43, 53] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [12, 43, 54] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 45, 53] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 45, 54] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 46, 53] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 46, 54] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [12, 53, 54] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 29, 46] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 45, 54] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 29, 54] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 45, 54] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 46, 53] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 46, 54] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 46] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 54] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 43, 53] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 43, 54] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [29, 45, 54] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 46, 53] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [29, 46, 54] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 53, 54] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 45, 54] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 46, 53] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 45, 46] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [43, 45, 53] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [43, 45, 54] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [43, 53, 54] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [45, 46, 53] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [45, 46, 54] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [45, 53, 54] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [46, 53, 54] [] 0 0 (by decide))
  intro h8 h21 h52 h71 h80 h85 h98 h102 h104 h108 h128
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u21 := posOk (f:=f) (i:=21) ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mpr h21)
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u71 := negOk (f:=f) (i:=71) (fun eq => h71 ((cell (p:=z) (x:=6) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := posOk (f:=f) (i:=98) ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mpr h98)
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u72 := (R u8 Z353 8)
  have u16 := (R u80 Z777 80)
  have u27 := Z1360
  have u91 := Z1361
  have u37 := Z1871
  have u101 := Z1872
  have u40 := (R u104 Z2011 104)
  have u112 := (R u128 (R u104 (R u80 Z2481 80) 104) 128)
  have u116 := (R u52 Z2647 52)
  have u57 := Z2912
  have u121 := Z2913
  have u64 := (R u128 Z3264 128)
  have u5 := (R u37 (R u21 (R u1 Z213 1) 21) 37)
  have u97 := (R u101 (R u98 (R u65 Z1692 65) 98) 101)
  have good : Claims4 f s18086 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z6471,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z1141,Z7503,Z1141,Z1141⟩,Z2342,Z3645⟩,⟨⟨(R (R Z296 u72 72) u102 102),(R Z6822 u108 108),(R (R Z296 u72 72) u102 102),(R (R Z296 u72 72) u102 102)⟩,⟨(R u27 Z1395 27),Z7834,(R u27 Z1395 27),(R u27 Z1395 27)⟩,(R u52 Z2662 52),Z4362⟩,⟨⟨Z678,Z6983,Z678,Z678⟩,(R u80 Z1640 80),(R u121 Z2934 121),Z5404⟩,⟨⟨Z933,(R (R Z7152 u71 71) u108 108),Z933,Z933⟩,(R (R u104 (R Z2058 u102 102) 104) u112 112),Z3263,(R Z5843 u112 112)⟩⟩,⟨⟨⟨(R u65 Z28 65),Z6715,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R (R Z1200 u71 71) u85 85),Z7555,(R (R Z1200 u71 71) u85 85),(R (R Z1200 u71 71) u85 85)⟩,Z2392,Z3749⟩,⟨⟨Z455,(R Z6864 u108 108),Z455,Z455⟩,(R Z1495 u85 85),(R u101 Z2740 101),Z5013⟩,⟨⟨(R u80 Z711 80),Z7024,(R u80 Z711 80),(R u80 Z711 80)⟩,Z1787,(R u121 Z2975 121),Z5465⟩,⟨⟨(R u52 Z1005 52),Z7229,(R u52 Z1005 52),(R u52 Z1005 52)⟩,(R u98 Z2148 98),Z3327,(R Z6004 u108 108)⟩⟩,⟨⟨⟨(R u98 (R u65 Z68 65) 98),(R Z6742 u71 71),(R u98 (R u65 Z68 65) 98),(R u98 (R u65 Z68 65) 98)⟩,⟨(R u57 (R u27 Z1258 27) 57),Z7673,(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,(R Z2537 u97 97),Z3820⟩,⟨⟨(R u91 Z541 91),(R Z6898 u71 71),(R u91 Z541 91),(R u91 Z541 91)⟩,Z1512,(R Z2804 u102 102),Z5116⟩,⟨⟨(R u80 Z804 80),(R Z7057 u71 71),(R u80 Z804 80),(R u80 Z804 80)⟩,(R u37 Z1874 37),(R (R Z3102 u108 108) u116 116),Z5604⟩,⟨⟨(R u21 (R Z1066 u5 5) 21),Z7280,(R u21 (R Z1066 u5 5) 21),(R u21 (R Z1066 u5 5) 21)⟩,Z2226,Z3413,(R Z6074 u108 108)⟩⟩,⟨⟨⟨Z165,Z6770,Z165,Z165⟩,⟨Z1357,Z7724,Z1357,Z1357⟩,(R Z2645 u116 116),Z4062⟩,⟨⟨(R u80 Z596 80),Z6929,(R u80 Z596 80),(R u80 Z596 80)⟩,Z1552,(R u52 Z2866 52),Z5377⟩,⟨⟨Z904,(R Z7109 u71 71),Z904,Z904⟩,(R u37 Z1913 37),Z3194,Z5764⟩,⟨⟨Z1109,Z7350,Z1109,Z1109⟩,(R u37 Z2278 37),Z3517,(R Z6158 u71 71)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z6514,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨(R Z1145 u85 85),Z7509,(R Z1145 u85 85),(R Z1145 u85 85)⟩,Z2351,Z3661⟩,⟨⟨(R u8 Z310 8),Z6827,(R u8 Z310 8),(R u8 Z310 8)⟩,(R u91 Z1422 91),(R u52 Z2667 52),Z4415⟩,⟨⟨Z688,Z6989,Z688,Z688⟩,(R u128 (R u80 Z1648 80) 128),(R u121 Z2939 121),Z5412⟩,⟨⟨(R u91 Z967 91),(R Z7158 u71 71),(R u91 Z967 91),(R u91 Z967 91)⟩,(R (R u104 (R (R Z2063 u72 72) u102 102) 104) u112 112),(R u128 Z3305 128),Z5857⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z6724 u108 108),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u8 Z1209 8),Z7638,(R u8 Z1209 8),(R u8 Z1209 8)⟩,Z2401,Z3756⟩,⟨⟨Z482,Z6872,Z482,Z482⟩,Z1500,Z2775,(R Z5029 u112 112)⟩,⟨⟨Z717,Z7034,Z717,Z717⟩,(R Z1813 u97 97),(R u121 Z2980 121),Z5537⟩,⟨⟨Z1026,Z7235,Z1026,Z1026⟩,Z2162,Z3357,Z6024⟩⟩,⟨⟨⟨Z88,Z6748,Z88,Z88⟩,⟨(R u121 (R u91 Z1293 91) 121),Z7680,(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,(R u52 Z2554 52),Z3825⟩,⟨⟨(R u91 Z550 91),Z6906,(R u91 Z550 91),(R u91 Z550 91)⟩,Z1517,Z2815,Z5272⟩,⟨⟨(R u80 (R Z824 u72 72) 80),(R Z7063 u71 71),(R u80 (R Z824 u72 72) 80),(R u80 (R Z824 u72 72) 80)⟩,(R u37 Z1880 37),(R u121 Z3137 121),Z5648⟩,⟨⟨(R u21 Z1097 21),Z7308,(R u21 Z1097 21),(R u21 Z1097 21)⟩,Z2231,Z3437,Z6082⟩⟩,⟨⟨⟨(R Z189 u72 72),Z6776,(R Z189 u72 72),(R Z189 u72 72)⟩,⟨(R u91 Z1379 91),(R Z7779 u108 108),(R u91 Z1379 91),(R u91 Z1379 91)⟩,(R u52 Z2650 52),Z4142⟩,⟨⟨(R Z615 u108 108),(R Z6952 u108 108),(R Z615 u108 108),(R Z615 u108 108)⟩,(R u91 Z1584 91),Z2889,(R Z5383 u112 112)⟩,⟨⟨Z910,(R Z7115 u71 71),Z910,Z910⟩,(R u37 Z1969 37),(R u128 Z3200 128),Z5774⟩,⟨⟨Z1113,Z7367,Z1113,Z1113⟩,(R u101 Z2307 101),Z3524,Z6246⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z6578,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨(R u21 Z1152 21),Z7517,(R u21 Z1152 21),(R u21 Z1152 21)⟩,(R (R Z2377 u102 102) u112 112),Z3668⟩,⟨⟨(R u8 Z359 8),Z6836,(R u8 Z359 8),(R u8 Z359 8)⟩,(R u91 Z1428 91),Z2700,Z4506⟩,⟨⟨(R u80 Z698 80),Z7004,(R u80 Z698 80),(R u80 Z698 80)⟩,(R u37 (R u1 Z1672 1) 37),(R u121 Z2943 121),Z5431⟩,⟨⟨(R u91 Z977 91),(R Z7165 u71 71),(R u91 Z977 91),(R u91 Z977 91)⟩,(R u121 Z2100 121),(R u128 (R Z3313 u112 112) 128),(R Z5958 u71 71)⟩⟩,⟨⟨⟨(R u1 Z41 1),Z6729,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1232,Z7654,Z1232,Z1232⟩,(R Z2431 u112 112),Z3799⟩,⟨⟨Z498,(R Z6884 u71 71),Z498,Z498⟩,Z1504,Z2779,(R Z5081 u112 112)⟩,⟨⟨Z738,(R Z7044 u71 71),Z738,Z738⟩,(R u52 Z1826 52),(R u57 (R u27 Z3012 27) 57),Z5577⟩,⟨⟨(R Z1037 u116 116),Z7245,(R Z1037 u116 116),(R Z1037 u116 116)⟩,Z2175,Z3375,Z6040⟩⟩,⟨⟨⟨(R u65 Z116 65),Z6755,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1324,Z7700,Z1324,Z1324⟩,(R u98 Z2586 98),Z3860⟩,⟨⟨(R u91 Z558 91),Z6912,(R u91 Z558 91),(R u91 Z558 91)⟩,Z1531,Z2830,(R Z5294 u112 112)⟩,⟨⟨(R (R u80 (R Z828 u72 72) 80) u112 112),(R Z7084 u71 71),(R (R u80 (R Z828 u72 72) 80) u112 112),(R (R u80 (R Z828 u72 72) 80) u112 112)⟩,(R u37 (R Z1888 u5 5) 37),(R u121 Z3149 121),Z5683⟩,⟨⟨(R u21 Z1101 21),(R Z7336 u108 108),(R u21 Z1101 21),(R u21 Z1101 21)⟩,Z2240,Z3446,(R Z6106 u71 71)⟩⟩,⟨⟨⟨(R Z193 u72 72),Z6797,(R Z193 u72 72),(R Z193 u72 72)⟩,⟨(R u91 Z1384 91),Z7785,(R u91 Z1384 91),(R u91 Z1384 91)⟩,(R u52 Z2654 52),Z4254⟩,⟨⟨Z665,Z6957,Z665,Z665⟩,(R u91 Z1592 91),(R u128 Z2900 128),Z5393⟩,⟨⟨Z921,(R Z7123 u71 71),Z921,Z921⟩,(R u37 Z1973 37),Z3204,Z5780⟩,⟨⟨Z1133,(R Z7380 u108 108),Z1133,Z1133⟩,(R u101 Z2316 101),Z3574,Z6390⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z6702,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R (R Z1195 u71 71) u85 85),Z7537,(R (R Z1195 u71 71) u85 85),(R (R Z1195 u71 71) u85 85)⟩,Z2382,Z3742⟩,⟨⟨(R u65 Z434 65),Z6851,(R u65 Z434 65),(R u65 Z434 65)⟩,(R u21 Z1455 21),(R u101 Z2729 101),(R Z4650 u112 112)⟩,⟨⟨Z704,(R Z7017 u108 108),Z704,Z704⟩,(R (R u98 (R Z1761 u97 97) 98) u102 102),(R u57 Z2947 57),Z5441⟩,⟨⟨Z985,Z7186,Z985,Z985⟩,Z2117,Z3321,Z5968⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z6736 u71 71),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R Z1248 u72 72),(R Z7667 u108 108),(R Z1248 u72 72),(R Z1248 u72 72)⟩,(R (R (R Z2461 u16 16) u40 40) u64 64),Z3814⟩,⟨⟨Z509,(R Z6892 u71 71),Z509,Z509⟩,Z1508,Z2792,Z5091⟩,⟨⟨(R u80 Z754 80),(R Z7050 u71 71),(R u80 Z754 80),(R u80 Z754 80)⟩,(R u104 (R u98 Z1845 98) 104),(R u121 (R u91 Z3040 91) 121),(R Z5591 u112 112)⟩,⟨⟨(R Z1041 u116 116),Z7263,(R Z1041 u116 116),(R Z1041 u116 116)⟩,(R Z2220 u108 108),Z3384,Z6056⟩⟩,⟨⟨⟨(R u65 Z130 65),Z6762,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1350,(R Z7716 u108 108),Z1350,Z1350⟩,Z2633,Z3868⟩,⟨⟨Z581,Z6920,Z581,Z581⟩,Z1547,Z2856,(R Z5333 u112 112)⟩,⟨⟨(R u21 (R u1 Z836 1) 21),(R Z7090 u71 71),(R u21 (R u1 Z836 1) 21),(R u21 (R u1 Z836 1) 21)⟩,(R u101 Z1901 101),Z3178,(R Z5736 u112 112)⟩,⟨⟨(R u21 Z1105 21),Z7341,(R u21 Z1105 21),(R u21 Z1105 21)⟩,Z2244,Z3491,(R Z6134 u71 71)⟩⟩,⟨⟨⟨(R u8 Z261 8),Z6803,(R u8 Z261 8),(R u8 Z261 8)⟩,⟨(R u91 Z1389 91),(R Z7818 u108 108),(R u91 Z1389 91),(R u91 Z1389 91)⟩,(R u52 Z2658 52),Z4326⟩,⟨⟨Z670,Z6976,Z670,Z670⟩,Z1603,(R u121 Z2930 121),(R Z5399 u112 112)⟩,⟨⟨Z927,(R Z7139 u71 71),Z927,Z927⟩,(R u104 (R u101 Z1987 101) 104),(R u128 Z3240 128),(R Z5819 u112 112)⟩,⟨⟨Z1137,Z7389,Z1137,Z1137⟩,Z2325,Z3614,(R Z6466 u108 108)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z6482,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R Z1142 u85 85),(R Z7505 u108 108),(R Z1142 u85 85),(R Z1142 u85 85)⟩,Z2345,Z3647⟩,⟨⟨(R (R Z297 u72 72) u102 102),Z6823,(R (R Z297 u72 72) u102 102),(R (R Z297 u72 72) u102 102)⟩,⟨(R u27 Z1400 27),Z7835,(R u27 Z1400 27),(R u27 Z1400 27)⟩,(R u52 Z2664 52),Z4366⟩,⟨⟨Z679,(R Z6985 u108 108),Z679,Z679⟩,(R u128 (R u80 Z1642 80) 128),(R u121 Z2936 121),Z5405⟩,⟨⟨Z934,(R (R Z7153 u71 71) u108 108),Z934,Z934⟩,(R (R u104 (R (R Z2059 u72 72) u102 102) 104) u112 112),(R u128 Z3291 128),(R Z5847 u112 112)⟩⟩,⟨⟨⟨(R u65 Z29 65),Z6717,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1201,Z7634,Z1201,Z1201⟩,Z2394,Z3750⟩,⟨⟨Z459,(R Z6866 u108 108),Z459,Z459⟩,Z1496,(R Z2748 u85 85),(R Z5014 u112 112)⟩,⟨⟨(R u80 Z712 80),Z7025,(R u80 Z712 80),(R u80 Z712 80)⟩,Z1788,(R u121 Z2976 121),Z5468⟩,⟨⟨(R u52 Z1008 52),(R Z7231 u108 108),(R u52 Z1008 52),(R u52 Z1008 52)⟩,(R u98 Z2152 98),Z3351,Z6017⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z6743 u71 71),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u57 (R u27 Z1269 27) 57),Z7675,(R u57 (R u27 Z1269 27) 57),(R u57 (R u27 Z1269 27) 57)⟩,Z2541,Z3821⟩,⟨⟨(R u91 Z544 91),(R Z6899 u71 71),(R u91 Z544 91),(R u91 Z544 91)⟩,Z1513,(R Z2805 u102 102),Z5119⟩,⟨⟨(R u80 Z806 80),(R Z7059 u71 71),(R u80 Z806 80),(R u80 Z806 80)⟩,(R u37 Z1875 37),(R u57 Z3111 57),Z5606⟩,⟨⟨(R u21 (R Z1067 u5 5) 21),Z7281,(R u21 (R Z1067 u5 5) 21),(R u21 (R Z1067 u5 5) 21)⟩,Z2228,Z3415,(R Z6076 u108 108)⟩⟩,⟨⟨⟨Z177,(R Z6772 u108 108),Z177,Z177⟩,⟨Z1358,Z7725,Z1358,Z1358⟩,Z2646,Z4074⟩,⟨⟨(R u80 Z602 80),Z6947,(R u80 Z602 80),(R u80 Z602 80)⟩,(R u27 Z1558 27),(R u52 Z2872 52),Z5378⟩,⟨⟨Z906,(R (R Z7111 u71 71) u108 108),Z906,Z906⟩,(R u37 Z1914 37),(R u128 Z3195 128),Z5765⟩,⟨⟨Z1110,Z7351,Z1110,Z1110⟩,(R u37 Z2285 37),Z3519,(R Z6162 u71 71)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z6516,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z1147,Z7510,Z1147,Z1147⟩,Z2353,Z3663⟩,⟨⟨(R Z326 u5 5),Z6830,(R Z326 u5 5),(R Z326 u5 5)⟩,(R u91 Z1423 91),(R u52 Z2668 52),Z4446⟩,⟨⟨Z689,Z6990,Z689,Z689⟩,(R u80 Z1649 80),(R u121 Z2940 121),Z5421⟩,⟨⟨(R u91 Z970 91),(R Z7160 u71 71),(R u91 Z970 91),(R u91 Z970 91)⟩,(R u57 Z2076 57),(R u128 Z3308 128),Z5863⟩⟩,⟨⟨⟨(R u1 Z37 1),Z6725,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u8 Z1213 8),Z7640,(R u8 Z1213 8),(R u8 Z1213 8)⟩,Z2403,Z3757⟩,⟨⟨Z483,Z6875,Z483,Z483⟩,Z1501,Z2776,Z5033⟩,⟨⟨Z722,(R Z7037 u71 71),Z722,Z722⟩,(R Z1814 u97 97),(R u121 Z2981 121),Z5546⟩,⟨⟨Z1027,Z7236,Z1027,Z1027⟩,(R u98 Z2163 98),Z3359,(R Z6030 u71 71)⟩⟩,⟨⟨⟨(R u1 Z89 1),Z6750,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u121 (R u91 Z1295 91) 121),Z7685,(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,(R u98 Z2573 98),Z3835⟩,⟨⟨(R u91 Z554 91),Z6908,(R u91 Z554 91),(R u91 Z554 91)⟩,Z1518,Z2817,Z5287⟩,⟨⟨(R (R u80 (R Z825 u72 72) 80) u112 112),(R Z7065 u71 71),(R (R u80 (R Z825 u72 72) 80) u112 112),(R (R u80 (R Z825 u72 72) 80) u112 112)⟩,(R u37 Z1882 37),(R u121 Z3138 121),(R Z5656 u112 112)⟩,⟨⟨(R u21 Z1098 21),(R Z7313 u108 108),(R u21 Z1098 21),(R u21 Z1098 21)⟩,Z2232,Z3441,Z6090⟩⟩,⟨⟨⟨(R Z190 u72 72),Z6777,(R Z190 u72 72),(R Z190 u72 72)⟩,⟨(R u91 Z1380 91),(R Z7780 u108 108),(R u91 Z1380 91),(R u91 Z1380 91)⟩,(R u52 Z2651 52),Z4166⟩,⟨⟨(R Z640 u5 5),Z6953,(R Z640 u5 5),(R Z640 u5 5)⟩,(R u91 Z1586 91),(R u128 (R u104 Z2893 104) 128),Z5387⟩,⟨⟨Z913,(R Z7116 u71 71),Z913,Z913⟩,(R u37 Z1970 37),Z3201,Z5775⟩,⟨⟨Z1114,Z7368,Z1114,Z1114⟩,(R u101 Z2310 101),Z3525,Z6258⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z6590,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1158,Z7519,Z1158,Z1158⟩,(R (R Z2379 u102 102) u112 112),Z3670⟩,⟨⟨(R u8 Z365 8),Z6837,(R u8 Z365 8),(R u8 Z365 8)⟩,(R u91 Z1429 91),(R u37 Z2703 37),Z4530⟩,⟨⟨(R u80 Z699 80),Z7006,(R u80 Z699 80),(R u80 Z699 80)⟩,(R u98 Z1752 98),(R u121 Z2944 121),Z5432⟩,⟨⟨(R u91 Z979 91),(R Z7170 u71 71),(R u91 Z979 91),(R u91 Z979 91)⟩,(R u121 Z2102 121),(R u128 (R Z3314 u112 112) 128),(R Z5959 u71 71)⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z6731 u71 71),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1236,Z7655,Z1236,Z1236⟩,(R Z2432 u112 112),Z3810⟩,⟨⟨Z501,(R Z6887 u71 71),Z501,Z501⟩,Z1505,Z2781,Z5086⟩,⟨⟨Z739,(R (R Z7046 u71 71) u108 108),Z739,Z739⟩,Z1827,(R u57 (R u27 Z3014 27) 57),Z5578⟩,⟨⟨(R Z1038 u116 116),Z7246,(R Z1038 u116 116),(R Z1038 u116 116)⟩,Z2207,Z3376,Z6053⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z6757 u108 108),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1329,Z7702,Z1329,Z1329⟩,(R u98 Z2587 98),Z3861⟩,⟨⟨Z560,Z6914,Z560,Z560⟩,Z1540,Z2832,Z5318⟩,⟨⟨(R (R u80 (R Z829 u72 72) 80) u112 112),(R Z7086 u71 71),(R (R u80 (R Z829 u72 72) 80) u112 112),(R (R u80 (R Z829 u72 72) 80) u112 112)⟩,(R u101 Z1895 101),(R u121 Z3150 121),(R Z5691 u112 112)⟩,⟨⟨(R u21 Z1102 21),Z7337,(R u21 Z1102 21),(R u21 Z1102 21)⟩,Z2241,Z3447,(R Z6114 u71 71)⟩⟩,⟨⟨⟨(R u101 (R u65 Z227 65) 101),(R Z6799 u108 108),(R u101 (R u65 Z227 65) 101),(R u101 (R u65 Z227 65) 101)⟩,⟨(R u91 Z1385 91),Z7788,(R u91 Z1385 91),(R u91 Z1385 91)⟩,(R u52 Z2655 52),Z4290⟩,⟨⟨Z666,Z6971,Z666,Z666⟩,(R u91 Z1596 91),(R u104 Z2901 104),Z5394⟩,⟨⟨Z922,(R Z7125 u71 71),Z922,Z922⟩,(R u37 Z1974 37),Z3209,Z5783⟩,⟨⟨Z1134,(R Z7381 u108 108),Z1134,Z1134⟩,(R u101 Z2317 101),Z3598,Z6450⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z6704,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R (R Z1197 u71 71) u85 85),(R Z7549 u108 108),(R (R Z1197 u71 71) u85 85),(R (R Z1197 u71 71) u85 85)⟩,Z2383,Z3743⟩,⟨⟨(R u65 Z437 65),Z6853,(R u65 Z437 65),(R u65 Z437 65)⟩,Z1457,(R u101 Z2732 101),(R Z4659 u112 112)⟩,⟨⟨(R u80 Z708 80),(R Z7019 u108 108),(R u80 Z708 80),(R u80 Z708 80)⟩,(R (R u98 (R Z1763 u97 97) 98) u102 102),(R u57 Z2950 57),Z5443⟩,⟨⟨Z989,Z7203,Z989,Z989⟩,Z2121,Z3323,Z5982⟩⟩,⟨⟨⟨(R u98 (R u65 Z65 65) 98),(R Z6737 u71 71),(R u98 (R u65 Z65 65) 98),(R u98 (R u65 Z65 65) 98)⟩,⟨(R Z1251 u72 72),(R Z7668 u108 108),(R Z1251 u72 72),(R Z1251 u72 72)⟩,(R u121 Z2516 121),Z3816⟩,⟨⟨Z510,(R (R Z6894 u71 71) u108 108),Z510,Z510⟩,Z1509,(R Z2800 u102 102),Z5102⟩,⟨⟨(R u80 Z757 80),(R Z7051 u71 71),(R u80 Z757 80),(R u80 Z757 80)⟩,(R u98 Z1848 98),(R u121 (R u91 Z3041 91) 121),Z5594⟩,⟨⟨(R u21 Z1044 21),(R Z7272 u108 108),(R u21 Z1044 21),(R u21 Z1044 21)⟩,(R Z2221 u108 108),Z3388,Z6058⟩⟩,⟨⟨⟨(R Z139 u71 71),Z6765,(R Z139 u71 71),(R Z139 u71 71)⟩,⟨Z1352,Z7718,Z1352,Z1352⟩,(R Z2641 u116 116),Z3875⟩,⟨⟨(R Z588 u16 16),Z6923,(R Z588 u16 16),(R Z588 u16 16)⟩,Z1548,Z2859,Z5335⟩,⟨⟨(R u1 Z840 1),(R Z7092 u71 71),(R u1 Z840 1),(R u1 Z840 1)⟩,(R u101 Z1902 101),(R u128 Z3187 128),Z5748⟩,⟨⟨Z1106,Z7344,Z1106,Z1106⟩,Z2245,Z3493,(R Z6136 u71 71)⟩⟩,⟨⟨⟨(R Z272 u5 5),Z6804,(R Z272 u5 5),(R Z272 u5 5)⟩,⟨(R u91 Z1390 91),(R Z7820 u108 108),(R u91 Z1390 91),(R u91 Z1390 91)⟩,(R u52 Z2659 52),Z4330⟩,⟨⟨Z671,Z6977,Z671,Z671⟩,Z1606,(R u121 Z2931 121),(R Z5400 u112 112)⟩,⟨⟨Z930,(R Z7140 u71 71),Z930,Z930⟩,(R u101 Z1995 101),(R u128 Z3241 128),(R Z5820 u112 112)⟩,⟨⟨Z1138,Z7390,Z1138,Z1138⟩,Z2329,Z3616,(R Z6468 u108 108)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z6486,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R Z1143 u85 85),Z7506,(R Z1143 u85 85),(R Z1143 u85 85)⟩,Z2348,Z3649⟩,⟨⟨(R u8 Z308 8),Z6824,(R u8 Z308 8),(R u8 Z308 8)⟩,⟨(R u27 Z1404 27),Z7840,(R u27 Z1404 27),(R u27 Z1404 27)⟩,(R u52 Z2665 52),Z4398⟩,⟨⟨Z680,Z6986,Z680,Z680⟩,Z1643,(R u121 Z2937 121),Z5408⟩,⟨⟨Z935,(R (R Z7155 u71 71) u108 108),Z935,Z935⟩,(R u104 (R (R Z2060 u72 72) u102 102) 104),(R u128 Z3294 128),Z5853⟩⟩,⟨⟨⟨(R u65 Z31 65),Z6719,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u8 Z1204 8),(R Z7636 u108 108),(R u8 Z1204 8),(R u8 Z1204 8)⟩,Z2395,Z3752⟩,⟨⟨Z480,(R Z6867 u108 108),Z480,Z480⟩,(R Z1498 u85 85),Z2753,Z5016⟩,⟨⟨(R u80 Z713 80),Z7028,(R u80 Z713 80),(R u80 Z713 80)⟩,Z1791,(R u121 Z2977 121),Z5516⟩,⟨⟨Z1018,Z7232,Z1018,Z1018⟩,(R u98 Z2160 98),Z3352,Z6019⟩⟩,⟨⟨⟨(R u98 (R u65 Z70 65) 98),(R Z6745 u71 71),(R u98 (R u65 Z70 65) 98),(R u98 (R u65 Z70 65) 98)⟩,⟨(R u57 (R u27 Z1270 27) 57),Z7676,(R u57 (R u27 Z1270 27) 57),(R u57 (R u27 Z1270 27) 57)⟩,(R u52 Z2542 52),Z3823⟩,⟨⟨(R u91 Z546 91),Z6903,(R u91 Z546 91),(R u91 Z546 91)⟩,Z1514,Z2806,Z5127⟩,⟨⟨(R u80 Z809 80),(R (R Z7061 u71 71) u108 108),(R u80 Z809 80),(R u80 Z809 80)⟩,(R u37 Z1876 37),(R u121 Z3132 121),Z5628⟩,⟨⟨Z1095,Z7285,Z1095,Z1095⟩,Z2229,Z3417,Z6078⟩⟩,⟨⟨⟨Z187,Z6773,Z187,Z187⟩,⟨(R u27 Z1377 27),Z7730,(R u27 Z1377 27),(R u27 Z1377 27)⟩,(R u52 Z2648 52),Z4098⟩,⟨⟨(R u80 Z603 80),Z6948,(R u80 Z603 80),(R u80 Z603 80)⟩,(R u27 Z1571 27),(R u128 Z2887 128),Z5379⟩,⟨⟨Z908,(R Z7112 u71 71),Z908,Z908⟩,(R u37 Z1915 37),(R u128 Z3198 128),(R Z5769 u112 112)⟩,⟨⟨Z1111,(R Z7363 u108 108),Z1111,Z1111⟩,(R u37 Z2291 37),Z3521,(R Z6164 u71 71)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z6522,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z1148,Z7513,Z1148,Z1148⟩,Z2354,Z3665⟩,⟨⟨(R u8 Z354 8),(R Z6832 u108 108),(R u8 Z354 8),(R u8 Z354 8)⟩,(R u91 Z1424 91),(R u52 Z2670 52),(R Z4486 u112 112)⟩,⟨⟨Z690,(R Z7002 u108 108),Z690,Z690⟩,(R u128 (R u80 Z1651 80) 128),(R u121 Z2941 121),Z5426⟩,⟨⟨(R u91 Z971 91),(R Z7161 u71 71),(R u91 Z971 91),(R u91 Z971 91)⟩,(R u121 Z2093 121),(R u128 (R Z3311 u112 112) 128),Z5954⟩⟩,⟨⟨⟨(R u1 Z38 1),Z6726,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u8 Z1215 8),Z7641,(R u8 Z1215 8),(R u8 Z1215 8)⟩,Z2404,Z3760⟩,⟨⟨Z484,Z6876,Z484,Z484⟩,Z1502,Z2777,(R Z5039 u112 112)⟩,⟨⟨Z724,(R Z7039 u71 71),Z724,Z724⟩,(R Z1815 u97 97),(R u121 Z2982 121),Z5560⟩,⟨⟨Z1029,(R Z7241 u108 108),Z1029,Z1029⟩,(R Z2166 u108 108),Z3372,(R Z6032 u71 71)⟩⟩,⟨⟨⟨(R u1 Z92 1),Z6752,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u121 (R u91 Z1296 91) 121),(R Z7698 u108 108),(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,(R u98 Z2577 98),Z3837⟩,⟨⟨(R u91 Z555 91),(R Z6910 u108 108),(R u91 Z555 91),(R u91 Z555 91)⟩,Z1520,Z2827,Z5288⟩,⟨⟨(R (R u80 Z826 80) u112 112),(R Z7066 u71 71),(R (R u80 Z826 80) u112 112),(R (R u80 Z826 80) u112 112)⟩,(R u37 Z1883 37),(R u121 Z3142 121),Z5659⟩,⟨⟨(R u21 Z1099 21),Z7332,(R u21 Z1099 21),(R u21 Z1099 21)⟩,Z2233,Z3443,Z6094⟩⟩,⟨⟨⟨Z191,Z6794,Z191,Z191⟩,⟨(R u91 Z1381 91),Z7782,(R u91 Z1381 91),(R u91 Z1381 91)⟩,(R u52 Z2652 52),Z4206⟩,⟨⟨(R Z642 u5 5),Z6954,(R Z642 u5 5),(R Z642 u5 5)⟩,(R u91 Z1590 91),(R u104 Z2895 104),Z5388⟩,⟨⟨Z916,(R Z7119 u71 71),Z916,Z916⟩,(R u37 Z1971 37),Z3202,Z5776⟩,⟨⟨Z1115,(R Z7377 u108 108),Z1115,Z1115⟩,(R u101 Z2311 101),Z3566,(R Z6268 u108 108)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z6642 u108 108),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u21 Z1160 21),(R Z7532 u108 108),(R u21 Z1160 21),(R u21 Z1160 21)⟩,(R Z2380 u102 102),Z3727⟩,⟨⟨Z406,(R Z6849 u108 108),Z406,Z406⟩,(R u91 Z1430 91),(R u37 (R u21 Z2710 21) 37),Z4598⟩,⟨⟨(R u80 Z700 80),Z7007,(R u80 Z700 80),(R u80 Z700 80)⟩,(R u98 Z1754 98),(R u121 Z2945 121),Z5435⟩,⟨⟨(R u91 Z980 91),Z7176,(R u91 Z980 91),(R u91 Z980 91)⟩,(R u121 Z2106 121),(R u128 (R Z3315 u112 112) 128),(R Z5960 u71 71)⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z6732 u71 71),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1242,Z7657,Z1242,Z1242⟩,(R Z2433 u112 112),Z3811⟩,⟨⟨Z506,(R Z6889 u71 71),Z506,Z506⟩,Z1506,Z2784,Z5089⟩,⟨⟨(R u80 Z751 80),(R Z7047 u71 71),(R u80 Z751 80),(R u80 Z751 80)⟩,(R u52 Z1828 52),(R u121 (R u91 Z3029 91) 121),Z5579⟩,⟨⟨(R Z1039 u116 116),(R Z7258 u108 108),(R Z1039 u116 116),(R Z1039 u116 116)⟩,(R Z2217 u108 108),Z3378,Z6054⟩⟩,⟨⟨⟨(R u65 Z118 65),Z6759,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1344,Z7703,Z1344,Z1344⟩,(R Z2589 u116 116),Z3863⟩,⟨⟨Z565,Z6915,Z565,Z565⟩,Z1543,Z2833,Z5321⟩,⟨⟨Z830,(R (R Z7088 u71 71) u108 108),Z830,Z830⟩,(R u101 Z1896 101),Z3155,Z5703⟩,⟨⟨(R u21 Z1103 21),Z7338,(R u21 Z1103 21),(R u21 Z1103 21)⟩,Z2242,Z3449,(R Z6122 u71 71)⟩⟩,⟨⟨⟨(R u101 (R u65 Z238 65) 101),Z6800,(R u101 (R u65 Z238 65) 101),(R u101 (R u65 Z238 65) 101)⟩,⟨(R u91 Z1387 91),Z7789,(R u91 Z1387 91),(R u91 Z1387 91)⟩,(R u52 Z2656 52),Z4314⟩,⟨⟨Z668,Z6973,Z668,Z668⟩,(R u91 Z1597 91),(R u128 (R u104 Z2905 104) 128),(R Z5397 u112 112)⟩,⟨⟨Z924,(R Z7126 u71 71),Z924,Z924⟩,(R u104 (R u101 Z1985 101) 104),Z3211,(R Z5817 u112 112)⟩,⟨⟨Z1135,Z7385,Z1135,Z1135⟩,(R u101 Z2320 101),Z3601,Z6452⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z6713 u71 71),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R (R Z1198 u71 71) u85 85),(R Z7550 u108 108),(R (R Z1198 u71 71) u85 85),(R (R Z1198 u71 71) u85 85)⟩,Z2385,Z3745⟩,⟨⟨(R u65 Z441 65),Z6854,(R u65 Z441 65),(R u65 Z441 65)⟩,Z1476,(R u101 Z2734 101),Z4682⟩,⟨⟨(R u80 Z709 80),(R Z7020 u108 108),(R u80 Z709 80),(R u80 Z709 80)⟩,Z1765,(R u121 Z2973 121),Z5452⟩,⟨⟨Z1001,Z7206,Z1001,Z1001⟩,Z2130,Z3325,Z5984⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z6739 u71 71),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R Z1252 u72 72),(R Z7670 u108 108),(R Z1252 u72 72),(R Z1252 u72 72)⟩,(R u121 Z2523 121),Z3817⟩,⟨⟨Z512,(R Z6895 u71 71),Z512,Z512⟩,Z1510,(R Z2802 u102 102),Z5106⟩,⟨⟨(R u80 Z760 80),(R Z7054 u71 71),(R u80 Z760 80),(R u80 Z760 80)⟩,(R u104 Z1851 104),Z3052,Z5596⟩,⟨⟨(R u21 (R Z1063 u5 5) 21),(R Z7275 u108 108),(R u21 (R Z1063 u5 5) 21),(R u21 (R Z1063 u5 5) 21)⟩,Z2222,Z3390,Z6066⟩⟩,⟨⟨⟨Z141,Z6767,Z141,Z141⟩,⟨Z1355,Z7720,Z1355,Z1355⟩,(R Z2642 u116 116),Z3881⟩,⟨⟨(R u80 Z592 80),(R Z6925 u108 108),(R u80 Z592 80),(R u80 Z592 80)⟩,Z1549,(R u52 Z2860 52),Z5374⟩,⟨⟨(R u65 Z866 65),(R Z7093 u71 71),(R u65 Z866 65),(R u65 Z866 65)⟩,(R u101 Z1903 101),Z3192,(R Z5761 u112 112)⟩,⟨⟨Z1107,(R Z7346 u108 108),Z1107,Z1107⟩,Z2248,Z3495,(R Z6146 u71 71)⟩⟩,⟨⟨⟨(R Z294 u72 72),Z6818,(R Z294 u72 72),(R Z294 u72 72)⟩,⟨(R u91 Z1392 91),(R Z7821 u108 108),(R u91 Z1392 91),(R u91 Z1392 91)⟩,(R u52 Z2660 52),Z4346⟩,⟨⟨Z676,Z6979,Z676,Z676⟩,(R (R Z1631 u16 16) u64 64),(R u121 Z2932 121),(R Z5401 u112 112)⟩,⟨⟨Z931,(R Z7142 u71 71),Z931,Z931⟩,(R u101 Z1996 101),(R u128 Z3245 128),Z5828⟩,⟨⟨Z1139,Z7395,Z1139,Z1139⟩,Z2330,Z3642,Z6469⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z6498,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R Z1144 u85 85),Z7507,(R Z1144 u85 85),(R Z1144 u85 85)⟩,Z2350,Z3651⟩,⟨⟨(R u8 Z309 8),Z6826,(R u8 Z309 8),(R u8 Z309 8)⟩,⟨(R u91 Z1421 91),Z7846,(R u91 Z1421 91),(R u91 Z1421 91)⟩,(R u52 Z2666 52),Z4414⟩,⟨⟨Z681,Z6987,Z681,Z681⟩,(R u80 Z1646 80),(R u121 Z2938 121),Z5409⟩,⟨⟨(R u91 Z964 91),(R (R Z7156 u71 71) u108 108),(R u91 Z964 91),(R u91 Z964 91)⟩,(R (R u104 (R (R Z2061 u72 72) u102 102) 104) u112 112),(R u128 Z3301 128),Z5854⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u97 97),Z6722,(R (R u65 Z34 65) u97 97),(R (R u65 Z34 65) u97 97)⟩,⟨(R u8 Z1207 8),Z7637,(R u8 Z1207 8),(R u8 Z1207 8)⟩,Z2398,Z3754⟩,⟨⟨Z481,Z6871,Z481,Z481⟩,(R Z1499 u85 85),Z2774,Z5018⟩,⟨⟨Z715,Z7029,Z715,Z715⟩,(R Z1812 u97 97),(R u121 Z2978 121),Z5527⟩,⟨⟨Z1021,Z7233,Z1021,Z1021⟩,(R u98 Z2161 98),Z3355,Z6022⟩⟩,⟨⟨⟨(R u98 (R u65 Z71 65) 98),(R Z6746 u71 71),(R u98 (R u65 Z71 65) 98),(R u98 (R u65 Z71 65) 98)⟩,⟨(R u121 (R u91 Z1284 91) 121),Z7679,(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,(R u52 Z2552 52),Z3824⟩,⟨⟨(R u91 Z548 91),Z6905,(R u91 Z548 91),(R u91 Z548 91)⟩,Z1515,Z2811,Z5149⟩,⟨⟨(R u80 Z815 80),(R Z7062 u71 71),(R u80 Z815 80),(R u80 Z815 80)⟩,(R u37 Z1879 37),(R u121 Z3136 121),(R Z5636 u112 112)⟩,⟨⟨(R u21 Z1096 21),Z7290,(R u21 Z1096 21),(R u21 Z1096 21)⟩,Z2230,Z3420,Z6080⟩⟩,⟨⟨⟨(R Z188 u72 72),Z6774,(R Z188 u72 72),(R Z188 u72 72)⟩,⟨(R u91 Z1378 91),(R Z7776 u108 108),(R u91 Z1378 91),(R u91 Z1378 91)⟩,(R u52 Z2649 52),Z4130⟩,⟨⟨(R u80 Z608 80),Z6950,(R u80 Z608 80),(R u80 Z608 80)⟩,(R u91 Z1580 91),(R u104 Z2888 104),Z5382⟩,⟨⟨Z909,(R Z7113 u71 71),Z909,Z909⟩,Z1958,(R u128 Z3199 128),(R Z5771 u112 112)⟩,⟨⟨Z1112,Z7364,Z1112,Z1112⟩,(R u101 Z2304 101),Z3522,Z6186⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z6524,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u21 Z1151 21),(R Z7515 u108 108),(R u21 Z1151 21),(R u21 Z1151 21)⟩,(R (R Z2376 u102 102) u112 112),Z3666⟩,⟨⟨(R u8 Z356 8),Z6834,(R u8 Z356 8),(R u8 Z356 8)⟩,(R u91 Z1426 91),(R u52 Z2673 52),Z4502⟩,⟨⟨Z691,Z7003,Z691,Z691⟩,(R u128 (R u80 Z1652 80) 128),(R u121 Z2942 121),Z5428⟩,⟨⟨(R u91 Z973 91),(R Z7164 u71 71),(R u91 Z973 91),(R u91 Z973 91)⟩,(R u121 Z2096 121),(R u128 Z3312 128),(R Z5957 u71 71)⟩⟩,⟨⟨⟨(R u1 Z40 1),Z6728,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u8 Z1218 8),(R Z7653 u108 108),(R u8 Z1218 8),(R u8 Z1218 8)⟩,(R Z2429 u112 112),Z3763⟩,⟨⟨Z485,Z6881,Z485,Z485⟩,Z1503,Z2778,Z5079⟩,⟨⟨Z735,(R Z7041 u71 71),Z735,Z735⟩,Z1818,(R u57 (R u27 Z3003 27) 57),Z5561⟩,⟨⟨Z1032,Z7243,Z1032,Z1032⟩,Z2170,Z3373,Z6038⟩⟩,⟨⟨⟨(R u1 Z101 1),Z6753,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z1307,Z7699,Z1307,Z1307⟩,(R u98 Z2584 98),Z3854⟩,⟨⟨(R u91 Z557 91),Z6911,(R u91 Z557 91),(R u91 Z557 91)⟩,Z1521,Z2829,Z5291⟩,⟨⟨(R (R u80 (R Z827 u72 72) 80) u112 112),(R Z7083 u71 71),(R (R u80 (R Z827 u72 72) 80) u112 112),(R (R u80 (R Z827 u72 72) 80) u112 112)⟩,(R u37 Z1885 37),(R u121 Z3144 121),Z5661⟩,⟨⟨(R u21 Z1100 21),Z7334,(R u21 Z1100 21),(R u21 Z1100 21)⟩,Z2235,Z3445,Z6096⟩⟩,⟨⟨⟨(R Z192 u72 72),Z6795,(R Z192 u72 72),(R Z192 u72 72)⟩,⟨(R u91 Z1383 91),Z7784,(R u91 Z1383 91),(R u91 Z1383 91)⟩,(R u52 Z2653 52),Z4230⟩,⟨⟨(R Z643 u5 5),Z6956,(R Z643 u5 5),(R Z643 u5 5)⟩,(R u91 Z1591 91),(R u128 (R u104 Z2899 104) 128),(R Z5390 u112 112)⟩,⟨⟨Z920,(R (R Z7121 u71 71) u108 108),Z920,Z920⟩,(R u37 Z1972 37),Z3203,Z5779⟩,⟨⟨Z1132,(R Z7378 u108 108),Z1132,Z1132⟩,(R u101 Z2313 101),Z3572,Z6354⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z6648 u108 108),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u21 Z1164 21),Z7533,(R u21 Z1164 21),(R u21 Z1164 21)⟩,(R (R Z2381 u102 102) u112 112),Z3729⟩,⟨⟨(R u1 Z411 1),Z6850,(R u1 Z411 1),(R u1 Z411 1)⟩,Z1447,(R u37 (R u21 Z2716 21) 37),Z4626⟩,⟨⟨(R u80 Z701 80),(R Z7016 u108 108),(R u80 Z701 80),(R u80 Z701 80)⟩,(R (R u98 (R Z1760 u97 97) 98) u102 102),Z2946,Z5438⟩,⟨⟨(R u91 Z982 91),Z7179,(R u91 Z982 91),(R u91 Z982 91)⟩,(R Z2112 u97 97),(R u128 (R Z3316 u112 112) 128),Z5966⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z6734 u71 71),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1245,Z7658,Z1245,Z1245⟩,Z2436,Z3813⟩,⟨⟨Z507,(R Z6890 u71 71),Z507,Z507⟩,Z1507,Z2790,Z5090⟩,⟨⟨(R u80 Z753 80),(R Z7048 u71 71),(R u80 Z753 80),(R u80 Z753 80)⟩,(R u52 Z1838 52),(R u121 (R u91 Z3038 91) 121),Z5587⟩,⟨⟨(R Z1040 u116 116),Z7259,(R Z1040 u116 116),(R Z1040 u116 116)⟩,(R Z2219 u108 108),Z3380,Z6055⟩⟩,⟨⟨⟨(R u65 Z129 65),Z6761,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1345,(R Z7715 u108 108),Z1345,Z1345⟩,(R u52 Z2600 52),Z3866⟩,⟨⟨Z580,Z6918,Z580,Z580⟩,Z1544,Z2853,Z5325⟩,⟨⟨(R u1 Z833 1),(R Z7089 u71 71),(R u1 Z833 1),(R u1 Z833 1)⟩,(R u101 Z1897 101),Z3158,Z5728⟩,⟨⟨(R u21 Z1104 21),Z7340,(R u21 Z1104 21),(R u21 Z1104 21)⟩,Z2243,Z3488,(R Z6126 u71 71)⟩⟩,⟨⟨⟨Z247,Z6801,Z247,Z247⟩,⟨(R u91 Z1388 91),Z7794,(R u91 Z1388 91),(R u91 Z1388 91)⟩,(R u52 Z2657 52),Z4322⟩,⟨⟨Z669,(R Z6975 u108 108),Z669,Z669⟩,(R u91 Z1598 91),(R u57 Z2929 57),(R Z5398 u112 112)⟩,⟨⟨Z925,(R (R Z7138 u71 71) u108 108),Z925,Z925⟩,(R u104 (R u101 Z1986 101) 104),(R Z3234 u64 64),(R Z5818 u112 112)⟩,⟨⟨Z1136,Z7386,Z1136,Z1136⟩,(R u101 Z2322 101),Z3613,Z6458⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z6714,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R Z1199 u71 71),Z7554,(R Z1199 u71 71),(R Z1199 u71 71)⟩,Z2386,Z3746⟩,⟨⟨(R u65 Z443 65),(R Z6863 u108 108),(R u65 Z443 65),(R u65 Z443 65)⟩,(R Z1494 u85 85),(R u101 Z2738 101),Z4975⟩,⟨⟨(R u80 Z710 80),Z7022,(R u80 Z710 80),(R u80 Z710 80)⟩,Z1786,(R u121 Z2974 121),Z5462⟩,⟨⟨(R u52 Z1002 52),Z7227,(R u52 Z1002 52),(R u52 Z1002 52)⟩,Z2133,Z3326,(R Z6002 u108 108)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z6741 u71 71) u108 108),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R Z1253 u72 72),(R Z7671 u108 108),(R Z1253 u72 72),(R Z1253 u72 72)⟩,(R u121 Z2529 121),Z3818⟩,⟨⟨(R u27 Z518 27),(R Z6896 u71 71),(R u27 Z518 27),(R u27 Z518 27)⟩,Z1511,(R Z2803 u102 102),Z5115⟩,⟨⟨(R Z776 u71 71),(R Z7056 u71 71),(R Z776 u71 71),(R Z776 u71 71)⟩,(R u104 (R u98 Z1857 98) 104),(R Z3075 u64 64),(R Z5601 u112 112)⟩,⟨⟨(R u21 (R Z1065 u5 5) 21),(R Z7276 u108 108),(R u21 (R Z1065 u5 5) 21),(R u21 (R Z1065 u5 5) 21)⟩,Z2224,Z3412,Z6068⟩⟩,⟨⟨⟨(R u8 Z158 8),Z6768,(R u8 Z158 8),(R u8 Z158 8)⟩,⟨Z1356,Z7721,Z1356,Z1356⟩,(R Z2644 u116 116),Z3883⟩,⟨⟨Z593,Z6926,Z593,Z593⟩,Z1550,Z2863,(R Z5375 u112 112)⟩,⟨⟨Z883,(R Z7107 u71 71),Z883,Z883⟩,(R (R u101 (R Z1904 u97 97) 101) u102 102),Z3193,Z5763⟩,⟨⟨Z1108,Z7348,Z1108,Z1108⟩,Z2276,Z3496,(R Z6150 u71 71)⟩⟩,⟨⟨⟨(R (R Z295 u72 72) u102 102),Z6820,(R (R Z295 u72 72) u102 102),(R (R Z295 u72 72) u102 102)⟩,⟨(R u91 Z1393 91),(R Z7830 u108 108),(R u91 Z1393 91),(R u91 Z1393 91)⟩,(R u52 Z2661 52),Z4354⟩,⟨⟨Z677,Z6980,Z677,Z677⟩,Z1634,(R u121 Z2933 121),Z5403⟩,⟨⟨Z932,(R Z7143 u71 71),Z932,Z932⟩,(R u101 Z1998 101),(R u128 Z3247 128),(R Z5839 u112 112)⟩,⟨⟨Z1140,Z7501,Z1140,Z1140⟩,Z2341,Z3644,Z6470⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p18086 ok18086)
