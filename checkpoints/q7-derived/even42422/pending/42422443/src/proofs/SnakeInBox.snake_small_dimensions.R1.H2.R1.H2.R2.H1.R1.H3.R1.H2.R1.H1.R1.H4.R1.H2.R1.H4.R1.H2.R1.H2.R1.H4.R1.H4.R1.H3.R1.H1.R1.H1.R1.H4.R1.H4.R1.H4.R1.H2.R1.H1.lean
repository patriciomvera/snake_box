import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1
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
private def s45211 : Store4 := (node (node (node (node (node (node (lf 90119) (lf 3522841) (lf 90119) (lf 90119)) (node (lf 88521357615247) (lf 1144000075715149852) (lf 88521357615247) (lf 88521357615247)) (node (lf 95509714816837451367415836) (lf 936857586157355078) (lf 95509714816837451367415836) (lf 95509714816837451367415836)) (node (lf 68725718556701) (lf 8191246171619522560036) (lf 68725718556701) (lf 68725718556701))) (node (node (lf 7379454317793767399558) (lf 3260747) (lf 7379454317793767399558) (lf 7379454317793767399558)) (node (lf 55528894308389) (lf 806229004821676040) (lf 55528894308389) (lf 55528894308389)) (node (lf 1630403) (lf 7674692286165279014920) (lf 1630403) (lf 1630403)) (lf 6913040483)) (node (node (lf 1728659) (lf 95667175841838) (lf 1728659) (lf 1728659)) (node (lf 3288719375) (lf 806234502782550030) (lf 3288719375) (lf 3288719375)) (node (lf 14832738501) (lf 8191246158425383026700) (lf 14832738501) (lf 14832738501)) (lf 7583965233)) (node (node (lf 85232590957989897477251082) (lf 83572547747864) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 93696104730989123072213014) (lf 1112510064977739808) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (node (lf 16443416773) (lf 7305703371390492999706) (lf 16443416773) (lf 16443416773)) (lf 16980598973))) (node (node (node (lf 1597603) (lf 3227941) (lf 1597603) (lf 1597603)) (node (lf 8191075032088930599054) (lf 1144001175226777630) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 4362592315) (lf 6493884492663606050824) (lf 4362592315) (lf 4362592315)) (node (lf 53332690001951) (lf 8117504237917893689392) (lf 53332690001951) (lf 53332690001951))) (node (node (lf 9961593097067773902854) (lf 3490135) (lf 9961593097067773902854) (lf 9961593097067773902854)) (node (lf 3154452519) (lf 1112496869227397128) (lf 3154452519) (lf 3154452519)) (node (lf 98530627489893313900199942) (lf 6493893502061884063756) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (lf 2007269)) (node (node (lf 954862087519223940) (lf 900827138461597726) (lf 954862087519223940) (lf 954862087519223940)) (node (lf 62126769446959) (lf 990869989521514510) (lf 62126769446959) (lf 62126769446959)) (node (lf 647183) (lf 7305631307199385174030) (lf 647183) (lf 647183)) (lf 1859795)) (node (node (lf 51129505521691) (lf 92368641327144) (lf 51129505521691) (lf 51129505521691)) (node (lf 1515577) (lf 936838890433151012) (lf 1515577) (lf 1515577)) (node (lf 14967038151) (lf 8117504225823265783834) (lf 14967038151) (lf 14967038151)) (lf 17114587327))) (node (node (node (lf 1543626759) (lf 3473719) (lf 1543626759) (lf 1543626759)) (node (lf 10625756967207516209176) (lf 109958679560236) (lf 10625756967207516209176) (lf 10625756967207516209176)) (node (lf 12819226783) (lf 5903651732698609958920) (lf 12819226783) (lf 12819226783)) (node (lf 140202699579551) (lf 8117504248913009967172) (lf 140202699579551) (lf 140202699579551))) (node (node (lf 79724190736521) (lf 3457381) (lf 79724190736521) (lf 79724190736521)) (node (lf 31338833158153) (lf 1112467182681440268) (lf 31338833158153) (lf 31338833158153)) (node (lf 13490512069) (lf 6051252709085342334988) (lf 13490512069) (lf 13490512069)) (lf 15504023721)) (node (node (lf 14429642887) (lf 900827139937992756) (lf 14429642887) (lf 14429642887)) (node (lf 97318457376912) (lf 891797393312735258) (lf 97318457376912) (lf 97318457376912)) (node (lf 123709085524113) (lf 7231970431693979353102) (lf 123709085524113) (lf 123709085524113)) (lf 16443416757)) (node (node (lf 121506572230797) (lf 105562780860480) (lf 121506572230797) (lf 121506572230797)) (node (lf 864792845361676440) (lf 936845484885434416) (lf 864792845361676440) (lf 864792845361676440)) (node (lf 123159665344712) (lf 7231970441589584003104) (lf 123159665344712) (lf 123159665344712)) (lf 3416479))) (node (node (node (lf 40134926082057) (lf 3547567) (lf 40134926082057) (lf 40134926082057)) (node (lf 8265006124671624773776) (lf 135798813253640) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 106115557171377) (lf 8191075019440519381000) (lf 106115557171377) (lf 106115557171377)) (lf 15101321425)) (node (node (lf 97317584773257) (lf 3449251) (lf 97317584773257) (lf 97317584773257)) (node (lf 12416589993) (lf 1112497969007476748) (lf 12416589993) (lf 12416589993)) (node (lf 1646729) (lf 7231916387398939181068) (lf 1646729) (lf 1646729)) (lf 16913301708)) (node (node (lf 10805780617) (lf 1008922877850550356) (lf 10805780617) (lf 10805780617)) (node (lf 11363716797751741530148) (lf 846764694902824992) (lf 11363716797751741530148) (lf 11363716797751741530148)) (node (lf 14698602707) (lf 6493974574551758274586) (lf 14698602707) (lf 14698602707)) (lf 8523833435)) (node (node (lf 52229017165851) (lf 83570400264216) (lf 52229017165851) (lf 52229017165851)) (node (lf 1548349) (lf 936852084572684348) (lf 1548349) (lf 1548349)) (node (lf 16846135515) (lf 7231916400593078714404) (lf 16846135515) (lf 16846135515)) (lf 3293453)))) (node (node (node (node (lf 286739) (lf 3277083) (lf 286739) (lf 286739)) (node (lf 122606352326807) (lf 9371756723147742019612) (lf 122606352326807) (lf 122606352326807)) (node (lf 139101174472891) (lf 1112510067527876678) (lf 139101174472891) (lf 139101174472891)) (node (lf 12839492372788973043740) (lf 7231970450385677025328) (lf 12839492372788973043740) (lf 12839492372788973043740))) (node (node (lf 221195) (lf 3244369) (lf 221195) (lf 221195)) (node (lf 10773348927599102173218) (lf 1112477078017802248) (lf 10773348927599102173218) (lf 10773348927599102173218)) (node (lf 55531042054213) (lf 7674728314962298044424) (lf 55531042054213) (lf 55531042054213)) (lf 7181459491)) (node (node (lf 12147957907) (lf 13087408240) (lf 12147957907) (lf 12147957907)) (node (lf 12819243183) (lf 846754799298174990) (lf 12819243183) (lf 12819243183)) (node (lf 14832738445) (lf 5903651735997144842254) (lf 14832738445) (lf 14832738445)) (lf 1007667)) (node (node (lf 102814874558611) (lf 756690508969213980) (lf 102814874558611) (lf 102814874558611)) (node (lf 1515671) (lf 792723702357032996) (lf 1515671) (lf 1515671)) (node (lf 16443482325) (lf 7231970438291049119770) (lf 16443482325) (lf 16443482325)) (lf 2072797))) (node (node (node (lf 11074084997) (lf 3391789) (lf 11074084997) (lf 11074084997)) (node (lf 8191210140077751713934) (lf 1008893185466564638) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 4228341791) (lf 7674476113383164837896) (lf 4228341791) (lf 4228341791)) (node (lf 69825364418591) (lf 7674728343549600366652) (lf 69825364418591) (lf 69825364418591))) (node (node (lf 96216999387271) (lf 3244381) (lf 96216999387271) (lf 96216999387271)) (node (lf 15503532199) (lf 936823494652878856) (lf 15503532199) (lf 15503532199)) (node (lf 8486466157489772093634) (lf 7674485122781442850828) (lf 8486466157489772093634) (lf 8486466157489772093634)) (lf 16443547845)) (node (node (lf 5838675991) (lf 900827139132686376) (lf 5838675991) (lf 5838675991)) (node (lf 11215908654132681343016) (lf 999877190588547086) (lf 11215908654132681343016) (lf 11215908654132681343016)) (node (lf 14966972615) (lf 6493992582353198022670) (lf 14966972615) (lf 14966972615)) (lf 8121131093)) (node (node (lf 33537319477261) (lf 105562780467244) (lf 33537319477261) (lf 33537319477261)) (node (lf 4362543145) (lf 1112510065246175268) (lf 4362543145) (lf 4362543145)) (node (lf 122609976631447) (lf 6936714450018637217824) (lf 122609976631447) (lf 122609976631447)) (lf 17114603713))) (node (node (node (lf 9597689991) (lf 3391803) (lf 9597689991) (lf 9597689991)) (node (lf 106113677910161) (lf 1144031961552699436) (lf 106113677910161) (lf 106113677910161)) (node (lf 35738222010417) (lf 7231817306008113594376) (lf 35738222010417) (lf 35738222010417)) (node (lf 9371954918371161129118) (lf 8191291226307494019142) (lf 9371954918371161129118) (lf 9371954918371161129118))) (node (node (lf 88520417992841) (lf 3285391) (lf 88520417992841) (lf 88520417992841)) (node (lf 92919941079177) (lf 738667312688955404) (lf 92919941079177) (lf 92919941079177)) (node (lf 114912455614601) (lf 7305631306099873546252) (lf 114912455614601) (lf 114912455614601)) (lf 15436906664)) (node (node (lf 31338296188937) (lf 1035935129162006586) (lf 31338296188937) (lf 31338296188937)) (node (lf 1466419) (lf 990876586591281178) (lf 1466419) (lf 1466419)) (node (lf 1008921229322190992) (lf 8191201123528620867598) (lf 1008921229322190992) (lf 1008921229322190992)) (lf 974951)) (node (node (lf 14832378013) (lf 117657408766038) (lf 14832378013) (lf 14832378013)) (node (lf 67624193450011) (lf 990888683031461936) (lf 67624193450011) (lf 67624193450011)) (node (lf 123159665246360) (lf 8191201133424225517600) (lf 123159665246360) (lf 123159665246360)) (lf 3383707))) (node (node (node (lf 9740205152083657170950) (lf 3260741) (lf 9740205152083657170950) (lf 9740205152083657170950)) (node (lf 10699552943005363372067) (lf 135800692301860) (lf 10699552943005363372067) (lf 10699552943005363372067)) (node (lf 12953559217) (lf 7305649318299359805448) (lf 12953559217) (lf 12953559217)) (lf 15101321377)) (node (node (lf 6493974569610265067656) (lf 3219847) (lf 6493974569610265067656) (lf 6493974569610265067656)) (node (lf 12550791331) (lf 1112503466565697548) (lf 12550791331) (lf 12550791331)) (node (lf 12175328519692063621130) (lf 8191147079233580695564) (lf 12175328519692063621130) (lf 12175328519692063621130)) (lf 8523751527)) (node (node (lf 1253513) (lf 1035945575126450262) (lf 1253513) (lf 1253513)) (node (lf 16443187381) (lf 882793492458659872) (lf 16443187381) (lf 16443187381)) (node (lf 1744981) (lf 7674566195271317061658) (lf 1744981) (lf 1744981)) (lf 16980599003)) (node (node (lf 52229017165839) (lf 6420178592157042720796) (lf 52229017165839) (lf 52229017165839)) (node (lf 33539064504365) (lf 999902477677985843) (lf 33539064504365) (lf 33539064504365)) (node (lf 14967070875) (lf 8191147092427720228900) (lf 14967070875) (lf 14967070875)) (lf 3244303)))) (node (node (node (node (lf 1204357) (lf 3440927) (lf 1204357) (lf 1204357)) (node (lf 87421577519247) (lf 1144000075715706908) (lf 87421577519247) (lf 87421577519247)) (node (lf 139101174472885) (lf 1112510068198965328) (lf 139101174472885) (lf 139101174472885)) (node (lf 9298167940976811344028) (lf 8191201142220318539824) (lf 9298167940976811344028) (lf 9298167940976811344028))) (node (node (lf 1206988891270258698) (lf 3375445) (lf 1206988891270258698) (lf 1206988891270258698)) (node (lf 125906229469349) (lf 1112479277041090568) (lf 125906229469349) (lf 125906229469349)) (node (lf 8412670172896167502018) (lf 8117459179931387346952) (lf 8412670172896167502018) (lf 8412670172896167502018)) (lf 1035953273856082082)) (node (node (lf 12147957893) (lf 878297595318222876) (lf 12147957893) (lf 12147957893)) (node (lf 11745419407) (lf 1112496869630050318) (lf 11745419407) (lf 11745419407)) (node (lf 6376005711) (lf 7305604285601620901902) (lf 6376005711) (lf 6376005711)) (lf 2056437)) (node (node (lf 837756402579759250) (lf 85771571560476) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 1466519) (lf 1112492473059868708) (lf 1466519) (lf 1466519)) (node (lf 52232641372183) (lf 8191201130125690634266) (lf 52232641372183) (lf 52232641372183)) (lf 16980549821))) (node (node (node (lf 13221601413) (lf 3260721) (lf 13221601413) (lf 13221601413)) (node (lf 35736342749209) (lf 864786790262095916) (lf 35736342749209) (lf 35736342749209)) (node (lf 8523341855) (lf 5903597689503081414664) (lf 8523341855) (lf 8523341855)) (node (lf 105785658228184424395685918) (lf 8117459208518689669180) (lf 105785658228184424395685918) (lf 105785658228184424395685918))) (node (node (lf 96217938911367) (lf 3162463) (lf 96217938911367) (lf 96217938911367)) (node (lf 15503581351) (lf 990866690986631176) (lf 15503581351) (lf 15503581351)) (node (lf 8486466157489704943750) (lf 6051225687487578062860) (lf 8486466157489704943750) (lf 8486466157489704943750)) (lf 6913024071)) (node (node (lf 10268893331) (lf 109964249595948) (lf 10268893331) (lf 10268893331)) (node (lf 11216124835161333678120) (lf 1112477079225761818) (lf 11216124835161333678120) (lf 11216124835161333678120)) (node (lf 1712209) (lf 8117306060842591354894) (lf 1712209) (lf 1712209)) (lf 8389566517)) (node (node (lf 10805813403) (lf 9664593964) (lf 10805813403) (lf 10805813403)) (node (lf 8120639529) (lf 846773494955343920) (lf 8120639529) (lf 8120639529)) (node (lf 15101255893) (lf 8117306070738196004896) (lf 15101255893) (lf 15101255893)) (lf 139654889996480))) (node (node (node (lf 10134610055) (lf 3195197) (lf 10134610055) (lf 10134610055)) (node (lf 106113677893777) (lf 8265006131814288850990) (lf 106113677893777) (lf 106113677893777)) (node (lf 11806208975238779568160) (lf 8191047997842755108872) (lf 11806208975238779568160) (lf 11806208975238779568160)) (lf 53332690051153)) (node (node (lf 114909770817679) (lf 3391859) (lf 114909770817679) (lf 114909770817679)) (node (lf 11342766217) (lf 1112485874379390988) (lf 11342766217) (lf 11342766217)) (node (lf 14027399365) (lf 6493992581253686394892) (lf 14027399365) (lf 14027399365)) (lf 15302459560)) (node (node (lf 10330428900450345598984) (lf 954873085252239432) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 417811) (lf 1112511164086730778) (lf 417811) (lf 417811)) (node (lf 5839167571) (lf 8191237152325639897102) (lf 5839167571) (lf 5839167571)) (lf 2023639)) (node (node (lf 12684861581) (lf 1144039659342381156) (lf 12684861581) (lf 12684861581)) (node (lf 105016045559963) (lf 1112511165563125808) (lf 105016045559963) (lf 105016045559963)) (node (lf 6241869907) (lf 8191237162221244547104) (lf 6241869907) (lf 6241869907)) (lf 3211529))) (node (node (node (lf 110512261111943) (lf 3211591) (lf 110512261111943) (lf 110512261111943)) (node (lf 1368227) (lf 135804450734131) (lf 1368227) (lf 1368227)) (node (lf 12953526433) (lf 6936768480020026228744) (lf 12953526433) (lf 12953526433)) (lf 15101305041)) (node (node (lf 7674638256168252850312) (lf 3441021) (lf 7674638256168252850312) (lf 7674638256168252850312)) (node (lf 1523874) (lf 999876091076919308) (lf 1523874) (lf 1523874)) (node (lf 1695939) (lf 8117414146134136815628) (lf 1695939) (lf 1695939)) (lf 8523702375)) (node (node (lf 12416458905) (lf 123152819290123) (lf 12416458905) (lf 12416458905)) (node (lf 9002857885867424759972) (lf 891800695136108576) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 1531287650685304900) (lf 6936714446720102334490) (lf 1531287650685304900) (lf 1531287650685304900)) (lf 1144052860663316666)) (node (node (lf 52228882915343) (lf 7379454319987958022172) (lf 52228882915343) (lf 52228882915343)) (node (lf 68723839311925) (lf 1112497972765573188) (lf 68723839311925) (lf 68723839311925)) (node (lf 1810525) (lf 8117414159328276348964) (lf 1810525) (lf 1810525)) (lf 3358995)))) (node (node (node (node (lf 1335431) (lf 3326241) (lf 1335431) (lf 1335431)) (node (lf 122608365592731) (lf 900806791724892190) (lf 122608365592731) (lf 122608365592731)) (node (lf 1135012671898730676) (lf 5239505895649074839560) (lf 1135012671898730676) (lf 1135012671898730676)) (node (lf 1826911) (lf 8191237171017337569328) (lf 1826911) (lf 1826911))) (node (node (lf 112160656195725) (lf 3539285) (lf 112160656195725) (lf 112160656195725)) (node (lf 8412526037914533249156) (lf 846775145363636232) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 8412670172895966150788) (lf 8191345235418162102280) (lf 8412670172895966150788) (lf 8412670172895966150788)) (lf 1603345245797105700)) (node (node (lf 810733705035399300) (lf 1035935127148740636) (lf 810733705035399300) (lf 810733705035399300)) (node (lf 26941189365801) (lf 936826793187762190) (lf 26941189365801) (lf 26941189365801)) (node (lf 647239) (lf 6051252710184853962766) (lf 647239) (lf 647239)) (lf 2023603)) (node (node (lf 981886983952621714) (lf 92368640770088) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 1368215) (lf 1112496871106445348) (lf 1368215) (lf 1368215)) (node (lf 12618104422856248573974) (lf 8191237158922709663770) (lf 12618104422856248573974) (lf 12618104422856248573974)) (lf 8523604031))) (node (node (node (lf 1105927) (lf 3522869) (lf 1105927) (lf 1105927)) (node (lf 53330676293657) (lf 900822184887795756) (lf 53330676293657) (lf 53330676293657)) (node (lf 17114341567) (lf 7305550239107557474312) (lf 17114341567) (lf 17114341567)) (node (lf 140202833862871) (lf 8191345264005464424508) (lf 140202833862871) (lf 140202833862871))) (node (node (lf 927828394321764486) (lf 3342687) (lf 927828394321764486) (lf 927828394321764486)) (node (lf 22542605918217) (lf 999873892053663752) (lf 22542605918217) (lf 22542605918217)) (node (lf 44535120453641) (lf 7305604284502109274124) (lf 44535120453641) (lf 44535120453641)) (lf 15504007335)) (node (node (lf 10671546515) (lf 1035935128356700206) (lf 10671546515) (lf 10671546515)) (node (lf 106114751783057) (lf 1112485875318915098) (lf 106114751783057) (lf 106114751783057)) (node (lf 1513271052884099144) (lf 7305703364793423233038) (lf 1513271052884099144) (lf 1513271052884099144)) (lf 16980549845)) (node (node (lf 10537361549) (lf 864786795630952494) (lf 10537361549) (lf 10537361549)) (node (lf 12416622745) (lf 1112496871911751728) (lf 12416622745) (lf 12416622745)) (node (lf 15101239497) (lf 7305703374689027883040) (lf 15101239497) (lf 15101239497)) (lf 3162371))) (node (node (node (lf 13356032135) (lf 3375425) (lf 13356032135) (lf 13356032135)) (node (lf 123708011454609) (lf 1008916275210747976) (lf 123708011454609) (lf 123708011454609)) (node (lf 12953575613) (lf 7231844327605877866504) (lf 12953575613) (lf 12953575613)) (lf 15101321437)) (node (node (lf 114908697043081) (lf 3539315) (lf 114908697043081) (lf 114908697043081)) (node (lf 101716168319113) (lf 882782500765073420) (lf 101716168319113) (lf 101716168319113)) (node (lf 13490495625) (lf 7674584201973245181964) (lf 13490495625) (lf 13490495625)) (lf 16913301708)) (node (node (lf 1253527) (lf 109964249923656) (lf 1253527) (lf 1253527)) (node (lf 1466515) (lf 1112479278651703328) (lf 1466515) (lf 1466515)) (node (lf 102157552558725185994768402) (lf 8117504219226196017166) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (lf 8523849851)) (node (node (lf 8117414157133615939724) (lf 702645107706527768) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 12819325083) (lf 1112496872717058108) (lf 12819325083) (lf 12819325083)) (node (lf 6376087579) (lf 8117504229121800667168) (lf 6376087579) (lf 6376087579)) (lf 3178765))) (node (node (node (lf 6198790635083801870468) (lf 3342663) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 55528088969251) (lf 1112466082901360648) (lf 55528088969251) (lf 55528088969251)) (node (lf 581699) (lf 8117360100739585015816) (lf 581699) (lf 581699)) (lf 15101206689)) (node (node (lf 5570256915) (lf 3506559) (lf 5570256915) (lf 5570256915)) (node (lf 33538393350157) (lf 720654009127665678) (lf 33538393350157) (lf 33538393350157)) (node (lf 14027432133) (lf 8117450174931155845132) (lf 14027432133) (lf 14027432133)) (lf 13503584177088205996110)) (node (node (lf 50029859676187) (lf 126456924405862) (lf 50029859676187) (lf 50029859676187)) (node (lf 417831) (lf 936836691409895456) (lf 417831) (lf 417831)) (node (lf 14832804051) (lf 8117306067439661121562) (lf 14832804051) (lf 14832804051)) (lf 1711436586065756220)) (node (node (lf 86441664369572614550798358) (lf 900805692213264412) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 68723570745373) (lf 990899678147739716) (lf 68723570745373) (lf 68723570745373)) (node (lf 51133398294557) (lf 8117450188125295378468) (lf 51133398294557) (lf 51133398294557)) (lf 3375385))))) (node (node (node (node (node (lf 155655) (lf 3162395) (lf 155655) (lf 155655)) (node (lf 105014166282395) (lf 6641611578635998052380) (lf 105014166282395) (lf 105014166282395)) (node (lf 95509714830349899516968988) (lf 936857582130823238) (lf 95509714830349899516968988) (lf 95509714830349899516968988)) (node (lf 12839492374438441861204) (lf 8117504231320823922724) (lf 12839492374438441861204) (lf 12839492374438441861204))) (node (node (lf 7379454317793767399556) (lf 3342667) (lf 7379454317793767399556) (lf 7379454317793767399556)) (node (lf 55528894341157) (lf 1112473779482869768) (lf 55528894341157) (lf 55528894341157)) (node (lf 1728707) (lf 8117414143935113560072) (lf 1728707) (lf 1728707)) (lf 7181475939)) (node (node (lf 10403111059) (lf 107214061830190) (lf 10403111059) (lf 10403111059)) (node (lf 3154436111) (lf 738668412200583182) (lf 3154436111) (lf 3154436111)) (node (lf 1679557) (lf 8117504218126684389388) (lf 1679557) (lf 1679557)) (lf 958515)) (node (node (lf 85232590957988797898440714) (lf 1008889889079164952) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (node (lf 1515699) (lf 999887084515123232) (lf 1515699) (lf 1515699)) (node (lf 1745093) (lf 7674638252865355120666) (lf 1745093) (lf 1745093)) (lf 2072821))) (node (node (node (lf 873787397950718084) (lf 3309861) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 8191210140627843104918) (lf 8264925058224903012382) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 4362592303) (lf 6936606350433440595976) (lf 4362592303) (lf 4362592303)) (node (lf 69825498701855) (lf 8191291214212866113584) (lf 69825498701855) (lf 69825498701855))) (node (node (lf 9961593105863866925062) (lf 3539287) (lf 9961593105863866925062) (lf 9961593105863866925062)) (node (lf 6912548903) (lf 891787497708085256) (lf 6912548903) (lf 6912548903)) (node (lf 98531217785703672605851654) (lf 6936615359831718608908) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (lf 1876165)) (node (node (lf 954862087519273092) (lf 963877533244899358) (lf 954862087519273092) (lf 954862087519273092)) (node (lf 62125695672361) (lf 990890333842407438) (lf 62125695672361) (lf 62125695672361)) (node (lf 14027448519) (lf 7674566188674247294990) (lf 14027448519) (lf 14027448519)) (lf 1859763)) (node (node (lf 33537051025421) (lf 95667175669804) (lf 33537051025421) (lf 33537051025421)) (node (lf 4362543157) (lf 1112503468176310308) (lf 4362543157) (lf 4362543157)) (node (lf 14967038103) (lf 8191291202118238208026) (lf 14967038103) (lf 14967038103)) (lf 1148555360443547838))) (node (node (node (lf 2617368583) (lf 3506487) (lf 2617368583) (lf 2617368583)) (node (lf 88521357631633) (lf 1144024264971190316) (lf 88521357631633) (lf 88521357631633)) (node (lf 17114325167) (lf 6051225685288554807304) (lf 17114325167) (lf 17114325167)) (node (lf 9371954918371161194702) (lf 8191291225207982391364) (lf 9371954918371161194702) (lf 9371954918371161194702))) (node (node (lf 88520417992845) (lf 3506533) (lf 88520417992845) (lf 88520417992845)) (node (lf 31339370061833) (lf 806232303625043980) (lf 31339370061833) (lf 31339370061833)) (node (lf 110514274869385) (lf 6493974566855176880140) (lf 110514274869385) (lf 110514274869385)) (lf 15503794345)) (node (node (lf 7895918115861830975622) (lf 1035935128759353396) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 105564995960976) (lf 936833390257528858) (lf 105564995960976) (lf 105564995960976)) (node (lf 1008921229322191048) (lf 7305757407988951777294) (lf 1008921229322191048) (lf 1008921229322191048)) (lf 2023543)) (node (node (lf 121508719730843) (lf 1008916277358231624) (lf 121508719730843) (lf 121508719730843)) (node (lf 1531963) (lf 936845487502917680) (lf 1531963) (lf 1531963)) (node (lf 1008923978503880856) (lf 7305757417884556427296) (lf 1008923978503880856) (lf 1008923978503880856)) (lf 3514795))) (node (node (node (lf 1188972293469052934) (lf 3178821) (lf 1188972293469052934) (lf 1188972293469052934)) (node (lf 8265006124671624741008) (lf 135799215906830) (lf 8265006124671624741008) (lf 8265006124671624741008)) (node (lf 106115557171361) (lf 6493992579054663139336) (lf 106115557171361) (lf 106115557171361)) (lf 1843423)) (node (node (lf 114909770817673) (lf 3506553) (lf 114909770817673) (lf 114909770817673)) (node (lf 11879653513) (lf 936825693676134412) (lf 11879653513) (lf 11879653513)) (node (lf 745551) (lf 7305703363693911605260) (lf 745551) (lf 745551)) (lf 7584178279)) (node (node (lf 12416458905) (lf 1035944475614822484) (lf 12416458905) (lf 12416458905)) (node (lf 103916265447589) (lf 846775146974248992) (lf 103916265447589) (lf 103916265447589)) (node (lf 14430134419) (lf 6936696432321592819738) (lf 14430134419) (lf 14430134419)) (lf 8523833403)) (node (node (lf 18144022421519) (lf 837753101628162072) (lf 18144022421519) (lf 18144022421519)) (node (lf 35738222026805) (lf 1112503469786923068) (lf 35738222026805) (lf 35738222026805)) (node (lf 14832853147) (lf 7305703376888051138596) (lf 14832853147) (lf 14832853147)) (lf 3326221)))) (node (node (node (node (lf 548883) (lf 3326235) (lf 548883) (lf 548883)) (node (lf 105014166282383) (lf 900805694897848348) (lf 105014166282383) (lf 105014166282383)) (node (lf 103916399665309) (lf 999907975236206643) (lf 103916399665309) (lf 103916399665309)) (node (lf 12839492374438441811996) (lf 7305757426680649449520) (lf 12839492374438441811996) (lf 12839492374438441811996))) (node (node (lf 1155085) (lf 3293521) (lf 1155085) (lf 1155085)) (node (lf 10773348927599370608674) (lf 738665109102297096) (lf 10773348927599370608674) (lf 10773348927599370608674)) (node (lf 1459212463588810818) (lf 8117450172732132589576) (lf 1459212463588810818) (lf 1459212463588810818)) (lf 15504023779)) (node (node (lf 12147990675) (lf 139651064135806) (lf 12147990675) (lf 12147990675)) (node (lf 11879702671) (lf 846775145766289422) (lf 11879702671) (lf 11879702671)) (node (lf 1679501) (lf 6051225688587089690638) (lf 1679501) (lf 1679501)) (lf 679987)) (node (node (lf 120409073885339) (lf 85771571003420) (lf 120409073885339) (lf 120409073885339)) (node (lf 2023609) (lf 846766893926080548) (lf 2023609) (lf 2023609)) (node (lf 16443416773) (lf 7305757414586021543962) (lf 16443416773) (lf 16443416773)) (lf 2072765))) (node (node (node (lf 13221568645) (lf 3178801) (lf 13221568645) (lf 13221568645)) (node (lf 1318945) (lf 864783491727196200) (lf 1318945) (lf 1318945)) (node (lf 8523341883) (lf 8117197971152999383048) (lf 8523341883) (lf 8523341883)) (node (lf 105785658228184424664186958) (lf 8117450201319434911804) (lf 105785658228184424664186958) (lf 105785658228184424664186958))) (node (node (lf 96217938927759) (lf 3277149) (lf 96217938927759) (lf 96217938927759)) (node (lf 11745419427) (lf 936847137911209992) (lf 11745419427) (lf 11745419427)) (node (lf 7896134315035445444742) (lf 8117206980551277395980) (lf 7896134315035445444742) (lf 7896134315035445444742)) (lf 16443547813)) (node (node (lf 2080563219) (lf 95660598984715) (lf 2080563219) (lf 2080563219)) (node (lf 91882494649641645491191848) (lf 720660606197432346) (lf 91882494649641645491191848) (lf 91882494649641645491191848)) (node (lf 13893165199) (lf 6936714440123032567822) (lf 13893165199) (lf 13893165199)) (lf 8121131061)) (node (node (lf 51129505521677) (lf 109960827043884) (lf 51129505521677) (lf 51129505521677)) (node (lf 4362543129) (lf 999889283538378788) (lf 4362543129) (lf 4362543129)) (node (lf 118211661586583) (lf 7231862355198526914592) (lf 118211661586583) (lf 118211661586583)) (lf 16980385985))) (node (node (node (lf 10134560903) (lf 3440955) (lf 10134560903) (lf 10134560903)) (node (lf 123705863954577) (lf 1144037459110920236) (lf 123705863954577) (lf 123705863954577)) (node (lf 35738221944865) (lf 7305604282303086018568) (lf 35738221944865) (lf 35738221944865)) (node (lf 9371954918370892693662) (lf 8191345269503022563398) (lf 9371954918370892693662) (lf 9371954918370892693662))) (node (node (lf 97316511015049) (lf 3309935) (lf 97316511015049) (lf 97316511015049)) (node (lf 11342766245) (lf 1112479277309526028) (lf 11342766245) (lf 11342766245)) (node (lf 1646791) (lf 7674566187574735667212) (lf 1646791) (lf 1646791)) (lf 126459139653800)) (node (node (lf 1261025489527685128) (lf 1135014320964337722) (lf 1261025489527685128) (lf 1261025489527685128)) (node (lf 434227) (lf 1112510064575086618) (lf 434227) (lf 434227)) (node (lf 1008921229322158224) (lf 7305793436785970806798) (lf 1008921229322158224) (lf 1008921229322158224)) (lf 974935)) (node (node (lf 103914654638221) (lf 123154966904928) (lf 103914654638221) (lf 103914654638221)) (node (lf 11585104751533025091634) (lf 1112510066051481648) (lf 11585104751533025091634) (lf 11585104751533025091634)) (node (lf 123159531028632) (lf 7305793446681575456800) (lf 123159531028632) (lf 123159531028632)) (lf 3424519))) (node (node (node (lf 1188989886728962057) (lf 3293509) (lf 1188989886728962057) (lf 1188989886728962057)) (node (lf 11208532131) (lf 98417297514532) (lf 11208532131) (lf 11208532131)) (node (lf 12953559201) (lf 7674584199774221926408) (lf 12953559201) (lf 12953559201)) (lf 15101305041)) (node (node (lf 7674566190327676371080) (lf 3375485) (lf 7674566190327676371080) (lf 7674566190327676371080)) (node (lf 12483674274) (lf 990890333708189708) (lf 12483674274) (lf 12483674274)) (node (lf 1695949) (lf 7231970430594467725324) (lf 1695949) (lf 1695949)) (lf 7584145455)) (node (node (lf 1515673) (lf 117660831318102) (lf 1515673) (lf 1515673)) (node (lf 12685058213) (lf 882793495881351200) (lf 12685058213) (lf 12685058213)) (node (lf 51132995625029) (lf 8117288053041151606810) (lf 51132995625029) (lf 51132995625029)) (lf 16980598971)) (node (node (lf 52231030448159) (lf 8486213928416270598172) (lf 52231030448159) (lf 52231030448159)) (node (lf 68723570860085) (lf 999902483382517820) (lf 68723570860085) (lf 68723570860085)) (node (lf 14698569883) (lf 7231970443788607258660) (lf 14698569883) (lf 14698569883)) (lf 3260687)))) (node (node (node (node (lf 1335429) (lf 3178785) (lf 1335429) (lf 1335429)) (node (lf 122606218076311) (lf 8264898036627138740254) (lf 122606218076311) (lf 122606218076311)) (node (lf 139101174472861) (lf 999913478498795600) (lf 139101174472861) (lf 139101174472861)) (node (lf 9298167940976811278492) (lf 7305793455477668479024) (lf 9298167940976811278492) (lf 9298167940976811278492))) (node (node (lf 85771571798148) (lf 3391829) (lf 85771571798148) (lf 85771571798148)) (node (lf 810740302977712260) (lf 792708304630841352) (lf 810740302977712260) (lf 810740302977712260)) (node (lf 7822338331541218279556) (lf 8191246156226359771144) (lf 7822338331541218279556) (lf 7822338331541218279556)) (lf 1876069)) (node (node (lf 14295670937) (lf 900827138327379996) (lf 14295670937) (lf 14295670937)) (node (lf 12819226767) (lf 891790796242968590) (lf 12819226767) (lf 12819226767)) (node (lf 663631) (lf 7674539167076483022862) (lf 663631) (lf 663631)) (lf 2007251)) (node (node (lf 981871590655615122) (lf 86871082631198) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 1564839) (lf 882795691481915428) (lf 1564839) (lf 1564839)) (node (lf 12618104422856248672326) (lf 7305793443383040573466) (lf 12618104422856248672326) (lf 12618104422856248672326)) (lf 16980353213))) (node (node (node (lf 1351813) (lf 3309873) (lf 1351813) (lf 1351813)) (node (lf 53328528793625) (lf 1008901980485435436) (lf 53328528793625) (lf 53328528793625)) (node (lf 12953575611) (lf 6493893499862860808200) (lf 12953575611) (lf 12953575611)) (node (lf 105785658223678075989245982) (lf 8191246184813662093372) (lf 105785658223678075989245982) (lf 105785658223678075989245982))) (node (node (lf 113811198697607) (lf 3211615) (lf 113811198697607) (lf 113811198697607)) (node (lf 15503515783) (lf 990890333439754248) (lf 15503515783) (lf 15503515783)) (node (lf 1646665) (lf 6493947545257412608012) (lf 1646665) (lf 1646665)) (lf 6912794663)) (node (node (lf 10671562903) (lf 7516553227) (lf 10671562903) (lf 10671562903)) (node (lf 11216124835161333661736) (lf 738675004706947098) (lf 11216124835161333661736) (lf 11216124835161333661736)) (node (lf 62128917192777) (lf 8191093037137563779086) (lf 62128917192777) (lf 62128917192777)) (lf 7852564565)) (node (node (lf 88521223397517) (lf 9664659500) (lf 88521223397517) (lf 88521223397517)) (node (lf 8120639513) (lf 1112492473865175088) (lf 8120639513) (lf 8120639513)) (node (lf 14430150857) (lf 8191093047033168429088) (lf 14430150857) (lf 14430150857)) (lf 139654889996480))) (node (node (node (lf 11208351879) (lf 3277117) (lf 11208351879) (lf 11208351879)) (node (lf 123705863938193) (lf 1008901981559586862) (lf 123705863938193) (lf 123705863938193)) (node (lf 11806208975238511067168) (lf 6051252706886319079432) (lf 11806208975238511067168) (lf 11806208975238511067168)) (lf 53332690051105)) (node (node (lf 114910844559503) (lf 3424627) (lf 114910844559503) (lf 114910844559503)) (node (lf 101716705222821) (lf 1112492471449255948) (lf 101716705222821) (lf 101716705222821)) (node (lf 14027399365) (lf 6936714439023520940044) (lf 14027399365) (lf 14027399365)) (lf 876643)) (node (node (lf 1261038684137005064) (lf 963880284506996808) (lf 1261038684137005064) (lf 1261038684137005064)) (node (lf 1482931) (lf 738678303241830432) (lf 1482931) (lf 1482931)) (node (lf 5704933395) (lf 7674737325460087685134) (lf 5704933395) (lf 5704933395)) (lf 206716307161204)) (node (node (lf 14832345229) (lf 126453501788262) (lf 14832345229) (lf 14832345229)) (node (lf 12685107355) (lf 882808885621522483) (lf 12685107355) (lf 12685107355)) (node (lf 8255152219) (lf 7674737335355692335136) (lf 8255152219) (lf 8255152219)) (lf 3227913))) (node (node (node (lf 92918464454789) (lf 3227975) (lf 92918464454789) (lf 92918464454789)) (node (lf 1859747) (lf 135804584968243) (lf 1859747) (lf 1859747)) (node (lf 12953460897) (lf 7231916385199915925512) (lf 12953460897) (lf 12953460897)) (lf 123709890896033)) (node (node (lf 7674638256168252833928) (lf 3539325) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 12483674274) (lf 1112511163147206668) (lf 12483674274) (lf 12483674274)) (node (lf 1794255) (lf 8191201122429109239820) (lf 1794255) (lf 1794255)) (lf 7181492271)) (node (node (lf 12416393353) (lf 1135030264486920288) (lf 12416393353) (lf 12416393353)) (node (lf 466995) (lf 1112497970349654048) (lf 466995) (lf 466995)) (node (lf 14832804051) (lf 7231862351899992031258) (lf 14832804051) (lf 14832804051)) (lf 2072701)) (node (node (lf 52228882882575) (lf 783712100156801052) (lf 52228882882575) (lf 52228882882575)) (node (lf 68723839311917) (lf 936856486645727300) (lf 68723839311917) (lf 68723839311917)) (node (lf 53332555817045) (lf 8191201135623248773156) (lf 53332555817045) (lf 53332555817045)) (lf 3391763)))) (node (node (node (node (lf 1597575) (lf 3457315) (lf 1597575) (lf 1597575)) (node (lf 122606218043535) (lf 954849988058644510) (lf 122606218043535) (lf 122606218043535)) (node (lf 1135012671898730652) (lf 5682227753418909384712) (lf 1135012671898730652) (lf 1135012671898730652)) (node (lf 53332690034775) (lf 7674737344151785357360) (lf 53332690034775) (lf 53332690034775))) (node (node (lf 112160656171140) (lf 3359063) (lf 112160656171140) (lf 112160656171140)) (node (lf 1026919682161262724) (lf 1112492471180820488) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 1630279) (lf 5682236762817187397644) (lf 1630279) (lf 1630279)) (lf 1876195)) (node (node (lf 954848893111255172) (lf 107212853608476) (lf 954848893111255172) (lf 954848893111255172)) (node (lf 62125695688749) (lf 936847138313863182) (lf 62125695688749) (lf 62125695688749)) (node (lf 5302181903) (lf 6493974567954688507918) (lf 5302181903) (lf 5302181903)) (lf 2056419)) (node (node (lf 1286173) (lf 783718703803252776) (lf 1286173) (lf 1286173)) (node (lf 2023591) (lf 891802890870874148) (lf 2023591) (lf 2023591)) (node (lf 14967038163) (lf 7674737332057157451802) (lf 14967038163) (lf 14967038163)) (lf 14093884496544902398014))) (node (node (node (lf 1006706695) (lf 3359031) (lf 1006706695) (lf 1006706695)) (node (lf 10625612834976808796184) (lf 102262098051116) (lf 10625612834976808796184) (lf 10625612834976808796184)) (node (lf 12819325103) (lf 7674485120582419595272) (lf 12819325103) (lf 12819325103)) (node (lf 123710025162911) (lf 7674737355146901635140) (lf 123710025162911) (lf 123710025162911))) (node (node (lf 927837190414786694) (lf 3514795) (lf 927837190414786694) (lf 927837190414786694)) (node (lf 26940786663433) (lf 1112511162878771208) (lf 26940786663433) (lf 26940786663433)) (node (lf 44535120437257) (lf 7674539165976971395084) (lf 44535120437257) (lf 44535120437257)) (lf 15503777959)) (node (node (lf 14429642899) (lf 107214061568046) (lf 14429642899) (lf 14429642899)) (node (lf 106114751733905) (lf 846761396367941658) (lf 106114751733905) (lf 106114751733905)) (node (lf 1513271053890756686) (lf 7674638246268285353998) (lf 1513271053890756686) (lf 1513271053890756686)) (lf 16980549813)) (node (node (lf 12684861595) (lf 95667176210478) (lf 12684861595) (lf 12684861595)) (node (lf 12953526441) (lf 891809487940640816) (lf 12953526441) (lf 12953526441)) (node (lf 15101239449) (lf 7674638256163890004000) (lf 15101239449) (lf 15101239449)) (lf 3195139))) (node (node (node (lf 7305658333200028598407) (lf 3408193) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 7084274890716363292816) (lf 1008923971792142422) (lf 7084274890716363292816) (lf 7084274890716363292816)) (node (lf 106115691323553) (lf 7305631303900850290696) (lf 106115691323553) (lf 106115691323553)) (lf 123710025212113)) (node (node (lf 97317584773261) (lf 3252619) (lf 97317584773261) (lf 97317584773261)) (node (lf 12416524453) (lf 1112496869495832588) (lf 12416524453) (lf 12416524453)) (node (lf 1712329) (lf 8117306059743079727116) (lf 1712329) (lf 1712329)) (lf 2064612)) (node (node (lf 88520954929289) (lf 109964249989192) (lf 88520954929289) (lf 88520954929289)) (node (lf 1482805) (lf 792721498770374688) (lf 1482805) (lf 1482805)) (node (lf 14430150867) (lf 8191291195521168441358) (lf 14430150867) (lf 14430150867)) (lf 8389615723)) (node (node (lf 1302559) (lf 711652306961285144) (lf 1302559) (lf 1302559)) (node (lf 16845889723) (lf 891816085010481203) (lf 16845889723) (lf 16845889723)) (node (lf 8255135771) (lf 8191291205416773091360) (lf 8255135771) (lf 8255135771)) (lf 3195149))) (node (node (node (lf 7379382255801213173892) (lf 3408201) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 55528357404707) (lf 639585917299965960) (lf 55528357404707) (lf 55528357404707)) (node (lf 680003) (lf 8191147077034557440008) (lf 680003) (lf 680003)) (lf 1843361)) (node (node (lf 10109185075051814371347) (lf 126456924258315) (lf 10109185075051814371347) (lf 10109185075051814371347)) (node (lf 33538124849165) (lf 806232303759261710) (lf 33538124849165) (lf 33538124849165)) (node (lf 14832771277) (lf 8191237151226128269324) (lf 14832771277) (lf 14832771277)) (lf 13503521123394619293742)) (node (node (lf 32437673615379) (lf 1135033563021803622) (lf 32437673615379) (lf 32437673615379)) (node (lf 417815) (lf 1112503467907874848) (lf 417815) (lf 417815)) (node (lf 14832804037) (lf 8191093043734633545754) (lf 14832804037) (lf 14832804037)) (lf 2072827)) (node (node (lf 86441664369572614550765582) (lf 1008892084880769052) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (node (lf 95507501207548606221221916) (lf 1112510067393658948) (lf 95507501207548606221221916) (lf 95507501207548606221221916)) (node (lf 68725987057749) (lf 8191237164420267802660) (lf 68725987057749) (lf 68725987057749)) (lf 3408153))))) (node (node (node (node (node (lf 286727) (lf 3195163) (lf 286727) (lf 286727)) (node (lf 122606352326811) (lf 9371729701549977747484) (lf 122606352326811) (lf 122606352326811)) (node (lf 106115557187765) (lf 1112503470458011718) (lf 106115557187765) (lf 106115557187765)) (node (lf 12839366271999406669852) (lf 8191291207615796346916) (lf 12839366271999406669852) (lf 12839366271999406669852))) (node (node (lf 106507) (lf 3178833) (lf 106507) (lf 106507)) (node (lf 10773132750418941878306) (lf 720650710592782344) (lf 10773132750418941878306) (lf 10773132750418941878306)) (node (lf 1859779) (lf 8191201120230085984264) (lf 1859779) (lf 1859779)) (lf 6778806307)) (node (node (lf 14161207443) (lf 109960827043851) (lf 14161207443) (lf 14161207443)) (node (lf 4228243471) (lf 1112479277443743758) (lf 4228243471) (lf 4228243471)) (node (lf 13758931085) (lf 8191291194421656813580) (lf 13758931085) (lf 13758931085)) (lf 974931)) (node (node (lf 85232590957989897410068490) (lf 83572548304920) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 1564857) (lf 1112511164489383968) (lf 1564857) (lf 1564857)) (node (lf 2007253) (lf 8117360110635189665818) (lf 2007253) (lf 2007253)) (lf 16980549853))) (node (node (node (lf 9463472261) (lf 3375401) (lf 9463472261) (lf 9463472261)) (node (lf 8191210140627843104910) (lf 8265006123018195828766) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 4362592287) (lf 7231754255613330292744) (lf 4362592287) (lf 4362592287)) (node (lf 69825364451415) (lf 8191345257408394657840) (lf 69825364451415) (lf 69825364451415))) (node (node (lf 9961593105864873598986) (lf 3178845) (lf 9961593105864873598986) (lf 9961593105864873598986)) (node (lf 6912532515) (lf 891811141637423112) (lf 6912532515) (lf 6912532515)) (node (lf 98531217821732469624815622) (lf 7231763265011608305676) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (lf 1876133)) (node (node (lf 1677910035) (lf 1008913529518686238) (lf 1677910035) (lf 1677910035)) (node (lf 62126769446957) (lf 1112510063769780238) (lf 62126769446957) (lf 62126769446957)) (node (lf 14966989007) (lf 8117288046444081840142) (lf 14966989007) (lf 14966989007)) (lf 9224480056518695862450)) (node (node (lf 51129237069837) (lf 98965710602284) (lf 51129237069837) (lf 51129237069837)) (node (lf 3825639449) (lf 990882084149420068) (lf 3825639449) (lf 3825639449)) (node (lf 14430036119) (lf 8191345245313766752282) (lf 14430036119) (lf 14430036119)) (lf 17114833121))) (node (node (node (lf 4764852231) (lf 3522871) (lf 4764852231) (lf 4764852231)) (node (lf 106113677910173) (lf 1008923970718318636) (lf 106113677910173) (lf 106113677910173)) (node (lf 17114325151) (lf 6493947543058389352456) (lf 17114325151) (lf 17114325151)) (node (lf 8265145767599913156766) (lf 8191345268403510935620) (lf 8265145767599913156766) (lf 8265145767599913156766))) (node (node (lf 97316511015053) (lf 3539301) (lf 97316511015053) (lf 97316511015053)) (node (lf 10920724719606218145828) (lf 1112477078286237708) (lf 10920724719606218145828) (lf 10920724719606218145828)) (node (lf 14027399367) (lf 6936696424625011425292) (lf 14027399367) (lf 14027399367)) (lf 15369576617)) (node (node (lf 1253401) (lf 1135014320561684532) (lf 1253401) (lf 1253401)) (node (lf 864788446912512144) (lf 936847139119169562) (lf 864788446912512144) (lf 864788446912512144)) (node (lf 8265082710607389065360) (lf 7674692289463813898254) (lf 8265082710607389065360) (lf 8265082710607389065360)) (lf 991351)) (node (node (lf 10805813389) (lf 109960827371592) (lf 10805813389) (lf 10805813389)) (node (lf 34638710399003) (lf 1112503468981616688) (lf 34638710399003) (lf 34638710399003)) (node (lf 123159665344664) (lf 7674692299359418548256) (lf 123159665344664) (lf 123159665344664)) (lf 3547567))) (node (node (node (lf 1188989885655097350) (lf 3195205) (lf 1188989885655097350) (lf 1188989885655097350)) (node (lf 8265006124671490523280) (lf 135800021213210) (lf 8265006124671490523280) (lf 8265006124671490523280)) (node (lf 12953559225) (lf 6936714436824497684488) (lf 12953559225) (lf 12953559225)) (lf 15101321377)) (node (node (lf 114910844559497) (lf 3539321) (lf 114910844559497) (lf 114910844559497)) (node (lf 12416524425) (lf 936847138179645452) (lf 12416524425) (lf 12416524425)) (node (lf 876623) (lf 7674638245168773726220) (lf 876623) (lf 876623)) (lf 8523751531)) (node (node (lf 1319065) (lf 1135023667417153620) (lf 1319065) (lf 1319065)) (node (lf 12685090997) (lf 846764698862321696) (lf 12685090997) (lf 12685090997)) (node (lf 14698569875) (lf 7231844337501482516506) (lf 14698569875) (lf 14698569875)) (lf 8255266875)) (node (node (lf 52229017165847) (lf 83570937692184) (lf 52229017165847) (lf 52229017165847)) (node (lf 35738222026797) (lf 990895278289027123) (lf 35738222026797) (lf 35738222026797)) (node (lf 14967070931) (lf 7674638258362913259556) (lf 14967070931) (lf 14967070931)) (lf 3162383)))) (node (node (node (node (lf 9518817198302440800262) (lf 3359007) (lf 9518817198302440800262) (lf 9518817198302440800262)) (node (lf 122606352326799) (lf 9371846795140289593372) (lf 122606352326799) (lf 122606352326799)) (node (lf 139100906021045) (lf 990906273405468723) (lf 139100906021045) (lf 139100906021045)) (node (lf 9298167940976811344076) (lf 7674692308155511570480) (lf 9298167940976811344076) (lf 9298167940976811344076))) (node (node (lf 147336437276682) (lf 3342673) (lf 147336437276682) (lf 147336437276682)) (node (lf 10773348927599370633253) (lf 806234502379896840) (lf 10773348927599370633253) (lf 10773348927599370633253)) (node (lf 1459221259681833026) (lf 8191237149027105013768) (lf 1459221259681833026) (lf 1459221259681833026)) (lf 15369789603)) (node (node (lf 14295670931) (lf 900827138058944536) (lf 14295670931) (lf 14295670931)) (node (lf 97318524477583) (lf 1112492471583473678) (lf 97318524477583) (lf 97318524477583)) (node (lf 1695823) (lf 6936669404126758780942) (lf 1695823) (lf 1695823)) (lf 111830139851395718072385586)) (node (node (lf 102815008776339) (lf 837755302262030364) (lf 102815008776339) (lf 102815008776339)) (node (lf 1564851) (lf 846775147242684452) (lf 1564851) (lf 1564851)) (node (lf 1761367) (lf 7674692296060883664922) (lf 1761367) (lf 1761367)) (lf 16980353213))) (node (node (node (lf 1155205) (lf 3211569) (lf 1155205) (lf 1155205)) (node (lf 18144022470681) (lf 7379508369780556333096) (lf 18144022470681) (lf 18144022470681)) (node (lf 4228243487) (lf 8190984947447971807240) (lf 4228243487) (lf 4228243487)) (node (lf 105784551419033653416149022) (lf 8191237177614407335996) (lf 105784551419033653416149022) (lf 105784551419033653416149022))) (node (node (lf 113810124972175) (lf 3293533) (lf 113810124972175) (lf 113810124972175)) (node (lf 15503515811) (lf 936823497270362120) (lf 15503515811) (lf 15503515811)) (node (lf 8486430125394151096454) (lf 8190993956846249820172) (lf 8486430125394151096454) (lf 8486430125394151096454)) (lf 15369543845)) (node (node (lf 5838659603) (lf 107214463729708) (lf 5838659603) (lf 5838659603)) (node (lf 11216124826914795126824) (lf 806232304564568090) (lf 11216124826914795126824) (lf 11216124826914795126824)) (node (lf 14966972559) (lf 7231862345302922264590) (lf 14966972559) (lf 14966972559)) (lf 8389566565)) (node (node (lf 51131384602653) (lf 123154966773804) (lf 51131384602653) (lf 51131384602653)) (node (lf 8120705081) (lf 846773490995847216) (lf 8120705081) (lf 8120705081)) (node (lf 122609976533143) (lf 7305649331493499338784) (lf 122609976533143) (lf 122609976533143)) (lf 17047716064))) (node (node (node (lf 11208302727) (lf 3522875) (lf 11208302727) (lf 11208302727)) (node (lf 88521223381137) (lf 139646433361964) (lf 88521223381137) (lf 88521223381137)) (node (lf 96716463925156082222497824) (lf 7674539163777948139528) (lf 96716463925156082222497824) (lf 96716463925156082222497824)) (node (lf 9371950412022486253726) (lf 8191345275000580702288) (lf 9371950412022486253726) (lf 9371950412022486253726))) (node (node (lf 114908697059465) (lf 3482023) (lf 114908697059465) (lf 114908697059465)) (node (lf 97318121824393) (lf 792710503654096908) (lf 97318121824393) (lf 97318121824393)) (node (lf 13490512009) (lf 8117288045344570212364) (lf 13490512009) (lf 13490512009)) (lf 126459139653800)) (node (node (lf 1261038684137005078) (lf 900827140743299136) (lf 1261038684137005078) (lf 1261038684137005078)) (node (lf 483379) (lf 999883785980239898) (lf 483379) (lf 483379)) (node (lf 1008921229187940496) (lf 7674728318260832927758) (lf 1008921229187940496) (lf 1008921229187940496)) (lf 2089207)) (node (node (lf 121506840682637) (lf 123154966970464) (lf 121506840682637) (lf 121506840682637)) (node (lf 11585104751532957909018) (lf 999895880608145456) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 1794139) (lf 7674728328156437577760) (lf 1794139) (lf 1794139)) (lf 3490055))) (node (node (node (lf 92918464454791) (lf 3342661) (lf 92918464454791) (lf 92918464454791)) (node (lf 1351843) (lf 135801497608240) (lf 1351843) (lf 1351843)) (node (lf 106115288670369) (lf 8117306057544056471560) (lf 106115288670369) (lf 106115288670369)) (lf 1843421)) (node (node (lf 7674638247921714299016) (lf 3391869) (lf 7674638247921714299016) (lf 7674638247921714299016)) (node (lf 1425570) (lf 1112510063635562508) (lf 1425570) (lf 1425570)) (node (lf 1679555) (lf 7305757406889440149516) (lf 1679555) (lf 1679555)) (lf 8523751471)) (node (node (lf 101715631349897) (lf 1144031966183538774) (lf 101715631349897) (lf 101715631349897)) (node (lf 16443220149) (lf 1112496870838009888) (lf 16443220149) (lf 16443220149)) (node (lf 64327672045637) (lf 8191075029336124031002) (lf 64327672045637) (lf 64327672045637)) (lf 17114816699)) (node (node (lf 17044242358287) (lf 711654510547943452) (lf 17044242358287) (lf 17044242358287)) (node (lf 68723570860077) (lf 999902479355985980) (lf 68723570860077) (lf 68723570860077)) (node (lf 16846119067) (lf 7305757420083579682852) (lf 16846119067) (lf 16846119067)) (lf 3293455)))) (node (node (node (node (lf 1597573) (lf 3211553) (lf 1597573) (lf 1597573)) (node (lf 105014032031887) (lf 783713199668428830) (lf 105014032031887) (lf 105014032031887)) (node (lf 139100905971869) (lf 1112511167710609488) (lf 139100905971869) (lf 139100905971869)) (node (lf 9298154428528259072156) (lf 7674728336952530599984) (lf 9298154428528259072156) (lf 9298154428528259072156))) (node (node (lf 918820095555379332) (lf 3473749) (lf 918820095555379332) (lf 918820095555379332)) (node (lf 1026919682362613922) (lf 1112485874110955528) (lf 1026919682362613922) (lf 1026919682362613922)) (node (lf 8412634141899923931268) (lf 8117504215927661133832) (lf 8412634141899923931268) (lf 8412634141899923931268)) (lf 55531981545509)) (node (node (lf 12147990661) (lf 954870333855924252) (lf 12147990661) (lf 12147990661)) (node (lf 855780697969049742) (lf 891811142040076302) (lf 855780697969049742) (lf 855780697969049742)) (node (lf 5436465167) (lf 8117261024846317568014) (lf 5436465167) (lf 5436465167)) (lf 2056439)) (node (node (lf 981886983952629915) (lf 1008893187614048286) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 1564823) (lf 882803944261713956) (lf 1564823) (lf 1564823)) (node (lf 12618104422856248672278) (lf 7674728324857902694426) (lf 12618104422856248672278) (lf 12618104422856248672278)) (lf 2089087))) (node (node (node (lf 1613957) (lf 3375413) (lf 1613957) (lf 1613957)) (node (lf 53330676293663) (lf 95665028186156) (lf 53330676293663) (lf 53330676293663)) (node (lf 12953575599) (lf 6936615357632695353352) (lf 12953575599) (lf 12953575599)) (node (lf 123710025195735) (lf 8117504244514963456060) (lf 123710025195735) (lf 123710025195735))) (node (node (lf 113811198828687) (lf 3277151) (lf 113811198828687) (lf 113811198828687)) (node (lf 1384489) (lf 1112510063367127048) (lf 1384489) (lf 1384489)) (node (lf 44535120453701) (lf 6936669403027247153164) (lf 44535120453701) (lf 44535120453701)) (lf 13208400238163494748198)) (node (node (lf 10268893319) (lf 138551552344108) (lf 10268893319) (lf 10268893319)) (node (lf 106114751783081) (lf 792718200235491354) (lf 106114751783081) (lf 106114751783081)) (node (lf 12396716473473078771784) (lf 6936768483318561112078) (lf 12396716473473078771784) (lf 12396716473473078771784)) (lf 7852433461)) (node (node (lf 103914654638235) (lf 138548129792044) (lf 103914654638235) (lf 103914654638235)) (node (lf 12953526453) (lf 882802288551682096) (lf 12953526453) (lf 12953526453)) (node (lf 15101255881) (lf 6936768493214165762080) (lf 15101255881) (lf 15101255881)) (lf 17047486656))) (node (node (node (lf 13355835527) (lf 3309885) (lf 13355835527) (lf 13355835527)) (node (lf 106113677861009) (lf 1144009971320422446) (lf 106113677861009) (lf 106113677861009)) (node (lf 106115691421873) (lf 6493974564656153624584) (lf 106115691421873) (lf 106115691421873)) (lf 53332689952801)) (node (node (lf 88520417976457) (lf 3473779) (lf 88520417976457) (lf 88520417976457)) (node (lf 97318121808009) (lf 882782497342382092) (lf 97318121808009) (lf 97318121808009)) (node (lf 1646789) (lf 7231862344203410636812) (lf 1646789) (lf 1646789)) (lf 1007723)) (node (node (lf 10805780631) (lf 1008916274136809483) (lf 10805780631) (lf 10805780631)) (node (lf 1532083) (lf 806234503990509600) (lf 1532083) (lf 1532083)) (node (lf 6107619411) (lf 8117459183229922230286) (lf 6107619411) (lf 6107619411)) (lf 1693419988264583224)) (node (node (lf 14832607389) (lf 9664659568) (lf 14832607389) (lf 14832607389)) (node (lf 16845873339) (lf 882808893070671932) (lf 16845873339) (lf 16845873339)) (node (lf 6241869851) (lf 8117459193125526880288) (lf 6241869851) (lf 6241869851)) (lf 3293449))) (node (node (node (lf 92919001391241) (lf 3260743) (lf 92919001391241) (lf 92919001391241)) (node (lf 1351717) (lf 630578718045208584) (lf 1351717) (lf 1351717)) (node (lf 7121298999747529801888) (lf 7305703361494888349704) (lf 7121298999747529801888) (lf 7121298999747529801888)) (lf 15101304993)) (node (node (lf 1204243) (lf 3359103) (lf 1204243) (lf 1204243)) (node (lf 33538393350181) (lf 693632411363393550) (lf 33538393350181) (lf 33538393350181)) (node (lf 1794243) (lf 7305793435686459179020) (lf 1794243) (lf 1794243)) (lf 8523702319)) (node (node (lf 1269787) (lf 1144037463741677664) (lf 1269787) (lf 1269787)) (node (lf 466967) (lf 936836688792412192) (lf 466967) (lf 466967)) (node (lf 14295916741) (lf 7305649328194964455450) (lf 14295916741) (lf 14295916741)) (lf 68727731888189)) (node (node (lf 52231030431759) (lf 810733698323677212) (lf 52231030431759) (lf 52231030431759)) (node (lf 68723839311901) (lf 1112503470323793988) (lf 68723839311901) (lf 68723839311901)) (node (lf 53332555816989) (lf 7305793448880598712356) (lf 53332555816989) (lf 53332555816989)) (lf 3490067)))) (node (node (node (node (lf 1335443) (lf 3178789) (lf 1335443) (lf 1335443)) (node (lf 122608365592719) (lf 963857187447603230) (lf 122608365592719) (lf 122608365592719)) (node (lf 1135012671898681500) (lf 5903588682303826657288) (lf 1135012671898681500) (lf 1135012671898681500)) (node (lf 53332690034719) (lf 8117459201921619902512) (lf 53332690034719) (lf 53332690034719))) (node (node (lf 1171471) (lf 3408215) (lf 1171471) (lf 1171471)) (node (lf 1026919682362613892) (lf 882803942382665736) (lf 1026919682362613892) (lf 1026919682362613892)) (node (lf 56630687899719) (lf 5903597691702104670220) (lf 56630687899719) (lf 56630687899719)) (lf 15369789637)) (node (node (lf 954862087519273106) (lf 1135014318951071772) (lf 954862087519273106) (lf 954862087519273106)) (node (lf 35737416622121) (lf 936826795805245454) (lf 35737416622121) (lf 35737416622121)) (node (lf 778319) (lf 6936696425724523053070) (lf 778319) (lf 778319)) (lf 2056403)) (node (node (lf 18143888236557) (lf 810740301567524904) (lf 18143888236557) (lf 18143888236557)) (node (lf 2023575) (lf 1112497970618089508) (lf 2023575) (lf 2023575)) (node (lf 14430134471) (lf 8117459189826991996954) (lf 14430134471) (lf 14430134471)) (lf 17114816735))) (node (node (node (lf 1543577607) (lf 3408183) (lf 1543577607) (lf 1543577607)) (node (lf 10625756950164884652056) (lf 900825483422728236) (lf 10625756950164884652056) (lf 10625756950164884652056)) (node (lf 12819325087) (lf 8117206978352254140424) (lf 12819325087) (lf 12819325087)) (node (lf 140202699612375) (lf 8117459212916736180292) (lf 140202699612375) (lf 140202699612375))) (node (node (lf 927837191354318991) (lf 3375461) (lf 927837191354318991) (lf 927837191354318991)) (node (lf 31339370061861) (lf 639588116323221516) (lf 31339370061861) (lf 31339370061861)) (node (lf 1477220814650114056) (lf 8117261023746805940236) (lf 1477220814650114056) (lf 1477220814650114056)) (lf 1108012517094375590)) (node (node (lf 10671546503) (lf 1144021519413788718) (lf 10671546503) (lf 10671546503)) (node (lf 864788446912512144) (lf 846775146571595802) (lf 864788446912512144) (lf 864788446912512144)) (node (lf 1513271053890756680) (lf 8117360104038119899150) (lf 1513271053890756680) (lf 1513271053890756680)) (lf 16443547861)) (node (node (lf 14832345243) (lf 900818891184865332) (lf 14832345243) (lf 14832345243)) (node (lf 12953526425) (lf 891809491229130800) (lf 12953526425) (lf 12953526425)) (node (lf 14295834777) (lf 8117360113933724549152) (lf 14295834777) (lf 14295834777)) (lf 3227907))) (node (node (node (lf 1122313) (lf 3440961) (lf 1122313) (lf 1122313)) (node (lf 8264866511433774596240) (lf 1144037459111051360) (lf 8264866511433774596240) (lf 8264866511433774596240)) (node (lf 12953575601) (lf 7674566185375712411656) (lf 12953575601) (lf 12953575601)) (lf 15101321437)) (node (node (lf 114909770817677) (lf 3375481) (lf 114909770817677) (lf 114909770817677)) (node (lf 11342749833) (lf 891789696731340812) (lf 11342749833) (lf 11342749833)) (node (lf 14027399305) (lf 8191093036038052151308) (lf 14027399305) (lf 14027399305)) (lf 1867980)) (node (node (lf 10805780631) (lf 1135017070347386952) (lf 10805780631) (lf 10805780631)) (node (lf 33538930286629) (lf 792721503333777440) (lf 33538930286629) (lf 33538930286629)) (node (lf 14698586323) (lf 8191345238716696985614) (lf 14698586323) (lf 14698586323)) (lf 8389615675)) (node (node (lf 18144022454287) (lf 7084261376612771282968) (lf 18144022454287) (lf 18144022454287)) (node (lf 16845856923) (lf 936852081955274803) (lf 16845856923) (lf 16845856923)) (node (lf 14967087323) (lf 8191345248612301635616) (lf 14967087323) (lf 14967087323)) (lf 3244301))) (node (node (node (lf 7379454313395251101828) (lf 3162443) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 29140078370853) (lf 639585921863368712) (lf 29140078370853) (lf 29140078370853)) (node (lf 811075) (lf 7231970428395444469768) (lf 811075) (lf 811075)) (lf 15101206689)) (node (node (lf 1237139) (lf 86871082819614) (lf 1237139) (lf 1237139)) (node (lf 1351112876781576228) (lf 1112477078420455438) (lf 1351112876781576228) (lf 1351112876781576228)) (node (lf 1712333) (lf 7674737324360576057356) (lf 1712333) (lf 1712333)) (lf 13503584177088205799470)) (node (node (lf 85231410240267290920763402) (lf 1144040762276560998) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 516119) (lf 990879885126164512) (lf 516119) (lf 516119)) (node (lf 16443482325) (lf 6936768489915630878746) (lf 16443482325) (lf 16443482325)) (lf 16980598973)) (node (node (lf 86441664369572064459407374) (lf 1035913683047645212) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 95509714830349899919687708) (lf 1112511166905303108) (lf 95509714830349899919687708) (lf 95509714830349899919687708)) (node (lf 53332555767837) (lf 7674737337554715590692) (lf 53332555767837) (lf 53332555767837)) (lf 3424537))))) (node (node (node (node (node (lf 548871) (lf 3244315) (lf 548871) (lf 548871)) (node (lf 88521357582479) (lf 810733702350274588) (lf 88521357582479) (lf 88521357582479)) (node (lf 106115557187741) (lf 990900775847247923) (lf 106115557187741) (lf 106115557187741)) (node (lf 12839492374438441861148) (lf 8191345250811324891172) (lf 12839492374438441861148) (lf 12839492374438441861148))) (node (node (lf 122891) (lf 3211601) (lf 122891) (lf 122891)) (node (lf 10773348923201055662114) (lf 720650715156185096) (lf 10773348923201055662114) (lf 10773348923201055662114)) (node (lf 1613893) (lf 7305793433487435923464) (lf 1613893) (lf 1613893)) (lf 7181492323)) (node (node (lf 14161240211) (lf 126456924602470) (lf 14161240211) (lf 14161240211)) (node (lf 11879702695) (lf 792711603165724686) (lf 11879702695) (lf 11879702695)) (node (lf 1810637) (lf 8191345237617185357836) (lf 1810637) (lf 1810637)) (lf 1007699)) (node (node (lf 102815008792731) (lf 711654512695427100) (lf 102815008792731) (lf 102815008792731)) (node (lf 1515687) (lf 792723697793630244) (lf 1515687) (lf 1515687)) (node (lf 14832804037) (lf 8191147086930162090010) (lf 14832804037) (lf 14832804037)) (lf 16980549821))) (node (node (node (lf 1122437) (lf 3408169) (lf 1122437) (lf 1122437)) (node (lf 8191210140627843072142) (lf 963857189192777758) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 8523358271) (lf 7305541231908302716936) (lf 8523358271) (lf 8523358271)) (node (lf 52232909938719) (lf 7305793462074738245692) (lf 52232909938719) (lf 52232909938719))) (node (node (lf 81605370723245044522893318) (lf 3195229) (lf 81605370723245044522893318) (lf 81605370723245044522893318)) (node (lf 11745435815) (lf 1112497968739041288) (lf 11745435815) (lf 11745435815)) (node (lf 98531217821735768159698950) (lf 7305550241306580729868) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (lf 15369543845)) (node (node (lf 2080579607) (lf 1144021518340046878) (lf 2080579607) (lf 2080579607)) (node (lf 62126769446953) (lf 999877188910473230) (lf 62126769446953) (lf 62126769446953)) (node (lf 14027448463) (lf 8191075022739054264334) (lf 14027448463) (lf 14027448463)) (lf 8389599349)) (node (node (lf 51131384569883) (lf 102264245534764) (lf 51131384569883) (lf 51131384569883)) (node (lf 8120639541) (lf 990882085961695268) (lf 8120639541) (lf 8120639541)) (node (lf 122609976631495) (lf 6493992592248802672672) (lf 122609976631495) (lf 122609976631495)) (lf 17114833089))) (node (node (node (lf 79187223900077411688054791) (lf 3359035) (lf 79187223900077411688054791) (lf 79187223900077411688054791)) (node (lf 106113677910169) (lf 117655797940268) (lf 106113677910169) (lf 106113677910169)) (node (lf 1581121) (lf 6936669400828223897608) (lf 1581121) (lf 1581121)) (node (lf 9371954918371161194654) (lf 8117504250012521594950) (lf 9371954918371161194654) (lf 9371954918371161194654))) (node (node (lf 114908697059469) (lf 3539303) (lf 114908697059469) (lf 114908697059469)) (node (lf 97318121824421) (lf 738667308125552652) (lf 97318121824421) (lf 97318121824421)) (node (lf 14027399367) (lf 7231844329804901122060) (lf 14027399367) (lf 14027399367)) (lf 15436906696)) (node (node (lf 18143619768329) (lf 900827140340645946) (lf 18143619768329) (lf 18143619768329)) (node (lf 105564995911824) (lf 1112503467505221658) (lf 105564995911824) (lf 105564995911824)) (node (lf 941365585509941392) (lf 8117414147233648443406) (lf 941365585509941392) (lf 941365585509941392)) (lf 1040503)) (node (node (lf 12684894365) (lf 109960827437128) (lf 12684894365) (lf 12684894365)) (node (lf 67624059232283) (lf 990888681219186736) (lf 67624059232283) (lf 67624059232283)) (node (lf 117661972889752) (lf 8117414157129253093408) (lf 117661972889752) (lf 117661972889752)) (lf 3358983))) (node (node (node (lf 1188989886728839174) (lf 3227973) (lf 1188989886728839174) (lf 1188989886728839174)) (node (lf 1335331) (lf 135800423866400) (lf 1335331) (lf 1335331)) (node (lf 106115557105825) (lf 7231862342004387381256) (lf 106115557105825) (lf 106115557105825)) (lf 123710025113761)) (node (node (lf 114910844690577) (lf 3187075) (lf 114910844690577) (lf 114910844690577)) (node (lf 6789194545579406164104) (lf 936825696293617676) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 876635) (lf 8117360102938608271372) (lf 876635) (lf 876635)) (lf 7584178223)) (node (node (lf 12416393353) (lf 1008923977362178134) (lf 12416393353) (lf 12416393353)) (node (lf 12416622757) (lf 1112492472791433248) (lf 12416622757) (lf 12416622757)) (node (lf 8043744303020015894674) (lf 7305631313796454940698) (lf 8043744303020015894674) (lf 8043744303020015894674)) (lf 17114833147)) (node (node (lf 34636831121423) (lf 711654505984540700) (lf 34636831121423) (lf 34636831121423)) (node (lf 68723839311931) (lf 1112510066856788028) (lf 68723839311931) (lf 68723839311931)) (node (lf 16846151899) (lf 8117360116132747804708) (lf 16846151899) (lf 16846151899)) (lf 3211535)))) (node (node (node (node (lf 1106053) (lf 3408159) (lf 1106053) (lf 1106053)) (node (lf 122608365609119) (lf 1035913683719208988) (lf 122608365609119) (lf 122608365609119)) (node (lf 139100906021021) (lf 990906279244038224) (lf 139100906021021) (lf 139100906021021)) (node (lf 8265136760400524181660) (lf 8117414165925346115632) (lf 8265136760400524181660) (lf 8265136760400524181660))) (node (node (lf 147337511018506) (lf 3227987) (lf 147337511018506) (lf 147337511018506)) (node (lf 99517145063587) (lf 738665113665699848) (lf 99517145063587) (lf 99517145063587)) (node (lf 1459221260487139394) (lf 7674737322161552801800) (lf 1459221260487139394) (lf 1459221260487139394)) (lf 15504007331)) (node (node (lf 12147990681) (lf 1035935126880305176) (lf 12147990681) (lf 12147990681)) (node (lf 105015240155279) (lf 882783596854009870) (lf 105015240155279) (lf 105015240155279)) (node (lf 5436465223) (lf 7231817309306648477710) (lf 5436465223) (lf 5436465223)) (lf 2023669)) (node (node (lf 120409073901723) (lf 1008892088102420508) (lf 120409073901723) (lf 120409073901723)) (node (lf 1466535) (lf 846766897885577252) (lf 1466535) (lf 1466535)) (node (lf 52232641470535) (lf 8117414153830718210074) (lf 52232641470535) (lf 52232641470535)) (lf 16980549853))) (node (node (node (lf 11074117765) (lf 3244337) (lf 11074117765) (lf 11074117765)) (node (lf 53328528793629) (lf 900812291967615016) (lf 53328528793629) (lf 53328528793629)) (node (lf 8523341871) (lf 5682236760618164142088) (lf 8523341871) (lf 8523341871)) (node (lf 105785658228184424664121374) (lf 7674737350748855124028) (lf 105785658228184424664121374) (lf 105785658228184424664121374))) (node (node (lf 113811198713999) (lf 3342685) (lf 113811198713999) (lf 113811198713999)) (node (lf 11745419399) (lf 1112503466297262088) (lf 11745419399) (lf 11745419399)) (node (lf 8486466154191170060422) (lf 5903651734897633214476) (lf 8486466154191170060422) (lf 8486466154191170060422)) (lf 1892455)) (node (node (lf 5838725143) (lf 107214866432044) (lf 5838725143) (lf 5838725143)) (node (lf 11216124835161333678124) (lf 720660610760835098) (lf 11216124835161333678124) (lf 11216124835161333678124)) (node (lf 999913480378695822) (lf 7674584203072756809742) (lf 999913480378695822) (lf 999913480378695822)) (lf 8389566549)) (node (node (lf 51131384569869) (lf 126453501706284) (lf 51131384569869) (lf 51131384569869)) (node (lf 3825541145) (lf 846775148047990832) (lf 3825541145) (lf 3825541145)) (node (lf 9076798001593970114710) (lf 7674584212968361459744) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 17047716032))) (node (node (node (lf 13355786375) (lf 3178813) (lf 13355786375) (lf 13355786375)) (node (lf 106113677893785) (lf 837765196256067630) (lf 106113677893785) (lf 106113677893785)) (node (lf 11806208975238779568176) (lf 8117261021547782684680) (lf 11806208975238779568176) (lf 11806208975238779568176)) (lf 1843297)) (node (node (lf 97317584773263) (lf 3359091) (lf 97317584773263) (lf 97317584773263)) (node (lf 11879653543) (lf 792710508217499660) (lf 11879653543) (lf 11879653543)) (node (lf 13490512009) (lf 8191075021639542636556) (lf 13490512009) (lf 13490512009)) (lf 15436677288)) (node (node (lf 1261038683667218440) (lf 1035935129564659776) (lf 1261038683667218440) (lf 1261038683667218440)) (node (lf 417827) (lf 999883787658313754) (lf 417827) (lf 417827)) (node (lf 1728595) (lf 8117450176030667472910) (lf 1728595) (lf 1728595)) (lf 2023655)) (node (node (lf 121508719763613) (lf 125353990160484) (lf 121508719763613) (lf 121508719763613)) (node (lf 12819341499) (lf 999895882286219312) (lf 12819341499) (lf 12819341499)) (node (lf 6376104027) (lf 8117450185926272122912) (lf 6376104027) (lf 6376104027)) (lf 3178761))) (node (node (node (lf 92919001325703) (lf 3162439) (lf 92919001325703) (lf 92919001325703)) (node (lf 15235063971) (lf 135802302988339) (lf 15235063971) (lf 15235063971)) (node (lf 12953526449) (lf 8191093033839028895752) (lf 12953526449) (lf 12953526449)) (lf 15101304993)) (node (node (lf 7674638256168252850316) (lf 3416479) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 1523886) (lf 999876089398845452) (lf 1523886) (lf 1523886)) (node (lf 1794253) (lf 7674692288364302270476) (lf 1794253) (lf 1794253)) (lf 7583948847)) (node (node (lf 10805780617) (lf 1035951072684589152) (lf 10805780617) (lf 10805780617)) (node (lf 16443154597) (lf 891800691847618592) (lf 16443154597) (lf 16443154597)) (node (lf 1531287651155091538) (lf 6493992588950267789338) (lf 1531287651155091538) (lf 1531287651155091538)) (lf 16846119099)) (node (node (lf 34636696870927) (lf 9371657643955939688476) (lf 34636696870927) (lf 34636696870927)) (node (lf 35738221977645) (lf 1112511166368432188) (lf 35738221977645) (lf 35738221977645)) (node (lf 9224371956933029675162) (lf 7674692301558441803812) (lf 9224371956933029675162) (lf 9224371956933029675162)) (lf 3326223)))) (node (node (node (node (lf 1204359) (lf 3277089) (lf 1204359) (lf 1204359)) (node (lf 122606218076303) (lf 864777994169057310) (lf 122606218076303) (lf 122606218076303)) (node (lf 864795044787683484) (lf 999920069864292403) (lf 864795044787683484) (lf 864795044787683484)) (node (lf 9298167940976408625308) (lf 8117450194722365145136) (lf 9298167940976408625308) (lf 9298167940976408625308))) (node (node (lf 112159850864772) (lf 3490133) (lf 112159850864772) (lf 112159850864772)) (node (lf 1026913085091496068) (lf 846751500763291656) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 8412670170696942895236) (lf 8191291192222633558024) (lf 8412670170696942895236) (lf 8412670170696942895236)) (lf 64328208785445)) (node (node (lf 14295670941) (lf 1008913529384468508) (lf 14295670941) (lf 14295670941)) (node (lf 1450033) (lf 1112497969141694478) (lf 1450033) (lf 1450033)) (node (lf 6375989319) (lf 8191048001141289992206) (lf 6375989319) (lf 6375989319)) (lf 2023651)) (node (node (lf 981886983818403986) (lf 86871083188254) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 2023615) (lf 882795694904606756) (lf 2023615) (lf 2023615)) (node (lf 12618104419007622332438) (lf 8117450182627737239578) (lf 12618104419007622332438) (lf 12618104419007622332438)) (lf 8523833439))) (node (node (node (lf 13221798021) (lf 3391797) (lf 13221798021) (lf 13221798021)) (node (lf 53328528777241) (lf 837768490630152236) (lf 53328528777241) (lf 53328528777241)) (node (lf 12953575583) (lf 7231763262812585050120) (lf 12953575583) (lf 12953575583)) (node (lf 123710025195679) (lf 8191291220809935880252) (lf 123710025195679) (lf 123710025195679))) (node (node (lf 783713206245908614) (lf 3318163) (lf 783713206245908614) (lf 783713206245908614)) (node (lf 26940786663461) (lf 999873890375589896) (lf 26940786663461) (lf 26940786663461)) (node (lf 40136939708425) (lf 7231817308207136849932) (lf 40136939708425) (lf 40136939708425)) (lf 15504007367)) (node (node (lf 14429659287) (lf 900827139535339566) (lf 14429659287) (lf 14429659287)) (node (lf 97318524493969) (lf 792718204798894106) (lf 97318524493969) (lf 97318524493969)) (node (lf 1513262256791076936) (lf 7231916388498450808846) (lf 1513262256791076936) (lf 1513262256791076936)) (lf 16980549861)) (node (node (lf 121506840682651) (lf 139647641436204) (lf 121506840682651) (lf 121506840682651)) (node (lf 12416622761) (lf 882802291974373424) (lf 12416622761) (lf 12416622761)) (node (lf 15101255833) (lf 7231916398394055458848) (lf 15101255833) (lf 15101255833)) (lf 16913268928))) (node (node (node (lf 13355901063) (lf 3350935) (lf 13355901063) (lf 13355901063)) (node (lf 123708011454617) (lf 900818889037381684) (lf 123708011454617) (lf 123708011454617)) (node (lf 106115691421857) (lf 6936696422425988169736) (lf 106115691421857) (lf 106115691421857)) (lf 53332555735073)) (node (node (lf 97316510998665) (lf 3506547) (lf 97316510998665) (lf 97316510998665)) (node (lf 11879653541) (lf 882803942651101196) (lf 11879653541) (lf 11879653541)) (node (lf 13490495625) (lf 7305649320498383061004) (lf 13490495625) (lf 13490495625)) (lf 16980418765)) (node (node (lf 10268893321) (lf 1035937878545055816) (lf 10268893321) (lf 10268893321)) (node (lf 1466531) (lf 738678307805233184) (lf 1466531) (lf 1466531)) (node (lf 5839151123) (lf 8191246159524894654478) (lf 5839151123) (lf 5839151123)) (lf 206716307161144)) (node (node (lf 121508719730829) (lf 139647641436272) (lf 121508719730829) (lf 121508719730829)) (node (lf 138001394393243) (lf 882808889044140092) (lf 138001394393243) (lf 138001394393243)) (node (lf 8255168603) (lf 8191246169420499304480) (lf 8255168603) (lf 8255168603)) (lf 3326217))) (node (node (node (lf 110511187435657) (lf 3293511) (lf 110511187435657) (lf 110511187435657)) (node (lf 24741763391523) (lf 630578722608611336) (lf 24741763391523) (lf 24741763391523)) (node (lf 565315) (lf 7674638242969750470664) (lf 565315) (lf 565315)) (lf 1843409)) (node (node (lf 1812127763) (lf 3383707) (lf 1812127763) (lf 1812127763)) (node (lf 26941055082509) (lf 1112473779885522958) (lf 26941055082509) (lf 26941055082509)) (node (lf 119860593524930) (lf 7674728317161321299980) (lf 119860593524930) (lf 119860593524930)) (lf 8523669551)) (node (node (lf 17044376608787) (lf 126456924340326) (lf 17044376608787) (lf 17044376608787)) (node (lf 516147) (lf 936847139521822752) (lf 516147) (lf 516147)) (node (lf 1745107) (lf 7674584209669826576410) (lf 1745107) (lf 1745107)) (lf 68727329235005)) (node (node (lf 86440483642843358226989070) (lf 837755296490553372) (lf 86440483642843358226989070) (lf 86440483642843358226989070)) (node (lf 68723570810925) (lf 990899676335603763) (lf 68723570810925) (lf 68723570810925)) (node (lf 68725718605909) (lf 7674728330355460833316) (lf 68725718605909) (lf 68725718605909)) (lf 3522835)))) (node (node (node (node (lf 1597587) (lf 3195173) (lf 1597587) (lf 1597587)) (node (lf 7010483411371519295630) (lf 1008893184392396830) (lf 7010483411371519295630) (lf 7010483411371519295630)) (node (lf 1564735) (lf 6051162634893771505672) (lf 1564735) (lf 1564735)) (node (lf 69825498701911) (lf 8191246178216592326704) (lf 69825498701911) (lf 69825498701911))) (node (node (lf 9961448981879698046982) (lf 3473751) (lf 9961448981879698046982) (lf 9961448981879698046982)) (node (lf 2751782947) (lf 882780301741817864) (lf 2751782947) (lf 2751782947)) (node (lf 98531217821735768226848834) (lf 6051171644292049518604) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (lf 15369789605)) (node (node (lf 954862087250788484) (lf 1144021518205829148) (lf 954862087250788484) (lf 954862087250788484)) (node (lf 62125695688745) (lf 1112503466699915278) (lf 62125695688745) (lf 62125695688745)) (node (lf 6375989263) (lf 7231844330904412749838) (lf 6375989263) (lf 6375989263)) (lf 2056371)) (node (node (lf 33537319477275) (lf 864783497096069160) (lf 33537319477275) (lf 33537319477275)) (node (lf 9076653869361316282518) (lf 936838887815667748) (lf 9076653869361316282518) (lf 9076653869361316282518)) (node (lf 14430134423) (lf 8191246166121964421146) (lf 14430134423) (lf 14430134423)) (lf 17114816703))) (node (node (node (lf 4764803079) (lf 3424567) (lf 4764803079) (lf 4764803079)) (node (lf 10625756967207516225564) (lf 1008916274136809516) (lf 10625756967207516225564) (lf 10625756967207516225564)) (node (lf 17114325179) (lf 8190993954647226564616) (lf 17114325179) (lf 17114325179)) (node (lf 140202699612319) (lf 8191246189211708604484) (lf 140202699612319) (lf 140202699612319))) (node (node (lf 927837191354310790) (lf 3391845) (lf 927837191354310790) (lf 927837191354310790)) (node (lf 26940786647049) (lf 639588120886624268) (lf 26940786647049) (lf 26940786647049)) (node (lf 13490512069) (lf 8191048000041778364428) (lf 13490512069) (lf 13490512069)) (lf 15504023753)) (node (node (lf 14429708439) (lf 878304193998700596) (lf 14429708439) (lf 14429708439)) (node (lf 105564995961000) (lf 1112492472388780058) (lf 105564995961000) (lf 105564995961000)) (node (lf 114912858284177) (lf 8191147080333092323342) (lf 114912858284177) (lf 114912858284177)) (lf 16443547829)) (node (node (lf 103914386186381) (lf 98965711093812) (lf 103914386186381) (lf 103914386186381)) (node (lf 12416524441) (lf 1112497971423395888) (lf 12416524441) (lf 12416524441)) (node (lf 15101141145) (lf 8191147090228696973344) (lf 15101141145) (lf 15101141145)) (lf 3326211))) (node (node (node (lf 40134925950983) (lf 3522881) (lf 40134925950983) (lf 40134925950983)) (node (lf 8265006124671624773784) (lf 1144040757645934694) (lf 8265006124671624773784) (lf 8265006124671624773784)) (node (lf 12953575585) (lf 8117288043145546956808) (lf 12953575585) (lf 12953575585)) (lf 123710025212065)) (node (node (lf 114910844559501) (lf 3408249) (lf 114910844559501) (lf 114910844559501)) (node (lf 101716705222793) (lf 891789700019830796) (lf 101716705222793) (lf 101716705222793)) (node (lf 14027399305) (lf 6936768482219049484300) (lf 14027399305) (lf 14027399305)) (lf 2064588)) (node (node (lf 10268893321) (lf 1144024269602144328) (lf 10268893321) (lf 10268893321)) (node (lf 11363716799950966136882) (lf 1112485875721568288) (lf 11363716799950966136882) (lf 11363716799950966136882)) (node (lf 14295916691) (lf 6051252716781923729434) (lf 14295916691) (lf 14295916691)) (lf 8523833451)) (node (node (lf 34636831121435) (lf 900803493190008856) (lf 34636831121435) (lf 34636831121435)) (node (lf 9224227824150620029082) (lf 936852088599216188) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 14832853203) (lf 6936768495413189017636) (lf 14832853203) (lf 14832853203)) (lf 3260685))) (node (node (node (lf 7379454317793297612932) (lf 3195211) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 55528357437477) (lf 693629112828510216) (lf 55528357437477) (lf 55528357437477)) (node (lf 1614019) (lf 7305757404690416893960) (lf 1614019) (lf 1614019)) (lf 1859683)) (node (node (lf 1269907) (lf 9664225324) (lf 1269907) (lf 1269907)) (node (lf 1433647) (lf 738668407637180430) (lf 1433647) (lf 1433647)) (node (lf 14027432077) (lf 8117459182130410602508) (lf 14027432077) (lf 14027432077)) (lf 13503584177087937364014)) (node (node (lf 85232590831888008332066826) (lf 139651063988336) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 974871) (lf 990890335050367008) (lf 974871) (lf 974871)) (node (lf 1810645) (lf 7231916395095520575514) (lf 1810645) (lf 1810645)) (lf 16980599005)) (node (node (lf 88521357615255) (lf 85769423519772) (lf 88521357615255) (lf 88521357615255)) (node (lf 95509714830349899919622172) (lf 936857579513495603) (lf 95509714830349899919622172) (lf 95509714830349899919622172)) (node (lf 68725987057693) (lf 8117459195324550135844) (lf 68725987057693) (lf 68725987057693)) (lf 3490073))))))
set_option maxRecDepth 524288 in
private def p45211 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x3f9a7f5c58d028a170a7f4c8870fb602327f3c4b90a713f9617f82ec9fc705bc041c2e30103020400780829fc3136c2e4429d85b60e7a14ac29d00260a527efc211073d3f762ef87249d9314647644fdb89c201ea7ecc1d913153f5e172839e9f273f5c0d48f929faf332c0d18d68908b0e0443088449fab018c2598fd3828a172a402c8e910093f467e881a7035a35a27e8cdd9033e36827e7c01d023d3f361dd84749f9715dc2c287249f930e7c0298311017d3f1e36886cf0d161af27e2c02905ba0a727dbc5e9042e3eda65acfc3198a32d40d08cf09f873f0c0ce81ab1b1d3f0e6e381a51ac53f063e887db91d21f6a338c6710a853efe24184f69f7b19842a14fbb88fe00dc24a4e5786aa395a7dcc2490f6922ae45588c910d13ede0c98017017132fe7db8d07034e32fa7dbc1a3035e36927dac2011e6d3ece33e8f869f633a341974faf86260e7a7d6c049004e01e27c7c6130c1e1dac39c8f8e9f4b10dc7d2822687bf0d5421e83de997b3eb40d4819f035a32f27d6cfad035e069c6574fad999a068c6b54fab818e3a527d4c77307fd3e9e1aa83de9f4b0e2423a4fa386b6047a11dc81704753e86225832e9f3f197c2ee8f429f3b09b41784f9b8ab61c92468c8d10e193e6601681b901fe04827cbc019052d3e561ad81209f27067c65d4f919006213a26cc47f09b23bba7c7c5791ec93e3630288a7110d3e2e10b8f329f13136c2e54f8789b6152a3e9c3330fa6236c4174f8588fe00d424c4f838092033405c4f818092030405d4f7f81823a5240cc85710313df6225823e9ef73c8c3db4f518afe1832764c5131ea1224e76488929ef3074c7b34f778392183a7bac4fb0ce615127b9c4ff01ba3a827b8c14502353dbe1e182f0832b17a40ca4f6d84e60bca7b5c4df0a953da639c87249ecf00bc04d4f6589ee3d8e24287249ec3007408c4f5f84da0a4a428c8e910a13d761de84749eb70d6c1464f5986ce047a7abcf2304c53d560b3839e9ea719f42a44f518a3a39227a7c011032d3d362b486089e97047c2bf81d890a7232442947e390ae1f8a7a4c01901753d1e2ee85091e8b074c32e8f42902f232440b48a791d2229a7a1c57f0c1d3d0601084f69e7f02f479ec0bf009203ca79dc049018202e279cc47f0a0a00c435384949e6f03fc7574f358092032405c4f3381fe17a40c940958a12030c0e680948a7b14f41998f319066222a797c7510e9a190a404c26d00451e1e46488088efb1df43c387248987013c26184ac9e5b05c42e44f2b84da0a5a794c1651e4f160c08d4f2582ca160c07f803502353c8e22f8471073d3c861ac835700453c7e15f828487b70f6c3b84239828a08e403f82b5066520ce45b88329e3b08343224f1b8a16026a78ccf1705a20e7a78bc2e502ce01fa777c0350a023bba78ac50709ed3c4e103820b073d192e282809a8c8f192c27986469e2300ac26b84969e1f15fc30a4f0d80ca1f963f288e70f9d3c2e0b282649e13330c0d28dbc9e0f0e241c282289107220c2744f0590ca221a781c08f0a6e3c063f1885711193bfe04787dd00ce3bf646d87d29df715a43064ef98356361277bc389070a087a47ac8f711e93bd62ec81f102fd3bce774808e9de31f9c432c8e910c93bbe2bd84929ddb200c3ec4eeb811a122c774c7e310ae21b2773c87311b61fa2479c8b111ce221242fc85f10c223ca772c16900f5211e47b88469dc706946204ee18d361c9276fc12f0aa2165a768ced106bd3b7626d85429db705bc03d4ed98b421912769c5730e493a4e0b2811891371d143948e5b0eaa3b4c44d4e67858a0e047338824907307e41c08e9310211f163e2883886bf0d2c1af4ed791de224a76accc9198e12d46654ed391ee23723e0c7c110920f2a768c83711bd0896222821e844308841ca82249d9f1f1442f4ecd8cd6183a765c66b0c191ff647087fc9d9323bc3fd48cf8ff205323e4c7c9119e1c32763c7fb106f23bc41b483b8f9220ec1c04ec5829a0e0473387f89cd339a472d471f8e3e0e7a761c7670e491ffe62681a519291f0e3e187fe9d8331ac25a8c669d7f0d543a6876d0e490dc61a983709d7b05a403f4ebb8eba0f2e1a683ca9d73138403f4eb791ee226a75acc29184a12d46134eb38cde05940e482649d6309b41764eaf8bc6064a211c42308a63ab61c08e6710b13aae6568d5d035e3522754c5870c1d3a9e1028ea581fe064a751c03101293a860e28e9f805a025274ec46f08ba0e7a74dc5a109553a662858e97805e025a433c8db10cd16663a585989d2b142401681d301293a4e470883e895b12042564e918062141404b4e8f85ee023c1968e8d8fb623a44164e8b817202ec03e807b027e11041df8e589d131f7c743c8c911553a162ae87249d0709cc3924e8190d6208e45b88229cff0f4410181909cfb0c0473948219042023e042808e9cf7037c72e4e79857e39de25b8e75807e019a739c087014539c618580ba9cdf00640098e6d85c601f2735c5951cd31c3444e88ef11a121be473886e9ccf23dc41d4e65808a028a731c7d91cc3239c3f2415b82b60e7a401c8e71005397e40288e90fcd397627f809690430a1c3ee854d91b620822a5c54b09d6153272dc5510b2939663a782a9073d395e21f876d07bd39563a68e5385621af2728c5af026e172a727c2e1059e0e7a3a9c7450ea5) (q (ReplayFast.packedGroup 6 0x406c245415b97be2f8c1278d452152429c02480c900523ac4189831102b6421a854c24f1a8a33bc6f782f71c1a0c2c06782ed003202dc1228342a14f3204677908b1c52093c6a2819b011a09b43ec82f110060f0c0e48e35022a38bc2408055036200cc6c680230baa425e07a8182822b066c04687dd1dfa00fc25b80670d4a0ad414a8115052d41a62968648a04715d42c087249fc717540c1424f99de422c714819b0a42425c6f782f71c1a093c070808d190241a43ec87dd00760bfc7308efd10ce0284176909b0032008471784cb117638dc0f89022849f33bc84590971bde0bdc70685211c523f8c127416d8b9e18120adc16d02b5429643690a38fc60232850c48b213f21bc431424f85ee38340cd8bdf17c63204834808d05fe1f643ee82ed1cc23bf4433801d003209c47f681db213638bc1a0834305c2116c127839f213b16940a1509b896e39d484cc27f0919425e290809d03363ac413682ff05e241a421d909505aa0b2418a509580521a9414b50938d4a1b72848c2ff1d61423e21d8fa6a0d33204728808c805700ac2c19068a11b14a478a508b8a06422635186dca10f0b7403c5085891e12342b49083896642060b2907f8cf6172a83ec76f07bd41ee1cf813d827204f401150799cc2028283bc7870fd6028283ac66f0c2541ce0b290718cf60972837c01700f541b61ad8e92a0d7160c249506989ae124a833ce5f014d41960278022a0c71684254506184ce3dba82fc2ed05de099c1e187bd100e060a82ec4b31ddd416e80d848ca0b312dc24550578baa173c6c688571c6d41564528604a0a73fcc03c4ea38a0a3a8a828c02d0125413e01d8e7ca09b1634825c67b0b9141260d88ea4a08f1994322485b86120e7a424c4511092216a822c58d094d410e279830b017941062e78882a07f14ac02a82ff017d40f61358022a07717540c0503984ce0a1a81bc1b11de940d600982ec9d5b3ab422850338cf611cc0b2825ea0631abc363501d80664072816c8030baa40b40bf502f900617540c1902d8016206a815c46d04bd40a6386884d0795409e7f28e64a04b3a946c6500388b6400a811c1b11b194056183839e9fdb32047f3c03b0141058e0aa8163073d3ede45d8e2e9f6b00ec7394f8f89d602fa78cc52b00aa02fa78bc30101493bd607f811a9dd70b7403f4edf9c5e3b761808e649db307c445f8e9b80060282745c4cb09590b3616682df073d396e29580550171394601d87d91cc239ca476c52911d923de0278481202923be134883e91db177476c48e986aa3e3a473c3551ec923860138f1891b7012474548d9810a3baa46bc7511ca123562878fec91a7143c7f348d18cee3b72466c0271e2d23063a58ede917f022477a48bb8a523a6a35ac7490d69122e23b848a891f11dc247448d88ee12321e6c34d0799164e3a585928b2b1d2c2ca48b78e96396a3abc7450ead1d563a287548b2f1d2c2cb479b8e8e1e6a253c479094d0616044818482fb02240be41838112060a0c0c0890301127e23c849e894b11e425244a388f2128a0bfc08902fd029604380a486c30d2c1b0409f810e027a053c087014d028604380a0894311e4250408d810a0232048c085012121860d88fb490af14b47db47cd90c21f32426c8611099200643088009083238442047f591c21fd23e5c8e10f951efe42b87be9017215c40547ef90ae1fba41ec8e910790036474800c903f23a440f47f391761fca3ddc8bb0f75228645d88a0912f22ec44b4269919a09a2458c8cd1181223e47788d08f8f23bc3e3488191de23b243fc8ef117d21264778848905323bc41440fb91ee03ea023c8f7008d203647b880c90ab22dc42a455991b615623dec8db0f7921ce46d88729037239c40d47b991ce1ee243ec8e711611c3646c870c9087235c386484191a61c3241fc8d50e191566447855889d32204274483d90fe13a240dc87d09d10e0642183808fef21041c047f5907e0e023f8c83d070109a640d826881f71fc407d47f38fea03ea3e6c7f701f51f1e3f980fa808f1f1c02347cb8f96011a3ddc7cd008d00363dd800c8f7f1efc00647bd8f7a00323dcc7b90019399628d80871cc93c4623f8f108963120425844a9890212a23d1c74d0f45159e2418566892711fc2494e538e9e394a35ec74f0d7912be24084ae895712042554691890a1a42248c47f0921126623f8498892f11fc24b449588fe12522d7c7510b5d3bbe23f8eee9f07149c7c150218ad2183a80fc0cf119301542958e70916b232445a501d873e058c1b38118a03721943e8501985ae0a5a754c66f1d513f762f08fdca02f120425f8eeea02b00a440450139e6e3632808c3dd0e493aa62808ea8a01f14a476c500d89d613cc3074345819e2f8c5ef81c908e619d413282610416081c7278171068a0c3478948cb916e232a78ec52d1e39402e0a285c4a013140423f857b0931401e1858eb0a00b11fc26a8eee9fe305847f8500388da3fca800c0e11fc713847f14fff80660a5a051c045010e11e43e887e710e2019403380a101461284094842d1ffb0a847334ffb8ed60bc27fcc0870fa21f9c03280a1028a076c12e4ff380963fca7fbc693056a3fd635786ca9fdb02147f64ff3809a0e7a7f8cff10235399e0338065075e399a7f8c01700f13fbe2b48fea9fd312d47f485388faf215c3eb4fed9fd2) (ReplayFast.packedGroup 6 0xe7c18980bea1a72f7c5f18f6891df415c71a83451c1a1254714909b096e23ba82bc11517be2f8c2839057090214ac02a84ad0d6e19bc78a8fdd0f1e15f430b5057868a383408a8bdf17c638bc01f90ef1dde38a484d8def0d4a1464869905709ea178c87450d38a3200fc08a8bdf17c613cc82bc66f21a50d161a2901f1c5d0d161a28e35211638a425b9056a2271a4c2465101907a22ca506c47f0a0613da1d1d009190233bc08a8bdf17c635148808e35074638bc2408a0d1c1a413c3f387db011e023417b81a51bde363435280331d6209b417883d901fe0a5c153802300ae4072842c033023528361d18e2f1c6a320408a8bdf17c6422c7148a0d0fce1f6c432808d034a363407f9111210a13bc75281ff0406393c36886930d421a6c24787250ad216742b350858dba1a4c84251118bda0f740cb50e38a3e3ed2506c4810076045429090e30142007400c81db117609cc71b81f11b1a064c27984ef141a1a8436e50dd856a019a793c0351e4d28362408bdf17c622ec2558e370ac2147c39280a10bda43721d1cc81074637bc5068e0d05ee023c3ee8efd1cf2443e24a8e28941b320424a8e29096e38d41d18def092a38a46408f291cca0bfc177851b007602840ed8115221e13bc7528d8d1cae069450686ed1415443e36e8693091a11cc436833f0fae443615a8e74892b140c351803509290e8e640827521e238a425b83a2a1e3140c878510b85ee442604791030fb1441e82787e500c544163e791039cc2413a880c507022a2f7c5f1866f21ff433c36e50fd8e4a1adc36350fb8bba178c71b8d8d0313147c0c450f98d6e1a4287bc1010acd43d600e8296a1e714848488e72a1e31ab47dd502b85ee0afc8158e74a1df141c25b8e290d4615ec24850ed8d4a0b5c368500989964022875c35b0247048c008811ca1d33ac41368f1505e20c4c2f08fa6a1cf17842f18fa6a1cb0bdc15f8efea1c714847f28fb4a1c3080405f50df85ee023a86ec1f11b1943562f58724a01333bc64090091a8a135486a8e28a1b7141c36c8fbf8f1e1dfc7ee8fbf0e49435671784b321aa38d482b8e0d213623be23c8165007e04545ef8be31bde1a9401982a50232046c1b785690aee236424581a510da36343eb8201032639d42f682b50e4a09bc14b42a588f214640428bdd17c203d407f8d8d034a175446c808d0ada15ac3ec886f10361ee425186d30daa0a944775057819e415c431848d0d261b742758f48a1b308048244f4986163d2417650d780660a5c00e811aa1ab38bc01f83451c1a435484d8deea1ab2f8c5ef81150cde433c71785190966434c2ee85df006615fc0b2811b01fa16bc2e250d38a0e184c307878f0efe15a42b9848b0e4a218c137886f0d221abc25150cf8a0e1a8434d8fdd0c26183c866c77f1da5410e10090432091415e067880320ad430e3eb8e74a0af045482b830b05de0bb41e18019016e076c1008d8d034a0602804ce2f0966320467784d51c520e8c13a8f292011426e17b8e7920573f0404750098a3600fc05081db1cca0bfc08a904f1c1a0bb400e801302ca046c08c85850b7240ac1b84f298fce1fa43ed88651dfa236e84d808e874737bc848851b190200fc1158fb50fce1fa44328efd10e6123424580651cea128425186810e6604a41d78699029a2004462424d806a3ca20c4c1f10141056e01b86ad2011045608a815b0a16009406a809682b706240ad8d44831343348618115009e2f7c064852b095a12ac01388da82b704540ad819b19de02443ec8803219a06246f790c3009e39843f08823106608ac5ee8be10a42433c12680e11c1a0c040528e73000a010c02083a3056a009c03f43a386520a1421283a31d59433e08a8161022a433402790c3219d42361718340831312040cd8eb104da23dc17880f503120f0c21d8d8d1f4e060c3b785d90baa38dc8468e34a19b045471790cd1a8a0324024816f219e138408a509584da0b7484a50cd99de056c0cd80910fb239848668edd1c1943462c685c8a19f009c03d50cda0020452865ce631cc941860069061030543261668078a18f1e0c39250c58a0e1e2436c50c3899a04560e28114a1831de430450b98cf61eda7b4c4810a06130435184f7095a12ac24886d90d6e156c3b48f68a16f182424cc7730db1116e01b86ad093104560ad819b190233bc8458e2901221f6473087e11066116c706904f1a8a045471784810a56015485b82ff0626132c85c88bb1bde0afc1948447217f19ec85ec7b70f6a42ee3b387a2a1732f8c2958055216e0c4c5ef8311099612ac2d2839f04da1a9416d8ffea16f02ec12180be822b056c0cd80910fba3bf473c8def04da045222dc15b0336320404887d91cc21f8c22d8e2f0902407c6a281c90a423ed471a82ff05de0bb400c84cb216222ec37a86e7149b293485ac43f0eda1e8a22dc15b0336320404887dd10ce1f644378e6117be2f8c01f84b70a32123425186930dba13ac22d8d451cca0bfc37b86eb03620bbc72b8a4ca167223c3fd4ee18d423b82858c48108ee021426588bb1c6e1474820483f8d3222c441f50af89d61b72856cfdd09ed116e067845b05c20b3c78980b9017a0144187839e88b7033c1a3834108b60914236830d215702e4028839e82b707140ad50a99f4e1dac36f504f8a42413a853c78709d1406e34986dc849f))) (q (ReplayFast.packedGroup 6 0x37145f1850701f6066c0ce8d8d0bc603fc752857f227e183c0cb86150b7e16d43bf811b0ace239c00980b505d903ee640803f08f212cc67781151b8a02145ee8be109aa38a446c808d0fb21f74401886f1dfa219c73a8065091a0ebc0a3873322e61a5415c82790f72154c2b788910f9203ec41d85db03be0f240c051738e66146425084a3112b1544340856f0d3222c444a51718a3212827f6c5510b2a15bc76b889c885f140c015411d99de047471a81151b8a06ac04687df1d0e205c3ec887d1cc23fb45ee8be109c245c47178481085d45c6677811d1c6a3fb427081151b8a06ac04687d91cc239940b48fed022a0274013910f00323f92887c07b22d601fa7f6c1151b8a33bc640803b023a38d40d5808d0fb239848a58e3722e2443c717916f03b63fb28b7c5a10a5217a48b7510f99de047471a8c81022a37140d5808d0fb2398443787dd1dfa1f7c743917517ba2f848b984b7221d45ce01d806700ca00ec28d80a103c605248b951778a0641aa8bac1151b8a00ec0d58bdd17c212cc0328067028e05248a29173a296146c73284a101420a840f38233108a228c2ca88b70ba218128b8c1151b8a33bc08e8e35035602343ec8e611b1a07747f6c5211fd910be02788bb1c6e147c0f486530b9e452c316862f014a08f411f86050086010421783ab0aa221144518596a2df198c322516d8baa077483b817ea2d70b8c077515782ce3fca87dc019053140962b488d8a02705ac804c159073d16ae42288a285bf008c16ac5e301fe065c757843d227e120416f411d822a027428382d5033633bc6e2819d1b1a178c07f8eaf227e065c21e811c85bf3c5488882730a521c9411385790b56159a08ec57f0c1e1964113838902b2046c08e803306e10b566778115011a1f644018e6121f638bc2409025013a404c8ab8039000600ec45d8c811c6e009c0b488bf00f601fc16a8d8d01de0b7c0de9008a2d3205c3f5513d8d461242809c1151b8a077489e90129deb05a477a5167804e3af28b2c1bd1de90b56014807b00fe0b54077516381fe451a8b0c157073d457e02c839ea2af1484050514b8a3e07a405050fb822a3714677914b1c52454c6c6915721f612dc640915d81fe456e01391478afe451a8acc027228f05a408d50fb8a36011487d81151b8a454c6c685e30a0e2f7c5f1848d09161a4c2b486150c1e1e3c3bf91590fd221cc25084a30b1a1abc07f8567228d456608a8dc5014207a432c8e36a1f743ec4315157822a37148a98d8d0a0e011428d8bdf17c6066c04687d90fba398443380a103d238dc36e86590bc6141c34986a10d36123c2b4860d0efe1c9408391558b36159a8a9c0450a3645460ee819d229f02848a6ce630119452e7779025899640928a4c5790acd44fe283878f0b121852809c1151b8a076c0ee9012a04b33bc28384b3022a37145ef8be31c5e146c022913f09aa38a481287e70fd21f6c4328873011a122c24684a1094606742b486930b1a1abc6c685e301fe18542b3878f0efe451e8948724a27f38bc022851b19de04546e2819b011a1f64730913f014145162658e2ea28700ec0325141a1a6023287dce61204b04546e290fb0142076c0ee9024a27f077489ec1bd1b1944ee17682f1054e44e621d8314868b030c7504115822a0d14898c50b224b00b404d50718a163d9a76fc50b01b602621a2c34502de3b7a7dbc6bb095d3b7e1a29125022a2f7c5f18edf1a8a032404082e505a241c276fc345022a3b7c17282dd1f6e005c00788ee9f6f33bc1a291250106383476f82dd1bde0bdc04787d910060b9408a8027226238d4477801d003e03d407f8d8d0baa06940c188bf078638dc7db8e611cca0bfc1795137803a03d407f82f31b1a0f0c2ea81a5030544c61a28cef224a020c7068edf05ba37bc17b808f0fb239843f0882305ca0ad42bf9130a26b14a4899ce3706024482898c5071bde0454091835b06e20a143c7800521f61852897c77f225b1c94895c6b7225309cc34851278cde3d0a76fc345224a020c7068cef224e37bc17b808f0fb23984013807f009e3b7a893c0290d4a3e5c03f5057a0ae3992041c0e1010544962708344a10f00a48435123860e0bb2890c51f03e20292147c0ff02320a3c011511f82321d0408d511d8ed60f7a838cf1320e13cd6106852d1e69446e2bf8122a22f0edc1b848f781fe23da874c08f21a73ba424650578fce1f6c047500981fe23be08c811b0e820dc22acc7890dbd0e8e2f18f14868b33bc042811517be2f8c640900907460d1470690571c6a23bc71784810a56015425584ad0b1a1aec35b90d31c5211dc87488bb0b3a169471b85cf0a3a44546f782f7057e023c3f087d90fba1f7c411881b10ce3a1c36986d502ca3d6c24786930d2e156409185b10b0a1c9488b81a51b1a03fc88851178b9e2f7c5f190c1a22e18222acc5cf022a2f7c5ee8be117c60d6c14280090ab2210447890c1034a363410080ff1d4a4444277872522331cec37050c18b9e43027adc56909123d6c09151178ee63dea88acbdf00661a94758826d05e20a5c21d82db1cb143a608a90e91bde0bdc15f808f0fc21f740b288231dfa219c033848b000a15a4875d0eb050943a623b80550a5612ac08a8bdf17c605942ce85a521d215a42c288d90e4a06946c682010bda3a92874c11517be2f8c09183671e26) (q (ReplayFast.packedGroup 6 0x3fc011826704e20b3470682f7011a1f843ef88231d0e05a40b68569230539be6778faf023a35148c38e3501f6009c13a8049022a07640b484e100f6233473780af11de02447769136a30f03ec01391872317363407f9189837a451a8c3c11d1a8a14b471b8cef1f5e03ec02481151b8a45d470682f7011a1f843ec8823100643bc07a8009230b009c0b4857f2307138403f811f23030ad47d6c35b05090b3602480cb061602dc1088215059a0e7c0b38faca2ff04746a280fb112f012444b42a5823a351407d804917be2f8c1088215054a3f5c8bec14500fd45ee3c4866d0f653f5e1688fd6a2c305cc8b05175819645d2737cfaf01f604746a28cef05ee383418580cb1cde0bb28bcc77f1ec941562ea90ef0ca6200c82a5175861642328b9c3d905e544562ee8f14a1a7147440d50b1a1a602427d7cdef1eb203ec014811d1a8a012475ec2dd1d793d6627080fa92270c447d748c3843608741cf416d8ca605b244bc0cb1ce11fce07f81968b4f1f441b4c7db01190a7e2d3856681f733bc64081151b8a04746a280fb06d206ac04687d910fa0a7c44b8e29096e38bc24087f2912f03ec24a47f38a56015445d84ab1c6e163432985cf0fe6076c48947f3823a351402a852b022a396c05f830b01e50a9608a8dc503b6085c11e86531c6d0a7e14f8cef022a37141b481ab011a1f7c74387dd10ce1f8c07d811d1a8a2f745f084951c52122c246856d0ad61a541528e2f0902015445d8e370ca6173c85886070daa1a163e488eb0ef10a96677829f022a371464080fb06d2125471481ab011a1f74433848d0d26122c2b584771dfa1f64437808517ba00fc73a82a500ca0ad413c8175028e1ee436587c70d5e227444b436f828a08f214fccef190204546e28369035602343ee88671dfa1f64437811d1a8a02145ef8bdd17c22f8c6f7836f02ea45cc71484771186003c00c803900aa01440298e2f096e39d4245848d00ca0ad42b6856b0d26051c0a482990fe60d9c3dc839f053e1a1420f869911621fda461cdef22e638a464080fb023a351446184b71c5e14ac25584ad0b4a4452461cdef22e638a41b78cef022a37141b481ab011a1f7c40b87dd10ce03ec08e8d4517be2f8c245848d0ad21a4c07f8033118638bc240852b117612ac0118e370b4a09ac3298f591cb602fc07983370da13d6601980ff03b6085411e839f028a3d62461cdef19de45cc714847706d204546e28c8100660dbc0d5808d0fba219c2468693091615ac2b681751dfa1f64437808517ba00fc73a8065056a051c3f987b904ce0a5a3f9c7f30f8e230c44e86990d02225a1b7cc8106d203ec08e8d4521e238a41b780551c5e12dc152436f81f643c471483691b1a17546778c81022a37140d5808d0fb221f408e8d4506de12dc71784810a5622ec2558e370b1a194c0f089138a3a18b21b7c0fb21e238a41b485f1022a07646c68cef1b8a06ac04687df102e1f7443387d91006122c489856900660dbc71b88bb054a38ba8b9c0fb21e10dbe08a8dc50ca60784877823d01ea3dc21b4c0fb190204746a28cef022a37145ef8be31c6a0dbc717852b00aa12ac25685a50b3a45cc0cd819d1b1a178c2bf80ff1d4a085435b86bb073e05ac091836922221c928b9cc8101f60dbc7178481023a351402a88bb1c6e14ac255858d1c6a33bc04687d910fa45cc1d18d8ca2e7147408a8dc503c21764319862d0f2a193c3c487aca27f213438650ef83c23d062ec817e86df38d4877836e894b19b4306436f9c6a04546e28cef023a35145ef8be31dde38a41b7909b1c1a141c252819b033a36342f18ea5042a0844727830b06820bb40568f40894b00fc23c88d9011a1f643ee886f1dfa219c73a8065091a0ad40a386930e661b2c35784a3094a145c7f6436f9c6a04746a28cef17be2f8c6f7913f1b1a178c8b9819b0afe00cc07f8ea50236065c0908215042205ac1b7839f00a609ac0118483090a13b4392876b0c2945ce01f847911b202342b487dd1dfa01940a2803322c944fe677803f08f204546e2819d11b202343ec87dd10de219c8b9848c81f703ec8a2480982d63d6207dc0fb1902135471484b3022a371467781ab08ee23642b5856d011a1f74433848d1dfa1f643f1808517ba2f8401f8e7500ca051c152817510121a5413c87b90fe6210c2e985190daa220a44bc4a3094a145c2ca4809896603ec64084d51c520a9401f847719de04546e281ab011a1f6443e886f0fc604746a280851012076c10b8e370ca6145c2e7862f09461bc4441480999de12cc64080fb09aa38a408a8dc51bde06ac04687dd1dfa00cc73a82b510ce12343498f9719de12cc64080fb09aa38a408a8dc51bde06ac04687dd1dfa126c15280ff006639d415a8867091a1a4c08e8d45112e03cc05c84f11011225e08e8d45112e0a5c1378fdf8d7a1b22152c1151b8a320467781ab011a1f7477e803f00ca051473a8867091a1a4c23b88d90ad21f6440185f1023a35140428d8d03b217541528def213609e470687b901ea046c0078013215e0c2c05f81db03020f0c17542a58be204540ec8c8119de37140d5808d0fba3bf401f8065028a11dc46c856904ea00cc15248e780a2014c1cf489784d60c3401184f1017d0a96152811a8bb708547ef40fb81f645121e4c56f03bf225c42140fb9c6a04746a28cef022a) (ReplayFast.packedGroup 6 0x33c1068262a3b719bc8ed51dd8bc6183a8edc47323b31e243db487f90fe209a8ebc5e923ab06e475251d3a3a23c048d951d1835602328e7d1b10a6d47362d18142a39741e43e74ea783623a9a8e4c0cf040209728e3c7bd0fb94716296820d0171470e2398264a38311cc1a351bfa0f222128dec65703ba14548da8536a3771fbc44651b9903622128dbc0db1d4146d64428e611fcd46ce32b8536a3631f5c44651af801a46b63e387f0a357207c006828901ea3e8a8d4c7890c19469e4398888a34b14b432251a19e02023a892c5d5107941a610690688b5716ac2ca5101a23e1c927edce6110553bc628f81e901493a0635d839e9c6f3a042464e359cc23dba717c01700fd04562f4822681f703ec28581150336449407d4e298a3612dc7f38ef1091902b627980ad1d49383607e839e822b045489880fa9bdf15a43e0c16b02351936246886b10da208c3eb8287000a019a08ac7c101f6142c08a852b00aa120427b81d30372193426584ab0b3a17bc3bd86de99034404316411581f61f04016850b022a32046e2c0c1012d36360b48fda822b03ec28581d31c6a38a471781151b8a193471b8653037236342ea87c1005a12dc04b80c51c1a46846f78e790fa22194453848d0c0e468e3498498a34303ec28587c11d621a947ce83130dc2467e3b58fa69c5303ec8998e288c9b1f0432680fb233b03048cdc02d2333142c04b464d8f8245fc3264f49818a3d228cac2b5068119363268e2ea26b1f5c033464d81f6142c89a8e29190212dc01f81b90f8200b404b80c51c1a19346f78e7923231f44432909fa0361232326c0fb0a1614b47588f9d01560c4c72b85191f4e179c3b5864d0dc2163434984a1213e12328c7c6630b89451610d80b8a26b03ec899c02d0a0a463a7b8c5e709ed3dbe022851b01413d162d284aa9e7f122c79f80649a8b174c2e884b70942019409491448f831f0428580fa97c314847f347c19a8a46447148be10f813cfe2b48f7097c32f846c680fb005a3dba5f0c05d08ee021c08a8dc503ba2f8471b851f0bb23d1471a86531e7e1f9c3f58805107a205c45f8181047a08fc07b876508420eac0a787f9108e0f2a79fc1151b8a07745f08e371e8a38d432985d90a3e03ec016914b0072000c02290ef1c5e201445984cd1e7e18b4706858d226a12aa7a2cbe11c6e03ec01681d31e8a1f9c40288bf01ea451a7a2c0fb1d2a035c706913317c304546e281dd08ee021c5ee8be11e8a38d42ea91891c5e011428d91950ad202848b687e701f2201443288a7107a123c0c086090eca1a0c3968684a32b146c0228f451c6a175430c81151b8a077423b808701f600b45ee8be1014245b43f387e901ea03dc07c880510ca20f443981810eca0f0c0b4811f228a12cc7ce82f10032233488cc3710d4244628a2c48b091a1284251856d0d0239aa734c4e101011f0607d802d228a351404391911c52320408a8dc5007639a471b851f03d2452c3f387e91dfa21cc3f588170bb220140c088bf01ea03dc07c9195116a11dc41e8765233238d4329862d047e165c21087c11139466607d9197805a074c04d5195822a371425b84a300ca019c15181450292219423b80fb005a04546e28bdd17c220f4245848d0eca1a1c2b4873302361c340e988451c6a1084329823e9cd303ec0168e69228b36347b7c1b9013539a66a291911c5232047348e2f022a37140ee8f451c6a17542409145117600642908fe70fce20147b78180a28b39a48a24f459e8a03ea734c1151b8a077430c803b08ee021c07d8bdd17c212dc28d8fe70fce1fa440288651dfa21cc03284a10946051c7a28e350baa45b441e848b030203e43b286870ada39a27a2c5dd1e89464e1cc8226a32303ec016918f89aa41aa152c58305493cee79d84411f01462e316858d095546260278481099a22ea73ec5211cf9461e1d38754a30b029c17f82eea2ff01548b1c481099622ea7d7c56909153d6621e81969e7f03ec677c0d7012d2f8e349828a97bf1fbc45742cd83ba3f9a152c4bf0925047601885050af6135424940fb822a371467780fb004e04740cd819d035636348b18e34823b03ec013811d1a8a0b342958cef00922f7c5f191851c6a02343ef88171eb212ac79f88cd054a02fc2d289129e7f04746a280fb00920b342958cef230a45fc7ac8d8d119a04540ec8faf011a1f64401802704ea05a479f518581f6009c8c5811d1a8a0b342959184859b33bc07d81151b8a0b340cd819d035636348ae8e34859b0b3407d80271c5e11e46778faf023a35140248085022a37145ef8be322fe383417b808d0fc21f643ef883310fa205c8c380ff231238d40b484e1054a233403f80bf056a0bfc1968913028616342d185191c6e173c329918d8c561b9440d518981fe03ec0139188a30f3ebc677811522fe02343ec880301f6009c13a811d1a8a01246c6918503b205a427088cd1e7f3cfc477518599de45fc04687d910061f844118faf19de383417b80fb004e09d408e8d45009204546e281690afe13844668f3f230a047c004826706e243bc011873b1c6e13b427a91378cb2183279fc11d1a8a03ec02484e1119a009c0b4807f022a37145ef8be301ea03f487789131fae38dc10e8f3e9cdf1a4c41042cd823a35142968e3709e203ec0138cef1f5e012408a8dc517be2f8c8c38e351cde)))) (q (q (ReplayFast.packedGroup 6 0x4dbe3ac879aa6db145491cd23901194dae8dd9120a6d305dc05053678ad2123a2d3c03b0b4e019a9b2c2ff067d4d8e3499140a6c3010402187f4a6bf0244200935d90a61f7a9adc78b0dbd4d6674e87aea6af1e4c36f52258882489272ec0d91cb94d562bf85c29dcb009c772535386663a34048535185620c529a7c7a1041e192298ad3150c594d363f788b8a69705849a04fdb814a3f6c1975349835602421b1c02906c60b641495347865a0ea41974fa185ea3e829a2c2f9035e02429a1c0490182363275ec0291d79480e2f19202a68315fc2e5533f896216cc25652238cd6488a99ec39f12260f3c175533b857e0bdc199533987a6064299bc0f7024e05fa902c1bb24094cd606892229d3f06e474f52e385ea4b8a999d04f06024cc2881d10311094a0628f9280a6633f6c196532f8cae14ea84bc3c3212d4cb61df82e6a65714ac02a8e5b0956076c2c6862ca6530e6417352ff80aa222c97f88cb09ce1be2831c52920c54c9e027807ca64b0f9c11f5323828a0902990cfb5054200ec0508065024e10b495351b9876a3fca29ad1b90a6948d62409234a63f01040f180a0a63b05a404051cba396019298dc447047d3e5e0078f96a633146496a5317809e12b298ac8b90fde0282989c20b1c9d46c628a803b0a7246c403353118972234c8d88e74a61f17540ee81809cbb009472e530d820607fc0c9530b835a3df2984c36b05254c1e0dd8f8aa60b0b241358292a60703f40ab811ea6031aac34f8724a5ff14ac4458885119621f4317862b03b6163405f84b105fe1abc37f52fd841a168405f84b10c8e0bfc35787950dfd4bee32892f98a2214ea8f0c50f23c14bde27786dca5eb0d342148844a5e707a493c52f183ce3f9a977c3d305dd4bb624181070bd6064c27b81db0a1a028296ec51b25b94bae27e85469fd71f7477e87d910de00fc28c80651fd612827ddc4f91f754ba62898538a5cf1b5441f4f49818a0c2c7a49035012d3d262758f48a5cb142c854c09700260bb4178830921514b8e2258332a58b13fc06f8e968b6f137401280d90a4616dc96252e18baa06840bf52df835202427c0c4bb09153cee7c08f3b2449462e2e7887d1cc2194c8a581e90072462a96ec86f1cc2011490e80a10b1a48da96dc03b1ffa09fc033467189f619c296cc26d07a60bc296bc5230cd613142a252d5807e128a969cfdd0c1940860cd9020a5a313ec46852cf8172098c02880531e454b3633b854aa5971a9436d52c98cee172a963c2011cb54b1627f84c901b21512961c1ab2147181c85188aea583041c2b352bf89fa3ef295ec481097e22ea95dceed01194ae6230833ea56f1e2c36d52b5a4560242959c5dd2353141c8d44375874a05320a9c12f116d052e0a9837502953ede02c8fb6a2bf015c8af52b18a0a124a8eec1c123b94abe76c87d8a55b148c29285aea017163480552ab8bba14a432152a9897600ec28a87d90fba398477e8e730142019c93a8127085a0a84953c3af1d894a960d18ed8a547059409152a1807614548e7d1cf00c94a7e26e929d82d2172a94dc03f096e019294cc01d0026047a7e7c0331f9e0a6a94bc26d05354a562a8856ea52700ec28a8fe70fca49d2948c19d01194a3e02a852b09554a3613f828108054a2e25d8536a513144c38085389d73047c00b8eb8a50f00cc08f801d05314a1628d921ca507145429b528183e23f9a93fc2fb012149f60ea8122a4f714240eb809aa4f300ec8e58066a4ef18847f64135a0b649d2098c1350262008a93ac4bb00c949ce28a8e729e1b00ec7868e72a4e3221429c4ed99006398428f8ed8a4df47bc8fa8262a4db1a6c7ee526b8ea21712934c03b008a309a09dc13b0045499e1ab82731fb949962bf8610a4c700ec04f52618afa3f7292fc31d0542108a92ec5150149496e72181f11a99496628a8538a30f1cac8c35257908e23aa92ac4e10b91494e779848aa4a3143c29c524f808a00ec63a524d8076019a925c4ef0136492600982f0a48f00cc08c524581fa0462921ce611cc94906890923f9cbe22fa706c0330246046c1a98e0ca47b3fcc03f523b8902462445d805501d148e601d9079a0f21f6291bc1db0c8948d602a88baa4670ebc0a65231838e11ac12f522f9d3605fa916c1a50baa05fa915ce890c0948a62ea8606a44f173c288883c8c2f011425146118c2213bc30b522580f601f4153916099df009467752238a4e1512910c30b243f119c1a1521d808a128290dc67b08d6099290cc48b1156181290bcf010a753ff601d8fb50142019c032842d024e0c647fe5215896a46ca909c8850a6d48460b3920f86ca0462864c0e1219148362779204a41700fc25052099e0a122a903c1a50119481607f920387a6065a677c50b19dd48060118f2105560e7a8ffc76909ed47f601a9177897e45da8fdc4b50a6d47e628481cd0c1d47de27d86730a9147d62198fa6a3e7015429580ba8b6f013c25585b700f547c639d876b1f4e0e1421d8eb106e147be0c383de905319ec2e2482789fa150a17ec2c505fa20a441351ed806e09b43539018a3d7469c46951e9888a1e8a8d4c66d2351479e01c80b8a3cb011405051e38ee61b7a6a2c03f0b9e35127accf591d4921fe162887f0d31478601f84770fa221c44438065094214dc0a38655046e023446c87dd1fda219c399848ca3bf) (q (ReplayFast.packedGroup 6 0x148c27e84f68107148423b808711ee173c5ff88bb02d2020c26e802727e211dc5a6916700f64ff415a80e516562d6c75e910f0a4612ac8b582dd03362d4c9f9808ca2d703fc08d85b1104d3af60438351069e50225a6c52108ee021c1a8834f003200e43de8b418fd229ce7f28e7291ef2d0445d81690106137401393f1069229cc5a680ff11ee2e0c071867927fa06c4a0082652372046247bd3f116822d3445d8169010613740138477010e47440d587e10fb2471c4118039008a459c03d8c0b056a039429188f7179a4fbc17b93d0968322ec0b4808309ba009c9f88477010e462475e91d103561f848e388550072011403d8b4101ca17a45dd93cf240a2f6a75ec8bb2312020c330816909ba148423b808706a20d3c88787bd0fd202840ed8ebca21f00e402294069d7b4fc404188bb08ee021c8e3819b035e5014a074bffa3a2194c0f487d91cc221f440d80a517bb1bd43174ab78dda18ba479c5cf0ca21b9c37a92fb11e618ba470c6e71ce5020e04188bb0a4211dc043809d06a20d3c0b488e117fe01143de91c70fd2066c0d781ab1cfa02845ee8b751782076c23380e104b523860b493f11686009c0458349009e1334147910e810722ec013808b010e02749fb8169010608ac0d593f927d6443a041c16927ee4fc42908477010e0d441a788e116de2d0475384e10106302c5dd86510e0214ec44387db001a437c01c8ebd1735238602784cd22ce0ad40b4802700f6022c04e834922d603841478b3505ba0c043808e8f16650a3e02784cd22ce12040b4802701fe06c488f828f023223341b88e7f11c216940ff814291c3013c46688e11cb21d4425748bba316148423b808726722aa4a0693f723a206ac32b8aa30fb21f6c3f191c70902398444380390a6e4cbc25988bb156e173c0f488830dce029299cd3f10a4211dc0438351069e00ec9fa87bd238e2d0c3f4819b035e03fc050933917b95036a09940d27e214845548a7f150a4fdc753816515462adc32885cf282e2a5c0d7808d0fbe1f6c74388870c0a14dc2b49419896641faa0bc48114c2505607f8e7f08ce06c41e9937d05e2105c17781ff0032004c1b29200a8274fc423b9411155229fca098a851d4e2adaa09c70127e211dca088a7f25f6221c3ed808f21be0be454592d9152d50460438351069e00ec82787bd0fd150365e093f51525462e2908477010e0d441a7918b00761ef49f891c70fd2066c0d781ab209e02840ed940f281a2cd49f28baca81f2cac9f28b60a317462c551804508ee021c1a8834f0f7a1fa43dc87d90a42471c8e88e7d0142066c5428a9303b6503633c816501ce09728c5c4c50a46022c04e84fd104e4baca0584c50a4614842a3854301ce19845428ab723a2462c3ec540b8cf203a2a04c7bd0fd239f29f4c1a527d1501e9fe8b6e9b1b009c6c64e6d81ca39b2a02c0e304b9483e0b5920ea7df2e6c9f793fd23122d4c9c88baaa79f0be49e7540385f60a2aa00c1b104064df4219825ea7ff00cc79f53fd81c63b6a9fdc48111754fe623b8039009e471c0d58b6ea7ef145423b808706a20d3c02284b50f72471c4318885091617f429b53f58a2a11dc0438351069e00ec3dc91c710c622147c085fd25154ce60ed9338a7e70bdc3f0882327a14fc60d292071dda4fa277ac0271de94fbe2668b9aa7d712cc9f591d10fb6221c9c284cd17fd4fae259847711b202342b487d910064fa49f593ed099a2dba9f6c02702c240da9f5c4cd16814fa61a8834d1fc54f9e02291c786a20d3c8e3808c84af137c04182e304ae152a9f2c0ff26714f8e32f860ea19303fc0cb8ea5087a009c0b0930d21914f8690283d30dbe1b7488885eb05e21cdc74153df899a459a984c03326114f761a7834b0515116e2c1845aa043122c810808ca7b711dc46c53d98f124f5e0e48610a7ab195c302464b8062192a9e9c1bd1e6d3c7e1a7834b1e3d4f461a7834b05094f3e1a6834b0352112c1fd53cd807e49d29e5c50f09724b52911c4fb244544de2ee9136a793178c0e186149cff06d473f53c7879e0c2417553c5879e0bba96bc4fb25ad3b6e0138edaa787009c06680491b194f061808e8ea77f458403f53bda65e3c049a453bb8a4612aa9dcc52909ed4ede26d92eaa76b13f42a453b390c621b473087d71ff94ec6283860e8213042401153af9c9e0d1a9d6c5110ca214da9c7c511271d4eae01d914a91d303fc0cb866b11d140660199018a753173c30353a789fa424a9d2c5e309ee3d8e2418f62a74714248cb53a18c5e1a0c2a8875f07914e7e24c86069e73135479c539d83723e2a9cdc2bf26214af602a92bc9f77134c7dd519585fe46527ddc6a71f754e6623c85cf0a2e206a753c5e91d4d3aa62f181b71d5141ae28184d320d54e5e33c8826a72b173c30453938a0612fc89e53918a3e462a22dc50308b546d628a91b52365477628491dca0fb0bbc05f818f831e41f29c7c6550a6d487625b921ca71b00c42bd92b0a62b07a428f86530b9e4c529c5c0ff03314e262d085c2a70f134477753858a2a46ca9c1c51f014144d689a886ca70319e42a550d38b9e434a9bfc2f701214df607f8190a6f719e412e503d8902016481e53798e5a1d743bc4cb5997a32d275dc3b10ead211e4238ebaa6ef1c9c3aa47318e620d7a9bac85f0ef14dce1da93718e760dc212bc257068d) (ReplayFast.packedGroup 6 0x2bfa864c1a92281032e041917514c6032c584835106920d3c23b808505f6443c9f3808f0d26066c0d181a90fb24bdc57a8af90f7200e48644897896a4fbc92840cba1e6225c065808322ea2c2404181af27ce425457f48978196225c5f286dd0d26443c987c6a51749032e44b80cb261d4f7e9cc88848197020c065802708ee021417193dd15f206ac8e891c70fb600e44438e6d163248549ef8b12a7c303fc0dd93e08197032c979530f81062c84065889725e70c2c36f82ef08120d0a44bc08308ee021427584ed25e64c3c9f8889716122bd40d780ff004e471c01c8023035e020c9f3826d15fd4f9e04687e110aa0d341a582fb221e10049b9c693269f1dcc36d530f912e2c82979c08325e54c161b58294a6074744780932ea5e713bc275889716424fc49028af491e71394479507d89e641f292fc3a924bd45b60d0916ca05f0224817502d811240b2976c51f25e548562879214826b12ec09a505583424152736c4df1cd9095e0718256a43b146c90e52bf83424c3a958c669269d484601392108f9b0d443e64269869e09a23e3c3510f8d47c60139302a2ab00a498246178a36185a60bc525257d301e20691f085fb17948aa42a5806a0a9216fc41126e50b5601892b081070b5487982fd05be020c23b8bc728222ac217ec2d5062e43cc16f82d507c2020c23b808706e60d441bc834f156200ec3dc87bd0fb21f3c43187e9011e4bb46038c17091a019c9f382fc982f00ec25984bb181a13f429185430cc219e460b914b16f94f9e349827f0dba019c27e84bb18194bb61b98379096e236c17e80669f3f0d245998a6526010b7e16a90f305bd3cde8908e5f9cbe061216fd09505be020c5e38f371f3e301c0278ba521be0c043ec8e612242458c60b4f9f810611dc0438351069e011428d87b925da1f6417f90df1f3d3cde16f808305aa02745a483d325de0bc41558315088206ec9be4b9ba7de14e216fc2d521e60b5417193dd01060b7c5be8c071e6e2e6a9eec0e12347119c1a34f3786a20d340ce93e69737133c0278481010629c417182d516920f4c9778027119a03fc0dd937d061201fc099920085bf0b540418477008a146c97682ff25de42345a480e122a62df216ac2d5013a0b7c5a6c6a515473ac41368f9d08760c541658ffe85bf0b7c5a6850705aa2a8c23b808706a20d3c9fa808f0fc21f6441187b900764f7454548078d26431216fd0951e6e2d3428382d51546201c23b8087013a0d441a7834b23464fd404787e10fb2208c3dc80391736133c01388cd05be07240b0807f11de0ad407f828516650b7e240834914ce2cac0de80ff05bd2e6e9fa8b9b27bb406c9ee53f585f20bec5c351a3869a0d2c0d4808d0fc2208c42a93cf170e0bec9ee91a308013cde79b8b4d85aa2a8c403808308ee021c1a8834f16922f1c17c808f0fc21f6442a87b9279e011401d8b7d180e2d3455853f38a423ed29f7cf0509194bb60438351069e1ef43f48e729e6f2a8c4038477010e0d441a780450a361ee43de91c70fb21fa40cd808f1cca028417d82ff03b63cdc7588b3285ab2a8c16a92ed276b141c2ac52ed810611dc0438351069e2ac401d87b90fb2023c17d8ba5231709b43529018a2bb0b8c352914789c21b4216ad14705c645742838aa3100e02741a486dd21261b7c349869b0d421dfc8878b33173629a43928107009e009c0de84810bc6008c86482d4a21f0bec887808ea2bb020c5c18c06a28f2a8c8c58477010e0d441a780450f72218c40e91470a0e4574605834f06961b748498693091a12dca018a8aa2bb0d3c1a586dd21261a4ca018b9ea28f462c23b808706a20d3c02287bd0fd21ee443187cf0fb2146c0418c0d18162ac47da88db05fe3e7e7588ba4981713f417180e509be0d1c2a587ab0dbd2a8e5518bad181600ec54b808317ca201c59d8f77837a457275ec133044d302e23b8ebc97b71a945c54aa381062f944038b3b0a0e29bc23b808706a20d241a786dd0dbe1a4c39b869b0efe1c945518a9700761ef48e387e903364bb2551c08317ca0b8c5518bdb1707013c9ef4aa388ee021c1a8834f008a1ee4431848d096612d407d866b01ca152a403c08308ee021c1a8834d069e2a8c0cd81a317ca2e0c5f481f10bb2061440387870f7a1fac01d8a97004e448417f82ed003a451a5c1c0831546068c5f2850703363e7c5c146678a4a199c9da4aa39706020c23b8087238e023401d87d91db22a8c6058c170a0e4fbc33a8f76a7df020c2bf8c169eef02343ec8ed90106305c1a8834d1006060c2e68f769817020c9e8918915612a8e1a8834d011a1f6440181830b9a05f40ed8ed90fc221540438477238e00ec0228b8301060d2c5ed8c071546302c283865f02c2072412f8613088e1dcc1fe4b8386a20d349f58b8327cf077499cc08d1dda05f25c1c477010e2e0c9f38b6e97072e0c5ba85230902020c5be808d0fb23b6499c53eb833a068c5b04b83a316020c1a8834d011a1f644018ed902fa07745be8b8316de4f46294848122294d5e2f181b70c254ce688a8b82a4ef10d418a51e58f264f228dcc7930dc1462e1a7808708ee0d44022800d10e21ef43f487b9110a218c28d808306f61c0c25a91e509164a0c93b84a0a2d7437c17b910f8fc2208c9ee50f38a0e4d5a5ffc03b21e52d361a4828e91ef173c31648bb8902))) (q (ReplayFast.packedGroup 6 0xddc1bc869f0d560d241fc819d14ce3f747ce8f1507aa120c98043f98d3e1aac1a48a651fba3e7478a83d509063e7a1bccb531666067499c808d03c21f745d588670cb6177477d848e86ef178c902405f8f261a4c27e87bb16b60d3c1a58477010a0fe459a819d267202348e3914103b61f847c188231526017c144415181961a4c056815122d61c241bb834d03760f4c97793e5015626321bbc0cb0d2602b40a8916b28521f74433848f0ad20de43e58b7c82a30d3c1a58477010a2d6c5e3941b0356474407f81bb238e45043f087dd1046219c247856902a20a241bb8b8682a312cc01c82b500be459c54940cb808e032c3c9837281970544065837b8e164fc40fe8b3281970544a1487df1d0e0dec06587cb83564b645a9470b83fa2e92065d2d9008e13f45a981bb1f16032c5d5470381fe06ec1bb437ba5b22e921bcc19b03562e9407f837780660dac090415182a2011c1a6834b05ee437c3f088231e3e0dcc1bb837903560dec2078415146d0dee1a6834b13ea10344fb4379a7862a121bbd3c315610dce27e86e082a3011c27e80ad16b646e402384fd015a2f1ca0d91d1035606ec7c587df179a3a1c065c5cf0ca64e7a023c0ad210a1a4c50389e3019608ac8428693015a020c385837b06e60d441bc83770e060d3c23b808511c645ac53484bb096a2f6c17c808f0fb21f743dc88670f96011c24788110ff222440a88c0d0e1217c42b74c0d845605d410081f702ca276a5cfc5ed21a9278e87989e2968701240648eda93c7421434989e322d6032ca0b87098e124fc498749e381964214056834914da278c0e7866f219d278e05680cb282e506a065d08501961a4c05688e322d62f6c17c808f0fc221544f14a69891a219c4449288819743cc0654a07978245ac3528b9e8e131a9459943f98afe4f22065d085015a1c24589941f16261a4c04193e707f21f843ee885510ce123c30088e322d6032c4f1d3cf0d4a2d4a065c0cb16c1238e3498bad221e1eee3528b868e1342141f087bb140e500c0658c0d27e22d0a065c693011a1f74433848f2282021423b91c701060dec1bc84bb096a1f2c02388f111221c2c38487030ade1de406547bba10a1a4c05687bb178245ac96c8b9e8f771a4c056808306f60dcc1a883790e060d3c23b8085284e45aca1487d90fba1ee4433848d097612d43dd804711c61fe43aa837b06e60d241a692d907a64bbc5348a8b06220c4c8b0814f13c550a696c8ba523a22d4aa13cbc716b647440d580ff03761f748a088670976123c549856922b1423e178908f05d9509614d8297076e244aa11c21727a550862b491a8a5f3195497c541f978203ec5ba91d126ba4f3aa0ec5130a750fe6047808d23a20fe45b0541b966a4fc45e35417838e504e10093e4a82313bc370535f89de1e2c3705085815a020c97b86db0ee64adc862908516264f9c5e0935f01f5421684293f128224d7c86c8b3aa6bf0d341a5935ea823436459a53e7869a0d2c58980cb16b62d849afc2f9035e4d7a842c34d06962f945e382f9011e1f8442a8401034643645a44b1397ca2f1c5be8a7b85f24f3c9ae808e83fb00cc1b59296819747440d5865701961f7c25d91d31d0e138c30340cba7e20dec1b9837906ee11dc04291d10356195c3ef87db238e205c74388870c0e48542e787cb008e20443fc81fd029e08f2056c0ad0106504458480cb163213f436e8693221e1a9457f40cb810602b4a088b09019629ec531835106920d3c23b808509764214349848d2282443c431819b035206bc0d18aff0f722be45908af5006600fc2f180ff27a64c345898203207a4072842c083015a42148628b20a10b020c05680cb14f6504458486db0a26504c57c84bb08ee4fc40d78af511b24f9c07f81b10ad22bfc0b29084a82712ec04191d30f122c82a08c0ad281f020c531834921e62c849f88af5281b06ec9f0d20d27c1502690b808ca80f167439254058a5a083405e533986a20d340ce9338a7f314b405f52f389d61b82855c39f1c6e014407e84f1004541f639f83709c6f3c4c8554a97a15e02fa538c5730c2929863a786c8941308447274a03a16a1eba056c30b05da0064177900706920d2c05680b701760d041a1843709d614b497986df216a1dac16f91f523de08041088a031c9e1e2453f8a66815b401c18580cb01a6033c50480ad15162e7c5a98b8b0976144c0d491d32282201c5d240ad86160bb400c900701a6033c504907d00420bbc0658a710a26298419f8e370d26443c5b08a970976474c8a08be503364fac78a80ad167538de1a586dd0db613ac283876b05be02fc8fa91ef042e42d45018a7f16c206bc5be4a7f835206ac5f24a7196ea4fe407d4a61856a0c2c80380d3019e28240658a610d26443c71b84bb152d2986289830b200e034c0678a0905da006417780cb06921b7436d84eb0a0e1dac05f843d07be08447278a6114ce29c425d91d29413032c97792b70d2611a419f82b5141229fc5cf4a09869e0d2c504828916ea2d0c411819d0fc2023253fca8b16a62ccc25d819d228128261a7834b051238dc41184bb0fc22a149488a7e940f2cac9f88b7c9407282450386ed1405500e0d5819d169138de1a7834b1c6d4ff63dc87cea7f306a49f353f79c9e3a7419f4e379c6e0a229fac461068d457626f92ea8197020c8ba80cb22ba) (q (ReplayFast.packedGroup 6 0x43d2a3bc169268151d615a916a8f97172c3e586d0a8e74684928541f811e494c3ec87dd0ad2507aa38c86f279551be79187b70f6a1d9c3d191e908863c62a36c129029a224c94a43b5876a0e7aa35c08f28d31f6c4439288a8cf0d9409154658a3a238aa31c52d041a02faa30c1651ead517e2c681db11ed517634986c89eaf19ec7ab545b86ce048aa2cc7510e9a191aa2bc365078151560e4811aa8a705940e3836b02455146451944f90020532458c2bf0e024c4244fc89f11621a62a0fcefd10de507a745c52b1d1551362c6942ea89715a4a24c58d10514b9e36992e6a88f032477d5445a6e2048a843c0c9009205bc843544383b64f4a1e4c19f21de1eec1e380f9079151060a28122a87f11dc4378d45103550f600e92469cd715b42b58e6aa87722842ca4831902e20c2a1cc4cb265550de0328067028a0ad4943542b8aee50aa87ac57f21e950d69c78e24a86707842ec862ea86316340a2942f8cda1712a16c0ff044550ae08082fca67b03f499e542992260bb2a13c26f0d21507e905900b279950769f89310a83707ac317540f8ca231820efc55103be4a52a01c5a109614fc615a93eb805e3caa859c3af2166053a9f3c121003a0a6a9e7c7c911b93bae01484e11dd54f260818022a77f0d641a9811ea717195c7124f318a723cc4196535d8de218ba99cc02702ae03f408d533582d2171a989c21b043a3f5c8b5530f8b1a171a16cc56903361812164c2d905920e7a969c1bb032d49f6099839ea4c301248b5524b89c24efa8f3c04922f946e61369308a2fb0b748b5c4e122cd451601180fd122506360ab80fd028504e609c818ca1570784855510f856a45f2740c4cf119a3a042564bab80520b645d54293803a0a4a87ac36b24f942ae0cf8f7c8f6342ac78c8437088a1ec2855c443086a1ec2842d085155e12dc6025085897612d45534a6d8a5629b27c1c5d51f053f0e17f91f29f3f03f408085ae9ef314247bc4f8383421812757c13302063aba7bac02702d203fc0dd811a9e9f02a4011429d85960a7279dc2db1f2d3c7e0a285c69df701246c6462d83c217643164ecb87a606fc906924b1e9e026a73fc0ff0372046a640c0ff0376491a606c5cf0ca63202471c08911c52f962f4938a97b719b48ee4bab86ce0a4a5d2c43d04452e2e21b8474831b10f40c6822296fb012406080251e752d4e30992610c212d260d4823e966b01240148f209667004487a4b27807243747cb4b21811632f47e14b13835206bc6ec4b09a7160762583c05122892be62ea81a50c0d2bd60e38ab188ce1072549c4ef0dbd29b63a7875100aa12c2530c6a505ae298414a835314d929fe0488ee90915082e067830f041602da53dc5d50b9e3142536c0cf215e29b4186830f1c6e29be23682e1068d29b606780bb017a0d04028931294d31e4c36d4a67a34214e2532c4bb096a316a531c0510436168c07e8159028528de3a784b0940f141c85649f7835605b24fac4eb0dbd278e28c920a934f4fbc9c748e98a22238e2ec881a91230dac7e782950f97051415a806a8f7b17542e78da28f7717640f081808e170c2c17747098c0e182c27184890a6d0fe618592ee86f70d641aa819686e736c40d28d5e869712d429c4349896a49420c2c67b04bd060e27990d8815b195c041c7012839011e1b98185008e020c1a58b210ce613f40568b0703062c2417c8a630692023c3ee88670f121b84349916b091e2bfc2b486ab0d3e4b4a1a5c37309fa02b40418047160e060c58482f9069a0d2c0d780910fc221548f1840086e702b4041804703062c240c28373276a2c821b9cb0716320be404581af27e22bd40d88ea713162c9c07685cf0ca24fb42b492b4830b02b40418047160e2be453d8b090307011ca07415181224d741fd405f84da423a023c04700be034429391f702a2011c02f80d109fa149c056818506e61a4c1bd818307f24fc40d78b3a87f32f940d18b4886f71a4c8b5835106920d3c23b8085040202e400b80390f7a471c3ee819b011e064c0c882f90bd61dbc537930117150dce0658046830b11dc0428bad178e506c0d7820123ce471a0a8c04700be034427e8527015a0d441a6834f08ee02140a886730f26073c7ba86110c2612cc2b4855d0b9a178c2f0848b24a61b8443188030f7200e405c81db030a2cd417b8f9e830745042598679266905460c180ad008e149c02f80d102a21a4c8b583730e11060e05680470a4e017c068815103060dec1b9d41700bd060e1a6834b05ee0dcc4d2840d134d05461a48a6d283606d410080ff017239fc007801900a642ac0b1846304b5017e02384fd06920d341a5805f02a20fe43dd869322d61f2c04687e10fba21544338183091e1aac34f856911220be49e7840114ce1dcc38548918d2645ac5ed47cb89fa149c0cd93eb0f96299c59585e311d11f2e0cd869322d613f42938349035229bc5c58b3b0d56178c07f84f7032e0f747b147bba18a05421fcc05f008e02b447180ca82a3017c02384fd0a4e02b4589815101961a4c8a084b306f319dc2a1418397164f3c5a94151835e29fc5b040cb89fa1b7202fc04709fa149c05680cb0d2605443c9805f22d60ddc1bc86ab0d3e0fe404687d90fba200c433848f0ad2060c3c984fd06922994385cfdd1d95060e2b48351069a060c2e68eca87f313f4349879322d6) (ReplayFast.packedGroup 6 0x218c4368e610fae3ed492682ff056a26f2836c0470a2a41b40cd808d0b4e1f6c13f8b8f297141b634986db25ee011c28a880720da09ec13f8f0da4f2076c7528f0ca0db00ec28a8b8f1be252e43ed8865011a481c2458d710bfa54b475249bd88e60cfa125cc351a56092c537906d033645040468693050609fc3ee86db1dfa4dc473a89bd0996350a836cb0b161a4a8c349869b0d4241f424688671112521483652a38db61b749b8850720db351ca4e85692545092e695824b0336090c12981c9228202346a3869304fe1f743ed92f71dfa221c73a93ad1a86403c6a4424b96162c3412586930d361a84246914110ce2224a428d47034a41b2a42c5071fba1b7c3bf87251ec615e478a860f0a1a193c29b424b8db61b742838d47293a15a412581652909527623b848b11b2219c0d2888920db34349d694b284971b6c97b856902ca048ca9093711d4e3a941c2824b2179105ea6484169563450c28a9283014205142d4c64f2945105ea9285a91562105c2468867111221b43eb88631cc241b462e91958a422bea836d2830c9e345e234878b0f6d2bee92691951f692bde01d924d0a2a46547394ab1a2822ac457acafd15f643cca958d2525ee2a4c0d2869b0d421e0486a8d089563119c0cd878b08361edc3d78669216916a604580eb0b52105e87984168fff31ac5d08d7729723a9c28f8e04882f12348a0846710da1f5c4318e61082e2bdc55882b5249a1ffa558c33f05fe2ac40d28af495ef119c0e3886d0fae218c730941527ca2abc0ed952895eb4fcc6264ab1a7e6325220bc047038e119c20b9141091a219c44488631cc221ac411928315622bd419f82ed056a0074133801320da0a2257ac64f0a2a0bfc1838309014a076c12f94ad02c52ac6433888924b24a0c28a88631cc2219423b80852a4e06942fa881b0dce3ed45489415188516a68a0808b01d6123443388892a4643cc57a85a9066e0ad404580eb038e1234435882305da099c144835b0f162ac257acb1f1ab250540d28d128b53022c0758467067e43cc0e38417060e0c2495b869b0d421e2c4fa86df15ea106c549920d06ca0f54a4e81a5275a2bdc68b8725073e19a410485a90c895276592949d02c6144c29b864f04be1ecc10487a2aa4734bc87995231a623a9c9d68d32aa5b4a0c0ed91be9dc73b8c62f552b9a4a06949028d08aa5300ec931806705fe52ee15a833e9e1b00ec78680670ad2093a786d521028a11dc042803b22863c343e882ff001a0bbc17680f5180e52eaa93cc6d174e52e2a92c693256d54860918c0705e20074a9055239a16069469853fd807649e4033817727f95486009811aa2af009c03ec07d22ae0202a8fce9d068d547635784e10d954c76270931caa3734bc30b8dfc9d7305a475c551988de0cfaa8bc64f09c24a72a8ac1bb1d49544e00c916aaa230b8c5c1550f88d20d1aa86c52d042e02e28efc46923bd0cf618484550679542e3a786ceaa130bfc0525507a70a541678091d0aa070b8c5ac8b5522d605a400c804d00964f1c1cf836508c20f02a80c2ff29b9480e0d78c568387070c90154ff9cca1bac30b54e98a4653a2a7ec1a90356320aa7dc0d329e9027e01d9143045a027aa7cc2ff27e63462a7bce4f0da153d626d92cc8a8f131c29185468cc3136c330854aa9e704a47f643b586a60ed2a78c4db292d53be77e8b26a9db131c2a154eb89b61b42a74c4c70ce14ece0198f2b23721a4c68e8b6116ca123429093b2a9cf023c3ed88870fb2398428a94af1fce08cc9415113a226221a203c405080e0462a72c30b29b9538e1858f18a9c33a743da54df85ae5292a6ec469067d536e10e8e4f067d444e4329112a9b31454443888511121f6c7308efd011a3f9c1169142a9af11a41a1420b8416006417954d586aa0d5c17954d3835e068c6d051df85ae0d1a80ec1b1203938de0679405061e19941069459238a014c29681631c6e11b48ef54d1819e533e1859404840b081480754cd8a3e206a03dc019002601eaa65c04f095d532616b91b8a98f21640464f0b8cf23c2aa62c1c924c9530e33984fb0c25472e01d91ca8c07173c3015415a40a13d4a0a54c1910a22247fece611dfa3ff2a1ec36b287952fe0b185c8a5b721944428889091a398477e92daa97b0074a5dc013024152e63e887e71ff952de3279282882f0d4c1aa8416a88b05940e4857f288a499280ec0ff203950f6a1e9308a96b177496e545581fe5152a59cea71a9152c633991f703924032a57c08f1f82450a874c69321d152b63a687b4a957145453354a1840a06d41e9819490b3148401d87d90fba398477e80a11ce6528403244538f92216422954a981ce4e02a53cb9f033148269048538a94b09b47ff5327899e4c9a2fbc5f71035528e0ed825ea943049c21683031ccd527e33e80e71f0d52765918b2520293b4e2be8ed299030dac640549b88b252663d087b4a92f19dc3e54f5189f619ac7a8549594da3022875c00521d5524e28e862ca9231474a4653a98ca64ea2a47c1d50c2152362eb87c8a91719ec3d954898cf61ed2a16c0fd285949963379264a90f059433781c90c22097ca42c2df024551560b2857f28a920260198808a907145c47154818bb63c6295dc19d257643baa3fc5af0b8d51f633185a324a9175e36a85d7103543be0ce90eea8f71b94315547982d2))))) (q (q (q (ReplayFast.packedGroup 6 0x3d0e32790bc84af095c8c584fd0dba1a4ca4f90c91a31095e12b81a9231634bc5bbc08d22821f7c3ed86930dba3a1c44386db0a0e1dcc8128d3084af462c1f08d2f16022c1468c8257011a45043ed8693110e1b6c36e85071a624eb43c1877b1a662a66753942b05073a0c8474257960a2c040cd81af294634c204fc03328a901de03b8c0b00ee2ddc12b8283033606ac7a1918b033a13f436e86df0d261a6c350848d10c621b473087d7013e2a6454d94fd188e3f743bf93d31ec6076c78a8f6f0a4631fa04fc19b2286027c0a2822d05fe54a417682df003a004c08c4f43961a351a799c19b26c53ae62b486930fba3bf4a784b0d89b615fc335900d0ce1095e03b8b77161a039412b8b6716c60b8c26f8341068e10d48ab4e8583620462586cb7700ee2c3415a8eb918ae347401d84fd16c346440334b0d96ee0c5c75c8c571a3a2d845b28b0d033645042d3808d04fe2162586c07716ee3474586827527652c3627e803b16c62d9c23b80851b521b7436f86930d361a84246914110c621b473087d7249a450c13b81450f7203d47998dc90a3e3ed458680a105fe358c0ed833f05da444475282df1d0a4a62799cf0b1b86146c7b78b0d03b63ccc6b14f0b898e305a75cd49f00ed345607394b123ee15a42868f0d0915199e073866696ff119c7854b7780ee2cfe27e935a967b15dca904b2184e604cc8804b0d807611dc586848d10c621b473087d7014249340bb82770f7d2c3613f827b27f90a0e27e824ba6c61b72117c0e7234501de1258283045e01da585c1dd25c108be23b8b0b01f61454a83822f033623648a0808d0e661a4c3ec87db0db639844378887263e4e3c7f692850f1238c48c48e38845f541c586822f011a1f743ed8867110e2c8c9c78d8f1c72454c59e422faa0e08ac5908b2310c6219c7308889271e4a0c71c822f1ede2cf68c48e30964703fc013848d09161a4c2b486db0242046c1dc909526e12c3623b850716462c340ce88d9228202342b486930fb64bdc44394b70c1d2c8e28385e30dba1a4c246886711124a0c3278f42961b141c59f8b3d28812c2e171802708ee2c2c0cd88d9228215a434986db082a3ae2585c02708ee2c348798b7711b2450404685690d261f7436d886716462c2a5bbc19d03565272586cb0d1a292c8e07f848d09161a4c2b492f70db6065c2068120961b14541718b0d10c6219c7308889250608bca8080a4961b123424586930ad24bdc36d9205161705a4a904af5899e12aa03bc28300ee092a516c78b0f5d262618493c4867b17a4902407785c601dc07d833d228210763499146867b0b8c28a815703360cf420e8dc6867b2d8c5b394a282af009c0708161068201e417f80391ce61f9c3ed8865011a122c0cd85691fe101de171802700ee46e49ee8daf16ee2dec8798dd902ae2dec5bb819b034a4f846b4407785c646e49ee833d22821a4c36d89892a06104c03b83469313450417193dd2372540c03b827f13110cf6171833d0a2a1076230841d05fe27c6a8982ec88c31f9c7308865110a122c2fe9282883b39cc01c916a867b43cc0cd82e327ba2e045bf833d21e60b8c9ee8b7f17021454013833f05fe0c2423092830c9e1e2c36d841d08361ecc36f869b0d420d9417484ed1d7e3fcc080802288c32dfc5c08887110a2194730848d0916399473986930ad2375401c90af26723a0222ac08d11b21f6c2b488872a2e4a0a19ec45508c23fcc8b5428395ea2c8ca5980fa82af01dc1a38341067a055a03bc47722822364349828304fe15a497b86db240a27c420a840f145a0bc403b929893e3548403b89f095eb092c01382e315ea34745868b0b1e1f03840b0807920060d1a57acaf51a29055e230905302ae405257ac2e327ba2bd2384d34f0e11092e1258f0f01f6022c11580eb29661454a649141011a1a4c3ec87dd0fb61b6c7308efd110e2bec9c28789190553260cd94c915322a6ca5194fca9931454a6c92a3251552cea599141011a1a4c3ef87db0db61b7474388870ee6141c8128d46a9672c2c586819b0356351ca51c507288329bc889d1130db93c3e045822b01d6477c045822b01d62c8c787944121e632540d58d14a88311dca519141011a23642d386930fba15a415a86db1dfa0d1c8a1841308225102a51c19b033a06ac879949d9b42304460793e09e1f527468a819b033a06ac7878c4f15662ad49f04f0f8f26141c5498f0ea93b011c28a94d923a63c34941848d25461a4c04685a714d21f6c13f9526a54708bc11bc237239541b6119860696472c8c0cd8d14a04b195c3844b23a1e62c8c68ad52522812c8e0ce81ab1a2a2c9459193e08497462c125499d80661a9479544178ef61c92125c41701f6022c1258d1d01d636a462b85151e1a123413f899d0336169a786c86310da39843eb8afa933b1a4c13d827f25ee3c3436d424b882e03ec125906d15322a6c4ce848d2282219c0cd888914de320c0d293ad188e3a9c6424a6f8a0e1b7434d86a12909267663284770d260a0c13f90af25ee1b6c36e8507190605944ce819b0362023446c8c470fb215a476c8c850cca4b7463f85a1105126760b28a9b15324094752930d2546080c5378e4f26e22672812c477188e54840d29024a5472a6c54c85151d4e3a949868c8503b6080c12493ad1c9e221419f8e612a1141b628a906d091a) (q (ReplayFast.packedGroup 6 0x3bf446d848d091650fc580c7330ad64b9a20ec41d09192ac601d886310da219c73087d711122ac251cc66b0a951c160d28ed886ff3fec84741258a4653b203bc12500ee28e2092c07721d2032c09242838a4a196ca5a4125824a01dc0458b010e0a03ac141837f011e1f64730886f135626c426594ff191d0dfe141808f0fba219c24686931dfa493415a87df1d0e1f6473094af15f61b6c4d5834109c6146c3b984cb05fe374c7239263035641b2141c047137a0dfc1418c5b2a0e32421bfd4e706fd1c16580812500ee1c149298b7f0ad2023c3ec886f1a2a323c9428165289534560b28c6f899641fa5bfc08f0fba219c246869316fe1b6a333c3af00763ed405082a10ccd2dfea57814524a6023c3ec8e610fba3bf4433848d16fe03ec926856910de1f8442a822b008e0c5c3b9882920fe1634265928518de391c0d7852100763ed405082a1085a049c733925f251931be3a4861718052dfe92682b508ce0cfc17f93f28e0b08ac5808125008e01dc4de837f0e0a023c3ee886716ef123454cc6930db51c1638292530a2a3c0c2b481650c9e11cca56877b0f0641fc2658aa51922194454c8c928e0b023c3ee88670adf5494246437fa4a6023c3ee8867091a1ccc77e87d91cc2145478194ab08ee0214a57924d0ffe3ed41d7837f0e0a05343fd8ed70ade17cc594c6e71035049603b8a3902492c5e0e38b7e962b542c0268fc69473023c3ee8867091a1a4c171914684cb17740e493e2824b01dc1328124912306ac0d78d1c8f97136c60b426589fa2c12129c1c708ce0992092c077151a022c04792530fc21f742b488551dfa219c246812501d622441298c3b1aa6348c6ac803f1cea06ac34982b50f9603ec36d83470ee6111c201928d06b650dc69747cb8db6262c209834684a7494c04787dd10ce123439987db110e3bf43ec886f04a64eb451c87cb1862485461c4a399a4e48546ab47cb811e1f6c44387cb0a2646ca3e5cd210cc61f2a129cc3d1aaa47841294891811603ac141c4cb1355049603b9253011e1f74433848d0e663bf43ec886f10062a340238477010a08ac092828318762c746a98d59007e39d42b58065075e22446ad85172732482c3418129029a52343fc4891875e08ac30c8ea71a2617540d29337029a1fe475b88b713c50a0e09281650456494c04787dd10ce123439987db110e3bf43ec886f0ad21f8c5468477010a094c9d68283187230fc928850f1e0617cc44187f3a31e1634206c6e3093d0a0e04787db110e4eb40b287dd10ce3bf43ec886f008e021420682831aae2ca459142839d4e50ac33282830f963442141c085011e1f643ed888710de1f8c23b85d50506494428793cb0dc6220a141cb15162e11cc3db87830ef60a0a3e5c50f283d103604787dd10ce123434992530ad2071c97b86db024610343f9808f0fba219c24686930db6494c2b4952084a730f46aa850f1cea4f3490583af28d9049604787dd10ce12343498efd24a615a42658125187619ec3e54125a4a615a40b284cb089a023c3ed8887151a049461e93ad187d0496929856902ca132c226808f0fba219c24686930fb6221c77e8125112228e40d784cb135627e412987ca94733574288928b0c9e1f2a448cd47275a3522226c66527110496115808f0fba219c24686930fb6221c77e92530ad21f6423b8085062e0f840e3846711221b6c4ef89f9024628f4a91840d075628e4210844d10ba1ff40a6803d024a3bfc13c87b89647494428793cb0dc650fa582c08f0fba219c84f4b0180ee2a32548c6af0d9d2a3604787dd10ce29be403848c94d71a4c7fa49bd811e1f644378e6129fe52aa449ce6110de53fa3ffc08f29ce4aa23a1c2cd25e246b2333c127085a3b122d4c553024a15bc449814c88ab145494185a90141095e28991d282af132c3e5407780ee095c605909505c60bec23b866702ae06a446c9141011a1ccc34987d90fbe1f6c36d8e6110de3a1c44387730e86431422a4743a70a4ea4702918909c23fd4a8d44559c0614549c7931f1fda381c94291891bfd055e17d81571b5e11dc22a82fb07c2066c0d181af02ae36bc5aa8b591abe36c45918f0514dd055e171802701c2055c993851b0a2a37f2333cb01160a34bc3338d1903522dda333c0271e1d095e8c580770e8613f412b81a90495095e3a184fd00ee095c0d7824a84af1d0c27e807705f6095c36e86df0d361a843338a91151a314c63680e7219a52c2333c4fd0dba1a4c24688631cc22194023807705f6199ca7c8b5716aa2d646d882ed29723f74010850d09ed199e33380e71a2a381c28f8f0c8e8701dc17d82570e8606a404687db110e45043498047062e1b7428387ff270a29ac635474380ee0bec12b8743008e022c8a0808d0d261f643ee90af25ee1b747308efd0a0e26f4075919518a526f604687db0ffe221c3ec847711b215a44de8c6b25064eb40b2864f18de4b748c785a118d126f604683170b4e0ad44de8a6b9742531a4dec7d91cc214547da82ff13791ffe70185152a4d1d0e17d819b034606bc0238ff10d261a6c350848d10ce219444487430ffe36ba3a1c5152a4e1d0ca5c8a91151a52123a1c74314d652127f8c04725ee1b6c36e850718da380c5d38db11af200ec28a80ff1d4e065c75294b907b2076c43291cb0142122c0a28e610ad2048c44282df2506) (ReplayFast.packedGroup 6 0x1c2c9ee83f9003a004c3cc886d0fae44f4033427d85da0bbc00e801304e20f3c090811b06ca4022096c4b704fa401c54b91f7025a47843ed808d035237c45c68b910af12a5e13e84b7007e4ed454b886d10ce1f5c4448067242a4e3c15a8aeb15da341c18593dd14c60cfc1388e9c952f09f49da84b7007e14647c0848d0ad21a4ca7c91b311123bf4185870b27ba007400c80131e7e07640c38a96a9f32bac576830b0e164f74857801d0032004c13886db017e1dac8f78a0907bd0f260f0935c84fb12dc243803f0a3211e418b80fb200e09f40d488d9011a45043ec87dd0e6621bc77e92d500ce019435986b102920f2443f427d95d209f466c54f1896e00fc032814521e945e62ee86591e5e1774283857f285644dc3c79178a9db12dc04787db23c1429e2ec90a70f750f2624387c707922ba2a64c74925a924ae4958df6a98f45d46358aaf0f8d52e6727951ea293041c8a454b7842e02faa5ad3890fb952ce25990eca9631a9436854af8ee61e543d651a58bd2085c8d254a38f262ddaa4ec88911a5523616b91750d4a4b2c84587890da2322c25991b28d4f1a9c26a86d0a90b12d43c49436a8db00fc25a8887110a2224432886f1dfa12349e5806728ab1a4ca20c6af04f70ad4364412da3ee021425a8479007e47843ed8865011e236c7c0848d0f9e3bf434b827b10de22243dc89e3271e04b47f654379d8a2ddc32788872515506e26a86caa52b02fc19b80b8a4cf10fc727513d856a537288ac3c30e15301e296911497e719544744a058cc61eda500c50309aa44f2499d0f31b8124ae5fa87c68fe31e2c23487af0f9b1edc33190b50e151f1e7a4827d97e64ed450084b70f9a332c681827d06161c2c9ee83f90786007400c8013197606843cc8863100640ec3dd81db27f234123ccc48d07fa1a4c2abc40f0db509f66818ccb096e146407d81ad06161c2c9ee83c3003a004c13e817503b2395c1fe886310de40bc96a86f10de628121fec48d09161a4c2b486db180e048213ed3dd04e2004c00c8267003a1c2c1e1830b01f606b401f8ae515ce2b8c25b851908f232ec1ee926710d6218c436885510de21f43eb92d513c6019403386b30292051c15a833f088e155c3dc879904fa0ff43b989f5017e084474e479992661bac49545578aae1f1c44e87f10b2a1e6432985cf2835499e572848d09161a4c2b490af017e47bc504c7c10bb51f3625b87cd14123764185870b27ba0fe41e180191ad20694931d2070fb21f744018867207612347c7c1db0d262a5a504c03f096e1c2c9ee83f9003a004c9319141011a1a4c3ee86db1dfa219c2078f3e8f9b00fc25b80fb162649fc3ee8efd10ce1234349830b0e164f7400e8019002642bc36d80bf0ed647bc79f43c9896e49fc3ee8867091a1a5c24587d910de278c2a8851925aa1ac43a48efd10fa011c042803f08f20f240328067287e3514378814704f21b5473587b90e1a194c3e681e10c5d28068ba8c5d185232540d58a0106161c2c9ee83f9078600646268a090f0e1f7c8e84a098f7640ec64b81db27f128068ba8c2918ba32540d58aab0a32126c07d82fb24fe1f643ef8e8706161c2c9ee801904e209cc35e8a01141212cc8a08693215e1b6c05f8773042e4ea464b4a01878630a462e8c95035631340ec8e57205e27f43788a0094134f7413982710d7a0064133870b06160f64504869310420ad47e34a09a15e1b2c50480be8af3141c25b93dd0dba007413986df0d261a843bf848d24ce1c9443185790ace21bc44cc58d13c50f2601f84b70a3211e404280470352236404691410fb21f7434b8695100621bc77e92d513c6019403387490aa24a540a3827911323fb43dc83c90f992fce7a48dcd19ee4ed472091d103561f643ef88031d0e50dc18592ef0e164f746ca83c307aa0064139903b17e6076c7c7543799ee37349da8e4123a21f7c74387d90356146407d82fb06161c2c1e194371b2a076472b902f13e61bd45005437a7ba09cc00c870b06160f745f984eb017e47bc10b91e913fe27cc3768a0097e72fcc36e86df0d421dcc39293a92856390aa18c21717c950b60c381d8a83f03fc96953fda86201929f9c6af056a1b3a9f3c4b326553a8e0dc8ea2a7c7068c93f48e98bb207840ce80850a3a4aec046800b0fb21f6c43e88e9110e18bc37292f8a7c3135c7724b078a5a2c1a9eec30b05d94eee273862ea767333c2e78ccca713219c247534f8cae19446675327a85a088c0ec8389026623ba96dc5c50bbe16ba8adc1d522b52dde4328b76a4c706740d58da0a4bf41f49b886daa4a313cc05a8198a3ef541490a51a38afe46a28cac76b180e3e9c2078118a3232d6417d8b66a2af458415a80808e3f1c5438f5101a42e023a448c8911a4a06a46a3506d86d641b2771cee30356067462750e998ae0bec629506d806641b2866c1c70f264992864c115032d2c5e0738b16a0430c24169465b89f60a0c32d87d910c6408284fc52123950b4e16982c7073d3a6e0ee8e9b25c141b6246848b0d2615a49f34ecd8afe3b32829c04f09924eea812c66b01ca3daa80ac341215e1a6c801ce530d9d3fee84a8d309feb143c8fd4ff184e61af2799d201055e0e7a787cc8305f631b2786c80722813c1696d88869d8b141c36d8a931e66184a733c50f25162dfe2878085110e221444487db10ca))) (q (ReplayFast.packedGroup 6 0x21f42ec862d11c607849d04195961206529dcc5e909024ee2a9ac02d2a67071478d55318e023984a97c885265d54b64028e611d3554ae024950caa4f11dc04285d52a4d547e3f38871110e547aa94c58704c9549e40d95238fb2481a42cc7d91cc2413c42c551fa9fe4962a8dc0970026423aa89c56913ed5426341875b107d54162b48feaa7f301249fc550383ba3dba8a2c26d228953e68ba807686c30e941b054dba9b60be417b8deaa9b7382417d8de0a98f00cc1b5829aa91b02ec22080b8a1f700a487d807ea7931d8c1e540378d5a00dc14b42c980520a5c1db82c91fe64f22325ce910c960714078542d8346506e17c8090846f14549b694d9046e4a0a9c1c1dd23953d4e25c850f23a526862938548933f00ec9c1499b89de3d4a190c9a1133e0c844cd51eba3d64f2a9d9c4d50b954c9e02a852b0959446e0e4816522353a160138e84a5a70d541ac820103620642742c35306b20584742526d86a60d6474952638a2a3ed214cc35706a600cc14c51918a160d128bcc1cb20a1440e25d91032511452615f8e8ea27b16bc82550e98ad23a860b784e120fd14162828ea0a0cb128403284d50b1a05148254fc589aa41fa7cac6a328351e8e3d187ac9e7f39543674f0f8a061a8c36c4ee98d4a3f123ffc4bb0ffd0bae1c7838d06ae0d5418a82ea9d830b8c8b54eb585c601fa744c08b0a2a14c402e84b901d6536457d85372546023216ac58305a90e4628282a486f739844018e9a822b0e341c8835506b2064408a837a9c6b38d43ec4e6f86ae0d541784afb8a2a1f643ee8e611dfa2bea6cec7730c0d333e240835706b2009c8324cbd804e05a49df4b91809e3b925b2c1d122612d8e2ee91a296af29b4185900727ba09c43858f19003a004c21e932704220e7c0c387c096ab1a845034ab3833a3672532c44721792826409823c87af03fc1eb92d293fb230c94a49f380063f8a39fc73f0e49236626586d08c3716748a445799e9245d40968579183a317424d861b11b2422c62c48d9a2ea29948798c5f06161c2c9ee83f9078600646208ee324c5186e845861a8f8f3a24305461b825a45d42bc8c57183a317424d8c5914ca401c8748a8d18be06bc04887e10fba2154433848b091a15a4349830b0e164f7485786db0786007400c8013017e1dcc3b5840123de3e522bcd08b0f8e04b428c84790af2186c46c808506164bbc4f98dcf1aca17540d288d5011a1f64437881b0dc64f2a4f9c30b25de12e438593dd003a004c3cc886d0fae44f473b48d98972146423c8cc711b20fe438593dd195e007400980890f32218c433886f103622249e586e311a5236666693b30baa4c1c657461b8af21f1c09689f30c360c2c38593dd200e0d5400c82711566464425c804711b22d946e38b7f275a37242968a63017e3a74a6d48d9810a12e428c847905f62d5c6d881af1cce023446c91410be61f64399856b25ce206a30dc5790f8e12e40968519198a331c666830b0e164f741e1801d0032004c138861b03b232f465783fd10c6219c437902f11124f2c371834a93e715e43e3812d093615546628cc7199a0c2c38593dd003a0064009827104e61af430d81d9197a27cc4ff86eb13f9186e28c8ac5158612e430d886310ce21bc44489e3275a14dc2c68ccf0c9e469230dcf81091a15a434990af017e061c5044579a1e61f1c096861b0aaa401c2bc8ab39b820bec6d54579a3222acc17d8b630af12ace5aa85788aab021425c803f0a3211e42aa461b95862b142bc8cc68aab3bfc0478a670fb21f743ed886f1dfa221c9e589e300ca14dc3718129075e206c0a685550c361fe475b85948f8f401c0968b7b0f8e36ba096cf49025923a62598494825b422c9da812d093645d45598eb51e7e12d4645865703562e448038ec105f6023463e87d907f20c2c38593dd100631241e18019207623a40ed8c8d29ba14b494a4b91a2ea12d455084b30a32126c9a487db110e523476093dd04ce09c41398fc70d7a0ad473786c695674ed4096851922ea2e445598c2523a6322a559c12d276a2e44803851922ea45e48fb8ab31e1e0c2c977870b27ba3b8c00e8013011a3ba43cc4ab3a2ea2acc55a8f03011e19543ee8c9910ce50ac24686930e164f7436d82730ed6431a8bcc12d276a2e448ba8c2b22f2308c90a888710ca15ba8bcc12d22ea4ed45c88c2b07c206b490a8887114e2194246869306161c2c9ee80190db642bc3b9876b017e4ea41ef91ef1f1630b2886c86520d940265508a9d1f5343148d18f618d4249b279fc12d1723401ca63412d9e9204b2495c4471f5104b6845812c892f14b48bc4407806a160c26a8496825b04b449584b90a32101c8e98b9121e60c2c9778d97033a02343ee8efd221a53725c8c92b09721464096840723a600fc9da8e2b0352235404687d90fba1f6c18590070e1621bc77e88871bf24f2c032853705f61bac11989f3285a2852203c4b9007e14645c890f319f246cc4448efd00ca019c0a282b506161c2c9ee833f003a004c2034b9195ae2b6c25c803f0a3233ac9da8cf90cae06b48d98885111222344378efd1032278c2c6830b27ba007400c827100ca019c0a282b5067e111c11f81db02863a725c6c19d1b2d24ae096908b200e24aa575c4f30c292a5e1b58033007e39d403282b5028a3d84984412d9e9204b425b803f0616) (q (ReplayFast.packedGroup 6 0x123434981f9019e09a69448e1083f3092c07d8dc90a26474c8628e3882f31f744338efd049603ec64280991a9200c403382b5057e38440678dc9211638b4246869302ee236471941779ea653b204cc09d0062092c5b080eb045603ec6798c85007614540438be917da026422a8887110a22243ed8e611dfa023c0468fb50142019c032842d0542049c1d787f50fee20440fc8177240e05e471c826908ee11e471690171c6509a6150800d103609dc344826888ab092c07d8c850062192c5b08cf3013a03ac04c909908c200ec23991131c723c943ec81651cc21152889c7891526449a792cc85049603ec5b08cf3011a027401880eb0c96026484c847315624a0c90385fd1b223c947c08e2ca13314540cd8251011a169c3ec82b51cc24d947da4ffd902207e25b0c64b0062036c6e48c850132092c07d802d1e3606e49d18d91237a38e2325c09d0062092c0768b610c9638b25b0c09d049600c40788e1101da3214230803b01f612ec7fe8df3057e2d827fec1c520e12bee9d18e38806332140188afb08c2352274bc773168311cc85c44618076092c07d851509de2fa45f685070a16140c71c8cf31c5a12ec8e992a9011a481c0cd8d911d4a076c23080a0966706e46c84afb849603ec28984ef0a0e142c2818e3919e638b425d91d31b9243646c892070fb6221c9448b411c2100c66428b331c2200c48458e2d01322bec8898b41849603ec289928b0c9e2d048f983431c6611cc2bc4b4184962fbc5f5830f061a42f474e84730af238cc26585a5251d2bee12580fb0a2602646a48077007633cc74b91991be6004c5a088c99dfa219c84c924c8133092c46480fa80632ccc642824b01f600c46798099119312ec0c5d08b1c59026612580fb011e384404c8afb1a9102660478099119238ca04cc24b0fba3bf42bc8e7508e60ad41a34031966638448cc801300624f746a44031990a2ccc7089199002600c4716824b01f612ec04c8015013a26ac265852f25ca13dc0c582f0966732148448e2d049603ec25d8ffd1c6600fc8d88df31d321a9467987012512235498888871112066c15a88651dfa2ccc9ff51b1849603ec28784bb1cf21f443e78efd10ca21bc444848b091a482c8fd85690d26163432790c51c7248542e281651b913ff664290891c5a092c07d8701049603ec25d8be917da46c467995531a92145492c94ab110a222417b8ffcaaa7092c07d84bb236233cc2408e5b0a5613dc0c785131f3a299c17b8df2a363120412580fb1d3237cc15f91b11a92396c29591cf812e13dc009818f05e13aae28784b9239d39b606393b68497553c7558cf3049639b471c8be917da143429385231a9238cc0438edd0fce1fa43f788651dfa21cc8358e2d2a923974642554988f212dc245848d1cf235142b5856d25ce220a835c03120d53aae1258e6d1c72552464295511c66553c2938d49209e1f9c3ed90df011a37cc7dd8eaa8b6316c494755518a46553e27e88d0aa9b1374846554b885e38b2aa4c4fd049639b471c88d12702149c2918dc91a9238cc8e895478602432a846c677104d1a762c692548497384484680df19e639b471c949f1b9206ac27e869d24ca092c716469d89fa423406f8cf31cda38e4a4f8dc901ca32148e887d91cc2034c6a48bef17d612ccaa38e2d0a423ed416682ff1b221b7417682ef0d521a7400983dd0e4a124e2ba8492aa8f13f484680e5190a12dc719938d8cee0492846d49f1b9239b471c908b1c5a136c97585270a463524719919b19e606ac04687d91cc221bc732938d05fe12dc8468c84a71b53fc4e24e7b805a39ea932c03520d547261e18f9ca18709b41bf4e6d9cda372478281c924ca05942bf95209cdb13ec7368e9503a6036406f8c851c22430c15f8f671be5430e7368e95018e352406c8c851e0a36440ee90c31fce1fa477e803b24f212cc031866b0afe3f4a861ce6d1d2a031c2908d489cdb33cc8618d491e0a36440ee819d011a454c3ec8e331cc247246428027009e39b4708937b8a423c5a8e4cf051b2233cc8618d49033a02343ec8e6117c307745f050c38a4e4b427fcc4db104d08ee11d87ea9f1313449c64f058cd613ec2bf95369d5738b464285f1035606946e48d911e0a03ec7c4886d0fae36446e4808b033638b425b803f1ff2146c0328eab028a0804068937a9f1312dc245856902ca19e47c44ff99b2238b425b803f10c621b473087d700ca019c0a28dc90116066c5f48bed0cce19e4755820101a20972782c5f101163a9c64284b717d22fb40d8850f02ca3c147558b7f0a7247ec32785fd239255149298e1110da0c8c8614b7f896e2dfa782c50f096e1ffc7fc8f0525053fe604e850f0a62022c25b803f0c9e17f4aa2886515623fe423980ec82c314547538beb02c24fb42b495491e4a38b41479547008a551425a834b10c6494c7308e6508aa0c6c2398e10aa934fb42b48ea717d6221c4328f251c5a55141478e32aa8f38cc7538dc2aa8b12d4245538181c6137c9c0506f802241baaa1c1af24fd55063ca862a8e47394c1588723073d54fe21d82f0aa7b33d40228ca4a96b52d404850a5a14a123a998d3311ce554ee0dc8f1aaa734c840334fef8fd221cc77e87e710ca12dc90e848b1fde450aa9bc5e3037a183a1ebc5ed07ad4e86341883e85bf3acc0e4911b05be4992471c733110a) (ReplayFast.packedGroup 6 0x383c7a992150cae337c443888511123aac01688a710ca21bc43e8efd028a051c245848d25aa482c6a285690d0239fc6be8089034250fc303875b079239aaaaacc711b6a03ec25b857f2746337c74087db252235f42f191a88d573e7413686dd0dbe1aac34f837f0ed63d8c39285eb09ed0e8e1d18d7ca97f3edca5f4dc5804a3712aa9c1e926f5552e5a18f3509664eb401855498a2a218c4338e6110de22247b792850c4214daa98ce611dfa199c033552d8a0e17743c492b30c2615a40cd93daaa53142c29484810bba13da94ec583253953b6a1593f0a91706bc858548789fa1b7aa41c2a706294ffe3c48610a55711dc25d8f8110c621b443387d71112019c9d680310a6e193c29c886f1cc24aac0438e7301420c7c0ed94ff0dce382c40d85cd201d4aae9448d34844b19642ee85a127f6403c955805704494fc636e86df0d421a6c20b53c98ede423a9d2c4810a4613da9bcc393070a0b9a9bbc51503164e129b2c5a102ca199426585c8a6b32354a9387d926ab21bc37192d4a68f143c042920723b347647f453439ede46ec7fa42658afe0992263c523098e4e5a97fc19d1db21f649484bdb8afe2f6a97ecb7f27591ace39986b30d620ebc43f51fba256408a8fcc5e9201d081633285e90409478601f8eaaa3b3224c3ec4199803a06628e7d207034a4aba42fc3e7089e217c9bc51bf876e4dc285dc353076e0e7a768c4432175292e12c84749493149c2a14a4587ba0bca395c72b1da2461a50eca1d148a287c3148a4a943b292450e861f144129263108623149146f69c791bb229546c628591cea24f452c8dd92f8a22701548f9946301e5428615f8e748a031404a9450998a0e449a096c22b0259417e26d92c89ed311e4a414e858afe521a147ce85051d2fb632f8bec9eb303fc7ac43618e6a0d82215c42b2791186e2f5861a831b012c0c64e8b80aa3a2a7a7c3b126ed028e28d80a29e4b14a497e4f178112417a756c51d25fd3a068fb91e09c731464aa44e338fb20232716c66b26a9384629288d09be7499407d4dc98a3e00c26c8c7950ee64d62226c4bf02ca160c2264d498a1e54c476e4cf38fb2398473e4c85806a05942c1903697df45fc0184bed8bba47e25f5d18900612fa62f481db03252d862668ee496af22147308edc96ab145401d91bf25152cce06d8afb838a4142455c58d0ad2428494248118a3e021c730881b000e452a3fbc04f1d011e3e43e932a88ab08641ec8be484ef3a9c6c4424b88e6522a018c24b01f609dc679803108aa38448ba82e3085e38b403b84b5170638ca35ac4b513791156018824b01f609dc679870108aa1ad4aa58709896a51ca35ac27719e600c417b90951be5115622a8df3212a00c222ac27719e600c4719804f0902092c07d87010a262fbc5f582f721be299c3ed84b3110e115417f83011a9214ac8f98e8b01921adc6e4932f1c721a1e5aa90c488ab09dc679824b01f61c0428990df0fb6221c3ec8e610fc220cc17b803117d22fb4747832f268e0ad415b844708aa08ac0b780810192352473e8f1700821094756464b8dfe1bf434386b488ab092c07d853b0c9e372499791d91c7109de018802504ee4d0c6a44277806200942858f1b012e03546e48afb006233bc708824b01f61c04289932f110e22144028e611d362cca0c5c8872a5a22120bcc2e30d5e026627086ce8063092c07d8c85006202646a4817919e6030c0628dc91c22062c13b8e33007e143c22a8e392366222477e864b1c5a3ce46f98689857e019a325c24b01f609dc719850f031600c404c8d4902f233cc0618dc908aa38e48d988891dfa221c4328c85007e0314708848d1cf2019c34993f11be5115664282771c6600c404c8d4902f233cc0628e1108aa38b48d88f791be511560bc811d19e509de0bc8cf308aa00b413b44618d362d5222ac48101323524295817919e6142c27b805517de2fac74586b71fba2d543c786e084ef05e467980991a9214ac240850b09ee092c07d80991a9200c40bc8cf30186372471c8657072238b40c5850b0b9a1b7c97b8f1b0ee61a4c0cd81f9891a22ac303418b82f233cc642824b01f612e425d8e33072238b20bcc0991a92321412580fb17de2fac0bc84b9097638cc71680550a563da20bcc0991a9200c40bc808f031638e48e892071b92364406790d901fe384427a82f71be600cc758826d1e9d062e01880991a922fbc5f58277031637cc2838eb104da3e7437080af0ed61e3c9d2837e831709dc0fc88891dfa221c4328507190a05e404780991a922fbc5f590df0316384473a93dd1c661b8401082730a561e3c856427783f2221c4328693091a1a8c71641f9a18a092c07d85130a6e193c35187891d8a38b20bcc1f91c7205e46f982698d4a43120fcc1f9056a05e46f987d910de092c07d8c8504d238cc9e586af0d4a1b22134c1791be61f6c443824b01f60a847168269049603ec3ee8867091a02646a48031019e09dc6e441f982f237cc3ee8efd190a39d471981f91c5a0a8625f90f084ef1a4c3ed88870fbe3a1c32b81ab0e1105e63ee88671dfa321404580991a9200c45f5817905ee384406793dd0e160c2c010818b1cea38cc2958f1923fa063c7168f15091615a45ab418b84fe12340c54179990a05e401f8e3303f247f471641f98fb6221c3ee8867049603ec04c8d490062)))) (q (q (ReplayFast.packedGroup 6 0x4192471c3a319be034407d8c710a7e02343ed888701da047470784290976382c9d68bee8a7f0e8c06880ed01e6337c08e8e0f17662ebc0cd81a51afa080407f81651e4e382433d842904be382c26cc47100aa3c6484e891281a303449328e0881a331c41d18cdf023a383c26c8db501a234d491d8d7d0cf2131c29f8e0a8cbf13f409244d98746337c6388237096e554470543a398e2197c70483a301f603740638db509b2031c69a803b010e03746da84ff023a383c23b851b096e384401885cf2296194c0f487e70fd21fac41e8873116a4d7496a43a3823a383c638865f1c12144c29884291c1612ec1d195351b6a03c432b91b322fe4a3c44280310b1a00b443e862d1d71197e16a83a389b628e208ec65f1c120e8c08e8cde8cbf0e8c66f8f470746337c47180c11a6a3dfc32f80fa91c73dfc07d85130746337c63884290976382c4718db5018634d433788ed17da47740188d7d03e2472c0a28c6e91db238c6da866f18e20e8c66f80c31a6a00ec04381cd1efe10a470580fb0976144c23b85691f02218c4338ab11cc22224124927301424a2c29c88ed0062187459448e39efe10a47058c7101f60e8c66f822b01e214ac24084bb08ee14242f88bb1175a54a4018938f134e221c4328f8111c635f42f184f69eff0e8c66f80dd01b2031c6da8c711f12382428b84b709b340a470543a39efe13641d14f7fa1fe3dfc9c38e08a1ff022c6e480f29eff31c404584fb1efe435e074900f8a4e23427bfc0d105050e8e1d180e3019a36d45f5cd352052382c3add15317d50e8e70480fb0eb6382c25a83a28eb7382407d8f7723121d6c6be803117e636d23add189006203243ad8d349e1b40147074dc98f1253121d1d0051c1214c40458dc91c163c346da83a301dd3c368028e09019234d4283875b04ca00c26e4d0051c1237240648d350cb6197e3ad80308cb73824753865f0cb537266da8e09096a37246be819d1e193726298808b01de508c298808b01de36d40798031271e221c3ed8f7f19be4a445f5cf771af928e626584d51c1610a470448db8b4243fc807475b91b6138470584b5008a46f43ad8db491b702742988a3918e2013c46d80271b1a03bc0e98f1a947312ec51c80310cb254a4a968cde947300ec25d91bd1b6a19bc26581652681236e265875b8cde4d2a339c50f0a222fac705465b8ce603ec25a867301f635f432d856927b6069486b467381c628e469a84dd1685196e6be93d91c1e481c0d287db268e221caa58d348a7f3a9c018853f18e2038c9f680fb0ad212d4aa495448a7f3a9c01888db1ff213cc29f90491fde076c4cf42838cb637241418d7c8cb719cc66f865b096612dc7058523104d196e047808d033634d432d8031246e1f3c4319143249a122c2468145056a15a4349875aa46f3984940899f288635f232dcd350cb648da141cd350fb239849408031050648de91b8e0a850712dc141523b9a6a2ec45d69207034a1f643ee8ed91cc23bf401892371c1612dc28d93211ced372691d87d91cc234d42778dc9096e382c91b8031133e076c824523b9a6a372491d84f311a137263ee8efd0fb239841158bb1175a450c92686671d4e372291dc4b7274a382a91bd02926ca36d287fc20f297d40a669a84c50a4653a4707938d09fe337c8e887d927221f2c018500b80764c527f5c0871cc2206c05085cd246d3eae3f793aa91c7144432a88e3271d3ae6a9d8d7c9473137c51c8e5d19bd28e602292eb1472149470780311f6636d48e88e632295145e11b8cdf205200c475c8e0b09b6145c7d58d348a2f145c9d581e90fd2472c439814513c63f4e2c68e2c9d7308dc66f902900623ae469a851f03d2472c0a2866b0afe13142e54eb9818e4b5a11bceb91c163f4c75c8e0b01f63fac70783a31a6a08dc0ed81dd20150e8e240852b1e1a06741d14feb9d72382c8e995070a222fbc69a4eb980ba10a475c8e0f09f6136c335857f2a6e35f47f592909d73017421481ab23a2450475c93daa1af15fc7074fd3898a3f4c70791d103561f7477e91410d264f6c2b494969fa71314045822b09f619ac96b857f247654dc0188d7d25224aec3ee80031dfa3f4c03250298a4a4b42805d3d31af928e626e8a388cb7177432d4429879203ec2878c71096e402c29b864f0852236c66f81cd2051402e63883c9085203ec28784b7007e221c442888910ca21bc77e848b2416019433785692015236e21488db21ad29be4328a6ea1af12dc21481c901f6143c29b864f20532ecc5d78eab8a0e43fa3adc27f0eb5236e25b803f110e22243ed88651dfa123403388db039205942bf8693056a1d6e86b8dde885303ec25b8bb1175a383c2148cdf25fa12dc28780311d4e35f490381a526b110a607d850f1c1e08ac25b803f08f21d6c0188eab08521f444388065241605142c6918f0ad24644955442997622eb44028865091612342b4856d0ad617cc2fe81c51d4e0594016811b1afa03d40448fe302fe20f421486830eca40a2755c50f096e00fc7fa8eab110e2214444886510de3bf4245920b00ce15ac09483af28a216523adc22b0a1e12dc01f847917622eb49d68651110e22144448eab10ca21bc77e81450916123496a920b00ce15a42b6856b0d0216441d7802d029a40dc3fc8d7d0f9202242eb43c981f6143c63884b7007e2ec45d68db52aaa) (q (ReplayFast.packedGroup 6 0x25864b08cf895a713fc04d4ab7a83e0f5c86a4ab184e20bc251cc6d11cb21b1a504c0251e3525865c68dce8ec7012405b475b8a063e12387c0fb18fa12e4713468f8ca619446dd410f9b9e1954720405b80b6043c17746738a161b6232dc16905cd18062758aea8bff18042ff8dcf033e365a300ce2b1b1206846e045ff835a069c6b24517989e30ac0d18c828a0b01bc0d781a71965140627584ef0c91058665f8030821f05841dc8435021d113634784cb0d79091e12384370445058622683b906e21c3c1a98e9d08ba41f402d8e4f0d92058415682f2889b016c7ce44298352068c6b2426b84d60a5a1e4c6a520f90e8e5ec81af17f50b560d08d0c851f15e462d42838af2332211bcf9301f5054e314815283231d343d64161886a1d3c15883b4822343240c8405b88660ee402d810f82ca11d2084c6010bfe258202dc43300b60ee41b8870f076a025e138912280b70ee4219816508ea09b402d91230e3d016e1dc843302ca11d4084805b200e089a02dc0970cc6016a04bc3b90866059423a810f0769016e2198165077211d4084818f0e9a0e6c136811123ea4f743d682270dae3cbc9dc84f1012e05a402d4111a03211d2084c109077210cc0b28475021f09b48914109877210cc38f91f5021e3a94277909281c7038c5628aed035a2b4a071c0e317ce06a45c040e3835606bc5b340d58ed647d204bc111021101fe3b1877924ae10aa037c07f012e36d40378e090a0a01bc7048f0d19be01bc70480e30062025c6da8165006a49942c1903701f635f490387db110e50649d6406f80de337c04b8db500fe2bea037c06f01aa10a470580e30062058470780fb0ca231c425d8511012e36d403f928b1e06059444388890fb62194903848b1afa15a481b80331bbe23249638d348127147c2d380930119058604b8dc91b69038e0b080971b6a08dc07d8f7319be038c7048ea71afa01bc638923b0506383a11bc06f01c6382404b8db50a6210a49b28e0a82c3025c6da807f238a50141578b07041a2ecc5d7946081c737cc289806f18e2025c6da8ea71afa1404707807f0a0a337c90387dd1dfa1f64437844d1c1612e496a8e750d5e0ad47ca40938fba3bf43ec8e61264101be21780971b6a01bc9c080fa80df024c66f8e09012e36d40378f351a6a462470584b51d4e196c6be8e0f034a4d1a037c06f012e36d403f807182de39a2037c4e100fe01bc04b8edb1b6901be027804b00de01c407185af0ab6025c83f8db481c7025c8258db48127025c6da802500fe071404940d189c201f204bc07f046e38240b08e0b01c610a40688e0f051e337c2848096851f058470582371c12038c214828f00fe0b5469a80491dc90b5611b8e0901c60584705842901a21d6c70740e3851e0344707807f2446038c63882d517d6337a16ac0d11c1e01fc74a40e3846e38240b08e0b096e038a147c2371c1212cc14784dd01c631c2147c2371c12058470584e10851025e0128096846f13540688eef1c1d05860688e0f02c2405c7044161846e31c42668160846f01fc0688e0f25ae03ec25d82371d2a337a0b0c07f172104760ee8ed91411038e06885171c1d034606880fb01ab01fca7a40d181a234d429880d51c1208ac03f80e318e20f2425d8e0b046e120472d852b2362337a071c0d11a6a01fc77d40d581aa10bc63840d5806a44cc0718cde81a301fc0688e0901aa12cc9c29377110e35f43ed8ea323a2337a06ac0d11c120354638803501c60b5466f40e39ea645dc70540d581a2382401a807f02d2020483782e505ba160c203907d023d01f67eb807c81a3145406a8e0b01a2485206ac5150cae01fc068928b270a31c42598b9081a301fc44388850fb6201473091d11d36337c6be802d0372024a03fc0d101aa382c26680d500fe382a06ac0d101c6337c06c80fb018234d406a8db5023a383c1d18e09096a48540229377110a46f46be8e61006206e407f8be91edd01fe06880e319be030469a80d51b6a036407d8025023a383c027816100fe0b74172918900621a1414786728d0b07a42e785150cae1f9c44388b3014a2adc997467381a2038c66f80d51b6a030469a811d1c1e173c06c80fb010e195c1d18e0908ee2ec45d688a7244e1814303853f8daa1b4c2b6856b0d090a3e06880e319be03546da8025023a383c0cd81a10a7e23ba0b0c16901a1038e06881611c160a3c07d80e3019a40a46da428f81a2058470583a31c12022c042811d1c1e11dc29886731a6a03bc28a84cd231205bc01886510b9e28e408e8e0f0ce614c404580ef02c2382c0689207051e35f251cc7d90fb621f440d88870a761b94826862a8ce7058470583a31c12021408e8e0f08ee03440648db523a2195c3ec87db10fa221c26691890ce64a3c018932f0b1a23b62e7918c82c30e8c70480d1023a383c0b08d35019203346da91f701f5058608e8e0f01a201140b080fb01c636d48e887d91cc2452c26e8c170061238e2b4929e82c30e8c70484b502c21f6ca8f41618746382408e8e0f096a0274045853101de47dc0689207011a35f40cd816127da55247d7453f81fe35f21d1c42f01a3047470783a319be034407d80ed0a7e02343ef8e8711c6382447692bd006219442e786050ad24e4a476c8e31c120e8c66f80d101f631c429f808d0fba3bf43ec886f01e6382c28984b9007e) (ReplayFast.packedGroup 6 0x347232ec65d2a591a9e396950887fb2d9401840c787fa358406388c71abe1a9c17a8b651ac528d625d803b11921fa493948c78d4e21767ce8eb10a1641c4352843b1b6a1b82353c0c707fa358465782f705f2357c6b1868784da1a94a63464b85560c522dbd48d0445151e82d924c856f14b45be40c7856e357c0638d650a8e3ce465745478a8e359c15b8d5f018e35947dd8d690b6e310425c803f1dfe0ad435340c78a8e359c2db8c4107fa358425b80c7195e023c3ed8887251235a42a38d670b6e31040638caf011e1f8c3ec886f0fba3bf4433864b1ad6136c3358bae8c970ff46b0808516562cbc71c40c78c96342415b8d5f0a8e359c2db8c4107fa35843528e99018e35a4380941c8c970adc6af85471ace16dc62084b7007e192c3f48efd00ce0ad435293ea8c970ff476e8d608a8f151c2dbc2b7212a357a2acc0e929e9151e62095511ad2151c65782b71abe15641fe946b1ac1156625984bb21e235922a3d5511ad20ff46b0870118820e446b284bb0996290215bc3fd1ac2151c15f8c41085e35942db8d090a420c0415b8d6720ae01146578e5d1ad21c0493991bb06950ade1fe8d610a8e0afc62082b71ad21146291954c856f16dc68483fd1ac2151c15f8c41085e359423b82b7057a192c657850b08a246246b6445187fa358438083010a42021c5958b2f0ab214ec4458885106639842eb832f24e64dec2129361109621741e6845107c228d436f8a3b05d20dfa2acc6510ab235aa325c3fd1ac21c0424d83010a422cac59790df23421f843ec80831066232c730832f24e64dec8c48425008235b44228623118e192a2dbc3fd1ac2151c15f8c41085e35945988b2d278646746b48caf0e02144c86f8a670e121f6c2598d67110e4c9c240852b0d6e46246b692fb0d0e35aa2a3c5b71ad20ff46b087010a8e34241808bad1d1e0cb40028caf105a142c40f8799a0360a1a2a3c547188210bc6b285b71ad21e646b384cf07fa3584380928f233a32bc86f8e8f0fc21f6c17f8833110e3c64199813f2312111c6b6822325f611148bd8d6a8f33144c1fe8d610e0212d43958d09233a299c657472b8e021caa2dbc54718820ff46b093c31a120c042db8d6720ae397465745b787fa35842a38c4127863424180852109fa137c2178d6508ee414c2db8d350b1a32bc327808f1d1e1f6443e8c17274a35b42e6947b1be5151e3cc84fd0a8e4e346b34839807649343f28e7c8a8f1e642a383fd09fa017486b94f48a8f1e648358d65096e151ca7a479987fa35846b487010f324c446b3479987fa35846b487012666342402e8799195e03cc7e18e8e8f330ff46b087012666342428583911aca12ec944888711162194419848d065a1a4c17f82ed05de3c643708013087a36d478d4547807e0ff46b082bf018e019c8828d0887fb0ff42a38c4101ca1e6429184df05c640522a3d3a71abe39443cc85231ace12dc2938d090a8e20e23ccc799107339ec65747998f3253ec68447999c2231043cc8d5f10724bac25985471ca3422c6b24e11907245723ccc83925d61e6426f8c408f331e648038d088f334b1441c92eb096613f47088caf17fe1f9c43287db0f3202342468e510d2629a241cc8390a82423241cc827107238462688d649073209c25980d301be01dc657479996622cb4355454780ba13f4045809d00ee3584074909b0a8e359a1fecb2b165e35a47088c410f320ff46578f491a124e8c0438515007635ac845850b1aca424c36e86df08ee12ec6af869306fe04d4246826710c621b44338e610f721f5c44480a124e604ac92693ad085a0ebc15c883887fb35a47088c4101161e646b18b31165a422c6b284bb00ee401c9ee870b1abe0074009827305f6023c3ee857910ce359c24683fd0a561a4c86d81d89c230b8c6778caf21163594a7c84b51706359a3ccc79916ca32ba3ccc08b211635948798e110976023403b87dd27ba1c2c433801d00261e62708cd6b1cb238446b08e5110ce22249d68d6d1c22358472c8caf0a6201dc8bf85791acd39667088d61195e12ec25a8ee32a22359a728ccaf196a2cc4596819b091615a413e830b00ed38466578cb50336384477184bb1ca2221c3ed886521be41b41b94e51995e384477184bb251138463808e11110e35ac97d8d6d085e35948c483491acd38466578cb50fb6437c1b9836b1dd1383e91280b89c172a4c9024e098f021c926f9c08729991d7e01991448e531d7c36987c88aa31ca42a8888e9bbf110483d48f9888249f22b8c5510ae1190e1b08ec706e910c62f3864282a718a4218815326de228447c41418462049c0fb413b828204ea6dac40f233d35f60eb90509343046c08f836b03b1033606689a09a6b148c264854299bf1dcc8514cbf896e01da638c4b725a931be0f4898697df14947de4bed8b9e19448514beb9cc6267a5f4c7731e992f9e0ce81dd130d2ece728808e9763194c47b4baf896e54149294b919722023a5d6c3010a424cc25c8cfc11ced1cae022851b06024cc2208c3a70e550ee6216812710750ed601d813480b7016c20883b903220ed2202c4bb09190ed62028ab1076a10d49e24b8d9b7e1a3c6de4b299de6123a57dc7711ec52bae2f4941e8cb713b436f43b980b6116423483b915d60ed41b5865b0b7e542a575c05b080a2ac23a9c7290ea52ace6ea8ab319fd))) (q (q (ReplayFast.packedGroup 6 0x3d8c1d48f630da1113e7eb86d0884f01d499643ef866e0bb21d3c387076e3f1a0a9c3ef074e054c3db43ef9cde0e9c0a994ad1a110e9e32d87a712be25641d3848509021ba47298956874f257c4ac86ed126d0d7e1f683392055096615386ce82a70d7c4ad83b112be09641d683b3074e253448689410f5616ec02d895d12a204dc099895302a6248212cc95b12b2257c1f683ef129a0cec12c87ab0776257439387590eaa237c44086ed126e10d423a83e10ef10fbe4ad895912be111c3d7875711ca3b3c21383e1089e251c1aa876b07de1cec4a0476d866e3ac21f7c3ef12611cee24284830e760edc9b8872505220e741cb8a38889f0f944984427884e113c19289308e7f51b490a43b18f4a196a1d4d0c90d8d0d7e4ad86d106be25343d5865a86bf24a4737835f12ba542c684435f888e0ec44ac848509061dcc7a790d50f5e237c47288371d9e0ea44a3876d1d7e1cfc39e894112a20fc41af43ed92061abc4bf865b0f4a0fb2481c909120e25fc32d87a5090a120448586ed1ca6240a4bfc97f295a441632d91019cde342287fc8e50ead3a4e00a801f1d2543c61c5839708e93fa625b8c969f0b3adc45b497f8cb61e9c484890b0dda240c484848509023fa237bc6f71f0a25fa37bc6ed0dee25da86dc38d08e9435e25b84b518ed2126210884907951cfe242848306a61cfa86ac74d0f5d0fb61f68908a193121424083f69c1f383c05d50a788763e7283dc2a724ed41e621d877087971d7421083e7079541b635e86c690bf108442f4fe99ca60fb24b6c62112d93e16375897c92731ba449c43a9875210841f38f849d1310841f3844e9d0308ac7444afb896e3a0239ac0851fd1109621c8afa86bf1cd41af4141884a0502832c4d725391136156844c9cff00b473f4d4580264662271c4e31a891d0e1a887429ccf12d4733427da9aa09f2792c0551e49266e279899aa0b702248534e89813a3a22826c477238d3f1ea858fc69fd3143c7f447238e9e1c8a2ebc51d0bad40ae01082eca05307c406350198976324257dc4f5072e10cc57d449d893a25da80bc015003e04642dd81209ec71a84242802109063afc17847678e9a1d9c7b149178bf6245a80ad4db19d6338417a8cd4929712e404787db0145251623f8c8b08fe120472084b91c7924fe0d28d88926b07a48a7492f856a4c22496c70114cd0fde15486bc87db241c374890a87d30fa4496894507da24fa1f4c3e9125e0fdc4a543e987d20fac49a4fdd802a3c6a786c6571e193f360c5932e86971c041a54fc5896a146c04291d901193f0e8df811e8783058c1e0425381ce094a7e0c2f920f2023a7dec2f105de244c0b5836525312bd60278af49dff45a47be4a819dfe172a1dfc3bf15013ebe21a83391f2709547ae4327888e0c9c190436384da0d8a7c4c127084a20ea390c3350e413e16193844e906b061c21e8db4874b20d41d24f7fa2be12c2450c74b070222842cc48e79fae138491e473191ce02fa1d2c3a50e61211e09392f4906b211c41a4ef78e9e0ac41cf4b8b9dee2e2a7b2c2fb011d3d367b88f649e8f173c28a80870cae1a1491386e70dca029479cd34d0c5d3c3628a818b0a753bfe2e485a30b363f5c392873d0d99091e09982469d9b13ec7664ef38fca4932777c77b0db13ba622581a926a53b1e3a885c88a8b13cc27785449d734dac97d4225a46a0892751c077096652a2540c2a711f1185654080c71dc606a48798c468bc3178430a4e69841a097a72fc36b297a531a72cc01d00260f3c8ca4a819502313c0d78d67188d11ae23590b89ca305942c18fc49c7314548804a8195062a040cd8e099c124262708d21721bd38267b090c49adb13cca614d6b8ea21702254c7510e9e12a26b4cf151abe29a26b3c46b0f1642e246dc66f0bba236a5a9c5070f26433c5a986130d6e13cc3488019095935961c48385044d358e1df85c89ac31b5c27b4d5f89e61182684c77b0f063d8a657c27106220bb2629d3791f99310628586e120e23ac47ce8313037236d25d7c2bf10712eb6061917889f3143c25c91b283f31b7c36e87730d2607e2248c4f909212df628a80a123764e1257bc86d0fae218c7308af696cf229c5acd1e30c0d2cc62e78df2886310c43924b2f837a178c9e98f59044d03160629198965b12e48154b23897621bc5914a7186fe1b7a520c1b9226128ee28584f68e430eec15382e686e707c494085d91cbd0b2691f9280832f0f547ce410785f20bdc1648a3b0d4639bc52086a51b5236bc083819703362d6473786a10d361c941ea82f1003a44448798372832f2d64349808d22821f743ed84bb096a219c4438c531b5a123c350869b231215a43928db30f021c0497d8db10a0e3f7425241079cde1a4c083872114e2450425d8c52820f0f4c2f5810705e2065c00c819b165929c634981010e42450459684b5009e36b2390c7210e262d640cd83730a0e1e4c7ee8a70965b02348a087dd096612d44338dad091e1674255856909e6159a595cafd14da2dca520c6a51b5528ee16482f705f213f4352935b1b51231e27e86a11c121b7a164c6db05ee0be43c582c88e5b0f4c1788273156d0b266d486db1d623e7421d826d16ce39bc1bf84071b821b7427684ef09fa03ec019829705360ad41db82a705920e7c6ef8c5701fe04c409d8ea5028612ec0cd80510b4e) (ReplayFast.packedGroup 6 0x143c25c8349173648248f5888511121ccc340886f1dfa1a644f1929b117a04a47c243b98d4a310209ac40504fa04d4664854100ee13d209ac61f0a162dcc73791331b964fc409a8dd50f12177c2b984a4826b101413e8d210076144c2788dad16e22dbc2de86dd0d26123409a886310ce398444480a11ce64eb46eb859b0a8e049c21682b905820ee445088dd1d76291a2dec40504fa348401d851309e236b44648a350fd2222417f80a1275a4a0c0ed8dd70c9e1b742cd86930dbe191c2a387a7297510163118cc91b72041c2de84bb1b96101420346238b7a187e25d91331b9516f66dc85130b7e16f466445bf820e24b22dec7010a26142c8998dcb0b6b406c5cd44f189e2116c6e584bb081e33242b8c27d00ed13c66dc845b1b9612ec2078cc928d20fb2276c77b218d0f262e583c90b91103e285909285071754063427d84fa3d24276427d8a623d2414185310af2022c8038dad05f6370c1fc908b21e6031c6e58dd5097606949b184ed0a620a0c04e8579165639bc36d90071b5a0bec6e187810f220c2c17793dd04e61c94207857704f913b629882830af2101486284ec880b023c3ee88670d261a8c2028dca89db14c42bc8283011e375427682e1059e13c42a0c4bb09eb422c6e544f1856a1f6c44387dd1dfa02745958e6f275a019c6eb80390a5a27f2276c6c90da211349ee428fa2ea0a3a14ac297052a09bc3a08724890b06c49be4483872a16ba240c0c90ec50d3e1a783510f7111fe3c48ec4884b07c428f81a5229d0fb6083808e87d336fc6ed834b1bad0f2639e8f9a877b435c70d84bb18e90ec68dd9552875b178c9d843ab9e7a03ba159c015055a0acc0114379940a42d212cc33b18a509561d58f89119d091e25c90a082c31db4795401f8036067477c401b9e12031a00ac01b09da091c00a86bf0db10056123801f0f6e00544bc801f129e0eb40b0824712f61c9c00d85b512d21d5446f8ed70ae216e44b14247803e00541238259129e09541a9835512860f8c4a44255802a096412a896f02c21e0c27a847f09e234243b387511e5e25f44b4861f17f9095600a825912f2007c4a783ad11f605843c4801b096611fc240864f0b7e16e43d28977121e39bc4b1897d1a121d445f8825517f625a428c86e50252226c9cc9212803f196c00f82598e9e440200fc65b0f4e0fb400f83390ded007e32d87a7002a25f43c587ab220205841f684f508fe13c43a88f2f21e22ff41248622802b196c00a83530f160f2200ac65b04b2005435783ed0f061e2c7378d090ece52b400f86f684b31cec00d401f84a20ce487840158036005400f85bd0241095600d816107da11fc5fa85412959091e0b0878b08fe2f545ec8d0882a719b4a3b41098cc651da00dc01b0ea2441202dc5af00430e647e3401b82120ec421285c702d2006c1bc8e6f02a634240b0847f090219245f8401b884a171c1bc81090cf6198c1f687af04aa008419d80f301e20fb400a801b09e2007c0ac805b02423e6412c82471f5e02fa010c481090a00843678e5305d909661f6846903a203ca12ac425266904de0d589348213058421284f509da35ac27885431cde3424252815307da11fc241801b090217042e587b70f5a235c09b83bd04aa016c3d086410f3a0e7c3ab89450212096405f80eb037207448fa83e90e1d096624284811caa09623abc4251ad639bc68487ad0902172c1f6848500ea3cfc81546f78dee24ec37b893912790de627684f106f11096737842509da120c9f845bba24e12760f48f46884b058423f801b09021d443a78bf1084a16ec763867717ea12e4550916705c62ee4380849d12d516ee23f8425090205845f884ed09e216ec0b485430c932a8425c8bf4884b25643a7874d12ae1ba44af44158ca24d0a209c50f1fea469c251438f8a1e51b429b435f808a4c520c9c79d1dc104260848965123a17f44b941098212245c48a41618cb60e3c21287b502c2104c1f682511cde0d7c8788d0882c305841c7842507da1ed43c4878b1cde34248788fdd0672038c488891f0dda246a0b0cfdd0f120e3c21283ed09ea13c40c9878b0f6a092432484151a121d443a7875702c2247c48d86e91231105600a926c83270fb427a801f1f72064a1c7c415071e007c2df80150b72046a20ac837082a0d4c1e4c4ed1a121b741c583c8906f0e3c39dc5bf002a007c2dc811e8b7b16f408c4425871e13b421286c50db91096240874d090a3d8c3648e5529aa34221f7c3ef096a12ec64943ef9fd239221d4cfd101f506fe0df8f1a871f13b436f838f2a1644021c7c38f05ca0fb403a83ef106e0ea439d8483090222043d6842511ca198c39e839528fd2206440883707520e3c172907d07da01d41f789090f563b1c48190db1a11240e48183ec92130ea444087890ee613b427888d1106e0e3c172907d07da01d439d869302a612043da864f1cde34243a885c70ad2405c4848c11096a3022484c19b120f182c9c488a8871f22041f788370e76054c1f6848126f2239448387b50cee42146848383071e0b9a483d1bf07da314c481c2511d2523963d787ad0776292a440c6a5075110961f687af0f5a292c1c6842487df39bc27686df1a1200841f683ef2a1520de3c5865a8eb30c0482b47578c4625d44b689268c47188c492861f1245188e311862912cd0ea61d486d08e77)) (q (ReplayFast.packedGroup 6 0x277c0a587f9101a1db40ba85db1432049c0a081f7147a107c23a476d996a07644fc476785f60bd466147658a1e315462c8c1d05ea12d4496415b82b6315a252ccc11b5636a46d881af094a1cd23b1c6491b6d1d5e662806f1b82041c3aac7010e111d0665a8fd882b7143c662806f1b82041c25a80d7a4a63c0c2b495168057466c845850b0056035c09a8c5b02b630c428a8c59096a1b7434985bd173500ae9d1802a8e7b193ca3b473b8e021cea015cb6500551cee5ab83488e5700940dc80ff02d223344774727a3764eb2015ca4100551bde0b492548d333b6444244158bca3b821c0c5d50ca20624155cb670fcd09f60f884148057056c29880f104fa142c015427d8a16031c0128e6f0a623c6c0cd827d1b722d7c6de8db70baa12d49f881f928562e3213ece6f02b6142c063827d16e6375469083010e023ae4a768dd684fb39bc0ad80251e360aac289827d07010aae00a8eb11f3a09b45d5843b1f4e0c5438a839922aa042c799427d802a056c289802504fa1a6451d86f705fe0aac21d82f100321caa155c31505560dfc4fa46f782b6144c13e80c70baa022417682ef0032395c37b84791a3e1c9c25a834b110e20f427086f514851a6613e85b500321a6417f872b8dee1c9e68f87010696222c419947506591a662da8019003a09f434c86f7a8ea1caa34ccd1f0e0212d49048b9b0ad21a4c4f881691f8650422dad3c905e109f62da869905ea09f46d5469984fa3702325d077207516d668e82f51a31159617884410c950e066e78d2504fb3b748dd834a82b73d240ad41c18b9e1944303415b83823a448ce8513026a316c0ad8c58838304d4060851318b6056c8998c5882b7142c62a8701096a16d2017c015005e3ac47ce826d188202bc0548a3b00461dbc2b29300826b1bdc1c081c102b604d428784b904fa1c9c39d808f14ce1f6444990050d311cee25c872700ee14c402e80eb05f61cec1a386a312651cee84586988e4f14c402e80eb193a12e457b83470d261a8c2468cc68def422c1c081c102b604d425c805d0a6209f40758699097239bc57b83470d261a842468b6d1b9e331ca8f87db240e031c2aa82fb0e5a37021a3c03f09721b6c37b88930f9e019c15a8341068e0bfc3d392730fd221cc9e586e9136e09fc4e846f7a62226c413f89ce8d33327403b8d1e87034e8c1c043058c42482a097c0870a1e12e423c8887110a398443788931cca3dbc9e5920b26220c0c3798305025e0b0441e90d30d31138e043850f08f2221c442888910ca39844378efd1cca4f2c27186f310350e06899813502b607041c086f702b604d425c8e6f0a163d2436e86930e4e4eb439d889310c612345b694ed1ba11cee7378afd29da349a393c887110a2194730886f091a53fc68f46f7897214c46e7850b0af2349430fc61f0db90e0698882b90582422c1c046998fea17547fe43818972143c469888510de482c01f88891dfa01940948e61110e47ac3a484791e921a6428586dd0d262e6c5b48d1f010e39943798305107a489c1c085d128751a666e7865b973615c6285901a8383422c0e0427d84fa056a0e0c1c10ae236ac0ad813504d2331c6d58b6916d612e402e85311b9e15e40758d1f10b2477c04681af1b81188e46187308ae315c48c5815a8ae307040ad8135097215c4660442da1da0b5c352842d052d07060e0850b02b604d42078dab097214c436e8693091a218c730886f0af253fc68c43e98a1e12e45cd9209069247ac98886810e6622241518efd10fe0ebc94d41c1826a103c27a8daa82b7056c09a83e9038240146db41c18382330c2879484838307048998db6838300545af85070a1e12e423c8e6f0c461e2486286931abe123443188671cc221bc44494ff27964a2c68d86e30c9e184c0e08461018e14b4a328dbe8c4700fc28784b911a6482444288890ad221bc77e93fd241515062eb81de82b7056c458813482b70fa40ad82691b4d056e09a83e90c46150432d815b0949196e25c84f102b633022a0c701007e143c25c88d3110a22244378efd241601942c6814509e215046634623826a0fa489987011ef212e428788d3110a21bc905803f11123bf403281450b1a36ac2a0d2090ad250ba1f4d08b07d113c6083947287d313c409a850f0972150432d86231162330c2aa82fb00de04d42788cc309722d745ad8b5f0a1e39bc2988b7f275a0fa4a1593f109de481495b801f26c5196e25c850f0a8239bc298865b1986369c6db8b5f16b62d743528e67171a50ac36d92b70ef61e0c0378725035e509c04686af28e21f6232dc50f0972192438084f48c9316fc6634541999a16fc6de44f1a26604d427885410c4722c46db461f8d2616f624685479126218a2a0c13509e215042a384b90a621c041c78b8d0a1639bc5af94ec8a8f143c28584b908f20d249888b9b241247ac443888511120afc16082810d2609fc34b86950ad215ac3a4885110ca21bc77e8b5b2416138c94d802d16ca0514094806f1cfe053478d80c70ff21b840cd80890f921dcc2008765107915064588dbc89e304d402e853109e203c474c8dab094a13d2278c541026a142c28784b909e21b722a0c3b91b5513d628784b906924c445cd920923d6221444487330d0221bc77e869924164a6c4628129075e513a278c6930d4a2e6c252c7011b4d10b622686c8880b) (ReplayFast.packedGroup 6 0x497a48dc4e1159a2b3c90a8887114e195c25a850f08f232cc0d085d51216181c36a87c911d61de41f081d914152466015809b056e12d490a888710ca122c0b489170ad22214437850f0a62138448c80ef1b1a00e498784a09233026c270802b056e485444384b510ca12343808027122e1a4c024916b05a2246407f802304e641b248cc4e1256e076465a8a0a922f12d490a865b910e219424cc57109190eae3b993a8856f00ac04d81b9096a143c15b8ce702b61cec1a58b9b1956222c34988330092339c8b582b525c64adc67842b7896a143c0158e6f07562f2c270890d0d262e6c24689a710c6389444982b71a790eae25a850f0e02196a0dcc4b5037248544438865091a122c2b4856d0ad6126438083aa8933485444384b50a1e334424c816926ee39fc6b743ab8d2648544458833110e138428784791cde14c439d8499193e2b2c5648ac7004e05a40248efb25ce45ac466890b056a0b4465880ff0bb6047c08d81bb19a64dc4225833105fe4bcc1d5449988f205a473f919d15fe2c0c68592e7121506e666d8de70a161cec6e28d30813700ac737809b0cae48544438499121e1c046108b650371242625a803f23c24f2c03381490d020a8c380887e893339bc015809b096a48544438865091a242448786930a62126461080f3256e308c17a89b0893348544458833110e2144453865716ca12640dcc06f035a00b42858f1b0372311448ac5d516cd12660168b650a161a4c32b8f1b033606e424c8c47122317549cf490f8e7e00aa486c50b0db92426737809b096a48544438865091615ac2b68569091a223440c86570a1e11e44848c63183e2a2c54792e712162d946218c651cfe06b42259322921702248924909896a0e3a47dd2e71079026e04d815b11f6240e3808c7891f7142c09a415b8e02339a09ac4b50e022f2c9f8946d285650d204dc4b50a1e2e6c34992b70692222477e81350136056c016850b0692222c419888710a212d42878b9b0d263c6c0cd81b911f631e424cc44b25c6126494648fb896a143c5cd86950692222477e888510de482439984791cf2482c94d8bc9178e361409480890a823fb20adc06f1cf2320a09acce719b639e4615409b8692223440c8cdb18da379c6f8850b005a026c20281b90caa42ac6bc402b803604d462d88fb005633248ba842f1b9601dc259801b026a316c0ad88fb826a006c62d802b199213846dc83ed0fc220cc47d8d210a6203bc083870106020cb415a80991f8e26ec1c9935091f700ac00d8cc91b7204d462d842f1b96041c5b98e6f11f6375486286931ec2508459448fb803604d462d8db90056332438083ed0fb6221c3f088330092041c5b992fb1bae23968b5852d009239bc29882b505ca0b4419688c305fe0eac05c48d787aa0bc20adc2e302b5233e26b816920de3c9a462d20318bd18fe3c885ee8c6f18dc31f87b4917b0ad498e4015802a35a2458c0151ac1228600a8f4c91370054856413d802a04f2440c0151bbd04ee00a813a906f005451d4131802a04c2406c01523611fd600a8c068ebf00543af4461802a11823d5c01516691e9e00a8a068f4b00547904791802a47fa3b6c01524011d9e00a8f708ecb005478a44f7802a13da011c0150045006e845801a8c930694063456f856a492a278c04922cd0a3e1e7831305dd050616e91e701de4c7206bc4e11389006e09a828f18b2006c06b814122ea347c73782e309e21f9ca808e6489e31f6c5b690f31b9e481ca0680c6851f0504147801b81ae43cc0a0802b01ae04d42b7801b096a36dc25987011b9e035c3438dab16da050406b8e6f21be1f643ed8e61110e3b7404192fb1a3e193c6e88caf0f164adca4d8fc70d361eb48b086c10f3a2a0200dc01b0f2613c42dfcb77110e3fd43278ec48037006c278cdb70a1e192203eca992281006e2788e6f0a6213842df870101de346c5af8d8d1f8a009c3c5804b0336006c5498f5900f916fe02484f11cde13843808b5f22d623343c582d10db62a4c34991410336006c2ed8ea489e3143c27892090e6a15a40cd8ef5003515be2878c5518b212d42df414181ae00ac09a8c1d0eca331c2988ed522ea32740a0889310c615ba3b2c02b0a623b546618701198e143ca928b9a81af04d406b8765212a31623b2c0d7026a1d943b3828f896a04d4298828f00ed1d9e84a84b50a1e16fc62a476581ae04d401590951839129600a804904da3ac45d5875e81af4ed406b802b026a12946638c591b5637046e79175035e347c93f87638fb2398473282ff05c627c23abc01905d9129606b84a50eae12d4a7c4757826a14c462b8c5f035e3f141478c30894b035c0158135183a107e17184e102b72c548b34141a2ea327425a850f06922e6c442869310de185c171951c81af035c0158e6f028212d45b68fa88283143c3b1875702821d9c5468e6f158a3ea20a0cda7198236ac0838507096a2c1206bc02b094a04d40ad87671cde14c43b280d7096612d476a8b6d011e05a43f087d9104639840a080ef1a3e01ec8134141802a05a40138049195e23348b382b50282008c477826704e6076414285db06b6047c0fbc5850aee4044a534141803a03f4a1440d782b61d943b3853101ae03bc27089aa81af056c3b2850f0ec61d9c287814101ae330a0a0ccaf0a1e24b4024809d1cde2b140b484e1119a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x54cc14d48958a5a52da39fc4b5097230da14dc07f08b601fc14d840f00561a9444a873f212a011432b86a504ea11e46a485bb29be30844848ce08e7f329439f890fa12a306244accab19f21ceca6f8ce68537251c03f83b91cde1a9414d9095053b29e414b429b80fe0ee473786a5112a2b6c14bc03304da3e74758829b08760a5c1db829d00a21d7a44ac90f00fe250c1dc802b1a0e251432a8275112a250220ec41d1891250e4a1894788b601fa4a1c02b00fe0ee44a1894712924254612494980fe0ee44a186a50a6215e484a8e6f005648544a4888d1032195c296853114f203cc6108a632616076c05e80b91e76244a4a4c1fd212a308a4a3c6570c3209d4298805d121200cc2bc86a515b639bc29880f3160e09b4a128eb0928714c42bc815b1286251622d8cf89287186413a84051283425461549298baa35fa48cc7011c2d24267fa88891dfa2214437888710ca12d444a84051f0212342b6890882a713840a9407f80fe24a448c4931813a249a48cc91900fe24c42bf900515b624f6737893292771e4c00a81d50c012466015807f12622d8c25a8919127632b249cc5e30ec92466015807f126212d45b18939123245d4674893b900e269a48cc93100fe00ac298857919d2308432a8918927301fc49bc701100e225a49ad005194924ce8628f61235124c69d1807e9253027473789278a6224963c4866d03260644297891f88c243122dec4b50b7a225a48ec701057e4b8a10fc39d072e087ca2c4919896a143c7fa91e1110e22140a2886510de3e0490585692899225601f84b90a1e3fd42098887110a21944378f81091a1284399889486bf15e469641938cb21e2495981910f5a15cc0c990c4833316341af40ab87a64bbc17880ab0331245ea3e8fd6831b168c0c648458092383a30fcecb0061117622e94988c2f0cdc7e344f98e921d2c24f441d9d9631f21a3c7e910e6487203fc07f083e0d1a1c0c0111c5d0d1e03f8347070200ac20e89230a6212e401f84f9110a2224730886f1dfa4f2c3578067056a3e542bc80eb194a399417f8340883b00ac1a3807f070224640159215110e219425a848b083a1a54442886f1cc2143c23c8531121e29d453b85791832021c02291bd1cca4c7c30b92851cd61bcc2e9883c883b12d49f792148703142c0158e6f22663d2448b841d15424fc461b80450a162d94520942b189217fc1c08c8c883b142c32b850f08f212e401f84f9110e22144448e6110de3bf49e5920b0e9210748f080670292051c15c861f010e2df48de92f1069e08b44228b67114617442ca461f96ca29042ff891e883b34b49bb8a411ae50d1e03f834719de10bc67c84b522ea32ac02282e30a1e14c4270891d0692187c431841c923b221c442886510de123453584a28c3f15e44498caa868f01fc015861f19b630ac298857901d632ac1a3908b19f10d1e01f84b9237a24741a4889310c6123434983468c3f00ac73785310c3e15e4285913317f6322c6a784b9007e4fc4a1591bd1c89187e0158f49096a142c7378925124e0d249c7861f1ab9249625a850b124a249c1a4889310c61262493c4b50cb5249659294ec923b12d42878887110a2224432886f1dfa3e04246920b279a1a5ca794247804e012407f802304e20a3c0dd8167a6720e7c0b39466815b379c39d8d308137198c4c7407f813600ac123842f015a33542178ce10e0233e428786570a76221c442887d111620cc40288a71a9232940248adb1cde45ac15a92e319d60a3c7eb8a6319f6173c3c58e0b196e06840f08f830f764ea4317872f00fd02b6217802b1cde247449280ad233a34dc0228bb90a162d9403781ad14824fc46bf942b07023862492c42f1c2e37e4380919d1a9e3b7418087ed10663e845b28e2a923b0094217850f1cde221c44288051cc224744928bb9233a34dc0228e9b229639947b78d7f1c320bfc0ed82ed05de007400c827107b2492c7eb91612399249632b88a7004a142c270842f1cde46746a48b111e36066c9f886df0ee64ea43058d510ad2198c2cd85c0923f142c52089151a1d24764428e611c2e3b748ce8d4e848f026c287802b0a622474079891f048e4cbc27c87011841091e29880f3048e422c6704247848e12e4491d08b1849091e4448efd1242091c61284d50e022712490d08b19a9247e67c8c2b02b6135425c89c4923b00ac899891d0cae247c27c808318e5247e0159133123a195c2878531110e221444488a710de3bf448f8c73097200fc90580650b1a05145b2806f035a248c70c8663124203c469b88931395248e28591e3275124868c7939d0ad23e0c6bf491f91123bf40158e6f1246091c49088891dfa221c45386570a16091c48f86df191a1dcc9d4819b2261248e44388a70cae142c5b28deb035a290436f8d730ee648a2490cd49186d247e550852d0ece13dc2e685e90bca312477081a1273d24762858e171bf2322c3808247057e1f5441992e326b638aa48dc48d09161ccc2b593a085ab06b416a4919983e1cfc66d42b7835a068462341b981e2466204dc02b013606e415b84b5242a221c432848b122e15a4442886f02d22464270891b19424c3c942491b89c205a425a9215110e2194245856b0ad2123434a8697110a21bc2878479123a32cc48d890b0dc64c3c24f491d809213844668169004e03fc08f811b0376) (q (ReplayFast.packedGroup 6 0x143c7819253011e193c2b487d90fba170443788670b1a123424f8693206105ce0568071096a359c750806f0ad20bec92940d7a56e01ba064c4b502e502b603880ad069602540648c1f093601fc11589528193126c03f80950e021cec64f80c9096a035a240c16528910f6e25a816f0cf63a84455925486f30724704434b80e239bc05680950e021cec44b939b0d260d2c17a8379256e308a1bcc49b00fe143c25a9209012a511c2b48ac1194605bc2708027038e046c99c801d07023f5c1e782f08697025403880ad096a1cec287834b110a21bc44588330e0248242b488970d264e6c24d807f06f230640b2867b105216348b8849f00721abc36482b526f20ccc240832c86f301c4056849b00fe1c0428784b521d248220b9c7890b7d02b62878071096a0214380834b125a1cd444b9209110e0bdc17c87db015a011c1ed837923a21ccc25a850f08f213d42b585fd0bf22a3c0b94379910a21bc28784b52412225c399808508f231b45d3837887b7011c442886f0a1e12d490488970e661a4c04284790be229a46328b8f06f347ac4f184050d621502056c50f00e212d449682f70e0248242b482f90e6a39bc24d893721d200ac0d5819d175202b46f882471af105ce973853480e3422c04a807119c202142878479093605cc63984b91092385c8e9802b06f2386433283db202a52846bf81a5240e175446a87d90d3b4d5440d43db8972025467080850a1e11e40478a670fb2224c4378d3725aa482c296820d0dc6163440d85cd0c890de624d850f012a338425c91d3005637845db8bb5275a1554443812f202a1f6c69b81c7240e504c6bf417380e237841ed869d02e6386404a8ce109361a740158e170356198c2878657281247443ec886f1cc20de469b80451cca1bac253858d0ded0de65dc8e6f00920de498993f886f313845dc8e6f06220c4c7e39161122d05ce04a8ce1093600ac70b81ab0a1e195ca0491d10fbe3a1c40b87d910fa1f6c2708085176e2ed45dc8e6f08f2173c5f9816d17da175c86986850ad21dcc39786d30dce1b9469b862f0c5607ac2c6858f0b8e1f24386814502e6057c46e884d0482244c3a983cd088e29541bc8a4e8d3b02546708e17010a143c23c816f11ce1f6434e8e6110de38643328f351a6e49540228e650b1a129c3798ea71252206a473cbb91cde3d94046920700de066c6bf802711cb03fc4b4469d8b9e19440b787d90fb621f486988870a761b94315867b0d390f6e1ed8e190cb225aa424cbb90e7b39bc7d443db812a338424d896d00562fcc4b7407187b601c4424897711ca0bdc287892d0966437c3ed88870e7a020a472d0df0fb6221c04182f70a1e24b425987d91cc23b743f087010fbe3a1c4198095093626ac473802b277a2fec6a78e4500922392473c9ab1cde2504327816f1d8e273c79a907f28fa15a40138ea71a1e06942ea86090ee642e43d6843908e2239a4e7cb431aa126ae2988651021e2d0c6a7497787b601c44248977165a40224bbd0df165a2a7455082f70a1e24b43ec8e611dba1cfc3ed88870106193c25987010fbe3a1c24d8c8b277a4bec0158c8d041a14b44bb897b20fe17242b485a31d4e3f246248387034a1754860497b82e205747e4497787264de47e3493b8ef61eba424c3db00e2212417b850f20ba24b2424d0df0fb6221c041864f20ca0bdc287892d09661c04596849b1ca200ac9de86a30da23c3c15a878b1dd2320a240c2ff088e518c85e446b87ce2122038c3db21162e645ca8095093625dc63384e108d637e40388f770afe35cc240802b033a024449d901489033ddc28390cd1686256a038c701172a0254287849b0fc21f643ed88331cc2221c76e853b1a5a01c40c9802b0caa37ea038c4e117322e54337816f019201c417282d11e2638242408263039e40544bd446b8e02143c24d846b260600aa235c97718ce05a42708701012a2d0c6968edd0fce39843ed88a7110a4bec6fd8ea720fe35cc2b481a50baa024430490150ee611aa4bbc70117322e5404a850f0936017425c831911aa14e449689770336221c80a87db135637e43c980150afe18024d5d1d3240e00ac4c7d4171ae50f6e9da83da92e714c424d89248bbf177c30643db931e126c03f8973012a1c0467c939b184a13845a180950e024e6c61284e102de2b6c56b850f09363294a9e8edd0fd23984439888525f633ec825947d0b36163425386af01321b1c7eb8ee10f421dec2f383da931f0254490497f896625f60b2857f20fd25ee22382ff086a455c19449798b1a55024bbcc37165a34b24bacf01275925ce24d8e5100fd25be7bb8d7e92db19bc4b5c4e128ed25a688f872c92cf0c7c86548d3910e22243ed8efd011e0c8c03343198972143c98888d314ce221418c924292cb126c728802a809b008c026831490bb06cc42e49419282353a4b1c3c305dd257e32b802a8d331a649d6495d84da29c2484c7e710e2221ca7f83488a13406c2de409592122f6c484850903a6257448481d30a123d9c0168909012a257a4aecf6712b9257e284802d24f6256a4aec49b011601fa4adc26512b33a14783944492af51b49d649538e024c4415f84f492a309b475885b5015e13da4a7c531129b00b478d81c503712526a2d8e0c928f4c3480e4945896a12e46454943a7be4eb24a0cf351c892426016808b0936) (ReplayFast.packedGroup 6 0x52246b38b4128da1e7465187730f060d24753942b19361c9404485d5034e19fc0bb87cf109e218c0338f81091a0b0414087330ad60d2a097c12f015a04ac038849b014601fc845803f097239bc04a850f15b604d403382b508e62d043bd833f05fe39943f4887325aa1abc364942b1dc104d625c87cf1dfa224ca4e412f815a01c424d80a300fe02547378e3706b902b6095849b014601fc1158071015a04bc182809515e22bbc01f84b9026a341c2718349112611cc10594890f9e110ca5d8066860b021c25c850f08f20d7c730886f060a39947b792d524163fd431388870de620f21afc4b92a9212347c08733010e00fc23c87cf110a4f3403393ad058209e448485a9001904be056849b014601fc04a827b025e394467d412f8256126c051807f0456422c25c809515b22b5467c812f27590c16730886f060a3dba13dc49b014601fc03890cd04160e14a2240ad8256126c051807f00e202b41af80b7007e12e404a8cad19564eb432888871112104c4328efd0d5e1234033869304f50d7e038849b0146476c03f40ad8936028c03f807106be11cc33d80ac86bf02541aed08b194904ae095849b014601fc038835d012a0d7c53c8e6f078f359c5a087830ef63a9ca158e8306fd0d7e25a8095185a02dc60c8087008a476c61593ad0ca2250c44284131cc21bcc732435d8936028c1ae807e826b141c284412b80e2028c24d807f012a400449140c9896a143c3ec87dd10de3bf443392d51cee4f34245848d05460ebc340873310fd028e03880a3096a01dc298812d093600ac03880a3096a02dc03b40a380e20324051908b045614c40958e8106bd04ae24d841f18cd028e4b2849b00560324038831717262e5c09583c71bf204d46fd840118ce12e405187db240e3a9c6b9440189360d740154135826a03245cb8b9300e2143c8008c67097253049d643c7819201c424d802b02562e5c5c98b99062e39bc8008c670cde12e405187db011a066c755435da00201c209ac0c9172e2e4c038831712964004633412b893600ac05b8d2c8193422c09a80c900e2143c09584b91d0226f41ae83c70a7214dc25c80850a1e11e4a8f87db011a17d441e86e70dc6399477392d4878f12e402280850a1e11e4442886f069e5324097435d85f6126c740802b1ace38aa095c071026a03241e3812b05f60d721edc6631a2d0d7673780450a1e11e424d835d18fa359c01581ab22a616ec8a78c49191a076c2f4951486bb126c171900109c2542c01591d10fb2398473282ff05da0bbc19f8019002609c41ae412b811e1f647308f6f1cca1f6c4438045013a0254287853108f2126c095802b277a46cc25982ff1cde0bb41778019002609c413986bd07b603ac37589ae87b70b8ca85833f06bb10cc925412b85fe023c04287d9069e1f8442a83170456400454f830305da359c5a082ef04ce31f43b983c30f7206bc1ff840102560d7421143c79cde126c5fd8c8b200200ac8a98d970ec63d940468e2b0336009c0b488e4871f14b416782e10c4504d6845813484fb1dcc3e3420b88e642fa09ac0c900e214c409a822b04163d4c2bc8d4e841708ac298849b0af2107c61b4135819201c424d802b026a0bec10580b7819e1c2c9ee830b00320d0c05d80b708ce27d4100911c8417359c6a0413588f2126c0158555200239bc6458c37019e38dc646813505f6488463e4135810a023c3ec87db21a6221c97d830b0dce268a064c0c900e204d417d8e6f041602744b9420b8a6240142bc90f31a8104d6737849b126204d20b9c69304ce0a2a09ad005011e1f6c44380c91cde126c01580710a6204d40b9938f200a064c2bc8d5082e714c42bc873e826b45d449340c9a3b601c2056d489217a110c21f820a80e3025424d8071015a032403f8cd1026a32841e38ce7012a05cc1ed8c210a1e0114043822b159e2b3425a847928da0e3c9d68ce90a8e3e04246856d0ad617f42f986951212224c41e88051d4e1f3c36a8cb300ce4f34447933705821fec0a64173812a143c25a8349241205cc4428569184221bc270816f250a4fb42c68cb30b8609f43328ce8878f14c424d8e6f124904d603880ad01920254668849b00fe04d46739447184205cc04a84b50a1e511c610803f04562b3c5668d6728da01bc1c793ad19d23a9c6598505011217540bb87cf109e218c0338f81091a0b04140856d0ad617ec34a834b84fe100c20083c7078a114a0bbc4790d3905ce28784b506924824442856910de12049054135812a2b447378378819302b403884b5093604d40b98d291f8a03246f39507035e14d40154173815a04d45c38b8900e212d4287849b0192379c8fb802b288e318c5bf93ad1bd23a9c6b792072a4e1f7436a8867123504d603880ad026a127c35a82fb069601ba09ac173015a39bc03884b5012a126c01591f7019231e40bb8afb05f61f6c432806f011a12340cd801f04fe483409a9310893f01c405681730192127c17d85359ace01ba24fc49f011e1f6443784b524a615a42878f03010a11e429a8c790ca217cc63d881b02ca1fca29ac08f0fba219c24686930fb221bc5c8944125a9127e3848735112e0bec349827f00de4c445348c3318f20694a0b8c4486974adc34985bc82e702b4038817309c2032425a809506960bec03792b70f161a4c36f91410336483400f434b896a))) (q (ReplayFast.packedGroup 6 0x71c0aa924486bf221c453835e89c706bc0d28d0c831b08240c644d78c9e181225cc1a7117d12d61ee8ee0893f0b84a8c44238bc6468a1b4c16506d1104e0d38cba880b07a481443e985ba52c21b4c423003a531a1aec20109090d2e024916b14c63f5a1a4cfd724950c662e78be8860b0aa417342cba40e474406342c583e2192a151c50b1dbe036c0d990a88397072c76f4295a40a1cb41eb85e90b0a0a5214ec36b1f9d0a56389836d0bde03fc0dd8120849f03fc011415b83b2048209ac8a7275104a689a848c80e30d7403840c98c2a069428b4095834a1852038c30501920a740ad80c9053a01c41a480951c2e246418c4071853a12e406480710252066c1278135152d093e04a80c9053a04a40d7824f093612e428791d30056011413b8bd717a619449d692a1110a54c444441298972025404688d50252259c2d3424f812a011404284791f8a0a541a7824f08250a76064809d053a02541518c8b128a01dc04a8fc503360a740388c791d620bfc82b8e6505f21f9c8868c8285470a7406482a3058a31cc03894b3053a0a8c038809505960da4a8f42c580e2025414e82a3058a0b2e24d81af034a06ac63e8c490a6a00aa162c2a3053a02540388eb105fe39943f387db01220be43438c7c854702547e282951cc2399417f8eb100e10a5625a8863110a122c2fe8ff4819301c406482cb052a401c6a74295812a0d2c25c82cb01920c5c038850f0936474c0158129035e069414a8d410a6a343a14ac295019104a604a803f0972021403882750a1e023446a87d90fba1f6c4378efd110e482c96a806700ca4eb415183af02520b144128eb70b2a17440bb434b8596032414e8295186d0b2e06484b5012a01dc14ad00700e1093e04a850f093e01c413a91f709ea12d404285f50bfa122c0bb886281930a7404a850f09c603241278e171c56251417c892c849f032404a84e3049e0e8c14e80710a62126c0d581af034a00ac63e806f1a822f543878d8904ee00fc019834b21b24eb42f588d30d4a05949889037056a0a52127c24f012a23540648919012a093c25c850f011a1f6c44385370c9e1f6446a80c9010a126c8e993ad005612e4287886f2416163438081771a6e38642e68f1c849f0324271829d012a30dc6398c8b18fa0be404887e10fb620cc443829d012a31cc038849b251212cca5882b505b60b2c38082f915422a7477492fb065a0ccc0158c8d05fe111ca44852d0f42188a064c4d70192138c04a849b008e093c20283e90e0201bc69e81a9034600ac6c292f721b1093e25a809500e209d428791f7035e142427a841300de0c8c2fe824f1ced135e06484e30936025414e94fd005601c426b8c7919060be4481870889af39bc0d781a5186a2a6c62390d909e613bc35540c9812a023439a829d00e209d426b80c91205135e04a808d0fb6221c7fa850f096a1f6443784f922824f6c399808500e209d423c856b0be6206c02392e68193135c064453582ca3202202c03f012a12d4042807104ea143c23c85392412225c8f588850e661d24340886f080a15048b84413807e025425a84130e92399a284d2530bfa3c0a271c68700e103263aa80c889af025404687dd1dfa1cd425a807104ea00fc03383230191127e28784b5012a02343ec886f09f21f6c44387dd10ce3bf4042803f209a2c8a240c101023d108e1b581c7248d0a460cd81690522108c7158f771b11108e0b4947919022582148c4d70b063c9c2118f1105220e02229c2b30d7910fe58a917c886706bc03744238b0605a40914277835e069413b8030880303fc1368022812b0c1404a43e98d4a01c214dc50723c9025604a822b09360a6a098c1310276050a1c2c0ff10110d7e3288602869717b486c429da12a01c20adc07105ae12e4352850f1d620bfc73286c90fd21abc43992d4812b02548c58070812b056c14e803f09720d7403886a5012a04d4033826d056a3ffa04ac095194a254c650429d86ba01c4352829d05ae5294038429d80e20a7484a8095184a1cec610429d80e20254487415b860a126c015829d0696056a1aec45b00e1056e0388a610d4a00fc25c8275012a143c23c835d080a1c040ad8acd159e33a47538cb3011217540bb87cf10c6019c7c0848d056a15b42b586c925ce1abc41e887125a90d76038845b14c212e473780950a1e33ec56d8ce10a5a08343329289110a21bc905858d0c8a13bc2f293f0869701c424d802b14c20a741a584b9012a0d744ab815a86bb01c413a84f4869701c422d86190972025467c8ce10e0247ac7ce90b50ca219ec4b88a5d0de2250a14ec49b053a00aa182c26900e10a76038908700e21a9404a80711cde0a7213dd43105d24fe2125c5070afe54dc4ad412b8cf6470a056c66d27fd028e1bb8d7e80ff1e743bd824a80e3025405180ad0a1e01c424d807f025609ec18294d1193e021c5638ac909720c5c23c83e91126218c4428f81091a3fd42b4873312124acc66d85f30ad623ea13dc095014602b45638ac9025612e466e83050696327c13d8cdb09c64eb21a5c0a300e2126c05b807e860b025405680a3124104be99b814c815b02b403880a3093601fc095812f060a0d262de8693097200fc09a8067056a143c36886c90d5e113496a88790fde409a182cb63007e12e418b8e6f045602542878e3715822af455f8cab08e6) (q (ReplayFast.packedGroup 6 0xace33184e12312142c0128e6f2332243450593f10d361c742cd83c90b8201d42af809905663f1a483c50b121a1b7c3498773120d09ee024821704f617b20fbc0ff03ed06560d68653149d042e2f48194809b41c40148eb104da158c853810b0099293e0f48eff2aa5292e0388e1c948f01c467f4a458baa06949159206875b141c33781b7075a186c9ab90cf0afa44ba521c0711c7927e617c946a938301c466b459f80e234e2231ceb106b3429c9a8418d807239f20b7c16f06b219a47378027031a50ac2708ec70b3e1dec770844f0f42117ca44445788c6115c1cf493f8a2a453a2cfc4e1217210e47eb859e912f0b7487d42bd88920af4194436d86da225a1c6d2071b310d664e084cd009e05bc33d8ec72096057483f8d671dd616745c188cd0b0a24fc1ac838d13f124fe1688fd71e46226c77090fc8103020471581a31b2d02060d7893e80f7020403d913a926f24dc79549f9a17a009c76d825111dd243e328890f2811272e21c87a29383009c4e0867b02de272c12884e1209641fc241d0bd0ab6120a4e5c0270cf613844fc8d67139528f671a809092df1334027896e94774a94719496fa2fa25ba3e3c7c719411cee0388ce2836b06d439d44af8e9e12ba51bc02b0352389a1b1c36b009200a413683630046455499e4a3594da2fc2214ccc708523702514c6550761286661881e1185d282e1cb8ec71f2652b2504c4050141281e0388ca6863b4de418e4a058fb239849bd49fd9eb23af464049f9805205bc77584e1003204ea4f8d04f2376020a1d8c3b10105277e00192e08767052c1d9880121fd2746aa390de939f132c4d541578cf6055a09dc5cb027617224e5c1652102412c2bb8f9f12e623ba21cc7b708721eb24e0c67b02de1384750925500f604ee2ad813a937b01c467a49bb81de17e2261c51f0e11101e15284eb080e2e0c36084c293731ed485e844504bd1e3e3ec84b30f1d2026328880893574a3ca2f8f18928f3d644a349a181da2712126c1c7049922063db8ed10f69096e440825a92ef173c0d58653256925d60a290ea92e70e240b8913c87ef1b1c1fb86d091ef4d3447b489b8f3e1ed22c4c589113523562b48d1482bb132c0ae85a520951df611989ca8c3f03c474a45538c3e3662232c5531c89116626584a915ea4c5c2ce86bb0d6e1df43db845908ca23524b8cfa1006125be765872a92db1ab483e496b89762e6a4b4c58d0d5e12ba4b3c4cb251d259690b83ec83af35f40eb8a0901e12586a53801d1489256e07789ca8ba306ac5f685d10ee627d24abc1a30119254e0d29408929701c470949459f220fea4a1c0331d6209b40cb81fd0152008c080930092830be44a04553897632621a8c55306a125067d8808e924b073c337892491c32fac047424b8cde092a43cc5211cc223846f947e5810a398440d86e71f6918a652e8a290c52296a193c4cb10f21dba190c2b50fc90c7e43c940709610c76190831d064e0c7a18ec9c1063a26ea49bceb10ac7429ca4141438b36158a082c10502c6050a498c1ff2091240e53694808d3b175434e40c9811603223a6c4bb134d007e045801e894b1eac252402f9cde00ba2b1c52d1205004600885628e731d3439c492d80ae42720afc15f28f90a7e2f2829e8037126c00d4409866a41ea06ac40901a924a62bf948e924b132c5a948c78d36231a0c8c1911ef5248e2838fbe83bf1d2c0ef4921806626821a8c3512359246e3a58e6a91b7199479247458996236a394c2f91dd10fae3a38728874b0fac1d240159cde00522a8c7450aa113d627a8e490a3e354a18fc31f137108a609e8228921f228c0d7890e922f391c80c8e3c921f069c65c47f380621fcc07d4909835e428a451cced1b1606947184847916e211c4514903841a411a47dc02b1ba5167e22f847102de48f20a1c59f028510ce67184331c39239e67a81af1c79158e2b1813b827616ba38ac3970e2a3e9c7ce48e591ca35446e881dd1b3123962028d1f03c2343a46ac04f10f213343b748d389521dba45fcb8d0caa4e2a3b7d15f1e8a0e7a2aec5610aba1712149c76f00bd042e0858011052522ae70b81af19c1225e2c2812290ff00cc07f903d203921e63a88a36909f24ec86387ae8b6701542d993268827104c07d47398e723b0a209d4d30826340a426c577260121262d290130285209694c91f11ea9202632a8c5e8fe719543288dc68fcb00ec28f924d0fca39ca2d9c5b309610d7e1af93ac8f8f00ec8de41f383ea07ca3b1c657281d090e1ad80f30486048a3aad2af28591cfe0d881848e77059490d418588e606122e8c5150ba11cd60d38ed88e1f15a48404709807604da0fac1f10ca22d520f9c4bb08ee00ec0438651275a2d54443888903e607d44328efd1f021234926856b05820ae413c91ae8b6f16dc05c46f789664eb235ad3e727591aae2178e128d3b06840ee851f0ca642ac33fc81510262014313ce61245d188e0d192af0119180e17b8e388bf3013c5b045ed804e093a2e8d1d123a61f6425993908b7f25d404645bd9482367a2ddc86526cd16a62258b488b4f145470e8fcd1b0116561c384748aab52d414585691f45151e17f89628a8313e469582f91a5114d627c8de705f237c2287c4f91bc60be46f644f985f613e2284c6510b9e3e3497d44f985ee01ba27ac5110a2a355a0aac03306d6) (ReplayFast.packedGroup 6 0x191c265916320961e840b8915e884b338401d84251afe14542f8816503621a340ed914f1156486c037468d836241ca2c0c4c1251e4c9c35b852b14da0e449c980f30b0228345cf81008c8306b40d380c68c171c9c940456783b624fa249c5810aea3bbc896442d8b9e3a5c303430f9cc207a418782128843101450c441d8a76221c3ed92070c2a5022187c8f324b900d601a875b0f8225b40904061a1160182186c6c1061a0c3c19c8ef72026515a1d2c7830db50dee25f8492853f1d3c83142898ad2182a0e5c6510a221f643ed887d110e1bdc4d541c1819e410a09ac5110ca2173c35a40db88ce097a050c5a10cc61702030c0a100c204d406d81c102ea072c97241c181b631240d99050826b3d2462c86570a2630dc09a85d50342142c36f87730c0e0dec45241358cae312420e81ad026a32342e78685114e181c3b9850b0dbd04d60388c870bd214a441b406181422ccc0508f4900c1040629580550b4a16842db40619cde028452085f100c2347c0158b6d018e17545b285ff0a161b7453886df0d1a007400c87730e6e1dec3928101038218246e88569053d040601588a51db2458c6e840619cde028452085130be2195c5b285ff085a040401d813517c217540ee937722da1f9c33f864b0012229c40f823f047a181c210814900c20e9442f8288826b01c46c9850b14e21b7c00c877322c6366409a8684820317c42ff865700e2144c5888d4b1a1e142c9f881010c8246cc259859d285615dc2e385671aa223940a28a93047a1dcc09a88148c83175431bcb67110d10b62f885ff0cae144c31b803b005a10b45f085d503ba45b43f3867f047e192c11e800b114e05244858f830c0e3a2436a872f07ce4dd2216c42d1ae518de696850b12b917462f488368b5b144c99792fb005645fc6e842138b9e2042050ce6f042630942d68ca50ba222140388cf50a2600ec73080a103b623fc01d8cfb2296297466345d180e233d456d84cb0ba214a48b188ff0cc6016402b845d88ba3a74a7b863711621eda2e8c07119ea30946528513099600ec56d853119f619442e792fb14ba331c07593ab093a4c540f487eb0b1a23f445a8fb71aca18bc3768901088223e43b785c709d615dc9f845ad80e233d48bf807119ea144c67d86510b5a221443e830b139d16b667d865100e233d42898adb0a6e12cc993833fa51e1aec35b8a6084b3132c3d78979251d084e8c585f10a6239bc1098259154231f463381af24fe0bec3ec8e610a260cfc61b8071190e190462c80eb0cae17448e993bd0e8226b464684b308aa16b41a189a30f521dd22d6c52905fe0c1c9398039095616b4a5c464180e2321c5508641191a26de26591630b4229aa320cc7d035e154674b8bec867f06bc93f87d910fa0c2c2898aa100e2321c80f8c590cae474c2599327251e1aec4d58f19191a086c320863b29c10966109918b0a6239bc12c833f01d628dc52a855105f606bc289866308ba26dc01d914f03b623fc4af89ac91ff198ca2c845d11fd26de0388b111a9623fe26588dfa2c6168402c90130b9115467b287d91cc20bec2a8926305fe0bbc4d890b50eeb1bb44db45518a263d943ef8e870fb221f417d81af010a2c3c68f8d510cae4ef42e78bed13ee1dd447f89b310361d4c36986e511be15443154a558a2601c47138dc11a8206ac384936d0062076c0ee866323f2362251bc51300e237d46968deb1b5606bc384936d1bf6076c0ee866323f235ca19fc51300e228dc52a81af1eca1f647308a7517e2352c01d9263229e11cc5a0867b2912297417f81db0f06117417682ef067e006413882731d7e04147274a7594ba14a426591630b4212a4535c0590cca412c22e816294bb11cc5a094891da2296e85a82ee94ab11cc52a9207011a36240cd8ea70cf605944dc4a5588e635040388e2717b21f64730926305fe0574a4482ef24ce0cfa51bc0711bea34b46f581af011a1f64730926305fe0bb423982ef003252248b190b484b3144c0388213231639bc51a8a5b016e295401591d309660964331845d27ba0c2c138838f1f8d0966289802b23a601c451b84b31c7e2fb43b993dd0e16006413890b513ea39c47e382590f5d29562898e6f14ba06bc7b287d910fa29548e984b3251e4c9c35b86bb00e228d48bf8a618b3a16943858e9d216a213a52ac071146a3a2c8bf84cb0d7629546e84a5d8a26370432b91d123a61f64259887d251e168418589ab0061296e0388a350a2637d46f581af011a1f6443e8e8b22fe132c35d8dfb14ab4a3c32885cf17da16342d28d910c551fc63ab9162842714c473787f11542295461b85151ace316407591d10fb21f6c73088030d0a3a6c64694d72a1e31242f483091c9e084ca8a4a5580e2321c289901f18b2474c25992b7264e1b04a7247f180e214c473787f10a26296c11591d123a603ac3ec84b31cc2295493182ff29ad29565888d4b08d21e2ca6b950f059f27d43d78443059e295252dc5311ace03ac4c48b6d00561e2ca6b950f099627d41838a5585c21dba527c01922c5282e0ed916e93fb01c471392fb26ca00c2098c0fd027a04c245cd02f0fb11c761e980ff03764df490885da8b3754ac2f480aa879714740f08653011211dc2b4856d0ad6171c2c68c0d17621b4c36a88b31172210445388051032212c9d487bb079608fa2afc9fd2a29)))) (q (q (ReplayFast.packedGroup 6 0x39bc0fa82830a2612ec599865b275a46cc6934369834207841b783ca85c34a2c170888685072ccc14142e1914e2442141c51300e212ec141865b23650a0e59582e1005507d6116806116660a0c00484bb1cde07d432d938483eb00ac28584bb005a290478d80c7033607d42ea8b8509964fc42ce85770b82193c0fc42e18a520962163d16300550a0e0048061045a2ccc25d8477093200ec28a808710c6219c73088891fce49cc9c292e903b61b9c8eb8283103508b6116806100120b1c6ae8b331a4a15c43a642c7801208b40308b330a2612ec01d850b010e11dc36e81f30d2612341da886310ce39844448fe724e64a2c3738233103618746ee422d801208b4030426b858e09aa116ce6f00e208b422e8d5484b3142c3b3890d082a20da116c51300e207cc1168c090a1653b2116c03b010e12ec23b8529121a1a4c24688631cc249cc373881b0b9a20da0f9c57112d501f60cd81a11f1632e2030c061001239bc0f9807d0976144c8e980b7005608b4118c30b195e127c481422d8976144c8e9802b018e06948a0869329c61c2c95b823080fb02dc03e8071045a401c6ff422d8056144c03884bb045a392c4d386550d263c0c95b82fb1c6108b62968071292a12ec18593dd195e006413980bf0d7a085c10e8ab3071e51748a0407d816e01f42958071292a538c3858caf087a132c3b7928f07120b84368859d096a088a03ec071292a12ec18594e30e1632bc10b821d11860e3c95c8cb5223a01f20f9c061001239bc0f9822d0a2601c425d836915c200ac8d98887114e2194245848d0ad21a4c1e38d01256e096467643c78a5a0c2c38593dd195e007400c80130db602fc41a87c111850da628984bb14da01542958e8b099645fc35d86b7251e4d3c2d2859d2516221c432848d0d261b4474e94f7252a111442742598db606b41d54231a23a1b6a116c0b700c107ce0f98ccd00e233fc295805515da12ec745916309961aec35b8d07251e269c2d2859d0d261b4474e884f29ee4a543cf91e883e701c480f8cfe8263059401984bb0a722e6c90488870d2615a43ed8369206e138c0464061801212ec737806100ee01c46538a47231601c456f8add0a2612ec66b81f31a0204c44af802b25164a845aa9377110e222411681db046232e442888651dfa23242f48be5091a4934a8a83c305020fec676413180e22b7c56e8cd703e6340457083c680c3002425d80770a26002425d85311cde018412c80eb08ca2b0464e86572366221c442888910ca3bf4245848d0ada15ac34985e1193e00cc593826d0262161a2f0cabf157a11dc34a84cb120a270c33189c7195a1d4c2eb93ce88cb0024737806104b2144c25d8465269e4a2c443888910ca3bf4246924d0d260ad446c44659cde11768b180570b42132c7db85290952198c22e88fe85af0b5c8b186a51f2d09667378a7480c312ec655803b00c233348de8d070996168433188ff0b92076c0a2929280c3297457689b6801300240308258805f00bc74c40618bc2002403084652746385a2f0c00908ca252c2f0852b00c2385c5dc87099cde247a2f0c4650012018470b82690bc11bde9e88e188bc314c400480ed08ca34dc670894b00c2385c9e88e1905be36dc5f981e901464db40d4806e88cb4014004806100e247f470e44259b0a007c6de81dd26d90026845800900c24ed4645437995420de201ac1c91d5200d2004c4251e9210940308e6f001244cc4938a4280131094030850b232e142c1c88d4f148246dc6e785150a62365c0ee82cd0fce1fac402881f102e1194722810f16ca38ac2ff8f410f7608fc00483e507c625744868be31bf111968b1801907b629c2212c0611cde422c212846500e228d47d4446580e238f451a8465067f3a2c265833e88cb01c48bf8e3c884b422c0308e6f0dee1092112c0711a96132c68f82251aa22fcc1bb8d0e884b119435a85e121e60f6c7228bf31b2e1e2c23481bb084a1eba2f0d0f31b9d08968b185e10449119623293b51a9d119635a8465276a38aa232c709276a01c46e78e3d03524db40ed81e908c91c2601d87091c5637040c991bd00611c269da8dcf17f22fdc0d494e7011a0bec42c446591fe119237bce6f00c2422c8ed86f6853f0a7c3a246f794ba01c471e8bfb136d1ad69da8cf88bc3005c0e145879e56408475844af8ea212ba249c6a3272612fc2818eef0d8e1d3c35b9022884b42d43c5841a806b140c2c3803482e310144cf4035806a0074847837f0bc10186030817104b331cc281807118ea2a5473786a309264e4a0b8c17100c2422c4a5417182e247f4030825909964a3c2ce8bb90a1639bc9f84259a3fa01840b8825922fe386212cd1fd00c2338428981710a6219442e782591b6e03cc8e8878f23a509662e7865119c2144c5dc8e6f084a35fc0d2920717da1f643b9887d1d161aec12c815d1e451096295805521c208043288bb91cde05941ae80ff125a10ec43f83d3036233840379015035e19ec4fd4171a3fa018469b853102e210946db80f10d6a1bdc0ed91b509664fec00791988def195c8b78d7f03ba198c4ca46b59b6e34dc01d8e1903d2449c24e88fd0a163a7c1104425aa6a05c68fe80611a6e14542988ce101da05c46db870903564db40ee8e1903b645bc6bf417199c200ec5dc8e6f084a386410285a10cca35fc0d2893f03b6) (q (ReplayFast.packedGroup 6 0x4ddc60e412f8a5a0c2c38593dd195e007400c8013017e087410d83df00e21c7c0979163184d04be6f793da819f068c30a407fa76a035c15180d7019e04bc03080091cde035c067813500fd04ae8e0812b295a0d0c1df8260826b12cc0b286651d8e11cc1a18263061208249d7407f80fe06c40b2812a825f0594239867b04c60d0c220820a80ff01fc05b83b280ff04bca1581650cca29e4239807f0256098c937820f04120bbc84791c1060e09cc85d87250b0a4a62097d4cf00ed033e09780d7019e11cc5a0820b29123b441ec82ee825f3a9c067c0d700c204d40678c1b189e18542a88c50819f018406b80cf026a04bc1588c2b183230b43288ed9114a10b2158c061025e002406b80cf026a0ecc04687d905620ed664c8ed918790ac625982b0876706e409780771856306434c8c2c826b01c406b80611cde04d46258a83136d04d6030812f0012035c09a84b300e24d946138c9105631754840829f8ad202343ef8e87214a0a0e9b98608837301dc60d413580e2033c9b28077184d04be28b81a5034e308a06bc0d7274604ba06bc06118f2035c63d81350a622534097413580c204d4259812f0a1601c463a8a951cde4a3c2ce93f0826b173c3288061025e4eb4443888d114e201440c913114822d940cd81c5188a01bc3038c5503c24c943dd40d780c214c40388c75025e04d425993fb246a003c06b81b8826b018463c812f026a30cc06b8c5526ee2904622413580c201c48bf8c74825f018409a8c79025e01c463a8c5518422a54737828318f62fcc622861b0a0e4fc2141c061026a31e403893d118e904d60048061184204bc62a91d10fb6221c3ec887d0a6201c463a80f308ee144c981828318f6127409a8c32850701840048c21025e31540d591d10a26474c25987df1d0e1f640388c7508ee14a48bf91630cc616840508c33007215a47f584e727a904be097806118422a54737807118ea0a0c61982b109660a7c4928c7b00de0eb43118c448563002433a847e850704bc030807118ea39bc158412f80c231e42988c21152a01c463a80d718f619440b2812f09660a0c076822b0cf6260c1d989cc850739bc12bd327251e1aec35b85a50b3a42047918585082e42e2097c06118f219442898a951cde14dc44387db240e023412b8c4481af0184038936518e9018606b93a300c204bc28980d7001212ec1da8dc9050633a43e38cc2876b018403880d700120ed4671851305050ed60308531025e035c7378a6d0a5601541da80f3291a1e2433683cf0afa0f1a1e7ca6d12650ed609780d70a5629b473786750f120ed42be87b1078f1e9c38d87a2876b29b449e42b18a5629b428386750f124f5c2d985890d164312097c53101ae018415883b5025e187a1dac5dd039a4262158c0d700e2018400484bb27a21974671412f8fea035e004806101ae04bc1588531117e12ec289865b25150dbe28591991a8a0bb4a8d82f1001e0f3c9a884b0856314c409780d700c200b40dc8b65273a142c2968767106e423c2f2801900e239bc8b18bbf27e10a560618bad0a56055e4068e5a825f018406b9191129d035e0308009097614c409780f300e2055c45f80d719ce33a46618ce30a22173c9c7888510fa0c3ca1c8ca081af01840978157001212ec14a8dbd1c4a1d349c78693110e1f6c04681a901ad0a5625d8531117e39bc28991d325162d7c44387db0596023412bc1af00de08b614a83d32491055e030812f0012055c6738cc300c2002425d807119c60ac46509377236a282c659415782ae01c470e8dbd0976144c1168d3d00765364212928322de4a8c2b3422d80e20dba0abc4bb0a26055c8e98b5a82af12ec0ab822d0a26474c9458b5d1a362214444803b2a624a82116c4bb04ae08b20abc4bb08ee195c4af8b5d0a2645fc68d92a9011a17d42fe8f8124121f94431412f9ace0024030812f00e212ec0ab8ce719c633a49d6888710ca235424541ff80663ac494b83670ebd055e030806f001207fc09780711cde055c5e58e1d076a066c0d18d85040219ec0b280ff09b2097a1dac0711c3a12ec04693db228210543ee415780e212ec0d7808d27b645043ee87db0ad21a4c77e8887275a055c70f412f9ace07fc0388061056204bc1b7d17f1c390ac6038917f19c504be289800900c201bc0d7808d0fb6221c25d914127b615ac39985690fb2011c042861903fe02740388531045611dc737928b0be6206c34182b1177a1b5497387c9111e1fe4407812f1d4e3602097c1af011a1f64401812e856319a410694590a5a01542d091130c8e12c43d082b103f7058c2e2412f825e000c01e922d1fc60f140fd412f8baa02343ee8efd0fb2200c25d806724ea0b0409741ff8a62018400480ed1ace0dbc2898071045612ec03783b503fe338c5de8bbb1c3e10cc04943b59a7a328469f81af0b7d07fe037822b09760ed402381ff035e02343ed92a9110e4eb45e741ff808e00ec33d806f1cde2f2c5e48e25078e07fc6c244159dfa15a4349815683ff059434687ff280207fc43f8534878f07c40d1914e876b12ec6738ce90ca2182c5aa8cb3071f076c346436f80e208ac9b28e1d19c634e45de8bbb25523a9c9038d8085071e2425d9436845b00ac02a82c683eb22744604061a76a01847a481f4827b015472d81010b6e12ac258844d027907d611680610012) (ReplayFast.packedGroup 6 0x95a01ec09b0e02144c46a92088003018410881f300c2000401e807d16ca144c380896b0d26310425d9289111620cc015813112be12ec944888b1066144c380896b0d26142c03891311482066c1708d8b123a35d2098c0711c6224746ff407d80020184035c317129d00f6a9a800183e604c40308071097639bc5708cff0a261c04944910312d64824443888b1112329c3498569100a20cc77e8001005600f4676806b1a0207f41168cd719721a240f089de80d72014570930714c601f465c81fd1f7a335c1e189f30d1100f60388ae11cde247401e400180c201c40f9813119fe12ec289870124124a244448efd111620cc443856b12d61ccc3499103194e22147378001256e33b2000c22b0d262b8456f8add08ee01ac6808001007b335c59381fe800311dc34a8689007a0004a4887f880d708ac5708adf15ba3a9c5318cb912161b4c36a888f0ff600f41518cd6807b0afc17a8689066601ac01e844902990c36737846106190d067ce8eb10eca10ec873430d8a5629b4283830c86370afc344897500d50c36370912b1245090e2b48061062e14c415f86891e6201ac00282ff028a0a148f982431e310b3e42e80f0856f1a9415b420b8d4a07fa0f9c0610416144c38081f2856f015453681fe841714c40308317041603cc25d8701099627120c7c52b23e63c640798157906e063c17740c38a56030c0ab42b184da098689d91b882630184108813104c20182151c0331f3a3ac47959297195e10ec85d426180e20c5c25d85130e024a24a35896b2412221c44482f905ee1a4c2b487db1dfa0234130808d033639bc72f8dff173a481c1168d7484c3022c28788a300662c9c200413182620184108c4bb251229bc443413180c20844098423186360c8c7798fb482630c5c25d85130e024a24881946b12d6221c17c82f70d261f6c0468131046247446b383ec846307f469841319a8e150409888908423084403085130e0254944b54217842e4b9c41e86fd0df61d84340883e842f1d1c3a486fe84230154536808b00c20c5c7378531041603cc8f9917f0976144c380946b24120be408382f70ad200c48e98bf31be2363c1c2875e8417018425d85130e024a244b59209082a222204dc07f01ae082c04d878d08d219b421c90bc8137082c04d807f01ae01840048e6f08ee084460e8c2b185a144c1308a79256e1a4c10b84b3251e4c9c2d286c104620c34a6e4217985a269c60e42118a620844259821701d608c6234878b2a1e535c86a82ce842f0844259928f0b3a4c9c53686b7042d086e43e88ec842f11a43c582158f9a213a108c077042a08448e88f010435085662f821b110e1f6c1fc82ca84233264a9289a6841701fc1ed80d683eb4fec02c800f002e14a42548aeb03760f44907876e83974b64636409b9ace01fe9da809b1482026c03f80d700c239bc0e58c2b18be53f404687df102e1f6473085310a2607d40758c3d00e2324462f845d193220240f4823083eb01c46488ab529c60c2c10a8211195e4fda0e5c09b00fe035c030800908ee39bc03881cb03ea315c6118c3518fe1454981849d08ba00c20fac1cb00e211dc1058657035a085c28981f51872309c649849d281107d6289820b0a6203ac23b81f5185a098660c849d043b0c3ca9741f58a2606b432b8477008e474498187d90fbe398440b81f5093a2aec11881db043908c6052823f05fe111c1a1421d81fe087417782ed06820f6400c82711092393a10ec3070612404c49694b883eb47443ef8e870fb221f498181ad010a195c0388477187e29f42e78bed02da434c2eb87770ad61b4c372888f0c5e07d431542178396082c32b853101d601c422e8c270cc626b417d918b18d1082e0388477183a30c45438a85005602140d7808d0a2a1f643ef887d1d0e11743b18c612812173c6f98bed0bae21e430286d30dca1ddc020856b111e18ac44e8596839701c40e5823118fd072e289830b27ba006444a801304ce007438583d9195e401c0e581ad0cae01c41188c2719262a9c63491d10b9e0bec8e987e1256a208c24490130aa9072e1858c1d18ae00ac0d794e3042e072a08ec4b3246a309a04dc06100fe035c0048e6f013604720dcc3c3257d0476038820b1e9206e424384770a62142c10e84b304c22ad462f8c4f187a245c64c93f1101204742bb859d1e3d0986285876314f609841518c51185e2d9c34242a38a161d8c1308a7b0112144c36f8b670ee61f9c44388b30c0e4cbc452880310363a6c3729433187d098653d8c31018e318476c86df114a367210ec21d18be313c64c83b5110a4e3a10ec76314f618dc10d420b837214c40ec820b01d608844c3842118c231440ee8c3e841706e438583c300e208741058c5f04c2313a105c3c3041622cc038830b03961d8c259830b0a26098462889ab18950986259853104c20fbc5f98c2684c3538c947843d0b4a088a0e5cc1d005631840e5808c843b082c443821b18be4e3c64c421b8ec6144c29b420b8fb620140468c1b185a1eec60e41b9826a320c62f819f189d04d632082b718ad04be01c91628137026c0308e6f00e2142c538801922c650ac55393f0813701fc06b8061001214c40978cb503b204d407589910a66026a09ac52d06161c2c9ee8caf1cae006405f821d04360f7c38f846f127504be65a81d9025e06e403b8c2b1832))) (q (q (ReplayFast.packedGroup 6 0x26e01d809b019233ec3808e7d1cc2221497d8cf915b63ea2064c701276a00ec2988e7d13e21f9c73087db110a023c17c8e2b13fa1fca04dd3d1013633e44f8865726ca331a04dc5290a2a027418b870101363e74758806108760bfc9a88fb5095a3984259927081370c5c80a910880ff01fc737809b098245dc3519393001e004c89584af11ae408a04dc09b0002002428980c91aa23294588870101ae249411240d79622353c116865112a6343a064c0010136144c00483170a6229b42958015019233e467d85cf0ca2020c442887d256e1a9466a80d709664cac6b380f281af0afc3808e8b09961b0451740c994da14ac00a80550136000400480d70192221c3ed820b0186023a06bc5130e0251ac29c88870fb6082c061c2f71bf24744903898f020d026e0008009062e45fc08e407f813601fc73780010012035c06189350966000400490051a82354417c8701011e1f6c44392f912fa347a061ce6f0185035e0618935200a27e46a040c394da14ac48f409ba7a201fe03f8e6f0926030c259800100120c5c298851301362b6c6528cf919f61c040649327251e19442e785a50b3a221435786b71d5a21f43ca89ab2656213c489847101e5026e061800100120c5c06b808f011a536c17c83a30d4a026c6a040d78fb6221c064c0010012020c0648d4f0ca23542064c0010c9e12cc298932701923914020810e819312cc993864f0002002438080410b59030e8fe80010012144c0618adb194a33e467d8701251201544438889103e3bf41058651000233ac0048317202a335415f82430a7a14241fa835e81870c5ca3594db05f21a946a08bd9013701540ff407f9cde144c294807f096612a404d8a0d0d464e4c2f391fa813700040048701013645fc6a793652606347a04dd17f194901fe0008009062e14c4380917f0996268203ec66f03923acc2bf816505be00cc08d825d22ca007421b8228805f15fc01740438896250201ed29103ba2812017c5e3037a03fc0198f59207a1f048b28eaf073d00069da803d16ca0004038802f007a010c625802f00022a9c737822c80870004017851300e2309c0218c39007a324490387d91cc2200c74d8d670055010e01e8b65007a00bc03880011922144c6138043189601f43809303282e00aa03ec00100e200bc0218c4b007a0fe406b4043800214c40178071184e00f46488aa71cde481c3ee87db10ce221c1478caf256e359c349869b0056257c24686bd17e6020c25983bd0d9e324c5318e4e807b00f4520803d00fe1c040178071000231fc6488513184e06bc9819409005619447538c92807b01fc18b8531007a2534017800100e201fc380803d18fe0c5c2988c2701da0be44d8403d80e200bc0008c7f1922312c03f8701154e144c737803d0a164644015895f265e223440c90ab29da324a01ec071005e000463f8c911896069c2ea807f0e022a9c2898e6f184e4d1448789f926061f7c64984b300563a1c53190810ad2429430486930ee61b1c36890b905523c8a017c02f21e600bc01e80430a6201fc18b861f0a5629b4186802e8087010c01e802f039a01fc18b850b1cde3c6c00982f105da10ec18a90e707360eb41bf90748087030c01e402f807a2d9400080c90136326455a80430e020c5c01e8531190601f462f880925f20ec44458c3d1066063c17f8fa1005e31b204dc043007a04c403e809a8263010c064800102621d8c0418887114e00f4295850b106e44c42e6819b16b104c614a803c8193010c03e917f0191047603091628193168401e85290ba200f4298831701e2142c294876706dd026e298831701e2466a03ed5350079010e01e8b6500fd00f69da807d000200f40218c1d01360c5c29887010a2630ac997888510fa195c0798c2d0b9e0ec4a1c8c1880fb000401e8043183a026c380851318564cbc4428e61093601f4259811d27f6063460c407d81361c042898b9b0d264adc03e404380fa026c3808513007a0004021813110122594a048e112606072c7714043813600f418b807d008612cc91a80c880871c042898001251251ac5cd9209110e0bdc08386930ad21f6c981808d008631b203ec09b0e02144c18b8531007a03cc000807d18563074611932f035a195c4458885111a20cc73088191efa076c72d8c19032a0c040c58e7d185a3e8460d80390a52307c0858eb107b2044e9a8940280fb026c3808513062e14c401e80f3000239bc03e84b303e6193c404813120c61adc2d0849b13aa272405085c9022626fc8c388dd11ea3adc2c985990a9e1c1c1be879b13ae1ce43d08f5d0f6d07ce380851312ca53f4a04413199324c0c630407d8e02144ca3589f9020e4c0c6414041899601f4947403d808225fc01e40c9a7f6018600c805905e244e417640419ace0102021c19b1cbd010604d8701062e0004298803d008230ac03080ed18320c049b28c2d25f63ae444280431835018600084b3093639bc08e928f264e169433d806080fb1694030ca6d0d7651ba020c09b0e02144c18b80010a6201840768041190630d49b2803125f61944442841d0087398403e40418e0208ac00082f9011e1f643ed8e61110e4d940b2804125f630f4021807d871e4dea021c0c9076a313a020c2f9011e1f6473080470e02000455c8c3f060239f49bd89410086010412a898480c300f42598e6f14da) (ReplayFast.packedGroup 6 0x145402181cd260637fa021c5152606292a01ec0150226010c01e83011452028c06182250002044c00a8043007a0c0451480a30186010411581fe818701c428a80011c963404786932f004a367c44581bf106625c2051c0012312028c5b280012312028c02082b28147010c00a8041022601c428a8e6f148e2b84997810f111608b441980d6807b044c01e8477002a01041158515010e39bc0008531014622fc29d8887111622144658e6110fa047402784cd095e04bc012850b031a07a418781b3014a030c17f86f51e360bbc41e935b27e247bc312859d144d06360008113008200540518515045614c445f853b110a04bc012811d099a013c7128f0d1b0e06fc395412f99ce0c3c674411d80e2292c1878e1e814701c4000918919c6169c01281bf0565010e00a8041022614540008269004a010c1808a290146013c8c484cd1c0e195c786932f1af6222c44681bf10662064018844b035a0cc488782408147005408980711bfe3c345208d7480870054020811300e214540008de71bc64cbc8c48885061e37a201ec0150082044c04d800104ee047401e8301008646245148e450cae0a82021c001004a01c428a809b1c7a4cbc0c6888b037e20cc7d0812e807b0a5410e40158082044c000820b014600f411481cd09662d8c00a804f04690056038809d0a62387c2978bbf0caa005427c8e38807b082c04e8041022608ac298808b01de01c40008243060200f4514804304aa46246bd83770061090e03880010bf2378a051c20b0082044c038809b048607340518e130caa1bda121c11300e2026c0008df51bc24624151420b822601c428a800104ae0c0451482b70486009493d8b630062112c17a8fdb03ba082c2de42438226095c514804100e208ac04e8531000203bc12185f91a01090e03880012312090a15bc041274609a600089c1231209a212bc04102264e8c115809d000214c439d918919d21954336895a823b000408e918904ad0a8e5148dfa85430c0428a809b0a7628a44458e4510663c347d08552843b145404d8e17043a386214ac0710136385c6708e131e1a142c9dc8d7e84ef01040898071013633546fa8df91bc2142c7868a291ae64ee46fd4269822633445148cdc8147010408985150136384471c940929b606740514257813633845148cfa8083010420f800084ab37b41bb8d74848739bc0c98d0083674eec0d94235895e1cf2114d2592956221ca5184f8825711cc095420b8002142c02784cf095e39bc499857327e1044e089820b00560896000850b009e133425782119cde4fc4486859d29961b045c1420b822600ac000818b03ff027429889ba83e7044c01541cda1be0bdc30187e10fb220cc730830126f608d419741cb800203042cf41b38df225a4318418b83160004a88802a831f0ad45c1418d81363c340388d9283174004000413182a60002097c09b00e2389a08ec09b1379044e0b78000821f3c340388cb881af338c67683011f41032600087010d55030e730925d05fe3c6c177819b07ba3b646c2409b885e0002020c001009e0b8c8b580008013198c4d6400180e2026c0208001190e44cc04d80410002321c004845b18d1002604d80410002321c613800905ee23a4a35409b81864e8c04d40c3813640140008009013601c40208cf5018609a46fa40c38e0201c415f90df27821f843ed8d4b1066221c3fa933b1c7e111c97c802b0f1242e204dc0c3013641c474c85310002002418b83b9059d030e00080090136010473780c322661c040388e3d1bea38fc32892fb13e2222c6a5883300e22d948c88e27123a00aa061d1330e0201c471e8df5057e030c2968d4b13e24ccc4af82f51ace389a061c07117e2096204dd08b00020024038804119ea38f42898701018637d4064809b1c7e1944a0488e7034a389c96c8d92819301c40618df5062e2d3204dc04100020024737807119ea38f40618df50d4a01c42898e3d0e024c0c0158bf11f3a3ac4657843b013612cc0b186a520961b1c36885a305b61c8a04dc20d0a5a1c04289853901362224a7780b8818701c42898701260600ac15f91491c224f0417f86511a9638fc3ab946280d717a427b40419cde01ac02080c3200a4f440008c37191a00040048a2906f23162061c0c30722010403580c301ae00040048c3719163234180870114523ae462c8c49036644c2061c04100d6030c06482a10002002461b8c2519163234180870125f63ae48d08c4905f24b6463e40c98a52000400483171f3a3ac4030843b0225030e737806b0082124c0008009186e30946458c670e020c0486f86030fb219447308c8d025e49ca020ce6f018601ac73780c9097e4c9c95e85310002002418b80410b01032615b800100121c042898c2518ce437c17b87e10fb6299c465888709664c9c0648c8b27a2323497c804118b1032600080090e02144c99792fb18b2236c64640418cf6010203fd4110c1901ae03f80c9000201ac00440d78002002418b811c819301fc73780c38a5620dc536850b09964a3c2b093f081371864944946b110e0be43ed808d0136250c061409b84ee38aa03fc001001201fc73784930076026c06480d719f61c0473e8e61110a4bec35a40d7a76a0c5c04e8061099612bc116803b0e0239f418089f10fce45243ed80d70d0e37e206bc6510719032618b809d0239)) (q (ReplayFast.packedGroup 6 0x5bc0a044cf8362251a260c3412186180225fc1a51172481a095c0e70cfa04aa25ecdcb13a236da25dcee1019512d6354858b0eb5029e7308803014e151c0c044a985da448c42d449fa27e0f3224ec1db27a61012249c40506f1124622582f5065110d693b84350b29122601d82bf220d121e1f0822b03ba28545c58a30847707a413b419f889607740cf823b26f511fe26986a30921104e3498e2880030004209447d80021ef21d4c001075108de000823688f70004589446f8002496a232c001155111760008aaa88b30004557444580022d1a21bc001182103ee00080fa88670004572442d80022b8a212c00115cd10860008c12883b0004601441580023002200c00116390fd60008b7487df00045d043df80022de21edc00118510f460008cca879f000465d43c7800230521dfc00116f50ee60008b1e876b000470a43b3800238821d8c00117850eb60008bc0874700045e243918002340a1c6c001181d0e160008e4c86fb000468243798002376a1b7c001192d0d7e0008c888663000471d432f80023902187c0011c850c360008dcc85c300046a642df80022fd216dc0011c450b3e0008dba858f00046ec42b780023652151c0011a250a860008d76852b00045a242778002368a134c0011b41095e0008c4c84ab00046cd42438002360a11cc0011c9108d60008c8e845300046fe4225800233f210ec0011c8d085e0008e1a84230004602420b800232520ffc00118b907de0008c7683e7000455641cd800237da0e5c0011c0906fe0008de483670004635418f800236ba0c6c0011c05062e0008cd8826300045d1412f800233da08ec00119c9044e0008ae8821f000469140d78002356a064c0011a5d030e0008d588137000458d408380022c62038c0011aa501060008c3a80570004654401f800234ea003c00102de36ea000c083003e01c40988041000e1c0401592f9110e1f6c8e89495011e2fcc28986551c2200048ba8e6f212a14d41168d788057020c00f8701000204c402085131cde001c981802b0a56462484a8e071c22193c22c8031031e1ca2015c083003e144c3808007260601c400084e10262010402490951bfe0bdc86f8e110fc220cc4d88caf1f8e01cc03a823913c1007e06b804100021384064928f0b1a001c041809b00562fcc32a813122ea05bc289801f1b0a030ca0440d78002010406484e1251e169499386bb009212bc73780d7228e113c17283131205035e00080410192138494785a50b3a4c9c35d86b7009212bc73786a11dc22e7c3bd83dd0ee21e7c1788013069103260038083013600ac5f9865500e200042708131008245d402485131cde38745df8d81260605a48b588cd0bda030c16885db04e616340fb85c680570004020802b09c24a3c2d2859d264e1adc2958049095e39bc087402b80e2000402091751c3e0004020917500e2057c5df84e1009239bc8b588cd05a2006e461891327f1001e00084e1008205bc0038e6f003600ac595812e813700042708131008245d40b7809b1b6e2ed45db8e1700e2384c94791890b1a38642e7808300e206ac32b80850a26000402e930323a2474c5f687d90fbe12f443e821b1d0e21ec315847d08f627dc3cb872f111d030e23b808523a2086c3ec40418002032402780830116030c11585310082044a064c083276a030c02080710a26001c6aa8d390e024c0a061c0c3276a020c28980070002062c0b780d71a4a1c04328896481874ed400080830a26001c061807101921c049818d5d23123552064c071000e00040208d39231234fa061c007000207cc027816f058e349a041c083044a000404180c301924674000816f005601c4380850b0a26001c6aa895f265e221c5b28d43035a290448a8d10819300040418cef004a001c0e5919881874e8c041c00109c239bc06483170106013c25780c30a564c9c94786b70b3a1694087c8cd0fee39bc489811d1e31030e298800102de044a041c5310002032418b816f0e02026c09884e1000e39bc523802b12be020c0388887111633d465380c315ba2b7c4538833009205048b5816919ae0ad416892e319da1c7465c828f03423e0c1a583cb1a01032600084e11cde032402784af021e04be2959327251e1adc2ce85a50fee047478c8443086a213a08ece6f088a10dc427410f8002001ca888ca08193000408780c8822703bc6c6410fa2ea1cea06bc007000205bc68d40c9800e281a061ca6d15c1010e369913e807b0bc484b8022800f000484a8006802b1ccc10b4007802a044c038822b013a14c40008701008200f4021808b01de030c0038477093a17e470f40078186010c01e8041002a1c0408985150136386424e8007026d030e04e8041022608ac2988043011603bc9da80150e0200042fc8a4a808700f400a87010082044c038804308ee032424e8e1f19d22f4406140c9802a1c0402093b514962f2c67380c38a160004266821081471104a534043807a00543808041276a044c03885150136000448c8e190192338424e8007001645b44b78d7e807b00543808041276a044c038822b0a2a02747378531000200f404580ef231238745df91d102be1f6473088031d363604013845501a100f600a8701008201c4000918919c6142c000935b056500560208113045602740008531007a022c07785f9007a0054020811300e2) (ReplayFast.packedGroup 6 0xd40ff81e901fa03ec04f81a90d16453c10580450cda15fc9e98b2f037a08d43088d6502b2048c017878506e103f6073836f006a07fc045809d01d606240fb853704ae08842b3819d1db207543ec91d10415027e073803503fe022c04e80eb0442159c9da81d8806b039c0c481f708ba11641b7809f06be321412b80cf01f64a943ec91ed006a06ccaa1820a819f160c0b2824d038e007407e8123278e0d9433e409f81ce117422c836f013e50348668257239e082a04fc0e706de03ec04f8257019e28ea04fc0e701f606240fb836f04a602740d883410416027c125434188ee039c1b78521035e02343ec8e611662029417f86e70dea0bbc175d0b51421094e0b281db03e21cfc12b41898312039c045809d062e03b41b7807d0416094c3ec8e610e0a4dec1c7825684a7437c0d983410119062607381ff01ce0dbcaa987e70fb607a40c48235008a094c97f825684a70c5c290809d011a3f040cd855301f5062622e845925fe474486f8257041600bc0d940e78312039caa88c92849f06ac31b88ba81cf0624073868b05d6554464840e781ce0624aa88c5a81cf062426380e718d2093ca4f8c74849f062426384fd02ca19e418090df0fb2417c4688e610aee3f8427991210b5e24c462540e7954e2a9404e80331d623e74136843b01ce31d42b1831523720abc63f824f0d32312a073ceb109fa059433c80e704a60c1c4cd84cf12b90bae97f8f050cd613ec0928c4a83130624a4f867902ca13f404e84db20be3b1c2bb82eb27e10626045809d0ab2062425d87e70fb6027403b84b309fa4234279808d23464d6ca7e88c48977499427e84bb276a16fa25dd26503121f9c3ed949f18e6136c1158d6712fa19049a28c8a831349940228edd03123234639914b293e31620c4cedd031231ec25d949f18c112ee76e818918f62aec7378045093614842988e731e0a0bfc64c82ef0196025c0d583d90d26165c85241899cde0624022914b1dba315454480450a423dbc739850903b60bfc32d82ef012e12ec1ec90130aee417a0c4cedd008a19e426d949f104e13cc7b7818903b64124622412b836204aa356c521010e023c5d987d910de4e6437993188d571e4c49446a989e6209a333d2070fba3bf43ec8e610a364a6c8a986671ced1a6606787548d17474410987d88d0b381caa98de68d073ac46d5467d812e0e7a33ac1070eb1084e43e8e610a42084a2a4d1a909e61522338c30d2aa60c3a32ed241018d10763a4874b094e1072281d04f0769084e32985cf03d2084c5ee8ef086f7359c07d42fd8a06196c5cf90230e4a28341bd82fd0a5d196e388871b07ba258232bc86f0cbe387425b921d1126188452c465594ca0ca2328c0e7243d0a0e43188a50506123a324d14d1db9190607d8dc1270231f231fc0ff06161c2c9ee94e3195e240c0c380130f810fe61fc80fa8c6f173466f8a928c6345d42bc8234844715e447d413fa2ea095c2d9870b29c60f0c0ed82cb1dda40ea096c379025a08e2099ca6d0a561c2c9ee94e30272004c21e8223071204cc09f9195251e3dfc35f86da8c4f099c7f2462585f24b7a311c2f70319187e0e68331057e00fc031461d857e1e6230dc2670bd9104622584108c2b1ab414b460d86521b9c199460b88961de2301c2bf05ee4cec37383288b03147c0f4858127550b1628f81a7058917f62c181650cca4eca2fac59d078117ce043851f1f560db22f0c7d90b7917767cf811e8ba345940ac8b2e8b7f322c62c8c8d0ca616fa2e2c1a9247116fe0d580450b9e0aac8a545bda3a20fb22d9c1ab0c9116b633b813a8b4f38746c087051c3d167e33b94f501d205a47f0459981d24b322c5c02701160dac16e889707021a4c08c858b1241165e2b4901320bd16566ff84b718d9164e045823b046e453a27ac09d0a3613d22c5c19b0ad242922c4c5af12e64ca222bc45704bd161e73781c708ce0554a1e825f041e0b4a2bec36f04ae07c479b4551896e146c7f38e2924f21fa434982b510e61544365436d88ee4102088c16903760db408845498cd613ec2be80e90a9116063298f388afb137433845739a0e452c66645518d5e31c2249d38119850016002828a847708ec24944f78bc613da08ac63f09ed044607f81bb242204541e9811126fa1c5c1398f6d088215422b3cbe70acd07460e8802d15a5159e30a8c6f18a1159609087c126e1157e2f492dc8993027429b44af9cde13240279053095e22ec2b084e28aa70f4c977856527c915467f985ec8a9f14840f488f72aa5151e0ee8f8317be4dea088c0ff03760f4c08a8ab7073a0e5c088453d834206ac1e7423b83ba08ea29dc52500d509665af82cf1cde29040b88dbf0a4a096229cc2cf0602041c5d9453787a606ec08a82f1002603fc90292ef07ae06ec1e985eb061204449be82f1073a2c82299cb9f274914c6649915318a1145e85787088a2b03ec1bb82a08a27200c3134399a40a03ea1a0c1af01f64b6404a410d839200cc7ce8eb104da44ec21d91b91ebe0c541a0836707320e6c157900d021a1db209ec52b027904161ce810487070e2c1c145118376157a254ce6f0951142628f8a08857b0bd415e43638f560d8a273c69b21f10e9635083a4828717940a143c18bd64b021c1c38307810f2676383c8848f39bc12344e3918e032a1abc3571049136628f82c48283))))) (q (q (q (ReplayFast.packedGroup 6 0x2c5c87980c70986365a118cd8909fa25746b98f650fb23984a4f85088103005401a802f0a4202040478bb30fb20bfc7308fe703b63c141188e191c2e07a46db90492aa213cc709939709661ab2040c02f0a42020404687d91cc23ed417f92ef04624244a6d4231806a0616177809707b2136ca7a86772aa242f419d8fc6810302040cd803502b30274095c553162e14da040c081011640547378035005e3c140958185006205647154185835e0bec6fc415989863702040d3a7006900560908035005e027418b904f0fce1f6c00a808124ca03fc047808d21be0be40cd8553038637aa040d04f0fce1f6c04e9265010219ac2bf86ab1b120be4048819b201a3fe2040c317011a437c04082b11ae50056017803502b2061482787e70fb6023c046819b062e027402380150462154caa8850e846303fc18b81c3806606f6758826d214e06d601182af06290616017904f0fce1f6c04782f921be05640908035030a2cec6b880151f3a362c14988ba830b00bc01a812102b2413c3f387db21be0c5c04e8047002a0ac4aa88d74802b413c3f387db21be023c23b87e910e61fb446588650602148404384b7243a163c246848b046200520acc02f209e1f9c3ed8121013a056401890df062e06141588d7a830b02340cd83170aa5056617c808e824300bc0ac81b5006204848278e63285904860ac81b50062068c0c28175006a00bc290809d179e2f349328e19011a48e43ec81dd1cc236fc7da867921222564090865f0cce169a0dac02f006a05640c281b525021f9c40287db239e17640f88175037a070c7ce90c305263d420e1c02f25021f9c3ed803502b206140f885d9100a06d48e781bd02ea022c04e9005202a02444ac819d085106f60db81a3285a4f8c0c091c91bcd06de9328e2a836b4a043f387db10ca473c0ba9291011e023427c819b034601bc08384fd036a25746f841b58cf2062627e86dd0d26123c2468569096640342a1418582b205d401a802f0116061494087e70fb621940c49291011a068c27e86dd0d26123425984b72952370ca748cb4831300bc0c292810fce20143ed91cf0bb207c401a926502b205d49da80811c5606049f183c31f3a37e20c2c035293e00bc01a815924ca06143ec8e6117c214847f38031034605d4045809d11ca11dc0c48db305f632fc6eb94e903b237742ea87e513fd06260178159030a1f647308bfe830b255c01841618d26404c9b3952082b32cfc01a4121a09e4a0471240fd8cd6075476684db0a89039e04e808b01d253d401a4063839e1e4c6b68826806b4ed40738063006a00bc045809d01fa09a415085cf0986031c0b28121056e442c12180770966359c83f815580020a7a090c2690986394406340fd80c600bc8e780e7031a4a043f387db27c64bfc07d8d67058d039e0318035005e148404580e708b603f494081f1239e1f9c91c832f10ca00040ce81fd058e1a4c9b3945281fb022c073802f006a018c1368521013a09a414a844509863ac47ce80c705fe10ec0b28fb50fce1f6c046819b000250f40aa82d32275039e0318035005e14842bf8eb11f3a0bfc21d835507863ed43f387db100a039c222808d0336130487a91b9054e404a073c03303e217641b9818101ea066c0d1812106d603ea031c0fd0fce1f6c073838500c6072c01a8277013a09b40ac82db285a098407d41598afe0f1c2108eb1060e0c2480989490336023207ec06303962ffc01740e780c6072c01a8277005e148490387d91cc242447da4063806a09dc0178521013a018c07d81a305f602443ec8e611fce08ec0738e5108dd039e01a82750a4200bc13b806301f6068c17d80910fb239847f380e7070a11f47da82ff08ee549c3f286f5149a0bba031c02f04ea00d413b852100c60e140738fe70fce1f6c866929106f1039e0ed8e850475018e017803504ee148490381a50fb248e473081db0476413c0b281c7030a0b6a01ac03508420f1c031807da81a03ea031c03500c60e140178521013a06bc91c808d03b61f647308fb5209e0bfc16d807d1d62072a03ec3c7084240d403e809f81fe0bb425a827305f901f60d7808d0fc240d417d882301fe0f1c210830f197e01dc11c84b305de0bb404b83d904ce404c2aa892d0d2653da031c035005e148404e85e300c615fc9e985d103b600cc7f381cb0fce48143ed8f6501f500d60178521013a00d403180ff0afe12742e8899f00661f9c3ed81c301f648e47b281a9031d018e04e866f036e178c9e9807d1eb2092485e4035813a00d41c6843701fe018c0b281b1013e03ec88880e7031a00cc923903706ce15dc13693011d6224dc795826b02c20cd412d40e782ca00bc29082fb1766238418081db030a0eca04fc437071a08b2031c035086e0e34017803b0a42027416393ab03d21f9c3f487db1dfa171407d83d7011e027c0c685110e0632042f58585028a1c94031826f125d027e04e82f70a6e0eca01ac02f011602742e784c3006a03ec0d7808d0fb21f8c73090e305fe027c07580fd14b6039a07ec47708f20c348fe88fa81cf148404388830fca1bd44eb409f813a022c01784c30a4206bc91c81db011a1f64730904f013e06c4290923903b640ca04fc0ed0d1a0b3a01ac02f0986148401a85390116027407681b4806b132433d8469295a5052017c0e708ba11641b78521013a) (q (ReplayFast.packedGroup 6 0x39bc0ac813105da00640099163013e08a465f81cc82b3148401d8035021a06ac8a781db013a005c00a80cf021247443ec8e611f6a0bfc09b85e92a2a03ec5f2808b01d639bca1582fb02b2422c16f809708aa404c3318981046626b20acccbf05da0f7400c827322c608441d28724806b04240678521002e005404e8ea7006a3ed417f813785da00648b1908b04aa32fc15b4035819e042400b80151d4e11140b286650be2022c3f387db011a00d400082b70b0e0a849b28f2904a9043608480c707ea0f7c0678521002e005404e853701f606bc04687d90fb639840868fb509660bfc24a82ed061a006425b916311f5042601d8521002e005490381a50fb21f6c8a78e61100607747da93e905fe04241ef82ed021a00642599163092a23ec333830c8213148490387d91cc23ed417f81a502ea005c00a82ed05de007400c801304e60f0c8b18453097e1bcc37386f5141e297c0e38e56819f033c01d8521002e00541d683b10212090c90381a50fb21f6c8a78e6103ba0b3c08684b3092a140c9b283bc8213005c045809d01da033c01d8521002a3a9c16791d103561f643ee914f1cc23bf40ed866322de085c8458503077a4a6c449877c819f148400b8015013a0c5c180904f22162ecc3f382f90fb603ec90391d1020e3a9c15882a080f303ec0ed85c4806b39bc045808d019e000200bc0172a22107c00bc01702de022c04e803501de17e46c6803900f208a410b8cf321bd01e60b7808b013a00d4077801700f2363401c931d05ca146c0848e6f07460b3c1d98ff322a604dc121845505b5042632487590cea06ac311407982de022c04e803501de3ddc2fc816909c23634837803922b6042427a8592806b05a4013801709ba13f43e58451006a15fc0498e2d0232177201ac035002e11440ac807902de05842b481710fba219c2478693019505c62de90df1bfd05860b4905e82b31f2c03c816f1b72387c97f868b1b023ddc70e407989fa4d6c3e5849b09fa13740b48027002e05bc045809d023201e40408f9f0b3d02067a580e680f3005c26e849b00f205a401380ff01ce066c32440798f96011428d849b09fa13740b48027002e05bc04e8e6f00f2454c0408bd11b0e3ddc07f81111c4a06ac8e8914f0fb2076c7308e6505fe196c08c811f0aee161439282730b5904661d3911881cf04641d388ee8103454c022851b03d204dc8a7819b03522c340378d85179608b203cc7cb002e05bc6df8da700f236f40498b0d093a13e40cd8a3c80f300d40b780171b4e1f2c6df80450a3611dc045809d239e031c08884f9011e1f64730886f1662167c73286f32089005e014809d02d2005c26e80e6802f05a40b7808b013a03bc014809d037a09b400b913b00f101b615a806d0c36208201ac08124ca020433b808109ba51dc04084fd2702137401a8bef104e34d47228dd11c3238fc27981ab22a63b746cc87e7240a1f6ca0d803081c7137433594768103022c04e816f01de10bc1da830d0bf20c0419880e31cc900d601a816f010210bc1864081810200d40b78619085e19c4071c7e70fb6038c0ce81ab056e3ddc19740e381164dfc0a081cc8103027401a808b02de03bc28f8007076a07a49f088cf0072066c8a74035a702020401a868b24ca022c04e81211c2d0206040938124ca05a401384dd013a05646d580e30d0505669c092652aa212f2040d381010104862bf85488103554c04087e6812719ac35540818fb6499404e90df01020be43ed90df24ca05a401384dd013a024c6f580e79d62038e0de85630701024e932809d095e0ac40888df522a635ca040c08b01224d240cd819d03520a446f585531ae500d69328db6805f0f0c85a87b512561eb200ac03524ca005401a809d0102024c0718f0501ce06c40908e25005e06bc0958030805f00545e7803501ce19e41158093008e00bc290808d24721f6c0ed810d209212cc3544121806a020407180e70cf2024c07f8f05002a00bc04e812102b2070c0378de70a6a136c7b288e10cae1f620acc1b102b104860738035012606c400a809d024204ac03741218b9e024c07381b108ee00bc2908087035e023491c87d903b6398486987e5090a3ed437a82ea821b00ec3e887e72a71038e0408035013a3a8c0408093013a14dc07140fd8aee17d2071c081012600d47828e6f005e148404580cb030a025c34982ff06123ed43f387db10ca0234247848d01c615a425990132591024e23b803509fa0484017803b0a42021c07e809302c2031c0868031169e06a404692390196257453887d903ce078c3498d7b04ce429417d88210f720ae4160835082c30274751410d811610140b892390fce066c65a88650cd60622049c0fd002a048401a802f0a4201bc6c38093018e10142e24093966e011c04e822b0cf205840498d85021a092a049c08b0a0a024a0b0c4b70cbe360207ec0151cde00d427e8121005e05846c38b3901fa05940e384e3167a1b7a07ec08b013a031c07484c301fa36120b0ce6f006a13f4090802f0a4205845a890f3162e369416587d91cc23ed417f89890dbe0bbc1768097202639620b0c035005e0584a548651045e12cc17f832082c304840178521018e10140b884c324721f9c43290f3033600d473784fd02422d2c06589890dbe025c0b04081802a048401a802f007602046cc8d7f0462) (ReplayFast.packedGroup 6 0xbbc18483390dba1b7c80986930e6e1dec3928577023e46ac1ad82c105720a2c41d83e50ff205344ee4005948201945b280fb002e0014180809d04ee44c44a681c5009a08ec11083790142112c17a8a17086a121a084c1a10ca60da40b64017800a005c078c301209e4dec890825702de101200bc109069a0f0c0028b6501f606542e78619060200b4290809d0fce1fb44538805106604dc0f881a7097203e407b9535044246647ce80f105de2ac40508169085e49dc18a82f5057a0c3400b8a170886276c0a683e714421fe4304856d07d504de0168136821300145b280fb032a173c180802d0be204241628137aa66031a084c619000600ec2be816f07521972002cb650a42027407d8065148244c416d847d048625340cd81c5080a1cd4003804d0cfe20744528653037e08fc9d4877307ce0fc41f98673058a1a4c00240a1831e06540e58065801a0194520800d0142142c084942b14e209cc09b82ef0dbe39bc6da876b072e1c9439b890c826f003404e805d129a00b48cc942b06720034737850b0cc652b49f840cf896e1232032c0cf001a0284a158065021b39bc285845914e209cc36e86df0e6e105a084c50b1e36004c53840cf94820032050cb6500190206677804c80cb33bc1594017861a031c23b890a801b005429080170cc6033c08680a1044a011400683db02d249542c680650fce21c40848179094d01963318015211604bc27081690b9616142b4815f004e044c219809d10ca123c3499147089e0b8c88b845501de41bc040400d802a50ac0898433001a13ac9f8400d802a005c086818b211604bc0508225096e0114331847728561484216842507a218640438137028a05240a3817100ce0ae40c08863091612342b4856b04f2463c032800d0b1a0d1c3a14181802a398496e8be10bd20f3a0b8c015022610cc3e792dd09de4fc209bc4b7002a4a6c9c187cf0abe0f3a050c6632856005408984330a5216848b184cb0032237c05084e70f421614218410d806602748c586a5126d033e00a80cf067a0f3a067c0150f16198c00b83d1013a033c3f38805257e0f0c17782f104e2345c93b87b6819f00545f09503019d042600a811d209e3b7406740a7808a148400a83cf0a7a17540ee8f83014e229206dc2190cc6237a032c4b7007614843e887e710e2019498f8e6525e248740a483030b55033e1ed91890449005e00a87cb2a6a005c75383ce802f00543e59535019e005c80083da802f033ca9a80150f96005c01d85d5021214842168425045618642f881370daa1b4c0b880f901ee036c0f7810d10ca122c2b6891b10861f0c0c087cf1cc221bc739921d05fe1fc4112418180764934919806481b717c400b87cb2a6a175406780150cca04240b880f701f204dc36986d502ca05d4290842d084a08ac0c080db0a26218c245856d10861f0c29092792466427a0c0c5f1002e1f2ca9a85d5019e0054084817101ee03e409b86d30daa025c0ba8521022610cc21684250456083c104839f0742060428987cf10c6122c2b688430f8605348a14181802a044c219839f08da14840c0800082e300540b28097021200ec0ba8521022610cc23b866502e205ec00080db08ce2624104839f030349e41b282b5070505ee78b817f05fe419a0b8c01502ca00ec0ba842d084a1994115808703b607bc0f680db021a201483040db8336036c00041378f9654d400b80cf00761754084852108ee021c48588830fce04dc3df826714e504de00b852108ee242c3f3803b02b24da409b4159878605ec8c2413781ee005c04385d508ee00543e595350a42220c405890b085a1094115818103de04363f387d100761484739924d00ca0c0c9534109802a044c33284b3096e08942d091630032015c79684a8819f00543e59535002e05bc1ed8079096e4d941124079802a047482787e710ca02745d7848d03161a4c55140358d261dcc33940178bfa1f2c00a9535025d005600b80150f96005c00a803500f22d8c1054079802e00545b18079006a148404e83b30602442c5d9818d05f20ac407d4079807600d42908017002a39bc0678b6326ca132c163915104d207d403c916e819f00d404e908b019e087465f832e819f39bc00b80152856027428386590afe0994a9b9137043e1dfc7708516806b005c01a80cf04ae175404a85210212144ca914109819e042401a801704ae03ec0868e57078600540ed81dd03fe199432385010b1a168411a813712ba06ca09bc0450a424f8c25f87d91cc221bc73986f3094d043600b80151f3a0bbc17881b305fe00649f191630fb2490c11a4109802e00d406782570baa0254290810903fe077428987d923a1042600b8035019e095c2ea80950a420054045809d0cca05940e381090fb2144c0ed825d04be119c0764109802e00d406780950119033e01a8017002a3a9c0ff81ab0a420cf407d810903b6033c7ce81b305f6453c51e803922c608d2067c10903b6005c00a80351d4e07fc0d5852107ba033c29485a123a2453c3ec80391cc24fec25880a5089a3f92084c017002a3a9c5f283dd22de033e00b803503fe0054a15845908ba47443ec8e610a4208d40228e7305fe0e9404fce8305d900d62908035021a47443ec8e611f6a0bfc758809d002e005401d80cf021200d408691d10fb239842908fb505fe04dc0d5914f03b6))) (q (ReplayFast.packedGroup 6 0x197c680808719f612dc0678c711fee20e2043c017014501e626d88270d4a42ba026c005167e013411586190a4200340028015010e124c03c8c21008a010c07080a119c10386aa884b709b6029c432870f0915029e26d87d110e24a6c0a280e6810f01342e7800d000a13f4053909309b600540b7955124d211dc30c8521010e39f43f387e9107a21cc0708c2702ca039e0b7904b20be16342ad84a70b122a42070c01502de55449348e7d0fd221cc77e87e710ca08ac30c852109fa038466b811918e2487425b929b0dc61644245864314ad03860b78489028a412c82f855b0b5e00862c48020814f01340068619000a13f4aa880a3212600540b78c25209e136c3f688330cf20c0480a8cd5057e12241948145088e412c241905e8147003400280a19f761344aa8816f0d4653ac23f80658d8e15d4154897305cd01360068005002a01940268079aaa2338a032c00d00ca001404e81990b3d01360068065009a001404e854f00e716342cf4065801a005466180650d26001404e955119921a8ca7a8045198e03a473e87e70b760582032c0050c32003404e86772aa2013a026c619001a001404e864f2aa20134027c4db29ea53ac07486c700ea0b440398ff1027501363298015000a13f49ad800d19860c045628ac30c9e18642f8809d009a013c26d94f50d3603a4032877b02d20f22032c7b713963e9432d404f8c3202741108405196a07644f4404d802a194c04e8005001a4e9c6608cc30c3217c466282f5009a08842028cb503b2279a026c0150ca6001400693a71982330c66282f52aa2193ca438015158a2b0c30c809d0f063b44027804d002654fc18a838708ea1ed2027c619003a3e7c081953f044e2872026c04d05e22ac413980a3062901361ec82e90369010e9d380048073499400240378d263b8424785690781003600284fd0be2032c73786df0e6e025c006878b0ef600dc4ae8a7103b232d400e801304e6554435e80390f9617c40ec801515e61c942bb85648073027430c8405044227b44f586eb0dd227a476889ee806f0014aa884fd0a76025c0c284db0c2e53d200bc7cb00090036a4f8005800a01340214005800a0054006908b025d00360028015006e0894006837d002e07c42e783d10342194c021804508f205d429085f1010e029c01c85690ad615b4289802702d22294303804f09d2220c82d87870fde0564585404f802a05d41be81f1085a109429086d50da62104478877907c2076408d80f502f5010e0028015006e0894022800d06fa005c0ba842d084a1484043811d009e1f9c3f587ef100a22d403283d12116194c34e9315257e04bca1985470b1e0db43cb842b0ada010a032c005002a00dc112816f07b6394409784b700f1013e00a80f1023900de0028015001a0df400b81f102ea173c29085f123fa04bc01b83db0072047403c80f109661f9c3f588a7102e22d402781652102412c6b3867b0ad216340008609295e18ca027c37d085a109408483d0807300e4002801507b600341be801703e205d42e7809d009a0f4411085f30b021b944cb404d800a003452e4039800a003404e80ed14ba03aa01bc005002a005c006837d013a17e45c180370fce201401c816f01dd00e600b8005002a038419b82ef03720f4201bc015170607c49bd82e30239005e00a8005001a0df400b83d10ca607a41e785cf022610cc2908087013a00dc1ed80eb27561604109908b0fd21fbc3ca8813025e21cc1b686f10dca31c411280fd281a274c07d86b7035a4c6c4274037802a0014006837d002e0f440f4852100721fac45a8bb10b1a00dc02784cd095613ac00a8005002e0f44006837d26b603ec0ca8ec1023900de00a8005001a0df42e78521006e021c01c87e7107a005c1e8865303d21fac45a862f0de22ec42c687e910e6229c1e7809d044a011425184b3212a03fc01381690222039c16c85c680730054002800d06fa005c1e881e9079e044c21985212aa604748a580a51ede00e417f8225099a025c17782ed07b2004c8b08eb4806f00540028477025e11e42038224802f001400a804d031600140068eb1006e4b2c7688016806f3ac400a8005013a05bc1ac856307b609b401b812f00f21a9425986cc809b001400a800d009a0c0452e811c809b001400a83cf001a17c452e8015022610cc04e811d02de03b411683db01f6413c15f848905ea1fb40a288330652111c33d90bd0406098a00bc473291100160028b33000a00b478d819b233229045b280fb19de142c5388097003a099c1368273002e013415081b30baa2f8403287e70396194c5b3404d800a00b42858cef23322d9407d8a411e36066c04b8a71003a099c1368273002e148402680a104ae043403285d503ba19fc289857706de2074329823d0dba0514349811f06b60a2a050c5210142019423e823b04ee3f9c32982aa814300ec290809d0baa0774289864b103a0f0c17783390dba1a4c14583e3142e0194110404d800a00b42858cef23322d9407d8a411e36066c04b8a71003a099c1368273002e0194290847d0476013473085131fce095a026c5211026013413b836f0076192c1e183e505de08fc18483391e85013645288130ca608fc1f993a8802f39bc043809d07be0fd41df81ff018e063c032803b06f208ec110850909b23b6416487e707860f1440e800b01ee) (q (ReplayFast.packedGroup 6 0x3fc2f685db00da5034139869301f61b1c248903f08a500ee0028677018500e627f900e802f001410584fd201e30f200ac005002a005c0618e5d19560bdc7fd4017802e0bdc9e18437094a063200bd19d27860e4200ac005041630f429380151cda30aa00ac20b05f22cfc641400da026046a002c063002a005c72e800d0076005400b80051ee6317a006c22b0076005400b800d000a027403a803918f20c0403f8c9903d2554c3f688332aa22cfc4868c8305ea112c2488073056a3e9426d869b2006285203ac0151cba005a01dc099007601d49d587e7100a186400a8017000a027473d8a41226236140cd87bb07860bbc558867724ee220204cc03b00ea4eac3f68833002e00340028301175e021c59f81b7096e554471840758076005400b800d00ea0264180904f0fda20cc0438c1707f9026600b87cb00ea005400b80051c4a037c966407589b6005a01dc015002e001401d8f731cf636f201dc00d175e12cc18b809d000a005c00a84ff1cde3dcc5c0906b0f96032c6e786df0d361a8425b8dd50a6601d201cc0171cf6005600b8039293e005ca7a8063002e00e427e8005002a0394615803b00fe15cc9328cf909b602640928fef19fd026633b801680ff1f2c00b4063802e136c2bf80170cd6010e41384f3235100e600b84fd007219e40318043039e1e4c30984f325a1010e021801700724e0433c800d000a00546158baf000a005432f80cb19fe1a8c25b8cf880c7010c00b8039270219e40068275000a00540318c2b0a4200ec2448baf209e051425987e90f96197c43980e719fd018e01c800d04ea02741254043802e00e433c800d04ea001400a809d19ce136c031824a8073005c3e58017000a005404e80390242333201cc039002a027400b80050242339a01cc039002e001400a809d008604846784043802a01fc0028d070086005a03fc00d0602005c00280152aa61fb44198491010e0ad49da8c2b2aa2451c04c84db0d363f1c72982ad05d901ce50b80a3146100e659f8017802e00540898433000a3ea41c84017801a2d949d1800500fe087403987e7100a005c01c8097000a0b1c21b838d0a1629041d4826914e200648b183850f760f0c177830909964fc480985770b3a171a03fc0052746005c163803919de082c2859133065e290413481dd08261b72039c0052746005c163803919de082c29082cd148209a201cc0052746005c16383b30072082c03995531dba01fa039d3a3000a0ecc01c820b004a005c163850b0fce214478d819b012610dc1c682f508961b7c9f8877308060d6c0b48577090100e600293a30602005c16382bf209e1fb44198b65092203ea00bcb33013a05bc4a6400d80e600342078015000a0e4400b8f9d1d6210ec87391a2802f09b4283811308661e4c46b80170cda00e2052c0ef02de03b2049cb6501f501fe1c29189043901ce9d3800c80733b4c2ef8ed3260201fa00bc69f14d1003600687cb002d00360068017800a063400a93a3031500360028015002e337466d8039198201cc81294e9183e335c9d587e91dfa21cc80284db001a3352039c0150072001466d8043813a048201cc005002a336c04e80930495005e73d906b29ea00149d18e070a3e37e406e80d91b6231b434287e910e6136caa88dff0b2a31c49f992ec801b4a6c90e81451fa50016002800d1cf6001400684ff2aa219dc00b8e5d0072413c3f48efd0f9641ac26d80731cde243484994870d361dec1e481450912380494d8dfa8073005c0218073000a1f2caa88c931dba1f9c432800d20d632340658693091e15a459f8a4120be00c46288145033d005e0398005001a13fc00b8039271a387a01cc01700e6010c002800d09fe00e470c84db29ea234406c84f318f615440ed81dd23aa361a039c521008607a403980a50fd622d42e786530c5e1e5440b87e7114e038400280f1035a2cfc03740f18cee194c11f844707561eca039c0e11cde0014006807301b2010c32984ff05fe03c403781ad01ee2a54aa882ed05de493c36f827307861dac8a593150ee61e0c16287250fce163462283c1114e0a2207bc0430ca6173c115800d000a02742c0900b0f2a1bb42c68a410cee1864110862881e300140e8800c81c3001400681d1000a19dc02181e90602194c30c822b013a03845118fa514a2294c1928a3281c3001433b85cf0086194c29081e926f61fac45a862f0f2a153c2c68619045602740518629143e0c941918a250812284a051c44123260c52043c2bf092101cea7a8004808700340218f730009010e0218005001a41ac039955129ea037c6db8c55019636e434980cf10c6398412c4043808629040064043800a53d418b80050f96010c26d800d09fe17c404e8e6f121a1b7c34d807503a219dc3bd8a71079209c42138fc680eb13fc29180610956167408a4073801a3974002404d85ba10fa022c389072a015c193400d801a001404e808709b616640068015009a005c67480050146340476e87e910e61f9c4328045010e136c290809d085e33ec03a856901c21abc03984a681c31b1c349848e80eb001426d80e10d5e4b3404c807520bd03860068015009a005c67480050146340476e87e910e6011426d8521094e163433b85c0814755440024087800a136c0068015009a005c674816f185a413c3f488730fce219400286790a42) (ReplayFast.packedGroup 6 0x2d9411284b7007e5494094409d84ea0034004808b01e6027415f80b185ee027e657899905ce0edc1dd89a5135210444d9409d801247443ee8efd001a06ac437806d077a085c8a08e7528aa4c62036c00d001201b404580f3013a0b3c8e887d910fa45fc26582db0b9e194c28e932a813b022c07980550a5602e40ed80bb05fe021453684770b7a1f843ec87df1066205c04e82bf1d1e027c04380fb1cde503404a409f90fa45fc2658379251e173c28e90d30b1a1b94319409d80fe063c03f8e6f00aa14ac05c81db14da0254a06950d01f6072c32985a8812b04044b3407f94da01d673780cc80db0034036852b00ea0ba403f8b65148216d441b407f80da0ba47378311023a03cc8bf80550a5602e41e88a6d0272008c019818b00fe01142db407fa81a061c07d81ad05ea262a03ace6f00da0bfc295805514da00247ce82f10026458c03a811d01e60f440c5837d027a02e4329940d03b603ec9858831010d01d602a82f104e6458c737852b148220dc03a8769152501d629580550bde1c4c2b0831f089a4a3a036c52b23e63c640798b6502ad00367a4830b1cde003408993dd0e1600642bc806d04490036006805514da39bc185870b00db458c0368132801b01d4737830b1e92088c8e887dd10ce15e4108900727ba1c2c00e8019002609c400684b300fe15a42c28577214a027c349876b0db501fe1388013003a01fc0b5901313120f6492f815a80ff004c00e929902360e9c205925e801b450424586930ad242bc36d80bf087a20d400640759e9201d41e8853d035a0fe203ac1af07f216ca004c20b21160d7c0318009000a01048c883db06de3a9c12b81a50baa02240b28a6308ba38dc0fb820d0cca08ac23b845903e6119404a80fb05f202443ec87dd10de219c03f84b30916522c349829703661a548bf82350a32206c36a807480ff0014020919107b60dbc7538257034a117471b84590cca08345318165012a03ec2ea8005008246441ed81f705f202443ef8e870fba219c0b2907f0ad201fa04ac1c7195e115a004c0050082018c1b7809503ee07fc22c845d195e03640d9809d001e00641768313015202c4809919907b60bdc4c089930466002206cc00508b2010422e80cd8d4a0a5a04ec00521160d7c105806306de010404a8caf013a08d428c81f7285607fc296847708b2117406686930d363b8435e87670a161b5c1ed80f3010a06ac17b91d1214a26bc4d889b50fb21b8c2fb40cd800a0104031836f012a50ac22c845d019600140fb806306de01041ed80f305ee543495b87408197142c9f840a383560bdc858409d800a45fc0204095a7ba293c3184063800a422c1af84590082117410580631e921c2c18580b70c620f6c09f806d81fa18fc1ee8585013d018e28e85cf08b207cc232845d03ee018c1ed806d01f6503412b809503fe194c96195270a7e291204ac00508ee07dc03183db00da03ec22c845d281a02540428041014606cc9bf82f70fb2027486940a3832e514c4268296813b001436986d500da03ec0e3822b03ee018c1ed845908ba503404a8041195e0a3c80985cf03e6119404889d90fba1f7c0a588671d0e1fe403f80998ad615b43e4406d88ee07dc03183db010a14742e781f308ca06bc17c80910fb21f743ef886f0bae434c4338e870da601b4115807f00eb15ac2b687c90ff223740a5807480ff001422c804108ba122c247860909661a4c3b9829721721b1c3688471060901d62b48165210234544148753096608d42c6840d13c901b623b83db010a06bc0fb82f901221f6486986d30fbe3a1c40b85d70fc220cc0f9846503fe194c4fb844b0b5215ac2b6860d048207948594063800a173c020850b23222d9452081ff01f6095c09a86530896078411f8b6710290136331820d02ca48c201dc005085e347a00bc005085e354200ac015002e00ec0028d3d27860eca01dc005002e45d460580c2802b001400b803b002a10bc0268d4f00c6001406184fd00ea349472e8cab011e1f84419806d05fe215441190951a62351c448844b0e5201fc20181510ee60f0c36c817305e501fe00290951a62030c72e8cab050242942b4816080eb00149c080c280db001484a8d310186018c6a38fa127023492031c005167e030a026c017007600540268efb01820e4404787e1106649840b782c7086e0e3415a8729065a0ccc07d82ff088e006c3c58a0305dd01369e18016807710bc01d804d009201d4275850b22d601b427083e9031a0e4486f87e10fb221f441982f702de0b1c21b838d00920ad416882e500e6006c1c2851d00fe176c05c802700c501fe1c282690bb207840b490d10c65006e17282d102be006a03ad19d00da13841f4818d065e11dc0b782c7086e0e340248391010a3bec17b90df0fc21f64419935b01f605a401391670896172c2e482b500c616142ad84910c1a09a4377946510360e142e6852d114101b627e80cc809b001401d842f0186353c27e8d3509be3dac60b80d9000a32ac061938109be0c5c026929f1a6215a417b8b290d26013a01dc0050076467472e80c2807710bc01d864f27860cbc3318027070a11dc036839080e71e5437683290922111c51680fa80db14740b782c709c210dc1c680491dca45f48b3818d21be1f6443e806304d25194372943280c7437c3f0883305ee0b4415a8049119a)))) (q (q (ReplayFast.packedGroup 6 0x10bc012804901460b7c1b181cd05ee4dfc3f087d91046031c15b802702d200f406fd47501c100f602e80150baa200c01280490079031e0038081033610bc06880a3004a0b7c1b181cd00ba00541e9937f0fbe3a1c3f0882305ee0b7c012816f061a39bc0248caf0b360a3c178830f04ce004c9d487730db61a4c2b78286815700949af80aa814700941478caf014605a414e80810376009c068804700ba00540cd8007009202343f087d91046200c2709167056a031c07382a102620fbc2ea803d253242ec53180de81cf0bdc070855705e103861338fad2531031e012828f195e02040dd802701a2066c003816f00920efc083818f018e175401e82671f5a0d5a051c081033603440038693228212cc05180e705ee06ec0b480e101de011c02e801505420fbc06fc0df039503be259816f0b15039e0b78081033603443499141096603840b481bb014602343ec887d0fc2208c2c580250092459c3609327056a05a401386930b8e172c2c68f9f0c9e047c1ad828d0542524c0e540a38102066c0688007004a017400a869302de4504259808d0fb2200c3f0882300920efc0838363004e06ec0709167031e031c23e82b501450386012852d02d232f4a1585c70b961d4431d86390c6a0d2c77093f9116241e2068c081016200942198113051e07540dd83cf09c20d2c02e801502de02c41e8837d0ca614742ea8169085e04bc212842d0102066c2e3858d0c5a21f41e58282815b1e4c534860108c1027616f84a5004902068ac80f5003a3bd40128049004e1e9499c8007016205bc02e80ad002a05a4091835b01020f4408983cf0a7a12940c580d101f60bd4225809d128a3f8a068c3652851020601280ad02d2048c02e801522b2007477a8049004e1e9499c80d101020d9407085d5004a0124013816f01ce0b2a070c44528510206056802500ba0054068816902460d6c8ac80f5003a3bd402480270f4a4ce400380fb05f202443ec880301c2112c0a883c301de111404040ef80ba02b400a80fb000e00940689159003a009c02485d505f20244073c7d9100600f2070c0250092009c3d2816f077e031c7f1809d8786020604082f2800f00948ba80070162047407080fb074612940df809d0fb2200c07382db01de1f8441184f902d2009402480270046099c8ba9183037d03be07a80ff21de090a073c0b1004a45d408e800701c203ec1d184a5037e02743ec8803004e06a4737816f00ba1fd413d8015048607640b48a630baa046c07a817f03b6039604093f881c300948ba828f074639bc1a5805d004a45d421783b5195e0e8c737828f02ce075400a819b048e090c058811d0762001c1d682db01bf194c0b484e10796291206ec5ed02d245ac8c0929881a305bc2d9847b1eea03ea058d19d004902a61e8865306f90206024831306220d2203dc05d0029012e17a82f9031500960028025276a030a012c0b1000a0204054816f004a01ec07d801f00560be408793490fc220cc052844b0772026c19482ff09c23b940138019009645cc06840b18152009405288bc81030014054816f004a01ec07d801f00560be42f880a50e81009600280a9003e05bc087807b01f6009478d819b085e0b8452082a303a6030c04080c905ea13840b4850b07721004041809b05664fc406b82210aee07841e58a1a814740e401e407b800a02a40b7810f016201ec06181d70a0e1e4c1bb91370056029415180d7044206740f081d5130d01ee00292b70d2610bc17080a902de043c00f8b6502d20ac401580a50192028c259807a816302a495b80050772026c2bb8ee10f02235c1ea827105de49dc20c8117083502a6217800519de00ac170807709660b8c7608b83162902760d4927e80eb45d42f8822b006901b62bc8254806b00348458e6f061a00d41da8f4927ba15e40978019066247448b187df02660c3c74395130c7d00d6004800d00da422c0e6830d062e0afc01a80f3016204ba01ac00d2116002403681cd057e0c3418b8e6f00ea142c5b28a412262037407d85ff056e0bd42ea8035105a021c17f86df05de36d406a9379145500d640f8851013a0bb4177826707860a1c01a83fe813b207c4028caf005a46642858313015202bc809803d04ce09cc14382850d260d6c33992990f223f2a03ad08b05bd01b603a845b05bd0036006806d0012027406f8e6f0a162d94520802d075246644a8813104520a8425b85d50ae2033c431886d10de1f5c4f1929b0b1a038206fc0df082a0844066822881bf037c0c584330226033206fc4b7010a011c0d591d127b645043ec87dd0d263bf473b929b056a051ca5280b990de15b42b584b708ee0fbc97385192632278c40d93990d62174c48d409d877e39bc066818e801b01b40068009013a23ec16784b7057e426c1e88b6501f60bd406f409d80da0034004809d0fb220ac3e7881d10c6474405c8e79044a2d9428580fb05ea021c313861c81730ef424c811c813b01b4006800910de027405c8e6f07460ef408e821716ca290428589e30752090c2c685d50ae2033c43687d7253603860a293f103f215dc87b864f0ab902e615f8477017203cc28580dd16ca03ec17a80e11482095404485d5121a1a4c5388267050e153441780870c1a0ccc377881a81c30afc25b80df8ae2193206ec50b08964d6c07d40b9857e09d404f82f501f6) (q (ReplayFast.packedGroup 6 0x46a03ec16100550076aa8802a802719e4092400b813e00948ce809f012203ec00580130b360092009c00b013e001c2b48025012203ec115807d07a60ddc00a81ab1cde4bbc178801d00264944217803d011a4f6c85287df09661a4c74380ab0162211203ec4330226002c048807c8017024407d800b21e60052005c09f017e027405f83cf0a7a194c0f0851d011203640c58425085a027c0038569012208ac0b69055114a22a400580f9100621f481688670bae1eeca1986d30b0610ac01e884b091e1a5c42040bf8a7a08ac05f803d013e001c2b490a50d26024495b80fa81b3027c0129175028102fe04f8583000d02c621b89f7078d027e04880fb21e60022048c091013e03640d9409f8122027c84a80b0817729b410840b1804a45d40df80070ad208ac058818b03520be42bd803d100e52d204fc0250122027c0c680bb233a062a05dc02522ea06fc0988049004e1e94003856904560be49a489770fba072c4338583007a122c259801b22cd027e1f08025009209b42f6871509490246048857f000e116422e8fa8812300540488008813b02741be4091804a08ac0038583007a06b42b4804922ea4674048811d09c2459c15a809d06fa194c0b688ad115222bc419886710321244247930b05fe3e3a04ec025009213848b38113004e1e9453188cd05a2230c0724091804a45d411580070b0600f48ce804d0092009c3d281ad0ad252d453f8693096625dc8b382b501220e8c00d82da8123550c3f08855106606b4225849105fe1b6c3b9896307fd01361f084f905ea047201ec157007a04d42bf804c807b00f404e81cc807b055c01e83170afe059a01ec159007a2d94097403d826a024401e8313061a05640ab8569076a0bdc16f8e6f026a43cc197897706960c3a048c3b5061a0bdc0458275026a0d7c07982bf013d00f63ab82ef076a0c3417b815902be02443ec8803011604d41e183d3056e1eec187852d017602fc07981db0079057e0ce81ab056e0ddc197415982be05640b3c32f026a0ed403a830c82bf15fc0ab415982ae05642bf832e82b3056409a815b8be2467401a415981f6055c097857f061a0cbc17a81a901221f7c74381570ad205b418782df1cde04d401a84e1003613c20abc003025e001c09a93a3009902b6001812e809b00d41974003826a001c045815b076a02b41878003061a03cc0ab819b033a215c15b400382b60ed4026800301f5013609a80ad009a0c3a001c00305f20244a16816b056d000e3ec886f02b20adc3ee8efd02b60ed4056830f000e0d7c09a917f00060f0c7ce81cd057e059a0acc0ad061e19a409a91a50b1a14b42f492b1041a001c1af82df1cde08144bd833120fe00fc2599170815b18640ad83b5000e0d7c09a8159061a02b415b941701f60be40b580910fc221540af82bf039a19ec0178f9c82d704d40d78861065d057e0ad83b5026a056418682b7282e03ec17c800706be02443ee8efd0fc220cc33d815f066200fc7ea8e7482bf19ec09a82b7282e03ec17c820102be3c620b3c15b076a001c1af83310c3e39d40a29418815b0564186861902b60ed4003835f015a02343f088331046059c07d82f90cf6000c1e18f9d039a0afc0af82f302ca03820afc13505fe0c4c32a400382b60ed40ac830d015a001c1af815f011a1f7477e87d910060cbc7f1800302d6420c033416b85be39bc09a82bf019a07320b3c1591ace0c320afc2df127902b616f8e6f033606940d1832f015a03ea0acc15b076a055c0ce8159056d056e16f813502b60c342bc83310a5601d4384832e82b702dc09a4159835606a4197829b01f5055e0ab82f705f2073434380fa82af08ac0458007062e03cc09a80910fc220cc0ac8157013f0c5c04f4157a122055c1944159800e0d7c15f81cd02ae1a9404887e110aa1a1c36d80fb0ee647241ff41578d4a112c0fe80fa800b00142a04153800a0b520a5c005112105260028c9c827f0014200413d800a0ee209cc0051a7904de0028caa826b00141704129800a343a091c005193504860028d10823f0014151411b800a328a08cc005194d04460028d54821f0014618410d800a347a084c0051831040e0028ca08203001465240ff800a32b207ec0051a8503de0028d4081eb001408740f1800a355a077c0051a7d039e0028d2681af001406b40df800a30fa06ec0051aa103460028d208193001406440c7800a327a061c0051a61028e0028d4e813700146994083800a030a040c005013501ce002808280e300140384041800a0102015c0050055007e002801e807b40ec0be832f01ea456a003c03d01f6001c03982f9004a0124058808102de054c0ec85ed04ce066c13680a3031e02343f0882301b9028e01280490162020401e816f02a607642f6826d04f603ec003807305f203fc0138169023e0d6c133805d002a066c225808f0fc21f7c419882310aa205c1fd84030eba028c06e81ca81470f0c22582f903b205d40cd86530b5209040ed81eb03ca2c241e684f3109602fc3fe82ff029e0ebc19440738162020401e802502de054c0ec8169009217b402e801501f6001c1e881130896129413d80c703160df405184e10b8e194c2e7851d103a15348b3858d10fa20bc15a862b00e60cca063c02505ea0be40c581130949028e0b480250092037a01ec08103aa0344040819b000e) (ReplayFast.packedGroup 6 0x19a4a2c852d00be18f4034948880bf359c02985a30286083433494590a5a41a4958879d1f920e1c0c887830e4a09cc824837e80a745fc02f820d0cd201bca2c86470f4214b439885c908e239a4a31805303f6006432285e50bce3b8404486c30d221ce43db405f80de083433486470a5a19142f2805f1e6a01ac390918f20961b0c36287b722521ce2035c20d0cd25164296806f0c8a17942f3918f0b0a1c940358ee1225101ae334820d0a5a19142f285e728b201bc32387a114c6463c2c2872500d61ae43918e690113045c1c1406f841a19a432387a10a5a51644bd406b88be11c4391873080d3117c2388fc880cb12dc4f1405f841a19a403285010f3a01a46b3805e80d3083403284ef20910196296809300d61a1c02f40638b9e013e66f86de807706ac2e7856d0ad611dc04292c3011a1f843ec87df106621549cc85d7102e1b4c38687c90f8a2004475860b0ef2090411f90ab05f2049c0f5849f0c1a0fec1d78361057e053a018c4fd1492152c05580e8805302ac084402383fe13f4807810e802303640008011293e00869d384db2702148c0b290810aee412c01092ac802f0044000852701b202ac00e8017295212cc03b84d301b9005e000852701b202ac00e80110a461434077801705f227d43c58030802f02ac00e80f12702037c01f808f0fb6136c05080dd1722029c15a94b080230004291852701b2193c00880ab003a03c400b8c0b01be32fc84580dc802f039c055801d035603bc26d94f501d20fa400b809b05ee013c34988e32969004600085230a4e0364327865301a20044055801d0046043c2f8803b167e013c0a5869311c64292011c0ab00ba03a47c3401181560074605810f211632fc086400181da039406c800102b6004434782da802317c406c800101ca00441bc80910015004606c8001015217c4072852b09d6193c329810700c609b47588f9d016a02cc85a8a1d0022008c014803480c7041c2e785f1031e019403180070ad210bc01e935b01f606bcaa194b50fbe1a4c74390b680cb17c4048400181da0394275806f068a0194000811c80cb13ac1a2811308663ac465780af062602d405981631eae04149f8400181ca14ac2758345044a062c27580e5068a03b40b7852b01b2019409780d9017217c40b78009096e00fc27580e5068a109421684f31ace03ec0b290d900020f3c05f806910d621dc04440bf896e00fc434887501134164a25917080d32154419808905ea173c25b82bf007e11e4115850d0f0e02fc3e7886300d2033c82c93370d2a15a42fd88290b1a1284438883d0daa02643fc814d06ea112420140bf9d0e1e1c04485cf096e00fc115850d10de3da40bb8c7122e21bcc2c68621065620a481d84490ad211ac30440b9818a0df2037c5f101da05bc00480e50a560364275806f04720b6c8498065017e072a037c0ed02de039429580d90c9e01bc05d841501720cc430a8064817314ac27584770be205bc0048217010a359c84980fb0a1e08a40d78f65057e1f843ec87df1066208c8698e870c06111c0b294892172220485a877305e64e542b480e080df03b407280b900dd019626a8a010d460194368406f8be205bc004852b09d6143407c81bf1ace01bc27c81af1eca1f6443780ff21120ed207fc3bd21622e44a2a8c7081f30e8c7378eb1195e02bc18980b50166058c7ab83890ebd02e66b385f102de002401f85cf010a13ac07d82f9035e023c3f087d90fba1f7c41993991dfa219c74380f901fe02e484d90e50c0612cc223849500060c6485c40ff89d6257205cc479007e02141a78803054242240e684b722824a6c2459337017103e60c180e481db039429580d9016e04b4329822281cb036427984eb0c9e035c297865301ea2974055801d01da0394152813481db06940d78399023d039623b80d7004a17c40318085011a1f843ec883321a602ac01280ed003e424c0648603088e42f4440831c81b313ac29685250a5201c407280d501b1039629685250a5201c404e801d004a010465f80e3a11604d206cd089026903560128041096e027400e803f003e4394063cb4d0191031606b84eb068902fe84d830e8123017401a402d805a02fc055919100720b3c048805d274600d41d940bf818a02aa049c52d0ecd00e604980390157027473d80aa816329b409e40ab948202ac59f809c815702740558271016249dc18a84430cee1ed2058c2ef1cae0274a43867701aa1ed2055c4ff14e1027e3758c70813b0274012894c813b142c8db809d004a290408f85d50a162d9407a81530082020409e9089026a29c400c809f00e212dc0fc865329da035a04fc09d0baa03d42858073027e132c8b180d70ca6241c5b3881506d102769d18082805700fc22587d300cd007601593a7003901f6231806109590076015801d24ca040200ec07d005600746058108803b00ac33b802b003a046406393b5026e136c25b803f0a3202740a487cb01fe194c2e7895514b205dc3e7886300ce033c13f8a3e813b01f4a4f802a80fb007408c851900fa040c063802b2702042401f84b709b61a243e887cf10ca21bc905858d005619e4245856902ca170a03ec02b013a01f40718136813b1564015407d80fa15a401587cb01fe00740a4809d00561f2c4548867091e1a4c33b804e813b194c015816d1f06066c0d681230256))) (q (q (ReplayFast.packedGroup 6 0x39440b78009007e010424d800502ca00440e6800321ca15dc259904b00ee016a008c0050116010433d816502de002424d909b008e359c0c6805f01f602fc039804b035e214c0174005aa6a062c008800506f5004672895350316010424d8ec907220df42e7816f00120afc09784b70866044c0b2867b017e3a1c45a8027033600dc00b824500de004490c86070ad21dcc41489790f5900de33d8009008209443269489110242f434990b5072601b47b68fde804f05bc00484b70082126c764803f1372111c03387d50f9e20cc4378333013e0ca200dc01b211600f2011d0050079006e00d83d100024e8c163401b8036002402283bf1cde426c03c818e8037011424d8037000e009c2b48069004601f41e880fb020e0fb49298b290fbe12cc3498e8702d245ac2bf82c708f6001c2b483bf1cde006c1fb837904e6173c26b813a80fb001c2b483e100720f4402281072a4a2ca2000c15b0001013605d8000800b0014026407b80fe000200dc01b000100d601a800080f30334000400d801a000203bc0050b1101d6a0b800080e70d740004071800a13e2037d2cf000101b6002937880d74b4c00040699df60002031d28f00010186745800080b345fc0004057a3e6000202ac00501e5014e00283b480a300141d9404f800a0eb2024c0050745011600282ce80870014121403b800a085a01bc049000100c600281be8053081c0004025800a0472011c0c1000100862958000803f149c000401d80aa000200cc47d070a17641344005800202dc00240159ca20cc2002c001000a00641df8e6f044614ac74584cb0d761adc94780450b3a3a7427682148027025400040059cde004c00a8001000a04ca00ac00100320074737801f033a004c09692910fb2200c88a87ba802700048bf8001002a088c24b8012802b0054000401d8002008400e80d31f65008600e80198002034c330800101a6149c002830b1ce202f400c8051174a0bca00fc001000a01b200ec001016e000418b802d07a24ed403a8390801f00042dc85b0800b108c00080051cde0084007801d067e0014010801e803b0004002802122fe0072010c1c10001007e000801d8446004e03a80010af20872007c0010af202ea002d4fb000300040028677253e15dc0b484db1d8e39bc27e93f08003000400780050cd615fc26d8042801f001493280a3015600740098c0b001e0022009c00524ca028c055801d09fa04e403d80090026044484d90930185004e00284c50a46209ca0593b6801f554465f8110800b00140418081027a3ea2002c0250003003c2e780ab003a00148458135002613ac000935b01f606bc84980c92a861f7c7438b5880270014007851d0b9e1864055801d0012021423b80130c9e194c07a8d6701f606bc52e80a5011a1f843ec88331036359c07d8a5d003e0be40b28017088e180c30680c9056a267200bd489217a226c8f482628027001400780ab003a0024009801f002e132c038909b018d005e2e7801f002e42046b3856901f606bc17c92b4802f007c23b8073027e14742e7808501ea16f496187e10fb21f7c419881b0bae3a1c36989f701321cbc01888eb00e2182c03e86030191004e002800f010204f4055801d001232fc0388013168203ac04b80451d3a0d0c18493ae8027173c00e87730f16242407d400589fa2344055800f0b9e422c26d801309fa00740048523000a52a40108017021900862e78cbf01a2005e0d5804e800b0024055801d001e422c26d84fd00a642bc36f86a5002e1e2c002401789fa1b7c3b990af0d421a4c29184db002639bc2e7808f0fba1f7c4338e870c0e2be40d780170252503407b4017819e048439680fc8027193c0088826801f02ac00e8009001e004c06b84db002e125406e401781ae136c28c801701ce52a40778679213601e404d401781ae136c00b91d10fb21f744378efd10ce01a406e8e7718e23fdc06740178c9e005c4134013801e0024055801d00821f2c07a80e323a21f744338efd0fb221bc0d58519007e32fc25b8e7725364f6c63880cf003e45c40a38733116e1ac415f889e801f004c00787cb00e1003e0208009015614a478580eb0996003c06482d700f9003e00e916300ae006426580810162003ca15802100460bdc00f88d7278e3b84a7b4023810202c402b801900c24f1c727899880430ad415f801f27ea12a2007d163001e45dc09a801d008203d48e887dd10ce01642d084cb010202c42948023004200a41ee83d9006e234c3318d630da100a600e80fb05f617c43a04021803a010407a81ab0be2263401081d88047007407d82fb008217c41e187410043132c04080b1008217c406d810a802703c406b865f0c9e02ac00e80d709fa004c12780e6802b034c3304009802a002c011845d08b2002470480150016008c0e48008802b008400a949f0045005601d93b5002a1f2c06f84fd0ca600a40d58062807753ec01040318ca600ea010c7cb09b6423433b8021006101a60d5847f0ad23c3c13e91d080a70e741c5839707361c64a858a390d4a0b9a020c7cb2116014c09a804101aa4d94038404180a601a400e866502de0104040813d012e32fc03b8071096614a42d09163008a3cb400c84a880d3014c04e405f84520a8428c92072a4e13943ee88670fb221bc01f80cf2136416420e8b0080a739bc02985a3041a) (ReplayFast.packedGroup 5 0xe448a4818c80230064008804500160174010802d00aa004c49c803500a1004673784cb00c61674001804d0196000c0268fa90032006c16383d10bc2006402c8003009a3ea400d83790a3a0f4404282c723fa018435b84cb00c6167427685a50b1a00f423b80210436004432784390fed006e001804d0016017402a805700260bfca068079006a03ec0c683910c4a0afc74684908033000c026806109961aec35b80630b3a169400e801b008254d41a9843300d6446c68a8d67003205541c6401ba3fa54d40568e6f0006013400d815d0aee1aec35b801d9e4613b485c401b803a008499f4011801a0b1a001c011000600b40124003a116000c00d8011007a008c01393a3000600f400d80110046009c08984331f51009e005805d0052002c73c87cf10de1f5441982bf096e00e417a808700561bac98c4023800600f40118027081e000c00d800b00220174014c00d0721009e0088f79022610cc03c40238022000c0c580012262074c0c640118006006c005805d0022009c011908b007a426c006818c8047000c00d8011004e008c2f8800b010a11e425b80472136146401787d90fba21bc77e886718e2482c94d9059091a1a040a38733005100be31292910a29009e0088003003600c401391d100a24a44047804306ee01c2013c0110062013c001801b0016021423c87d90fba21bc77e8867211600f428c84b725364164246920b028e1ccc34a80270be200a67f685d703bd009e005805d001a0142008c0110006006c0058027007a12dc014802f0c4a03ec3c98b770fa253c2017c0290006009c01e80470036002c25b80110be200cc045849b0fc21f643ee885510de3bf44338e772536416424682b5028a15a43498733260a0a648b2928701f6064c11b835b08960be4764840302a2482c96a875d0d02077a014ce6f009201e2013d0050023116c001803d0022009c1c6843700f1009e35280470006006c00584b704ea02140d591d122824f6c3f087d90fba1f7c2b4856b10aa21bc77e88171cee4a6c03282b505860aec0a281470e964c1494380fb06b6112c17c840302a21a9c2fd9399108e3df2008c2750006006c00580510356474428c87d90fba21bc77e845b007a12dc8a093db1cee4a6c3598c708007000c0088e511cde0b7c03c40118022000c01981650cf649ac9df80788023000c020849b1d9205bc00484b7007e15a4245886310de31c4357848b10da1f5c0b780090d4a437436440038936000c002c507039201042bf866f02ca3a14307802925b5000e728800300a200c40299535004a05940b78009096e359c07d8071035e550c53f87d90ad221bc44c88288007)) (q (ReplayFast.packedGroup 3 0x540018007082a013400080790009000600380030002089423b803b02de00240208239010a1054026821d02ca01e411482f7057e437c3f087d90fba1f7c419882321a63bf47438603088e00440078569002619ec83f8017096600da009c569057e3d6c18d4011835e069407d807504a9003e2e78605272a193c3b987b6800354d40018007000244c40e9821c800f00640078507004215fc003801100aa13dc0094011a746003e01080590996018c2ce800f002229042858837022a2a4a007c4cb00c616942ce80610d6e0084001804d0012001c66787f7001e13b421c40118032004402e805500ae01ec17f803500a2) (ReplayFast.packedGroup 1 0x400f954e8003001c001908b0662000447d800b00ba10540268fa9001a0872000c003000e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok45211 : (runProg 6 (evenMask 217) (s45211,get4 s45211 0) p45211).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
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
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z113 := (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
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
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z673 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z675 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z685 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z686 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z699 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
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
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z727 := (m.upC 14 0 [15, 12, 30] (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z731 := (m.upC 14 0 [15, 10, 46] (by decide))
  have Z732 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z733 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z734 := (m.upC 14 0 [15, 30, 46] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z738 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z744 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z754 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z760 := (m.upC 14 1 [15, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z766 := (m.upC 14 1 [12, 30, 46] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z770 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z852 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z868 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z884 := (m.upC 17 0 [16, 19, 21] (by decide))
  have Z887 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z890 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z909 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z911 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z935 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z938 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z951 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z973 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z977 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1000 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1006 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1079 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1092 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1106 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1109 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1112 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1168 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1176 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1188 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1233 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1258 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1269 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1270 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1295 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1318 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1331 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1360 := (m.pinC 26 0 (by decide))
  have Z1361 := (m.pinC 26 1 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24] (by decide))
  have Z1365 := (m.upC 26 0 [27, 10] (by decide))
  have Z1367 := (m.upC 26 0 [24, 30] (by decide))
  have Z1368 := (m.upC 26 0 [24, 18] (by decide))
  have Z1369 := (m.upC 26 0 [24, 10] (by decide))
  have Z1372 := (m.upC 26 0 [30, 10] (by decide))
  have Z1376 := (m.upC 26 0 [10, 58] (by decide))
  have Z1377 := (m.lowC 26 0 [27, 24, 30, 18, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [27, 24] (by decide))
  have Z1379 := (m.upC 26 1 [27, 30] (by decide))
  have Z1380 := (m.upC 26 1 [27, 18] (by decide))
  have Z1381 := (m.upC 26 1 [27, 10] (by decide))
  have Z1382 := (m.upC 26 1 [27, 58] (by decide))
  have Z1383 := (m.upC 26 1 [24, 30] (by decide))
  have Z1384 := (m.upC 26 1 [24, 18] (by decide))
  have Z1385 := (m.upC 26 1 [24, 10] (by decide))
  have Z1387 := (m.upC 26 1 [30, 18] (by decide))
  have Z1388 := (m.upC 26 1 [30, 10] (by decide))
  have Z1389 := (m.upC 26 1 [30, 58] (by decide))
  have Z1390 := (m.upC 26 1 [18, 10] (by decide))
  have Z1391 := (m.upC 26 1 [18, 58] (by decide))
  have Z1392 := (m.upC 26 1 [10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [27, 24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1457 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1463 := (m.upC 28 0 [30, 12, 60] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1523 := (m.lowC 29 0 [28, 31, 25, 13, 61] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1894 := (m.upC 36 1 [38, 32] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2032 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2037 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2155 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2159 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2162 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2296 := (m.upC 44 0 [36, 60, 12] (by decide))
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
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2350 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2403 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2407 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2506 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2578 := (m.upC 49 1 [51, 53, 57] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2584 := (m.upC 49 1 [53, 57, 33] (by decide))
  have Z2585 := (m.upC 49 1 [53, 57, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2714 := (m.upC 52 0 [54, 60, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2816 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2831 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3177 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3340 := (m.bitC 2 0 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3343 := (m.bitC 2 2 (by decide))
  have Z3347 := (m.bitC 2 4 (by decide))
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
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3483 := (m.bitC 16 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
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
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3954 := (m.poolC true [50] [4, 32] 0 1 (by decide))
  have Z3983 := (m.poolC true [7, 14] [32] 0 0 (by decide))
  have Z3991 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z3995 := (m.poolC true [7, 22] [32] 0 0 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z4009 := (m.poolC true [7, 35] [4] 0 0 (by decide))
  have Z4032 := (m.poolC true [7, 50] [32] 0 1 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 50] [32] 0 1 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 50] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4313 := (m.poolC true [21, 22] [4] 0 0 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4324 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4353 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [22, 50] [32] 0 1 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4424 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [25, 50] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [28, 50] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [31, 50] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4561 := (m.poolC true [35, 47] [4] 0 0 (by decide))
  have Z4572 := (m.poolC true [35, 50] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [41, 50] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [42, 50] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [47, 50] [32] 0 1 (by decide))
  have Z4657 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [50, 55] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [50, 59] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 61] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [50, 62] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 50] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 49, 55] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 49, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 50, 55] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 50] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5874 := (m.poolC false [3] [24, 58] 0 1 (by decide))
  have Z5882 := (m.poolC false [6] [24, 58] 0 1 (by decide))
  have Z5890 := (m.poolC false [12] [24, 58] 0 1 (by decide))
  have Z5894 := (m.poolC false [15] [24, 58] 0 1 (by decide))
  have Z5898 := (m.poolC false [17] [24, 58] 0 1 (by decide))
  have Z5899 := (m.poolC false [17] [24, 58] 1 0 (by decide))
  have Z5906 := (m.poolC false [23] [24, 58] 0 1 (by decide))
  have Z5910 := (m.poolC false [29] [24, 58] 0 1 (by decide))
  have Z5930 := (m.poolC false [45] [24, 58] 0 1 (by decide))
  have Z5934 := (m.poolC false [46] [24, 58] 0 1 (by decide))
  have Z5953 := (m.poolC false [3, 5] [24] 0 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [58] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [58] 0 1 (by decide))
  have Z5957 := (m.poolC false [3, 6] [24] 0 0 (by decide))
  have Z5959 := (m.poolC false [3, 6] [58] 0 0 (by decide))
  have Z5965 := (m.poolC false [3, 12] [24] 0 0 (by decide))
  have Z5966 := (m.poolC false [3, 12] [24] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 12] [58] 0 1 (by decide))
  have Z5969 := (m.poolC false [3, 15] [24] 0 0 (by decide))
  have Z5971 := (m.poolC false [3, 15] [58] 0 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [58] 0 1 (by decide))
  have Z5973 := (m.poolC false [3, 17] [24] 0 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [24] 1 0 (by decide))
  have Z5975 := (m.poolC false [3, 17] [58] 0 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [58] 0 1 (by decide))
  have Z5981 := (m.poolC false [3, 23] [24] 0 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [58] 0 1 (by decide))
  have Z5985 := (m.poolC false [3, 29] [24] 0 0 (by decide))
  have Z5986 := (m.poolC false [3, 29] [24] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 29] [58] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [24] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [58] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [58] 0 1 (by decide))
  have Z5993 := (m.poolC false [3, 34] [24] 0 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [24] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [58] 0 1 (by decide))
  have Z5997 := (m.poolC false [3, 39] [24] 0 0 (by decide))
  have Z5998 := (m.poolC false [3, 39] [24] 1 0 (by decide))
  have Z5999 := (m.poolC false [3, 39] [58] 0 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [58] 0 1 (by decide))
  have Z6005 := (m.poolC false [3, 45] [24] 0 0 (by decide))
  have Z6006 := (m.poolC false [3, 45] [24] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 45] [58] 0 1 (by decide))
  have Z6009 := (m.poolC false [3, 46] [24] 0 0 (by decide))
  have Z6011 := (m.poolC false [3, 46] [58] 0 0 (by decide))
  have Z6012 := (m.poolC false [3, 46] [58] 0 1 (by decide))
  have Z6029 := (m.poolC false [5, 6] [24] 0 0 (by decide))
  have Z6031 := (m.poolC false [5, 6] [58] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [58] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 15] [24] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [58] 0 1 (by decide))
  have Z6045 := (m.poolC false [5, 17] [24] 0 0 (by decide))
  have Z6047 := (m.poolC false [5, 17] [58] 0 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [58] 0 1 (by decide))
  have Z6053 := (m.poolC false [5, 23] [24] 0 0 (by decide))
  have Z6055 := (m.poolC false [5, 23] [58] 0 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [58] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 29] [58] 0 1 (by decide))
  have Z6061 := (m.poolC false [5, 33] [24] 0 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [24] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [58] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [58] 0 1 (by decide))
  have Z6065 := (m.poolC false [5, 34] [24] 0 0 (by decide))
  have Z6067 := (m.poolC false [5, 34] [58] 0 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [58] 0 1 (by decide))
  have Z6069 := (m.poolC false [5, 39] [24] 0 0 (by decide))
  have Z6070 := (m.poolC false [5, 39] [24] 1 0 (by decide))
  have Z6071 := (m.poolC false [5, 39] [58] 0 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [58] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 45] [24] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 45] [58] 0 1 (by decide))
  have Z6081 := (m.poolC false [5, 46] [24] 0 0 (by decide))
  have Z6083 := (m.poolC false [5, 46] [58] 0 0 (by decide))
  have Z6084 := (m.poolC false [5, 46] [58] 0 1 (by decide))
  have Z6105 := (m.poolC false [6, 12] [24] 0 0 (by decide))
  have Z6108 := (m.poolC false [6, 12] [58] 0 1 (by decide))
  have Z6109 := (m.poolC false [6, 15] [24] 0 0 (by decide))
  have Z6110 := (m.poolC false [6, 15] [24] 1 0 (by decide))
  have Z6112 := (m.poolC false [6, 15] [58] 0 1 (by decide))
  have Z6113 := (m.poolC false [6, 17] [24] 0 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [24] 1 0 (by decide))
  have Z6115 := (m.poolC false [6, 17] [58] 0 0 (by decide))
  have Z6116 := (m.poolC false [6, 17] [58] 0 1 (by decide))
  have Z6121 := (m.poolC false [6, 23] [24] 0 0 (by decide))
  have Z6125 := (m.poolC false [6, 29] [24] 0 0 (by decide))
  have Z6126 := (m.poolC false [6, 29] [24] 1 0 (by decide))
  have Z6128 := (m.poolC false [6, 29] [58] 0 1 (by decide))
  have Z6129 := (m.poolC false [6, 33] [24] 0 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [58] 0 1 (by decide))
  have Z6133 := (m.poolC false [6, 34] [24] 0 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [24] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [58] 0 1 (by decide))
  have Z6137 := (m.poolC false [6, 39] [24] 0 0 (by decide))
  have Z6138 := (m.poolC false [6, 39] [24] 1 0 (by decide))
  have Z6139 := (m.poolC false [6, 39] [58] 0 0 (by decide))
  have Z6140 := (m.poolC false [6, 39] [58] 0 1 (by decide))
  have Z6145 := (m.poolC false [6, 45] [24] 0 0 (by decide))
  have Z6146 := (m.poolC false [6, 45] [24] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 45] [58] 0 1 (by decide))
  have Z6149 := (m.poolC false [6, 46] [24] 0 0 (by decide))
  have Z6151 := (m.poolC false [6, 46] [58] 0 0 (by decide))
  have Z6233 := (m.poolC false [12, 15] [24] 0 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [24] 1 0 (by decide))
  have Z6235 := (m.poolC false [12, 15] [58] 0 0 (by decide))
  have Z6236 := (m.poolC false [12, 15] [58] 0 1 (by decide))
  have Z6237 := (m.poolC false [12, 17] [24] 0 0 (by decide))
  have Z6245 := (m.poolC false [12, 23] [24] 0 0 (by decide))
  have Z6247 := (m.poolC false [12, 23] [58] 0 0 (by decide))
  have Z6248 := (m.poolC false [12, 23] [58] 0 1 (by decide))
  have Z6249 := (m.poolC false [12, 29] [24] 0 0 (by decide))
  have Z6250 := (m.poolC false [12, 29] [24] 1 0 (by decide))
  have Z6252 := (m.poolC false [12, 29] [58] 0 1 (by decide))
  have Z6257 := (m.poolC false [12, 34] [24] 0 0 (by decide))
  have Z6261 := (m.poolC false [12, 39] [24] 0 0 (by decide))
  have Z6262 := (m.poolC false [12, 39] [24] 1 0 (by decide))
  have Z6264 := (m.poolC false [12, 39] [58] 0 1 (by decide))
  have Z6269 := (m.poolC false [12, 45] [24] 0 0 (by decide))
  have Z6272 := (m.poolC false [12, 45] [58] 0 1 (by decide))
  have Z6273 := (m.poolC false [12, 46] [24] 0 0 (by decide))
  have Z6275 := (m.poolC false [12, 46] [58] 0 0 (by decide))
  have Z6276 := (m.poolC false [12, 46] [58] 0 1 (by decide))
  have Z6293 := (m.poolC false [15, 17] [24] 0 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [24] 1 0 (by decide))
  have Z6295 := (m.poolC false [15, 17] [58] 0 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [58] 0 1 (by decide))
  have Z6301 := (m.poolC false [15, 23] [24] 0 0 (by decide))
  have Z6303 := (m.poolC false [15, 23] [58] 0 0 (by decide))
  have Z6304 := (m.poolC false [15, 23] [58] 0 1 (by decide))
  have Z6305 := (m.poolC false [15, 29] [24] 0 0 (by decide))
  have Z6306 := (m.poolC false [15, 29] [24] 1 0 (by decide))
  have Z6307 := (m.poolC false [15, 29] [58] 0 0 (by decide))
  have Z6308 := (m.poolC false [15, 29] [58] 0 1 (by decide))
  have Z6309 := (m.poolC false [15, 33] [24] 0 0 (by decide))
  have Z6311 := (m.poolC false [15, 33] [58] 0 0 (by decide))
  have Z6312 := (m.poolC false [15, 33] [58] 0 1 (by decide))
  have Z6313 := (m.poolC false [15, 34] [24] 0 0 (by decide))
  have Z6315 := (m.poolC false [15, 34] [58] 0 0 (by decide))
  have Z6316 := (m.poolC false [15, 34] [58] 0 1 (by decide))
  have Z6317 := (m.poolC false [15, 39] [24] 0 0 (by decide))
  have Z6318 := (m.poolC false [15, 39] [24] 1 0 (by decide))
  have Z6319 := (m.poolC false [15, 39] [58] 0 0 (by decide))
  have Z6320 := (m.poolC false [15, 39] [58] 0 1 (by decide))
  have Z6325 := (m.poolC false [15, 45] [24] 0 0 (by decide))
  have Z6326 := (m.poolC false [15, 45] [24] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 45] [58] 0 1 (by decide))
  have Z6329 := (m.poolC false [15, 46] [24] 0 0 (by decide))
  have Z6332 := (m.poolC false [15, 46] [58] 0 1 (by decide))
  have Z6353 := (m.poolC false [17, 23] [24] 0 0 (by decide))
  have Z6355 := (m.poolC false [17, 23] [58] 0 0 (by decide))
  have Z6357 := (m.poolC false [17, 29] [24] 0 0 (by decide))
  have Z6358 := (m.poolC false [17, 29] [24] 1 0 (by decide))
  have Z6359 := (m.poolC false [17, 29] [58] 0 0 (by decide))
  have Z6360 := (m.poolC false [17, 29] [58] 0 1 (by decide))
  have Z6361 := (m.poolC false [17, 33] [24] 0 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [24] 1 0 (by decide))
  have Z6363 := (m.poolC false [17, 33] [58] 0 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [58] 0 1 (by decide))
  have Z6365 := (m.poolC false [17, 34] [24] 0 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [58] 0 1 (by decide))
  have Z6369 := (m.poolC false [17, 39] [24] 0 0 (by decide))
  have Z6371 := (m.poolC false [17, 39] [58] 0 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [58] 0 1 (by decide))
  have Z6377 := (m.poolC false [17, 45] [24] 0 0 (by decide))
  have Z6379 := (m.poolC false [17, 45] [58] 0 0 (by decide))
  have Z6380 := (m.poolC false [17, 45] [58] 0 1 (by decide))
  have Z6381 := (m.poolC false [17, 46] [24] 0 0 (by decide))
  have Z6449 := (m.poolC false [23, 29] [24] 0 0 (by decide))
  have Z6450 := (m.poolC false [23, 29] [24] 1 0 (by decide))
  have Z6451 := (m.poolC false [23, 29] [58] 0 0 (by decide))
  have Z6452 := (m.poolC false [23, 29] [58] 0 1 (by decide))
  have Z6453 := (m.poolC false [23, 33] [24] 0 0 (by decide))
  have Z6455 := (m.poolC false [23, 33] [58] 0 0 (by decide))
  have Z6456 := (m.poolC false [23, 33] [58] 0 1 (by decide))
  have Z6457 := (m.poolC false [23, 34] [24] 0 0 (by decide))
  have Z6459 := (m.poolC false [23, 34] [58] 0 0 (by decide))
  have Z6460 := (m.poolC false [23, 34] [58] 0 1 (by decide))
  have Z6461 := (m.poolC false [23, 39] [24] 0 0 (by decide))
  have Z6463 := (m.poolC false [23, 39] [58] 0 0 (by decide))
  have Z6464 := (m.poolC false [23, 39] [58] 0 1 (by decide))
  have Z6469 := (m.poolC false [23, 45] [24] 0 0 (by decide))
  have Z6471 := (m.poolC false [23, 45] [58] 0 0 (by decide))
  have Z6472 := (m.poolC false [23, 45] [58] 0 1 (by decide))
  have Z6473 := (m.poolC false [23, 46] [24] 0 0 (by decide))
  have Z6475 := (m.poolC false [23, 46] [58] 0 0 (by decide))
  have Z6476 := (m.poolC false [23, 46] [58] 0 1 (by decide))
  have Z6493 := (m.poolC false [29, 33] [24] 0 0 (by decide))
  have Z6494 := (m.poolC false [29, 33] [24] 1 0 (by decide))
  have Z6495 := (m.poolC false [29, 33] [58] 0 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [58] 0 1 (by decide))
  have Z6497 := (m.poolC false [29, 34] [24] 0 0 (by decide))
  have Z6501 := (m.poolC false [29, 39] [24] 0 0 (by decide))
  have Z6502 := (m.poolC false [29, 39] [24] 1 0 (by decide))
  have Z6503 := (m.poolC false [29, 39] [58] 0 0 (by decide))
  have Z6504 := (m.poolC false [29, 39] [58] 0 1 (by decide))
  have Z6509 := (m.poolC false [29, 45] [24] 0 0 (by decide))
  have Z6512 := (m.poolC false [29, 45] [58] 0 1 (by decide))
  have Z6513 := (m.poolC false [29, 46] [24] 0 0 (by decide))
  have Z6514 := (m.poolC false [29, 46] [24] 1 0 (by decide))
  have Z6515 := (m.poolC false [29, 46] [58] 0 0 (by decide))
  have Z6516 := (m.poolC false [29, 46] [58] 0 1 (by decide))
  have Z6536 := (m.poolC false [33, 34] [58] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [24] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [58] 0 1 (by decide))
  have Z6545 := (m.poolC false [33, 45] [24] 0 0 (by decide))
  have Z6547 := (m.poolC false [33, 45] [58] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 45] [58] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 46] [58] 0 1 (by decide))
  have Z6569 := (m.poolC false [34, 39] [24] 0 0 (by decide))
  have Z6570 := (m.poolC false [34, 39] [24] 1 0 (by decide))
  have Z6571 := (m.poolC false [34, 39] [58] 0 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [58] 0 1 (by decide))
  have Z6577 := (m.poolC false [34, 45] [24] 0 0 (by decide))
  have Z6580 := (m.poolC false [34, 45] [58] 0 1 (by decide))
  have Z6581 := (m.poolC false [34, 46] [24] 0 0 (by decide))
  have Z6605 := (m.poolC false [39, 45] [24] 0 0 (by decide))
  have Z6606 := (m.poolC false [39, 45] [24] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 45] [58] 0 1 (by decide))
  have Z6610 := (m.poolC false [39, 46] [24] 1 0 (by decide))
  have Z6612 := (m.poolC false [39, 46] [58] 0 1 (by decide))
  have Z6653 := (m.poolC false [45, 46] [24] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 45] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 46] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 29] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 45] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 45] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 46] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 45, 46] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 12, 29] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 12, 46] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 45] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 46] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 29, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 45] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 46] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 39, 46] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 29] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [12, 17, 39] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 45] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [12, 17, 46] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 29, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 29, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [12, 29, 39] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [12, 29, 46] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 33, 45] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 33, 46] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 34, 45] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 29, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 29, 46] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 45, 46] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 46] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 46] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [29, 39, 46] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  intro h2 h8 h38 h54 h55 h74 h85 h86 h108 h116 h118 h128
  have u2 := negOk (f:=f) (i:=2) (fun eq => h2 ((cell (p:=z) (x:=1) (s:=0) (by decide) (by decide)).mp eq))
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u55 := posOk (f:=f) (i:=55) ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mpr h55)
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u85 := posOk (f:=f) (i:=85) ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mpr h85)
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u118 := posOk (f:=f) (i:=118) ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mpr h118)
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u10 := (R u74 Z459 74)
  have u21 := (R u85 Z1042 85)
  have u27 := Z1360
  have u91 := Z1361
  have u37 := Z1871
  have u101 := Z1872
  have u44 := (R u108 Z2223 108)
  have u52 := (R u116 Z2647 116)
  have u117 := (R u118 (R u101 (R u85 Z2736 85) 101) 118)
  have u119 := (R u55 Z2806 55)
  have u120 := (R u128 (R u118 (R u116 Z2896 116) 118) 128)
  have u57 := Z2912
  have u121 := Z2913
  have u124 := (R u128 (R u116 (R u108 Z3095 108) 116) 128)
  have u64 := (R u128 Z3264 128)
  have u69 := (R u101 (R u85 (R u65 Z239 65) 85) 101)
  have good : Claims4 f s45211 := ⟨⟨⟨⟨⟨⟨(R u1 Z8 1),Z3439,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z752,(R Z5101 u86 86),Z752,Z752⟩,⟨Z1525,Z6570,Z1525,Z1525⟩,⟨Z2348,Z7534,Z2348,Z2348⟩⟩,⟨⟨Z192,Z3666,Z192,Z192⟩,⟨Z898,Z5966,Z898,Z898⟩,⟨(R u101 (R u65 Z1698 65) 101),Z6831,(R u101 (R u65 Z1698 65) 101),(R u101 (R u65 Z1698 65) 101)⟩,(R u57 Z2490 57)⟩,⟨⟨(R u74 (R u65 Z441 65) 74),(R Z3995 u8 8),(R u74 (R u65 Z441 65) 74),(R u74 (R u65 Z441 65) 74)⟩,⟨(R u55 Z1158 55),Z6114,(R u55 Z1158 55),(R u55 Z1158 55)⟩,⟨(R u101 Z1936 101),Z7004,(R u101 Z1936 101),(R u101 Z1936 101)⟩,(R u55 Z2869 55)⟩,⟨⟨Z642,(R (R Z4736 u8 8) u86 86),Z642,Z642⟩,⟨(R u27 Z1377 27),Z6328,(R u27 Z1377 27),(R u27 Z1377 27)⟩,⟨(R u108 Z2157 108),Z7334,(R u108 Z2157 108),(R u108 Z2157 108)⟩,(R u118 Z3193 118)⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3491,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z772,(R Z5221 u86 86),Z772,Z772⟩,⟨(R u27 Z1554 27),Z6719,(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨Z2389,Z7661,Z2389,Z2389⟩⟩,⟨⟨(R Z322 u8 8),Z3722,(R Z322 u8 8),(R Z322 u8 8)⟩,⟨(R u27 Z941 27),Z5992,(R u27 Z941 27),(R u27 Z941 27)⟩,⟨Z1787,Z6889,Z1787,Z1787⟩,(R u118 (R u116 Z2578 116) 118)⟩,⟨⟨(R u74 Z510 74),Z4216,(R u74 Z510 74),(R u74 Z510 74)⟩,⟨Z1210,Z6145,Z1210,Z1210⟩,⟨(R u55 (R u37 Z1974 37) 55),Z7073,(R u55 (R u37 Z1974 37) 55),(R u55 (R u37 Z1974 37) 55)⟩,(R u121 Z2942 121)⟩,⟨⟨Z675,(R (R Z4795 u8 8) u120 120),Z675,Z675⟩,⟨Z1394,Z6371,Z1394,Z1394⟩,⟨(R u108 Z2201 108),Z7371,(R u108 Z2201 108),(R u108 Z2201 108)⟩,(R u128 Z3247 128)⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3577,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R Z803 u8 8),(R (R Z5469 u86 86) u120 120),(R Z803 u8 8),(R Z803 u8 8)⟩,⟨(R u91 Z1596 91),Z6764,(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨Z2427,Z7742,Z2427,Z2427⟩⟩,⟨⟨Z380,Z3780,Z380,Z380⟩,⟨Z1003,Z6032,Z1003,Z1003⟩,⟨(R u116 Z1847 116),Z6932,(R u116 Z1847 116),(R u116 Z1847 116)⟩,(R u116 Z2677 116)⟩,⟨⟨(R u91 Z558 91),Z4432,(R u91 Z558 91),(R u91 Z558 91)⟩,⟨(R (R Z1250 u86 86) u120 120),Z6257,(R (R Z1250 u86 86) u120 120),(R (R Z1250 u86 86) u120 120)⟩,⟨Z2055,Z7118,Z2055,Z2055⟩,(R u121 Z2982 121)⟩,⟨⟨Z706,(R (R Z4855 u8 8) u120 120),Z706,Z706⟩,⟨(R Z1446 u124 124),Z6461,(R Z1446 u124 124),(R Z1446 u124 124)⟩,⟨(R (R u108 Z2270 108) u124 124),Z7434,(R (R u108 Z2270 108) u124 124),(R (R u108 Z2270 108) u124 124)⟩,Z3331⟩⟩,⟨⟨⟨Z161,Z3620,Z161,Z161⟩,⟨Z827,Z5874,Z827,Z827⟩,⟨Z1643,Z6788,Z1643,Z1643⟩,(R u108 Z2466 108)⟩,⟨⟨Z396,Z3861,Z396,Z396⟩,⟨(R u116 Z1033 116),Z6068,(R u116 Z1033 116),(R u116 Z1033 116)⟩,⟨(R u116 (R u108 Z1864 108) 116),Z6972,(R u116 (R u108 Z1864 108) 116),(R u116 (R u108 Z1864 108) 116)⟩,(R u118 (R (R Z2804 u86 86) u117 117) 118)⟩,⟨⟨(R u74 Z602 74),Z4596,(R u74 Z602 74),(R u74 Z602 74)⟩,⟨(R Z1331 u10 10),Z6305,(R Z1331 u10 10),(R Z1331 u10 10)⟩,⟨(R u121 Z2102 121),Z7295,(R u121 Z2102 121),(R u121 Z2102 121)⟩,(R u57 Z3117 57)⟩,⟨⟨Z728,(R (R Z4962 u86 86) u120 120),Z728,Z728⟩,⟨Z1500,Z6503,Z1500,Z1500⟩,⟨(R u101 Z2310 101),Z7502,(R u101 Z2310 101),(R u101 Z2310 101)⟩,Z3378⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3446,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z757,Z5126,Z757,Z757⟩,⟨Z1530,Z6580,Z1530,Z1530⟩,⟨(R Z2354 u38 38),Z7633,(R Z2354 u38 38),(R Z2354 u38 38)⟩⟩,⟨⟨(R u37 (R u1 Z212 1) 37),Z3691,(R u37 (R u1 Z212 1) 37),(R u37 (R u1 Z212 1) 37)⟩,⟨(R Z907 u2 2),Z5972,(R Z907 u2 2),(R Z907 u2 2)⟩,⟨Z1726,Z6840,Z1726,Z1726⟩,(R u57 Z2506 57)⟩,⟨⟨(R u74 Z488 74),(R (R Z4036 u8 8) u120 120),(R u74 Z488 74),(R u74 Z488 74)⟩,⟨(R u85 Z1176 85),Z6125,(R u85 Z1176 85),(R u85 Z1176 85)⟩,⟨(R u101 Z1940 101),Z7053,(R u101 Z1940 101),(R u101 Z1940 101)⟩,(R u57 Z2925 57)⟩,⟨⟨Z650,(R Z4752 u8 8),Z650,Z650⟩,⟨(R u91 Z1381 91),Z6355,(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨(R u74 Z2162 74),Z7343,(R u74 Z2162 74),(R u74 Z2162 74)⟩,(R u128 (R u118 Z3198 118) 128)⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3528,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z776,(R Z5294 u120 120),Z776,Z776⟩,⟨(R u27 Z1565 27),Z6723,(R u27 Z1565 27),(R u27 Z1565 27)⟩,⟨Z2401,Z7689,Z2401,Z2401⟩⟩,⟨⟨Z332,Z3745,Z332,Z332⟩,⟨(R u91 Z971 91),Z5997,(R u91 Z971 91),(R u91 Z971 91)⟩,⟨Z1812,Z6893,Z1812,Z1812⟩,(R u118 Z2584 118)⟩,⟨⟨(R u27 Z522 27),Z4276,(R u27 Z522 27),(R u27 Z522 27)⟩,⟨(R Z1222 u8 8),Z6151,(R Z1222 u8 8),(R Z1222 u8 8)⟩,⟨(R u101 Z1995 101),Z7083,(R u101 Z1995 101),(R u101 Z1995 101)⟩,(R u57 Z2949 57)⟩,⟨⟨Z685,(R (R Z4802 u8 8) u86 86),Z685,Z685⟩,⟨(R u27 Z1399 27),Z6380,(R u27 Z1399 27),(R u27 Z1399 27)⟩,⟨Z2209,Z7400,Z2209,Z2209⟩,(R u128 Z3300 128)⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3591,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z811,(R Z5487 u86 86),Z811,Z811⟩,⟨Z1617,Z6769,Z1617,Z1617⟩,⟨Z2432,Z7771,Z2432,Z2432⟩⟩,⟨⟨Z384,Z3823,Z384,Z384⟩,⟨Z1018,Z6047,Z1018,Z1018⟩,⟨Z1851,Z6937,Z1851,Z1851⟩,(R (R (R u116 Z2695 116) u120 120) u124 124)⟩,⟨⟨Z582,Z4496,Z582,Z582⟩,⟨Z1254,Z6269,Z1254,Z1254⟩,⟨(R Z2061 u120 120),Z7123,(R Z2061 u120 120),(R Z2061 u120 120)⟩,(R u57 (R u27 Z3014 27) 57)⟩,⟨⟨(R u74 Z710 74),(R (R Z4879 u8 8) u120 120),(R u74 Z710 74),(R u74 Z710 74)⟩,⟨Z1463,Z6471,Z1463,Z1463⟩,⟨(R (R u108 Z2274 108) u124 124),Z7439,(R (R u108 Z2274 108) u124 124),(R (R u108 Z2274 108) u124 124)⟩,Z3341⟩⟩,⟨⟨⟨(R Z165 u2 2),Z3637,(R Z165 u2 2),(R Z165 u2 2)⟩,⟨(R Z852 u21 21),Z5898,(R Z852 u21 21),(R Z852 u21 21)⟩,⟨(R u128 Z1647 128),Z6797,(R u128 Z1647 128),(R u128 Z1647 128)⟩,(R u128 Z2471 128)⟩,⟨⟨Z400,Z3868,Z400,Z400⟩,⟨(R u85 Z1079 85),Z6072,(R u85 Z1079 85),(R u85 Z1079 85)⟩,⟨(R (R u37 Z1888 37) u38 38),Z6977,(R (R u37 Z1888 37) u38 38),(R (R u37 Z1888 37) u38 38)⟩,(R u55 Z2811 55)⟩,⟨⟨(R u108 (R u74 Z606 74) 108),Z4632,(R u108 (R u74 Z606 74) 108),(R u108 (R u74 Z606 74) 108)⟩,⟨(R u74 Z1349 74),Z6309,(R u74 Z1349 74),(R u74 Z1349 74)⟩,⟨Z2117,Z7299,Z2117,Z2117⟩,(R u121 Z3137 121)⟩,⟨⟨Z733,Z5059,Z733,Z733⟩,⟨Z1505,Z6513,Z1505,Z1505⟩,⟨(R u101 Z2317 101),Z7507,(R u101 Z2317 101),(R u101 Z2317 101)⟩,Z3385⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3463,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z761,(R Z5189 u120 120),Z761,Z761⟩,⟨Z1539,Z6608,Z1539,Z1539⟩,⟨Z2378,Z7638,Z2378,Z2378⟩⟩,⟨⟨(R (R Z272 u2 2) u38 38),Z3707,(R (R Z272 u2 2) u38 38),(R (R Z272 u2 2) u38 38)⟩,⟨Z924,Z5976,Z924,Z924⟩,⟨Z1759,Z6850,Z1759,Z1759⟩,(R Z2537 u117 117)⟩,⟨⟨(R u74 Z499 74),Z4136,(R u74 Z499 74),(R u74 Z499 74)⟩,⟨(R u85 Z1186 85),Z6132,(R u85 Z1186 85),(R u85 Z1186 85)⟩,⟨(R u37 Z1960 37),Z7059,(R u37 Z1960 37),(R u37 Z1960 37)⟩,(R u121 Z2931 121)⟩,⟨⟨(R Z665 u69 69),(R (R Z4764 u8 8) u120 120),(R Z665 u69 69),(R Z665 u69 69)⟩,⟨(R u91 Z1385 91),Z6360,(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨Z2188,Z7348,Z2188,Z2188⟩,(R u118 Z3202 118)⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3548,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z783,(R Z5420 u86 86),Z783,Z783⟩,⟨(R u27 Z1572 27),Z6733,(R u27 Z1572 27),(R u27 Z1572 27)⟩,⟨Z2407,Z7699,Z2407,Z2407⟩⟩,⟨⟨Z343,Z3750,Z343,Z343⟩,⟨(R u91 Z980 91),Z6005,(R u91 Z980 91),(R u91 Z980 91)⟩,⟨Z1817,Z6918,Z1817,Z1817⟩,(R u55 Z2606 55)⟩,⟨⟨(R u91 Z541 91),(R Z4332 u86 86),(R u91 Z541 91),(R u91 Z541 91)⟩,⟨(R Z1226 u8 8),Z6236,(R Z1226 u8 8),(R Z1226 u8 8)⟩,⟨Z2011,Z7089,Z2011,Z2011⟩,(R u57 Z2953 57)⟩,⟨⟨(R u74 Z698 74),(R (R (R Z4809 u8 8) u86 86) u120 120),(R u74 Z698 74),(R u74 Z698 74)⟩,⟨(R u27 Z1403 27),Z6451,(R u27 Z1403 27),(R u27 Z1403 27)⟩,⟨(R u108 Z2250 108),Z7405,(R u108 Z2250 108),(R u108 Z2250 108)⟩,(R u128 (R Z3313 u124 124) 128)⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3599,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z817,Z5535,Z817,Z817⟩,⟨(R Z1629 u64 64),Z6774,(R Z1629 u64 64),(R Z1629 u64 64)⟩,Z2437⟩,⟨⟨Z388,Z3835,Z388,Z388⟩,⟨(R u116 Z1025 116),Z6056,(R u116 Z1025 116),(R u116 Z1025 116)⟩,⟨(R u108 Z1855 108),Z6947,(R u108 Z1855 108),(R u108 Z1855 108)⟩,(R (R (R u116 Z2699 116) u120 120) u124 124)⟩,⟨⟨(R Z590 u44 44),Z4556,(R Z590 u44 44),(R Z590 u44 44)⟩,⟨(R u57 (R u27 Z1270 27) 57),Z6276,(R u57 (R u27 Z1270 27) 57),(R u57 (R u27 Z1270 27) 57)⟩,⟨(R u57 Z2067 57),Z7132,(R u57 Z2067 57),(R u57 Z2067 57)⟩,(R u121 (R u91 Z3041 91) 121)⟩,⟨⟨(R u74 Z714 74),(R Z4893 u8 8),(R u74 Z714 74),(R u74 Z714 74)⟩,⟨Z1476,Z6476,Z1476,Z1476⟩,⟨(R u37 Z2281 37),Z7448,(R u37 Z2281 37),(R u37 Z2281 37)⟩,Z3352⟩⟩,⟨⟨⟨Z177,Z3644,Z177,Z177⟩,⟨(R u85 (R u65 Z868 65) 85),Z5930,(R u85 (R u65 Z868 65) 85),(R u85 (R u65 Z868 65) 85)⟩,⟨(R u128 Z1651 128),Z6818,(R u128 Z1651 128),(R u128 Z1651 128)⟩,(R u128 Z2475 128)⟩,⟨⟨Z404,Z3876,Z404,Z404⟩,⟨(R (R (R u85 (R Z1093 u69 69) 85) u86 86) u117 117),Z6083,(R (R (R u85 (R Z1093 u69 69) 85) u86 86) u117 117),(R (R (R u85 (R Z1093 u69 69) 85) u86 86) u117 117)⟩,⟨(R u101 Z1894 101),Z6986,(R u101 Z1894 101),(R u101 Z1894 101)⟩,(R u55 Z2817 55)⟩,⟨⟨(R u108 Z610 108),(R Z4657 u120 120),(R u108 Z610 108),(R u108 Z610 108)⟩,⟨Z1355,Z6315,Z1355,Z1355⟩,⟨(R (R Z2141 u10 10) u44 44),Z7309,(R (R Z2141 u10 10) u44 44),(R (R Z2141 u10 10) u44 44)⟩,(R Z3155 u117 117)⟩,⟨⟨Z739,Z5078,Z739,Z739⟩,⟨Z1513,Z6536,Z1513,Z1513⟩,⟨Z2329,Z7516,Z2329,Z2329⟩,Z3401⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3475,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z766,(R Z5212 u86 86),Z766,Z766⟩,⟨(R Z1548 u86 86),Z6713,(R Z1548 u86 86),(R Z1548 u86 86)⟩,⟨Z2382,Z7647,Z2382,Z2382⟩⟩,⟨⟨(R (R Z297 u69 69) u86 86),Z3715,(R (R Z297 u69 69) u86 86),(R (R Z297 u69 69) u86 86)⟩,⟨Z933,Z5986,Z933,Z933⟩,⟨Z1763,Z6869,Z1763,Z1763⟩,(R (R Z2563 u52 52) u54 54)⟩,⟨⟨(R u74 Z506 74),Z4172,(R u74 Z506 74),(R u74 Z506 74)⟩,⟨Z1202,Z6137,Z1202,Z1202⟩,⟨(R u55 (R u37 Z1970 37) 55),Z7068,(R u55 (R u37 Z1970 37) 55),(R u55 (R u37 Z1970 37) 55)⟩,(R u121 Z2938 121)⟩,⟨⟨(R Z670 u69 69),(R (R Z4784 u8 8) u86 86),(R Z670 u69 69),(R Z670 u69 69)⟩,⟨(R u91 Z1390 91),Z6364,(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨(R Z2195 u44 44),Z7357,(R Z2195 u44 44),(R Z2195 u44 44)⟩,(R u55 Z3231 55)⟩⟩,⟨⟨⟨Z88,Z3570,Z88,Z88⟩,⟨Z796,(R Z5444 u86 86),Z796,Z796⟩,⟨(R u91 Z1586 91),Z6739,(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨Z2414,Z7718,Z2414,Z2414⟩⟩,⟨⟨(R Z348 u69 69),Z3757,(R Z348 u69 69),(R Z348 u69 69)⟩,⟨Z992,Z6011,Z992,Z992⟩,⟨Z1825,Z6923,Z1825,Z1825⟩,(R u116 Z2624 116)⟩,⟨⟨(R u91 Z550 91),Z4404,(R u91 Z550 91),(R u91 Z550 91)⟩,⟨Z1235,Z6248,Z1235,Z1235⟩,⟨(R (R Z2034 u8 8) u38 38),Z7109,(R (R Z2034 u8 8) u38 38),(R (R Z2034 u8 8) u38 38)⟩,(R u121 Z2978 121)⟩,⟨⟨(R u74 Z702 74),(R Z4815 u8 8),(R u74 Z702 74),(R u74 Z702 74)⟩,⟨(R u91 Z1423 91),Z6456,(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨(R u108 Z2260 108),Z7425,(R u108 Z2260 108),(R u108 Z2260 108)⟩,Z3317⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3614,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z823,(R Z5770 u120 120),Z823,Z823⟩,⟨(R u128 Z1636 128),Z6783,(R u128 Z1636 128),(R u128 Z1636 128)⟩,(R u108 Z2462 108)⟩,⟨⟨Z392,Z3841,Z392,Z392⟩,⟨Z1029,Z6063,Z1029,Z1029⟩,⟨(R u116 Z1860 116),Z6951,(R u116 Z1860 116),(R u116 Z1860 116)⟩,(R (R u118 (R Z2800 u117 117) 118) u120 120)⟩,⟨⟨(R u108 (R u74 Z595 74) 108),(R Z4576 u120 120),(R u108 (R u74 Z595 74) 108),(R u108 (R u74 Z595 74) 108)⟩,⟨(R u121 (R u91 Z1296 91) 121),Z6296,(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,⟨Z2086,Z7146,Z2086,Z2086⟩,(R u57 Z3106 57)⟩,⟨⟨Z721,(R Z4906 u86 86),Z721,Z721⟩,⟨(R u85 Z1487 85),Z6496,(R u85 Z1487 85),(R u85 Z1487 85)⟩,⟨(R u37 Z2291 37),Z7462,(R u37 Z2291 37),(R u37 Z2291 37)⟩,Z3372⟩⟩,⟨⟨⟨Z188,Z3651,Z188,Z188⟩,⟨Z887,Z5956,Z887,Z887⟩,⟨(R u37 (R u1 Z1672 1) 37),Z6823,(R u37 (R u1 Z1672 1) 37),(R u37 (R u1 Z1672 1) 37)⟩,(R u108 Z2479 108)⟩,⟨⟨(R u1 Z424 1),Z3885,(R u1 Z424 1),(R u1 Z424 1)⟩,⟨Z1109,Z6109,Z1109,Z1109⟩,⟨(R u101 Z1932 101),Z6995,(R u101 Z1932 101),(R u101 Z1932 101)⟩,(R u55 Z2827 55)⟩,⟨⟨Z622,(R Z4700 u124 124),Z622,Z622⟩,⟨(R u27 Z1368 27),Z6319,(R u27 Z1368 27),(R u27 Z1368 27)⟩,⟨(R u74 Z2150 74),Z7314,(R u74 Z2150 74),(R u74 Z2150 74)⟩,(R (R Z3180 u54 54) u64 64)⟩,⟨⟨Z747,(R Z5092 u86 86),Z747,Z747⟩,⟨Z1520,Z6547,Z1520,Z1520⟩,⟨Z2336,Z7525,Z2336,Z2336⟩,Z3432⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3441,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z753,Z5102,Z753,Z753⟩,⟨Z1526,Z6571,Z1526,Z1526⟩,⟨(R Z2350 u38 38),Z7540,(R Z2350 u38 38),(R Z2350 u38 38)⟩⟩,⟨⟨Z193,Z3670,Z193,Z193⟩,⟨Z901,Z5968,Z901,Z901⟩,⟨(R u101 (R u65 Z1703 65) 101),Z6833,(R u101 (R u65 Z1703 65) 101),(R u101 (R u65 Z1703 65) 101)⟩,(R u57 Z2493 57)⟩,⟨⟨(R u65 Z443 65),(R Z3996 u8 8),(R u65 Z443 65),(R u65 Z443 65)⟩,⟨(R u55 Z1167 55),Z6115,(R u55 Z1167 55),(R u55 Z1167 55)⟩,⟨(R u118 (R u101 Z1937 101) 118),Z7010,(R u118 (R u101 Z1937 101) 118),(R u118 (R u101 Z1937 101) 118)⟩,(R u57 Z2918 57)⟩,⟨⟨Z643,(R Z4744 u8 8),Z643,Z643⟩,⟨(R u91 Z1378 91),Z6329,(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨(R u108 (R u74 Z2158 74) 108),Z7335,(R u108 (R u74 Z2158 74) 108),(R u108 (R u74 Z2158 74) 108)⟩,(R u128 (R u118 Z3195 118) 128)⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3495,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z773,Z5228,Z773,Z773⟩,⟨(R u27 Z1558 27),Z6720,(R u27 Z1558 27),(R u27 Z1558 27)⟩,⟨Z2392,Z7662,Z2392,Z2392⟩⟩,⟨⟨(R Z323 u8 8),Z3724,(R Z323 u8 8),(R Z323 u8 8)⟩,⟨(R u27 Z945 27),Z5993,(R u27 Z945 27),(R u27 Z945 27)⟩,⟨Z1788,Z6890,Z1788,Z1788⟩,(R u118 (R u116 Z2579 116) 118)⟩,⟨⟨(R u74 Z511 74),Z4224,(R u74 Z511 74),(R u74 Z511 74)⟩,⟨Z1214,Z6146,Z1214,Z1214⟩,⟨(R u101 Z1985 101),Z7074,(R u101 Z1985 101),(R u101 Z1985 101)⟩,(R u121 Z2943 121)⟩,⟨⟨Z679,(R (R Z4799 u8 8) u86 86),Z679,Z679⟩,⟨(R u27 Z1395 27),Z6372,(R u27 Z1395 27),(R u27 Z1395 27)⟩,⟨(R u108 Z2203 108),Z7372,(R u108 Z2203 108),(R u108 Z2203 108)⟩,(R Z3263 u119 119)⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3578,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z805,(R Z5472 u86 86),Z805,Z805⟩,⟨(R u91 Z1597 91),Z6765,(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨Z2429,Z7743,Z2429,Z2429⟩⟩,⟨⟨Z381,Z3782,Z381,Z381⟩,⟨Z1006,Z6042,Z1006,Z1006⟩,⟨Z1848,Z6934,Z1848,Z1848⟩,(R u116 Z2683 116)⟩,⟨⟨Z560,Z4452,Z560,Z560⟩,⟨(R (R Z1251 u86 86) u120 120),Z6261,(R (R Z1251 u86 86) u120 120),(R (R Z1251 u86 86) u120 120)⟩,⟨(R Z2058 u120 120),Z7119,(R Z2058 u120 120),(R Z2058 u120 120)⟩,Z2999⟩,⟨⟨Z707,(R Z4861 u8 8),Z707,Z707⟩,⟨Z1447,Z6463,Z1447,Z1447⟩,⟨(R u108 Z2271 108),Z7435,(R u108 Z2271 108),(R u108 Z2271 108)⟩,Z3337⟩⟩,⟨⟨⟨(R (R Z162 u2 2) u8 8),Z3632,(R (R Z162 u2 2) u8 8),(R (R Z162 u2 2) u8 8)⟩,⟨Z828,Z5882,Z828,Z828⟩,⟨Z1644,Z6794,Z1644,Z1644⟩,(R u128 (R u108 Z2467 108) 128)⟩,⟨⟨Z397,Z3863,Z397,Z397⟩,⟨(R u116 Z1034 116),Z6069,(R u116 Z1034 116),(R u116 Z1034 116)⟩,⟨(R u37 Z1879 37),Z6973,(R u37 Z1879 37),(R u37 Z1879 37)⟩,(R u55 Z2807 55)⟩,⟨⟨(R u74 Z603 74),Z4604,(R u74 Z603 74),(R u74 Z603 74)⟩,⟨Z1344,Z6306,Z1344,Z1344⟩,⟨(R u121 Z2106 121),Z7296,(R u121 Z2106 121),(R u121 Z2106 121)⟩,(R u57 Z3118 57)⟩,⟨⟨Z729,(R Z4999 u124 124),Z729,Z729⟩,⟨Z1501,Z6504,Z1501,Z1501⟩,⟨(R u101 Z2311 101),Z7503,(R u101 Z2311 101),(R u101 Z2311 101)⟩,Z3380⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3449,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z758,(R Z5153 u120 120),Z758,Z758⟩,⟨Z1532,Z6581,Z1532,Z1532⟩,⟨(R Z2355 u38 38),Z7634,(R Z2355 u38 38),(R Z2355 u38 38)⟩⟩,⟨⟨Z247,Z3694,Z247,Z247⟩,⟨(R Z908 u2 2),Z5973,(R Z908 u2 2),(R Z908 u2 2)⟩,⟨(R (R Z1734 u2 2) u38 38),Z6842,(R (R Z1734 u2 2) u38 38),(R (R Z1734 u2 2) u38 38)⟩,(R u121 Z2516 121)⟩,⟨⟨(R u74 Z491 74),(R Z4048 u8 8),(R u74 Z491 74),(R u74 Z491 74)⟩,⟨(R u85 Z1177 85),Z6126,(R u85 Z1177 85),(R u85 Z1177 85)⟩,⟨(R u118 (R u101 Z1941 101) 118),Z7054,(R u118 (R u101 Z1941 101) 118),(R u118 (R u101 Z1941 101) 118)⟩,(R u57 Z2928 57)⟩,⟨⟨Z654,(R (R Z4753 u8 8) u86 86),Z654,Z654⟩,⟨(R u91 Z1382 91),Z6357,(R u91 Z1382 91),(R u91 Z1382 91)⟩,⟨(R u74 Z2163 74),Z7344,(R u74 Z2163 74),(R u74 Z2163 74)⟩,(R u128 (R u118 Z3199 118) 128)⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3545,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z777,(R Z5316 u86 86),Z777,Z777⟩,⟨(R u27 Z1566 27),Z6725,(R u27 Z1566 27),(R u27 Z1566 27)⟩,⟨Z2403,Z7691,Z2403,Z2403⟩⟩,⟨⟨Z334,Z3746,Z334,Z334⟩,⟨(R u91 Z973 91),Z5998,(R u91 Z973 91),(R u91 Z973 91)⟩,⟨Z1813,Z6895,Z1813,Z1813⟩,(R u118 Z2585 118)⟩,⟨⟨(R u27 Z524 27),(R Z4313 u86 86),(R u27 Z524 27),(R u27 Z524 27)⟩,⟨Z1223,Z6233,Z1223,Z1223⟩,⟨(R u101 Z1997 101),Z7084,(R u101 Z1997 101),(R u101 Z1997 101)⟩,(R u57 Z2950 57)⟩,⟨⟨Z686,(R (R Z4803 u8 8) u86 86),Z686,Z686⟩,⟨(R u27 Z1400 27),Z6381,(R u27 Z1400 27),(R u27 Z1400 27)⟩,⟨Z2211,Z7401,Z2211,Z2211⟩,(R u128 Z3306 128)⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3593,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z812,(R Z5493 u86 86),Z812,Z812⟩,⟨Z1620,Z6770,Z1620,Z1620⟩,⟨Z2433,Z7782,Z2433,Z2433⟩⟩,⟨⟨Z385,Z3824,Z385,Z385⟩,⟨(R u116 Z1019 116),Z6048,(R u116 Z1019 116),(R u116 Z1019 116)⟩,⟨(R u116 (R u108 Z1852 108) 116),Z6938,(R u116 (R u108 Z1852 108) 116),(R u116 (R u108 Z1852 108) 116)⟩,(R (R u116 Z2696 116) u120 120)⟩,⟨⟨(R (R Z587 u10 10) u44 44),Z4508,(R (R Z587 u10 10) u44 44),(R (R Z587 u10 10) u44 44)⟩,⟨(R u57 (R u27 Z1258 27) 57),Z6272,(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,⟨(R Z2062 u120 120),Z7128,(R Z2062 u120 120),(R Z2062 u120 120)⟩,(R u57 (R u27 Z3015 27) 57)⟩,⟨⟨Z711,(R (R Z4885 u8 8) u120 120),Z711,Z711⟩,⟨(R Z1469 u21 21),Z6472,(R Z1469 u21 21),(R Z1469 u21 21)⟩,⟨(R (R u108 Z2275 108) u124 124),Z7444,(R (R u108 Z2275 108) u124 124),(R (R u108 Z2275 108) u124 124)⟩,Z3343⟩⟩,⟨⟨⟨(R (R Z167 u2 2) u8 8),Z3639,(R (R Z167 u2 2) u8 8),(R (R Z167 u2 2) u8 8)⟩,⟨(R u65 Z859 65),Z5899,(R u65 Z859 65),(R u65 Z859 65)⟩,⟨(R u128 Z1648 128),Z6798,(R u128 Z1648 128),(R u128 Z1648 128)⟩,(R u108 Z2472 108)⟩,⟨⟨Z401,Z3873,Z401,Z401⟩,⟨(R (R u85 (R Z1089 u69 69) 85) u86 86),Z6078,(R (R u85 (R Z1089 u69 69) 85) u86 86),(R (R u85 (R Z1089 u69 69) 85) u86 86)⟩,⟨(R u101 Z1889 101),Z6982,(R u101 Z1889 101),(R u101 Z1889 101)⟩,(R u55 Z2813 55)⟩,⟨⟨(R u108 (R u74 Z607 74) 108),(R Z4636 u120 120),(R u108 (R u74 Z607 74) 108),(R u108 (R u74 Z607 74) 108)⟩,⟨(R u74 Z1350 74),Z6311,(R u74 Z1350 74),(R u74 Z1350 74)⟩,⟨Z2122,Z7301,Z2122,Z2122⟩,(R u121 Z3138 121)⟩,⟨⟨Z734,Z5068,Z734,Z734⟩,⟨Z1507,Z6514,Z1507,Z1507⟩,⟨(R u101 Z2320 101),Z7512,(R u101 Z2320 101),(R u101 Z2320 101)⟩,Z3386⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3469,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z763,Z5201,Z763,Z763⟩,⟨Z1542,Z6610,Z1542,Z1542⟩,⟨Z2379,Z7643,Z2379,Z2379⟩⟩,⟨⟨(R (R Z294 u69 69) u86 86),Z3708,(R (R Z294 u69 69) u86 86),(R (R Z294 u69 69) u86 86)⟩,⟨(R Z930 u86 86),Z5981,(R Z930 u86 86),(R Z930 u86 86)⟩,⟨Z1760,Z6851,Z1760,Z1760⟩,Z2541⟩,⟨⟨(R u74 Z501 74),Z4152,(R u74 Z501 74),(R u74 Z501 74)⟩,⟨(R u85 Z1188 85),Z6133,(R u85 Z1188 85),(R u85 Z1188 85)⟩,⟨(R u55 (R u37 Z1961 37) 55),Z7060,(R u55 (R u37 Z1961 37) 55),(R u55 (R u37 Z1961 37) 55)⟩,(R u121 Z2933 121)⟩,⟨⟨(R Z666 u69 69),(R (R Z4769 u8 8) u86 86),(R Z666 u69 69),(R Z666 u69 69)⟩,⟨(R u91 Z1387 91),Z6361,(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨(R Z2191 u44 44),Z7353,(R Z2191 u44 44),(R Z2191 u44 44)⟩,(R u118 Z3204 118)⟩⟩,⟨⟨⟨(R u74 (R u65 Z69 65) 74),Z3550,(R u74 (R u65 Z69 65) 74),(R u74 (R u65 Z69 65) 74)⟩,⟨Z784,(R Z5424 u86 86),Z784,Z784⟩,⟨(R u91 Z1580 91),Z6736,(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨Z2408,Z7700,Z2408,Z2408⟩⟩,⟨⟨Z345,Z3752,Z345,Z345⟩,⟨(R u91 Z982 91),Z6006,(R u91 Z982 91),(R u91 Z982 91)⟩,⟨Z1818,Z6920,Z1818,Z1818⟩,(R u55 Z2613 55)⟩,⟨⟨(R u91 Z544 91),(R (R Z4353 u86 86) u120 120),(R u91 Z544 91),(R u91 Z544 91)⟩,⟨(R Z1227 u8 8),Z6237,(R Z1227 u8 8),(R Z1227 u8 8)⟩,⟨Z2028,Z7090,Z2028,Z2028⟩,(R u57 Z2954 57)⟩,⟨⟨Z699,(R (R (R Z4810 u8 8) u86 86) u124 124),Z699,Z699⟩,⟨(R u27 Z1404 27),Z6452,(R u27 Z1404 27),(R u27 Z1404 27)⟩,⟨(R u108 Z2251 108),Z7406,(R u108 Z2251 108),(R u108 Z2251 108)⟩,(R u128 (R Z3314 u120 120) 128)⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3602,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z818,(R Z5568 u120 120),Z818,Z818⟩,⟨(R Z1631 u64 64),Z6779,(R Z1631 u64 64),(R Z1631 u64 64)⟩,Z2439⟩,⟨⟨Z389,Z3837,Z389,Z389⟩,⟨Z1026,Z6060,Z1026,Z1026⟩,⟨(R u116 Z1856 116),Z6948,(R u116 Z1856 116),(R u116 Z1856 116)⟩,(R u55 (R u37 Z2712 37) 55)⟩,⟨⟨(R (R Z591 u10 10) u44 44),Z4560,(R (R Z591 u10 10) u44 44),(R (R Z591 u10 10) u44 44)⟩,⟨(R u121 (R u91 Z1284 91) 121),Z6293,(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,⟨(R u57 Z2074 57),Z7137,(R u57 Z2074 57),(R u57 Z2074 57)⟩,(R (R (R Z3073 u44 44) u52 52) u64 64)⟩,⟨⟨(R u74 Z715 74),(R (R Z4894 u8 8) u120 120),(R u74 Z715 74),(R u74 Z715 74)⟩,⟨(R u85 Z1481 85),Z6493,(R u85 Z1481 85),(R u85 Z1481 85)⟩,⟨(R u37 Z2284 37),Z7453,(R u37 Z2284 37),(R u37 Z2284 37)⟩,Z3353⟩⟩,⟨⟨⟨Z179,Z3645,Z179,Z179⟩,⟨(R u85 (R u65 Z875 65) 85),Z5934,(R u85 (R u65 Z875 65) 85),(R u85 (R u65 Z875 65) 85)⟩,⟨(R u128 Z1652 128),Z6819,(R u128 Z1652 128),(R u128 Z1652 128)⟩,Z2476⟩,⟨⟨Z405,Z3879,Z405,Z405⟩,⟨(R (R u85 (R Z1094 u69 69) 85) u117 117),Z6084,(R (R u85 (R Z1094 u69 69) 85) u117 117),(R (R u85 (R Z1094 u69 69) 85) u117 117)⟩,⟨(R u101 Z1895 101),Z6987,(R u101 Z1895 101),(R u101 Z1895 101)⟩,(R u55 Z2819 55)⟩,⟨⟨(R u108 Z611 108),Z4668,(R u108 Z611 108),(R u108 Z611 108)⟩,⟨(R u27 Z1362 27),Z6316,(R u27 Z1362 27),(R u27 Z1362 27)⟩,⟨(R u108 Z2144 108),Z7310,(R u108 Z2144 108),(R u108 Z2144 108)⟩,Z3158⟩,⟨⟨Z742,(R Z5088 u86 86),Z742,Z742⟩,⟨Z1515,Z6538,Z1515,Z1515⟩,⟨Z2330,Z7517,Z2330,Z2330⟩,Z3403⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3483,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z768,(R Z5213 u86 86),Z768,Z768⟩,⟨(R Z1550 u86 86),Z6715,(R Z1550 u86 86),(R Z1550 u86 86)⟩,⟨Z2383,Z7652,Z2383,Z2383⟩⟩,⟨⟨(R (R Z298 u69 69) u86 86),Z3716,(R (R Z298 u69 69) u86 86),(R (R Z298 u69 69) u86 86)⟩,⟨(R Z934 u86 86),Z5988,(R Z934 u86 86),(R Z934 u86 86)⟩,⟨Z1765,Z6885,Z1765,Z1765⟩,(R u118 (R u116 Z2568 116) 118)⟩,⟨⟨(R u74 Z507 74),(R Z4176 u120 120),(R u74 Z507 74),(R u74 Z507 74)⟩,⟨Z1205,Z6138,Z1205,Z1205⟩,⟨(R u37 Z1971 37),Z7070,(R u37 Z1971 37),(R u37 Z1971 37)⟩,(R u121 Z2939 121)⟩,⟨⟨Z671,(R Z4785 u8 8),Z671,Z671⟩,⟨(R u91 Z1391 91),Z6365,(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨(R u108 Z2197 108),Z7362,(R u108 Z2197 108),(R u108 Z2197 108)⟩,(R Z3234 u64 64)⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3572,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R Z798 u8 8),(R (R Z5450 u86 86) u120 120),(R Z798 u8 8),(R Z798 u8 8)⟩,⟨(R u91 Z1590 91),Z6740,(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨Z2415,Z7733,Z2415,Z2415⟩⟩,⟨⟨(R Z349 u69 69),Z3763,(R Z349 u69 69),(R Z349 u69 69)⟩,⟨Z995,Z6012,Z995,Z995⟩,⟨Z1831,Z6924,Z1831,Z1831⟩,(R u116 Z2630 116)⟩,⟨⟨(R u91 Z554 91),(R Z4408 u120 120),(R u91 Z554 91),(R u91 Z554 91)⟩,⟨Z1244,Z6249,Z1244,Z1244⟩,⟨(R (R Z2035 u8 8) u38 38),Z7110,(R (R Z2035 u8 8) u38 38),(R (R Z2035 u8 8) u38 38)⟩,(R u121 Z2979 121)⟩,⟨⟨(R u74 Z703 74),(R (R Z4822 u8 8) u120 120),(R u74 Z703 74),(R u74 Z703 74)⟩,⟨(R u91 Z1425 91),Z6457,(R u91 Z1425 91),(R u91 Z1425 91)⟩,⟨(R u108 Z2262 108),Z7426,(R u108 Z2262 108),(R u108 Z2262 108)⟩,Z3319⟩⟩,⟨⟨⟨Z139,Z3615,Z139,Z139⟩,⟨Z824,(R Z5819 u120 120),Z824,Z824⟩,⟨Z1640,Z6784,Z1640,Z1640⟩,Z2463⟩,⟨⟨Z393,Z3854,Z393,Z393⟩,⟨(R u116 Z1030 116),Z6064,(R u116 Z1030 116),(R u116 Z1030 116)⟩,⟨(R u116 (R u108 Z1861 108) 116),Z6953,(R u116 (R u108 Z1861 108) 116),(R u116 (R u108 Z1861 108) 116)⟩,(R (R u118 (R (R Z2801 u86 86) u117 117) 118) u120 120)⟩,⟨⟨Z596,(R Z4580 u124 124),Z596,Z596⟩,⟨Z1307,Z6301,Z1307,Z1307⟩,⟨(R u121 Z2093 121),Z7147,(R u121 Z2093 121),(R u121 Z2093 121)⟩,(R u57 Z3110 57)⟩,⟨⟨Z724,(R Z4922 u86 86),Z724,Z724⟩,⟨(R u85 Z1488 85),Z6497,(R u85 Z1488 85),(R u85 Z1488 85)⟩,⟨(R u37 Z2296 37),Z7463,(R u37 Z2296 37),(R u37 Z2296 37)⟩,Z3373⟩⟩,⟨⟨⟨Z189,Z3653,Z189,Z189⟩,⟨Z890,Z5957,Z890,Z890⟩,⟨(R u37 (R u1 Z1677 1) 37),Z6824,(R u37 (R u1 Z1677 1) 37),(R u37 (R u1 Z1677 1) 37)⟩,(R u128 (R u108 Z2480 108) 128)⟩,⟨⟨(R Z429 u10 10),Z3954,(R Z429 u10 10),(R Z429 u10 10)⟩,⟨Z1112,Z6110,Z1112,Z1112⟩,⟨(R u101 Z1933 101),Z6996,(R u101 Z1933 101),(R u101 Z1933 101)⟩,(R u55 Z2829 55)⟩,⟨⟨Z630,Z4704,Z630,Z630⟩,⟨(R u27 Z1369 27),Z6320,(R u27 Z1369 27),(R u27 Z1369 27)⟩,⟨(R u108 Z2154 108),Z7315,(R u108 Z2154 108),(R u108 Z2154 108)⟩,(R u128 (R u118 Z3186 118) 128)⟩,⟨⟨Z749,(R Z5095 u86 86),Z749,Z749⟩,⟨Z1521,Z6548,Z1521,Z1521⟩,⟨Z2341,Z7526,Z2341,Z2341⟩,Z3433⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z3443,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z754,Z5114,Z754,Z754⟩,⟨Z1527,Z6572,Z1527,Z1527⟩,⟨(R Z2351 u38 38),Z7541,(R Z2351 u38 38),(R Z2351 u38 38)⟩⟩,⟨⟨(R u37 (R u1 Z201 1) 37),Z3689,(R u37 (R u1 Z201 1) 37),(R u37 (R u1 Z201 1) 37)⟩,⟨(R Z904 u2 2),Z5969,(R Z904 u2 2),(R Z904 u2 2)⟩,⟨(R u101 (R u65 Z1704 65) 101),Z6834,(R u101 (R u65 Z1704 65) 101),(R u101 (R u65 Z1704 65) 101)⟩,(R u57 Z2497 57)⟩,⟨⟨(R u65 Z447 65),(R Z4009 u8 8),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u55 Z1168 55),Z6116,(R u55 Z1168 55),(R u55 Z1168 55)⟩,⟨(R u101 Z1938 101),Z7011,(R u101 Z1938 101),(R u101 Z1938 101)⟩,(R u57 Z2921 57)⟩,⟨⟨Z644,(R (R Z4747 u8 8) u120 120),Z644,Z644⟩,⟨(R u91 Z1379 91),Z6332,(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨(R u108 (R u74 Z2159 74) 108),Z7337,(R u108 (R u74 Z2159 74) 108),(R u108 (R u74 Z2159 74) 108)⟩,(R u128 Z3196 128)⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3508,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z774,Z5261,Z774,Z774⟩,⟨(R u27 Z1559 27),Z6721,(R u27 Z1559 27),(R u27 Z1559 27)⟩,⟨Z2394,Z7673,Z2394,Z2394⟩⟩,⟨⟨(R Z324 u8 8),Z3742,(R Z324 u8 8),(R Z324 u8 8)⟩,⟨(R u27 Z951 27),Z5994,(R u27 Z951 27),(R u27 Z951 27)⟩,⟨Z1789,Z6891,Z1789,Z1789⟩,(R u118 (R u116 Z2580 116) 118)⟩,⟨⟨(R u27 Z515 27),Z4228,(R u27 Z515 27),(R u27 Z515 27)⟩,⟨Z1216,Z6148,Z1216,Z1216⟩,⟨(R u101 Z1986 101),Z7076,(R u101 Z1986 101),(R u101 Z1986 101)⟩,(R u121 Z2945 121)⟩,⟨⟨Z680,(R (R Z4800 u8 8) u86 86),Z680,Z680⟩,⟨(R u27 Z1397 27),Z6377,(R u27 Z1397 27),(R u27 Z1397 27)⟩,⟨(R u108 Z2205 108),Z7383,(R u108 Z2205 108),(R u108 Z2205 108)⟩,(R u128 Z3293 128)⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3579,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z806,(R Z5481 u86 86),Z806,Z806⟩,⟨(R u91 Z1598 91),Z6767,(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨Z2430,Z7754,Z2430,Z2430⟩⟩,⟨⟨Z382,Z3783,Z382,Z382⟩,⟨(R Z1011 u52 52),Z6044,(R Z1011 u52 52),(R Z1011 u52 52)⟩,⟨(R u108 Z1849 108),Z6935,(R u108 Z1849 108),(R u108 Z1849 108)⟩,(R u116 Z2689 116)⟩,⟨⟨Z565,Z4464,Z565,Z565⟩,⟨(R Z1252 u120 120),Z6262,(R Z1252 u120 120),(R Z1252 u120 120)⟩,⟨Z2059,Z7120,Z2059,Z2059⟩,(R u57 (R u27 Z3003 27) 57)⟩,⟨⟨(R u74 Z708 74),(R (R Z4864 u8 8) u120 120),(R u74 Z708 74),(R u74 Z708 74)⟩,⟨Z1450,Z6464,Z1450,Z1450⟩,⟨(R (R u108 Z2272 108) u124 124),Z7436,(R (R u108 Z2272 108) u124 124),(R (R u108 Z2272 108) u124 124)⟩,Z3339⟩⟩,⟨⟨⟨(R (R Z163 u2 2) u8 8),Z3633,(R (R Z163 u2 2) u8 8),(R (R Z163 u2 2) u8 8)⟩,⟨Z829,Z5890,Z829,Z829⟩,⟨(R u128 Z1645 128),Z6795,(R u128 Z1645 128),(R u128 Z1645 128)⟩,(R u108 Z2468 108)⟩,⟨⟨Z398,Z3864,Z398,Z398⟩,⟨(R u116 Z1035 116),Z6070,(R u116 Z1035 116),(R u116 Z1035 116)⟩,⟨(R u37 Z1880 37),Z6974,(R u37 Z1880 37),(R u37 Z1880 37)⟩,(R u55 Z2808 55)⟩,⟨⟨(R u108 (R u74 Z604 74) 108),Z4616,(R u108 (R u74 Z604 74) 108),(R u108 (R u74 Z604 74) 108)⟩,⟨(R u74 Z1345 74),Z6307,(R u74 Z1345 74),(R u74 Z1345 74)⟩,⟨(R u121 Z2109 121),Z7297,(R u121 Z2109 121),(R u121 Z2109 121)⟩,(R u57 Z3123 57)⟩,⟨⟨Z731,(R (R Z5051 u120 120) u124 124),Z731,Z731⟩,⟨Z1502,Z6509,Z1502,Z1502⟩,⟨(R u101 Z2313 101),Z7504,(R u101 Z2313 101),(R u101 Z2313 101)⟩,Z3382⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z3460,(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,⟨Z759,Z5156,Z759,Z759⟩,⟨Z1533,Z6605,Z1533,Z1533⟩,⟨Z2376,Z7635,Z2376,Z2376⟩⟩,⟨⟨(R (R (R Z269 u2 2) u8 8) u38 38),Z3696,(R (R (R Z269 u2 2) u8 8) u38 38),(R (R (R Z269 u2 2) u8 8) u38 38)⟩,⟨(R Z909 u2 2),Z5974,(R Z909 u2 2),(R Z909 u2 2)⟩,⟨(R (R Z1735 u2 2) u38 38),Z6843,(R (R Z1735 u2 2) u38 38),(R (R Z1735 u2 2) u38 38)⟩,(R u121 Z2523 121)⟩,⟨⟨(R u74 Z495 74),Z4084,(R u74 Z495 74),(R u74 Z495 74)⟩,⟨Z1180,Z6128,Z1180,Z1180⟩,⟨Z1958,Z7057,Z1958,Z1958⟩,(R u57 Z2929 57)⟩,⟨⟨Z656,(R Z4756 u8 8),Z656,Z656⟩,⟨(R u91 Z1383 91),Z6358,(R u91 Z1383 91),(R u91 Z1383 91)⟩,⟨Z2170,Z7345,Z2170,Z2170⟩,(R u128 Z3200 128)⟩⟩,⟨⟨⟨(R u74 (R u65 Z66 65) 74),Z3546,(R u74 (R u65 Z66 65) 74),(R u74 (R u65 Z66 65) 74)⟩,⟨Z778,Z5342,Z778,Z778⟩,⟨(R u27 Z1570 27),Z6726,(R u27 Z1570 27),(R u27 Z1570 27)⟩,⟨Z2404,Z7692,Z2404,Z2404⟩⟩,⟨⟨Z335,Z3747,Z335,Z335⟩,⟨(R u91 Z977 91),Z5999,(R u91 Z977 91),(R u91 Z977 91)⟩,⟨Z1814,Z6896,Z1814,Z1814⟩,(R u118 Z2586 118)⟩,⟨⟨(R u27 Z528 27),(R Z4320 u86 86),(R u27 Z528 27),(R u27 Z528 27)⟩,⟨(R Z1224 u8 8),Z6234,(R Z1224 u8 8),(R Z1224 u8 8)⟩,⟨(R u101 Z1999 101),Z7085,(R u101 Z1999 101),(R u101 Z1999 101)⟩,(R u57 Z2951 57)⟩,⟨⟨Z687,(R (R Z4806 u8 8) u86 86),Z687,Z687⟩,⟨(R u27 Z1401 27),Z6449,(R u27 Z1401 27),(R u27 Z1401 27)⟩,⟨Z2214,Z7402,Z2214,Z2214⟩,(R u128 (R (R Z3311 u120 120) u124 124) 128)⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3596,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z814,(R (R Z5505 u86 86) u120 120),Z814,Z814⟩,⟨Z1627,Z6771,Z1627,Z1627⟩,⟨Z2434,Z7803,Z2434,Z2434⟩⟩,⟨⟨Z386,Z3830,Z386,Z386⟩,⟨Z1021,Z6053,Z1021,Z1021⟩,⟨(R u108 Z1853 108),Z6940,(R u108 Z1853 108),(R u108 Z1853 108)⟩,(R (R u116 Z2697 116) u124 124)⟩,⟨⟨(R (R Z588 u10 10) u44 44),Z4516,(R (R Z588 u10 10) u44 44),(R (R Z588 u10 10) u44 44)⟩,⟨(R u57 (R u27 Z1267 27) 57),Z6273,(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,⟨(R Z2063 u120 120),Z7129,(R Z2063 u120 120),(R Z2063 u120 120)⟩,(R u121 (R u91 Z3038 91) 121)⟩,⟨⟨Z712,(R (R Z4886 u8 8) u124 124),Z712,Z712⟩,⟨(R Z1473 u21 21),Z6473,(R Z1473 u21 21),(R Z1473 u21 21)⟩,⟨Z2276,Z7445,Z2276,Z2276⟩,Z3347⟩⟩,⟨⟨⟨Z173,Z3641,Z173,Z173⟩,⟨(R u85 (R u65 Z862 65) 85),Z5906,(R u85 (R u65 Z862 65) 85),(R u85 (R u65 Z862 65) 85)⟩,⟨Z1649,Z6800,Z1649,Z1649⟩,(R u128 (R u108 Z2473 108) 128)⟩,⟨⟨Z402,Z3874,Z402,Z402⟩,⟨(R (R (R u85 (R Z1091 u69 69) 85) u86 86) u117 117),Z6080,(R (R (R u85 (R Z1091 u69 69) 85) u86 86) u117 117),(R (R (R u85 (R Z1091 u69 69) 85) u86 86) u117 117)⟩,⟨(R u101 Z1890 101),Z6983,(R u101 Z1890 101),(R u101 Z1890 101)⟩,(R u55 Z2815 55)⟩,⟨⟨Z608,Z4648,Z608,Z608⟩,⟨(R u74 Z1352 74),Z6312,(R u74 Z1352 74),(R u74 Z1352 74)⟩,⟨Z2134,Z7302,Z2134,Z2134⟩,(R u121 Z3144 121)⟩,⟨⟨Z735,(R Z5069 u120 120),Z735,Z735⟩,⟨Z1509,Z6515,Z1509,Z1509⟩,⟨(R u101 Z2322 101),Z7513,(R u101 Z2322 101),(R u101 Z2322 101)⟩,Z3388⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3470,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z764,(R Z5208 u86 86),Z764,Z764⟩,⟨Z1545,Z6612,Z1545,Z1545⟩,⟨Z2380,Z7644,Z2380,Z2380⟩⟩,⟨⟨(R Z295 u69 69),Z3712,(R Z295 u69 69),(R Z295 u69 69)⟩,⟨(R Z931 u86 86),Z5984,(R Z931 u86 86),(R Z931 u86 86)⟩,⟨Z1761,Z6857,Z1761,Z1761⟩,Z2551⟩,⟨⟨(R u74 Z502 74),Z4156,(R u74 Z502 74),(R u74 Z502 74)⟩,⟨(R Z1199 u119 119),Z6134,(R Z1199 u119 119),(R Z1199 u119 119)⟩,⟨(R u37 Z1962 37),Z7062,(R u37 Z1962 37),(R u37 Z1962 37)⟩,(R u121 Z2935 121)⟩,⟨⟨(R Z668 u69 69),(R Z4777 u8 8),(R Z668 u69 69),(R Z668 u69 69)⟩,⟨(R u91 Z1388 91),Z6362,(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨(R Z2193 u44 44),Z7354,(R Z2193 u44 44),(R Z2193 u44 44)⟩,Z3211⟩⟩,⟨⟨⟨(R u74 (R u65 Z70 65) 74),Z3563,(R u74 (R u65 Z70 65) 74),(R u74 (R u65 Z70 65) 74)⟩,⟨Z787,(R (R Z5427 u86 86) u120 120),Z787,Z787⟩,⟨(R u91 Z1584 91),Z6737,(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨Z2409,Z7706,Z2409,Z2409⟩⟩,⟨⟨Z346,Z3754,Z346,Z346⟩,⟨Z989,Z6008,Z989,Z989⟩,⟨Z1819,Z6921,Z1819,Z1819⟩,(R Z2618 u52 52)⟩,⟨⟨(R u91 Z546 91),(R Z4364 u86 86),(R u91 Z546 91),(R u91 Z546 91)⟩,⟨Z1232,Z6245,Z1232,Z1232⟩,⟨(R Z2032 u38 38),Z7107,(R Z2032 u38 38),(R Z2032 u38 38)⟩,(R u57 Z2956 57)⟩,⟨⟨Z700,(R (R Z4811 u8 8) u86 86),Z700,Z700⟩,⟨(R u91 Z1421 91),Z6453,(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨(R u108 Z2254 108),Z7423,(R u108 Z2254 108),(R u108 Z2254 108)⟩,(R u128 (R (R Z3315 u120 120) u124 124) 128)⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3603,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z820,(R Z5585 u124 124),Z820,Z820⟩,⟨Z1634,Z6781,Z1634,Z1634⟩,Z2444⟩,⟨⟨Z390,Z3839,Z390,Z390⟩,⟨Z1027,Z6061,Z1027,Z1027⟩,⟨(R u116 (R u108 Z1858 108) 116),Z6949,(R u116 (R u108 Z1858 108) 116),(R u116 (R u108 Z1858 108) 116)⟩,(R u55 (R u37 Z2714 37) 55)⟩,⟨⟨(R u74 Z592 74),Z4561,(R u74 Z592 74),(R u74 Z592 74)⟩,⟨(R u121 (R u91 Z1293 91) 121),Z6294,(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,⟨(R u57 Z2076 57),Z7139,(R u57 Z2076 57),(R u57 Z2076 57)⟩,(R (R Z3076 u44 44) u52 52)⟩,⟨⟨(R u74 Z716 74),(R (R (R Z4898 u8 8) u120 120) u124 124),(R u74 Z716 74),(R u74 Z716 74)⟩,⟨(R u85 Z1482 85),Z6494,(R u85 Z1482 85),(R u85 Z1482 85)⟩,⟨(R u37 Z2285 37),Z7455,(R u37 Z2285 37),(R u37 Z2285 37)⟩,Z3357⟩⟩,⟨⟨⟨Z184,Z3647,Z184,Z184⟩,⟨Z883,Z5953,Z883,Z883⟩,⟨Z1653,Z6820,Z1653,Z1653⟩,(R u128 Z2477 128)⟩,⟨⟨Z406,Z3880,Z406,Z406⟩,⟨Z1106,Z6105,Z1106,Z1106⟩,⟨(R u101 Z1898 101),Z6992,(R u101 Z1898 101),(R u101 Z1898 101)⟩,(R u55 Z2821 55)⟩,⟨⟨Z618,Z4672,Z618,Z618⟩,⟨(R u27 Z1365 27),Z6317,(R u27 Z1365 27),(R u27 Z1365 27)⟩,⟨(R u108 Z2145 108),Z7311,(R u108 Z2145 108),(R u108 Z2145 108)⟩,Z3168⟩,⟨⟨Z744,(R Z5089 u86 86),Z744,Z744⟩,⟨Z1516,Z6540,Z1516,Z1516⟩,⟨Z2333,Z7522,Z2333,Z2333⟩,Z3408⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3488,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z770,(R Z5214 u86 86),Z770,Z770⟩,⟨(R Z1552 u86 86),Z6716,(R Z1552 u86 86),(R Z1552 u86 86)⟩,⟨Z2386,Z7654,Z2386,Z2386⟩⟩,⟨⟨Z300,Z3718,Z300,Z300⟩,⟨(R Z935 u86 86),Z5990,(R Z935 u86 86),(R Z935 u86 86)⟩,⟨Z1773,Z6886,Z1773,Z1773⟩,(R u118 Z2573 118)⟩,⟨⟨(R u74 Z508 74),Z4184,(R u74 Z508 74),(R u74 Z508 74)⟩,⟨Z1206,Z6139,Z1206,Z1206⟩,⟨(R u55 (R u37 Z1972 37) 55),Z7071,(R u55 (R u37 Z1972 37) 55),(R u55 (R u37 Z1972 37) 55)⟩,(R u121 Z2940 121)⟩,⟨⟨Z673,(R Z4786 u8 8),Z673,Z673⟩,⟨(R u91 Z1392 91),Z6368,(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨(R u108 Z2198 108),Z7364,(R u108 Z2198 108),(R u108 Z2198 108)⟩,(R u128 Z3240 128)⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3574,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R Z799 u8 8),(R Z5454 u86 86),(R Z799 u8 8),(R Z799 u8 8)⟩,⟨(R u91 Z1591 91),Z6742,(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨Z2420,Z7735,Z2420,Z2420⟩⟩,⟨⟨(R Z350 u69 69),Z3775,(R Z350 u69 69),(R Z350 u69 69)⟩,⟨Z1000,Z6029,Z1000,Z1000⟩,⟨(R (R Z1842 u44 44) u52 52),Z6926,(R (R Z1842 u44 44) u52 52),(R (R Z1842 u44 44) u52 52)⟩,(R Z2646 u119 119)⟩,⟨⟨(R u91 Z555 91),Z4420,(R u91 Z555 91),(R u91 Z555 91)⟩,⟨(R Z1248 u86 86),Z6250,(R Z1248 u86 86),(R Z1248 u86 86)⟩,⟨(R (R Z2037 u8 8) u38 38),Z7112,(R (R Z2037 u8 8) u38 38),(R (R Z2037 u8 8) u38 38)⟩,(R u121 Z2980 121)⟩,⟨⟨(R u74 Z704 74),(R Z4828 u8 8),(R u74 Z704 74),(R u74 Z704 74)⟩,⟨(R u91 Z1426 91),Z6459,(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨(R u108 Z2264 108),Z7428,(R u108 Z2264 108),(R u108 Z2264 108)⟩,Z3321⟩⟩,⟨⟨⟨Z141,Z3616,Z141,Z141⟩,⟨Z825,(R Z5849 u120 120),Z825,Z825⟩,⟨(R u128 Z1641 128),Z6785,(R u128 Z1641 128),(R u128 Z1641 128)⟩,(R u128 Z2464 128)⟩,⟨⟨Z394,Z3858,Z394,Z394⟩,⟨(R u116 Z1031 116),Z6065,(R u116 Z1031 116),(R u116 Z1031 116)⟩,⟨(R u108 Z1862 108),Z6954,(R u108 Z1862 108),(R u108 Z1862 108)⟩,(R (R u118 (R (R Z2802 u86 86) u117 117) 118) u120 120)⟩,⟨⟨(R u108 Z598 108),Z4584,(R u108 Z598 108),(R u108 Z598 108)⟩,⟨Z1318,Z6303,Z1318,Z1318⟩,⟨(R u121 Z2096 121),Z7158,(R u121 Z2096 121),(R u121 Z2096 121)⟩,(R u57 Z3112 57)⟩,⟨⟨Z726,Z4926,Z726,Z726⟩,⟨(R u85 Z1493 85),Z6501,(R u85 Z1493 85),(R u85 Z1493 85)⟩,⟨(R u101 Z2304 101),Z7474,(R u101 Z2304 101),(R u101 Z2304 101)⟩,Z3375⟩⟩,⟨⟨⟨Z190,Z3661,Z190,Z190⟩,⟨Z894,Z5959,Z894,Z894⟩,⟨(R u37 (R u1 Z1678 1) 37),Z6829,(R u37 (R u1 Z1678 1) 37),(R u37 (R u1 Z1678 1) 37)⟩,(R u128 Z2481 128)⟩,⟨⟨(R u74 (R u65 Z434 65) 74),(R Z3983 u8 8),(R u74 (R u65 Z434 65) 74),(R u74 (R u65 Z434 65) 74)⟩,⟨(R (R Z1117 u21 21) u54 54),Z6112,(R (R Z1117 u21 21) u54 54),(R (R Z1117 u21 21) u54 54)⟩,⟨(R u118 (R u101 Z1934 101) 118),Z7001,(R u118 (R u101 Z1934 101) 118),(R u118 (R u101 Z1934 101) 118)⟩,(R u55 Z2830 55)⟩,⟨⟨Z639,Z4708,Z639,Z639⟩,⟨(R u27 Z1372 27),Z6325,(R u27 Z1372 27),(R u27 Z1372 27)⟩,⟨(R u108 Z2155 108),Z7332,(R u108 Z2155 108),(R u108 Z2155 108)⟩,(R u128 Z3188 128)⟩,⟨⟨Z750,(R Z5097 u86 86),Z750,Z750⟩,⟨Z1523,Z6552,Z1523,Z1523⟩,⟨Z2342,Z7531,Z2342,Z2342⟩,Z3434⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z3445,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z755,(R Z5123 u120 120),Z755,Z755⟩,⟨Z1529,Z6577,Z1529,Z1529⟩,⟨(R Z2353 u38 38),Z7552,(R Z2353 u38 38),(R Z2353 u38 38)⟩⟩,⟨⟨(R u37 (R u1 Z207 1) 37),Z3690,(R u37 (R u1 Z207 1) 37),(R u37 (R u1 Z207 1) 37)⟩,⟨(R Z906 u2 2),Z5971,(R Z906 u2 2),(R Z906 u2 2)⟩,⟨Z1712,Z6839,Z1712,Z1712⟩,(R u57 Z2499 57)⟩,⟨⟨(R u65 Z450 65),(R Z4032 u8 8),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R u85 Z1175 85),Z6121,(R u85 Z1175 85),(R u85 Z1175 85)⟩,⟨(R u118 (R u101 Z1939 101) 118),Z7022,(R u118 (R u101 Z1939 101) 118),(R u118 (R u101 Z1939 101) 118)⟩,(R u57 Z2924 57)⟩,⟨⟨Z647,(R Z4751 u8 8),Z647,Z647⟩,⟨(R u91 Z1380 91),Z6353,(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨(R u74 Z2161 74),Z7338,(R u74 Z2161 74),(R u74 Z2161 74)⟩,(R u128 Z3197 128)⟩⟩,⟨⟨⟨(R u74 (R u65 Z63 65) 74),Z3509,(R u74 (R u65 Z63 65) 74),(R u74 (R u65 Z63 65) 74)⟩,⟨Z775,(R Z5288 u120 120),Z775,Z775⟩,⟨(R u27 Z1560 27),Z6722,(R u27 Z1560 27),(R u27 Z1560 27)⟩,⟨Z2395,Z7688,Z2395,Z2395⟩⟩,⟨⟨Z326,Z3743,Z326,Z326⟩,⟨(R u91 Z967 91),Z5996,(R u91 Z967 91),(R u91 Z967 91)⟩,⟨Z1791,Z6892,Z1791,Z1791⟩,(R u116 Z2583 116)⟩,⟨⟨(R u27 Z518 27),Z4252,(R u27 Z518 27),(R u27 Z518 27)⟩,⟨Z1219,Z6149,Z1219,Z1219⟩,⟨(R u101 Z1988 101),Z7077,(R u101 Z1988 101),(R u101 Z1988 101)⟩,(R u57 Z2947 57)⟩,⟨⟨Z681,(R (R Z4801 u8 8) u86 86),Z681,Z681⟩,⟨(R u27 Z1398 27),Z6379,(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨Z2207,Z7399,Z2207,Z2207⟩,(R u128 Z3294 128)⟩⟩,⟨⟨⟨Z113,Z3589,Z113,Z113⟩,⟨Z809,(R (R Z5485 u86 86) u124 124),Z809,Z809⟩,⟨Z1606,Z6768,Z1606,Z1606⟩,⟨Z2431,Z7770,Z2431,Z2431⟩⟩,⟨⟨Z383,Z3792,Z383,Z383⟩,⟨Z1016,Z6045,Z1016,Z1016⟩,⟨(R u116 Z1850 116),Z6936,(R u116 Z1850 116),(R u116 Z1850 116)⟩,(R (R (R u116 Z2694 116) u120 120) u124 124)⟩,⟨⟨Z570,Z4476,Z570,Z570⟩,⟨(R (R Z1253 u86 86) u120 120),Z6264,(R (R Z1253 u86 86) u120 120),(R (R Z1253 u86 86) u120 120)⟩,⟨(R Z2060 u120 120),Z7122,(R Z2060 u120 120),(R Z2060 u120 120)⟩,(R u57 (R u27 Z3012 27) 57)⟩,⟨⟨(R u74 Z709 74),(R (R Z4865 u8 8) u124 124),(R u74 Z709 74),(R u74 Z709 74)⟩,⟨Z1457,Z6469,Z1457,Z1457⟩,⟨(R (R u108 Z2273 108) u124 124),Z7438,(R (R u108 Z2273 108) u124 124),(R (R u108 Z2273 108) u124 124)⟩,Z3340⟩⟩,⟨⟨⟨(R (R Z164 u2 2) u8 8),Z3635,(R (R Z164 u2 2) u8 8),(R (R Z164 u2 2) u8 8)⟩,⟨Z830,Z5894,Z830,Z830⟩,⟨Z1646,Z6796,Z1646,Z1646⟩,Z2470⟩,⟨⟨Z399,Z3866,Z399,Z399⟩,⟨Z1036,Z6071,Z1036,Z1036⟩,⟨(R u37 Z1885 37),Z6976,(R u37 Z1885 37),(R u37 Z1885 37)⟩,(R u55 Z2810 55)⟩,⟨⟨(R u74 Z605 74),Z4624,(R u74 Z605 74),(R u74 Z605 74)⟩,⟨(R u74 Z1347 74),Z6308,(R u74 Z1347 74),(R u74 Z1347 74)⟩,⟨Z2112,Z7298,Z2112,Z2112⟩,(R u121 Z3132 121)⟩,⟨⟨Z732,(R Z5058 u86 86),Z732,Z732⟩,⟨Z1504,Z6512,Z1504,Z1504⟩,⟨(R u101 Z2316 101),Z7506,(R u101 Z2316 101),(R u101 Z2316 101)⟩,Z3384⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3462,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z760,(R Z5183 u120 120),Z760,Z760⟩,⟨Z1536,Z6606,Z1536,Z1536⟩,⟨Z2377,Z7637,Z2377,Z2377⟩⟩,⟨⟨(R (R (R Z270 u2 2) u8 8) u38 38),Z3701,(R (R (R Z270 u2 2) u8 8) u38 38),(R (R (R Z270 u2 2) u8 8) u38 38)⟩,⟨Z911,Z5975,Z911,Z911⟩,⟨(R (R Z1737 u2 2) u38 38),Z6848,(R (R Z1737 u2 2) u38 38),(R (R Z1737 u2 2) u38 38)⟩,(R u121 Z2529 121)⟩,⟨⟨(R u74 Z497 74),Z4104,(R u74 Z497 74),(R u74 Z497 74)⟩,⟨Z1182,Z6129,Z1182,Z1182⟩,⟨(R u37 Z1959 37),Z7058,(R u37 Z1959 37),(R u37 Z1959 37)⟩,(R u121 Z2930 121)⟩,⟨⟨Z660,(R Z4761 u8 8),Z660,Z660⟩,⟨(R u91 Z1384 91),Z6359,(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨Z2181,Z7347,Z2181,Z2181⟩,(R u118 Z3201 118)⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3547,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z781,(R Z5378 u120 120),Z781,Z781⟩,⟨(R u27 Z1571 27),Z6732,(R u27 Z1571 27),(R u27 Z1571 27)⟩,⟨Z2406,Z7697,Z2406,Z2406⟩⟩,⟨⟨Z336,Z3749,Z336,Z336⟩,⟨(R u91 Z979 91),Z6000,(R u91 Z979 91),(R u91 Z979 91)⟩,⟨Z1815,Z6917,Z1815,Z1815⟩,Z2594⟩,⟨⟨(R u27 Z531 27),(R Z4324 u86 86),(R u27 Z531 27),(R u27 Z531 27)⟩,⟨(R Z1225 u8 8),Z6235,(R Z1225 u8 8),(R Z1225 u8 8)⟩,⟨(R Z2009 u119 119),Z7087,(R Z2009 u119 119),(R Z2009 u119 119)⟩,(R u57 Z2952 57)⟩,⟨⟨Z691,(R (R Z4808 u8 8) u86 86),Z691,Z691⟩,⟨(R u27 Z1402 27),Z6450,(R u27 Z1402 27),(R u27 Z1402 27)⟩,⟨Z2222,Z7403,Z2222,Z2222⟩,(R u128 (R (R Z3312 u120 120) u124 124) 128)⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3598,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z815,(R Z5529 u124 124),Z815,Z815⟩,⟨(R Z1628 u64 64),Z6773,(R Z1628 u64 64),(R Z1628 u64 64)⟩,Z2435⟩,⟨⟨Z387,Z3833,Z387,Z387⟩,⟨(R u116 Z1022 116),Z6055,(R u116 Z1022 116),(R u116 Z1022 116)⟩,⟨(R u116 Z1854 116),Z6941,(R u116 Z1854 116),(R u116 Z1854 116)⟩,(R (R (R u116 Z2698 116) u120 120) u124 124)⟩,⟨⟨(R (R Z589 u10 10) u44 44),Z4536,(R (R Z589 u10 10) u44 44),(R (R Z589 u10 10) u44 44)⟩,⟨(R u57 (R u27 Z1269 27) 57),Z6275,(R u57 (R u27 Z1269 27) 57),(R u57 (R u27 Z1269 27) 57)⟩,⟨Z2064,Z7131,Z2064,Z2064⟩,(R u121 (R u91 Z3040 91) 121)⟩,⟨⟨Z713,(R (R Z4890 u8 8) u120 120),Z713,Z713⟩,⟨(R u85 Z1475 85),Z6475,(R u85 Z1475 85),(R u85 Z1475 85)⟩,⟨(R u37 Z2278 37),Z7447,(R u37 Z2278 37),(R u37 Z2278 37)⟩,Z3351⟩⟩,⟨⟨⟨Z175,Z3642,Z175,Z175⟩,⟨(R u65 Z866 65),Z5910,(R u65 Z866 65),(R u65 Z866 65)⟩,⟨(R u128 Z1650 128),Z6801,(R u128 Z1650 128),(R u128 Z1650 128)⟩,(R u108 Z2474 108)⟩,⟨⟨Z403,Z3875,Z403,Z403⟩,⟨(R (R (R u85 (R Z1092 u69 69) 85) u86 86) u117 117),Z6081,(R (R (R u85 (R Z1092 u69 69) 85) u86 86) u117 117),(R (R (R u85 (R Z1092 u69 69) 85) u86 86) u117 117)⟩,⟨(R u101 Z1891 101),Z6984,(R u101 Z1891 101),(R u101 Z1891 101)⟩,(R u55 Z2816 55)⟩,⟨⟨(R u108 Z609 108),Z4656,(R u108 Z609 108),(R u108 Z609 108)⟩,⟨(R u74 Z1353 74),Z6313,(R u74 Z1353 74),(R u74 Z1353 74)⟩,⟨(R (R Z2140 u10 10) u44 44),Z7308,(R (R Z2140 u10 10) u44 44),(R (R Z2140 u10 10) u44 44)⟩,(R u121 Z3150 121)⟩,⟨⟨Z738,Z5072,Z738,Z738⟩,⟨Z1511,Z6516,Z1511,Z1511⟩,⟨Z2325,Z7514,Z2325,Z2325⟩,Z3390⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3472,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z765,(R Z5211 u86 86),Z765,Z765⟩,⟨(R Z1547 u86 86),Z6653,(R Z1547 u86 86),(R Z1547 u86 86)⟩,⟨Z2381,Z7646,Z2381,Z2381⟩⟩,⟨⟨(R (R Z296 u69 69) u86 86),Z3713,(R (R Z296 u69 69) u86 86),(R (R Z296 u69 69) u86 86)⟩,⟨(R Z932 u86 86),Z5985,(R Z932 u86 86),(R Z932 u86 86)⟩,⟨Z1762,Z6858,Z1762,Z1762⟩,Z2561⟩,⟨⟨(R u74 Z504 74),Z4164,(R u74 Z504 74),(R u74 Z504 74)⟩,⟨Z1201,Z6136,Z1201,Z1201⟩,⟨(R u37 Z1969 37),Z7063,(R u37 Z1969 37),(R u37 Z1969 37)⟩,(R u121 Z2936 121)⟩,⟨⟨(R Z669 u69 69),(R (R Z4780 u8 8) u120 120),(R Z669 u69 69),(R Z669 u69 69)⟩,⟨(R u91 Z1389 91),Z6363,(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨(R Z2194 u44 44),Z7356,(R Z2194 u44 44),(R Z2194 u44 44)⟩,(R u55 Z3225 55)⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3564,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z790,(R Z5431 u86 86),Z790,Z790⟩,⟨(R u91 Z1585 91),Z6738,(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨Z2412,Z7707,Z2412,Z2412⟩⟩,⟨⟨(R Z347 u69 69),Z3756,(R Z347 u69 69),(R Z347 u69 69)⟩,⟨Z990,Z6009,Z990,Z990⟩,⟨Z1822,Z6922,Z1822,Z1822⟩,(R u116 Z2623 116)⟩,⟨⟨(R u91 Z548 91),Z4384,(R u91 Z548 91),(R u91 Z548 91)⟩,⟨Z1233,Z6247,Z1233,Z1233⟩,⟨(R (R Z2033 u8 8) u38 38),Z7108,(R (R Z2033 u8 8) u38 38),(R (R Z2033 u8 8) u38 38)⟩,(R u121 Z2977 121)⟩,⟨⟨Z701,(R (R Z4812 u8 8) u86 86),Z701,Z701⟩,⟨(R u91 Z1422 91),Z6455,(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨(R u108 Z2256 108),Z7424,(R u108 Z2256 108),(R u108 Z2256 108)⟩,(R u128 (R (R Z3316 u120 120) u124 124) 128)⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3613,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z822,(R Z5613 u120 120),Z822,Z822⟩,⟨Z1635,Z6782,Z1635,Z1635⟩,Z2450⟩,⟨⟨Z391,Z3840,Z391,Z391⟩,⟨(R u116 Z1028 116),Z6062,(R u116 Z1028 116),(R u116 Z1028 116)⟩,⟨(R u108 Z1859 108),Z6950,(R u108 Z1859 108),(R u108 Z1859 108)⟩,(R u118 Z2796 118)⟩,⟨⟨(R u74 Z593 74),Z4572,(R u74 Z593 74),(R u74 Z593 74)⟩,⟨(R u121 (R u91 Z1295 91) 121),Z6295,(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,⟨(R u57 Z2080 57),Z7140,(R u57 Z2080 57),(R u57 Z2080 57)⟩,(R (R (R Z3077 u44 44) u52 52) u64 64)⟩,⟨⟨Z717,(R (R Z4900 u8 8) u120 120),Z717,Z717⟩,⟨Z1483,Z6495,Z1483,Z1483⟩,⟨(R u37 Z2290 37),Z7456,(R u37 Z2290 37),(R u37 Z2290 37)⟩,Z3359⟩⟩,⟨⟨⟨Z185,Z3649,Z185,Z185⟩,⟨Z884,Z5955,Z884,Z884⟩,⟨(R u37 (R u1 Z1666 1) 37),Z6821,(R u37 (R u1 Z1666 1) 37),(R u37 (R u1 Z1666 1) 37)⟩,(R u128 (R u108 Z2478 108) 128)⟩,⟨⟨(R u1 Z417 1),Z3881,(R u1 Z417 1),(R u1 Z417 1)⟩,⟨Z1107,Z6108,Z1107,Z1107⟩,⟨(R (R u101 (R Z1904 u69 69) 101) u117 117),Z6993,(R (R u101 (R Z1904 u69 69) 101) u117 117),(R (R u101 (R Z1904 u69 69) 101) u117 117)⟩,(R u55 Z2824 55)⟩,⟨⟨Z619,(R Z4696 u120 120),Z619,Z619⟩,⟨(R u27 Z1367 27),Z6318,(R u27 Z1367 27),(R u27 Z1367 27)⟩,⟨(R u108 (R u74 Z2147 74) 108),Z7312,(R u108 (R u74 Z2147 74) 108),(R u108 (R u74 Z2147 74) 108)⟩,Z3177⟩,⟨⟨Z745,(R Z5090 u86 86),Z745,Z745⟩,⟨Z1518,Z6545,Z1518,Z1518⟩,⟨Z2335,Z7523,Z2335,Z2335⟩,Z3410⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3489,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z771,(R Z5215 u86 86),Z771,Z771⟩,⟨Z1553,Z6717,Z1553,Z1553⟩,⟨Z2388,Z7655,Z2388,Z2388⟩⟩,⟨⟨(R Z321 u8 8),Z3721,(R Z321 u8 8),(R Z321 u8 8)⟩,⟨(R u27 Z938 27),Z5991,(R u27 Z938 27),(R u27 Z938 27)⟩,⟨Z1786,Z6887,Z1786,Z1786⟩,(R u118 Z2574 118)⟩,⟨⟨(R u74 Z509 74),Z4188,(R u74 Z509 74),(R u74 Z509 74)⟩,⟨Z1208,Z6140,Z1208,Z1208⟩,⟨(R u37 Z1973 37),Z7072,(R u37 Z1973 37),(R u37 Z1973 37)⟩,(R u121 Z2941 121)⟩,⟨⟨Z674,(R Z4788 u8 8),Z674,Z674⟩,⟨(R u91 Z1393 91),Z6369,(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨(R u108 Z2200 108),Z7365,(R u108 Z2200 108),(R u108 Z2200 108)⟩,(R u128 Z3241 128)⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3575,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R Z801 u8 8),(R Z5466 u86 86),(R Z801 u8 8),(R Z801 u8 8)⟩,⟨(R u91 Z1592 91),Z6743,(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨Z2424,Z7736,Z2424,Z2424⟩⟩,⟨⟨(R Z352 u69 69),Z3776,(R Z352 u69 69),(R Z352 u69 69)⟩,⟨Z1001,Z6031,Z1001,Z1001⟩,⟨(R u108 Z1846 108),Z6927,(R u108 Z1846 108),(R u108 Z1846 108)⟩,(R u116 Z2676 116)⟩,⟨⟨(R u91 Z557 91),Z4424,(R u91 Z557 91),(R u91 Z557 91)⟩,⟨(R (R Z1249 u86 86) u120 120),Z6252,(R (R Z1249 u86 86) u120 120),(R (R Z1249 u86 86) u120 120)⟩,⟨Z2044,Z7113,Z2044,Z2044⟩,(R u121 Z2981 121)⟩,⟨⟨Z705,(R (R Z4834 u8 8) u120 120),Z705,Z705⟩,⟨(R u91 Z1428 91),Z6460,(R u91 Z1428 91),(R u91 Z1428 91)⟩,⟨(R u108 Z2267 108),Z7429,(R u108 Z2267 108),(R u108 Z2267 108)⟩,Z3327⟩⟩,⟨⟨⟨Z151,Z3619,Z151,Z151⟩,⟨Z826,(R Z5865 u120 120),Z826,Z826⟩,⟨(R u128 Z1642 128),Z6787,(R u128 Z1642 128),(R u128 Z1642 128)⟩,Z2465⟩,⟨⟨Z395,Z3859,Z395,Z395⟩,⟨Z1032,Z6067,Z1032,Z1032⟩,⟨(R u116 Z1863 116),Z6971,(R u116 Z1863 116),(R u116 Z1863 116)⟩,(R (R u118 (R (R Z2803 u86 86) u117 117) 118) u120 120)⟩,⟨⟨(R u108 Z600 108),Z4588,(R u108 Z600 108),(R u108 Z600 108)⟩,⟨(R Z1330 u10 10),Z6304,(R Z1330 u10 10),(R Z1330 u10 10)⟩,⟨(R u121 Z2100 121),Z7293,(R u121 Z2100 121),(R u121 Z2100 121)⟩,(R u57 Z3116 57)⟩,⟨⟨Z727,(R Z4956 u86 86),Z727,Z727⟩,⟨Z1496,Z6502,Z1496,Z1496⟩,⟨(R u101 Z2307 101),Z7501,(R u101 Z2307 101),(R u101 Z2307 101)⟩,Z3376⟩⟩,⟨⟨⟨Z191,Z3663,Z191,Z191⟩,⟨Z896,Z5965,Z896,Z896⟩,⟨(R u101 (R u65 Z1692 65) 101),Z6830,(R u101 (R u65 Z1692 65) 101),(R u101 (R u65 Z1692 65) 101)⟩,Z2488⟩,⟨⟨(R u74 (R u65 Z437 65) 74),(R (R Z3991 u8 8) u86 86),(R u74 (R u65 Z437 65) 74),(R u74 (R u65 Z437 65) 74)⟩,⟨Z1148,Z6113,Z1148,Z1148⟩,⟨(R u101 Z1935 101),Z7003,(R u101 Z1935 101),(R u101 Z1935 101)⟩,(R u55 Z2831 55)⟩,⟨⟨Z640,(R Z4720 u120 120),Z640,Z640⟩,⟨(R u27 Z1376 27),Z6326,(R u27 Z1376 27),(R u27 Z1376 27)⟩,⟨(R u108 (R u74 Z2156 74) 108),Z7333,(R u108 (R u74 Z2156 74) 108),(R u108 (R u74 Z2156 74) 108)⟩,(R u118 Z3192 118)⟩,⟨⟨Z751,(R (R Z5098 u86 86) u120 120),Z751,Z751⟩,⟨Z1524,Z6569,Z1524,Z1524⟩,⟨Z2345,Z7533,Z2345,Z2345⟩,Z3437⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p45211 ok45211)
