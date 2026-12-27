import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1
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
private def s40122 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 70926889590849) (lf 8707854072781503954958) (lf 57349)) (node (lf 123708011454617) (lf 1144037459983581280) (lf 8707800048277673082928) (lf 123708011454617)) (node (lf 139101174472885) (lf 9150539919346505515054) (lf 139101174472885) (lf 139101174472885)) (node (lf 15101321425) (lf 630578715964833800) (lf 15101321425) (lf 15101321425))) (node (node (lf 92919001325701) (lf 3408159) (lf 1062963868517138452) (lf 92919001325701)) (node (lf 3288670217) (lf 139649520484396) (lf 3288670217) (lf 3288670217)) (node (lf 565315) (lf 12013600776) (lf 565315) (lf 565315)) (node (lf 598057) (lf 7231916385199915925512) (lf 598057) (lf 598057))) (node (node (lf 14429708439) (lf 3277149) (lf 9445795899922336022554) (lf 14429708439)) (node (lf 3288719401) (lf 7895918118056491204636) (lf 3288719401) (lf 3288719401)) (node (lf 14698602707) (lf 114361222430740) (lf 14698602707) (lf 14698602707)) (node (lf 958515) (lf 87970325725196) (lf 958515) (lf 958515))) (node (node (lf 121506840682637) (lf 756690508633669660) (lf 8707655926492527198244) (lf 121506840682637)) (node (lf 4362543129) (lf 6641584558137745408030) (lf 4362543129) (lf 4362543129)) (node (lf 16846151899) (lf 1153011673150677028) (lf 16846151899) (lf 16846151899)) (node (lf 16846119099) (lf 882783596853755918) (lf 16846119099) (lf 16846119099)))) (node (node (node (lf 1204359) (lf 141303956119745) (lf 990876586591076372) (lf 1204359)) (node (lf 55528357437477) (lf 102265050841116) (lf 8191345268403510935620) (lf 55528357437477)) (node (lf 4228341791) (lf 9298194940028278063156) (lf 4228341791) (lf 4228341791)) (node (lf 15504023779) (lf 8707502788712033533960) (lf 15504023779) (lf 15504023779))) (node (node (lf 1155085) (lf 3408175) (lf 7674566195271317061658) (lf 1155085)) (node (lf 33538393350181) (lf 123157785346106) (lf 33538393350181) (lf 33538393350181)) (node (lf 15503908999) (lf 135799081435148) (lf 15503908999) (lf 15503908999)) (node (lf 8389501035) (lf 8781587002582412951560) (lf 8389501035) (lf 8389501035))) (node (node (lf 12416393353) (lf 3391859) (lf 122056528871456) (lf 12416393353)) (node (lf 1466419) (lf 6641602571436743295004) (lf 1466419) (lf 1466419)) (node (lf 1098999269653364932) (lf 806232304564568090) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 1859763) (lf 8707601870102859120652) (lf 1859763) (lf 1859763))) (node (node (lf 52228882915343) (lf 963865987097739310) (lf 8707863092075386617892) (lf 52228882915343)) (node (lf 11585104751533025091634) (lf 6862963506918730334248) (lf 11585104751533025091634) (lf 11585104751533025091634)) (node (lf 123709890977949) (lf 15973376110) (lf 123709890977949) (lf 123709890977949)) (node (lf 141304224768189) (lf 6051252710184853962766) (lf 141304224768189) (lf 141304224768189)))) (node (node (node (lf 4630814725) (lf 3383707) (lf 11006148628) (lf 4630814725)) (node (lf 95119098552453) (lf 109961766567966) (lf 8781713142954398154832) (lf 95119098552453)) (node (lf 70922862583841) (lf 9150539933640156676168) (lf 70922862583841) (lf 70922862583841)) (node (lf 134706081079461) (lf 6493947543058389352456) (lf 134706081079461) (lf 134706081079461))) (node (node (lf 81605370723245044522893318) (lf 3277117) (lf 114359544709146) (lf 81605370723245044522893318)) (node (lf 130304007577741) (lf 126457259802696) (lf 130304007577741) (lf 130304007577741)) (node (lf 1646729) (lf 1112519959240359948) (lf 1646729) (lf 1646729)) (node (lf 8523735143) (lf 6936615359831718608908) (lf 8523735143) (lf 8523735143))) (node (node (lf 8043492070650799079562) (lf 3383707) (lf 8191237162221244547104) (lf 8043492070650799079562)) (node (lf 134702859460773) (lf 7084387479601361141788) (lf 134702859460773) (lf 134702859460773)) (node (lf 15101255881) (lf 999883785980239898) (lf 15101255881) (lf 15101255881)) (node (lf 16712114357) (lf 8707655913298387664908) (lf 16712114357) (lf 16712114357))) (node (node (lf 122606218076303) (lf 900825487919087680) (lf 120958896275516) (lf 122606218076303)) (node (lf 68723839311931) (lf 9150485872852442087464) (lf 68723839311931) (lf 68723839311931)) (node (lf 69825364418591) (lf 936856486645727300) (lf 69825364418591) (lf 69825364418591)) (node (lf 9445872513900345000124) (lf 8707601871202370748430) (lf 9445872513900345000124) (lf 9445872513900345000124)))) (node (node (node (lf 11208302727) (lf 3326223) (lf 936845484885409812) (lf 11208302727)) (node (lf 3154452519) (lf 125355600674856) (lf 3154452519) (lf 3154452519)) (node (lf 106115557171377) (lf 9298276032309361573990) (lf 106115557171377) (lf 106115557171377)) (node (lf 6913040457) (lf 90169080578056) (lf 6913040457) (lf 6913040457))) (node (node (lf 46732801187861) (lf 3260747) (lf 8191237158922709663770) (lf 46732801187861)) (node (lf 131403519221927) (lf 138553498501216) (lf 131403519221927) (lf 131403519221927)) (node (lf 5436465167) (lf 1112519959374577678) (lf 5436465167) (lf 5436465167)) (node (lf 909361) (lf 1062926485121302540) (lf 909361) (lf 909361))) (node (node (lf 33537319477269) (lf 15033171979) (lf 8781713116566119088160) (lf 33537319477269)) (node (lf 1564851) (lf 9298059818845317169180) (lf 1564851) (lf 1564851)) (node (lf 1117015867253227720) (lf 990890335050367008) (lf 1117015867253227720) (lf 1117015867253227720)) (node (lf 13872528070710259515448) (lf 8191345237617185357836) (lf 13872528070710259515448) (lf 13872528070710259515448))) (node (node (lf 35736342732825) (lf 963886877818667092) (lf 129757136912476) (lf 35736342732825)) (node (lf 68723570745373) (lf 6862999537914772619308) (lf 68723570745373) (lf 68723570745373)) (node (lf 53332690051153) (lf 1153035865829670992) (lf 53332690051153) (lf 53332690051153)) (node (lf 9445881521099733975230) (lf 8707655914397899292686) (lf 9445881521099733975230) (lf 9445881521099733975230))))) (node (node (node (node (lf 155655) (lf 8658034785) (lf 8781650056275731136526) (lf 155655)) (node (lf 1008911880453079196) (lf 1135043454868357240) (lf 8781641067768174051376) (lf 1008911880453079196)) (node (lf 139100905971869) (lf 8412553066105004310580) (lf 139100905971869) (lf 139100905971869)) (node (lf 141302345490593) (lf 7231754255613330292744) (lf 141302345490593) (lf 141302345490593))) (node (node (lf 756688309476966532) (lf 3211553) (lf 1062970465587003412) (lf 756688309476966532)) (node (lf 97318121824393) (lf 105565196386356) (lf 97318121824393) (lf 97318121824393)) (node (lf 11953868501719538221060) (lf 936847137911209992) (lf 11953868501719538221060) (lf 11953868501719538221060)) (node (lf 7449976939) (lf 8707655911099364409352) (lf 7449976939) (lf 7449976939))) (node (node (lf 13745439023113) (lf 3277151) (lf 6936714450018637217824) (lf 13745439023113)) (node (lf 4362477613) (lf 6420223628153316507676) (lf 4362477613) (lf 4362477613)) (node (lf 1744981) (lf 120958292295700) (lf 1744981) (lf 1744981)) (node (lf 2023669) (lf 7674566187574735667212) (lf 2023669) (lf 2023669))) (node (node (lf 990879889489084556) (lf 1116978478823964700) (lf 8117450188125295378468) (lf 990879889489084556)) (node (lf 8120639513) (lf 9371720695450234617886) (lf 8120639513) (lf 8120639513)) (node (lf 9224371956933029675162) (lf 12617932860) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 70926889492573) (lf 1062927584632930318) (lf 70926889492573) (lf 70926889492573)))) (node (node (node (lf 1335443) (lf 1157564759124213952) (lf 1153006175592333332) (lf 1335443)) (node (lf 88255274414894044227608610) (lf 117658213859356) (lf 8781650085962545086532) (lf 88255274414894044227608610)) (node (lf 8523341855) (lf 9150539925943575281722) (lf 8523341855) (lf 8523341855)) (node (lf 15772442787) (lf 738665108095533064) (lf 15772442787) (lf 15772442787))) (node (node (lf 9887652997285959254020) (lf 3309873) (lf 6493992588950267789338) (lf 9887652997285959254020)) (node (lf 59927477755949) (lf 138550948364346) (lf 59927477755949) (lf 59927477755949)) (node (lf 126458200129670) (lf 12013633548) (lf 126458200129670) (lf 126458200129670)) (node (lf 68726792429613) (lf 8781641045777941495816) (lf 68726792429613) (lf 68726792429613))) (node (node (lf 85231410240267290920763402) (lf 3424633) (lf 7231916398394055458848) (lf 85231410240267290920763402)) (node (lf 417811) (lf 7822194192156302082076) (lf 417811) (lf 417811)) (node (lf 1540295950055694358) (lf 10335182874) (lf 1540295950055694358) (lf 1540295950055694358)) (node (lf 8389599349) (lf 103363488743436) (lf 8389599349) (lf 8389599349))) (node (node (lf 86441664369572614550765582) (lf 963869285632622644) (lf 9445795905419894161444) (lf 86441664369572614550765582)) (node (lf 138001528627387) (lf 9371720700947792756776) (lf 138001528627387) (lf 138001528627387)) (node (lf 123709890928797) (lf 846773490995847216) (lf 123709890928797) (lf 123709890928797)) (node (lf 141304224719085) (lf 7231844330904412749838) (lf 141304224719085) (lf 141304224719085)))) (node (node (node (lf 11074117765) (lf 3260681) (lf 990882084149297172) (lf 11074117765)) (node (lf 125905424130181) (lf 136350046027806) (lf 8781650099156684619868) (lf 125905424130181)) (node (lf 70922862567457) (lf 9150611991234194735176) (lf 70922862567457) (lf 70922862567457)) (node (lf 1099008066820260004) (lf 8117261021547782684680) (lf 1099008066820260004) (lf 1099008066820260004))) (node (node (lf 95668115988618) (lf 3375425) (lf 140747824168986) (lf 95668115988618)) (node (lf 130304812884109) (lf 123159530176596) (lf 130304812884109) (lf 130304812884109)) (node (lf 14027399305) (lf 806234502782550030) (lf 14027399305) (lf 14027399305)) (node (lf 140203773452463) (lf 8707502790911056789516) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 1286173) (lf 10201686040) (lf 8117504229121800667168) (lf 1286173)) (node (lf 1098979476296319140) (lf 8412553052910864777244) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 14430052505) (lf 1153006175592538138) (lf 14430052505) (lf 14430052505)) (node (lf 16443547861) (lf 8781496932788888633356) (lf 16443547861) (lf 16443547861))) (node (node (lf 8191075032088930599054) (lf 1026926277485690944) (lf 140750105870396) (lf 8191075032088930599054)) (node (lf 33539064438813) (lf 8486457129393218813992) (lf 33539064438813) (lf 33539064438813)) (node (lf 105785658228184424664121374) (lf 1062957276212330564) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 2089087) (lf 103363622961166) (lf 2089087) (lf 2089087)))) (node (node (node (lf 1171591) (lf 3277077) (lf 1071953475719790612) (lf 1171591)) (node (lf 11745435815) (lf 139649252048936) (lf 11745435815) (lf 11745435815)) (node (lf 141300197728433) (lf 2023475) (lf 141300197728433) (lf 141300197728433)) (node (lf 843817) (lf 8707601867903835865096) (lf 843817) (lf 843817))) (node (node (lf 83418980840616371454885892) (lf 3244369) (lf 8117504225823265783834) (lf 83418980840616371454885892)) (node (lf 131403384938639) (lf 138553766936676) (lf 131403384938639) (lf 131403384938639)) (node (lf 1712209) (lf 98416625664020) (lf 1712209) (lf 1712209)) (node (lf 1056877) (lf 6051225687487578062860) (lf 1056877) (lf 1056877))) (node (node (lf 51131384602653) (lf 16912572540) (lf 103365099356196) (lf 51131384602653)) (node (lf 1564823) (lf 8265105201110486532124) (lf 1564823) (lf 1564823)) (node (lf 1117015867253129368) (lf 1112519960582537248) (lf 1117015867253129368) (lf 1117015867253129368)) (node (lf 1153058410315284664) (lf 8707863078881247084556) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 10625612834976808796184) (lf 1135023663659057236) (lf 130856782774366) (lf 10625612834976808796184)) (node (lf 95509714816837451367415836) (lf 9371756731943835041836) (lf 95509714816837451367415836) (lf 95509714816837451367415836)) (node (lf 53332689952801) (lf 1112511168515915868) (lf 53332689952801) (lf 53332689952801)) (node (lf 70927023841401) (lf 7674728318260832927758) (lf 70927023841401) (lf 70927023841401))))) (node (node (node (node (lf 548883) (lf 141304359002361) (lf 9445804900524521013262) (lf 548883)) (node (lf 6644080675) (lf 105563317338136) (lf 8781532987974186729532) (lf 6644080675)) (node (lf 9298023808194401697948) (lf 8265006135112823734324) (lf 9298023808194401697948) (lf 9298023808194401697948)) (node (lf 141302345474257) (lf 8781280757807751200776) (lf 141302345474257) (lf 141302345474257))) (node (node (lf 900812294652502150) (lf 3326241) (lf 1071978764487606292) (lf 900812294652502150)) (node (lf 101716705222793) (lf 125356405981236) (lf 101716705222793) (lf 101716705222793)) (node (lf 125358554284229) (lf 1112510063367127048) (lf 125358554284229) (lf 125358554284229)) (node (lf 13355992209000642732130) (lf 7674728314962298044424) (lf 13355992209000642732130) (lf 13355992209000642732130))) (node (node (lf 10330428896601853558792) (lf 3514795) (lf 8191093047033168429088) (lf 10330428896601853558792)) (node (lf 106114751783081) (lf 7379454319987958022172) (lf 106114751783081) (lf 106114751783081)) (node (lf 12544308438262509879316) (lf 129749620252692) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 2007219) (lf 8781370831999322030092) (lf 2007219) (lf 2007219))) (node (node (lf 990895282853224588) (lf 900806796221415454) (lf 8117504231320823922724) (lf 990895282853224588)) (node (lf 16711622837) (lf 8412616104405159706654) (lf 16711622837) (lf 16711622837)) (node (lf 68725987057693) (lf 13959618640) (lf 68725987057693) (lf 68725987057693)) (node (lf 114852675792889672658419804) (lf 6493947546356924235790) (lf 114852675792889672658419804) (lf 114852675792889672658419804)))) (node (node (node (lf 1409359877) (lf 3195139) (lf 846764694902669332) (lf 1409359877)) (node (lf 88255274414894044227608580) (lf 136349911810076) (lf 9445804930211334963268) (lf 88255274414894044227608580)) (node (lf 17114341567) (lf 7896107289032050409536) (lf 17114341567) (lf 17114341567)) (node (lf 7315693637) (lf 882780298318872584) (lf 7315693637) (lf 7315693637))) (node (node (lf 94567463469188) (lf 3359031) (lf 8117306067439661121562) (lf 94567463469188)) (node (lf 59926403915789) (lf 125357211287616) (lf 59926403915789) (lf 59926403915789)) (node (lf 44535120437257) (lf 1112503466565697548) (lf 44535120437257) (lf 44535120437257)) (node (lf 139104127639725) (lf 9445732839631948070920) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 87421711769747) (lf 3187075) (lf 8707655924293503942688) (lf 87421711769747)) (node (lf 1466515) (lf 9297933718055750565916) (lf 1466515) (lf 1466515)) (node (lf 14967038103) (lf 846775146571595802) (lf 14967038103) (lf 14967038103)) (node (lf 8389566565) (lf 122055186694156) (lf 8389566565) (lf 8389566565))) (node (node (lf 122606352326811) (lf 1135006071473012788) (lf 114361021104176) (lf 122606352326811)) (node (lf 1126004373065261234) (lf 7084387486198430908456) (lf 1126004373065261234) (lf 1126004373065261234)) (node (lf 1008927827197329564) (lf 999895880608145456) (lf 1008927827197329564) (lf 1008927827197329564)) (node (lf 141304224653501) (lf 8707583856803861233678) (lf 141304224653501) (lf 141304224653501)))) (node (node (node (lf 1105927) (lf 3244301) (lf 11811553300) (lf 1105927)) (node (lf 125906229436549) (lf 95668786282536) (lf 9445804943405474496604) (lf 125906229436549)) (node (lf 96718788228421268288241696) (lf 9150611997831264501844) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 1099008066820014244) (lf 87970057289736) (lf 1099008066820014244) (lf 1099008066820014244))) (node (node (lf 5570256915) (lf 3195205) (lf 8117360110635189665818) (lf 5570256915)) (node (lf 1062952877965025420) (lf 139652204838996) (lf 1062952877965025420) (lf 1062952877965025420)) (node (lf 876635) (lf 846775145766289422) (lf 876635) (lf 876635)) (node (lf 139654017630382) (lf 720652908340871180) (lf 139654017630382) (lf 139654017630382))) (node (node (lf 51129505521691) (lf 11275427880) (lf 9445669802431304302624) (lf 51129505521691)) (node (lf 516147) (lf 8265006121918684200988) (lf 516147) (lf 516147)) (node (lf 15101239449) (lf 10737836064) (lf 15101239449) (lf 15101239449)) (node (lf 991351) (lf 8707745985290935238668) (lf 991351) (lf 991351))) (node (node (lf 8191210140077751713934) (lf 954873081494143048) (lf 129755526299716) (lf 8191210140077751713934)) (node (lf 35738221977629) (lf 9150593959243499175976) (lf 35738221977629) (lf 35738221977629)) (node (lf 140202699612319) (lf 990906273405468723) (lf 140202699612319) (lf 140202699612319)) (node (lf 141304358985967) (lf 129751902421006) (lf 141304358985967) (lf 141304358985967)))) (node (node (node (lf 40134926082057) (lf 3424537) (lf 1071960072789655572) (lf 40134926082057)) (node (lf 15503581351) (lf 105564659515436) (lf 15503581351) (lf 15503581351)) (node (lf 141300197695649) (lf 806221308240166920) (lf 141300197695649) (lf 141300197695649)) (node (lf 991333) (lf 103363220307976) (lf 991333) (lf 991333))) (node (node (lf 5838675991) (lf 3359063) (lf 9445669799132769419290) (lf 5838675991)) (node (lf 1071961176731410574) (lf 138555109113976) (lf 1071961176731410574) (lf 1071961176731410574)) (node (lf 15034097864) (lf 417812) (lf 15034097864) (lf 15034097864)) (node (lf 8657936433) (lf 7231817308207136849932) (lf 8657936433) (lf 8657936433))) (node (node (lf 51131384569869) (lf 864774700667502616) (lf 122056797306916) (lf 51131384569869)) (node (lf 2023575) (lf 9371954881531346681884) (lf 2023575) (lf 2023575)) (node (lf 6241869851) (lf 1112485875990003748) (lf 6241869851) (lf 6241869851)) (node (lf 17114833147) (lf 9445795892225754628108) (lf 17114833147) (lf 17114833147))) (node (node (lf 88521357631641) (lf 1035945571368353878) (lf 8191201142220318539824) (lf 88521357631641)) (node (lf 106115557187741) (lf 9371783753541599313964) (lf 106115557187741) (lf 106115557187741)) (node (lf 70925010313249) (lf 1153057309057876060) (lf 70925010313249) (lf 70925010313249)) (node (lf 8658083961) (lf 8781532962685419290638) (lf 8658083961) (lf 8658083961))))) (node (node (node (node (lf 1138821) (lf 141304358772929) (lf 792718200033984532) (lf 1138821)) (node (lf 15235080355) (lf 92369446043676) (lf 8191291225207982391364) (lf 15235080355)) (node (lf 4362592315) (lf 9298059832039456702516) (lf 4362592315) (lf 4362592315)) (node (lf 15101206689) (lf 6051171642093026263048) (lf 15101206689) (lf 15101206689))) (node (node (lf 221195) (lf 3227941) (lf 1153052355081388052) (lf 221195)) (node (lf 828755251310133384) (lf 139650057355316) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 125358554259588) (lf 1153019920025387016) (lf 125358554259588) (lf 125358554259588)) (node (lf 16040943843) (lf 9445615746041636225032) (lf 16040943843) (lf 16040943843))) (node (node (lf 10268893321) (lf 3309933) (lf 103364830920736) (lf 10268893321)) (node (lf 97318457409704) (lf 8486258964412544385052) (lf 97318457409704) (lf 97318457409704)) (node (lf 14832804037) (lf 140746078707732) (lf 14832804037) (lf 14832804037)) (node (lf 2056419) (lf 7231862344203410636812) (lf 2056419) (lf 2056419))) (node (node (lf 18144022421519) (lf 1116979578335592478) (lf 9445669804630327558180) (lf 18144022421519)) (node (lf 12416524441) (lf 9298185920734395400222) (lf 12416524441) (lf 12416524441)) (node (lf 12839492374438441861148) (lf 14898937907) (lf 12839492374438441861148) (lf 12839492374438441861148)) (node (lf 114852565098911132447113276) (lf 8191048001141289992206) (lf 114852565098911132447113276) (lf 114852565098911132447113276)))) (node (node (node (lf 2483134469) (lf 3326211) (lf 999887084514967572) (lf 2483134469)) (node (lf 99517413499043) (lf 94568603549726) (lf 9445723872015111913552) (lf 99517413499043)) (node (lf 12819226783) (lf 9298276011418640646208) (lf 12819226783) (lf 12819226783)) (node (lf 130307497681093) (lf 1062924286098046984) (lf 130307497681093) (lf 130307497681093))) (node (node (lf 9961448981879698046982) (lf 3359035) (lf 9445471640749164757018) (lf 9961448981879698046982)) (node (lf 97318390243469) (lf 139650862661696) (lf 97318390243469) (lf 97318390243469)) (node (lf 1646789) (lf 1112511163147206668) (lf 1646789) (lf 1646789)) (node (lf 138554371817644) (lf 639588114242846732) (lf 138554371817644) (lf 138554371817644))) (node (node (lf 120409073885339) (lf 3416479) (lf 8707709967489032486944) (lf 120409073885339)) (node (lf 93091568025198314593337364) (lf 6862999529118679597084) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 15101255893) (lf 936833392875012122) (lf 15101255893) (lf 15101255893)) (node (lf 7852433461) (lf 7231916387398939181068) (lf 7852433461) (lf 7852433461))) (node (node (lf 122606352326799) (lf 900822189384204346) (lf 130853695766576) (lf 122606352326799)) (node (lf 1548349) (lf 9297996775047603634216) (lf 1548349) (lf 1548349)) (node (lf 1826911) (lf 1112510066856788028) (lf 1826911) (lf 1826911)) (node (lf 139104664395965) (lf 7231862345302922264590) (lf 139104664395965) (lf 139104664395965)))) (node (node (node (lf 1543626759) (lf 3162383) (lf 14898937876) (lf 1543626759)) (node (lf 8412526037914533249156) (lf 109962437656616) (lf 9445804952201567518828) (lf 8412526037914533249156)) (node (lf 141300197744829) (lf 9372081013107238862932) (lf 141300197744829) (lf 141300197744829)) (node (lf 16040911015) (lf 8117288043145546956808) (lf 16040911015) (lf 16040911015))) (node (node (lf 46731190509587) (lf 3342661) (lf 8117414153830718210074) (lf 46731190509587)) (node (lf 61026049777679) (lf 138552827412566) (lf 61026049777679) (lf 61026049777679)) (node (lf 1925259) (lf 999897533097164814) (lf 1925259) (lf 1925259)) (node (lf 7449976913) (lf 882782497342128140) (lf 7449976913) (lf 7449976913))) (node (node (lf 33537051025421) (lf 12483387450) (lf 9445723845626832846880) (lf 33537051025421)) (node (lf 1564857) (lf 8265042150715703230492) (lf 1564857) (lf 1564857)) (node (lf 16711950537) (lf 846764694902824992) (lf 16711950537) (lf 16711950537)) (node (lf 2040055) (lf 8191291194421656813580) (lf 2040055) (lf 2040055))) (node (node (lf 53328528793629) (lf 1035937874786959432) (lf 129756331606096) (lf 53328528793629)) (node (lf 68723839311901) (lf 9150620980841263448104) (lf 68723839311901) (lf 68723839311901)) (node (lf 1144037465621479582) (lf 1062963873282097232) (lf 1144037465621479582) (lf 1144037465621479582)) (node (lf 140204578824383) (lf 7231916388498450808846) (lf 140204578824383) (lf 140204578824383)))) (node (node (node (lf 9740205152083657170950) (lf 3244315) (lf 1071964470836232212) (lf 9740205152083657170950)) (node (lf 2751782921) (lf 123156845821996) (lf 2751782921) (lf 2751782921)) (node (lf 9445602264933595545760) (lf 74774776807432) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 8120999977) (lf 122054918258696) (lf 8120999977) (lf 8120999977))) (node (node (lf 10268893319) (lf 3539287) (lf 8707863086577828479002) (lf 10268893319)) (node (lf 26941189365801) (lf 6346382606463792283672) (lf 26941189365801) (lf 26941189365801)) (node (lf 5839167571) (lf 103366105989140) (lf 5839167571) (lf 5839167571)) (node (lf 663601) (lf 8707556834106585333772) (lf 663601) (lf 663601))) (node (node (lf 103914386186381) (lf 1026904287253135384) (lf 7231916400593078714404) (lf 103914386186381)) (node (lf 3825639465) (lf 9298194926834138529820) (lf 3825639465) (lf 3825639465)) (node (lf 14832853203) (lf 936847139790258212) (lf 14832853203) (lf 14832853203)) (node (lf 17114816747) (lf 738668406630416398) (lf 17114816747) (lf 17114816747))) (node (node (lf 123708011454623) (lf 1026943869671735392) (lf 8707746005082144538672) (lf 123708011454623)) (node (lf 103916399599773) (lf 9150539918246993887276) (lf 103916399599773) (lf 103916399599773)) (node (lf 15101321437) (lf 1153057309192093790) (lf 15101321437) (lf 15101321437)) (node (lf 8658083905) (lf 8707800029585975410702) (lf 8658083905) (lf 8658083905)))))) (node (node (node (node (node (lf 155653) (lf 8658067553) (lf 8781641049076476379150) (lf 155653)) (node (lf 864779649745649816) (lf 1117018061242564708) (lf 8781587024572645507120) (lf 864779649745649816)) (node (lf 106115557073053) (lf 9298276001523035996206) (lf 106115557073053) (lf 106115557073053)) (node (lf 17248821471) (lf 76974940848136) (lf 17248821471) (lf 17248821471))) (node (node (lf 110511187370117) (lf 3440927) (lf 1071971067906097172) (lf 110511187370117)) (node (lf 89462576903014139050622984) (lf 102266258800686) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (node (lf 1613893) (lf 846775145363636232) (lf 1613893) (lf 1613893)) (node (lf 8120770601) (lf 7674638242969750470664) (lf 8120770601) (lf 8120770601))) (node (node (lf 14429642887) (lf 3342685) (lf 9445804907121590779930) (lf 14429642887)) (node (lf 4362477615) (lf 8264852999531353325596) (lf 4362477615) (lf 4362477615)) (node (lf 14430134419) (lf 114357195898900) (lf 14430134419) (lf 14430134419)) (node (lf 1007699) (lf 6493974566855176880140) (lf 1007699) (lf 1007699))) (node (node (lf 121508719763613) (lf 864776899690758172) (lf 8781442902787499622436) (lf 121508719763613)) (node (lf 8120705081) (lf 7379454321087469649950) (lf 8120705081) (lf 8120705081)) (node (lf 14967070875) (lf 11811577904) (lf 14967070875) (lf 14967070875)) (node (lf 9372081034554964132026) (lf 936826793187508238) (lf 9372081034554964132026) (lf 9372081034554964132026)))) (node (node (node (lf 1335431) (lf 1157564759124410592) (lf 999883785980035092) (lf 1335431)) (node (lf 55528894308389) (lf 105563585773596) (lf 8707854102468317904964) (lf 55528894308389)) (node (lf 8523341883) (lf 8265006138411358617658) (lf 8523341883) (lf 8523341883)) (node (lf 15772459235) (lf 9445372551661757775880) (lf 15772459235) (lf 15772459235))) (node (node (lf 1206980094170578948) (lf 3440943) (lf 8117288053041151606810) (lf 1206980094170578948)) (node (lf 26941055082509) (lf 125356808634426) (lf 26941055082509) (lf 26941055082509)) (node (lf 15436792008) (lf 806229005090111500) (lf 15436792008) (lf 15436792008)) (node (lf 68726792478821) (lf 9445669789237164769288) (lf 68726792478821) (lf 68726792478821))) (node (node (lf 828750302635278472) (lf 3252619) (lf 129753110380576) (lf 828750302635278472)) (node (lf 434227) (lf 6862963500321660567580) (lf 434227) (lf 434227)) (node (lf 1761367) (lf 1112477079225761818) (lf 1761367) (lf 1761367)) (node (lf 1728691) (lf 8781388846397831544844) (lf 1728691) (lf 1728691))) (node (node (lf 52228882882575) (lf 1116988374428614702) (lf 8781650068370359042084) (lf 52228882882575)) (node (lf 94905178124558541550665754) (lf 7084324435803647606824) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 121510733455517) (lf 16577839214) (lf 121510733455517) (lf 121510733455517)) (node (lf 139105067180253) (lf 87970459942926) (lf 139105067180253) (lf 139105067180253)))) (node (node (node (lf 9463472261) (lf 3178761) (lf 792723697592205332) (lf 9463472261)) (node (lf 125905692598437) (lf 117658348077086) (lf 9445795929609149972560) (lf 125905692598437)) (node (lf 35738222010401) (lf 9298113886230101524552) (lf 35738222010401) (lf 35738222010401)) (node (lf 130307497435301) (lf 6936669400828223897608) (lf 130307497435301) (lf 130307497435301))) (node (node (lf 96217938911367) (lf 3309885) (lf 120956614574106) (lf 96217938911367)) (node (lf 103915460010125) (lf 136352864600136) (lf 103915460010125) (lf 103915460010125)) (node (lf 14027399365) (lf 1153019920293822476) (lf 14027399365) (lf 14027399365)) (node (lf 8523735087) (lf 7231763265011608305676) (lf 8523735087) (lf 8523735087))) (node (node (lf 8043618172539944263818) (lf 3408255) (lf 8707745996286051516448) (lf 8043618172539944263818)) (node (lf 846777897163571364) (lf 7379535384781250838556) (lf 846777897163571364) (lf 846777897163571364)) (node (lf 16711950551) (lf 999897533902471194) (lf 16711950551) (lf 16711950551)) (node (lf 16980549861) (lf 8781442889593360089100) (lf 16980549861) (lf 16980549861))) (node (node (lf 122606218043535) (lf 954868683447631936) (lf 122058407919676) (lf 122606218043535)) (node (lf 33539064504365) (lf 9298059825442386935848) (lf 33539064504365) (lf 33539064504365)) (node (lf 105785658228184424664186958) (lf 1112503470323793988) (lf 105785658228184424664186958) (lf 105785658228184424664186958)) (node (lf 9445872513899808129212) (lf 8781388847497343172622) (lf 9445872513899808129212) (lf 9445872513899808129212)))) (node (node (node (lf 1122439) (lf 3178773) (lf 990888681219162132) (lf 1122439)) (node (lf 6912548903) (lf 126455112319016) (lf 6912548903) (lf 6912548903)) (node (lf 106115557171361) (lf 9372081032898448162936) (lf 106115557171361) (lf 106115557171361)) (node (lf 6913040425) (lf 6493992579054663139336) (lf 6913040425) (lf 6913040425))) (node (node (lf 83417800140907063963435012) (lf 3342667) (lf 8707745992987516633114) (lf 83417800140907063963435012)) (node (lf 105015240155279) (lf 139653010145376) (lf 105015240155279) (lf 105015240155279)) (node (lf 7449862223) (lf 1153019920428040206) (lf 7449862223) (lf 7449862223)) (node (lf 8657952849) (lf 1071933684510261260) (lf 8657952849) (lf 8657952849))) (node (node (lf 51129505521685) (lf 15033524320) (lf 9445795903220870905888) (lf 51129505521685)) (node (lf 1466535) (lf 8412670146501176623132) (lf 1466535) (lf 1466535)) (node (lf 1008923978503880856) (lf 1062947929088426016) (lf 1008923978503880856) (lf 1008923978503880856)) (node (lf 17249018101) (lf 8707854071681992327180) (lf 17249018101) (lf 17249018101))) (node (node (lf 53328528777241) (lf 1008922874092453972) (lf 130856648556636) (lf 53328528777241)) (node (lf 95507501207548606221221916) (lf 7084360466799689891884) (lf 95507501207548606221221916) (lf 95507501207548606221221916)) (node (lf 70925010329693) (lf 1153057308252569680) (lf 70925010329693) (lf 70925010329693)) (node (lf 9445881518900173848766) (lf 7231970431693979353102) (lf 9445881518900173848766) (lf 9445881518900173848766))))) (node (node (node (node (lf 286727) (lf 8658034753) (lf 9445732842930482954254) (lf 286727)) (node (lf 1008911880453079192) (lf 1144050654123114616) (lf 8707863098672456384560) (lf 1008911880453079192)) (node (lf 139100905906333) (lf 9150422829054728552500) (lf 139100905906333) (lf 139100905906333)) (node (lf 15101305041) (lf 7674476113383164837896) (lf 15101305041) (lf 15101305041))) (node (node (lf 900803497552822404) (lf 3244321) (lf 1071977664975962132) (lf 900803497552822404)) (node (lf 101716705222821) (lf 109963242962996) (lf 101716705222821) (lf 101716705222821)) (node (lf 11953940559313576148996) (lf 1112503466297262088) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 8255283307) (lf 7231970428395444469768) (lf 8255283307) (lf 8255283307))) (node (node (lf 18143619751945) (lf 3318163) (lf 7231862355198526914592) (lf 18143619751945)) (node (lf 4362477609) (lf 6641584557038233780252) (lf 4362477609) (lf 4362477609)) (node (lf 64327672045637) (lf 135804450734100) (lf 64327672045637) (lf 64327672045637)) (node (lf 2056437) (lf 8117288045344570212364) (lf 2056437) (lf 2056437))) (node (node (lf 990895282853224602) (lf 1134992877333479452) (lf 8191237164420267802660) (lf 990895282853224602)) (node (lf 12953526453) (lf 9297942726354516951070) (lf 12953526453) (lf 12953526453)) (node (lf 1810525) (lf 13154803780) (lf 1810525) (lf 1810525)) (node (lf 70926889492541) (lf 1071934784021889038) (lf 70926889492541) (lf 70926889492541)))) (node (node (node (lf 729663413244969092) (lf 1157564758855778496) (lf 738678302235164692) (lf 729663413244969092)) (node (lf 88255274378863047984037892) (lf 123155772080156) (lf 9445732872617296904260) (lf 88255274378863047984037892)) (node (lf 12953575611) (lf 9298113878533520130106) (lf 12953575611) (lf 12953575611)) (node (lf 1053968771944571042) (lf 9126969352) (lf 1053968771944571042) (lf 1053968771944571042))) (node (node (lf 95118293049477) (lf 3375413) (lf 6936714446720102334490) (lf 95118293049477)) (node (lf 59926672416781) (lf 139650460008506) (lf 59926672416781) (lf 59926672416781)) (node (lf 15436791942) (lf 16577036300) (lf 15436791942) (lf 15436791942)) (node (lf 13429788191944845590572) (lf 9445723832432693313544) (lf 13429788191944845590572) (lf 13429788191944845590572))) (node (node (lf 85232590831888008332066826) (lf 3449251) (lf 7674638256163890004000) (lf 85232590831888008332066826)) (node (lf 1482931) (lf 8264916049926136627228) (lf 1482931) (lf 1482931)) (node (lf 14967038163) (lf 12013748250) (lf 14967038163) (lf 14967038163)) (node (lf 8121131109) (lf 107761535320076) (lf 8121131109) (lf 8121131109))) (node (node (lf 88521357615255) (lf 1008905281906409524) (lf 9445804912619148918820) (lf 88521357615255)) (node (lf 138001394393243) (lf 7822203205952626606120) (lf 138001394393243) (lf 138001394393243)) (node (lf 139103322218653) (lf 936845484885434416) (lf 139103322218653) (lf 139103322218653)) (node (lf 141304224719069) (lf 7674566188674247294990) (lf 141304224719069) (lf 141304224719069)))) (node (node (node (lf 13221601413) (lf 3326217) (lf 999889283538255892) (lf 13221601413)) (node (lf 99517413499013) (lf 138549069316126) (lf 9445732885811436437596) (lf 99517413499013)) (node (lf 70922862534689) (lf 9150620998433449492552) (lf 70922862534689) (lf 70922862534689)) (node (lf 1062975421309026468) (lf 8191047997842755108872) (lf 1062975421309026468) (lf 1062975421309026468))) (node (node (lf 783713206178758790) (lf 3522881) (lf 6936768489915630878746) (lf 783713206178758790)) (node (lf 846773498580074636) (lf 125358553464916) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 745551) (lf 9529876494) (lf 745551) (lf 745551)) (node (lf 139654017663206) (lf 8781289767206029213708) (lf 139654017663206) (lf 139654017663206))) (node (node (lf 18143888236565) (lf 10470121500) (lf 8191291205416773091360) (lf 18143888236565)) (node (lf 1098981675319574692) (lf 8486340029205837201436) (lf 1098981675319574692) (lf 1098981675319574692)) (node (lf 16711868569) (lf 1153057304628690970) (lf 16711868569) (lf 16711868569)) (node (lf 16443547829) (lf 7674728317161321299980) (lf 16443547829) (lf 16443547829))) (node (node (lf 8191210140627843104918) (lf 1116998270033264704) (lf 114362363281476) (lf 8191210140627843104918)) (node (lf 68723570860077) (lf 9150539916047970631720) (lf 68723570860077) (lf 68723570860077)) (node (lf 123710025195735) (lf 1112519962998456388) (lf 123710025195735) (lf 123710025195735)) (node (lf 70927023726687) (lf 107761669537806) (lf 70927023726687) (lf 70927023726687)))) (node (node (node (lf 1237127) (lf 3326229) (lf 882808885621522452) (lf 1237127)) (node (lf 11342766215) (lf 95669054717996) (lf 11342766215) (lf 11342766215)) (node (lf 141300197728417) (lf 135802302988339) (lf 141300197728417) (lf 141300197728417)) (node (lf 8121016393) (lf 8781388844198808289288) (lf 8121016393) (lf 8121016393))) (node (node (lf 83418980840616371656237060) (lf 3260753) (lf 8191291202118238208026) (lf 83418980840616371656237060)) (node (lf 131404458745999) (lf 139653278580836) (lf 131404458745999) (lf 131404458745999)) (node (lf 6510223433) (lf 135800021008404) (lf 6510223433) (lf 6510223433)) (node (lf 893009) (lf 84671790792716) (lf 893009) (lf 893009))) (node (node (lf 33537050976269) (lf 17046790270) (lf 107763145932836) (lf 33537050976269)) (node (lf 2023615) (lf 9371909845535072895004) (lf 2023615) (lf 2023615)) (node (lf 1117015867118911640) (lf 1153009474127421472) (lf 1117015867118911640) (lf 1117015867118911640)) (node (lf 8523849851) (lf 8781650055176219508748) (lf 8523849851) (lf 8523849851))) (node (node (lf 10625756950164884652056) (lf 1144030862913814612) (lf 130857722298476) (lf 10625756950164884652056)) (node (lf 95509714830349899516968988) (lf 7084387488397454164012) (lf 95509714830349899516968988) (lf 95509714830349899516968988)) (node (lf 70925010329633) (lf 1062970470351863900) (lf 70925010329633) (lf 70925010329633)) (node (lf 8658083965) (lf 8117450176030667472910) (lf 8658083965) (lf 8658083965))))) (node (node (node (node (lf 548899) (lf 141304359002337) (lf 720660604922314772) (lf 548899)) (node (lf 10699552943005363372067) (lf 125354526933016) (lf 8707854098070271393852) (lf 10699552943005363372067)) (node (lf 9298023808194401632412) (lf 9298023803242437673012) (lf 9298023808194401632412) (lf 9298023808194401632412)) (node (lf 123709890896033) (lf 9445363544462503018504) (lf 123709890896033) (lf 123709890896033))) (node (node (lf 900812294652502148) (lf 3359011) (lf 1153043558988234772) (lf 900812294652502148)) (node (lf 6789194545579406164104) (lf 126455917625396) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 116561655931012) (lf 999897532694511624) (lf 116561655931012) (lf 116561655931012)) (node (lf 16040960235) (lf 8117450172732132589576) (lf 16040960235) (lf 16040960235))) (node (node (lf 10330428900450345598984) (lf 3359079) (lf 8707601881097975398432) (lf 10330428900450345598984)) (node (lf 106114751766697) (lf 7822176177757792567324) (lf 106114751766697) (lf 106114751766697)) (node (lf 14832804051) (lf 129754385448980) (lf 14832804051) (lf 14832804051)) (node (lf 2056439) (lf 90169349013516) (lf 2056439) (lf 2056439))) (node (node (lf 1302559) (lf 963857191004717086) (lf 8191291207615796346916) (lf 1302559)) (node (lf 12953526441) (lf 9150539910550412492830) (lf 12953526441) (lf 12953526441)) (node (lf 68725718556701) (lf 16577593424) (lf 68725718556701) (lf 68725718556701)) (node (lf 114852675792889672658419772) (lf 6936669404126758780942) (lf 114852675792889672658419772) (lf 114852675792889672658419772)))) (node (node (node (lf 2483101701) (lf 3227907) (lf 882793492458504212) (lf 2483101701)) (node (lf 95119098552483) (lf 138548935098396) (lf 8191345275000580702288) (lf 95119098552483)) (node (lf 12819325103) (lf 9150593972437638709312) (lf 12819325103) (lf 12819325103)) (node (lf 7315693605) (lf 936823494652624904) (lf 7315693605) (lf 7315693605))) (node (node (lf 94568470126730) (lf 3424567) (lf 8191093043734633545754) (lf 94568470126730)) (node (lf 59927477723149) (lf 126456722931776) (lf 59927477723149) (lf 59927477723149)) (node (lf 4899512329) (lf 990890333708189708) (lf 4899512329) (lf 4899512329)) (node (lf 139104127590573) (lf 8781713103371979554824) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 102815008792731) (lf 3219847) (lf 8781442900588476366880) (lf 102815008792731)) (node (lf 1482805) (lf 9371720694350722990108) (lf 1482805) (lf 1482805)) (node (lf 1761431) (lf 882803943590625306) (lf 1761431) (lf 1761431)) (node (lf 8389566549) (lf 129751768203276) (lf 8389566549) (lf 8389566549))) (node (node (lf 88521357582479) (lf 1135006070465912884) (lf 120958090969136) (lf 88521357582479)) (node (lf 9224227824150620029082) (lf 7379535391378320605224) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 1135030266232520860) (lf 1112519961656279088) (lf 1135030266232520860) (lf 1135030266232520860)) (node (lf 141304224522429) (lf 8781370833098833657870) (lf 141304224522429) (lf 141304224522429)))) (node (node (node (lf 1006706695) (lf 3260685) (lf 13153894420) (lf 1006706695)) (node (lf 6641602578041397330052) (lf 98967321215016) (lf 8781713150650979549278) (lf 6641602578041397330052)) (node (lf 96718788228421268019740704) (lf 9150621005030519259220) (lf 96718788228421268019740704) (lf 96718788228421268019740704)) (node (lf 13208400242012121219110) (lf 6936696422425988169736) (lf 13208400242012121219110) (lf 13208400242012121219110))) (node (node (lf 10403111059) (lf 3227973) (lf 8191147086930162090010) (lf 10403111059)) (node (lf 1062952877763625100) (lf 123159664394326) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 12175328519692063621130) (lf 882803942785318926) (lf 12175328519692063621130) (lf 12175328519692063621130)) (node (lf 1144045712696983726) (lf 9395404812) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 15944730714125) (lf 11543863340) (lf 8191345248612301635616) (lf 15944730714125)) (node (lf 417815) (lf 9298023790048298139676) (lf 417815) (lf 417815)) (node (lf 16711852233) (lf 12013797408) (lf 16711852233) (lf 16711852233)) (node (lf 1040503) (lf 8781532961585907662860) (lf 1040503) (lf 1040503))) (node (node (lf 1318945) (lf 963880280748900424) (lf 130855037943876) (lf 1318945)) (node (lf 68723839311925) (lf 9298167911833444024360) (lf 68723839311925) (lf 68723839311925)) (node (lf 140202699579551) (lf 990906279244038224) (lf 140202699579551) (lf 140202699579551)) (node (lf 141304358887647) (lf 130851414065166) (lf 141304358887647) (lf 141304358887647)))) (node (node (node (lf 9740061028098481635332) (lf 3490073) (lf 936856480001851412) (lf 9740061028098481635332)) (node (lf 15503515783) (lf 109962706092076) (lf 15503515783) (lf 15503515783)) (node (lf 141300197630113) (lf 806222407751811080) (lf 141300197630113) (lf 141300197630113)) (node (lf 827465) (lf 107761266884616) (lf 827465) (lf 827465))) (node (node (lf 5838725143) (lf 3408215) (lf 8191345245313766752282) (lf 5838725143)) (node (lf 8781505959783715618958) (lf 139654620758136) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 1712328) (lf 1466388) (lf 1712328) (lf 1712328)) (node (lf 7315529777) (lf 7674539165976971395084) (lf 7315529777) (lf 7315529777))) (node (node (lf 88521223397517) (lf 900803497686532120) (lf 129753378816036) (lf 88521223397517)) (node (lf 9076653869361316282518) (lf 9150611967044938924060) (lf 9076653869361316282518) (lf 9076653869361316282518)) (node (lf 8255168603) (lf 846766893926080548) (lf 8255168603) (lf 8255168603)) (node (lf 16980599019) (lf 9445804899425009385484) (lf 16980599019) (lf 16980599019))) (node (node (lf 106113677910173) (lf 1117010364661170262) (lf 7674728336952530599984) (lf 106113677910173)) (node (lf 139101174472891) (lf 9298023798844391161900) (lf 139101174472891) (lf 139101174472891)) (node (lf 70925010214945) (lf 1062971569863491678) (lf 70925010214945) (lf 70925010214945)) (node (lf 70927023808609) (lf 9445615749340171108366) (lf 70927023808609) (lf 70927023808609))))) (node (node (node (node (lf 1204357) (lf 141304224751841) (lf 846761396367736852) (lf 1204357)) (node (lf 1017911383462019235) (lf 94568469331996) (lf 8707800059272789360708) (lf 1017911383462019235)) (node (lf 4362592303) (lf 8412670159695316156468) (lf 4362592303) (lf 4362592303)) (node (lf 17248821409) (lf 78074452492296) (lf 17248821409) (lf 17248821409))) (node (node (lf 1155211) (lf 3309861) (lf 87971265249306) (lf 1155211)) (node (lf 828759099802173576) (lf 105565599039546) (lf 828759099802173576) (lf 828759099802173576)) (node (lf 15503909065) (lf 1153057303420731400) (lf 15503909065) (lf 15503909065)) (node (lf 16846282987) (lf 8117504215927661133832) (lf 16846282987) (lf 16846282987))) (node (node (lf 101715631349897) (lf 3285391) (lf 107762877497376) (lf 101715631349897)) (node (lf 105564995961004) (lf 9150341751067296202780) (lf 105564995961004) (lf 105564995961004)) (node (lf 16443482325) (lf 140749501890580) (lf 16443482325) (lf 16443482325)) (node (lf 2056403) (lf 7674584201973245181964) (lf 2056403) (lf 2056403))) (node (node (lf 34636831121423) (lf 1134993976845107230) (lf 8191345250811324891172) (lf 34636831121423)) (node (lf 16711622825) (lf 9298194927933650157598) (lf 16711622825) (lf 16711622825)) (node (lf 12839492372788973043740) (lf 14899634270) (lf 12839492372788973043740) (lf 12839492372788973043740)) (node (lf 114852675792886373586534460) (lf 8707556835206096961550) (lf 114852675792886373586534460) (lf 114852675792886373586534460)))) (node (node (node (lf 4630618117) (lf 3416479) (lf 1062937480237678612) (lf 4630618117)) (node (lf 125905692565667) (lf 95668115193886) (lf 8707863116264642429008) (lf 125905692565667)) (node (lf 17114325167) (lf 9372062987713613070400) (lf 17114325167) (lf 17114325167)) (node (lf 130307497681061) (lf 1071931485487005704) (lf 130307497681061) (lf 130307497681061))) (node (node (lf 9961593097067773902854) (lf 3391803) (lf 96767358402586) (lf 9961593097067773902854)) (node (lf 130304007577765) (lf 117661166649416) (lf 130304007577765) (lf 130304007577765)) (node (lf 13490495625) (lf 1062947927746248716) (lf 13490495625) (lf 13490495625)) (node (lf 1135037413930598572) (lf 5903597691702104670220) (lf 1135037413930598572) (lf 1135037413930598572))) (node (node (lf 102815008776339) (lf 3441021) (lf 8781496943784004911136) (lf 102815008776339)) (node (lf 93091568007182266614972436) (lf 7084360458003596869660) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (node (lf 14430150857) (lf 1112503467505221658) (lf 14430150857) (lf 14430150857)) (node (lf 16980582645) (lf 7674638245168773726220) (lf 16980582645) (lf 16980582645))) (node (node (lf 122608365609119) (lf 963872584167505978) (lf 140749300564016) (lf 122608365609119)) (node (lf 35738222026805) (lf 7822320299542938452008) (lf 35738222026805) (lf 35738222026805)) (node (lf 69825498701911) (lf 999902477677985843) (lf 69825498701911) (lf 69825498701911)) (node (lf 139104127525053) (lf 7674584203072756809742) (lf 139104127525053) (lf 139104127525053)))) (node (node (node (lf 2617368583) (lf 3211535) (lf 15838576660) (lf 2617368583)) (node (lf 8412526040113556504708) (lf 116559507521576) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 106115691323553) (lf 9298185957018279116896) (lf 106115691323553) (lf 106115691323553)) (node (lf 1108016365720846502) (lf 8191075019440519381000) (lf 1108016365720846502) (lf 1108016365720846502))) (node (node (lf 29139004497941) (lf 3162443) (lf 8781496940485470027802) (lf 29139004497941)) (node (lf 61027123585039) (lf 139652339056726) (lf 61027123585039) (lf 61027123585039)) (node (lf 15705260170) (lf 1112511163281424398) (lf 15705260170) (lf 15705260170)) (node (lf 7449976881) (lf 936825693675880460) (lf 7449976881) (lf 7449976881))) (node (node (lf 51129237069837) (lf 12886040640) (lf 8707863089876363362336) (lf 51129237069837)) (node (lf 1515687) (lf 8412616103305648078876) (lf 1515687) (lf 1515687)) (node (lf 15101141145) (lf 936836688792412192) (lf 15101141145) (lf 15101141145)) (node (lf 2089207) (lf 8707800028486463782924) (lf 2089207) (lf 2089207))) (node (node (lf 35736342749209) (lf 1117002668079775816) (lf 130855843250256) (lf 35736342749209)) (node (lf 33538661785629) (lf 9298275998224501112872) (lf 33538661785629) (lf 33538661785629)) (node (lf 1144037465621446814) (lf 1112518864292118608) (lf 1144037465621446814) (lf 1144037465621446814)) (node (lf 140203773386943) (lf 7674638246268285353998) (lf 140203773386943) (lf 140203773386943)))) (node (node (node (lf 9740205152083657170948) (lf 3277083) (lf 1153029265336860692) (lf 9740205152083657170948)) (node (lf 26940786647049) (lf 125355869110316) (lf 26940786647049) (lf 26940786647049)) (node (lf 9445602264933595480224) (lf 806229004821676040) (lf 9445602264933595480224) (lf 9445602264933595480224)) (node (lf 6778593321) (lf 129751499767816) (lf 6778593321) (lf 6778593321))) (node (node (lf 10671546515) (lf 3178845) (lf 8781650062872800903194) (lf 10671546515)) (node (lf 35737416622125) (lf 7379400274593406222360) (lf 35737416622125) (lf 35737416622125)) (node (lf 14430150867) (lf 135802302988308) (lf 14430150867) (lf 14430150867)) (node (lf 8657707057) (lf 8781343810401557757964) (lf 8657707057) (lf 8657707057))) (node (node (lf 121506572230797) (lf 1035911486507892760) (lf 7674638258362913259556) (lf 121506572230797)) (node (lf 3825639449) (lf 9298275991627431346204) (lf 3825639449) (lf 3825639449)) (node (lf 16846135515) (lf 990882084149420068) (lf 16846135515) (lf 16846135515)) (node (lf 17114816731) (lf 9529622542) (lf 17114816731) (lf 17114816731))) (node (node (lf 106113677893785) (lf 1117015862219309152) (lf 8781532981377116962864) (lf 106113677893785)) (node (lf 139100906021037) (lf 9298276000423524368428) (lf 139100906021037) (lf 139100906021037)) (node (lf 123710025212113) (lf 1071986461673111660) (lf 123710025212113) (lf 123710025212113)) (node (lf 70927023611969) (lf 8781587005880947834894) (lf 70927023611969) (lf 70927023611969)))))) (node (node (node (node (node (lf 286725) (lf 8658067521) (lf 9445723835731228196878) (lf 286725)) (node (lf 1008894837821505688) (lf 1135032459752079460) (lf 8191345257408394657840) (lf 1008894837821505688)) (node (lf 139101174472861) (lf 7084387492795500675124) (lf 139101174472861) (lf 139101174472861)) (node (lf 15101321377) (lf 6493884492663606050824) (lf 15101321377) (lf 15101321377))) (node (node (lf 110512261111941) (lf 3490079) (lf 1153035862406725652) (lf 110512261111941)) (node (lf 97318121824421) (lf 105564793733166) (lf 97318121824421) (lf 97318121824421)) (node (lf 55531042054213) (lf 882803942382665736) (lf 55531042054213) (lf 55531042054213)) (node (lf 13282196221107966115880) (lf 8117360100739585015816) (lf 13282196221107966115880) (lf 13282196221107966115880))) (node (node (lf 7895918115861830975622) (lf 3162463) (lf 90170691190816) (lf 7895918115861830975622)) (node (lf 35737416605737) (lf 9371657643955939688476) (lf 35737416605737) (lf 35737416605737)) (node (lf 14698569875) (lf 135803645329428) (lf 14698569875) (lf 14698569875)) (node (lf 1007667) (lf 6936696424625011425292) (lf 1007667) (lf 1007667))) (node (node (lf 121508719730829) (lf 900805696709787676) (lf 8707709969688055742500) (lf 121508719730829)) (node (lf 3825541145) (lf 7822176178857304195102) (lf 3825541145) (lf 3825541145)) (node (lf 14698569883) (lf 12013928496) (lf 14698569883) (lf 14698569883)) (node (lf 2072701) (lf 990869989521260558) (lf 2072701) (lf 2072701)))) (node (node (node (lf 1204363) (lf 1157564759124410560) (lf 1062934181702746132) (lf 1204363)) (node (lf 55528894341157) (lf 109961632350236) (lf 8781641078763290329156) (lf 55528894341157)) (node (lf 4228243487) (lf 9298023806540972556346) (lf 4228243487) (lf 4228243487)) (node (lf 15772475619) (lf 693629111150739464) (lf 15772475619) (lf 15772475619))) (node (node (lf 1206988890263601156) (lf 3506479) (lf 8707583863400931000346) (lf 1206988890263601156)) (node (lf 59926672416805) (lf 126456320278586) (lf 59926672416805) (lf 59926672416805)) (node (lf 14362935430) (lf 1112473779751305228) (lf 14362935430) (lf 14362935430)) (node (lf 8389501029) (lf 8191345235418162102280) (lf 8389501029) (lf 8389501029))) (node (node (lf 1269787) (lf 3375481) (lf 130852622024736) (lf 1269787)) (node (lf 483379) (lf 7084324429206577840156) (lf 483379) (lf 483379)) (node (lf 12618104422856248672278) (lf 738675004706947098) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 9224480056518695862450) (lf 9445471633052583362572) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 52231030431759) (lf 864790093830291508) (lf 9445732855025110859812) (lf 52231030431759)) (node (lf 11585104750433446281242) (lf 7822194198753371848744) (lf 11585104750433446281242) (lf 11585104750433446281242)) (node (lf 139103053766813) (lf 17180917811) (lf 139103053766813) (lf 139103053766813)) (node (lf 139105067180221) (lf 6493974567954688507918) (lf 139105067180221) (lf 139105067180221)))) (node (node (node (lf 11074084997) (lf 3211529) (lf 882795691481792532) (lf 11074084997)) (node (lf 99517145063557) (lf 123155906297886) (lf 9445804936808404729936) (lf 99517145063557)) (node (lf 35738221944865) (lf 9371900862525073948744) (lf 35738221944865) (lf 35738221944865)) (node (lf 134705543946405) (lf 7231817306008113594376) (lf 134705543946405) (lf 134705543946405))) (node (node (lf 86871016292486) (lf 3326269) (lf 122056126218266) (lf 86871016292486)) (node (lf 130304812884133) (lf 138551887888456) (lf 130304812884133) (lf 130304812884133)) (node (lf 114912455598217) (lf 1153057303689166860) (lf 114912455598217) (lf 114912455598217)) (node (lf 140203773485287) (lf 7674485122781442850828) (lf 140203773485287) (lf 140203773485287))) (node (node (lf 8043618171440365453450) (lf 3441023) (lf 8781532972581023940640) (lf 8043618171440365453450)) (node (lf 9002857885867424759972) (lf 7822257242551085383708) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 15101255833) (lf 1112511164086730778) (lf 15101255833) (lf 15101255833)) (node (lf 16980549845) (lf 7231970430594467725324) (lf 16980549845) (lf 16980549845))) (node (node (lf 122608365592719) (lf 963875882702389312) (lf 129754989428796) (lf 122608365592719)) (node (lf 33539064504349) (lf 9371846801737359360040) (lf 33539064504349) (lf 33539064504349)) (node (lf 105784551419033653416149022) (lf 990899682174271556) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 9335178535360133824700) (lf 9445471634152094990350) (lf 9335178535360133824700) (lf 9335178535360133824700)))) (node (node (node (lf 10134610055) (lf 3195157) (lf 999895880608120852) (lf 10134610055)) (node (lf 3154436131) (lf 136350717116456) (lf 3154436131) (lf 3154436131)) (node (lf 141300197728441) (lf 135800021213210) (lf 141300197728441) (lf 141300197728441)) (node (lf 991335) (lf 7231862342004387381256) (lf 991335) (lf 991335))) (node (node (lf 83418980732527781374738436) (lf 3178833) (lf 8781532969282489057306) (lf 83418980732527781374738436)) (node (lf 131404458762415) (lf 126459138850916) (lf 131404458762415) (lf 131404458762415)) (node (lf 6375989263) (lf 1153057303823384590) (lf 6375989263) (lf 6375989263)) (node (lf 8657952817) (lf 1152998479010889740) (lf 8657952817) (lf 8657952817))) (node (node (lf 33537319477261) (lf 15301959780) (lf 9445804910420125663264) (lf 33537319477261)) (node (lf 1466519) (lf 9150539909450900865052) (lf 1466519) (lf 1466519)) (node (lf 1117015867253227672) (lf 1112518861070893088) (lf 1117015867253227672) (lf 1117015867253227672)) (node (lf 16712114361) (lf 8781641047976964751372) (lf 16712114361) (lf 16712114361))) (node (node (lf 53330676293661) (lf 1026937272601968724) (lf 140752253354076) (lf 53330676293661)) (node (lf 95509714830349899919687724) (lf 8412526040109193527340) (lf 95509714830349899919687724) (lf 95509714830349899919687724)) (node (lf 53332690051105) (lf 999920069864292403) (lf 53332690051105) (lf 53332690051105)) (node (lf 9408965512754617893054) (lf 8117414147233648443406) (lf 9408965512754617893054) (lf 9408965512754617893054))))) (node (node (node (node (lf 548871) (lf 70926620958785) (lf 8781713106670514438158) (lf 548871)) (node (lf 1008911880453062808) (lf 85772107743256) (lf 8781650074967428808752) (lf 1008911880453062808)) (node (lf 7084401006900703232156) (lf 9297996781644673400884) (lf 7084401006900703232156) (lf 7084401006900703232156)) (node (lf 17248821469) (lf 8117197971152999383048) (lf 17248821469) (lf 17248821469))) (node (node (lf 900812293645844612) (lf 3277089) (lf 1153042459476590612) (lf 900812293645844612)) (node (lf 97318121808009) (lf 116560312827956) (lf 97318121808009) (lf 97318121808009)) (node (lf 11953940565910645915652) (lf 990866690986631176) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 7449960547) (lf 8117414143935113560072) (lf 7449960547) (lf 7449960547))) (node (node (lf 31337759285257) (lf 3342687) (lf 7674584212968361459744) (lf 31337759285257)) (node (lf 11215908654132681343016) (lf 6862945485923151052828) (lf 11215908654132681343016) (lf 11215908654132681343016)) (node (lf 51132995510293) (lf 122057803939860) (lf 51132995510293) (lf 51132995510293)) (node (lf 2007267) (lf 8191075021639542636556) (lf 2007267) (lf 2007267))) (node (node (lf 8117414157133615939724) (lf 1144000076588236828) (lf 8781532974780047196196) (lf 8117414157133615939724)) (node (lf 12416622761) (lf 9371783745845017919518) (lf 12416622761) (lf 12416622761)) (node (lf 68725987057749) (lf 13959299123) (lf 68725987057749) (lf 68725987057749)) (node (lf 70926889361469) (lf 6051225688587089690638) (lf 70926889361469) (lf 70926889361469)))) (node (node (node (lf 1089541) (lf 1157563659344150720) (lf 10737680404) (lf 1089541)) (node (lf 88255274414891845003001860) (lf 125354795368476) (lf 8781713136357328388164) (lf 88255274414891845003001860)) (node (lf 12953575599) (lf 9298167921729048674362) (lf 12953575599) (lf 12953575599)) (node (lf 1876069) (lf 792708304429285384) (lf 1876069) (lf 1876069))) (node (node (lf 774704907278172292) (lf 3391797) (lf 7231862351899992031258) (lf 774704907278172292)) (node (lf 33538124849165) (lf 109964048269376) (lf 33538124849165) (lf 33538124849165)) (node (lf 1646665) (lf 882803942651101196) (lf 1646665) (lf 1646665)) (node (lf 139104127639781) (lf 8707863076682223829000) (lf 139104127639781) (lf 139104127639781))) (node (node (lf 85232590957988797898440714) (lf 3473785) (lf 8117360113933724549152) (lf 85232590957988797898440714)) (node (lf 1532083) (lf 8412490002516081475612) (lf 1532083) (lf 1532083)) (node (lf 1761491) (lf 792718200235491354) (lf 1761491) (lf 1761491)) (node (lf 8121131093) (lf 114358605185036) (lf 8121131093) (lf 8121131093))) (node (node (lf 88521357615247) (lf 1026919680415924276) (lf 103365904662576) (lf 88521357615247)) (node (lf 138001528610971) (lf 9297942731852075089960) (lf 138001528610971) (lf 138001528610971)) (node (lf 139103053717661) (lf 1112503468981616688) (lf 139103053717661) (lf 139103053717661)) (node (lf 141304224719037) (lf 8117288046444081840142) (lf 141304224719037) (lf 141304224719037)))) (node (node (node (lf 13221798021) (lf 3178765) (lf 1062939679260966932) (lf 13221798021)) (node (lf 125906229502117) (lf 139648580960286) (lf 8781713149551467921500) (lf 125906229502117)) (node (lf 70922862469153) (lf 9298276015816687157320) (lf 70922862469153) (lf 70922862469153)) (node (lf 1099004218327990436) (lf 8707556831907562078216) (lf 1099004218327990436) (lf 1099004218327990436))) (node (node (lf 1812111379) (lf 3547567) (lf 7231916395095520575514) (lf 1812111379)) (node (lf 1062952877965025444) (lf 136353669906516) (lf 1062952877965025444) (lf 1062952877965025444)) (node (lf 647179) (lf 12013649934) (lf 647179) (lf 647179)) (node (lf 131407344877742) (lf 9445372553860781031436) (lf 131407344877742) (lf 131407344877742))) (node (node (lf 18143888236557) (lf 10604339230) (lf 8707800039481580060704) (lf 18143888236557)) (node (lf 466995) (lf 9150422815860589019164) (lf 466995) (lf 466995)) (node (lf 15101239497) (lf 738678303241830432) (lf 15101239497) (lf 15101239497)) (node (lf 16443416757) (lf 8117450174931155845132) (lf 16443416757) (lf 16443416757))) (node (node (lf 8191210140627843104910) (lf 1135012668542779456) (lf 120959433146436) (lf 8191210140627843104910)) (node (lf 68723570860061) (lf 9298113868637915480104) (lf 68723570860061) (lf 68723570860061)) (node (lf 140202833862815) (lf 1153029268759904324) (lf 140202833862815) (lf 140202833862815)) (node (lf 115457138711704186634747966) (lf 114358739402766) (lf 115457138711704186634747966) (lf 115457138711704186634747966)))) (node (node (node (lf 1368199) (lf 3375385) (lf 990895278289027092) (lf 1368199)) (node (lf 15503532199) (lf 98967589650476) (lf 15503532199) (lf 15503532199)) (node (lf 106115288670369) (lf 135803645329459) (lf 106115288670369) (lf 106115288670369)) (node (lf 8121016361) (lf 9445471630853560107016) (lf 8121016361) (lf 8121016361))) (node (node (lf 1237015) (lf 3342673) (lf 8707800036183045177370) (lf 1237015)) (node (lf 855780697969049742) (lf 136354877866086) (lf 855780697969049742) (lf 855780697969049742)) (node (lf 1513262256791076936) (lf 87964353036308) (lf 1513262256791076936) (lf 1513262256791076936)) (node (lf 892977) (lf 6493947545257412608012) (lf 892977) (lf 892977))) (node (node (lf 51129237020685) (lf 774702708119928856) (lf 114360215797796) (lf 51129237020685)) (node (lf 1368215) (lf 9150593952646429409308) (lf 1368215) (lf 1368215)) (node (lf 1794139) (lf 11006271524) (lf 1794139) (lf 1794139)) (node (lf 8389615675) (lf 9445732841830971326476) (lf 8389615675) (lf 8389615675))) (node (node (lf 10625756967207516225564) (lf 1008923973604081750) (lf 140753461313646) (lf 10625756967207516225564)) (node (lf 106115557187765) (lf 9150422824656682041388) (lf 106115557187765) (lf 106115557187765)) (node (lf 70925010313297) (lf 1112518865097424988) (lf 70925010313297) (lf 70925010313297)) (node (lf 70927023841377) (lf 8191237152325639897102) (lf 70927023841377) (lf 70927023841377))))) (node (node (node (node (lf 77978150488493595035746308) (lf 141304359002305) (lf 738675003700232212) (lf 77978150488493595035746308)) (node (lf 11208532131) (lf 136349643374616) (lf 8781641074365243818044) (lf 11208532131)) (node (lf 9298010295745849426076) (lf 9371810779537410097204) (lf 9298010295745849426076) (lf 9298010295745849426076)) (node (lf 141302345474209) (lf 639585915219591176) (lf 141302345474209) (lf 141302345474209))) (node (node (lf 106507) (lf 3178789) (lf 1071986461069115412) (lf 106507)) (node (lf 828759099802173604) (lf 136351522422836) (lf 828759099802173604) (lf 828759099802173604)) (node (lf 125357748953220) (lf 1062947927477813256) (lf 125357748953220) (lf 125357748953220)) (node (lf 15906726115) (lf 8191237149027105013768) (lf 15906726115) (lf 15906726115))) (node (node (lf 88520954929289) (lf 3309929) (lf 8781388857392947822624) (lf 88520954929289)) (node (lf 864788446912544936) (lf 8264898035527627112476) (lf 864788446912544936) (lf 864788446912544936)) (node (lf 14295916741) (lf 129750358917140) (lf 14295916741) (lf 14295916741)) (node (lf 2023651) (lf 6493992581253686394892) (lf 2023651) (lf 2023651))) (node (node (lf 18144022454287) (lf 1008893187278503966) (lf 8707800041680603316260) (lf 18144022454287)) (node (lf 12953526425) (lf 9298113863140357341214) (lf 12953526425) (lf 12953526425)) (node (lf 12839492374438441861204) (lf 14764703795) (lf 12839492374438441861204) (lf 12839492374438441861204)) (node (lf 114852675792889672658288700) (lf 7231817309306648477710) (lf 114852675792889672658288700) (lf 114852675792889672658288700)))) (node (node (node (lf 4630585349) (lf 3252619) (lf 936836688792256532) (lf 4630585349)) (node (lf 99517145063587) (lf 139648446742556) (lf 8707854109065387671632) (lf 99517145063587)) (node (lf 12819325087) (lf 9298167925027583557696) (lf 12819325087) (lf 12819325087)) (node (lf 6778560549) (lf 990866690986377224) (lf 6778560549) (lf 6778560549))) (node (node (lf 774704907278172292) (lf 3506487) (lf 8707601877799440515098) (lf 774704907278172292)) (node (lf 11068532865974057410596) (lf 136352327729216) (lf 11068532865974057410596) (lf 11068532865974057410596)) (node (lf 5436416009) (lf 1112510063635562508) (lf 5436416009) (lf 5436416009)) (node (lf 138554371817700) (lf 9445795890026731372552) (lf 138554371817700) (lf 138554371817700))) (node (node (lf 120407194837147) (lf 3375485) (lf 8117414157129253093408) (lf 120407194837147)) (node (lf 33538661720085) (lf 9150368772665060474908) (lf 33538661720085) (lf 33538661720085)) (node (lf 14967038163) (lf 936833390257528858) (lf 14967038163) (lf 14967038163)) (node (lf 8389566517) (lf 130851279847436) (lf 8389566517) (lf 8389566517))) (node (node (lf 122606352326807) (lf 1144013270727770164) (lf 122057602613296) (lf 122606352326807)) (node (lf 1126003273486450842) (lf 7822257249148155150376) (lf 1126003273486450842) (lf 1126003273486450842)) (node (lf 1135028616763703452) (lf 882808893070671932) (lf 1135028616763703452) (lf 1135028616763703452)) (node (lf 139104664527069) (lf 6493992582353198022670) (lf 139104664527069) (lf 139104664527069)))) (node (node (node (lf 1543577607) (lf 3293453) (lf 13959299092) (lf 1543577607)) (node (lf 8412526040113757855906) (lf 102265856147496) (lf 9445795937305731367006) (lf 8412526040113757855906)) (node (lf 106115691421873) (lf 9298276022413756923988) (lf 106115691421873) (lf 106115691421873)) (node (lf 16040911075) (lf 7231844327605877866504) (lf 16040911075) (lf 16040911075))) (node (node (lf 14161240211) (lf 3260741) (lf 8707655920994969059354) (lf 14161240211)) (node (lf 1433647) (lf 125358687682646) (lf 1433647) (lf 1433647)) (node (lf 1925339) (lf 936847138313863182) (lf 1925339) (lf 1925339)) (node (lf 909421) (lf 792710503452540940) (lf 909421) (lf 909421))) (node (node (lf 33537051025429) (lf 11678081070) (lf 8707854082677108604960) (lf 33537051025429)) (node (lf 93696104730989123072213014) (lf 9371810766343270563868) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (node (lf 14295834777) (lf 16577200160) (lf 14295834777) (lf 14295834777)) (node (lf 974951) (lf 9445615748240659480588) (lf 974951) (lf 974951))) (node (node (lf 18144022470681) (lf 1008916277022687304) (lf 120960238452816) (lf 18144022470681)) (node (lf 35738221912093) (lf 8486529186987256873000) (lf 35738221912093) (lf 35738221912093)) (node (lf 1144037465621479638) (lf 1112510068198965328) (lf 1144037465621479638) (lf 1144037465621479638)) (node (lf 141304358887615) (lf 140747018862606) (lf 141304358887615) (lf 141304358887615)))) (node (node (node (lf 9740205143286557491204) (lf 3162395) (lf 990899676335603732) (lf 9740205143286557491204)) (node (lf 1384489) (lf 116559775957036) (lf 1384489) (lf 1384489)) (node (lf 7121298999747529801888) (lf 1112467182413004808) (lf 7121298999747529801888) (lf 7121298999747529801888)) (node (lf 827433) (lf 114358336749576) (lf 827433) (lf 827433))) (node (node (lf 10268893331) (lf 3424599) (lf 8707854079378573721626) (lf 10268893331)) (node (lf 1071961176664227982) (lf 139654889193596) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 1835217) (lf 96760446189588) (lf 1835217) (lf 1835217)) (node (lf 1056849) (lf 8117261023746805940236) (lf 1056849) (lf 1056849))) (node (node (lf 103914654638235) (lf 963853892469833752) (lf 130852890460196) (lf 103914654638235)) (node (lf 1515577) (lf 9298185919634883772444) (lf 1515577) (lf 1515577)) (node (lf 6376087579) (lf 882803944261713956) (lf 6376087579) (lf 6376087579)) (node (lf 16980599003) (lf 693632409685622798) (lf 16980599003) (lf 16980599003))) (node (node (lf 123705863954589) (lf 1135024763170685014) (lf 8117450194722365145136) (lf 123705863954589)) (node (lf 103916399665309) (lf 9371810775139363586092) (lf 103916399665309) (lf 103916399665309)) (node (lf 12987084341976450695200) (lf 1112518865231642718) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 70927023808577) (lf 8117504219226196017166) (lf 70927023808577) (lf 70927023808577))))) (node (node (node (node (lf 1335429) (lf 141304224751809) (lf 882790193923571732) (lf 1335429)) (node (lf 1351717) (lf 95667980976156) (lf 8781587035567761784900) (lf 1351717)) (node (lf 8523358271) (lf 9298167918430513791028) (lf 8523358271) (lf 8523358271)) (node (lf 141302345375905) (lf 6936615357632695353352) (lf 141302345375905) (lf 141302345375905))) (node (node (lf 1171595) (lf 3457321) (lf 6936696432321592819738) (lf 1171595)) (node (lf 828759099802157192) (lf 109963645616186) (lf 828759099802157192) (lf 828759099802157192)) (node (lf 14430052487) (lf 806222408020246540) (lf 14430052487) (lf 14430052487)) (node (lf 1126030764565946594) (lf 8191291192222633558024) (lf 1126030764565946594) (lf 1126030764565946594))) (node (node (lf 10805780617) (lf 3482023) (lf 114359947362336) (lf 10805780617)) (node (lf 105564995961000) (lf 9297915703657241051164) (lf 105564995961000) (lf 105564995961000)) (node (lf 16443416773) (lf 140754065293332) (lf 16443416773) (lf 16443416773)) (node (lf 2056371) (lf 8117306059743079727116) (lf 2056371) (lf 2056371))) (node (node (lf 52229017165839) (lf 1144001176099864606) (lf 8707854084876131860516) (lf 52229017165839)) (node (lf 16711622809) (lf 9372080983420424912926) (lf 16711622809) (lf 16711622809)) (node (lf 12839492374438441811996) (lf 15839158380) (lf 12839492374438441811996) (lf 12839492374438441811996)) (node (lf 141304224768237) (lf 8781343811501069385742) (lf 141304224768237) (lf 141304224768237)))) (node (node (node (lf 2483200005) (lf 3514795) (lf 1071944679626637332) (lf 2483200005)) (node (lf 125906229436579) (lf 98966650126366) (lf 8781650092559614853200) (lf 125906229436579)) (node (lf 17114325151) (lf 9372081002112122585152) (lf 17114325151) (lf 17114325151)) (node (lf 125909316706469) (lf 1152996279987634184) (lf 125909316706469) (lf 125909316706469))) (node (node (lf 9961593105863866925062) (lf 3440955) (lf 103364428267546) (lf 9961593105863866925062)) (node (lf 103915728511117) (lf 123158724870216) (lf 103915728511117) (lf 103915728511117)) (node (lf 1712329) (lf 1112518859728715788) (lf 1712329) (lf 1712329)) (node (lf 138554371768492) (lf 6051171644292049518604) (lf 138554371768492) (lf 138554371768492))) (node (node (lf 120409073901723) (lf 3539325) (lf 7674728328156437577760) (lf 120409073901723)) (node (lf 103916265447589) (lf 8264952078723155656732) (lf 103916265447589) (lf 103916265447589)) (node (lf 16711868629) (lf 990876586591281178) (lf 16711868629) (lf 16711868629)) (node (lf 16712114405) (lf 8117360102938608271372) (lf 16712114405) (lf 16712114405))) (node (node (lf 87421577519247) (lf 1008908580441292858) (lf 107764756545596) (lf 87421577519247)) (node (lf 35738222026797) (lf 8412616109902717845544) (lf 35738222026797) (lf 35738222026797)) (node (lf 53332690001951) (lf 1112518862949941308) (lf 53332690001951) (lf 53332690001951)) (node (lf 9445872513900345131228) (lf 8117306060842591354894) (lf 9445872513900345131228) (lf 9445872513900345131228)))) (node (node (node (lf 9597689991) (lf 3244303) (lf 15972810772) (lf 9597689991)) (node (lf 8412526040113757855876) (lf 117659019165736) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 141300197744817) (lf 9372063005305799114848) (lf 141300197744817) (lf 141300197744817)) (node (lf 843877) (lf 8707583853505326350344) (lf 843877) (lf 843877))) (node (node (lf 46731190542357) (lf 3195211) (lf 7674728324857902694426) (lf 46731190542357)) (node (lf 11142328850567662002214) (lf 125359358771296) (lf 11142328850567662002214) (lf 11142328850567662002214)) (node (lf 6376005711) (lf 1112518859862933518) (lf 6376005711) (lf 6376005711)) (node (lf 1056879) (lf 990868890009632780) (lf 1056879) (lf 1056879))) (node (node (lf 51131384569883) (lf 13422911560) (lf 8781650066171335786528) (lf 51131384569883)) (node (lf 1515671) (lf 8486403079600620503068) (lf 1515671) (lf 1515671)) (node (lf 16711950489) (lf 936847139521822752) (lf 16711950489) (lf 16711950489)) (node (lf 2023655) (lf 8781587004781436207116) (lf 2023655) (lf 2023655))) (node (node (lf 53328528793625) (lf 1135017066589290568) (lf 140751448047696) (lf 53328528793625)) (node (lf 68723570810925) (lf 9372062974519473537064) (lf 68723570810925) (lf 68723570810925)) (node (lf 1144036915530088606) (lf 1071971072536854608) (lf 1144036915530088606) (lf 1144036915530088606)) (node (lf 9445881521099734106334) (lf 8117360104038119899150) (lf 9445881521099734106334) (lf 9445881521099734106334)))) (node (node (node (lf 92919001325703) (lf 3326235) (lf 990906273405468692) (lf 92919001325703)) (node (lf 3288670245) (lf 136350985551916) (lf 3288670245) (lf 3288670245)) (node (lf 9445602264933327044768) (lf 806234502379896840) (lf 9445602264933327044768) (lf 9445602264933327044768)) (node (lf 991305) (lf 130851011411976) (lf 991305) (lf 991305))) (node (node (lf 14429642899) (lf 3195229) (lf 9445732849527552720922) (lf 14429642899)) (node (lf 3288719405) (lf 9150287705672744402968) (lf 3288719405) (lf 3288719405)) (node (lf 14698586323) (lf 107764152565780) (lf 14698586323) (lf 14698586323)) (node (lf 1007733) (lf 9445426597056309575692) (lf 1007733) (lf 1007733))) (node (node (lf 121508719730843) (lf 1116976279800709144) (lf 8117360116132747804708) (lf 121508719730843)) (node (lf 8120639541) (lf 9372062967922403770396) (lf 8120639541) (lf 8120639541)) (node (lf 14832853147) (lf 999889283538378788) (lf 14832853147) (lf 14832853147)) (node (lf 17114816699) (lf 792711602964168718) (lf 17114816699) (lf 17114816699))) (node (node (lf 123705863938201) (lf 1135030260728823904) (lf 8117504237917893689392) (lf 123705863938201)) (node (lf 106115557138605) (lf 9372062976718496792620) (lf 106115557138605) (lf 106115557138605)) (node (lf 141302345490653) (lf 1153051258992459884) (lf 141302345490653) (lf 141302345490653)) (node (lf 8658067577) (lf 9445669792535699652622) (lf 8658067577) (lf 8658067577)))))) (node (node (node (node (node (lf 548869) (lf 70926889394241) (lf 8707863079980758712334) (lf 548869)) (node (lf 8265006124671624773784) (lf 1117019160754192486) (lf 8707854091473201627184) (lf 8265006124671624773784)) (node (lf 103915996946589) (lf 8264979113515059462196) (lf 103915996946589) (lf 103915996946589)) (node (lf 123710025113761) (lf 6936606350433440595976) (lf 123710025113761) (lf 123710025113761))) (node (node (lf 110512261243017) (lf 3178785) (lf 999920069864292372) (lf 110512261243017)) (node (lf 92919941079177) (lf 102266661453876) (lf 92919941079177) (lf 92919941079177)) (node (lf 11953940565910847266882) (lf 1112496869227397128) (lf 11953940565910847266882) (lf 11953940565910847266882)) (node (lf 1925227) (lf 8191147077034557440008) (lf 1925227) (lf 1925227))) (node (node (lf 1253401) (lf 3211615) (lf 6493992592248802672672) (lf 1253401)) (node (lf 3288703017) (lf 6346436651858344083484) (lf 3288703017) (lf 3288703017)) (node (lf 981902380739747986) (lf 120952453488660) (lf 981902380739747986) (lf 981902380739747986)) (node (lf 111830139851395718072385586) (lf 7231844329804901122060) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 846764701413228684) (lf 954848892238331932) (lf 7674728330355460833316) (lf 846764701413228684)) (node (lf 8120639529) (lf 9150341752166807830558) (lf 8120639529) (lf 8120639529)) (node (lf 16846119067) (lf 12616958003) (lf 16846119067) (lf 16846119067)) (node (lf 70926889607261) (lf 999877188910219278) (lf 70926889607261) (lf 70926889607261)))) (node (node (node (lf 1335435) (lf 9482770506747171569856) (lf 1071941381091704852) (lf 1335435)) (node (lf 88253503491431971867082756) (lf 116558702215196) (lf 9445723865418042146884) (lf 88253503491431971867082756)) (node (lf 8523341871) (lf 8412670162993851039802) (lf 8523341871) (lf 8523341871)) (node (lf 15504007331) (lf 720650709317615624) (lf 15504007331) (lf 15504007331))) (node (node (lf 1206988891270258698) (lf 3178801) (lf 90170288537626) (lf 1206988891270258698)) (node (lf 33538393350157) (lf 136351925076026) (lf 33538393350157) (lf 33538393350157)) (node (lf 15436677254) (lf 1112477078286237708) (lf 15436677254) (lf 15436677254)) (node (lf 8389500973) (lf 8707854069482969071624) (lf 8389500973) (lf 8389500973))) (node (node (lf 32437673631771) (lf 3408249) (lf 140748226822176) (lf 32437673631771)) (node (lf 417827) (lf 7379472334386467536924) (lf 417827) (lf 417827)) (node (lf 1540295949585891350) (lf 806234503587856410) (lf 1540295949585891350) (lf 1540295949585891350)) (node (lf 2007157) (lf 96766418878476) (lf 2007157) (lf 2007157))) (node (node (lf 86441664369572614550798358) (lf 900818890849321012) (lf 8781713118765142343716) (lf 86441664369572614550798358)) (node (lf 105016045559963) (lf 9297933724652820332584) (lf 105016045559963) (lf 105016045559963)) (node (lf 139103322218709) (lf 17181892736) (lf 139103322218709) (lf 139103322218709)) (node (lf 139105067049149) (lf 6936696425724523053070) (lf 139105067049149) (lf 139105067049149)))) (node (node (node (lf 13221568645) (lf 3227913) (lf 936838887815544852) (lf 13221568645)) (node (lf 125906229469349) (lf 125354929586206) (lf 8707863122861712195676) (lf 125906229469349)) (node (lf 70922862567473) (lf 8486529204579442917448) (lf 70922862567473) (lf 70922862567473)) (node (lf 1099008066820260036) (lf 7674539163777948139528) (lf 1099008066820260036) (lf 1099008066820260036))) (node (node (lf 95667109314694) (lf 3350935) (lf 129752707727386) (lf 95667109314694)) (node (lf 130303739076749) (lf 139651399532616) (lf 130303739076749) (lf 130303739076749)) (node (lf 13490495625) (lf 98415820308494) (lf 13490495625) (lf 13490495625)) (node (lf 131407411994799) (lf 8190993956846249820172) (lf 131407411994799) (lf 131407411994799))) (node (node (lf 8043618172539877081226) (lf 3539327) (lf 9445615759235775758368) (lf 8043618172539877081226)) (node (lf 1098981675520925874) (lf 8264979100320919928860) (lf 1098981675520925874) (lf 1098981675520925874)) (node (lf 16711868617) (lf 1062947928685772826) (lf 16711868617) (lf 16711868617)) (node (lf 16980549813) (lf 8117414146134136815628) (lf 16980549813) (lf 16980549813))) (node (node (lf 7010483411371519295630) (lf 1008911878976176192) (lf 130854501072956) (lf 7010483411371519295630)) (node (lf 68723570860085) (lf 8265096200508301541416) (lf 68723570860085) (lf 68723570860085)) (node (lf 105785658228184424664186910) (lf 999906881429028932) (lf 105785658228184424664186910) (lf 105785658228184424664186910)) (node (lf 9445872510601273245884) (lf 96766553096206) (lf 9445872510601273245884) (lf 9445872510601273245884)))) (node (node (node (lf 11208351879) (lf 3227925) (lf 1062946276330831892) (lf 11208351879)) (node (lf 11342766243) (lf 138549740404776) (lf 11342766243) (lf 11342766243)) (node (lf 106115557105825) (lf 135800423866400) (lf 106115557105825) (lf 106115557105825)) (node (lf 843849) (lf 8117306057544056471560) (lf 843849) (lf 843849))) (node (node (lf 83418980840616371656237074) (lf 3211601) (lf 9445615755937240875034) (lf 83418980840616371656237074)) (node (lf 131403519221903) (lf 136354743648356) (lf 131403519221903) (lf 131403519221903)) (node (lf 7449731087) (lf 84665818103828) (lf 7449731087) (lf 7449731087)) (node (lf 7449747505) (lf 5903651734897633214476) (lf 7449747505) (lf 7449747505))) (node (node (lf 51129505521677) (lf 16644137080) (lf 96768029491236) (lf 51129505521677)) (node (lf 1564839) (lf 9298113862040845713436) (lf 1564839) (lf 1564839)) (node (lf 1117010369560772760) (lf 1071944679626792992) (lf 1117010369560772760) (lf 1117010369560772760)) (node (lf 17249018041) (lf 9445723834631716569100) (lf 17249018041) (lf 17249018041))) (node (node (lf 53330676293657) (lf 1117009265149542484) (lf 129757271130206) (lf 53330676293657)) (node (lf 95509714830349899919622172) (lf 9297969755648862617644) (lf 95509714830349899919622172) (lf 95509714830349899919622172)) (node (lf 70925010329681) (lf 999920075568562268) (lf 70925010329681) (lf 70925010329681)) (node (lf 2105473) (lf 8781496933888400261134) (lf 2105473) (lf 2105473))))) (node (node (node (node (lf 286739) (lf 8657838145) (lf 9445795893325266255886) (lf 286739)) (node (lf 2617548835) (lf 92369177608216) (lf 8117450201319434911804) (lf 2617548835)) (node (lf 9298023808194401697964) (lf 7896071253637961613364) (lf 9298023808194401697964) (lf 9298023808194401697964)) (node (lf 15101304993) (lf 8190984947447971807240) (lf 15101304993) (lf 15101304993))) (node (node (lf 7379454317793297612932) (lf 3293473) (lf 1062971565098647572) (lf 7379454317793297612932)) (node (lf 101716168319113) (lf 123157382692916) (lf 101716168319113) (lf 101716168319113)) (node (lf 125908377215173) (lf 990890333439754248) (lf 125908377215173) (lf 125908377215173)) (node (lf 8255299691) (lf 8707709954294892953608) (lf 8255299691) (lf 8255299691))) (node (node (lf 10330428900450345598996) (lf 3440993) (lf 8117306070738196004896) (lf 10330428900450345598996)) (node (lf 106114751783085) (lf 7084306414808068325404) (lf 106114751783085) (lf 106114751783085)) (node (lf 12544308438262509879364) (lf 135804584968212) (lf 12544308438262509879364) (lf 12544308438262509879364)) (node (lf 2007251) (lf 8707583855704349605900) (lf 2007251) (lf 2007251))) (node (node (lf 990895282651873420) (lf 864777999202385950) (lf 9445615761434799013924) (lf 990895282651873420)) (node (lf 12416622745) (lf 8265006123018195828766) (lf 12416622745) (lf 12416622745)) (node (lf 53332555767837) (lf 13960110160) (lf 53332555767837) (lf 53332555767837)) (node (lf 68726792364093) (lf 84671925010446) (lf 68726792364093) (lf 68726792364093)))) (node (node (node (lf 872488965) (lf 3162371) (lf 792721498568917012) (lf 872488965)) (node (lf 88255274414894044026257412) (lf 126454307012636) (lf 9445795923012080205892) (lf 88255274414894044026257412)) (node (lf 12953575583) (lf 9298276008120105762874) (lf 12953575583) (lf 12953575583)) (node (lf 6778806341) (lf 846751500763037704) (lf 6778806341) (lf 6778806341))) (node (node (lf 85771370446980) (lf 3522869) (lf 7674584209669826576410) (lf 85771370446980)) (node (lf 59927477723173) (lf 123158187999296) (lf 59927477723173) (lf 59927477723173)) (node (lf 5436416069) (lf 936847138179645452) (lf 5436416069) (lf 5436416069)) (node (lf 130307900350637) (lf 8781650052977196253192) (lf 130307900350637) (lf 130307900350637))) (node (node (lf 85232590957989897410068490) (lf 3506553) (lf 8191147090228696973344) (lf 85232590957989897410068490)) (node (lf 1466531) (lf 9150359765465805717532) (lf 1466531) (lf 1466531)) (node (lf 1827031) (lf 846761396367941658) (lf 1827031) (lf 1827031)) (node (lf 8121131061) (lf 120955675049996) (lf 8121131061) (lf 8121131061))) (node (node (lf 105014166282395) (lf 1116991672963498036) (lf 107763951239216) (lf 105014166282395)) (node (lf 855787295844221082) (lf 7084360464600666636328) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 1135030266232520916) (lf 990888681219186736) (lf 1135030266232520916) (lf 1135030266232520916)) (node (lf 141304224653533) (lf 8191075022739054264334) (lf 141304224653533) (lf 141304224653533)))) (node (node (node (lf 882795696314450053) (lf 3195149) (lf 1071946878649925652) (lf 882795696314450053)) (node (lf 125905692565637) (lf 94569274638376) (lf 9445795936206219739228) (lf 125905692565637)) (node (lf 96716463925156082222497824) (lf 8412724220483030745172) (lf 96716463925156082222497824) (lf 96716463925156082222497824)) (node (lf 9003074083391570215076) (lf 9445426594857286320136) (lf 9003074083391570215076) (lf 9003074083391570215076))) (node (node (lf 1812127763) (lf 3178821) (lf 7674638252865355120666) (lf 1812127763)) (node (lf 1062946280693858444) (lf 138552693194836) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 745539) (lf 1112485874513608718) (lf 745539) (lf 745539)) (node (lf 139654017663150) (lf 693631310173995020) (lf 139654017663150) (lf 139654017663150))) (node (node (lf 33537319477275) (lf 10603749406) (lf 8781587015776552484896) (lf 33537319477275)) (node (lf 516153) (lf 9297996768450533867548) (lf 516153) (lf 516153)) (node (lf 16711950549) (lf 1112479278651703328) (lf 16711950549) (lf 16711950549)) (node (lf 9298276040562678857908) (lf 8191237151226128269324) (lf 9298276040562678857908) (lf 9298276040562678857908))) (node (node (lf 8191210140627843072142) (lf 1144019867797536832) (lf 122058944790596) (lf 8191210140627843072142)) (node (lf 35738221977645) (lf 9371900844932887904296) (lf 35738221977645) (lf 35738221977645)) (node (lf 140202699612375) (lf 1153057307447263300) (lf 140202699612375) (lf 140202699612375)) (node (lf 115457138711704186634616894) (lf 120955809267726) (lf 115457138711704186634616894) (lf 115457138711704186634616894)))) (node (node (node (lf 1122313) (lf 3408153) (lf 1062952873400696852) (lf 1122313)) (node (lf 15503515811) (lf 102266124582956) (lf 15503515811) (lf 15503515811)) (node (lf 141300197695665) (lf 135804450734131) (lf 141300197695665) (lf 141300197695665)) (node (lf 6912811049) (lf 96766150443016) (lf 6912811049) (lf 6912811049))) (node (node (lf 2080579607) (lf 3424597) (lf 8781587012478017601562) (lf 2080579607)) (node (lf 1071953480082833550) (lf 138553901154406) (lf 1071953480082833550) (lf 1071953480082833550)) (node (lf 15034097864) (lf 135800423710740) (lf 15034097864) (lf 15034097864)) (node (lf 8657936465) (lf 6936669403027247153164) (lf 8657936465) (lf 8657936465))) (node (node (lf 51131384569877) (lf 810731505138958360) (lf 120957285662756) (lf 51131384569877)) (node (lf 2023591) (lf 9298167905236374257692) (lf 2023591) (lf 2023591)) (node (lf 6376104027) (lf 12013830180) (lf 6376104027) (lf 6376104027)) (node (lf 8523833403) (lf 8781713105571002810380) (lf 8523833403) (lf 8523833403))) (node (node (lf 10625756967207516209176) (lf 1026938372113596502) (lf 8117414165925346115632) (lf 10625756967207516209176)) (node (lf 106115557187757) (lf 9297996777246626889772) (lf 106115557187757) (lf 106115557187757)) (node (lf 53332555735073) (lf 1153042462899437660) (lf 53332555735073) (lf 53332555735073)) (node (lf 70927023841345) (lf 8707745986390446866446) (lf 70927023841345) (lf 70927023841345))))) (node (node (node (node (lf 1106053) (lf 141304358969537) (lf 10334978068) (lf 1106053)) (node (lf 15235063971) (lf 86871887822876) (lf 8117504248913009967172) (lf 15235063971)) (node (lf 9298023808193998979228) (lf 8412616116499787612212) (lf 9298023808193998979228) (lf 9298023808193998979228)) (node (lf 17248821457) (lf 5682236760618164142088) (lf 17248821457) (lf 17248821457))) (node (node (lf 122891) (lf 3195173) (lf 1153051255569743892) (lf 122891)) (node (lf 792726454291169416) (lf 138550545711156) (lf 792726454291169416) (lf 792726454291169416)) (node (lf 1026937276696404100) (lf 1112518859460280328) (lf 1026937276696404100) (lf 1026937276696404100)) (node (lf 16846266603) (lf 8781532959386884407304) (lf 16846266603) (lf 16846266603))) (node (node (lf 10805780631) (lf 3391851) (lf 96767761055776) (lf 10805780631)) (node (lf 864788446912544936) (lf 8412471988117571960860) (lf 864788446912544936) (lf 864788446912544936)) (node (lf 121510330785989) (lf 135805524606996) (lf 121510330785989) (lf 121510330785989)) (node (lf 2023603) (lf 6936714439023520940044) (lf 2023603) (lf 2023603))) (node (node (lf 52229017165851) (lf 1035914785042776094) (lf 8781587017975575740452) (lf 52229017165851)) (node (lf 16711688377) (lf 9371954882630858309662) (lf 16711688377) (lf 16711688377)) (node (lf 12839366271999406669852) (lf 14765416540) (lf 12839366271999406669852) (lf 12839366271999406669852)) (node (lf 114852675792889672121417788) (lf 7674539167076483022862) (lf 114852675792889672121417788) (lf 114852675792889672121417788)))) (node (node (node (lf 1409392645) (lf 3318163) (lf 990879885126008852) (lf 1409392645)) (node (lf 125905424130211) (lf 92369580261406) (lf 8781641085360360095824) (lf 125905424130211)) (node (lf 17114325179) (lf 9371954901322555981888) (lf 17114325179) (lf 17114325179)) (node (lf 59930162274341) (lf 999873890375335944) (lf 59930162274341) (lf 59930162274341))) (node (node (lf 1171471) (lf 3522871) (lf 8781388854094412939290) (lf 1171471)) (node (lf 103915728511141) (lf 138551351017536) (lf 103915728511141) (lf 103915728511141)) (node (lf 14027399365) (lf 999897532962947084) (lf 14027399365) (lf 14027399365)) (node (lf 130307833233580) (lf 9445804897225986129928) (lf 130307833233580) (lf 130307833233580))) (node (node (lf 102814874558611) (lf 3391869) (lf 8191201133424225517600) (lf 102814874558611)) (node (lf 93091568025198314593337380) (lf 9297942725255005323292) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 14967038103) (lf 936847139119169562) (lf 14967038103) (lf 14967038103)) (node (lf 7852564533) (lf 140746884644876) (lf 7852564533) (lf 7852564533))) (node (node (lf 105014166282383) (lf 864793392365174842) (lf 129754184122416) (lf 105014166282383)) (node (lf 1126004372998078618) (lf 9150422822457658785832) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 1135030266232471708) (lf 990895278289027123) (lf 1135030266232471708) (lf 1135030266232471708)) (node (lf 139104664527037) (lf 6936714440123032567822) (lf 139104664527037) (lf 139104664527037)))) (node (node (node (lf 2617319431) (lf 3326221) (lf 14764703764) (lf 2617319431)) (node (lf 8412490009117514285188) (lf 105564391079976) (lf 9445804944504986124382) (lf 8412490009117514285188)) (node (lf 106115691421857) (lf 9372062998708729348180) (lf 106115691421857) (lf 106115691421857)) (node (lf 15504007335) (lf 7674566185375712411656) (lf 15504007335) (lf 15504007335))) (node (node (lf 945853788618670227) (lf 3293509) (lf 7231970438291049119770) (lf 945853788618670227)) (node (lf 61026184060943) (lf 136353804124246) (lf 61026184060943) (lf 61026184060943)) (node (lf 1794187) (lf 990890333842407438) (lf 1794187) (lf 1794187)) (node (lf 8657952877) (lf 846753699786293260) (lf 8657952877) (lf 8657952877))) (node (node (lf 51129237069845) (lf 12080734260) (lf 8781641058972081029152) (lf 51129237069845)) (node (lf 1515699) (lf 7822320292945868685340) (lf 1515699) (lf 1515699)) (node (lf 16711852185) (lf 792721498770374688) (lf 16711852185) (lf 16711852185)) (node (lf 974935) (lf 8117504218126684389388) (lf 974935) (lf 974935))) (node (node (lf 35736342749213) (lf 1026930675532202056) (lf 122059750096976) (lf 35736342749213)) (node (lf 68723839311917) (lf 9150611973642008690728) (lf 68723839311917) (lf 68723839311917)) (node (lf 1008928926708973726) (lf 999913478498795600) (lf 1008928926708973726) (lf 1008928926708973726)) (node (lf 140204578824415) (lf 6936768483318561112078) (lf 140204578824415) (lf 140204578824415)))) (node (node (node (lf 9740205152082650513412) (lf 3195163) (lf 1062957271447273492) (lf 9740205152082650513412)) (node (lf 22542605918217) (lf 117659287601196) (lf 22542605918217) (lf 22542605918217)) (node (lf 9445602264933595545776) (lf 98415417655304) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 8121000009) (lf 120955406614536) (lf 8121000009) (lf 8121000009))) (node (node (lf 10671562903) (lf 3490135) (lf 9445723842328297963546) (lf 10671562903)) (node (lf 1450033) (lf 6198808653873847435288) (lf 1450033) (lf 1450033)) (node (lf 15034097864) (lf 103358119960596) (lf 15034097864) (lf 15034097864)) (node (lf 1056817) (lf 8191048000041778364428) (lf 1056817) (lf 1056817))) (node (node (lf 121506840682651) (lf 1008889888743620632) (lf 140748495257636) (lf 121506840682651)) (node (lf 4362543157) (lf 9150620974244193681436) (lf 4362543157) (lf 4362543157)) (node (lf 14967087323) (lf 936838887815667748) (lf 14967087323) (lf 14967087323)) (node (lf 16980598971) (lf 720654007852498958) (lf 16980598971) (lf 16980598971))) (node (node (lf 106113677910169) (lf 1144031962425442390) (lf 8191237171017337569328) (lf 106113677910169)) (node (lf 139100906021045) (lf 9298059827641410191404) (lf 139100906021045) (lf 139100906021045)) (node (lf 12987084341976450596896) (lf 1071978769118249054) (lf 12987084341976450596896) (lf 12987084341976450596896)) (node (lf 8658083937) (lf 8191291195521168441358) (lf 8658083937) (lf 8658083937))))) (node (node (node (node (lf 1138823) (lf 141304224555201) (lf 936833390257324052) (lf 1138823)) (node (lf 29140078370853) (lf 98966515908636) (lf 9445669822222513602628) (lf 29140078370853)) (node (lf 4228341807) (lf 9298185932829023305780) (lf 4228341807) (lf 4228341807)) (node (lf 9445746397716005126304) (lf 7231763262812585050120) (lf 9445746397716005126304) (lf 9445746397716005126304))) (node (node (lf 1269899) (lf 3375405) (lf 7231844337501482516506) (lf 1269899)) (node (lf 1417261) (lf 117660227125306) (lf 1417261) (lf 1417261)) (node (lf 15503794311) (lf 98415686090764) (lf 15503794311) (lf 15503794311)) (node (lf 1941613) (lf 8707800026287440527368) (lf 1941613) (lf 1941613))) (node (node (lf 12416458905) (lf 3359091) (lf 120957017227296) (lf 12416458905)) (node (lf 105564995944616) (lf 9371702679952213475356) (lf 105564995944616) (lf 105564995944616)) (node (lf 134705007206597) (lf 720660606197432346) (lf 134705007206597) (lf 134705007206597)) (node (lf 1859795) (lf 8191093036038052151308) (lf 1859795) (lf 1859795))) (node (node (lf 17044242358287) (lf 774711504212951080) (lf 8781641061171104284708) (lf 17044242358287)) (node (lf 9150449853405299277976) (lf 6641602578033813061672) (lf 9150449853405299277976) (lf 9150449853405299277976)) (node (lf 139103322218715) (lf 15972810803) (lf 139103322218715) (lf 139103322218715)) (node (lf 141304224768221) (lf 9445426598155821203470) (lf 141304224768221) (lf 141304224768221)))) (node (node (node (lf 4630683653) (lf 3547567) (lf 1153009474127265812) (lf 4630683653)) (node (lf 99517413531813) (lf 102265185058846) (lf 9445732879214366670928) (lf 99517413531813)) (node (lf 1581121) (lf 8265096218100487585864) (lf 1581121) (lf 1581121)) (node (lf 134706081079493) (lf 84671522357256) (lf 134706081079493) (lf 134706081079493))) (node (node (lf 9961593105864873598986) (lf 3522875) (lf 107762474844186) (lf 9961593105864873598986)) (node (lf 130304812916909) (lf 125357748158536) (lf 130304812916909) (lf 130304812916909)) (node (lf 14027399305) (lf 1071955127001006092) (lf 14027399305) (lf 14027399305)) (node (lf 1957999) (lf 78074720927756) (lf 1957999) (lf 1957999))) (node (node (lf 6862900449933387776138) (lf 3359103) (lf 8117450185926272122912) (lf 6862900449933387776138)) (node (lf 134702591025317) (lf 9297969746852769595420) (lf 134702591025317) (lf 134702591025317)) (node (lf 14430150809) (lf 990890334647713818) (lf 14430150809) (lf 14430150809)) (node (lf 16712114389) (lf 8191147079233580695564) (lf 16712114389) (lf 16712114389))) (node (node (lf 105014032031887) (lf 1116994971498381370) (lf 114361826410556) (lf 105014032031887)) (node (lf 35738222026781) (lf 8486403086197690269736) (lf 35738222026781) (lf 35738222026781)) (node (lf 69825498701855) (lf 1071960077420576828) (lf 69825498701855) (lf 69825498701855)) (node (lf 9445872513900345131196) (lf 8191093037137563779086) (lf 9445872513900345131196) (lf 9445872513900345131196)))) (node (node (node (lf 10134560903) (lf 3260687) (lf 882802288551657492) (lf 10134560903)) (node (lf 1368103) (lf 123156577386536) (lf 1368103) (lf 1368103)) (node (lf 141300197744801) (lf 9150621013826612281444) (lf 141300197744801) (lf 141300197744801)) (node (lf 8121016421) (lf 9445453616455050592264) (lf 8121016421) (lf 8121016421))) (node (node (lf 46732801155093) (lf 3244363) (lf 8117450182627737239578) (lf 46732801155093)) (node (lf 97318524477583) (lf 136354475212896) (lf 97318524477583) (lf 97318524477583)) (node (lf 7449747535) (lf 1071955127135223822) (lf 7449747535) (lf 7449747535)) (node (lf 909393) (lf 999876089398591500) (lf 909393) (lf 909393))) (node (node (lf 18143888187405) (lf 14228217940) (lf 9445732852826087604256) (lf 18143888187405)) (node (lf 2023609) (lf 9150485866255372320796) (lf 2023609) (lf 2023609)) (node (lf 16711753881) (lf 990879885126164512) (lf 16711753881) (lf 16711753881)) (node (lf 2023639) (lf 9445669791436188024844) (lf 2023639) (lf 2023639))) (node (node (lf 53330676293663) (lf 1144024265844047944) (lf 122060555403356) (lf 53330676293663)) (node (lf 68723570810909) (lf 9372080988917983051816) (lf 68723570810909) (lf 68723570810909)) (node (lf 1843297) (lf 1112519963803762768) (lf 1843297) (lf 1843297)) (node (lf 9445881521099734106302) (lf 8191147080333092323342) (lf 9445881521099734106302) (lf 9445881521099734106302)))) (node (node (node (lf 110511187370119) (lf 3359007) (lf 999913472794427412) (lf 110511187370119)) (node (lf 2751766537) (lf 138550008840236) (lf 2751766537) (lf 2751766537)) (node (lf 9445602263833815416992) (lf 9127223304) (lf 9445602263833815416992) (lf 9445602263833815416992)) (node (lf 991273) (lf 140746616209416) (lf 991273) (lf 991273))) (node (node (lf 10671546503) (lf 3244381) (lf 8781713113267584204826) (lf 10671546503)) (node (lf 35737416622121) (lf 9150620972045170425880) (lf 35737416622121) (lf 35737416622121)) (node (lf 14295916691) (lf 114354578415636) (lf 14295916691) (lf 14295916691)) (node (lf 958563) (lf 6051252709085342334988) (lf 958563) (lf 958563))) (node (node (lf 103914654638221) (lf 1134990678310223896) (lf 8191147092427720228900) (lf 103914654638221)) (node (lf 4362543145) (lf 9372080982320913285148) (lf 4362543145) (lf 4362543145)) (node (lf 14967070931) (lf 999897534573559844) (lf 14967070931) (lf 14967070931)) (node (lf 16846250171) (lf 846754799297921038) (lf 16846250171) (lf 16846250171))) (node (node (lf 123708011454621) (lf 1144037459110920203) (lf 8191291214212866113584) (lf 123708011454621)) (node (lf 106115557138589) (lf 9372080991117006307372) (lf 106115557138589) (lf 106115557138589)) (node (lf 123710025212065) (lf 1153057310265835630) (lf 123710025212065) (lf 123710025212065)) (node (lf 70926889590881) (lf 8191345238716696985614) (lf 70926889590881) (lf 70926889590881)))))))
set_option maxRecDepth 524288 in
private def p40122 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x19464a8837900e21d5c291875909ae027c04e835706b20d741cb8765073a25d42ac855312f219444e189c712e21ce406f80f1123e26dc4d089cf134e1dc43f085b90bae49a40e388f103a62104436810e934f270c4e384d70b5e27342c6905693431d5c21188b0923f027c1db87770efa27343f689ce8ca3148c01284d70a0e0d641ab87570ca203c440789e30e72037c4d08719123e26f43bb92d513fa1fbc500491f8e721d5c48f49a1813e0edc4de891f883222c2383c841123e1c1a4cbc8f124d125ee26b897a92f301c4291801f12f212aa4bdc1830b6125e64ba85530ab20e743b2839712a20ccc038875912f613044bc499392e621ba4bdc0270032188425c864d0c8e094c35992de92f3148c01284d70a0e0064199835d06b20d5c013825912f219444bd89930caa1c943b892de93270d6c1ac87df0e32196a4bdc4d7013e02742ea81d113261fec4f1897b1329264e4f5899d12f7037c70a4979938625c44e480df044638a24bac0710a46007c2524973927222b24b6c77d0fc122c61bc832304fe09e493f833a86eb2104458835480e3007c03882638a86087e2ac84a480e31d640388769072e087c2a38262843f1d640388769043e0e5c1ba853d04c50dd63ac8769073a0d741ac809f013a158c4b6897701de0dd44ca496d8eb21da41ce85630eb21da41ce839706ba0d6404f809d101e25c40778375131d244e4a0891286eb14bc0e842f193d2201c4e1407192a21cf43a08071135226b42a3867b134d01c6013874100321cf412c873f0e76254426b801f06ea151c2a1854b011e16bc178807113ca19ec4e8407192da088c4bc8a0513ae037c2c680711c6925b64b689790cf625ca4b6c0df209238a42c6807113b90dd639d895113ea0dd440189ec86eb1cf44f782230e7e278401387410032096400f855d0ab225d404789d301be01c4714421f872e087c29e854f04c7271440789ec843f098c1cb821f13c2270c2a1880f13c5098e1c88397134a26a42a1880f1355087e00c839d072e254400f8739043e25b406f82630a8e023c9668c7884c70c8c1ba835d06b2027c04e89c5132e0eec19c88ad107621bc08781d303b6071c4c9421f872e0d6c1ac8951013a098c4bd89c5132e087c13089a105ea1b243fc89f692f725441cb854712f61a044e0497b8032007c1ce8547011e150c4a8896d01be0d741ac809f013a24540e8880f13aa4bd44ca426384c60e741ae8359013e02744dc81d112f525b61ce839712e225d42a18651901e25da131c2630ca2087c4b6899786b20d5c04f89bb076e1df43bb89f70fde27d24bdc01f003225ec4f8899701be151c04789d925eb01c470a49b9937214bc4f849b984c6194410f896d06ba0d641ab84d7013e02744dd83b70efa17542ee8605038d25b61ac8357013e151c2a1866f13aa26e43fd83b70efa277a328c397138a151c33789c0843f1ce4191839d0eca0e5c1ba801908320eec1aa88b1108222ac19c833701be087410f822312ea25b44bc85470a86124c96986b30ca149f6087835524fa21b2979c73b0ed14bc697387e0a5df059c80952ed880a0632975c71d06e54ba63b88724a5cf135c04f809d004e007c00c85d7255207dc0e352e58e960d22971c09f0136062270ac09f013a385471b81a11c494b863ad843b0fc21f8c38e82e106e50bc600c849512ee278c4fc89ab13aa121411182f0a5bf4b7c407880313994b7e4e3880513f94b763b887bd057e1f0296dc9cb101e27ea96cd01302ce3b3a96bc8731da2054476e487382b6053481b483d907a21ca504ca09258a26fa96ac32d0eb61df4392434586560d121a4c32b06914b4e4bb897f100e25c2968d1f90f1247d2967c76d07430c941d052cd80e22572965c94111e139963b887de85e301c473242ef85de0d9c17852c981ca4b1e46a8869923621a25d8c57d02811f1e0d781ab028a0cb41d8871306e50d0e19583428f871f1c38587c2975f2c3c5d783c517614b16196877707694b0e3a187c525831c6432452bf865a0eba229c7450f89106e20d845306aa49f4464464b8eba09bc313865a88ff192c386865088f711fc1ac847aa57b0d641b38298a577060402580aea573206421887e0a56f0e6414d52b588de11741b949158a5e129241bc837122902c604d82c7009202c2469c92311a54ace1c9829b25630d9c23b45298eae14a2957c04b09294ab604d804b01614aae1c9839904150a7615c80b0852f0a5c1ad829ca55303dc07a85d7254f135c01552a5813a031a951c2710c42196a950c09d018a031c046808b020210e41cc9264a53f026c058529d890218c401a848a906b0294428883511a6122a94dc5992533214c94bc91b12014a5624086370082122a949c4fd0e494a46019827f00ed4a3e34984daa51b235c44dc90b11354a2e2bf8724a5131a4c35b528785ae02f2942c58309b549b601c926d014b025405240bd812e02f2941c04104fa18d41155281811a022c1cc829492431c1c4798939124149fe1aa88ab24fb2504458527b851a023293cc10b03d5499e21e877124cd49de426927592622162939c11506e549c64988874a4df21dc499885aa4db08ac935c8511133248c44c526989f21492933c75b0b9a204c3f052658eba09b41b95263886e1df41d95261846e0924015525f8cba19d45ec525d84da196a92dc06b0955) (ReplayFast.packedGroup 6 0x25640a889f9864a0e8a4fbc1d3013e02740e4860303a617344d1895a93eb027c04e89c186ba0d640e349a3813e02744e045cd83a627d48dd87ef134617344b549a3934625324fac9a303a6027c04e894d0c0607224f9c14d02a23cf24ecc941127d268e4ec843f03a6027c04d89a293b317e44ec89eb929a279e04f809d13b6434c0ca8fde93b7027c04e8197033a3e424ecc1d3013e02742e681c90bfa46ec3f7896a93af15d40d0812a939f0da423e49cb819a04aa4e4c9b10149234649988d0938310bc23e835d038d26fe09589bba4e221324dac0a3091226c642b88c711b126be482893111c9232e46588cd1279174e0e9809f004e006400f809d135a07242e9843d038e4aa44b181e7129126b64a681df12c5076e4a681db129122e64a088b8935710e417649a3832606240eb4999848e10320ebc94b03ae25324c6c09f013a026c7868ee703423aea4c1c15b20390bee17d8954923b15342524841923a007c420854d12fb14e42524971885a27d2420c381123a26dc420875b0ee24ae42fc86050ca319444a5484180e20e0448e89dd13722102456c55b0a8a1292420c9b712e2027c04e88410c1e17e40e488ad0fe226d44dd899c915b027c04e81c913ce26bc4cc80e1137521064db897109b202743288605040207e44be89e7115a266422b884113ea1b3a4bec1f90402186430284d90fe227ac4da899d0dea1bdc420906106221b3a4b8c9890fe226324b7d0331db2053480e4841813e25bc4dd81d30c3225c4420901f0dc6409a420c1a1108125c684886e320fd25be06e80e112dd210604e809b1eee3ae4307815b1f090e061c0891d00e227744e587f1139e21043a1867113912106933898f0ee21d6c420835907321f844be8970908327744e588410cfa2702420c55b12e221044bec5f90c0a26b2420c54d004a135c2a085070ab61dc43ad84d90fc2275c1b083670e4a18844ed860f0b56260a1c0c91d00e2135c012880b13ee1d6c3b888af13b226fc20c89ab0a9a156c2a089e712fa27cc283838101e21d5c27c89f90fc210f421d89991346076c4d883030e8e26bc1dd88410a4d27e604f809b0bf218144fc49b18eb627644be89e70ee213643f089d706b20d841b387250c42276c30785ab136226224edc7710f8228143de49ab8eb627643b884d913f609b44d5860f0c0a1f841ac836113b61f043de8a03140b1adc16292dd0529280e00f86210e4a280629684a493b7276c3a18a00935727ec3b8875b003e17344cc8915094a1f844de85390a8a14b41b0865513ce25f439281db0e8e26bc06f89aa940319cc50149fb93b6199c50349f98ca227e24ebc7710eb613644eb49f9831226224fbc7f9101601c44ee8a0a923b01c448e89dd125927d6134831105d9247648e807093e3007c00c89ef823a022a48ec393123a27b63ac92f2923b24744b349e594161fdc4fd49e1899213c24efc5130e4927763ac89d987364bca4ebc7e1137a275621d86cc925b24b496d49d386ce0d6414d49d18eb20e6c3b449c78eb21da24e2c3c50b1e038483649b5936a03844f549c382de3bd24d2c52f0bad1cfe25c84928ca3194439f48af886e269241fc83f115d0ce61918338937b1d6c3b887dc83af075c4ad49bb813e026c4d589bb1dbe053481149bb813e02740ce81971ee9194604f809b0ca2027c04d89ba936f16ac0ff89b69377057c0a581631de926e6195840107161d1c1a349b7813e026c9764983813e02740e48983138625c44c789b183aa03744d549ad813e026c0c4898303aa194439f49ab813e02747bb90390342404a4d4c1891295269e4b4880112b5173604f809d0b9a07224d2c09f065a1df41db407180e219fc4a849a1925624a24cbc7430f8124be4b187f312d520f641e892e86970cac1a5497f813e0446196811092eb1dc43df492d901225d248ec80912c5227644e891d125925e6195838b068d25de0a6901a92eb202c4e3491f887a071a0e6c42f038d07260e4836903991946328816d0f0f055c773473f813e026c3c3873e91e307ac458c84f12662222456c989135e027c45683df078a2822456c989135e027c04d897d01b63b5c455d01b02b641b2438c7470f81210647c844f107e232a39fc09f01361cfa41dc1531ec11e1e96b92d88e7f4b5c8104651813e026c785903702a6428a220c60b0b5d087e4958870822310ac1d7407192ce0444038821f05e226ac3ac84410ed20e5c40789a488831cec40189b0843f148c00f821e85e31d643a083910ed104460388523003e087c013833300321d6432887690e7a096439f873b0e4e254403882f10222200c4f4411192a201c43ac86510ed21c9c39e873b0e7e009c199801904b20bc4088870b0882200c502444189ae16bc29187590cf611042af89dd0fda277c21892f08883088c1bc8441100625fa220c3230eae03c406f833b209222ac2f18841132d0bc626b85af003212641bc83230eae278c4fc89fd09f2088c33d89d50abe25dc06f833b2092411445587870c5e1c1a088c37906461d5c47882f113c627e44fe822307a60cdc456883b10de19ec4ea855f25a603c406f810f0222110445842f191e20de440382f1140a088c48f92d30abe19ec4ee491f864603c406f81e70676264c08748f189ae16bc00c84991386271c4e489cd044616348c484851382157c96980df2091)) (q (ReplayFast.packedGroup 6 0x27403382e9018d4cde0de8372a66b15e4392530f831a286a850d0a102ca4c3a850cf0902b2428245bc355119a22da96dc82925b620aa43bc93310ed4cce999815d02d24282999d149029e43a2480c39308e921264248900a64f02742c181c1264d4cc69988f051dde05447a35331a66205340b390d8a66344d40ad909ca65f2114427c933109d4cb61218296a657013424a5263865a498a994c90112362352993c14100420312992c77b0fc131e60178c78a6471f5417586cea6430e5498fd30702450ece196843507653b9e7738165029e05a477a4ee7a63e05c40ae8ee6a63f3c2c0ac90a2a63b2ae455787f315694c6e2f8859890eb21d4072893110c54c6608e820aa62f0824102839508ed4c5627d8724a6270a0403953118046095a442c91111094c3e0a78ef2a61b053c0b0901e9093246c424530b807618c441a530991fa239a432c5090b6901ee499886480f301ec0008078a60f0da423a5303a60616ba982c43d0fc14c0e28f851725f14c0607488679246219a97fc8751262233a47ac92b11e90ec619683b0a5fb21d44988886a5531f4c95449298aee24a297dc60d0b6522464638890a5f3136c97bc69b0d321c92064c09d01914bd622281eca5e7011c2638494a5e3033407149758aee49fc4ba85d8a5db027c26d52e78c2613c2502c60914094b8e3ed85d8a5bf184c4f052dd8fa61b3a96dc73b0f894b663bb83b0a5ab0e5423a49cb8bc61662266c4cd0996272a969c61d09e94b46284859a9183246c4604857918e215a966c5190b61223648d888c91fb24cc47e501d813a407400b80c4a553180c2ec527f8aee1f4c2fe85d8a3e31d143df51ef813a0174062501d813a404e0c080ae9faf00bc0524fc78ebe1d6c2ee4f858ebe1d6c2ea4e1586c61c8432d4c79814621344278931126621d4422812b001201da505c183041928260178076940f05344db80cd137d21ee48d887a940b1f4c2ec4a03808e023a4fdc7a10f5a1c924fbc0630976129a4fac2ed0da527ce15b831493d7117c238837293cf0cc4197802a93b71d9c41648a9921622a24e6c8ed120613b42658596936b00ec4da40b5804a006c05a49b7812a00dc0af80a2935b06cc0db83729233242c48c49a3809a125a4cec4d50bad25b63ad843712d91f863ad87e09337011c2638496932b0e6c14d498f8ed61d4c3f586c30f9925ee195838f068d075e19681d692d701d442cc8591262210a4afcf0302b644b24a4c09f013a24fe1ae835903a124a62ff85b291c7238c26948af91a2239a40bc03b0ed302942fac4ed07df215c46388ec875f183c2d941d7886a0eba0e6c1d7039a46ec4b483ef03fe07e44a6860f1296027c2fa859312be1da44ac812721751da6457896b0fd2153c4b345f59296027c04d8f3d21a2054c83143ef92d20fbc0e691bb03ae135c4b188410fda0e5c4b5843108ee17d42d9894b0b2246ca2fac183236217b48d943ef8bea13c425683ef12d207348dd81d7004e006404e807113c2130c13a8393052e0a6c959836f102e259c2a9876905e225ec39e825b053e0b14968803b125224fc02980a510a201dc423c923108d24fe7ee87891fc124a674487891d0921064b388178ffe258a2fac61903ad0fbe04d8f26839b075c235897f09b2026c4b4895907de17d40f981cd078e0f2c4ab895305960b4412686b4839b253423583ef09ae027c04e90cb1fae07340d0896723e2205c2ec45f592c625a426b85b3129616441e691ee839b1ca43a8846b07de258c4bf89590fce073404f809b013a049c4a581fb12920e243b089291256243c0c7858b0bea06847e343ef92fe256404f81ff03f2252c4a683cd024e432a1c0c2ed04e21b2a0edc5090b5d075e88b81cd87de25a40ed81d703a610140e6847a83b7076c0eb81d3127e0e040e6c84103ae074c40a81cd13d524fe4d6884187de25a40ed81d703a6207c1c0c9a31299076e4f381db1296076449f85f912c5076e4f381d707de076c0e981cd12d2101440a847a83b7075c1f789b712d1075e0eb81d3013e027426b81c90702076c2e9c52f0ba917363f3884083b7027c0e9809d03ae07241f789690c0621048dd41d787020fbc0eb91bb0b9a076c42089cc83b746ec1f784d70ba6279c2ee854503b5174e420899a8b9b075c8dd838109ae17644f38995131e1fec4ce41d78702135c0eb85d913d5075e0e9809f013627ac0eb85fd03110e061f785cd12d2204c1c091ba8b9b174c4ad41cd89ae027c04e85d90baa14c40e643ef87de1e140e984d912c617344ed89f3129207744a689f5085e11d420189530d721a9c8db49f393d6276c2e683ef0136074c3c284d7013e27cc29f85af031127ce26b92e7086217524f5c1d3013e02740e489ea93b70fbc3c289ad89ae252c2d9893e8b9b0fbc04e81d312c61e1426b809f12b6201c2e989ad03ce46ec41381c91292152c2ea43ef8b9a256c4ed89e703a60fbc4f985f925c6252a4f9c1d512910fbe4fb84d713b6279c1f781d313e611f421885450bb927ce1f791bb072601c24edc9f712990fbe2e683ef12b524fe04f809b13e63bb4214c16721a10fbe41088190fce27dc0e9809f013625344b5896713b6279c3a984290ed61ca42fe87cf127e250c4a08939126a22ec1f7818d12fe252c4ac83cd07470c9409383a287df0ee43ca87930d4e254c20183ef1296) (q (ReplayFast.packedGroup 6 0x4bf40f5539d8ae206549ce812aa8ff008c12c547da5ee4a12a3dc19d03d551e6a36947783d651d6446885ea8e70114045547180da0dcaa36c4e528d913360ca84cd017551be06680e4a8db067405d546b886a0ec2a34c52b0a0d519e05d9277014551963499285813e4a12a31c4351199518632193f4a8bf014c03a545d807618c4a2dd433014551660858074a8af178c2ca5455808602baa29c2c728a30124056544f858202caa26c9b126cd512e4348852a893219c43c544785460292a22c1a111ed510e27281a1017d510611a802aa87f06e48f7543d818e26b48f7543b823a4b62a1cc03b054650de31a9435814a50ce4d8848aa8631a5ca17c6950e4950b635c84db0f0a15b42cd542b8e960d2aa14c1b10281509e066815310e5509612982570c820d1aa11d3350e4a1a5c26d54218cee2c6aa0fc8b3120d5076284860f0b61506e2968506a833139449c541784ea01daa0ac4b32809504e2ab820ca82300a412b540f8c864caaa06cfd728174cbc5045409801649b2a03c11f04195016017827f27664d7c50453fd8c8218ec9fe54038b0a1c92a00c6b527ff1ed499a84daa7fb4cd42d985b10f46277a9fdc43311994fe60a9939aa7ef4cbc05153f58d260aec35b53f382da14344855351809a190c9a853f1892a124c26d86390c7e13f42c08724a7df143407253a9808e4ea29f6c4c701154fae3d48724a7d31ebc35a53e78976190c95c53e58c6a122a9f1c047023a4ea29f0c50d091126d615d89b4a7bf0b0495653dd809a190c24c53dba78212429ecc82d10561dc43f253d7886e1df43f253d58c42196a9e9c8110f814f460d6818ea79f03140328372a6ef139c9bb53cd90f6134a9e5c62d0d6d4f2614084b300ee4d7c24453c7823a02229e2c57511c621f409553c38d2e1a549e0c5150a3a1c929dfc571025926d6022828d06324d0c18f82e124e626d29dec56f0b2d49ce08d9272a77723649dcc85701454ede42680a2a76b14cc08253b38c6a12cc24542218442122a9d8c4c101194ebe3a287c0a7274e4c9d153ad80920ae405653ab89fe035a9d4c4bb00c6022a9d3c4b9255d4e963e985d4a74703340ab812a87671e041d953a181f603fc015539fa4ea02ea9cec87b10be02ea9cdc0cd02554e660d78145119a0eba9cbc7850d554e563a485208d471a8c2cd5393a5fe4d9a9c8c02101154e3e06f859aa71b124c9c5c7490c914e26031802aa70f14bc25153858c5a08aa9c1d35f09154e0608e8090a6ff23ec2cb537da68202229bdc04b015d4de62398208a6ef014c943537588e6080a9b9c47304154dc6339867500ed4dbe30285d6a6db08540154947917e251a9b5c16d006e02a29b4c63d0c8a1c92502c58314094d9e286848ca6931cf43108648a68f1f4c414494590622512985c571019a04b296cc045051a0222950c45b269149a601780a2940f0b9c95249d78aea23da4dfc053017526d69a4808892830b9c064493980a602f249bc77d086e0ec2499c1a110e624c600480ba92570a241488372924701a4062491780a6213493a80bc8f8f027c3e3491180ba4a82485c0951369241604c8a06906b00ec41a48f7806e26fa477c48126152386240934690e702644eb475582a621ca14ec09b0539194e3aa865289131204244448d89021232243c481090d122e240848a8a4b1d5c29247cf8eae49a23b0c7510ec1149e3ab85268ea71d4c3e747cd8ea61f321d2c325074904be04c812e82530264094412d813204b2095c099025502fe04b80be866f0c8c19b433b86460cea05cc0970171030604b80c08177025c05d40a3812a028a053c095014d02a604a80a8919b0cb496c48bf919a22fa418c92b1061231e49588ee9073231c41c48c5918e231243ec8c710f921ae463886a90c3231c43048b3926622ca00ac9330029225e499889691bf244447b469192721a4246ec939126d22ee49c88ba84272504109487f928221fa461c90b118520ce4918832912724c4449482f926220ba46dc93112091a4648b869089a7238426948b591be134a459c8dd09a5224e46d84d286ab22d41aa483191660d52109c893042500564188014907320e400a483390660052417c82f00294d9604f809d03914d8e0b980aea573011c24a498f884e263a732c75b1cc94a8e3ad92b89763027c5d8529d8eba4a8a0a1c09f028504fe04f813e828b027c0a24147813e051a92ec4b32539032e04e80ca8fbb1d6c3ee43b7865a0eda1dac32d07691f963ad87e48fbf1d6c3ef4141813e0502059c09b016502b604d80ac8fc71d6c3f140d78662035a1a3c32b068d38563ae925c8cb71d7432d421b865e086a062c09d018902be04d80ae8e2f1c5c70a40718fce01c248dc5090b61242648d8908937f02540a980cd137e02a29b0c4c101154d7e4688844a6bb013428f935b8c8a12629acc60f25994cd62bd9334a6af0a4414481af03560dca9aac5ff13494d4e16f8372a6a3146424c534f85ce1b329a6c0470a324d2e2638492a69311b49a0534780760ac431b8834a68b025c422885b00ea02ec083819304094d0602f9340a687116c172831ca68301841b950138136404a99fc09b0302010c057484b918e212a95dc09b2575024e15891688123024400b80928f7f1d0c3df533d8a320134249533b8c2213d299cc78f0b310976301882a84ab097400e8254818f) (ReplayFast.packedGroup 6 0x1214516560b957a2b242428adcac13060405956078e5a1d82b02c43d0fc53fbe7f78fb90c623f027f7c6350c663fbab01c185015958069b495ff809a1262afcc3d507b60f246024be197c2312c59083bb1649312e5f083bf078a2f8a5e0c2b32bf12efe6258bc10cca2efaafec2bb2aad575e029952900ed2fae06680372bae04b25f0cb2317c20f445f555fb8306104aafcc2ad22e52fbeafc8bf317ce0eec5f755f9abf22fac1e38be2abf30f041e98be0abef03dc0e855f5806a4e0caf755f381f203d401555f1891622bc27655ef896200d403a55ed80760292af5c4e1017957a6270896b80a625ac05e55e7895e12d464255e58cfe2982af1c1830f6616da499d27124ea139449955e190f623aaaefc27d066a08c2aeec4af0915226644c8878a51b122c9468230a8b700eca2d55db81fa00aaaecc6550955575e43d8853015157563a68348aba703ec01555d180a602e2ae7c76b2abe1e5446e894288370bfc130841aab9b138405f4f91a8723e42ae5c65524b556de59e8b47078e2dba5ded5b71779572626a86b4907f20fc49e55c7917224d2625c67f0cd2312aae2c6670cfa1a045ec55c38076272424455c189aa56fe3ae875b0d9556f60298076a79300d49e455bb890205ac4854835890220d2adcd26f10e556de33e86810ce62f5a624d341011d2ef65de86750cfe31225decbc10ce22ef2082c01b002e04129cfc053273e2132adac931025556ce021808aab6305b4ac092990b2d56be47388d127c156b62b784dd116556ae239811d041914f629e84a4ab53214442788d311ce122427685090bbe16daa5ac14b2969560e42792752b06028aad3c03b2a5d569694b859cab47010ca6255a18f961722acfc185057a02caacec01b015d566e1cc8298ab33119c18d559782ee2ec2acac5830362175aac9c04709762442ac8d30b01d20f1c2cd558f8f1e166a9d1c57127455636994859a918b2314481558b90fa240aac4c4892b0f4ca42cb5585835a47ba9ccd3990281560e00080baab0300dc0b680a2aaff056cabec03b01451a8e240803b0a1a05b4051884d10a2214c44988d3252e1a8c24654b78216052c06680e510c649d493894b6aaf7005c010857d02f605145d880ad0b6610d41fd88ccaaf31304047854b094955de138865aaaeb160c0a1557381de077408947738ee61dd426d5571884e1f32ab7c0170046096aab6c2eb036e0322ab5c1810b6155a630984f4aacf1dbc4fc55658e66164c3ca556383fe0ffc23c556180d24a92aafc76b0f99557603184a50a8a022a20ec7ef083a1142aadc40912f555663a3897a988f037c087465f988e2f045df865f1779311eaac86790cda311aaaccc4b0cc63122aabc6930d7155563b887e0939715bc4e55501812e06842ba95010175554e2bb84daaaa34cd43d185aeaa9f00e4aa6c2b10149552e00080a2aa9318cc936550d82ce5434a8b5547887a1f92aa2c507285d543e306950eaa871a1c3c286b8aa8305ec059429d80920a724cec99d0baa10f43ef553f8372082aa9ec4d50d6d54ee0bb95398afa16c2a9bc065256951660189458aa6b144c28d9430aa6754c41f79516aa6300bca97c167014554b6a8a84ecaa570604a274117823e045c1b95529a73e210aa17c6bd0d6e1dcca1754298b0650a2a93c83310a154960dc80c4aa471a5c34a851f0a2e1c92a90c473063d547e9cf88e4aa3b2184476551b91ca49d44df5519832a02eaa8bc5ef09d9545642588ecaa271f4c2ed551188e608329fbc02f27ed543e3d785aeaa1b0fbc051550b8ae222ca9e2c0cd2789229e93a88a6aa1317f42d955078b06073aa82c85b11a21222a81c6930d9d540643088e2a9df1d2ca7754ff8916235c46c889b109608ac0058076a83f507c2e254fd84ea0c62a7dc84b00ed070e0e180c4a9f3188439254f78b0215fca5e54f5808218dc24654f391a24972a78c533094953be1268344a9db1714a75c523094953a616b80bea8c70514a318140a9cf1304488c063094e244425254e580c6130448a528789ce4a1aa71c17b015d538628693e126524ef2a6fc7890be21672a6ec5770a5e536426d94db8c4a12aaa6cc52f0cb612aaa4cd4991761535e938812aa9ab235446c886910965346a6880e4a9a716cc2d887450ee61c92a68c00900e9533e2bb852f0bf212ac36285d4907320e446c848aa99b0334a4654cb8efa10dc3ef54c98966531e029803f28b24d7c9f0c03f27c15316160929ea987196c25154c1833a1794a3c54bf8b0e1614a5ec6390c7e1c92a5dd29709a552e69de946d10c2240aa5bc053099952d6018805328b22114421887724ea133239fc195137d189e28c873e84df09bc313821aa96717e42d7549b8c5a49b2090c0472572124c31c93c329364f0208cc12102320dcaa58c84f136d52be2bb85f90b62146c2899482a95b15c4a4685e5295749c49bf54a98e861922a53c4e311254d4e062935325495296a1980a8a94721ac48154a185d20bac1b9549f838607141b9535388724d4aa4ec04500ba49ea9dec5e52779526e2c384daa93306fc26d81450efe0ec2a4bc845109e49a2a4ac23d0055524e0cb857512095246085926910a2211ca47c27f00f152360cb948b8aea04aaa44c60d0b5d4fde0af93f728b1521e2998372a90b01342c3858526d2126299bc1bf266d520ea1884daa903)))) (q (q (ReplayFast.packedGroup 6 0x14c63f57738ade1712bb7c09706520c9cbb75771acea33c24d7c9af0b9156862f195a0aedf20cc42e9286aeab0a9cbaa576d80760c9c19186352ed70ab4117557f88c608329dfc15b2afe26ec1948325277d549e19483270076549cabe49d593aa1b2ab80c0452e015da60d7845b04115d9e3108e14aecb183c08e8a0aaec712bcb8e57618aee17fc2d8567580760ca419195810a1a59d2a26c03b289a5602bafc327064600e4117567582da4c069808850923759d448d957caebb1204485488b90ce222abadc04b01595d6626292b8aeab0c9419181652ea95d5e2bd94bcaeab11141f15753ab5e545aa59c57729655d462be817d0b6953860b194e0ae9f05d41d381af027d5d364958090ae9706c42c1817502815d26164929eae8f17942b795b0a4f7011493d574593624daaba1c119011d27be02e89eeae83018c9b0573f82be5172af0d71d2bc25332b9ec63514c15cee318848aae730b5449c534580a64d12b9bc4dd0bc213b2b9ac675292d5c7626e971cae67014ca3647958ade1662383c707126a1e52b98c2ab11dd5cbe259828129f64972a68c4bd09e5526600d9498a99b052ca6649cd858e1aea435c5ef096200d4286810b02c62734425886b29a151be0a5946eae5b12dc279572b801608aab94c0692cbd53f616a94fcae4f14e425157258c5a1242b91c57d02ee4d62b90c56f0b3558be2cb84dd252e58baa8dc4e529d94d2e023934a87671384a8d9516827b04f41d9571f81b601e2b8ec5e909d95c6e025851909255a9e0ce84e50bca15bcb5357198a5e158ab8bc4e12a2d5c5627280baa9f753ec46c54a78ade529ab89c4c509e551e602e8a06a7f70674a3c43fb87f64feab88c4230ede0e844a387cca6db01b49b6513782da05ac74648cb8fc625b42188412883b1dac465841ca13b42740d09136ae1f1db43ca5331813e026c773cee726615c363a6897a844b089419b570b8ede0e82b84c9a10ec10e0626c809d07020bbab83c61909e95c1642a80a488a30edc219831687070e0c39483c10eda1144465c8cb0f255c0e1c5874706891cbe04e8fa286fb1cbc1be5701851a095aaacc09f2ab15bfe21d87e2adfb10cc36756fb8966516ab7cc4e1273f4e7c934483191ba249a12fc25f1061553601d954d136253d2b7bd26b045d5a4e2b896931376029ab7ac9810cfe2622b79c5b50c5a142424649e58f6616ca3a9c76f0ea524be49789e4a92f00bc029949700ed5bc61c6874b048e0d22b77c62d28b55bb633a945a93fb27f409556eb885e11e21c8c391068d5ba605496e787d223064608852adcb136415d86b8adc71f8436549fd899602ea4f1c9510cfe259a4c3c98713fa164c4f156e18f621ae2aacc433257d262e04f809b030e07f44c5818e93d31eec35c498b89ae0e3c0c183472ab21d342d74987930e163c2c889e8930f261c2c6898aadbf234c45a56dd92c600aa98fc39503f64c7ab6dc73d13a15b6633b8adead4f5a9c2e256d782ce029ab6ac045067a0a3c12956d3830a5b12b68c17b01595b3e01c9446ad871eacb6156cd8f721c92b65c06900555b26299865906e5584e2729612ad8b0124b6256c780920b0c94f56c5858602b293cc16324f10f9e22383e6ad871e7c39256c180d2248c25281930a461712b5fc61909e15af60dc901cad770e3c1a156b98a5e58fab5bc06301194c269848598ac7724e41308053017600bc03a80ef084a58eab5ac2e72ac1016602c8199017554a6a948074ad67064c0838206ad630e744f65311802e4c42b57c0230c96129ab56c4bf2d57018c25356a995be1a0c52f56a7921a218405d56a58c320832b51c1070bbe082ab50c335152d5a7e38c87de87cf1e341f34a0b88ce282ab4ec17f057a02b2a2ac17b28a95a6e06981ab02815a661c68342ad2f05fc0565695850e0854129569382b604aab48c28d063d5a3e320863b0e495a360fa8922ad170674aeb568980d2195425356878292516ab42c6932aa64c9426d568384ae095410b83410e495a0616480b2acff1804278567d8992010caae89e0acf715c40a8812aa67305a42f2856f267159e60b280a8acef00d42588488aceb00ec24454ed8ade236c93a85e528da067402894ecace7182c27754058966014ca0256718c1659be25e84f09237052448d566d89124ca42ca566b818a082c032806713d559a630b84f6accf12dc24953b98b324ee448156658b0614d4b31c0d50a0d59860dc8922acbf12e448a565d91a6121ab2dc9bb014559660348914acaf1ec435e565588c2594e145831eaca315dca874c4786f6311a1bec37d0ec1593e017952ca8e301aca38564d82f654e2b25c36d053559261cc8122ac8f24cc426564580a64fdab21c5f30bd648eab20c1ef116226dab1fc5770ba958f6258805309c221344289275108e02f405d80772bde03bc21282612c770e1493e563982b224cab1bc04b093154b602984e12a5a01d2b1ac4c3092158c625e9630ac671374b0f56318a5e1582288c4f90a2158be47584ecac5b10bc0e5835d08f158ae2fa80a2ac530534abe562780d21292b12ca312c4728b433c8a18ac4312e4248561f896213b2a3fc01728fd51ae0a2946b02814ece02093b2ac3b00a412c561b877a2a22b0cca0d143e037c513561789c213b2b0ac00b044d584e0d089beac2305ac051560f855a02a2b06ca25144e) (q (ReplayFast.packedGroup 6 0x19c454a4c6baefa0c84bc58c6b0c5a5c1427984ad28b65e360b28d8698d75df4190978b18d6074c35e978d09ea1adc34a8aa506320c6c064828b085e207c23c4aa5864a0b7c171865b119a2a8c32e8aa4af1b0c84b82978b85ce1a4c9a78a070d9e0c6418d80c901fe10f41c9926490730ca4193848109e60314256805110715df6bbe862d2f1613cc256945b02be33c2bc4c3250646091c1888a87082e49843d2813b076d5e0e1918299071a0e6c549866515295e061459782aefb120404a86bd0f765e04bbe952700a20312bc0c6bd0f4a1ec419097892bbe0c6c17187df05be5a2cb8180c30d6e1a5432d978d05165e02bc6c3231b3e0a641c68a930d822a62aefc3250646577abc5c3212e0a5e261738693269e281c18c831b019203fc1c9845524c95e1e5a6867f16195e1628985b4af070c849ea978189565dfe3af810106e535b63d8955498d7361c0b28c6b1ad95df60b3815f1a0d5dee18c831b07260a62bbac16502ce36dabb7d2b5062d5d8e3dd81831251574e02e809d12560214ae9575f88da0c7ab81d69511ba5c0a555caab0d822a92b81cd7b28f2367ab73c48b115f22bcb9b56958226332a635c03b01462154461832506460ab463583e90c5a5a4e3c286bcad170c94191831f2bbf0fcc2008a86883b1fbc20e441b807a577a1bfc37f083554062729500899b052c266539d82a24e729c9c03f2725232e4de88caacf3056cb49438390020e0aafcc4e52d15312eafc8c4aabeb12c4afa557980c655e2a22c57528892fae0a98beaaabb1304aae54ad82a252b24c3c149130d58c601f9610abc71804b1855c5805e59e2a5bc031296d2efeae28bbe81270acc04955638716558a9f9c48127e5084e1938212a6cf00fc9b355d5808a5a523a9c4230ea5559e30a95e2aab7108cab354698afe51a2502c1b114094c2e0ab930aa88f1004b814c8d8096124a63fc38f2ba921963a3955a822700ec240809706520c9cbb18113053e029463f884d00a620ba089d763022600ec2408865069a1eec63f80532dce555c6cf4865aec6044cbb8803b012e5dbc3168c8d0f765d7c26a977510c93236240809706520c9ca238c8caedf5dc46ca81132ed71eec35e5763822600ecbb1976b053e0b14052885511365db61938d83250635b2bb5c113069a1eec35c86931b3e35ec27484bf2ef55d8e1a6975f0d26367c46e8d7aaebf044cba6c7bb057e1ae2b82cd7b1b3d5b9ebb78d8290cb00ec2408329064e20bca9388cf02922194246544780a612cc41c4da986423494632968e98df00eca234af595e62ae44008af483cf119c18f41139b0e00ec240809706520c9c63782a7014a2134417977518de361c01d82a7014a215446197550226079c694809f0afa4a3c6cf86df1b5131be6378d82a6ab0d1c12a4de5888e0f92089cc6f1b0e079cbb8803b0902025c19483271b5e0a9c052884d105e014c6468113097e1be46e84c6f98de361c1a681e70076120404b8329064e31fc69480530966027c2be882f2a4e4a3c42688cf02ca367c48d86df1aa2184c6c64c6f807631bc14f82bb2e0a361c44d976d1ad936ee2be84da9b53363496f8d509b034a841064c6f869a079c1908c6f1a8235ec6cf86932bfa4a24adf87b50c764cd4947809f1a5135ee36f8d8c9a83018c69ec4bf24f5347e457848a98df361c6b6863518d700ec156975f0149079e0f381591b0d181e30384f483cf079c19483252afa21349388933025204b40c9856d1b325dc49aa8d9483cf0ca419281e71aa20654abe89bb0251237625f84f283cf05340ac8d5882275dec678811311ba079c0af816b1ab1079ebb88cf12ef6044c46e8c6b00c600ec19483232afa4c0442a88511136219c071810728e6079c6ac976d1a99079eabe884f11ce2154461850909c20c9419194e518de1214276971d03ce35f46dd82ad07c531beabe8855113600ec193832318de35f4bb58dba98df55f4429888d109a49d442a889b09c200ec19383230bd2067405f81ed05aa10fc1818c6f045a08bc13a829f055a0c5c6d44c6f9a4a35cc2be84492a1e3602635c06300760ca419383231b6e357cb08816b29ca2154428884f2602379444d886711ce038cb8e8107090a51ccbb58d7a91bb5dc446e8d5f29ca26dc6f2884f0bd2239c257961691bb23740a4817d2afa347c42794e511ce5d8c6a048dd8f76138401d88dd136e12bcad448dd8f76347c04f857d251e16cc6cf860d0dc635aa089d77b00c633c4bb88c6b00de044c69481752efa0d36bb88d948227074c34f977100760d4c1a683290e0a1c04192832311ba31bc6db81131b5d31be3078c6f1a5f15f40bb85b291bb00ec1a9834d06521c143808325064634b46978113ac2205ac153885510a2230c43383e307d2038c22381130f2223744374c6f80760c94191878518de34b4697961102d60a9cb734c6f8c1e15f40bb85b10a124c040b58d8698d70c94191811d25b202441488c6b095e2a2c54e83f5068531ae1918c6b077205ac1a18a1e98d70c846358c6f1a7a36dc08e846701224d5c1014c6b98d65d946974c6b8642183c08e974d141631aaba6c57d02ee5a6c307811d2ed25d32a0ec1770afa5072bbdd77b1b195df62be87bb075d4c0601d832906464c04abe577baee259cc6ca5779885a0bcabbbc7bb2ea1511ea2382a32ebf215444d975eaeeb) (ReplayFast.packedGroup 6 0x13749244beb8bc217b475849ad855a471a4bec2e7152655b434986cf2f160c6c38e84730fc1244615f976a91875d149f048c19cbe17b472c487fa2ca179c8ae48338bc217b48af47918eba12aa042d56105c6248ca3c805d05221e4404284a7094a1c5c08092648f230a44ab082e305be248ca3c805d013a279c488977f09561d7432595d28e0b059c9de47018d6a13542d744419aaa354c08c43e985ce0f9e34992dc87cb347cb8e43e39c66391ca668e9c86a713741a8c57511250d3625696588653042ca2c83278012038a07fc28b01fd0c8e2b8856f21d506a62cc859d09961214276412d86620cb40a241298bd217cc92540c381865a52089c8cd0289030e089834d2ad2030c14f803b014a215444d812907ce0a7c4604129825a04a46a8412d869a55a4089412981860d34089829f0076029442a88331b0e230c192832302ca0f8c224933b1b49044e4be832701860a7c01d80a510aa230c1a681131b0e1ebc3c2832506460fa41f2816b088e3462089c0c3053e00ec0528329109a49c442a88c3069a162c08983530e0a0d44380832506461a7c1f381d3135a361c1f483e3088e1e4449a887f088234a409681290aea06a2220c177088126b61f3834d0292361c0b581590882339a417c5e709d90c9e0618d830076120404a832706520a7c052884d105e0144503970492fb0d344d687bb01860a7c0c18929064a36644be8d290aea2fac67849ad869a1eec061829f1aa225f469489ad1557064c491497d8076120404a832706520294426882f00a215f40be97510b661424ae184ad12f9230616282f72ed90f9e6a883e71b0d20ce15f8d828c23070406244418afa0eba1f3c03b1181030e08980c319950c860bb81ad1762076e01080c4825f0a3c04440c39812076cab481db018603140d68d948187030c19483270076120404a8051106621446f240c39812076c0618329064a0c9c01d8481012a0d3430987bb03064b9c2db85b3095a142427e84d50ada15f42bd84892b861aec4679271105e01440628193025e34b41518da883b730241908325064600ec0ed83e71ab6302c3168c6f0882028c42a88511186234c555848d0c8218ec2848d87054e5d541f183e918ce111c3c293351ad618442d74441af1a1102605c3e703b6341a220cd5902d633b21f3c1db1812030c192803b181659d46ad8441014621544618c650c5a516c2568cf7054e5d541f396691ad531966328d592d26357a632c03b0146215446197551b0d2aae6b997551a9911060b897751ab1076e60480c300762aac316834d0f76360c6378c6903b6190431d8c6b01462134428927111a612342848c6d0f760c846329335088131b62848329064a04b42b6844098d731a4694814d1aa1076e01d8d4d1a4a05344d680a3032e21446be88d30bf615dc0ed848c98d31eec0be857d0c1616ca604c0c3064200ec634862d19ea355c6358dab18da46fc63782a71aee0294320863b10aa214460488c311a637442469301266a14246a485b52d1a16ba635cd5718d631a29dfc74b12f5355e6ab8d8c9b63161ca014d5799ea31a4316803b069a1eec0c189291aae13746cc4d959a524efc6ca4d57895e1eec24588d311d2355c2764d5b8186360a67acc69018600ec67a8d5b18d718b406184af0076122c46c885718d533d69e78c691b1a1eec31680c30df233d26abc5df0b6613544f44cf5890202546ab8cf51a5a05344d6952728b6065c02884ad122a36c267ad7510a1233d29e7cc691b1a18b401d93cf10a2234caee53cf9b2a569c6a8530199fe50740b593009a930a9c19283230f0a1ebc1f483e502b2111c6a44de5818600ec6354d5b9b5646fc4608d5a98d731ac0524cf599ea355c0af93009b6f135435d4daf895a2452634c0c30d7a1e145558d0718d259d467a8cf71abf0c94191803b054e05c4b744d078d7a1e140618325064600ec3d78c6b014a21544618d831b0e37946d24c6b9b060a9c6c34c69864a0c8c01d8db71b5e0a9c052885511860fa40b58d06981700ec6db8daf1abe2306153975511820292555d77115561af2604d67519fd2aae3dd8d94954b4a5c4e540c38226030c6654a998a5a1c92549c1b9019126b6194832500760534b2d812881ff0cf412a40c381860c6418d839306420324952842f01fe019c63483728187030c63583212f160b7c17189ad253a3544549831f08da2a64552875b10712a664668a98868b1d2c1a24aa5864a2aac6cf4a93ae060c84bc589ad253a0b8c16f80c315252a669e783b095270c9419184831b3e2a941238a8715260ec4360877d15312a9619283230532359c1c683b1150d26b617182df018631ac190978b2e061af46a889ad063e11b441c8715154926b635e83212f160b7c17188cd18120a2c1908aa512461c544d64c09864a0c8c14c838d0736302c3388c08a79f1dfc35c4d7b881e05d41db4d678e161c643264a95876e103241cc9ad279d030eab08a950c5a31ac190978b013a5c0c01d809505be0b8c94e8d6709e620e425680c328b60524aef9789063e119c6a84d6786425e2c635968b063e119c6bd8d66ad175c0c190978b18d62a5416f929d2bbe248c17182df01865e02aefcd5108ce5e0c18f4a9586425e2cb8186bd2d161ec4aef831b05be0b8c54a828b1246030cbbf86b70d2a38542554a9593ba0c8c14c838d1522))) (q (ReplayFast.packedGroup 6 0x129c045923f210a14cc00d944524ca43c422d81af2e9e082cacb91bf068614e491c83350a1a306ac08d177095a4e04c06941da83a45dac07c4b322ed60362579176affb45dc25696bf22ee12bc15884ad22da5ff4a0e543b80c650eac05c063095145de8bb88eeb00f0a34988943aaba33f5c426885124ea211c504517780ea0acc8bb86e9239145deae8807522ee601cc04803b0c62122c46c884b119e49d4233829f141235043748e7eb0131bac37491dcb00f01d43748fd4b00b51c429b84aaa2ef01d48bb88eeaba30524a2e517785621ba48bb4a0980a6517c504810704ea5744101552980a654a2c01c60f2f7560062ef9616afff0cac196840cafdf05ac0b8908c8227006c08957df82d602a2bedcfd7265e517ab6ac4672fbd50d6316943480eb1a7c241847300ea5f6c25697e32fde0a7c15882b30c6212bc8df861b023a08349b996d5141605d40c9904723224e4c85757fd80c649eabf7d7db00ea5fbc25697e308e600ecbfe8631095e186c08e820d26e60524054885510a2226c469811d00761234284856301220a44144827529ca5ffc118905526ce0cd48df8a0b23a95ffe6bc9193208e5dfca2281af215d5ff625697fb851a4e02bfcc7590eb620aabedd7db00ea1324bf156d5851a11cc18a804525b2008c98882532daa0cac3a5861b0c8e4dcc38a843926815f6ebed88ef2fef0ac4375916cafb701d4239803b2d220a7c15b86eb237e18c424588d910ae02a40b59054afab5f6c14f831f063609d416a97d480eb1bac03a84ad09665f8c73a57f5905a20a43b387d528e25b2625296c9094d01d69698074afe35fc410640758dd65fbc318803b0916236442588cf24ea11cc477829f00ea182473a803b00a601dc13a831705aa02f427291d680eb39d4318803b0916236442588cf24ea014c03a945d00ee041c0a48275040e5746ae88316afd75fac2db57f3a8e22452beac053292e28240a48843041249d4bea57db80763f5c029884d10a249d4423807500ee041c13a97daafe303dc10457ef8dd64b4c7e657edafc61874ab3855514155fae2ab882cafd30f4c53657e78f6620a2bf2cdb1028d5f8e30e84f6afc3064c10457df856e0c7abeed547040d5f6e105831d2ba3064c16a95d0afb3064c10357d7909e234448d57d5832602e2982c4db0d9e554c2bd930493bf146c4ef57d382ce4c6e3c4931a98db00ec2d785b30a12052463657d18afa05f42d957cf82a6028a3cac5e50f295f363d99030af9709d41998254aa275e0ca8991b0af93186c41457c7a3ae5ecc86052ff82ee4bfaac7c50d0ade563a1f9c42b07e62332be2d0e913ae48cabd7d3370191596e0a6965b2f81544e37697ae859f0b3c53d468f8c06544a2b9c68f0ae6224abe1c57d028d5f060a6948c820b14c408257bfa9ca479abdec6eb236d5eee0c185b6af730e2c1b957b78a9212aabdac85111a65a52bd3c14d02a640ea9c9c57127250b0e02482c293df01144f75363af4e4d8abd9c4e306a15ec62ff857725c55ebebc191d8ab175a5cac593a2af5b010c4f757aba7c24ca4b4b57a98a46064cbb957a7802e06b406256978ae214340ab859685870b0cb4b57a58ebe1d6c2ed57a380d214bc0dc86050bb612ac36480caaf435dacb9b579fae1a0d1c3a385b6af3b1ecc416579b98163baabccc42d08ed5e5e3ac8568a5e3053c085833525e15e562239150a9e753cc42254d5806a042c9f0850d02c65352963d3e1258e4fbabc9c4310fc55e46b8e9204af071bacbc1578f8df239babc6d3e10a1a058cad2d5a511a95e2e3bf83b4af13065c2ba85c8af071be48db57818cb212aabbec84511a24ecabbac52b2749396e2f08e5aaa1315dca84577180d25db629784aaaed7239c4689694aeab1f5c3c154cfa99e554a1a9c09906a54f1604c93c4ae8b034c015570586560cbc12c57038ab615542d756e9a4a643fcaf0909484bb1f4c12e569580824f92b49c32b065e1c44390864704b15a2e147828706e559d6b8e8f3eabbf1f2441255dd81ee0dcaae9c19725e9561e3758f32aa4f00a412952f5829e4bd2a4ac2eb01914fbe0a88035021603349f7541f8382076c0a3541d896639d29cdc14b273550462b89410a82f003c074541182a2165a9bfc56f0bca058c286937ea807034c0a353cf82f615f42da53cd832e15d42e2533b813215d49e694cca603058c28693bca5ff15f40a152ef8a7216d28b2c56f0bca507a851c60d1b550d4604c8350a06305f42db4de5885e11d26e8cdab0b621ee499a4da9896636a26d5c5b30b6e146c99a4da9895e39d26d2c16503d936662f88d95889207b26c3c16502d640d26c1d0e9299a41f26bec2e3019210bc18d4d778eaa35dc0af816d214535de3aa92ef204135ce12894949ad7006ca084d5f86560cbc12d4d5b80a2505c9884d59825a35640a2497782ca057c4bb4d5981aa50c2572cae50cca2b9a6abc16502e245226a8c2ad22d9353694c80a8838701940e14d498ae2056c2cc4d2d88ce105a694c4d50d71349603393529a330b8c0644d0780d2248c0d9935299ef1d743af8069095533d60d6814299e30594676c15f20d9339e673817102da40c2673d13502d640da665c50d2b0e4f82637c15902d63892636c0a913621222635c11d18c926b64d6917498cf0b8c0db80ca98cb02140484c0ba7c24bfc9d14c0989be) (q (ReplayFast.packedGroup 6 0x146c2898489119e49d4a3680bb211e139ca3e9094802b1ee47e0981d01b25c7c10e829f0076025417b84e10ff640ec0b594fd0029036606c984c870b014c9b840d9853e1ee40a480d91c7260f40b581531d1e393415a95691d3d0ad63dc8c95192e45cc2be969b30a6119c30786df0dea3acc18b98511d6903663dc80d9056a41bcc1d816b2ad246fa15ac21d0f72416c0a487b90076025417b816b002a5f6423982138dea472200ac48109161224317801481b30a7c3dc846701b2084c13293f3246a1864bea426582921ee401d908121122824244858f0c3212f455e421382920a7c23387b90076084c0a98265056a18b4504848a856b15f42338053056a184c10685b10aaa4b9a15ac57d2d3645cc23397ff1bb6183cc2982551ad64c74ba58145032648ec1fb84e52f7602ec284950484cb55a48764213aad2420206cc467077205240e9821d0f7200ec240809505ee1384bec848b091218bc00a8d111a2a615c84498270b1e585cb2788e9070a211cade401580a6036406e95e928be211400a8265056a084c44f58578076119cbec84890a12559c3dc86f5212d61562bb89a4b0a70a2c1428372b0a3604c3d989daa2e706bc1d392fe9f831ee48b98fc0ae3f38e40af8e5c9f8300ec2418f891c423f047f7827f2d2a5054a2d88d711b2002c44d884b2e3e08b2c27c7b922465c74bdf4931832a24c4b3d5139a27205940b89154a27344e40b39212b09b1ee401d945b0146214442386752b7a39eac25d71d30591fee3fd9735ae6a516ac24c7b9178246128b9c7b91cf61ee4a0291729413233c46c927510962822b51d3e111aa4a5c434850d18160334b4b81932d460392c23c063097e1292c22c28d26224b62c21c48b0c5a1af26a8cd51237d0ca619a8328b0831ebc30a8700b07f39c41568e60addf0c5c93ec35b24f9590635e8d292dde16ca48dc15f2c8117ee4228843109e234493a891b28da17ec847563d9a22420468a963ca0df41bc9f9816b242541be8378171211160f671c93f31d4d60ee3dc905aafb3014c46788d911a649d442588e92fb160e606e8488b06f1324b3949e18c32278293ec35905e90e161c28053127202ec130927c97d72fac75285e71d551f1e3e38140b06b0afc35e87b7285d353601d81711a9a60ce3c689caae331814b8c5657857e595ac18c4d50b6960be26f9008ac7b3f5c01d97ed2c7949f6077842524f960b6a7291a0b0571394a945819ab7e6062b77c1492ddd5516a9e9544b0530654b3d582790b649d446888e50912163cb0b58258f72448a3fdc4e100761fecb0f81d903c654a2a7ec8cf11b249d442594fcafb3517c27096170176041c2ef97d8b0471eec35d54fdab7a53f449c57e189c2585c05f85df2fc1608602995bd09c253f405e573989ca5ce418b581fae6e3efac0ec7b91fa1606e16a8275062d60661b99813063a605621886ce9b0f361c8df581385c2604abf3c7d308d25f9a470c32b065e094a3dcc7b9302a35044705817897e2afab5bc4bf2d6d6056c0a803b0c62122c46c8857136e1bac82a581580ea1bac88e581385ca0dcac06d19127e6411a881d71707de569a3dcc03b0c62122c46c885722061ee4c0658118be25e32881c7b922051fd60a280d50e491ee63dc87f49aab0ac488247b9a4ba236442b87b92a6226dcb3890568f7323bc1598075223251740a480751aa6355481693f302a6447c84d809f0afa182cbe885b10f721e9c28986d50e4a449434c84dab01f059c0af9048af730cacbdc47f58dd639d492e88d910ae1bac3fa89b720a95cfe0af810b2e7d60364db8e2aaffb180c9d257ed814a213c473884d24ea1384bed97e3937e0774b0b57cb8076057c08589b728b62144316884710ce5cfe03c97cb06515cee0af905c95271b7c89248e195262384b9f9040a63b0adc0be8d6b1761440e03a8e50a19311a418b4a9391c201d488247fb89c2239c47288e9109e49d44239269137e0754a2f47f580ea447230ec5830c0626921a6c0f7024506e63e4931d0fea1fec56f407580ea55840dc84ad00ea31ac0dc84ad2d7e01d417182e705be06e425686e90c3a11cc1a6861b19ee248c03484a703661c5c1b9876727b1187673f84b123b90d460ba8202837301d4b5a86e900ea00ec1a886d5219206e454980c9035a06dcb9d88d910ae02a40a4910308e61874bf193d90abe0832881d10302a642620dcc3510daa432403a82e300ea1ba401d86310916236442b80a9029247b4239861d2fc6082410681b90abe4f62864c6d521915f1e0b8815921d1368e2c484da86a31ba414f83511b465f1c8f650c98dd6476a6d1c2b3053e01d416f82e322ea368c6d090c9238d5f1e239831aa193595441c435180ea1ba4be3868905660ac414f803b012a1204b308923035a18c424588cf301a5ff42718351294e432485e97ed21855ff667b96611b365ff48e1580da2e25ecc85357fdacaa341abe3c68900761204b308923035a18c424588cf0dbe5f1aa9fc4bd094d03fe15b80fea2ef2a4c171860503725e94a928067022e20e4236953ea2eb0ac48ba49b1a6d626c49b3407580ea45dc25696bea83b06c44d24aa5954a214a751c4e51125306e2598ea280eb603403a9177095a5feca0e4075affa45dc25680750d3e120cc06847f0c626044c0786e9233237847518ffd023a0a4403194e5094a) (ReplayFast.packedGroup 6 0x238602288e0a2e71b7c79a513990ee241c2e44ff991ba3fe2852c5ef0bc23c32837cee32f363d927fcd5a3010a51e479a86df1e5931962608c649f831bd47b94eb3ad760242747c15321b1021646e808486a306b41a84e43823a186c9b94e2f8ebe15926dec5a50d7536062398615041922ae455815902e2408268ac7cb15c533c60a6815f204931be3dd8c6e992f00ec468984298df5d442a68c48810b13040424c6b8c1a1ebc4144bc182ce33c2560c6df234d2826ad480a4810b31ac04247158dbe1bd48d54441828e05040ba83b0810b0214ab082e305be52745e0947908820244241871514b231bc5048ac10cc61b7ca2d815f209d28263ae8a0898df18d436f973b28b51c566c7871488830244ab082e305be110238ac1190eba1c2438a87590c9a197a624c7bb2fa12f06ab082e305be12b402e947919ee31942538a098e2e04623d3c7a72d990fc60a3814107e20fe418f41298bde04a2485c5f12465227e0b3907c8ff71c4c97545b187a62cc2049c0930b6117ee4d88d00870b2d743328b5e864f288c3fc8a34856b31bc72181531c5d075642d885d11a2211c9b8848a81b303640ea80150f7202844f084c9306e44e40c88a24802b075406c80150f7200ec05080a510a2234cb4a82b5141250ec89c81910982289215ac7b9002a0364c0e81d50076029442888d3091618b415a890b008a0a34260957917790ad6a1d803b014a214446996950f724614826816b098260b4512944502ee42d20eac01503aa59c43dc8bc083ab607406c801503a90996029945883ab1ee464b803b014a2144469848b03aa05ac01d80a510a2234c24587b90cea525c73d41d5814a214442383851d1d036600a87fb056e03640ea8265056a132453942b5856e1ee419385fb20760ad40b390888bf70adc3dc83270292057c0a9914d113e429215ac7b9007640ec84080a507de3122132c7fb0bf6075606c80150f7200ec13295c31a2a13a40ea82b52e6a59c4c1e41d58f7238e40ea97349a2b005401d87b904ca029442788e72b86036464b82b52e6a3a7c72e86df2e3a585c37a8eb31d5a177c75a852f274a15dcc1e42b5ae3e0374bed426581b200543dc803b1a2a09944618ea72fb65cd406e95c284cb345400a87fb01b20ad42748467056e1ee471c82652e69345600a87fb01b2119c15b87b90076060cae88e7a856b1ee401d80a510a2211c469848b056a0e14c1e42b58f72570c15b803b014a2144469848b0c5a03fc28484670306559c307980313da0ad4b9a8b2516562cbc4068eb4856b060c3dc82b7192e570c01d815301ba5f6c74f82b51c99325eb1e8e3881b31fec15b80150f7200ec68a828d1f12325c7d8815f01522144469848b0c5a4c4406c4d158ff60adc00a87b90076388464b8fb1014a2144423886711a6122c316973f1f11325e3dc8015192e40044618f88992f1ee400a96711ff2570c2848f8911864004ab386f5201d1fee00a803b1f821feca1b8c969a23541c0a24c978f72282401d87b9014a2144469848b109e239c688490b807650dc01d91952226029442788e730951fee7e080150f7200ec23387fb12162824b4a88d910ae02a40a4811d2d492f0682d88c323c128268ce88c32099242ebb28fc08ff71ee401d80a52b862144427850911a6239cb4a91950dea46a4ab3919d2e6e60b22d8cbc12389005614f87b9007600542d88a0928b6028c316884f11ce416c9f987fb051a4c44c278d3d23b11fee31a8d1123390c9e01d80a3109e239c240890b0a12516c31a862d0f72325c9f98327233a45546f68deb051a5c049888d6b042e34f491a96170dbe5c7437a85df249a491c92787d328d211a44fd8828864f00ec051884f11ce2134938945b0c5a1ee4688828d26220c9c68a8d3d29ca1fec91d817d1b011fee146804511c249c43dc8ddb29ca1fec91d8d81a99a43b268acd3d22990c9ea2d862d0f7200ec051884d109e239c688828d04aa0ccc07f804510a2219c93a84e12c2e1bd433a86710bbe34546c083ff062e0b5405f80bd03ba0c9a6c0d5a916361ecc4f64d15a2c611a43d995791059344631a9113309660dc8ca4c978f7240ec8268045051a4c4464b9089220634f48404c978f723124b5b908098931ee4b0b86df2e3a1bd42ef9095211e5f9c84b4a09b076057cc12489f851a01143dc8d631aca4fcc8aa803b0ff618b424586df11a6458447496170dea177c8b197cd08d21eccbf5882d10521d9c2a987d518911fee14680450afa4c74b8080ff1ad608540a283ab086a5a0cbbf86138a26141a2d8c015053e1ee42d8945b0c5a18d43fd93f30c260474c2286353091184e31687b9300e184a3fdc29f300e41322d8d81d002a1ee40a4983b27e605ac2d887fb237e4b7c90947fb802a60740a4983b02d616c49f987b90ff65d946a092348ff70054c0e8149307605ac2d893f30f72120c23f87fb233a48d431a98168ff75d9400a45b1a7e60a7c3dc85b1008a0a3447085fb242636f4307811d1b024b622d8c29f0f7247149f987b908ce16c4b4a8613aeca46722d8c8cf11a649d447485b08bf70a34b6a45b1afc20b5418d40d981b234f47fc40d9936e213c473971d29ca401a00ad81d309a3f04c0e80d90f725c7c00a81d502be448a0eac0532f4e052401d90811a2e344c81d902502ce42242be85fb28be075430585b10a12))))) (q (q (q (ReplayFast.packedGroup 6 0x4d49478db5065a0cac66b8cdf0bde1b8c0f68ce3087e52463d8840e9aff013c6a983b319e60d841b2832d066234ac2be81470326073c6ba8d7e9b6b1c841b184e101760144a6c4d7f8b720d8c1b0835706ca333465584e1136e213493a80bb0dbe01446da4d758afa027c9474c7385760fa2424c32f0656190c12d43b39b0a354c02795a3109231cc6408ccd1aea34acbe68d9710d60eca6bad4b519e5334ea3681931bed0ece1968331198e0ecc0c9819d028e160c6864c739092120cad195e69093568c160809b109212b46698c73190a1384025975b191a279c0a4850900a2189c63b8c8f2972324c9c387170d264a146118c7a99a712d4424d5a31092334c64284e100a633244df885d108e516467e4cc9865a0cc40c98195033a34ccbcf8dc69093568c160809b00965d6c4f3814900a235d426584e109be13746398cdf19b251843498cc92aa6555c66b8785252217bc42485989aeb012c04d89e700a20b04bad95a3065a0cc46ba8c731afe31ec0bd8c8f2e2e239493a946d01765e9c6494d7f98e6012c04d89e700a2065405d927511ca5c5c3138c8e9aeb012c04d89e700a235d46bf862719ad35fea8b88e9108e51646634d758096026c4f3805105825d6c6ba89bf0e7e51b40c98d7f108e23a4b8b8df702f634aa6fbc32d066234fcbcf8de69aff012c04d89e700a20cb419894591a1a5e7c6744d758096026c4f3805110ba49d442388e528b25c5c6848d618096189a690c69f0e421c44195821d066a0abc31b864f17c9326605288e190a2234c2fac4af2d290fa614688e0809f013c6a94329829205b40a98d61183a3482027cd85010a0ca42fa804f00d20fa4b2f8c9287d301a4b2f84b5013a0cbc1988069005601346868cb71afe057ca48404f8bea0ca46c280852bce37dc042809d065e0cc4034802b009e32641f48d75196631c44358c9e9aeb0fa4042809d065e0cc4034802b009e35d46ce82bb2f9631dc68485ef02ce569ca99945b10a6132c31692970d7a1e142cc57cbaf964fcc64743e987d21bac6e44df7810a0274197833100d200ac02797e1193237dc3758d9c9933324c6e38d0d196e3264be582bb1be55f8604295e69b9b1c841b185df0be6373429793a529b15f561568d88af530d8c1b0835706ca32aa6fbc577013a01a43908363251e53621f4c0690e420d8ca6c83e90dea37326dac72106c653646fb4d75810a579c3dc4c9999265cec65b45f586523614b5a8085013a0cbc19683310bea507c64980690056012c6e38d0d10d65f346f345f58e420d8c1b083651246072c03494d886530ca42fa4c11896a58aa2fac36106ca16e40e58922865317a46c280850bea365c608973711ce23a4476884f11fa211c4488c992f520ca464f8aab955649e2194c8fd010a213c64c97a900f60274bea94c5058202c4016804b016605240bc97e11aea33f41948db4afab23f4bf08d8b00965f52bf0d4e119e55f561b1836106ae0d949bd89e702f20144a2c8c65267233e2bd4c0850e421c4463b8c7129c2058c64293bd255a012c14e85090582192424c4c11895a15bc2f484dd010a0274197833118225ea463b80692d8200ac483804b11fa4c0464257a9895a17a426e84b10ade0274197833100d25b04491802b121a064c025889124f233f2608c08518225f5264cc9b72a6231da608c085095a17a426e84b518ee26dc42688db2c4e5ea449145f5810a0cb4198857d183a051c0a4817b02fa064c2fa97e1182212d463b4c11829217a401b80a310a622340f581ed021610fc64184491932183460887af0dd63252bf0c0852fab12d463845f58bd213742fa962b18e2042c0f5888d11d65c72b15c0372c5517d663b8c9f0bea49a29c4c32f06624e22be8c9b707de5c72be6c17b18395ede08584b52a59507e2c1941eaf67017498e57a783265e7e2c1814696a72d4c1e38b40af3b0d3c1d0579b95422a3c1dd8aaeaeaf288450f83bb144530b616480ac984703349ce4c1d8afa04b2608c32d065630446038c2d07763072603c32d06560f041e98c0698230cb41958c1118460f1c61a542fa85e1ed435e5735829a5cd2ba5d7b7094d5cfe0a690d6ae7712c43dc53978c5a4e5c2d7549f80d233dc142828b293d5cd693897b300225232909c1692425527ea4f80c4ae3f064c06256f781aa4da2b66c04d0c4d21d643a93a2a5df4bbc2d956b78c4a196ab52c1eb2ee6236c443563d89661ee2309c52d0c254cde99b837305c6032a9ecd2b527b1583e15e92acabd31a5c1db55d188de20b2ae1c5091919184e06a8612aa6b0e3cbcf55058382032a295c5f90a562672a7ec8e909d91c0630687af0e0254d435a549d88d25e72a4cc5190c1a1ebca87870128f315e4bab543b8f5e1af289cc197299a15d489c5437866a2cf29b9c1970b914dc604e94e30afa05eca4c52138f1e16724a2c7470695110e2218944810b33dc0424d17a4265332042c08500ba027468b8d8b263b011c4f352eb82b24b9e01c960ea49f188c34e870b0c91484e9e6887d1219345e68b9560a35300f40b0833501c545ae8de82ad22d5461601c803720893fe60b583352dee02a268bc2df05c64612632cd171a260dca042c0850086558416f82e300ba027467b8c6513ce0462042d479010a3cd47fc80850daa3cca652cca519460dca655ccab19520dca8c2c11918c9) (ReplayFast.packedGroup 6 0x1c84388864c9a1b0cb41958467057e103263dc2bf18f5327668f961e951b327465480150e221c8ca27952b02fe14846b7832b1b1233cc6cb850d066a2a3264ec0b1193a1b7c65f4c9d8162327437a8cc2993b005405882bb12fa32742708c7318e2014c258803503aa02f416a8473062e09d403b884511a259dc24585090c5a610465993e1193d33e63dd97ba865f0cbc1958049058e094a671c2c518f5335e0bf968099a705dc60e4ccd8d26554a470c8e12d9d33260429512998f0cb419582bd19a52a266ce8a89198e335c6038ccd043a320402984e1096a324c13f884324ea02f416a8ce3281a3324bea4ce3980e4f7cbd44ccd9ade21261b183571092333415d829a99bf0cb419582bf29213366332867f14c5335e9f18014999b0cbc195864304b121ae1b18357065e21aa663cccd1512323e1978331013a5b2a544ca89199a323c6638d9c99a7119c2064cab99562142663c04d008e334c6634cc986c60d5c14c8cc90029334e16a801506c60d5c14c86f91b0a332615f8467062d331e270804d008e32046b78cbb80a602f442e8cab908e324a647c04b2f5201346b78c8f151200b4bea80a510aa214444d88471956331c668833504fe58546494cab805a5f540528851108e323c64ac053192712d49484c8f808e320263ec32d066206b40ba813e98f70cb419587bb03061052632cd85054635ba544ca89180f1be46c24a89802e281c25c8717094d28f604e97b2947300eca2d80a5029256a2453c8a70619005637c8014941f5ea41538d8893cf17bc01f97530a1a132cac44991896a2962435c32b0536094a1d9c10b141d013e5448a9b078e2ada00acd85009e354c1d9801489a712bc06c4015802a33321f4c09b0096279a00ac4d310d606540a696f9002a0fa451e89b718ed0fa614f83e91ade0ac46ce46a591ce560c472401586c20d944358125038e134c0a6819509c213a4053884d109e49d4938893311ce02ec004812b0ada28f435284ed002a177c4c889a51b8d1a96269886b029a029c51e84e1032a213493a80bb00a224cc1b08365024a071c0508c07008e301c02284ad0e421c443278a39142e291c0c3840b18ca1a945254c65922a37ca603c94d13cd28f6435819509a60534426927109c249d405d8009025615b4028884f11ce24ccb7c836106ca04940e38c931b5e138427484ed002a290425c8dcc929f11a43e2486b9a5621ac269812d129e213493a814919020cb4198805319765be24a7c149136e49a463b486b89a621ac426894f013e04b40a480a3005a4e224a7cd472a9e349c1f482b7053e34c40b280a690d721ac4a78cd7065a0cc4be1494f86c20d94a7281ce90d749d4270886b017651b40c9894f1bee134c2708a3d29ca350a51ec0630326025c1968331013e051c98e856d0b0633243518d0c929f0cb41988d472f3e37ca435c4d306c60d841ab836500a200043758deb1a8e059c04f80a3263a214c6e48c65252e4c04a728df289a7253c04d8cab180e49d451e84d309c221ac647805319a626fa435c4d3129e28f44358c0701361384197833118f605e466c805100a631dc64a8c830056012c02480ab190a348463e4cd9a4ea0cb419880bb197751b40c981470b06366a63dc4d318f612d463d80532e2e23a4423945919d121ae0968d3f18f64dec699886b19d1301e51e894f09a6210c44388e511f632ec603812d1a7e31ec25a9716980f301c64780531a1212d4a2c4c07980e335e3758d46980f5c5c25685ef02920d841b2832d066205e466b8c8d0a12165c2ce856d028e064c0e781eb03da201466c878f180e180c6fe4cd99906042c67c4cd78bde138466b8cd919fa587c63b4cd98bde33646649279190933662f7886b0a1a484c6414cd786c60d841ab836518ca37244358c949977253c65bc09b1955328e956937b057a062a51ec94f09a65f3469544d3947a134c4a7c6eb1975134e1b08365024a071c0ca84e1012e328c4a7814b019a32dc2f78571273a59ec006887b24e2134c47d8cd6996f026c2708cb724ea1cfc66c4cb78136210c65b8cd99956323a65bc053021652d4a5b95ef095a14246468dc4929f328c04d819509c20cbc1988cb70086253c01580510176216c68488fd09c2025c2f781510ae222cc66bc6a10b3132de6848c7709c206544df885b11fa014c04b85ef02a215c49ce859900221a844594ca39a26026c6518c951957010c9c44a3d86c20d9409281c7147a5ea2651d4b5296e12b42588509191a372251ed59f19e606541958a3d053a35bc19a8d888767354c0278d8506c60d841ab83650766328c6558cb719992646031931d0976264265bc14d196e336414f8cd7014d33660a683e91ade00e40518cd7909a24cca728d9a996f05340ca96f91901328e1d98d851aa6013c6798d7f19be328c69589b710a64a5c0af8193065a0cc409681470322160c15f8cb719ae33646718794996f15b40af819d1bce17bc67185989947064c1968331193a328c0ce81470b0632da66fccdf2f51338e3c28d2899bf33cc66f8d2b025b0d841b2832d066204fca83812c99bf26dc4299297111a057c1b18361065a0cc40c4819119be051c2b6858319c60bd415f8d29080a0c6a671c2bf09d20d84aab87850f6235b4094861f03da16645cb87f91bdd337e15f809f02be26dc429888d109a49d41b08365039e)) (q (ReplayFast.packedGroup 6 0x61860ce94e88e5728c4c308a2d0e561d82133c2670055618651898610cfe2862c30ca3130c20df450f5861871a1d2c123867d0cca2894517826d0c420a6425d864c8ef31de43ee575d8aee1ebcb2885b30a120524bae4dc9acbe12e46e4806d2d6e4e1ac2fc50d2b61617604e928eabdf055caf752a18c2a247e3d785b6846301ac48f4105823a4e041488289020a06ec0da977f2f2e24aa082d381023a5e9410592a108b6022c082892a845300cc03940058462001411446178c2e59bac2dd0f9033a3e6a960c70b2581450e38f87190b11368e241914297172e2c3618b9c8c53086c38f87190c52368ac2cd2bd0639615e3348bd6b0a319fc332867117a9450ec2891130c6a450a84ed09d1f4d614631886332215613e533868315890a4e1b38359052561360d095d6b097014cb97c0352e5d520ea7b9482926313844989716a61317bc9849716b09353dc35784dab08b148cc20c4e502ce53b2c1ec14d12662134b145427adb615aa937d42724de584ac1dc583134960de0b6962aa83b18142c1941c982305b42f084dd182160b6261967eb04f1f0c57057b5af6a4b9abbec4b329a91a8e04a856f09ca1a8a5f9c5e52b612f9e28d94b297c70244046806102310bae17580ca87b35df4ade43d187a20f641f083db18250f661e88bf307be2f8a1e8c3d507b20f445f3479b8eda1e4c3cbd5c713f11bf63cb86fd0f356096195838d06e5607621781f9039d4b3e21092ceb02f20444de4c0d981a0f0c1ee83db169d3036c0b8b3907c23032c0bc3cb07922cfa602c3dd07963012bffc3bd07ae0f3c60657ed86b60db409157b180c612ec02393a9011a14fcbb3980aae175c74a8e946cacab18e4a11545f8216517a047c0470976018c0474ced82ce33b2a40c1972901501e30d9406909301344244d33854634ca089d59f0225539e64794e69b77027c6dd48338bde20caab5c2b72ca9341e67b8d06870710641c14cc78bfe55aa10bc63b042d2f860bf8cc68653057c19447398e722f82ac9c4232e15184e2c28612a30b00ec8c24a3d947a564ab82c1bb2f61357600a8d5c9bb306a46ec4c79813231e2b41d7052d05534e26a94d2afd71de426d57e789864cf2bf0c4b301b1552e25993f2a793014c9e448b1916255f2a76d4ed2d4e2134aa557d5896a54cabe7c1ad12455f2e25a9736af93160c0e092a8aad715dcab5551f89c2014ca8f961eaf87139404b927511260034a3657bb818e55b441c5481a99a17a40a5810b2901501e2389406af6712b425257a988e65f22bd3c29f147124c6473893111c95e7e0ca8b0280ef00cc13d8076aed3122c9948598842f085c693c6551a4d5d4e25c940e844300d442388d3044256f2b8ac02f2fd954de50380c72a6d5b2e38f86488b3b14342ce56c593aa0bb2b51c6cb13aa4c92b3dc5392c4d585622691c8a9d3139ca745605898659ca9f6c04727d957be01f96a2a723006c9c8536b890a29d294dc16d25364daaaf3d0cd23ee06847ec55a98036008404655018d125402552c16d26d61e24552558f85460aac8ce5583885a10e4105554f9016553a61cc7f10ff21fac61c554f900a318aa91c31107265e629ddc03b27761232a8bc6310c6a3c82a83c93f255553060b194c08c4b026c0bd857d0c16184c26d957b29a6189425354b989865afaa58c06d2d6d5246a58885aa7e317ac3e58a452c0a2b8a363c6c704e25ada9d5c70502ce52e4481800110ae54ba4ddc03727f226ecbe7535f82be23c44db52fb8f5e4bea909c52d0b113dd60b7958e9ddf11240f74dfda97a4aba6fbcd290b6537be32a938a9bd718842534de7808e4ae424987490c4619226e6c6212781372600b801f27e136fe0c895749b6b0b24b01493190ee49d44984dafaa46136a090c09f0241368600b806d27aa12526cec179264d366eb2f80170c4d17660e085d89aff18249a34d538afe160426a87d32aae1adc36587a929f1351e1648d438f62555a69fc0432e9134c6979938b269531760ad9268989700bc0544c3b82f25b125f0c37b01be0cea5a3c15902d63dd25a0cbe118962d0459c83bd16752d061e783c316812cf65a38b3c986734c461d8c330ff23172699c2ad235930ee3fb880f187534c640588090fe230da07cc0f701f20312695cf471dae055c7774b4787860f6c5a34d278d2a18aa29ec5530a7904c607d8131275534869af96949a374a9421c80c49a271ebcaab4d0d82b6028a66fc159054e02a207ec50301fa035a089c17b0afa183c80985b32ed2044a669c0532e29334652b830314a1320e28480e898f71bac0d44c0780d2129a095c87702550cbe1b1835705360cba544c17f28a506a60d48a891b152a36270893883532a246ce8c07190606a45468cd12faa31ea668c4af151a00ec052885111a65a5463dc6df1ade4fd46d041a9951a12bc00a8d0d02920afc196832b08ce103c3c28c7b19be06a437a8dee835300ec051885111a6122c42788e710a64a5c9f981a90bda346a641ca891b3a301c546862d19060524a2d87210e22193463995e699072a246ce8c070e421c4464182bb0c99320e00a8d9d180e34345448c8308e618b454680150e421c443268c732bce516c109815902e234ac6698d96990700546ce8c071a1a18b45448a8d00760cb41958d1318e6579c245945b1896320c36f97d91b7e25f46684d139512) (q (ReplayFast.packedGroup 6 0xe3c14282a906ce11dc3f3847503ee61f4b8685910f2e2e4c6148421024e0f343b689f9117e24f41a3872710411e5e34e8591071e0a14154836708ee1f9c23a81f730fa5c343948797070e19e44c2882113135c2449d4985ae1a0e3c62f8c2690430f34b874797970a2ed42108127079a1db43cb970e8d3b0e3c5a193bf071e0a14154836708ea07ecb1242a9871e2d0c15444c98cea2862154c82105522604264869d050a2dcc1c78295256e020403e8087048e08d44c28bd10cee26240154bd192ca00aa4c2c98500552dce15484c90d3a20849df962496b7289c3968a30965b01740654b17946628d43f48a3093870be450c48ad8e5a1ccc5bd486593b21d4a34ec1fb030d13261548981013613240fd89c32d7601140318e8f04724a7a33dc6770cf62f42337c3872c0d0b4634e82d08cd719ac337469d8d3a19eca10469d96e61a0c58b44c9b0ea5aea154c82117b210bc44e828530fa5c3415484d50286051c0fd886512f6270c00d847b0e161c343a0874b2d76266ca448191115a35ac16395a90d3a12b4264855b0a924b8c52191c3165a2d6c90286ed248d2c9e5398a7d0cee29ea330cae915e219dc56242a9ae1a0aa40fd886513865aec0228b270cc206444568b71808a018c9d84b5b8f1e47448ad923b13ce423a596cae915e219e45334b27850a0aa44e181fb2d7625ec3a580450e8211ec2ad860d03222ef4456c23f253d19862be85ae8b7f28ac50b85bf14690b463308b5a855361f45ec842f028604fc010838f068e1d2c3a0970d01aa161c1b5832b2d7658042be801b137255d4410889d050a1ad4456820108be2d8405791c905a22cb45948b71090a2c9c2a48b010552286a456c47b115a208a410cbd9085e61f40a48cd9104204fc775c5450042156c252482199b208040a489811dd6026c41080ad002e00747474821ad760e3ca77828519b2080423d8821047e156c5de4eeba37a3bac0a781591e013bae7758165213546f679490bd029a446284fd1bd239a05a40ae909e99b30a1466c847b113a26e41c783470e82208a66cc14917b210bc1b5889d30fa5c341c7832b08be5aec1a389b92a6a1d2c5e38cd9027e050ca429575003602bc8e084f10a92290c8e18f6102d6421a8e0d057266205ac8e053319ec23d9c7a68f571486179c2a4960a99b30524a9a96bb30ea22aa5e3c149310661e256dd1bf02de057480f4a4d978e164c5e94a4399b22b6c52685bb1485497e8e491c30bce46fa56dc5bd0b7e2b6a5ecc38f17b25ee2917c0c505d93a3e1c7802b2d7601140914d2b83ee10bc0e54981871e2602336c1f70cd92d76036978095cb1ff45ae49c3871e2b9210ac21504ad22ae4e18d2b115605b47474d2b938634aa835d20f1e8a05b48354b45943628841e58a3296532ca45a283cb16cd42868508aa9079229fa850c3e1079a29ba688d0a1237d33665718ad30b8229125ebc7590eb6208a5b8c7c32392489c917987f1ea92d865ae88030fd62dc25aecb7b10122dba142c38f050a2d0e3a08346964f2d845a183cb164d2c669b6865a8ccb2d7433f866516312d7658d866916ed19b62178d108cd719b43358683163119b6588866d16b92d2e5a1866b169524be28387830e4922763ad84312f710a1666c96bb125e0c64142824d2bca2f5a141c387050622743b04cd997ae24bc66c9255885a1d7413897b895db19a45764d119692071a62fc74b068d19be5af8b1b0cde2dda5ebc28512f61d2c5734ae583f6048a497d6bb051a2f54b5d8247050a0e3c195845b24ca2b92142d6bb071e24bc1428bd708b660945ecc709068d2f5e49796bb051a2f561c78122930f266c091492f925e0e3c4c384c10245261e5ea898693872f5c4e18ecf02ba3b724e1c15513852f5e0b588aa97ab19ec33b8a64930f2b0c33c8a588cc32c4433c8b5e8cbf198432f4981868e1c3c06b492fad7618b492f845b0eba5ee413883190576092c0fb8067177a12b4b8695ff03f64eb42398201125e0e3c27a8659068e26e4a9a870f0e161f7c9b6849b01ae56544c3898116022f549159255249661dc8494bd58dba1bd491e4987a3921ba48e249819302261c06c817102d641d24c3c9871ec6262e3188f4c930f05bc77186e31db52606bf78ee51ece3dc4c3b8f54925f18b4b86838f0136135c4c5898124be1d741a389b90e1616d4998820108b611cc4c397b90cb21f7c49791c92fde3d9a4c0c9890cf22602330cbd50cc219ec33b8bd897ab2f54335866f17ad2f565ea868318bd2d26688813e965b2dd45a483cb1659497ec28925f30ae317ac42c02f2fb5620e2c98591159162063018822b0ff0acc3c78b3096d712bc8814b6988560ec2580cb0116d62da42e08b7096d716fc2de8b6a96032c0c58085bb1609019e03382df019561f61c7842b068e1c2c1d8587bb0f228ac2c68a26b0f328cc567858f15c161de3c7816f0a1a2d9a154c2a9054e0acc90542a99e7e0aa47b4426784d6099aae1c4ad2b8561d602480aeac772144423884d24ea58eac39c11d011d4d86031811d26c161c62b785e130bd52ae2b888730bc252aaad9c11d00c61304ad9586f895e58aac36c0012e1561ae29c8822b0d3173c36542738946129431082730e4a4f542c398678d36136ac32c7af239153b627294ecb0c7014cb53582b833a60aa93bd27728d950ce01a94331fad) (ReplayFast.packedGroup 6 0x9ac1fe83ff071e143c1528123130e19dc1338f4d0c620854168826b07fe0ff41c782a5024619dc11a808104ce3b744c38f4d1e16020c28783ed08020d3cb0585450cc212143538b74890b0d3cb05814b15aa3bd40a195750b0e4a8c7b085c1090919863538b98869f291c0ec8a2c842b0b4413583ff07fa0e3c15281230cee08d40408267196a020c136832b085e0d3c79e821515a10b46152823504d60ffc1fe838f0246020413389870a1e29ec33b898a84cf09ac1ff83fd0802099c168434f84d60ffc1f6838f0cc2021400d866c84cf020c1c782a5024609ac1ff83fd0cee261c287808108021a9c133834f14651c1e38387871da11c1e0b181511d9d0a9613583ff080208045c282a48c5f055c77642a584d6119c2878081046a18bc79782c3054918be1358081010608d41fe83ff016618bc2488f4c8c5f29cc9b58a7a8a1f08d4136826b0a1e08041ff8401170a4782287c081010608d4136826b07fa0ffc1c78123130e143c3178677808602b2317cf0f1ec63d44770850d02c62d8c3838b56854b46cc152916e8a232084ab2876b17e10a1601b8284892f35548914081871e125c100812304d610041ff83fd0a220b4424b82010c5e020c13680810fbe2894516867714611f7e0b3816d205e0aac81d42d194fe286c2c98a7481030804135808508aa08d41ff83ed071e198400d8081169235dc1684755885e10b4596466187fa0cac22a866106921c244958be28a23125c100862f046a09ac1ff83ed08020ee43ef8a2d15ce2b2c5518ae90e521db42a2875515aa0e9445e88c70a22057c88f47df84d610041fe80830c5e2c9c11a826d0fda1f7c57847ed84d60ff4041862f164e19dc1358401158a1aa43f644978c5e020c13583fd164e09ac1ff8401170a125a383c67716c919861468c5e892f020c11a8a4d0cc2125c8e6466184d60fb41368235010629348f082b10556198431783ff08020e3c00d813f10ca1c1c86f84690d3a1e5c91348659346261c233917c8cc329343178083046a09b413583ff07da10041dc838f03ee19844c392228cc319844328a2c8cc31aa4330486595ba2b9c5658aa310ca2ba2526c62f010609ac1ff83ed08020ee4b05960d04ce1fb43548ae715962a8c432c7ff0e521db4410893b126a268445c979d2c0d1fb611a826d23c11f7e35491e08c5f09ac1c7862f02461cc623582f08e0f488c15591f48c5f020c28745bb88b20bc2287c38f0e820d243ac826b07fa0cac62f82f108b25a2a10ad68b18bd020e2af8083098209ac2338bd4810715242ad823504d60ffc2008b85042a227404181f708ae176c5218de92f71020e13583b908020fb41fe855b0a920ffc5c28215113a143c526823504da0e3c04180ad15a2048c0438d6b0b765ee421784590bb6290c09f8b7321e516ee6f682ab1969143e53b8a7f14de29e43f68acf150224d42dd8864842b09ac20083ff0ab62e145268549046a09b41fe83ed07720e3c1b387df010611f405687e7042a2b4453d8a7714fe29bc53a8acf0eae13e439883250eda24ec38388c70c5e143a10ac08304d60ff41c78215010e048a3efc4bd0fbd2bae15591e08fbf09ac1ff83fd046a156c2a48a4d08022e141b381f708d62bac2ed85d70ef62d743ef4aeb95d6290c5ae88ca95d748cc37d924a949b156c11a826b07fe10045c291b281070e3c04181228b1b2bac52685910b1a2c4a575cbcd17a6163c58e47ed8ffe1fb45fe4ad1ab1e3d8c1528f1c949b293458a4acf94fe29bc53e87292e1d12165758ad1090a2b1a133cacf15d212145624235846a3bac133492f885e6074042847c868315f42bc80d684cf08d42a28235125e099c3ae855b3015099e13582350402099c218892f071e206423e8df9065624ac1fe838f0ab63512133c26b125e08d4100838f04ce1d041a08bbc9bf309ac1a0838f046a08044978741177b156c306832b177a11549a084a4977b11f41b382951779099e135840107fe08d42a8892f30620ff41f6838f0656099c1a487190e3e0114b41807d09ae16d2497c23504022f52133d335125d0916bdc875d0cbd08d613583ff07da10041c7832b0b6e31fc6fc81230a26155c2aa853f03ee115c23592ff01ae2ef411a824524ca3c541b782670c5636aa78ac89d2f72176c6134e8f850e0852702d7a5184d37e613583ff080216dc63f83fd0a7e144c2aa8e0509ae15f406b807d1bf1381613583ff080216ca6fcd311094901f6022807d2881351662f83489a4b0684ac54cd981fa035c27f856098bf0114988808c984f1d643af8a431a8a37e45ecc7970d392f461b78d24913f227c81a4bc79c0a09fc78a4b85978e61ea5b9c69d0f2e588c5a1cb4302b6055c7724b439ece054c84647978f2e26140938a2b0ffe28ca4c2caa90ffe2a823cbca450ffe292a34eca31154e049c524434f9e0e058c76c42a9a34a468c3719192850b05b4ac0944b01d509b6135840107fa1af2133c4d904cd09ae154828504da09acba5428593720e3c5a1828530fa2a9cc3e867f14a90a163cb838f050a0aa41b384750d3a11dc3f381f7130a164c39983cd0eda208449d8935134222e41d1834f050a0e3c154836708ea07dc52443a388420e8a1a7c66f2c0e0d3c4fc8127146d2616533838f068e1d2c574867915e11e5eb868acf071e0a14154836708ea0804b868ac90d3a)))) (q (q (ReplayFast.packedGroup 6 0x270c50d45518aa22b945b645519012200c5bd42f996da2c543418b5884c309ac33082d107fe1d4c135841f043a1984037838505a20ff41ff840104c10a0e042875508f9098650e8a1914662d6c5188a2b14360be413087ff0505107e03e838f25c90e8e3ad8e04870b01f4b78838487430e840a6815319dd0e86675815f1a450e162a8826b07fa0ffc200841f07460e3c20f826b07fa1004694820107fe0e14091867707420fb424285c10285107e1c7826b07fe0ff41008385024619dc1d08593090a107c2e0d4e5125d107e2ad807d0e9609ac1ff83ed0656050c2c28587083e1d74a7c4593871e080403e81230e964d342c986468b7716ec0a68153205916ee84d815f202d164e03e855b05a218845df45118fd229a2211cca5194e052c650441f85a22efa1d1d83113d10e86168826b07fe286451886830ab628921c2c6610a220e141d08593103209ac23487e70402154416883fd07da0ee420f86a70b7617041d1873117690e8e211872918ae0e8caad8c53117649544a1898f1801108e3cd842318ae19fc5e745c182a2055c81745bb860e0bf45e78bb517564954b8886c11791107e3548ba48747108c360955b128e557a1d0c26b0aa201f420083a307425bc45e643a184d60ee420085510fce0e141d183ed1856206462c8651124a0b441d08c54874709ac16883ed08020e8c61786610cfe2ee21d1c81907460b44135840118c601f4b78867f17bd0e8e1c2881904d611643f3807d0772108c3b783a3124a107c3e689431176556c2dd96f105a2156c5df45bb870a14440ab858b04d6080403e874b07fa0ffc1c7862125ca4b5ca29975b0c8d107e168826b08021b0c360841f0cde300c92a8c60883f09ac200838f15de0cac92a926517590e8e45c89d907450e861c3855b0ec21cb4394868318850e16195838f04d60ffc1fe82d108b20e84597867f070a2c1a1d0c41f06560e3c13583b908020fb41ff82d10aa21f9c22c88190b761c1c5bd8b7f074224942e08b1d070b49942ad838487431dbc21188b913b20e843e68b370d8249545bc47078eda1a9c3c988ad0e522d9220fc32b071e09ac1dc83ed07fe0b4422c85bb127624d44d088b9083e09d42e0876d0cfe0e843a98b348b8309ac3f3855105a20ffc2008b7b0cde2d9a20fc93513b20cac1c7826b08020fb41ff82d10fce116440c85bb083e2c745bf926508461dbc3e686c116f1107e49a88b906560e3c13583b907da0ffc1688459103216ec20f893513b20cac1c7826b07da0ffc16887e708b220642dd92650ab60e145bb8b7d08461b04aaf43858cfa0e122ddcb4d0cfe2c34932855b16951446168826b07fe0fb433085bb2f0e16ec3308511103209ac23483ff08021c1c45d89430f0e495430685c1163e2c744c78b088f0f16ec33082d104d60ffc3324753a4aa1992383c5bb0cc2144440c826b08d20ffc1dc860d083e170618391b2883f564c58f43a1883e0e822ddc7070b76144413584690402177c03e83ff087e0e3c08392e50c1a0c1c2e094530d4e481a383c5bb04d60b441f684010e0e19fc61747078b7620643f38707117227641d182d104d6100440c867f18c50e8e13584010772108c3b783a32ab61d4c3e681250b7234ac5c592550d822e6a383c7070b7609ac3f382d108022494337855b0d023132383c5bb04d6154416884010e0e19fc62a46518ede22e44ec83a32ab61d4c3288b948e0f16ec2a882d104d60fb438387318cfe30a2383c5bb0a2220643f3855105a209ac1dc876d0e0e315c35386fd126a22e44ec83a32ab61d4c3288b928e0f09ac3f383b9070e1ca44c4970e8b77198440c87e70aa20b4413583ed08020ee42dd8bcb179e2ed45e684230e52573c36086c3179249545d54661ade201f22ddc26b05a20fb420083b90b75194609285b91a5516ee40c87e70ab6180c32885bb024a049c6958b870cfa2e0a328cbb30cfa2eda2ddc5bb17ba19f45e245bbaab61dbc45f893d2aca2f6c33e8bc28a23206413587e704021544168807d07fa0ffc1f6840107725bc42ad860d0b76194424281250cc22e945d38ba10a222ea2330c6610d5319fc5fc45118a22571caad4661890a049435485110cc219fc5f646a997f61a0c5fb45118e661442330c935117219fcaad8bfc8ca32cbc33f8b068b83418c79e891b225916ee1c7826b07fa01f4972825107fe02b22abc4930c99149679791b3054645ba1a7c4310fc10b4603e855f04d60e3c97282d1069e048a242cd770e0e3bd476e814b1e150d3e12896f10eb20cac2dd8be285a31cc4135426d855646ca122c77b251508d677880819e9a055c76c407d8102155c0408c7f04d60ff41c7807d08ce1154091834f051a1554122407d810231fc284826d04d60ff41ff83ed08020ee41c7810728a20b4403e81230aa2155429f81d303ee11ac11a428581e616f42424235866608d41428ae11552292c56c850f8b7a049c21080f3090b069c441888111ea22ec292870307450a162c88add2db22af211aca2d143628cc5188a2b0d521ffc84b82851ee101f613583ff07fa020463f874d046a04742aa8c5f0ca201f427f92b90a410d3e0228e8e85a308d413682d1069e2bac8d9434f84d60ff40408555164d0b4613583ff07fa020463f9451046a3cba152d27510c5099e3ff8a78842b0544bcf408389663a6a040c081046a) (q (ReplayFast.packedGroup 6 0x5e0a4c7c6eb21a9262e37990e288a3057c0a9909b006e052417b84670b7611444c5829f096a183c4c789931416047c683499381b23e524c7c0a5109a49d427080532fb65acc05d498b88a212d4233898b131e1ee436f90fe931f438c36c90e49317262c06c86eb21c5262e173831a88a3119c15f87bb1a5a57ec15f974d12221a5cb788450839f0d741ac81ce93131ab426d4987a9ee4a3a4c2c5852d1d251e1c5839304b1250e2b7878928ad24f62588901806a53fa149c293120124ee3a38346926b03342b8850d27c2233c46a927110d24a5cac8492f896a523a48dc179057a5d6a48bc77323e1238e14f93ca918f1ae435b87850c5a5da245fc03b0f7627a435a829f28691c0e3818526917704746c048b991b2212c46792753041224e28684810b2e23ec47f889311a61a1c9e59366916723f445995430b3102b616080ac915b180427a41058c0a041244ecde72509220e2f0856f2c5d220694b88eb2e6d2196c29831c907b1424b9248318b920b543e486ce904356e4b09412bac2606842ba80cd0256216a40cc50309551f3615587cd22451fb69b696b68fd324cc47d47df8a025a3a3e6c7cd0dc244923e6c7cd0c5a0a8c882864322360a9c88c829f0d2627a488f944d20591f36153829f22324a2435e87b1224e1b9489247999cbe451c8ac954b207d17f62fe975c844312c4029822110ba57aa3cbc4b7281d1e1e68d81ca8edf00d49c195bc8edb0d64179475580da19642534753895e5cc23a8c62d27d11d0602995bd10b24a1a39cc063098249ea2d4c5a90b4616b498147338d265d32398c2b11fad1cb6b9b91208e5309fc8894721812e3a8a38eca190616288a1bec0db021e20f41be4707872e271a361c43126491b0621c95dc8d531cd41e983368d4f1ce44c98c468d3b16042ea43918e820e42337c13303ad040e08195da8cdb1de44de86b88cd70b240c287bb1bed19860c296808ca3138426f8eca8c9f11cc6bf45bb8b760056a68801505a11926a8d884c802b534400a464783a208122e0c68909ce238a00acd8f1b0a005403a8ca907fa1c84388869f1b0a005414e864f17c20cac6b78d8919e618dc19a8a908b770ff46c543298b7617046c283291952191c03a82d08c8f0ff42e9cc7b1b810ca61fe8d8b0e3a36145f087112b46010c80987c507fa1c84194864f1bb20cac2e991bf1a0235e46e983350c6e1e3c60f45d39b0a568c3758dd88b8327842dd45bd996e32ba2ddc01511ba363a194c3fd1b0a31cc14680452d2504b61c380852e264f8c9a680151aba33546808dd3025a00dca97884d065253946eb4329a4ea24cca368d3700a2027c98e412d82920ca40a6812d19d1164e0d689408aa315bc2f093b88a1f1e1496844f18c06174a1fec4f1002a0ff2278d4b9064911660b69496885f154c2a6882c88471f2c89c4387870e0ff220fc4c309ed0ffea5a95c3296d0ff6b968d8e870f1c8438881a90d3e32a414e8386874b12e460343a3922e3f5a1d0c53909e10e1e32493a6870b1794bb943758d3e0b42192cc7b1b1d0b460d48d8e85870a34c39428582fe4dea135c2d52bd5099e54b83bb1551098621280ef06e9097e02984e1014a5c54b1d940c824f18fca4140f380a657d2046c5ed0be244f203ecadf15c21fa4571406180fa09ac1c7806105864b92030c26b03ee01841c282d100fa0e3c972808d0ebe14fc2a4846b07fe0fb420080f317b210041fe83ed07fe119c23596f101e6049c5c2832b1e5e2e141dc825f21a204fc0a180d504da161cb47920684bf0aac12f984f15e1097e12f87ff14be1a0c55e425f954e2b343b683a50e66571c3cc412794fe099c53e40f3970a4792046c07d2de209ac23581f703a601841c282d107fe0fb420083b9024e2e1404691e501e62b845788ad91552292c3cb826081e70a1456f8a5f154229145698751070e1fa43cb832508421db40798ae313f2227412f88bc850b1ffc5538ad70d3a0984524408d8aa20232093c07d2de209ac23581f703a601841c282d107fe0fb420083b90aaa0e84093823d94621a0c50c4127824e2a845538aa9153e28fc4c285910b7a2d0c87b95752495049e0938a370d062922093c127084208f414296a8847b29743418ad680c301841c282d100fa09ac1ff83ed08020e3c2db8c7f047a0944091855503ee115c23592ff19b20e8c95385b287474bfc19583a328e10e8654e8abb157a29042878a2484c310841424061823a1304030408d970a289c50c8a3316b628c4510970f106219ba030c07d083e01841288247011901fe03f8b1b0d022d7a03fc67f0cfa2c42030c38f04d6107c03e8251048e0e841308459070a0b441ff83ed08020cac010807f00ba4d045a4875d00c219aa1d0c26b07fa0ffc33b428380762724246426184c209ac20f8661070a01f41fe83ff07da1004a288283085e10c41d08021027e12142db853f0b76176c5218f30874309449d84283871e0a0c13583ff07fa107ca28826100fa0944330838507da1004195847d00c22d2401095a91a7a15542db8b8507423d9c37a8f5687430e840af908d0dea41f21d0d1590dea4522030c4850b6e15540468be300c20e842114261871e09ac20f807d04a219841c283fd07fe0fb4200832b04c214fc2aa8283011a56a43368061027e22742ed8b010b2611546138be28b2711f421691b5143a) (ReplayFast.packedGroup 6 0x122c46988e92e6e2cd4a268d0f0a412cd6593804919721482593c8110d5a2c343654b1d89ee2c74024802d002e190c3c2862d164e12d436f8b350916234c4749737166e24547b54b37896a5cdca26891521212cd67a9907902da154448a9228965f38247188e95165b05b42a84b2789ee2c7402280490c8618b436f8e111d2e513471d4b1d89ee01fc02280490c8618b458e8b270dbe3aa2593c4b50dea1b7c84592251eca4944a2d87b102d6485258ec69f09ee06a455dc8110d5a1b2c3ae852180321ab455d84db0eea5a3a27bc4f700fe59bc8ea44f789ee59bc82a44f780fe006432186ad0e8613dc29084fd09b5167eac6936689ef13dc40880450492012400b87850c5a2c74286936711aa4a5c5938375187e31142cf87f70eb201243168a012d1e1e74a268f5e964f143425989151c163a740b69720963b012401680170c8637046e18f4b02da245490c8a012d1e1e7458e4a01802e280258ec56f1e961e1490f8b138bc64ee2586c75d1613006435684db0ee62c062bf968e95471f7c25245a78b025a3a2cfcbbb0cfe310203fcaa30b3e09242d38bbf09de1d7402486ad0d3e2c049fe807f035232bc6808c1d02a52c0600c85a509b525be4ef94688b4f167c55187a30f5e18ec3ac89ed06ae0e74b4789df0a5a158a2cfc7a30f5e006c2cf85a712de1d644f6854306ae2bae283968e92df0924551860b0b561eec024801b0c8601fc3078aeb1a2225bc2578a590cfe2b0a577c59f0b56518a575c5ab0b3e1eeca314ae58eb2158256cd1c9054e46ea551c62d0e861acc35686430032011455180170c76136c3ef879126692b5e4ef941a9597293c1808a6a954712b456585ba9023190c35686b30e8618b4551881115a712b4554c045159e321455485ba959f011400a8acb95523202408caa3095a1dc43ad8251049201240168019002e18ec32186ad0d661d0c316968f1596204426d8585159e4c94361933512da10f421d82eb0f8210340a482490d660c5c25680450c862b4c56a8e7315ae417c7ec90cd24de47da56bc28119a12b5602486431eaa1bdc79c4ad3808a012401680190d5a1acc316945b15a2122c46788d524ea4a5ca16850d1c023ae476f96131d9d2b460248f670dee3cf2567c7850f621ebc4098815031e22ac9318b4123862b3c9078f450aa213d48df4acf9156516c7944acd863e1c748d648118ee21d6c024801b102226f4aa387e527ae1ec43d797e51522063c455866495971d6c5664aa395a2204c02280490c861ab4359862d0d3e13bc56581a9195e3704644801509662a8a565cacf0ee21d6c124863b15952b4656787710eb6092431d87e106c22b2e565968e959f006400b86ad09b6173c2524811902227b41ac8e64959b091426d4acb8ee22aecc0b89bd0fca2a445df4abb8032005c2528501251d2aa603782f706ae0d8c197829b15520a0455d8a0f0f621bdc6614abb995a327c39186e10dee32fc6618d130a4232cc2868ba49553362c551d433141e33cc4f4944d1b2d1f7e3af87750fbd2a7e4c3849495230d9c3ea865a95030b9496e4a7da4ee26da53dc0310a1a12ccac44a79a2a205cc7af46c187321b02317c6ef0c5e3cf253bc43f0616334253acce7148a3b440b78f0a948b29d46768a451e8d29d66738f0480bf027c02f97448bb3160c2ec48b5acba22d237ec81d0e0d0cde37e883f066d16b62d6845291bf08fcb4c431387260c4c23b4757a8e212aa1aac75706aa237c2944a73a042054c77a496f92de054c783814b1de109c63ae827106e529764e08de4949b1b2c13886ce9497190c35b4a499ace551a523c4b91de129160b181691dad28fe01c82ad0149287607b8d2a94171ebc15d87010d7234a432094310a26543a4fcc3c7164127960238492934701149b0498f8ebe5e5a3a9c6932b7e4cd4c2e46c184d21b02228c5193005054e228815313f21d4c15a86ef02be426c0a4898f0f76391cc018519134639124c7ce470dd6393245dc61513c91d4e4fc81530ea622ec867898f0dda43b24c7c9f90ea6054c0a4815f21361bbc0b591bf0c1e34ec69b89d9131e282626086552d55263e3dd860f0b66135469d8d3713b21304b55865727aa1ad245dc16b13f21d4c8df86ef02be054cbb2909a8ea71d4c0af815321361bbc0b581491175262e5708adf10022aba45dd7651176084a3a9c98f13161d4c0a98a09218d262e4c78a090dde054c9a6898a931f28240a9898e941305240b5815302be426c3778a09269a42fa504d0bd134712bc4d149f988a2057c0a9909b02da27e44f08e4893f311440af815321364b7c71f46f39072045cabf445188a2054c37990c093b336ac6e885130f4d1bceb3886f293931d7c3ae84a2932751e46db46f382be054c84d816d08a25c1c87446ef82da054c861445182a611440b690c288a3057c0a9909b006e05ac0a484510dde435c25886f3238a1bd44c991c909ba17f48e146f3ae761bcc86549938dd61b7c37a91c521b6472468987af053e2822377c60f0a3216dc37586f530ca4712228c15f02a6426c01b814908a212d49ac85190aee15e42bd9567300631ec3dd85190dde1bac87c910109ba179c3b446ef93261bbc1588d4b2c0242e24c9c7bb218d114625a845102be054c84d81491326268c4e1c6f92199268e3dd860f0b66135445f49a191ce0a7c64b499388a2))) (q (ReplayFast.packedGroup 6 0x1f64a81413d832a27f2070c33101aa5a3a040c1ab280501fe31687430d661ab4321807f01c212b409e8b2d01021e743d888110492012400d87850f320c7c13885df0c3614840c8871d1e723b5479e978d1e0509c641582712ff2154c2a38aea8f33020400c86ad103e09c426d46ef8a1a4f221bac6df1ed509c631687430d661ab4321807f01c212b409e8b2d01021e743d88251009200b400c8017003615b43ef84f506ea12ac3ae968f0f3229140c792c504e2122c46a92971e5e231ca16850d1db6178476f42719e963d3c7a68f450bc22cf4595413d81021e743d8807f04a209240248019002e190c35686b3148e1bbc26d8985254a031468d813d04e214840c88abb103e11d427a835d06be0d5c1ba8799039509c609e9525035a06cc2c48983031e1c8c55d881d08e209c433249858dde020403f82490092005c31d86b30f624a94b5a9521063e55dc2908191103a1992377c6ef148e02043d880e1095a01fc1248049005a190c3598acd0a4206444c28a19063e19fc40e8a30930b14840518851108e2a8c4c28fd920be517c8944acd8dde291c04087b101c212b403f82490092190c3599521154626148d74aa3a0d63f8c8d68281292d1bbe52386ef01021ec403f80450492190c3598785190a38c464391372b02214c94b8b091d2a1e5472a95211d021be49698e90948f1bbc07084ad27e618b407084ad28b618b407084ad0e861acc356864300fe2b3c37780810f62012400d814902e222ac67d879928c51bbe040879d0f620384256807f0092006c321862d0dde342c68490752d1e2914a2d46ef80fe190c37791cc930b0a041538a4e8ddf0384256862d28b618b407084ad0e861acc356864300fe2b3c040879d0f62012400d816b1b722914b47459d8ade2c4a2cac56f0bc659b2040c595010259ba2cac07f009200b4321878506ea1bbc2ca921f244e16747aa459586ea190c024807f005a1e1437a92191e96485c2f185948f331dd44c246ef86ea0384256807f009200b43c286ef0f321bd47ac8f571db615bc2f1850d2cd920be26e882e8f333db47af8ee5163a3d9a377c0e1095a18b4016807f0916236442b88cf24ea0dd43598643008a09243568a470f322b3491c945b15461bba566d581155342142f1907e8f3312b424588d311d21e64a2686f52e6e424a3ccc8d910ae12b427b96310df22fac36f81290dea236442b9269029249448dd8799239225f423397d9200913de84685e7210d0dd61ba801709ed291e07084ad0c5a0dd4a2d8a4702da415407084ad0c5a00b424588d311d21b7c37a973720ba2c9c8494a4781c212b4316945b005a01fc24588d311d2233c93a86b3008a0dd412486ad148e2a8c36f84ed0dea13749288b2724952a8e83e8e9b02d6057c0a991bf22924a14be7846724665ce47fa4a4780fe172c91c86ef8dee47f22e5c6f90dea46ea040c0e1095a01fc0228249005a006432186ad0d661d0c31685df0b962b4c551875d1552187c26d87730ada1f04b4785852daa020424588d911a6215c4748a47159a1bbc568815b20fa421cb198e3495a3407c712963320452b3604080e1095a00b4554807f009209243a186ad0b96187c00c87730f825b5426d856d0bbe1e14568966d0a1a3b9437a8eda948f0384256807f005a1ab4359957d118e2b42040c0490c5a1d0c35986ad0c8601fc07085cb15a62a8c55480190ee6136c3ae968f0b0a15b42ef84ad005a1e140408a47277241d49dc85952c5613749104a4780fe2aa400c87430b961dcc3e0861f04925b5456a40819306020452349838dde260a554c4bd01c1260e4c190749547038400b8a758a8212aa2e5c0e1095a005c32186ad0d661d0c3168aa909ef2c34bb640e18032005c35684f701c2136c2e584a4948b0524455858528c5148653a8a4502ca05a40b08edc81c301140708521159a12cc63b8aa2959b190c67e8aa28a43038402486430a422b346568aa2959b011402484b318e22a8a290c0e1008a14842598c811545148627b85df00fe00b400c86430d5a1e1455184db1b8a15b459a40e181c213dc2ef807f009200b432187850a422b342798f4b1eae3d64286856f2cd92cb60248acf19592b360248c9f15452aee5a08acc8a4313dc2ef807f005a190c3c285211546371c67e8b371b89165690b9073166e4862290c6430d5a1acc3a1862d159e2a8a070c4f7008a0924024802d0c861acc3a1862d1576038429084b50b2916769158b2d20f5165652c86f50df219fc561881b0dfa0c7c8dd45218bbe1e1459784af09162354469929711d25cdc71b816d0b39038655d84f70bbe0114024802d0c861e140708e0f1c0238242b7850d095e59b2070cabb09ee177c12880490c861e1425a85211e9e3b642b7973711ce23f42ca859901c22a2a290c4b515760124016862d0916234c47486df2f9614847b54abb89ee177c03f8045009200b4321862d15763d847a68e0d09ba12bc64e4abb89ee177c03f8045005a190c3168abb1d4a3a4c26e84af2be12aee27b85df00fe190c25a8abb20ea488426e962b02d6483c3d886f5244d2aee25a869f035213dc2ef807f005a18b424588d311d2587c55d8c0896931434ad293669547006400b86ad1546136a59bc56f166b05b49dc4b1d8a1a15bc2f0966c89ef13dc34f81a915762c72290c4b50d3e06a4593802d0c5a) (q (ReplayFast.packedGroup 6 0xb2c689500596ae59227fcc171306643c260ec98518393f2622685f103d93d462f18f5e9e5300bc5d44f15895a0412782c9372a053bae0bf944e9dbf0a8c8b64ed79ace3ae2768d1d723aa472c88e94e120a93b3e2c486290a0a00aa6f4cde9275e4f7275cd1430b121c3c3264eb38b9a01c499695569d47450c26d4e9392a20c2c4ad4e8f90265552742c1911432237c50f4e65ad8a1b3272fc6b517731dcc5dc87c09c333ee47bc94d51c312b4e9f088d5252e21a446792710a1a00fca708ad31fee51947cb4e55813e52fc26d4e4da8924e8a576c67f15d938ee8df8c1f2f2a44aa717c63f0d660d2c7114e2594c219c45324e2394ce294c1e38a549c2318a4707c02b0a0a035a700ce011ce9383631a8df89c1346c4702c2a122d93806140827f22f52f1e1408bc6939f61744e78b009bf300d4a7d848a9bef14342434ded8dea49626f4c693058a292a6f3c15b1c7d37963498d132d4661726ecc69713bd374637c91ac9b8f1be47424dc58a2a124a6cbc1651b2d370e0b3815f211536e60708d6a9b33471c0b891e29b2f057c8384d8b82a658aa4b7c96f0e49362616298229b031a4c3654d7f8dbe3d926bcd40f0a9a4f726bbd3c10fae1a724dac6932b7e26d26b7c6052b2935660ba83ab0285355600d961c98e71a5c6394d4ba97a12426a2d34d1e5534f61f28ec69a571b7c37c8f42910b38440428eca834f0b7444281a69a130a7c1568d08997332e480a4d238c365442687c61b2b55342e30d820c923f183448f4d098d26344cba691c898eb4d3463a94991c4533f608e93ec99f703340aa80e899e7006ca314cef857e5662676c2ad1f9133ae30a8d13041a060c1654bf98d262fe21f7c3ef2e6d33a60b8983299cf5cdc2f088e50ed249d417e80bc99b300d41ec904e99ab006ca714cc382e64eb265fc17326f532e6827904d28ca412a65ac69913bd1bce30786f299671a644ec4cad8dbe46e2654c63507c9329e828952b20b5329630d80c72ada045cb354ca182fe30b264fcbe12e6d32760219749190f062c0574c85a112568c71a4c81926a57bc2398467239131fead7973698f705cca144c779926467a639c58109b531c621e950298db1b244124c638b065ff2630c2752621317e01a83e498b30dc41b581c71f8d315e34993e898ab1ebc5eb8700983f307c8dd84492359314e04d9552989b17cc2f4925697cf1ed45f34c478f760b246da802d308531162f985e92349310e0c8943686870e2c1a14c41857a05e433b4c3f82f24dea617c509282130aeae08f849853042cc154c278ee6307260fc4452c293076adf928b09b50fae15083350f1a0faa04cc0992a15302625793e4980b0afc35e4bc997924b72601c2bf0f4a555a4a2ca33128a287a600c83322b12ff6a9e946297f30b2c35b4bf7ad323aca5f6cee7261d121eac6848697d714342cb4be3aa3a5cda5f0c93311c92f7e284888297bb0f4c0024bdb8f020ed25ecc56f0bc216625eac5052d1d2f4e15e9602979f05540954bcd80660f625e5c5e1306d163e2c78488979313549544bc3853e2f0a5e2c27f12792f0e68991ba977b5cdc8974bbbaa2a5cda5dcc70f0b112ede3ce93ea976b15ac5cc8568976705dc2da4bad926e20aa1a4c74d071a0d2251cc867282d1d463d79641053e31b451c84d50ea12eae9c692b897530684272815b28cd2e963e695ec9737027c2c392f896331404281928f16312e663a49314898b611cb569759098a5d9c29f808e972b15c448240eb8b7206749f840e781d6000c07343df87be0f6c53f4b93878e0f145194345871a091c1a24b8ba64a5fac3f0495f806e054c054442992be0534214495f92be426a5c3c4bb2c4d2e1625b84a51b42128a5c1c4bd2c4d1aa61e986a896ff02741774ae588d620b256ac7d50d9d0e260b38ad486fb1d7c57241e38712078c1be4b7d84d21b325bdc35d260d2de61af836b08ed20fec068f1a8f2706a46bc46a98e6a1aa441f879296ef4ccc8df4b7582f230b25b9c7470e492db63ac8e2e96cf1dc439d93d296cb26b479a4b63807652925afc7590eb620925acd1b105ae3f325abc35d2c951d861c487608a5715e42954b2f807a2cba4cec4d513392cb61b28b2c827b053409e48bb830622ea5a9c2bf2dc109163ad8244969f018c2524b4d87ae30125a5c7f92a9d260601d848a81eb03d44c049e58bf2615237ec73b0df9131626289e48c4b12f431241d5896a075259ed7f92fe92cde2f296a4966b533ca6e452b8e3614aa597c2ad1ff12cb61ae98048243131c09049e782c6279a2b9c4e30ae52cae01992f0964f13546ac4b1d82d2366220dc2a1083526d663989b4914b068484d43ed88560e2c1f68476910b22144524983885a605211ac98304692c4e0d48dc0961b0d6c95846a986ee1aa2584c3570e22271a575c771132d023604692170be644fa56ac19d28cd2b4eb4b946f03ba4e8a4b5c02f12d52b4634096ec959f1d341a54acd8776472255dc5410bb927d63ae836b06de1d6c4fa4aa3801e089a523c8e72c2d29161408740926b055401f8934827b003c005927124ea04f24e7c09d130b1604c3343d984fe12cc1ec424b92565dba11cc239049600aa40ec35d139d20467798edb02ae3d5a3efcb5307760f4c5a745b1964216c459247d982d64b9a3ccc5192c411ab6070946a84e3018c26094728357) (ReplayFast.packedGroup 6 0x1bd443086f91eaa573479c82d5057e2b541254121a9ca0fbc27080630522048426084a5042a23ac907922123120ab40b2819d0bd200e43b494670ce61a04a044227804e18a210acf4d1e3a3d1c7b0934b0bd214e4290899b18863b72090c3ef0d3e06a403182910bde089c26084a51392148c396816729da462c9a581210a7206440e4821521651cb63968f18844f0fbc270822702ce00e4051950d109a12b4a8d88eb239d089e1f785ef0d3e06a4031829109821294291872d1e8a3d3c0b4819d2a365a9c443889511ca23ec005800103da5c743ca83d707a61a04113472d898227249a581210a7214840c881c9042a2c0c0ce8ef687df539414884e10d3e06a41f789f10e5a443c02084af0df2302489688d30dea23a48ac84ed08d21ec42ef84c116791cb64f882910e5a3bfc25793f320551cb64f88291008212bc60488d311d21cb21f7c2910d3e06a43498ecf1a9e443c77f9111221217840b887e9221612bc1f7957c8fd315bc9a588e10a12426c3f485969d9f0a444f8911900823c347678f0a9e1b01045ba8ecfa26e28fa5bac0411e1a22be25788af181127c6148911b11d7018c26084a5269614fc9d448e19caa4bca439c16116751c46c3683e48bf706749af45a380862dd2148d5b30521106e34984db1dae1ad43ce83eb9d9e16242808b5c85231a4c9f185a329ca28241488d7507d6106c3dd88e10e22193435a441ba37e404c8e385fb10e600ec83582a70152213420d8fbb232624cc85745fba2f63f6c79d91ff20c2430c86743eb85ee16ec4f8429180c61304252852d0a66272450494e50b460a4447583eb0bf6242481191a5232246648c991f1208d469624691a4a3e315bc2f1985e891b00ecb67885111a612328d2d1bb23fa47fc83085e30c6a15bc0b68beba6ce4ca45f550239e761bdc7af43eb85ee16ec1f548eb8b464f8c8e543eb857e46940f3429180c61304252852d0a662824a7285a327c646fc14888eb0bf624241f59023232246648bd9193054e3532811d4e5055a370420dc635147e215444d841b204537068dd91fd1a9a47fa1f5d4e51e363cec7ab8f5f1eb20fac76d45fb8d3e374c2de879318ca18d42fd48eb9b8247cc48486f7243d0a468df80630982129429685331392282408e94e50d260bdc9c085bb26c24e44148890911d624ac016981308b632940d79503053e4c6410184370bbe05240a3856d237a47c4054885111a612348c891991a9a464a246c635091a47542869054a3e33c6c7ab8f5f1db618d43c6859f8a1a167a8decf4b242e487c8de9072a38f487c37b91f2a34b329449549f18982018c252852d141214cc48489c90c1e1a4c9c089f1052224acc09845b260a4c628a3c0411a3f18d42578d1f105d23860c1860f098228244e489d88b47238434f81a900c61a4cadf811d0c1e13045048091094a27c49ff8dab0a6614b494794011212168ca134c99a34a32627bcc56f30bd3c9625793f31efa50e47bc48e191c21a7c0d480631e4a018c34982bf03ce56fc8a34f818dea3f12475d5bf00c623aa470c8e11f01470637c8fd89f031a7c0d480631f023c9286fc6f923e93e0634f81a900c61a4cadf88eb823a130404884a5031e0a44299892b3026116c367843d040523864758f812382471c86f8fdd11c23ef286fd1f1095e437a8f8cd331f6e0a9c7da51c780c6130425285331392047401d869f03521a4c9c09391052224acc09845b194a06bc367829f2632080c21b85df0292051c054856d10a2214c4699297238e2fac6048fbca38f30247bc50df91863de486f8f7ea3831a7c0d4806309c2130450484a50a6614b448485cb00c6130425285331392047434f81a9270224ac22d8ca5035e082c14f85df095e205a8d2c2ad04253e06475869f0352018c9f194e50982282425289c90a4614cc2968909234a3fac7dc8fe31fda3e047f982ad0bc215bc8dec78d253546968c285cb09c2047434f81a90d264e049c88291125645acc09845b035e0294367820b109a1f2421b85df11b6051c2b685c3239d23ae34f81a900c623ac792c4c114121294299852d176f172c484c9c90eaa186c4f58bb7167923ae34f81a900c61a4cadf91a5237a1a4cadf869f0352018ca729361023a130400d8091094a0a442918533302624ac367845b0f921f5421b843d2632080c79885df031e13740a3856d0b86241c48488d111d612bcb4a882f1e4946f69f18f2aa34b0afc0f39147994a24ac26094f0a26f21444698c08a2030b2c35e49cb866a05ac4e550ff831e22ac4a550f781c2111a652c2e508b60c6a41cc0c72ada20e465293d1280d43ce2f1856f19952d8e62b8d130c5a0a7c5b150e3a1ba48644eb907288a31eec22850df82e2226286dc6931aa6136a6bdcd7b1a5943560d093a293370d2c3a6863f133528e619a87d9165e28e44284b4782a62d1c7bf444782ee111a44cc63516c521ce7628f1b1de63d6476d863502aa033420d889910e52a8e2be985c93972a8c07448c5af8a41f2060d2750181111e2be939887d705bc223878d139623141f550d19e0a051a6cac5eb1b29432e01c8037208d430e1569444a17b057477950b986961d343da85b4a12f2164b09508da61a426c0aa9034914b0674452506b82a6056480f503f806e5f7a811c6f72109405e3168c56a02b4d348e5475398ae18ec3208752a027)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2a8c349812129ca5614042899b042a01042578c0911b2234c42b88e9174a2ef4896421596ea3c2a053c2151aea029c04d928f0086018c26096ab094a03f413792a6814f53940538fcd014e085411582911aea3cb4860983d23ad0a4610a80a72029085614880432b46018c26082148523029c8ea94e5061a08ac05385a31e363eec8c9803b052254ba2d1c30d014e18d42d18ec5289a3e0a2d1c22b014e168c0b381631db5168e1868635008208ac05385a32a5e5134a2d884d095a546c83f45a3861a18d411580a71eb215bc2f28beb1db50c3611580a70d2623ac04d95a3196e225426d91f3230e3fa490b856d04fa0c3486e819502a2168c8df8d4720e6487c9cd92fd1f91168e4f88151032a13942f28bdd2ba50c36ad191f30d26168ca3291bf243205a41508445033a13942f281ed111e221c45488db10620c32475c22b014e23ac7a58fe9230e485c01c952f052227c6a729218852334f44264121813e018c98e812109b508ae05382912239029e14880a704562e4465495a30df253942578fb513e23f7a654d5a30df23e925eec889110e21dc93a95b497232f745c88d75014e026c66680431b6a08ac34984db0ada568c37c84af09c246b465490d322fe06540a79695119e49d493895b4995312bcb8e88e711ca2344b4a90a9029e24ca5eec291172235d4053809b199a010c11595a3213636d437c84af220e44bc8d69695119e24cc0aa902e97232e4411580a72b462f74a7286f9095e32a425789312e2e5dac8544d45898212925eec22b1722029cad194650df22f7269ec4c12a352f762578bdd195348144f8917c97bb12bc4f3971711ce2344b4a9042972308ac34980a70136136c1488bdd29ca12bc24195a303923b5c37c9107225e18d445284c117212f7611580a72b460a44a3286f917b9310e26096aa97bb12bc89691072f4244ba115c0a72b4608ac5ee934d23812f76ad1869f035222548e0422b814e08ac37c934d2b4646ba115c0a70d3e06a444a809b0086018c11582c90b46539434984db1dae1aec3b983ea84570a44053822b0d3e06a444a86930136136c2b695a300c632a484f94e517ba310c69e90e11262488269ec8ed112223940ce85e9126607b486b8445219932a614880a704561a7c0d488950d26026c26d856d2b46018ca328ca917bb12b4252852317c206746228907121a23f444b88910df217a48bc91ad23ea05a43ca81ed0ce61a041eb8bdc9953029cad182910d3e06a444a822b28ca310c47288db0d26026c26d856d00c61304252852317c23116270819d0bd21712621d71721bd2f8637c91f6912b1a4c04d84db008604845818894845753941154b038976272454f422b8456568c44a899b8df244a244ac6930136136c021806309761fa6252872d8eaa14cc708422b8d26026c26d869f0352446c090d2f309762724a5f40a7852204846ba80a704561cb43f4899b0e6612bc44a8f911f19266e6ba899b0fd128e626e85e92e3a4f3425694ea933712bc44a8f8d13363e4a44ac4af029a516c5b186351f011fa601d8fa12136302446c88572d9e4bac7d287331f4d1cb611580a70522539475e84af0c6a010469e8eba84575394053812104561ccc47591c084571cb405381211aea0a4451c87e91f723e547f68fe3112a00e426e85e92cb60ab442a800f0ed2226c3398681045528e67d48fa121363e9c9a592f300720564284862d14723dda053d4e5014d08563aa9280814f085405381211aea2c0c34984af117e12bc2708ad517c206540a686a516c63114b0b4be189c242ac8598165033a1a94b8e4b03842a029c0908d750522426c34984af117e2b54888910902b2591cabe4ad5895e00ec27086351932344c3d797a6842b539410a49c38c1a2cf210ac291024235d405381c91e0212bc10a873313863c7c0ce84c11481270e25780410c6a1be41f28f3e842b12bc10a8f1f1dd23c5cb8e814f17c1085625780410c6a0f9479840a7a9ca0a440908d7503921cb410a84e100c61a4c3f48ad5095a129429180a70e66270c8c590ad0bd2345c82249c389c200e44e18195029a2534a3380a309b60024426856d29ad029e09082150e5a0a446ba81c90fd22b5425696ab0caa2c0c44a90ad029a45ac0534b03939235d434f81a9109a214c44686f516060534499922b0f5e061c8514b039aea1a7c0d490d721c2439c0ce85e90f5e18346d2843f16792b562708d7518861be456a873323ee4334af38b02988713848c590ad033a2c0eb8e814d0d492b566ba8895109e239cb8e90e1098206545204895807228fcb9f80a28fd34d34090472d9a8a048210ad4e5042a04846ba829121364d348a088a50aea26ec819421582420a449a68f068243539410a8121052222543f4803b15aa3ef43968ffe95ab00ecad38851109e234c47384af1812607a3f4c2910242085444a8ebd0fd23b1a4f8c041195122567d08fad1f5e0fbe02088ae842b04844758fca824353941f78121042a225427084af13e2466c0ce971d301e1a924f8c4af007618d41f2945b02be421a4cdc1652f69225678e8f610fd30104396c635049712bc1f2421582420fbc5b584c1095e5c5c47388e511a2546cb4a8f1e82430fbc09088eb29ca473403184c1094a148c299821502ce53b48e7421580c6129429189c90eaa138434f81a90d263d3c0ce8385121a) (ReplayFast.packedGroup 6 0x3e3a0d3c27f096a029c01c805d0d26069c02995bd281a210c14f9275151a0b5436686592ef509de103959b062d069e13f80a708221a7c0d481a704ee1cb421484652b0228fc7bf84b90365119634995bf0d3e06a442888471926014414a85ed0d3e06a480584b9094a129c32a84648e5b09dc13f84290d2656fc01c869f03521cb468680a5053e4a2472a87928e5b1a4cadf827f096a1a7c0d4885110a6213c423929711ce324c276800b09961cb414f955725121e1472a8d490f270a547cc472d80721a4c936862d25121ad415f878527724a6c0b88f7e88533fb425a86050a5e56547ca842903261a3c199c6f51fe509de34995bf0d3e06a413b85ef066509de34995bf0d3e06a413b83339f520a547d7427784fe12d401c86932a5e059ca8688510996211c9dc8c930f0a002caab86b5053e526a0d3c27f096a029c2088039276618d4a0a93f311ae516c480800b113605240b38171053e08b437a83331f463dfc69687b11fa903be270803901de0a8c3b440ef80721384029952d2c2e239c47288e9109e49d44238d0d017602f4ade80ef084a09dc0d345a38ffa2b7a246d62708cb14b429989088823017420896b52f1d10a60ad857118f1104613f84b5014e0174b5a8297069212d437c91af27e64142053c0a71e5d09ae72a858727b5029e09080a700ba12d413f96b5052e0d24090826b006622bc0538389ad6a1be479c426b814e017409096b5052e09aa1a4c4b914b109aeb5a86f504d617bc78097a30df23cfa135c27f0df23cfc8dd860314bd029e0908349014e00cc1ec8ebe814f3b0c0538f4f00a612d494886f510863d5493a826b07cd0d2609086932b7e1a7c0d48349096a0e2414a8ec6871309fc01986932b7e1a7c0d484e100a656f437a884324ea02f416a8389052a3db21c4c3e71e610d2609084b502425cdc4748847006609fc186d5bd1d7d0a56b2f84b9002e007c54f429189c249d446d88312b9905760ae893283671a4cadf82bf18064a24a5e86390c7e1454500855682430174701411980a60e22053c0530123324c25a8bba80bb029c10a81b3014e027404881211546333414a830d0076017485791932cb60334823405d814e02740908ccd0366475c14a809105220c34053812103665b3c426927110aa226c151809d251e15e46668aa303a633dc02e94390dee4a0c256800f094a1d54b4497c11a6e43c4a11853302310a4605381b305210c3614a8121014e02749a68ccd154602440d9808521ba48648f99187029a065c01c82a304fa02a442a884d113649c437b948b243e003c9c28c5682430a54048830d024206cc053805d091a4644823883f2b4e12b442984a5252e14bc9809192861b048414a81b3014e02148bd91fd0c6a5134830429583663cb2090c0910366029c04e869f052a04841a48793232242bc8c38571061a4d2c8c9850917e6411a1a4c29506920a8c01c80910242074c0d98485015221344299271252e1044a7286f7085110462088d828853029c67b81b300ba02743498dd7243248fc97984db170e4d2c31c8b990a7a14e43b9877b10451046382850926964374a6690728693048404881b3014e021404e8d8523fa433c8f9934b061a14248ff94ad019a4182090c1b30d2604848e542958122074c0538cf703660174042809d0d2632bc7ab8f4b26964bcc25d88e109b62e1c186853f0a7a145429c94bd0eaa280c7798f590ee61e043bd829506920e4c0a885e5031210444138e3b16a102460d98429223a029c04e8ccd154606cc04291ef0122064c2de8c651a6e375c4eb8d00885306cc0538085085244348bd8f1b2b0a50fc8f790af23263b7c0c989d7208d10a60d980a7052210a42468f2c8853029c0d9829119ee017404e869308520a8c2328d5d227a011c25d88e109b62e1c186872c88cb5614a1f91ef147a064c8714429947a3d2a148c085236106ce0d980a70df20a42048c09d251e15ec67b943d02360242148c08522cd06ce05381b3042b010ca7341b3814e021404e8215036600e423285a3052210a208cc51b0d264c8c30681cb023110a601c8635095e074ca2d83e50852053466690d288cb53942d181b300720a44232411980ba032417594a102321d942b547878f0e0312232c5a30366029c67b82150d3e06a402e80850d261304b5584a50eaa14cc443909b225e12bcb4a88d911a6215c47492eb105e46b48dd87b126460dcc0e584650ece31b4064488780ba130425285330a5a282434f81a9010a2eda2d1c0a70df2021451e91ae836753942d181b3014e085425796950df2234c47488cf11b601740428eed14723cfa2d1d4e50366029c10a85a3110e4d347a785e909ba3bc402e84c1094a148c68b8ed8910f3d847a68ef509ba17a45c385231a2e3b722d1c6f90b160174042809d0d263ce49a584db170e13f42c487730ef6172c29e986a836753940d9430d808e2c0a0d9c215014e021418685a303661be478141b399ee1a7c0d4808523de50f406381b302361be434f81a91e7e3cf4257969511a623a441791bb13d633aa2d1d1ef03261be40428eed0c6a4e4c76a409189822824307809113be0e6c2b5430d8df2021451e8f38852344dcb674215a9ca0a4410a80a71546010460488d911a6215c47486f9095e0214bc8952f095e0214b3a4291814e0214349812104571be48d74215814e)) (q (ReplayFast.packedGroup 6 0xb2c4cf41e38d264a3ca00863f266904863998693199a15dc0d181d9004a18fc31c955905b9029e05381210026029c02e8211045a0a5c0f18291095e09dc3dd8e730d3e06a425689c90d261ad431f8639266a4a3c340895084ef35d413b4291813a084425689c900261a7c0d486932d124ffcc2e857b03c616e46ba82910d6a12b4b13806913921a7c0d48b99300614cc3c34291813a084425689c900261a7c0d486932d124ffc11682cb0d71078e02e822d042212b44e487550026029c34f81a90d2612bc14881e3199a15dc00f8019067239cc25384a5092a124c3dd865517321f5c3c183a905da540a148c9c9013a6174b448ccd0af615e499a8e95297a147c248422d8422004c6ba80a700ba1cccb5a822d04ef60fc01c80a5109a386c15a89331c7d08b6399869f03520174257830d1cf108460098d75014e1a7c0d4805d045a09dc148821103c633342bb895d1ce60ce4bb18c590f76333401285770d26068c4f4848f0c7e18e42da896f07f25d5219ccd330596254a108cd7504220ce43dd84dd00721a7c0d486932b7e27a435a829f014a1da442685df0bce39cc31f863918ea4cd449981490b650ce601c8d750d3e06a43498d33014a213419c95bf069352642e542918d3e06a43498349052233342bb8025003e2f9c2fc852f1f0a1754aec87d712dd0d2645f84dd1a66205c2ef87510b950a46a1c8e8684ef08b401c80131aea029c34f81a900ba1ccc13b830d307e0a4426e86932b7e1ccc6ba869f035202943b4884d0bce0ce41a48c75056a24ca1a4d4991c9d0ce670f8e452c723a2a186c6932b7e33342bb81a303b20094aac8e730c7e18e416ec96f0f465d52148c6932b7e1a7c0d48e950dea526475842778e6600e456a8c091c2e387446c885725d508b60098d75014e017404e8cf730ba5ad4666857b0af2078c11684dd0d3e06a437c8e81297a315c8dd8e2d0bce362a116c01300ba5ad40538d7504221a4c116863528b6056445f91ac845b1a4c15188350c5a22fc5fc42118df239020f1c6f91d0d029e25a822d0422078c00980a70d2656fc26e8d7500661a7c0d4827f04ee5264148882f11d2211c18642919d9a613477e42779d866134778422d802633dc34f81a930ba15ec2bc820f014e0e24108c0a70422078c053801300ba5ad45e393b311a623a441786350df22f0c49e41e3896a078c05380130d3e06a413f8ebf09c2014c01995bd108649d405e82d503b23cc2108c27f0c6a1dbc75f41e3814e004c04e8ccd1e61029e00980a7096a078c14f8d130b95078e13f81e3202e172a107d4bd0f31029eb5a84b51aea029c399827f0422014c107940c842309fc67681e30dea18b462b87991fe5083e37a8d0883c75024a0641d9999a009434995bf2a061b343eb865517ce25ba0d1cccd004e009434995bf0d6a1ed43d18d2712dd043e02980bb03262792053c73309622b5431a8b4728b5004e02e80131cc2004c8b78013014e3c4a06dc4e100a600bc2588ce6814f004c06d80a7021e137425a81a2821f1be40d2869f035235c408741a58df245fa0d1cbcb0df2410a087c29522f1029e06d802f00261a7c0d496b5014e13742f084b52e6e1da447388e511d20a7c4279275108e3174c1086932b7e3ee47c68e552511029e00980db021e029c34995bf0d3e06a414a86f5231d029e1f382d50fa65ad434995bf0d3e06a40d18a8d10b6213c7eb829f014d068e14a8fb8821f004c8b840db802612c49f99040814f354c278405580a612c4a1986752819004e02e80131cee004c05380390d2612d413f805500a656f4a068843053e49d454682d50d9a1964292805d2ef5015635f80a70346015437c827f096a004c02e80db052e0d248fa40db80265ad47e7405789ba26bc276405584fe12d426e8039276618d4a0a88d711b2234c480945b07ca002c02a8057113620dc42588e9055a1bd4116892f2c3e0dec06d81e3021e1a14436886f122625cc32986ff0671068e05380130072017434981a309c2014c25a827f1926525caeb940d0dea210c423814903260a7c156927511d22a34b0b82d50bbe07643668659034a0f9c2e591592392119c13b41a5834a492c5a991c28347029c00981a300261be48d941a58df248120d1c1a30d2656fc34f81a9034a5ad414a8fea834b5ad47ff41a3a82a01445038fce81df0b9cc2e80c90ba2540a009c05d01de5e3c07780a700721a7c0d4805d0d260bdcadf841108ca17842b788af085239cc009829f0d6e555c72a87851bce1542009c4e100721a4c34f86bf014a2134339868124ea236c148926d034606940058013041e0844af5872105aa0b74a8188a311421f2447a86910e06170a214c5e109c21a4cadf80390d3e06a4b9b876911ce0a7c4278d0d1c7e10a4739446588ca1a4cadf869f035239e414a8e7288cb18d425793f328b6440c0ad8e3f0dea39e47288a051c791046077841100ba386a214ce550d6d069e324952e81df1044053805d0d7e12d413f81a7052e10a42708053292e54cc048940d0b9603bc69985910f62299a214c4b5085213745e586f91ef910a613f84b500ba0a5c52c84651e4a12e421444658df200e434f81a91fbe333c7d2952f10a2234c9d982951fb1069e25a80a7082200e434f81a90d2656fc0d384dd0bc2024445797370ed2014c473829f109e34347e592891caa) (q (ReplayFast.packedGroup 6 0x1f0486d815d1d72026c947869f03521a4cadf82c11a521dcc35b87430f82436c2c484fd024105760a486b70ada1a7c0d48e5502e639cc35b862d00820574752824b1cb105760ae84af118d05762f78e5a8153003ca278149001e026c947869f03521a4cadf82c11a521dcc35b87430f82436cb5a8785015203bc09ec58909fa3b5c090c4b9191903be34995bf0d3e06a472a8db10c421b3416a80ef09c232ea077cfeb1fda12d44408bd881531a7c0d4809b0d2656fc160928f1a521dcc35b87430f82436c2418eb90d260b0435b862d006612c424588cf24ea1a7c0d4809b2b7e4a3c69487730e861f0486d96b50ada36c431086cd05aa004c5468fce802700cc258848b11aa4a5c3c2848717b214341ec8f86801f003c009916c80ef36c4947403994da29bc1dd8a70801f03bc007801300ba01dc39987bb1c020a5c09e815d12a24a3c01c82a31b5a075201cc7330d2627d46c78951251e15e42bd8ccd0f76299c01c8d75024252f462b80a902a64152054ca4f0152286442684030b4209dc52b880714bd075614f8c6513250576009800f027a363cc2e85790af633dc10741219a6e083a046d32f015101de01c800f1aea0754009805d237e0ab403b808d1c020a5c1088951251e15ec2bc812103b20564054884d02ba1bdc80982779ffa24cc91f415d9b5a05720eccd751a6e34ec1074121a1ba3fa48f9921902b2591c66f408d8026003c6ba8077027a430434995bf05ee16ec090808c83675554a81408da37e0ab401c8159015221341488fcc80ef003c04696b530ba15e42bd8cf702ba5ad4809801300ed05766c2820e811b004c00781d52d6a47cc37b9013243d003e077805d011a0a5c0098e01027a003c0ae82771cea47544a8803903660a8c52790c102b6286420581d90d2656fc35a8d8f309107660ad8a190d260762148c93323ad076615186f7149e0ee401c869f08060fe4205840714ae295435a8a6714a6106431687350f3649b400591d717523f320d9cd851b5a3f6c8678053175206ca0aec05d002639d409e805d011a0a5c0098e01001e09dc0ae8039014a2144423869312a2136c01c80132b7e076437b82b51bc2395414842b58d2656fc00987b10d6a363c72a429194c21a4c71286b50cba1cec1488a6284ef023402e82970026380469982cb149d07666c28fdb056a12b4ade400f811a004c0ae800f03b1057615191b0801f003c00991d4801f057409e805d011a0a5c0098e0104ee46c4c2e97292286475c00780778dee4772007c039014a2144423884d24e21a4c3d886b50c5a49b4005800f2182363c03b97c1095a123488e4277802646fc0b882cb031e2c1a0d9c29523fd057602e808d027a617414b80131c0205740538c7d036635720aed85d002646fc0b8815d124506ce491816702bb04d450c413d802607548e5408d8026023479640ef80263cb2046c01300ba023473a40a789720ad2046c01303aa00e434995bf05ee16ec046829f055a46fc05380ef23964a24601898729ee52f4012801f0a6a1294247850681df1a4cadf82f70b76472c9448e55218247547e691d700a62ea2053c2e70192540c077843d1ada555a046c01303aa1a4cadf82f70b765ad40ae829504fe00e417b85bb1fd2485c0298fd7109a21444298847111a4a5cade8229095a041c29780a7243e06cc86e815b0ae20234b8c85090b36200c2cb408da42e44f4046813d032a2c746a4926d237e1e143168c04836735bc89e810b20e505760ea80132d6a09fc01c82f70b761a4c052884d10a2214c93a8847252e472c13b82dd095a0ad418681930672057491996131fe9057617b85bb0072029442681b3237e3f340ae91d686730bdc2dd82b500263e5c87490eb00a606cc114818f237e041c9ba8ff8861b00e4052884d24ea0c344628039014a214c94b832302b659e4007926d0c5a1ad42878490861b3e5c66990ea85bb00e40528851108e09fcade8fcc84ef004c0ea96b5239609fc17b85bb00ba09dc2568755056a06cc0c7852114320a641cd867d14610ad634995bf013e395426d86b5092a124400b8745094e0a4632a8db084ef00e40528851108e09fcade80791f56042c7c141d580263cb40ea81d980ba004c73a41d583aa004c9d988d910ae5b3c8d841d580265ad4a028fcc814f245403593870caa14bc3498603274a2a04631868f0afe24240e34013814e004c78941a3806a0752009c0a700ba398405380130346076434995bf0df245e434f81a90691078e37c917883b3004c05381a31aea1a4c0ec84b5117e374437c90a91f6a056402a88e328b5076625a869f035202746668cf70d2622fc5fc862d1302236442b95ed053e1ae46f2865527fd068e34f81a90d261cccadf81a303b20a7c689955725121ed43d1916b024218e4a5e81e3266a145c01280190aae141c24d89d52dc5076634995bf0d3e06a4b5a8fd7109a213c93a88e703b2048413b8a8d05aa1b3432a81e30032189a13bc4b50d3e06a47df882f29323f120ecc1a30d3e06a4b5a8d751f7242b4546961305aa07648c541a3ad6a1ccc25a8d750d26120c0d1829f2aae4a243da862d0c9a2604a2d8621119e1b3493a82d5151a3e340ac8fb683471a7c0d496b50e6612d46ba8fd700aa21444278f8d1f6e234c473815913022d8c3168fc5034620bc7df422d833a05946ca4211999a) (ReplayFast.packedGroup 6 0xb04aab877325124a3c054813d001e0bdc2dd944f0152004cb5a82c12512555c3a186932b7e026c9478db1297e05cc32a86cd024e014c16a80ad09ca02f442e8847034a12b42538017298906960299290824f004c7f48ff51f063eac2598ad2815b00cc7fb83d92431004e056800f00261a7c0d480a7034902b637c800f0026017434f81a9014e02b473741218a7612aa056c00f0026358400780130d3e06a405385cb001e004c34f81a9014e315c689862d053e09fc49e822a814f026c9478ccd0d260b04aab95bf1a264ffc32a96a28027003c0908d470026017405386f51cd9029e1658013001e04846a3805d096a172c04d928f0ada0b2434f81a91dd64a24aab815d024e029c316878528ca005c6168149015a3ef4824910f296a42c2165c00f0242351cb5a85ca856b1edc35d41e38f020ec2090c0130242003c34f81a90152069637c916682430484009805d1cc104860d2800f255a004c8b78013001e069416084b50df204820ead4bf274d04868d6917f208605bc44185090241069602e800f002607540d286f922f9069602e800f0026075404d928f0ada078c0d285e10df246b4821816f14f5075625a809b251e15b4b5a82c1289e4a24aab81490c5a3b5c3c28173015a46248cd8c5f221d02b6056910b1bee40aa056d3091c31029e349809b09b60b24aab87b7184e1954c3495d880270174007801303aa09dc15a80a70d3e06a416486930136136c2b68d471dd65ad4aab87850f6e309c32a86cd0d960b542e784ab0946005c02884ad015a052416586f51d550b2e165859911f623fc93a88d32bd65a5470f42cb8bde230215ac013056a09de13b800e824f1a4c04d84db0afe4a24adf8126856b003c0ea80131a8e172c349809b09b615fc4c28d4705921a7c0d496b52512555cadf862d0f6e1c9432a86cd0d960b542e795d909460144256827f192637e442192752bd60cca148c10b00a6530213bc04b2e91075600780131a8e1a7c0d485cb02bb026c9478d4705921a4c60192892aae56fcb5187b70caa19346d88725009613f41f5849f191902a6349809b09b6261416095bf02b9004e0548013014f1a7c0d481d4802702a400780a70026012c643809b251e1a7c0d491430972323427e804b0fd201ac5db40a78d3e06a40538012849724dcb7e83b0844701a453a8c068027017400980a91b8e1be474083ef1d0d08662578e8081df062c0594013801e02a407780130d3e06a410c85ca844306ec3ed85da82bb436c0ae42198d2656fc04d928f0afe26141f387d30d96293432a82ed0e4a10b43d488250e7a1ad2107d28f09721fa2009c00f0152004c077820f0096321c349869f0352026c9479143043201ac0368e65093e323427e8bb684330fac3bd84b90d962934252826f02063842107c2210d2603bc00980a9001e026c947805d1dae1ad4a9e8773258a2ee42c487a909fa0d2c10c82970156083c13f861b14aa296c52989c514bd088600980a9001e026c947805d0d26062c14b8ed70d6a2ee43d4834b041e09fcb9e909e8433026c9478693052e3b5c35a877307d601b4732849f04fe2642077c0ef2e5203bc007809b251e004c034804b07d61dec3498a4d0c52384408182118972589a077c05d0152003c00982970d3e06a40ea809b251e01a434986bf1dae03bc35a953d01561dcc96285892ac21c3c28087c1069612ac3f386c9041e09fc52a8a5314d20f14b88420f943e28b41118a1883ab04e42e5415d8d6e265c6944139801e026c34987d31b02195460e87a90d6a1cf4c4040ef80d2026c94786931dae106c72f40138d3e06a405480a70d26017400980ef0c5a0a5c09c87430e921ae414f85cb178a09fc8e681490b1a186c0ea41398272003c04d928f0d2656fc34f81a901de18b405480a70026052402e8db10c42057435980b282bb1a4c14b86b9053e2f14732827f16ba1d542a0853b0b1a473209cc0a9001e1a4c34f81a901de18b4053801326c605743a186b9053e2f1409c81d58df246b40b4912882bb003c9b1806900ba02a404d928f0d2656fc34f81a901de0a5c31680a7002605242c18db10c425a24aec89d50d9a1b2c29d85490a8214cc5c5854729420d2c1cf88150d720a7c5e2827f0b1a04e689f920f02c241d2077c69f0352029c0098693001e1ad40a4809b251e02a434f81a9041d004e34995bf001e026c94785870b0602a42b6869f0352017409c86b71a5218b43a18785132e0a5c6d8862113aa1b3436582d516ce20540ae80ef00262f141108fe505423f720aec0692d120ba4aec85490a660dcc1a5839e82731a4cadf800f01364a3c2c1812501521a7c0d4805d053e05740ea862d265a1acc10886551b621c9c39e874b178a09fc5338219026a04e45328a3714aa388c3fe84210f35086613f8b0b0df246b419a905e8423026c4ea86cb1cca2e2c1ad8b5d0eaa15042a3882d08ea05cc33241d582ba003c34995bf01364a3c054869f03521ad40ea82111b61075632a862b043239920aec00f01364a3c054869f03521a4c0ea815d0d66083e10782118f52172a107d5bf1b621954315801d015d0576007809b251e0a7c34980a90d6a18b45e290df096a05720eac135124505762c1862d178a00cc5f0973711ce225c13f972b012102a6007805d01521a7c0d4944f01361a4cadf82c1251e34a43b986b70e86)))) (q (q (ReplayFast.packedGroup 6 0x116cc2984038a6e06d49b743eb9682084a1f4c6931502182423997f130a50c46054800f05761af49628225031e0fa418882e508b6540c5a087d504250fa6455818f07cf0e4449d83e585165892188c0a91156063c00782bb0d7a4b1411286932b7e0bdc2dd825530a60f34aaa86cf06222d0419391c8879b11cc30d97f0844b0f3400782250c8202a417b85bb042e1a4c1ecd0ff18390f3611280a92d6a0724316818d1dce003ca3081d5142e057484e91c3033a083a112d6b5027a02a40c68ee70d2656fc17b85bb001e0aeca9e83cd044a0f6414598530a6e2cb42ee86c90fa611e418d43d9801e0f1615d83c50d7908962dc800f05761af409e89c1038e24ec076853701ee286c0ae8a29141a28b450f852906f61cdc479897304490f3600782bb0d7a063477381c9078a0a2c49d8a1702ba470c84e88a5032e3e4a1e2c25513720c7a09ec00f057604f2054d46501510e26bf78ee502de3d9a0d5c277063d020634995bf03560b7404043498a5e177206ac0f117de2d3460983c3184902a617b85bb001e02a406a82cb85ba0b2a19cc6f505d30ba4a2d922b244e41ec199c4dd1795000610780012c2d0c3625a84af1d310ba67b68f551ece384c01a96e685c330e457a42dd85760d64094893b048e1af2165c6932b7e075404041b7893e15aa040c2bb0d7a54f44dc8081063d035605486932b7e0bdc2dd800f042e034c0d586411b62035400782f70b7602a40d580d3013e1a4cadf81b704ef0a2ca389260836f1a4c00782f70b7656fc05480d3036e0aec13b422b8456179c2f0922728b63d9a115c22b1ec2516c910427785ee16ec12dc31f063211b40f981fb05c251c49da83728003239c472884f24ea57ac00080530146381a0d5c0d30d2656fc15d86bd2a7a095404080d585ca06bc8684081b0a6233404040d38d2656fc15d801b0052034c06a825304b65a3c1459853302606aa0dbc0a9001e1a4cadf82f70b760aec10b81b70c8236c4356969b028a24dc1d68a4d0ff6614cbaf422b8bda424c7b6944d2455083e7f28fe31efe513476040a9801e064405481d503b30aec35e81b712760a2c6b541d5857619041238979063d06de5fe86bc8153064429080a902bb003c15d8a1b027a287c1ee83c314662334510412985ca0572078c43f2ffe2fba063d85304a502a604f96b5001e0aeca3080f10252018c1468191018e09c49df838f1ad602a2063c00f008a0a3434995bf05ee16ec15d82172baa09541298641005236c40a081cf0982031a0aed50308620c5a094ce1d1c0e3a2c7298b6b1d1903c68e18129096a14840c88a251456187c2a0854d0ab2156c3f38a29144e28c45ad8a0d09f21d8407889252596149a09ec2e52a0610c418d41298bd2178489a40c78d2656fc05582e518e102aebbf9471094902a66b9893b0d79004e0948c00801f003c054809b251e15ec3498dbb00260b240c287bb304601741db80a780ba0d6421592e5082d017620a841307164b92009c01300ba39d405486931b76004c8df813d0156029c009800f0152026c94785790af6333406381d8814f003c0258013237e017405480a71c020a5c04d928f0af215ec3498dbb19ee4aec64794bd17b6315cb1b8e3b08f616a428f834b175d02ae009800f01521a4c6dd809b199a02ac8df813d2182031e7e690550256475a055c00f01364a3c34980a91b762f6c00991bf00ba029c70082970156344c7048ba1018e0efc1e283cd17462e7ca238ba6818f2c1c0c08e3b08f62e8a055c0132396363c2598693015236ec00991bf0156031c09ed0c102aa4152063c00f018e02a480e81b7030233dcbdd801300ba029c70082970d2636ec04d813d0c1e045c0ea8b15041a4774b428397163e1fcc58d40ab802646fc34980a91b764234007809b015233343498dbb0156004c02e80a71c020a5c0ae813c815701a404d80ab018e03143c393a10202572c10d415d8026017400780a9014e380414b815d03ab33dc03487af2146247c29d95d8827b01a404d87552d12589c588821b01fa02ac01540a785ee16ec05341278c6a2faa054c05d002639d405481270026003c6a39199208e464404d928f0ada335c88681630be229ec13b9186824f003c0548013024e5d24025813c824f02a413b800f0026363c0548cd7024e0b2404d928f03aa3b5c7688db7095a1dcc909962683ab33dc00782c901364a3c4c2857f2ee2195439287b71a51069625993e0815b12cc49a40a9802645b4007809b251e049c5ed80ad01524e9c9568013237e017470082971c5d02b602e80ad0152004c70091cb09663f340298e0c827322947e640ad824e02a40568069001e0fa4009805d1c020a5c0d296610272062c5bb815c834b01a4007804b0136083a056c00f01364a3c093801300ba02a47008297015a598476b8a610c6a472a056c0130152363c093805d1c020a5c0c580ad16ee04e40aece3b08f62c3a093c0a9024e05740098d8f0d26003c4fa809b03aa4a3a0aec013024e04f205ec05309ca56f442c80bc827b472c5e68fcc824f003c04d928f0b0a161c009806919ee049c1f484b91bf9049e9b18583015b3b4425991ca8153004c8b6800f05ee16ecb5a82c12512555c3a1809b251e004c34980a902ba3baca328277183a049c32a86cb0b9e128c2568bcd21ba44f4a5a90728153003c17b85bb0136) (q (ReplayFast.packedGroup 6 0xcee102833180c6003c02293b084e31c7421591ac840b02b40008693040a4adc1cc89d306c60752102c001015a0814349827103ee117c491850f102a096a13bc8ab044909c60078001015a081434995bf042e09c40c781fd03e2027c24382770f5236c426d4277ab9220b441483910faa1f446aa844084e3003c00080ad040a085c349850f0f5209c410481d904ee121c27883d92bed09de349879d001e02b41258001040a56fc10b966130ba0cc42c48723107109c640d8266840b14840c88a2d200a1322056c00f04e2143c34980010a3e02b42388277031e027c292820480730cec01c452593a61a4c409968d04b511c640a8471149a0a6a13bcd0b0a3d02a6b0c80a8815b147c2878001001e1a4c056861b0a4a07cc4dc881508be51fc13b4525831e027c3498205841604d426d40ad8a3e143c00086930a4a083410286fd102a293436780ad1355149630d851f8002003c34985210322121c516822513a607541cd86711461143e34986b481571d5405544878d3e21240d48b13195e3224680954b1ba5081e007800113a62334959878519ea06b42b6953d0eea160c103829f1bd2177c27c850f0b9646f428f86f7090e3cea28fcf5f247200ec9dc451189f2143e2e580d289f310b48e44429885246fa198c4f1035a0cc409f44f18d2656fc3d4879d1b62092c3fa40ad813a1dcc34984db001e085cadf848f119a128c05697a3177102b634f87a9015a212494993dc815b02b4392861b0a0213f42b244a3835a33d409f85850eea0cc45b98d54893703f40154495828205149b689ab1e09123e0ec9494891b24dcb7e92be890f37048f94465901e1fdc61e443f8fd6200c61b443994f2487c91c88c3210910c61868c1b243d10b68df86fb235902b60d48b13191234dc68091bf015a374a215c7df16722cfc1e08b3a836f560c105843d036e1b4a17fd1bb05fe299c33c8ae885ff102c17f8ab10cc62aca17fc2ff07822a0a205ca550706295a203caa715e20f0455a440394ce144453243eb8956150425343cd841619bc21e83cc87d32b6479b43e78b025d521e6c04f07990bae0df82ea87cb1d7c3c843cd837247221e1ccf713e906e60dc8af486770cec1e1961a86772a1c1e78a9a867337448df4311956a1fc455c42dd83b256fcbf283ad04950b2e4e9826684ef293491786ce84cf389433f867515cd04860348121180d096e526824585da1b3a076c6c901da13ec255404f809e099c1e083d3150d08f624f8568844b13245164081810246fa0eacb5703aa0a6a107c45f2f3210c4a8141d9887a10e436741d5a4ca2df2076c74525d102a650f8a2d14461cdc1bb833b12e6249c32e8a2f0cb22654518880b0e550006000800f01da0bdc2dd80a90596063a054c00f0002075405441b39ebe48e4842944d243d034e0698f5702de3b6a069c17102d641f2054c39105761af40ec893b11560f92040d7c7217a3d5a000c0ed001e0aec652800f01da0aec00086932b7e0bdc2dd80810152063c04f80d304ee096a041c20f0106485c90c85e3243d020ea2d8083289a2aa2054c00f057625f48df82f70b7602a411288cd048a2d044b8847315d6540a054c2bb12fa1a4cadf80a9119a09145a0985312e211cc0da81b281530aec34996e51a5208f420380a9115508f6adf8937257e04ec52682772ebe1f1a112c2bb1a5208f411288aa848b0aec466841908e62d0211ec2bb1a52101c95f822581a60502040c00f01da0aec4be8001237e1a4cadf82f70b761af4a9e808104aa23340c79853168211cc4b8950308065552076c19101d9083e7ab8f511eb103b6076800f0576083c0ea86bc841f24ec4dc965282bb36c40a040ed8a4200040ae91be8153034c0a240018152063c112800f01da0b9422d82dd2a0624dc00040ed815222ac00783110c820bdc2dd82170d2603b4107824707225bd460e420f8152003c95f80ed11560c4432082250d2656fc17b85bb042e0004239840b30a6548c29b81b52a0609149b7400181da02a4455800f062208944da96b50d2656fc17b85bb057651845a0842900020fa41f54001801e518431689b50d2656fc17b85bb05760c5c16a80010bbe1bd48e4864f1aa64e943ce85352d1d03b605488ab001e51841888641044a26d4b5a80ed048e0e444bc897b068e24fc103861b047a18b419c40ed862218b40078225136a02a4b5a82bb28c222ac07682e508b6540c49b8b412386083c1f383cd085312d42578e8a879b327c44190d70a1a406a076c0a9044a0c44455800f03a61a4cadf82f70b760aeca30821d257e0f341f5840b046e0924c29952301da540caaa834f2dca1c6caf99395042630345948b210d4e2be2205c2bb0832102a210d471095a5b2220dd4870949106603f89970ee6104601382528817084c203cc0d166227e459143cd8152003c95f8225062226d4b5a86932b7e0bdc2dd82bb28c211cc5a091c3080e1e74b47840b079a614a205c07f0c5a0aec1298023004e262428097b30815101e1128473062218b400789b501525ad434995bf05ee16ec15d94612dca101c20582370492614c9d095f326e9102e455831705aa083c00085e107cd101e256861b16790f9e746906d1e8e49bc86c43118152063c054800f05761af418888ab07cd0c4618880a9001e0aec35e92c52a7a089434995bf05ee16ec12a83e907d6) (ReplayFast.packedGroup 6 0xf7600793f500020b146a183d9adb60c7a1eace911d3a3a6c8798e32879f0bc44e8825487930f244088153155241f21e4c3bf0bda179c539883b09ed0efe5a18efd02a640a2134c9d316ae0a6c93282690da50e6e1cd85e30bda47fa127c24f15950eb631785cb20c10e6e90285e723f90c1e6688307159508d60fb8235168629cc77e944d205108661c684b504310e3e412838e87332474283424b8616092a041c3390456020a1c7c2e104e10e3674184b323e50e2619c880f087e119219ccaaf0ff22b8a189c467081e10dc3be82fc861b0b94c09947102061292185c8090fee2bca184cadf0cfe297a17ec4671af50ba6a38841a85bb004c8ee424f860e0bf4528424b8b462b82000c00f01620002122d0c523be416449a91ce8477014c0d196128003003c0008045048a08f411d424580c65d042a58d44847b268c007423b800214840c884c1146219f4512420580c60f94022938900562f54947420180c613042b584a509f64e52097c04508ea4b5409741b18c82085c3498c1d09ae0804b4740e1813a01a4707985c80bf42845a24029adb6259a000c00f00be190400082170d2656fc01481b101c2260c2438191031e25e40ea81f301ee248c12297e4840314d42eb41f785d206ca09bca7f14da0f1c53740e1836200a434995bf001e017c32086430002085c34f848703ee06440c781d31b62262411d824f0722091c11e813701c20f9c3c187d1080e081410083e90ffa202c55b42018322074c100824a847b0004007805f049e07dc6b980690c820d1c1ac835b277e0e4410b86932b7e121c014818f1b620644122823c84e306cc18682e8847b01a434981471cca07d411e424f8476017c00081f7001e085c34995bf090e1904014818f1b6226240d880d5026604dc49182dd048b24dc12d423b801e085c02f86410d2656fc00084870052063c0fb8db1131213e412288290fa2093c070823a849f10bc59e42458c36064211dc00f0d2656fc41487d128365a3a103c95b0612254a0d8c0290d2656fc007805f0c82190c31682170d3e0a7c0548077031d02ae4ac8957078e25a2014c6932b7e003c02f86410002085c055848703ee00a44bc81d5130603dc0d8807f0dfa2624613841900ee1dcc129936d102a207cb4780230d9e13f4280922f143a15920d8c00f0156017c320802912f2000419c813b82760f7c54b83e114d904ee50f8a1b07ba28ca07bc01b2a4d00a600081f7001e121c05586932b7e017c320821701ee0d1c1ac80291312309c03b8bb9119a501c11d402980be03dc9df800f04a200040fb8487015634a40d88339075a148410188ab005204ec24a41b1800202ac10340f7800207dc007848701561a4cadf805f0c82085c07b81b1131201dc5ed41b183620ce207bc001015603da103c339040e09141ea83c91535091653783bf14e1081e5108207143508ee7738bed06722884103c3bd144507564e9839303a906c61e883fb14460f3c50f40f796820ce2014c09d0d2656fc32082171b6206b467a89892d36050449b80f7003600a40d88391048e25e41708825237602b41f48b0706162c920d8c25307360e4c1708825015a0fa42d891c881571a4cadf800f00be1904321862d0002085c34f829f048608ec126824f0d6602a403b848d115607dc947827101564db401580691cca287c510849f172610a451240ab8d2656fc28280fd01ae5a3c5ae835d06d22dec3bd97bb048901de04f8076815306a45898caf191212cca19408785c247241f4840714e229fc1c18a6e80bf02a4031800f00be02ac49d80870d7902ae022828f071e0222043c063008a08fc9d8405f8d261adc00780a9008a021c00080ab051e06c402f9361032106c623d820f0625017e349805f1156123451181b1101620141938a3116ce28ca02fc00f04660a3c13a80450d26017c07b81b126c214847428a2314420eec21641b1a3920e24bab40ab801e2dc4054c0ab0d260004007848713a607541ad850f010e02a40c8818f0362248c10392aa86230c4440587f915e5081e17695030c0a3a3a054c0ab0002274c28788cd0151034e06991be815302ac3498001001e121c4e981d5071a021c1ec92b3015222ac5118a31143e28844058acc815302ac3498001001e121c4e981d5071a0e641ad850f010e4acc0fb821d0ee64a149d78b8b01521b3c290820705d9102e1f483fb94e25fa453f43d9932a2d742a38754875b288c51983d714350e061c8854b0abe51fc252433b901a1ffc55b427795422abc1e08ae08497063c0a48431087219e417442058816299a100ca71100229fa0fbc09f21fd02b61c491c88157021c00080ad040a02ac98f81f704020e54107931681571a4cadf800f090e085c055818f013e09dc28740f784961df41d68a4d0ff502ae10280ad015608242ae826681570814056800f090e1a4c07b811f01550816102850f0dfa099a055d5bf03b20dcc055854916b908160078205031e143c243809f0d2656fc10b8277a51e36c439d826683631a4c0ec81b1035a555452689ab0d9d08f6250823c844b04cc02784f8840b00040568693041a080c0ec850f24ce293436783810002021c05686932b7e003c30282052a7a09546b588710eee051413b4205842e0fec176928f09462ee2056c52103220892043c205015a0cec043811d0a42064451286731459))) (q (ReplayFast.packedGroup 6 0x1a7c0d8829f058e0aec121824d0d6602a41e18201891a4cd494780ab1d2646b20d8c057036200041b5800f042e19041b09335251e009c00c83590356274ca1241b18362077e34995be8363015c00786430c5a000434f81ab03620cbc2dd8a0f015106c63078d13001e19046ba8217266a4a3c012801f0032009c95f96dd12a625644ad83bd24bd06ae0078641042e1a4c17b95fd0b761e8c9ff93352d1e020e4ef80252835015e00780011aea085c3dd8ce300ae115c23180830306183c094980313b215541b8864680af003c0008ce303061eec16286411aea085cafd805706d60ea499a97852d1d015e30781830f7633e42d9933506e233dc4e4855500270744105400180ae130400780010026015c0318045058a357c1f28217094a1af43db87a51531046e022807780c64f1a009c05729ca01dc007805700020b146a186930026046c146828f130611f209ec2dd03560f7c485914a822b018c1f284c10eaa5d0a009c00f00020b146a180770c3e015c03180450236091c11b96db022a04f4102802526ca5b744a6895b12ce077c406801322a104f63d283a9081d045600782c5027a0a1c1478114827b011419482072711046e1988056822b018c1f284c105d103b6162869307ba1ae203bc00f00ae0114aae800f00020b146a180570c8201dc4e393e7023a080203bc045051e55e4147833d08c6046c1cf4061822a0184aea927280af003c00082c50d261adc03b8057001e00040d88487036a000402b80770362003c24382c51a86190410b869301da271c09e41fd92a6256c4a88029060a46ea09ecc1d040e07f44ad40ed827a0b146a1869306be0d6c1ac833d01da136c00c802712a6256c176825305f626540fed1bb1016259a0ecc1d9100a202c57841d9956a1ff455b41b58c820b1410b869303aa1ae460e840100fe10420d8c235001d04f667b89ce81db15fc2d3407d8b96477203bc0570002003c10b869305ee16ecadf807d00ee300c9fa968f0c8214d42bf8c1d004a007c1cc407d8d2656fc04d928f130a2c049fa40778002015c03b86932b7e0bdc2dd800f042e519460193f52bfa5a3c32081b10a6a15fc60e81d90baa009400f850701da17341df89a908ce06d4c2989f280ef11a43d8934680af003c00082c50d26350c02b807700fa187c0fc845712460f7409e41298eaa2724174407d801e000411a807700ae003c00082c51a861a4c243807d0d761e94200834f0456095203ec00f000201dc2438057058a350c10b86930c821c1c03e87a500fe10041a795bf130607541298a4d0d961c9412d80271632617427e8565072a045c23e407d801e000403b8487056a015c1628d4300fa01a4041881d0f0d020e67b84632f7501f60078001058a350c02b86410e0e01dc15a807d0392020c094928f0d8607f4242821884570e4c134421996c216fc009923e83fb1214515408380fa01dc15a818880fb01dc0078001058a350c02b86410e0e190c31682b508ae020c0948b8b05ca2d841e4807c8253258c1e4894a8107015c000846308ae01dc00782c51a86190438386430c5a121c349814904e20f0c2108083171601f4134839b0456100c14083d4810721044b4407780ae003c00082c51a86085c34982f728c24fd4afe845508ce11842dd95bf0c5a190420286fd0842187c03b9453090a07dc51888091455015e0078001058a1a4c35b8083001e00041628d431af202c409482b50c5a0b940078641000204a404182c51a86187c05884871af20ad410b8693027a1e9403f85cd2b7e4a3c392856d2d46141428084fd00ae01a4b46848f1ae62a5202bc5cd0c5a187c2ef821903fa156424f831124c235cc3e4896d0d921034183814900ad07f62528aad0046202c0fe830915860bc420642198c3e12b4252802303fa0c24206824705e20c44364830704310c261fb896d04a601c64ee831080af01c48f995e700ae47da038d45b1e7a516c6658ed4805301c44d380288107003c00082c50d261adc000800f010608d602497488107003c00082c502520ad40418d430c8610c43168234856b003c00082c5042e1a4c04f8c3b251e0f0c2c28587090e36c4b4782b48107003c00082c50d261adc094800f00020b146a186930c5a190c186813d0f4a01fc43595bf1d665a3c94785052d460c24034848f1ae635b41db840d0162020a1efc5eb0bc64522041c14901050c2600782c50d260c244f6835907bb35b412d43098622555436489d3060e0e6c184430d801e04a400082c51a8612b44e4813d0f4a01fc435968f1d664a3c28084fd095a0f7cb588562827b003c00082c52aad04a60078001058a350c10b869305ee51849fa95fd0b7656fc316864100fe01dc09e861f194204a42e682e5886208d2094c2170d2656fc9fa864100ee300cb4795fd058a350c94796a30a0a13f4094849f24c20c7a094c6932b7e5a3c296807f058a129401181fd02521b3c172830d076e0cf420641fd881207f412989dd0acd04f600780b1027906ae2f988330bce454a09ec00f042e1a4cadf82f70b764fd4320807700020b146a183dd03560efc349800f27ea56fc17b85bb027904a6162955512da266409441ab801e4fd43168001058a350ca30827107ba003c17b85bb0d2656fc9fa8001027b300cb47892d251e141434995bf05ee16ec00782c5027a06aa1efc4ad0ac1) (q (ReplayFast.packedGroup 6 0x19046948001040a27a40c198310cda1364a1886970b6613fc2a7820705de085c231845703f21104a3883b71ae6105210bc41705c2091c18391ba840f0b1469481830b6627a426c98310d7a0004696854d04a21fb4b934205858a1af4320863b0002081426c9431040e0bbc10b846308ae51c41158218842f081c10b422b9c2a20649304207840a1a5c16286bd0c8250c426c863b0c8600042339691040e040c17e89f304a20cf4abb82f528e212ac281936c84330004bc982c50d7a19043838d29049e46ec12581f903fe2c5c1d6814102860fb407b4217858a1af4320863b0c86000410b836706b2196c4e382ef0432310c4e942198c5a083c9eb88cb081e0524128807703b209c210bc2c50d7a190431d86430c5a00043f182ef041e38544e88247082e0524621838e841f093c8dd82e10736271c19c835b0a861564a61420788ce1af43168359138e081c18b96f10626103c17083a705c9081e1ac836908ce10cc970841305c205d41724205858a1ae2081c23705163854c29824902061d5a100c6032ee907f606281f903bd07d630781df86162b8c3f88ade83ab33dcbd741d18962317a0e6c60d18a906e61dc8b64836f313443f41b58ebe2e620d8c4b10edd03ee1b180fa8357027c1394187805e097a0acc2951b91051e020928c825f025c2e040fb86da2f4207ac301150903b61c88d5501ae05140a381f52f36038640787f71571035e455818f064d02ae2b7803b0bc2020e0b893b880af0d7c1b7829a80530aec18f40278aa64f72012cac515162b1c556876b0fde1aa200fc70707b1003e178870701a9000600094e5003d000634f82d1004a020c00f80630002003c34980270052344c4c182c5025d00a600780fb0001009604180011aea009401480570f5e009c07040578002007c02b84c11385015e01484d701360094007801f1346015a054c95b12d20f4c4ab40578106035c00040298d26003c10b80011aea007c012806307ca4ffc26d80270af6018c1f285792d1e2734022806307ca55740c38daa804f08f400f4025801e000434980f4803f1a7c16880290002015c66680ab003e0f940138019004a003c10b8693015203b44bf83e712de190462b894708f65c1423b40ed8d2606d46c440298002015c5f380ab0052000402b8ccd001e03b4054801f07ca00946ba82170d2625bc1f381d713c900a6007800100ae333405580ed0152162c349869f07720b146c48d43005103b61ab83630b760a6c74940a98002015c666801f07ca009400782170f6a02a2055c00100ae333400f83e5004a003c10b82f727ea57f42dd864101531e8c4b740578002003c3498057015202ac076835706c203d423a40ed801e000402b80a90156085c34981590ea6315cadf898303aa03b4320933508ea4a3c1cb89e282b3003c0008057015202ac07dc69308f603d616289e881571a4c15d873327ea56fc4c18d130c8211e414582068153015c0008d750d3e020c054836506ae0d841b181a90b7632246eb8d371aba072c14d8281032e28da054c083000235d400782170d2602a462b8d130f5e2d7c32082c50486093410040a98106015c0008d75001e085c34980a903be02ac9ff80e1a6ca25344ad8c1f0e5e426c0d0912081570004054805701061a4c05586b481af35d4947985d26ca256c4a68c1f2136263484e8159030e252a055c00f1aea077c10b8641266a4a3cc2e9365129a25a44ad8c1f213a0f4c1eb8957049a254a054c0830002162c00782170d261a7c1dc82c51b121eec32080a9266a00a494740a98eb21d6c1708de30df246ea014c21d03fa25a44ad8029048e255c39a8377066d020e000800f0d264fd4adf81aa80af0004007869300ae362462b93f50152020c1ab836108ed020e00780010d26077c10b80ab0f6a1e8c9ff933501061c92055c0570a1d02a6000800f00ae4fd405589d306c20da49448d750d2636240ef8c5703a6085c34f87990c1e02a4387870b0f6a146c1da8dab0b5e035c26b80f5072208e40db81f101f6038424e849f036210ec0dc8277080e0cec17f41b9a392497c4c541b18372290c8dd86f9247d03ee214843104ee0cec20340f5801e015c00093f51aea1a4c6c480ab06c2183c4e980a90f6a1c2c1da851b0e4e315c0e9869f0e9e06c41c0843d041502ae007805725120b1c00093f518ae1a4c6c481d31aea1a7c055832b06ae0d8c0d48caf16120a6c35a91bf20d603d42d2962481eb35d495f869f251e259c4ac895b12ae0e0c1dd89692392555418840e1953a2ab45628383158502ae0078057251200049fa8c571aea1a4c30780ab16ae090411980e12a0e07441348129041655549929702815700043078057001e4a246ba86931b124afc0ef8c570d3e02a4393870b0f6a146c3f085af015651c426b81d3036208e41a080f501f6082a0d8c04f24be297c5478ae3155e2b841bc841c81571d9419f874e8153183c00786931b12077c10b9335251e00640138259068e25ec4a4820a80af00046ba858b001e085c10e86930d3e18b4321864100ae06c40ef8205053e0b1c15d8243049a1acc054848d266a4a3c0e680ab12a2255c4b491bf06f21cd437d8336840b000468981b100ae003c32082052566081c1078476840f085c1ab838b266a4a3c00c8410840b06ac00041b180ae003c32086430c5a00046ba82170d26) (ReplayFast.packedGroup 6 0x5c43c6859c803f000400f89bd08ce0c4423382bf003e0004081401f8002007c01282bf08ce1af433686b90c7e0b8434b89c705e20d6417e401f801e007c012c0010025007e00082bf08ce1af46b387dd05c21cf400f400f8162268c00740138b96017a007c00f004a00a400082ef137a009c359807d000226f409d87bb062227744f682f11aaa0d741ac839d0c1e111c00940278f76009c8dd83e9049e29ac959830314e1009e3da87bb004e0f3c18889b925660952013c7bb015a04ec18889dd05e20c1c01c91ac804b00a4000800f004e0b14359975305de26f405480250dfa4acc133402586221cec4ee87c1004a1ddc3ba80ed2359009e014800105de003c4de807f27ba009c6bc8a4b03be46ec1278057278501fe0148001001e26f403f862d01aa02a418881df13720954ab782cb16ae0e4c93283ea815346ec05491dc81ab1cec1e7407f8b96017c0d9406182ea050a014c2bb001e000403087a30f761ed407b80290d6e1a5408d846d08b601fc6d38e1528e2035208dc2bb0d6e1a543da87bb0f46000408d8da71c2a50bc4ef852d01aa0084aa24029801e018407b87a300521bf46d3968f0c76183c4ef93fd0a5a07ec2b24029801e018405687bb01ee472415d8029068a00e207bc00f01ee1bf40308001137a07d209dc6fd03e903de00780f700c1046e18b825524fa24ea07bc2bb0002040c4de860f186502b63dd87a3258a03dc466408184ea02f2030d753027e020415d800f02760184c03811a80ff09543a3935480c30aec03f89970e2602b422d846d00c104ee15d813a815b10c431680ac827f020415d846702775a4408dc4310002477436f8f7324ae4944199909881030aec000800f137a046c1f984670dfa04eca9e80808277003c08d86fd08ce0fcc00089bd132e1dd4040c6f503be07fc0fc8143010228c43f88a3482370aec000800f137a0c44081c9dd2dde27b207ad2370bc648f206dd08b02b6409a06ac3e5153212aa054c6e71ee6495c80892512462036c75b402599a229dc07a400f801e00940c09452804b003c1028001004a190c9ee80270a2e4d7435e86b528620aec3bc8b7905c2369a043c4d50af615e4b4786b4804b081401280a9161a0004bc9800f0236268c95980872376099c00097930c5a18ec32093d5177e035499a86f91bc5035630780d50b66142429d8149027d03562d781ff0b6902a600782bb0d721a5c0128d290d7a18ec316845b08da5b9400080a9095a035430785b30b5e05244ef8cc528b6373a06ac0010576009435e800f0c821c1cbc9808681532724a388103094e55dc18c40878c1e092a012c0a9040a075c06a800f1346472410e80010862021c012824d047e099a012c0010d3e013ca6580250c1e34bc5ed92bf2e060f342d9408783a61a7c35e866d0d7204ec04340a980020894178820503ae4724007821d0d3e02a421881b1009e009435a978b0aa613545d941d783b2000411280d5001e081405482f103621ad434b81d7009e0ec421a978b13a63554acb41d7a4be183c19c41b185e2087434f8641138e183c697820e82771a5c1d8978b01ef0dac87b40d5801e0aec35c86970d7a190431d80010cda34a4b72820501ee0b848e4860f1a5e16bcbc589df01aa0d7c1a340f78eb20bc44e8942301ee2b5a030c28d00c24df202fc6dd0dee480a007c0b113460004102800f0236017c15d92b304ce017c15d800f040a4acc586800102365e4c316864327aa04ec0fb413f83e6290c10c413b95da100a02fc001040a003c08d86bd0c5a190c02f871307ca008409d827516d204fc6728de31b9e06c464d413faf26077c0ff81f9027e22ac58b413b86be0dac23b836f00020bd418c405f8d7a18ec00782050002017c95996e508b6040a02fc001040a003c08d979303ae2c34bbc824f237646b4103805f07da04ea0ebc00f08da116ca3886bd0c76190c3168001040a046cbc983192aee0fac25384ad03be02b208dc2f10e0e1c3432086bd057602a458692b30cb651fc10b400f8002003c3ac875b05c2378c36f8dfe801f268c00740d783c64bb495f40a982362744260870d1c2a5aaa007c00f0576081406b823f13a613e4054804f03c60ec43bf84da81af003c10280d704ce0aec10e80010d3e0bc4a3f8263004e075c112c7e30fba0d6438589c683af0e240eb4027804e503a0ebc2f12392013c21880250abe082c106822503ad035e00782bb00020bbc10286af0c76093406b84f903b202a402791bb19a208ac1b3865b15d908ae0f184da81af003c12686410c8618b415d8205043a000434f89c7073a0d643f180d703ef10c4056c0ad03ed083e1ac839d127e4afc105804f0ab210a401240d781ae083c1128511064d083e1058559004a1bdc2e5838c801f08ac35e8641040a13e400789d1068a0764205400f8d7a081411584f90c8218ec000823303b2003ca65820e846708ac00091bb05de093a107c9c7041e0d6c3b6422b8d7a190431d8643040a0004b729691063e0a2c4e8834502060da411582e125c20c6a115c6bd0c5a472421883d103ed086691593bb1ed9085e2558547094d081e0ff824a840b2a241628d29040a081c0c183ae840f0b1435e864313920f9403184ad0eb60dbc1b58a890c8218ec000820700ae0bcc10c820e840f1d6c3ac846705c2331468e8dcf27e637c2102c2c50d7a))))) (q (q (q (ReplayFast.packedGroup 6 0x7ec00086df20d24834c389208840f492484884af27c108163d784c1131e16bc2b584d70af21d8cb558621284507fea8986f903f707ec8d841fd898255844f78c07253a44020fdc0010dc2476a0fcc61b0ea107de30d88bb08d6060c2bd97dd18d502fe25a8abc80b7018c6a2405989ca17942b7933900b223ec34497c280b306742b7933902d223ec481927511b65f0c448946d00b202fc2e4868b03da016cab88427088507d68a192f883e71374bea41e3896a54a20efc75d09510766258934483af041c2f485fa829f13942ba814f17ba4bd20e7cb69175906e67ba932927c10466272802f023106ce27d8b4e835f18540c1846b035e504cab341b1a3220cd483e41af8c2a1ecc572415b8e1e5b2a030c1af074e01820a1c6c7095504fe5cd80630a7e03f4930808e827712e4ab081398f324a74603411b855609f4aa440f781d2528c2cd40db8f8a114c9ad40a98dba1bd405440d5a5e65ec49a540a7814e036c77140a782a63d940ab8efa80bb0b043dd974d12225b4c0c2805d014e57a2041c62d2df50096273873e803f007c37a91d6803f007c0008012803f009407b85eb0dea007c3f38001023646fc22480830582476c3e58139053a035209cc001058219b48df81390afa05ec9d680b521722ec40e796eb16aa2fd41ed8c14827346fc000930d027207240a1813e8107009437a80f70106000408d91bf0dba04ea099cbf51666558c2d5813317d22ffc1e38bf0828719b45c48b050b561ae45ce978b07962e3209fc139039204fcbc98b8e827f04e40e48b96827711242f58f5d02ca015c7fd80851d4255f4429888d03de042c841411bab3e1b74ba686950d2e0bdc2dd80011bbe3d7484189df2eee524c877402581ee17ac37a801f0fce000430f8025237e112408d847b02761e3461a89bd186e1f2c8ed413ba46e1b948fe411b81ee1bd400f87e70c3e046c16087e7000219b42f58d150151040e0ce973328ea3652012c6f501ee007c012800102761f9c30f81030dca46c2081c5eb000248dc901856f089a04fc0818f5c827f15bc0008ddf0592420c0b1930117d623ec31692710d7a1adca6687b721de05e459383f316a104ee8f986e52439009615f801f0fce187c07b85eb0dea0004041811b2b4619b409d87cb09c627fcb40814902f2009409f907d227243a209fc481112622cc80f890726e504ee17b85bb000248dc6ef8ea1210615bc0b1930129c22fac47d84ad0c5a49d4c1a97330a5a589c7fd411b810603dc37a86dd000217ac91b8f5d0ade040ec2f908281ef007c37a911c81eb1de43ee877b09b503b601d95ed2afa0a7c0a486bd1a525bca06ad4c50166005c0bd80852ac2248c3c382df2c5a0d7414c831e810f2484293407191f2112c45b4057845a0594458401f803e475c000801f0dc647a2012c3230aea43a200fc6dd003e02a2009c7e70025007e37d800123b6007c00085e700ae00940389147010d02ae2588816810f087426e91fb24220214a9581b91d2e3d4c7eb8033109a1da446d84ad2f9e5b042ba90e480e3007c02b80250002474c0388001237101c624084dd0bce007c05b80012a5601c47918885057600d4258882f11ce2394468848b0c5a1adc190868706a63bea038c01f010a000473e803b0fce12c4b0f881711ce23a414f89ad11a2211c64b866d13021ed431683cf1ab607f418840258002035400091d3004a48248d6918300e202c47a140718f1a02aa012c0b700e200940438884804b021414e944f02920092043c4b1006a3d947a4878d0b2a14347714071810a13742f38e7d2c3e239c4278d9924d1015e0008cd700e2015c8fd8f430076021c68f9182810f00046d981830f7616ec04383ae80e3000403880d5a28e474a038c01f19ae179c00080ed00e203547a1407199ae1f9c00082bf08ce33bc18f96ff095e20bc47388d100e23d949f08ee280e31f9c4c0862d00e21af2076c5bb000247ec8c6807faad6341a00fc0ed0dca007c03f91b081db01fc054c00123b501fe00f800100fe1b8c37d920c80ff007c3f3869f0352003c03f86e30002451c05440d5a4123de483440a98df6460a03fc001003e1b8c37d91fa803f007ca95944f058205240b9807f2396475c00080a91f9a138c04b905523aa15bc2f18892815348dc07a8ffb21de3494841407f803e1f9c000944f02e6568c775952b05ee16ec007807f015203548e18e790962091206ad4c5005a347a054c6e323a501fe3f3807f055205243718025a33e39ac82784b121e5007e00f86f50049007e00f86f500ae46fc04180a90dba0ab40008ffb280a3a8406a889902d6420a06ac635055a12b49c0908304ea02b619a87d924d60012054c7e705ee16ec00786f522d9020e37a91ca80ff1b8c8c640578f76060c15f8d29075d009e25a8768803f007c013802580021b747ae401f804e1f9c17b85bb001e00948c99233243218d400f91bf055a26c483f4025804e015c00f91bf23aa00ec012405f8bc61e340414057804e1f9c17b85bb001e485c8c3801f005246fa013c7e705ee16ec0078001004e0dd43718f531e4600e61f78f64804f1f9c17b85bb001e000400f80270dc648a48d1803b1931009e37187e7007200ec0138c99233d009e2f3856f30be413c0139070807348948c69211005328fc94c8ce8803f0bdc2dd87e7003d009e1568d4c804b) (q (ReplayFast.packedGroup 6 0x211c36f8c76856b1b7c80142a99afe0ab436f919e85370df46f589d885334f5c46587b108250a563d897a8851f18e431f851906fa5544a5e428ba692129a143c8a519a50a0e36f921484fb0004a89423f897208fa13bc0bb255d083e25c820e84e71a5c9e18d4a84e32f8cb09426f89d209a6000978280db01b412cc2591959099e2dd817084b313a400097bc80db01b412c4245848a0e92131d3690c8a2e6a0add2ad0572056a12fc4b90251096e3de83ab0819096636f82570dd639ea121c6eb1c4105c6121817084af13a40008e7c84a30144b2f424f832a2e52125c9c9017502be25c80ae844f248c034809d044d01b636f806c848b5584be7809d2aee1b1c7514227844e1e1a05dc63f017508b60e583670cb5089e1b681010956196cb5b8ea281af0ec43bf80d6843f1b647e841f58972092cb2f41f3819a20848904187897237120b8c4b92cbe36849c3416f897205c20aec467035a0d44033811718ce0084ba74159acae063a05dd4311ca901b6116806d01760564375815d02de061c25c9729015e3daa0c3c4b9015e3dbc771940f02163c8c25a8bbb125d02be6038069013a012c14e8c8d015e09bc10f892282df3c449ef916082bb0574a988851108e12e4b9481f324a64244a07810b125e468a0aed72922ba304481e4159ad6a01b2098c10b166d042625a93f68177162cb5a80bb1e6a558416f97cf12465984034809d00960a749bd8227005603f409884ab27aa58da05dd66123d25f3c25a97370666239c4278c5d204d029e3b985ad01234b0cb1b406d845a05bc0fa82450176367c37585bb00da3dbcba980531e4633040ac80911ed501b6053975303a612e425a86f524b211cc084829f02ba494cb2f9387212a01b40b693d518c2525a0aec333212904266fd86f5096a00bc02984e11fae1da4c42940d030e21342f0810d021209e40b6927524a6519c49c852f084a0dfc1aa8c30814f16ec25c80a702ba05c64e4815882bb12d40ae91a30666413a0aec4b500a6024413f84592121029e25a80530b16469c37a809104fe496492994970c3614bcaca80a6817707d412780bb0dd616ec029824309d2000425a815d0122479a0aed1a10666413205dc24f03ea16ec3758243096a13a400091e7005e13a4000805309c22ea4b9b833311ce2394427927524d202ec0b88193238a05748124243848612e44e4424f82de1bac27480011e65092612387a10f5a18f49b48db1278214b4b31415d897227240ba82470c7a19146d8815d1ab25bda123c4b92655091611681f502de16ec37582471d96403425a8ce102b20912123c4e900023b2425a84e900023374121900706663e22122d00906663e2a121c4b90eaa181429793870442195408b8d772e3107d60b786eb0486014c0fa824522c23c4425c940f207a44546559580848b13a400084b9096a40ec787802f00a613842c5816d306e0ccca338a250bbe456c0c9983b031107d60fa84e12faa13a400085ef00a612e425a970b157a3da430186f51ee1090e274824504863b2c806953110a2211c25c8f8b281e042c4978fc2848717bc27480011d9254c442788e709d2000425c84b50dea5cdc55e900f0c06401a0fac4e12faa3cd20b7c5bb02de4f7c9568cbf05721bac2c591eb02b7026c25c92af191a27240ad8749271609040fa416f8b7605bc3758247049217bc12184e112621cfc256885b191a23f4617424789d2055c0668247048a208412791611ad205648ae424f80023594120915a849b12e4b2f92af04974e1c03693d4848f17bc018810b097232342849411294651ba120c4b9191a4abc04d9387130a37320b7c4e90b761bac0b7909b0482091c81384e900024092120cf9d00023e6a0b7c16f0482092681e84e9000240ea120c2430482014c25a97172e1623a44238c9309724254a078cb8848313a40008053096a5c5cb8588e9108e324c8268241211d090e7c584e900023e220b7c91b0486091c1249161227635a40b781590972457464684b517bd092648d84e9000247146b2816f09724abc64685090e92145425a888328fa456a123c0310bde5eda121c4e9048609167d880011f65090e0b1804b096a090c8068ce102b212e48048bdf0925090e274800119ba12e49578c8d0a121d2428a888328fa401a120c4b90a5e4abc64689c90c8a14540d5423fac4e08f603485330a5e1e1a077c2c101dd08de274823684730ae40bc94508257055c09542378002474211ad6b52ac2527cbb8864b253a095a116c6df045a08ce37591d0845b13a400091d28457033401f857102a22fac9b3939303ba4b22112c6330009087e098802a83ef13740fb4219a9ca3cc210bc2ab0505051e31b814680fb18d4a264013842e0004009807c842f4f8cad982170432087c8fc89a323023d0401d807d29ca347c905421f8dd6085a10cc2170df601f210bd1b123b21bc403e40e98ae203349d1930b0b36039407492cf06f622f410f9572841f1294b57849a840b18c42cf41ffa72e126203ed4e500f907f626a81fb84024bda03ed5b300f907de270982e80fb544c03e8001098e0474979808f2ece5aaa03ec07d2a2600040fd8d2b2a261a7c0fd81a90982047430d898f000207fc10787af03ee073469781fd0c5a081428485130a3650c435c829f050647dc82f8fd9288a4332107c1fb0002083c36f91fa841f) (ReplayFast.packedGroup 6 0x5adc0908c070956151c2a093d91066587c564896111ce23b428695ad1122470c8498b1d20710b7613580ef09620bcc17a423584e216ec683806918ce33dc08480190dd609ac07784b10dbe098c16588e711a24f8482e40efaac20b7c67b823522ee03bc36f977127aa55dc38f983505b903be034861101de09ba11ac2e900920ae411a42e9acc212c436f9157233e422c0858d21125d0ad68ae89e7212109c615a82710dd613a40008fd084e30ba427482b50002042400c84b109c2014c3758271034626fcaf5819305aa0bb45e482f513ce5c2c84742f5a07631fc8ad42ed89620bb4179c9e720b50bb637a916284e313a400084b105da09c45e6904d18fe4682176c29d09622f34826941d216a1bd464042e9856a042400c8fcf09d200043758bcd053a4672170c4e1096218dc94a80f3119e234c93a88e92fc50b4627080350962234c46888e93002076215ac2b50dbe3f4a15ac01902120b4415a42dd896245844f3909484e300d425882b90162330c45c93e1211e09c481242d1806a12c437586df05a20b0405888b927c23362168cbcd053a469a15ac01902121bac8f080b1056a2f348b7410989d2006408482d109620004b5a80d885a30424b5a84e905ba0064084800109620b443758f0f13ce3b8216ec4e90212000400c84b105ba0b443758f692e6e239c46893e11dc10b76084801905a213a400084b10dd63b242708053283a14bc0d18ef9137e064c3478f710bda5eac77042d189d2042400086eb1ec5042600c810904d61b7c25893f320b90b2eb9b82838dea495a137c6df23d509ae36f91e282130064797810909623c044f38ed28213006408484b10dbe5f3c491819320dd098e1ad835d0c36090e3b393d8845b560c17a410980321b7c11691e31fa612c488191250dea47b427084b100a6068c54682d500aa0a7c01a847305060c5c084827511a2163ca4b4237a7e6413a06ec0dd2c5508b636f86eb003212c47b28ecb1ede2f34791822d1e22279c771422d8576194401a8ecb00a612c40d186f5137e57ac7b9819305aa11cc30d8109062e234413a848b2b7a18b4423953d11d22694b9b8f6a83072f34790410980a6211442d95bd303657aa00cc01904de0064656406d83065d82013c237021100660138e73004e01b400c804b0c4e39da00cc02700da16ec00c96b509d2000473b822d1c06090cb6684e109d200043758e391cba26dc25c86270a321e646cd884d002e3ab446d84a5094e17a40ce86f50a4619542e28eb5295215b4a44422d89d200041658e76803316ec013806d1cee098c25c86270f32005c00c8a0103be08b473d4263804e1b5473e402d8136554c4c285f90d32277cb26402789d200b4000802700da08cc02586eb0c4e13a400091e083c7012c25c8187255e2724131402d804e00b404d806d00d2558416f80af239a567c9b881e305d22cd485f9053223652048e741e3805a009c05782d0805b009c036802d05ba0b8436f8ff1245a41e4270952b00624514135810b03c50ba6a9591d085c300b48e642dd805a0b4636c91d2846f05ec2be86130a5e17e4942957b1f0a536ca694109813614bc2bb8c5913ca02fc26d89c1087a1d5c0e3836d2d6d00b6084804b0c4e00b2084c04b0c4e0422016d3df23c1009e01396b50059024e3f587f117f500b6013802d0dd608da016c02d004e01b42dd82e10a3213a416e800109721e646cd8627267a005c25386552952024c3758fb1200e3e2425a97d0812713a400086eb05a2125c049975119e25be4172c19530b50b4625a971505a10b8616e8fcf09d2000402986eb22aa12d49fb908885bb0b7430784e9000212e43cc86270eaa4cf44e492c1002e006425384a50caa4d2429994a9176a4c0c08f959b09aa606216ec4e900021bac8f042d180a613a40008729092e5032016c02700da3cacb5a84e91e5e00041688d9b0c4e00b43758ec91ed23c3c77084b518510b4627485bb1e5e0004165c62709721e643078017009a1d544e484a7258219549a48bb5022e566c9a142c998de3124b3d9776851f060c379428b813a15dc63984db0d2a17e429789df2ca22672135c193033a279491440bf8bf25ae2013c0270dbe474a013c02700da02fa122c4cb09ba41744dd90fa845b18fcb2a413ba7ae103a05fc13b017d084e36a8f34827312e409c40bf8b760424b948cf704264784034809d09d212e460396270a6614b413984db045a09ac125865709224cdc29e853906b24f6409e80be845b027425c8cf72c4e14b413984db0a66301c8a1822d1245084eb94824482131b648f1402780da009c0848d9b1f9d04266cd82130b76014c0b8911f0212415a109cd9b1e5d009e03685bb0dd6009c109828f0c4e12e43cc933d002e0a2c16441df8ebe077a14dc1830c1e0a6a164c6df1bd90a2e306828b29390a3eba689110c7e189c25c8a01139250c2109c2130dbe4932141c2c909d9084e10986df0dea4942109c4b92cae2d4c23487b10c721a5c5af93c1297a280424940278506189c25c8799005a01345008027238a084c1688851108e0b2c64a8ac084271b7c7b7402783ee0a3c2ef860d04260aa438a82ad004d0b469348a3f02d64132165c6df20190b26474884711ca49d40179820858f1b7c37a9010858b1b7c76542a98dbe3f02141d1e10972503c79782b50506014c1548fd710a2))) (q (ReplayFast.packedGroup 6 0x1304914947303ae41e20ecc17726ae2ec20e8c1fd0f5a20a20dac57d0369038e0f4888b01c5072e39c800e836f0cd460b41b582f616ca0d9c04317a5068e47e931a827f27dc32a80630976077c252809b255e323432281b3027e06d2047c4e9011e09a40d1408f801e13a40d18001011e021402e4183a9ca423a047c00f00c612ec2528523011e06dc0c1816729da072a0c1c1a303061bac27480012245072e00781a30dd613a400097be836f1bac27481a30002003c9a691e0825b14cc0e5408f801e13a409680850346000402381b7011e583c3758f63197a3b2404b84e100c6539402d8cfd1ed2148c2998f0f0ade31140ce890d2d4e218400695cd0dea459416a8f710d0e1b3c3ea81cb92560452047c00f098e072c14e828d030606dc0238f2f29ca016c04795790a8a4294290819105f1072e00784e90346000402384c714122eaa0dbd34d001d068e06a800e83074f8c007414789764abcbd88c8c8287539400741358afe0802080c2810201047e16b91ea820300c43a040ddaa3639e2007c6eb001e037207cc47b10e503ce0008fd2801f1be400740ef895e279a070c1c10191037673d86df04ad006ea908d232ff20c6c3608208803306742f488172e3a0a7c473801b0d49003e00780188037325c0b287bb2359003e007801a8093070494280690a5e050c064401b89d200046564019af06003e00c85bb01de003c024801a80ab15dc02a8c52816b1ebca1d860d0d7234a45eb85af0c463762055c57d02f6538c67985b28093567c04e96b500d255844918d1b26e20b7c05582c12a5602cc02481cb0202496c9ea86c71b7a136a055c0ab03a6558416f959f26e201a468d89232d6a12c402481cb01f2040492d93d50dbe5ba4318905d0216284a055d56105be01a468d8cf72d6a02ac0c09609022e183c187820c8157448c36c91248093558416f8069013a2cd200dc00f01de00642dd801b016a0124274800101ba03cc36f8c4d01c213a400084b10156587c14f88e7021f325c42787bb1b2e55f207ac84f11a255f424581650c5a24448e440f389d2000407984df01c313748f440dd81ba13a400082a881bb012405a8cf709d20004380862d03a20dd205ac04909d2000404e80dd016a03d4070912509d2000402480dd016a027407a80e10dc6449a070d7cf1a0e248c236811f0c1e064c10681492afa213c47386df048a587c07091ec816b13a400080b501e6137c26e915c81e71ebc25887510bbe587c4d080aa81bb13a40008049055213a405a84e9017f000436f8f10816b01a467b80011a0e319c13140558bf22f9c2958f8528610126274800119ee0a2a00dc00f0dd65ad4137400f81de006425885bb001e015400d80bf058203cc05a80492da64eb4b6881491ef6042c06e81d12e3a17a4a40862d11da3e4ca1d88911dde3e7a06ec4e90002336c8048a0b0dc6402a05ac0f3058200d425880dd2e3a239c474807b11a2211c2448c470a12043c085948128b2002409a817b2a7202d45779842826b3e348d48f92821f13a400086df1f1503cea958fa2817f006c02ec6eb1fa1006e02a800f01de00642588053017e0174b85905900a612c4b8582c1006a042ca5a952d01e6177c2f9862d0cd650ec00d90fc80bb0b04a95805d00924eb4b688149213607cc816405d858254ac258902d00ba006c6238c4911a6177c474961680bb54ac02e909b179a44445e79168817f014c02a800f01de006425880bf2e16043c15c86eb179a4682087c05309625c2c08780492da204d4a5a86eb21f104d602984b12e161bac847410f80a612c4b858035021e042c13294b52a5a21142ef88d109121424b2690f905c242ca087c05309625c2c84782e1209502fe02a800f01de006408782b9026a0ae415e80350962060416881130c1e122428485b70f0a02fc0a391c5030642d45e791a08307471419a894502aa431a0a3c2b9057a4a548b490a7179e45c2087c0ef001e0154b04810f028e01249d696d10292426c06688210dd6456a0a3c01901de003cb0481358dd62f34889410f8dd640ea00dc57d02f65b4400d814128c6064c2d985df2a3d02fe3758ca680ab16ec00c80ef001e01542bb809b0bf2043c7c2802d0bf215dc4d294cf046202fa087c02700ab54acacf8181198e17fc284967711a20154084821f1fa504260c08929198e1d142ff85770136554c7c281fb122d015601a84e103b1003e0778019096213a42dd810f0212036400081f7001e015406e86df1f665c742f488e7102e213c14f957d192e05943dd8fe681bb13a400086df201101562748001006a12c40298055053e22e4244848b0c5a50ec09a970b0dbe06dc81e80dd2c9d04d627480010dbe0a0a007c4e90962036400081f703f20b1c25880d909d200040fb81f9179a04d411d860f0dbe003c8d590b7105e15f4beb88e6826b12c427480d900021b7c8f4410989d204243758134824309fc1578335028d0426077801909d216ecac3869f00021b7c0848cc114160aa2087c0ef003212c4274812101b200042fe810f058d048637584e9024204d67648001058904860778019021f014c27081a3021d04260c18001179a3c8a077c2712d6a1bac0848271003216ec11a826b01de12c416e812109be137415a4121858202cc49181932ac20b7c0348d1b19ee026c240822702f206f409a84db0d0e) (q (ReplayFast.packedGroup 6 0x3c56d4389801e35421c1c00f1b0d0e060078d5686ff003c1f1437d801e34e21bdc00f1a690de60078c8886ef003c9204375801e322a1b7c00f1a750db60078dda86cf003c6ea4365801e46fa1b1c00f1eb90d760078f5a86b3003c6eb4355801e453a1a9c00f1bb90d460078e0a869f003c7844347801e3bca1a2c00f1bc50d0600785f6867f003c74f433b801e465219cc00f23b10cde007923a8667003c9214331801e4532197c00f21010ca60079200864f003c8f94321801e480a18cc00f23f90c4e0078f568623003c91a430f801e374a186c00f24710c2e00792328613003c7ac4307801e452a182c00f1d390c0e0078e908603003c90d42ff801e485a17ec00f24310bee007921e85f3003c89e42f5801e41ca179c00f1a050bc6007905485db003c83f42e9801e420a172c00f20f90b860078e3285bb003c76d42d1801e4212165c00f1a090b1e0079034858b003c67f42b5801e4182157c00f24390aa6007923c8517003c7504289801e48da141c00f248909c600791fe84df003c895426b801e4542134c00f2291098e0078d9284b3003c86e4257801e407a12ac00f218109160078f968477003c8764237801e43ba11ac00f215d08ce00790ea8463003c874422d801e43c2115c00f1c8d089e00790ce843f003c73a4207801e3632100c00f236107ee00791d483f3003c8e541f7801e475a0ebc00f23b9072e007911c8393003c7e641b7801e476a0d9c00f1b2106be0078e9a8353003c72b4143801e461a090c00f2325043e007919881eb003c88640f3801e45b2077c00f232102fe0079046811f003c78d405d801e465a01dc00f196100e6259812080333cb4007c6f9001e0064042825880331b7c00c84e901e6017200cc6f900761b7c01c84e900ba0004007808f00c653942609473020e03bc00c81af1b8655f4428885311a62234a3d82068033023c077800f29ca00ec36f84e109d2017400080bf241a12bc00c40bf80ba023c077800f007213a4a7286df0d3e06a400082bb016a313425780bf148d03be01d86df007213a402e800103ad023e36f800f00c6130407784e900ba0004047800e81df00e493d800e817f00ec36f84e900ba0004087408f802644ca01dc6f90072017405886df007213a402e8001011e003c7a18f53057612bc01d8f1129ca13047b58ee30e22279c3168f652876017415d800f051a13a4000970104aa192c178865e8077003c4d180398df213a402e814301ea00e436f80bf0002460c077920c807302fc01c803b16d603d201dc6df017e13a402e800101ea050c01d919f249203be25780ee807713a4047805d0286007c07a80390dbe02fc27081b3095e00ea0d9c4e900ba00042ef84eb0ea2313207ac6df00ba13a4000808f23a500ee01d805d0ed213b414f88e7192e1ebc07a4039801e0174ad186df09d200040478f531e46050c7b58039001e0174ad186df09d200040478143003e3dcc7b58f53198202fc34f81a90e0218b40e441af89d2017400085ef0bd2492205fc0bf09d201740008a92817f02fc0d781b3036e1b7c01d84e9001e004c02e8001095e1bd431a8c0928b6234c0a488e91a1e4944a7282ca803711cc00d41b789d2017400084af0dbe072a0d9c1af011e13a400780b700ba000436f8dcb0dea13040db9230835f13a4007801309c206bc01d81f72eca06ca0fbc4e900ba000438a84af03f106be02e808f09d2003c00980010dbe1bd491884730f5e185441681af1052484449b8391009d072e11b919e836f072c9c041b39932183c274800f002611ccbfc94e5036d02fe0fb805d001e02fcad186df036502fe27480bf00b907de007805d09d2004cad1800122e5072e00784e900260a2408e805d2b461a7c0d480010c36390c687822d26ae33bc0c741b7811e13a4007801300ba1a7c0d480010e0211cc7218a4918d506ce274805d00021be48994183866a33ea02ec6f90dd646dc0e581b7001e13a40fb8cc90dd601740c18fe109c25394833920b02be17a4c37418380ba003c27481f71992134a02ec1f7095e1bac02e9181036e003c27481f719923f84a72920b01df18d4388405d836e003c27481f719921bac047805d01de3b240d98f89188214347cd8fef045503be02e86eb001e01bc077820100862f4c6208c85204a060c49841c9895e1c42077c05d03ee003c100804317a6310425781f70dd6003c4f390f529ca5784923405d81de003c2748cc900b903be0778183895e07da077c0ef03065c5c47388d103f503be0c180ef03ed060e00784e919921bac0e48f89039207dc375800f09c207ec0c188d30bd212bca7e41c98dd6003c2748cc91fa207dc10084af001e1bac8e281c9233a0cd42608bf715150726007804303a613a466486eb29c6539426081c905ca2902100c1f7095e1bac00781f729ca3da4a8b871083673b240d9900083f707dc37585f5209906de00784e903ee33240fd84d303f6072c0fd800f09d207dc66486eb036e087c0218bd3057a310410091550cee426c81d8fb10292033428694e52956456a10fc00f03ee1bac78797651ec612bc37a8f711c86343c0c981751dc2302c77c41b7801e561cad986eb238a07dc047800f2226130423f8da317ee40ec25781b68403010cb4e41fb8dd6003c2748013226107de047823283e74ad4548882a83af003c031808f29ca) (ReplayFast.packedGroup 6 0x12b4a6386170dd2457a0f9c4b304d906e627281150072002c01a8097037214342b784f309ea18c425685df077a1a84b3641b9806a13cc25684f51852186488f411585e206e401c800b022a01d41f586a303f506e617881f70016612c08a803900160054100925d0966235494b81fb0a1a06e40f9894306ca08641a3822d02fe085a10cc1750032075c10bc2bd0c36006a0f9c1a11815045601c800b022a0c1cbbe830a822b04540054039ace20bc401c800b3096053c096807504e21394307925d0966517446881490795053e029814389664fda096d63d04dd00e6005984b0071046e0c09874807359c4178800b04020064acf829d06ca00e40794115806a12cc61481ca821312cc61440fda9e6099206fcdbb2c9a1a6c65a407d8c0a06040848cb318a501de3e986cf149a604c95a876704b9010e53e91ce80570c2ca6682308053308c12a400b808639cc06f8043005601dc0058e391cd201f4753400b8056037c0218077001638ac3188029056226c473b40299cc600a4733400b801601dc015804301be12f403a80fd1c52389c71a83cf2a9a2134284951b1c6e14bc30089152bc6158c035839d024503f6021802b001601dc06f80fd056218dc4d882a281fb045473340dface2002a021c8dd001500a628682168017087c015807700860c0417a814329ca0bf40058013064e0be41ea811a8017539417e82f50602050c158944504b2016c29985230c6613042e9806307ca11fc00582f9023a4e049c8892b26ae037cba78e4305fe0d9401482fa8017511412c815f14fa610400582ff165e0d940be8a2c8087010c19c40df81425d941b28bf7055a053a021c07708fe00ac0218631014203cc15882ce808701dc015805b0a6614b42918a0929ca130403183e505ee01d42dd80df05da0b1cc2082e500861ba416840df85ee16ec02d85330a5a2824260806307ca037c0218631289a07ea06fc075230a072c03a94e50c6226dc0af8855109a4eec44d927501e60ac40fb83f328da037c005822e80871d5430692b52d862cf2015d4d100ee087c0fc847f0056130400c875500c6010c940408b874e0eba015c05b0a66148c26096ab0eaa2824a72806307ca0e44015835d065e0cdc19d80432b66139431a812d2aba022c198853f0a9607cc19985eb1a2e313c11d850d28aa0c42015c631043213043aa8a09043600acad9801880570e4400c896500b614cc26096ab0eaa2824a72806307ca010c096802b2aba022c07e854b188207cc1b2813d0f860fb462d421989821d54504821b0c62259402d80630032010ca2a849a829f0b4c19a8be480ef01dc0a78e7b0dda39ba0a7c3ef029e0864c2389e129ca148c25f91cf22366104b3891cc84330fbc0a780770432416c4f094e5097e59c48f091e70606448a1eac00b14f90866376984713c2539429184bf04320f548329841205d0f56050850d07aa445a10cd6712365053e1f78219029e39ccb838e51097a22b471583031cf1053e03b83ef0432380cb8384bd2cfe39dc25e966913925b4c1e48e6f1cf239c473f8e511c7e22942f5814e84330fec10c967d1e55086625f967d13c23c0410c83031da50feeb3e83f7ace23cba1f7c0772a250c0ea8d937e80ef01dc25e96bf00ee3504739830307de01dc6a08e2b0a1a350408a8e5d275622b4756430380ee3504151c4bd2ce639da03bc3ef054601dc19f830305c20456318944c80ef162c17b85bb016e0114031828d07ca1304a7295791412016c03b81150eaa5aaca3985230a6615140f9813d07f60fdc17843fb85f2610417e43f781b219eca2642a387de087ca72806307ca0a3402282f70b761304abc8a0900b601dc08a87552d5651cc29685330a8a041c29f81f303ee07ec17b85bb07e60b1c17a82d1307a015c12b82a306c90fce0e581d702be26dc0ce85eb11e10fbe1f78d41053a380a1f7c739043d0a8e3d39030811b0a8c046822887db1e2c3c7830c87d70bf4c25827087d307e4c25820087cf18c4319814287c74cfc10f43b5876a08321f0d12d1cb2612c8aa4369a25a39645d2805306d10f7e0298f2886d30a04a0541c78aee3e14b1f85d70fb61b141b481c687bb0a0402980352e5e56f484b915a87b7219ca3743d9860a0bb41ff823287af1dcc06d426d84da23ba1d4c44507510f5679393ab23690f4e5bf895487a305440b38346874f06541d343a385ae1f341d143cfab4e5604718438f82be0e3a1e6c5850b0e5a3ca9e434ba8560d2c3a69636854b51dc4df40998132216ca8c40e7854a039a153c2a718950f2e017934481d3055c07440a78136029a06dc04d01b50efe15683be81d71f9c075402daf9a00b20aecc7d02b90eee38d83ba87935f34312413f996e04fa07dc35b01f50da61b48b2c878713cc00041ab939206aa1dfc037139503ae35f80ea877b120445a43bb8e262e6a1dbc48109ce025c34483b680c336c403043b7adbe53d218cc6e106310ed60838193005e54a21d7c8a5060d0eb619c807503f10eae1a587470e9a4f3a1d4c3b903a6065451d8a5d15090e9e0ce8232854309ec9bb84450542229a071c195019a038a0d8d4cb1b7d003e00781b081a7003c06943a5801e38121cfc00f20d50e6e0078e008733003c8654397801e38ea191c00f06450e560078b588727003c9864391801e16f21c7c00f113d0e360078d108717)))) (q (q (ReplayFast.packedGroup 6 0x15bc01b805e80c327241fe972302ea01dc12381290c8a18f403040db88e6186c25c8249167901de15b846701fe0cf4322825b1a5901aec3993572631016e13f82248073002c0018cbf003100860058003001f5c8c0fd40038016003cc1681cb00720084000800f0016000c11d81951b360c445ca832e800700e40d1800300420aacb6b884d24e249d4102821f04aa014c26682f08007008401c8003001e002c1138195029a04ac15a4039800600040078039065214bc63186f7066500e6007800300721bc40eb852f18c500e62978c630dd246ea010c00f001660b40e580010042003c005803900b601ac25c9387191a37bc957406b80164dec2c596c70315016e01c80b7040a00842c5800f00160d1c1e8965f032a01ac081403980060004010858b001e002c04f8019187e4ab44c28365059a036c0f1832b065a0d5c1b08475009d0086007800b305a003c005813f06260d9c18782408007002c007982d0396016c005800f305a00040108003035e0ce4050858b031a60b41c6894b06ca0004159878f0355000e005800f305a000419c800f00b600840d78205007206bc00583fd0332000c30181350fa611a461588290f5a27ec0fe80770a62572a001c003001660b40eb4199801660b412b4039801e016c01080a1016e002cc1681670b1616e401b89b7031221444298847111a4a5c0e38193032a066c0cc837d06f608ac029810b0a5e01cc3478a2904f200e411641c78142162c0c48167172a285c11589c102160d3450640038ae2059c2f887892fa64ee447d800324e260a20d7c00b305a366c0fd412b806e241426581ae8043002c007982d00020ce402d812b0016003cc16802106ca0acc3c781670b1602840c8982d013e00040d5ca1b14660f5c169402180b604ac0b3800f0b06002cc16800107fa53940e3833f06da014c017953103562144429832f0666211c446810b0be207ac039819304ea597c01083f0838f002c1fe81c706be0dac12f41c780160ff40d5982d301106ae30187d308d207440d541af84a2519a095c05b0016003cc1681c706ca0004102812b06220acc0d78fd710a2211c017805305ca4fdc085868100e50816a72800e838f003c005982d03f6160c2fc817d2599016e005800f305a072c0d1805b0032002c2c58ca282070d4416e81890216283450b89c10245016e0d1800b001e040c00c8c3f06ca05a42c18001038e1d7c1b6837505963f1c7c28c630326177c02d8344838f002c1fe82408207002c2638001001e040c00c41ab838e318a0d1c1fb027f003c095cd9b0015040e14e889c81eb14e4b3740e79c6e093c725405999220162007c00f2e5a002a02dc10b24f20a9444484cb0345016605d8ea6801f072c0fb800f00b20bc40ce84e502be4e7c10f40598396016400781f70016131cc22805a80b3002c9a681fa801f0814005813f0356003c163830704d20164095909a80b3026c02581870972323428e89c91aba4be4134800106620b1c61f81e3077636c41b280f50696114c32a878f066a30643338c20801f002c25c8c8d0a1201bc00783d9050e216c47e887700561794148941104ad00ae01582e4801f002c25c8c8d0a3a000461f8365001e0164176833706b21e3c0f183bb0696048422996a0801f002c25c8c8d0a120b94187830b021605840f19733001e039a02cc1690522040c19782f3058a01620d5c2dd069e0c241488312827f081400584b9027e0d440d48379060a06bc170804b191a4abc0b184e5033a061c284851d277a23ec93888db06fe0e1429181aa827f00040058a09003204fc698415182a2095a102c00b269a12e499e971b011e0b741a78351061209fc08580532e66216411440ed8f7603b20f9c9e10025071e2988076837311ec1cb8a708287000419c4115a9ca087a084c035096657e414091b681fb49741ae40df85760f32018c035021100b68439037307a4082005c00b000212f41e1400b801600b445681f8801700b4829800b2e0e00c203ec3b5041100c601681f88017002c01691cf03f200c427984ad1852446a038c1132b3e09645e78364807317c4a6f81ef00e21f3a016c02d115a00e2016c02d20b600e4016800b2e0e014c03e80fd01be050c8ad40df80a601bc05b8a7d09664fcc06c967106d101f608a807d22b637cc6fa84b3296a531c87c92470c16037a03ec1b9038e14349e4807c838f00d4037810907c106e630584b3006a30a46b18d652262037c1ee909a822b13cc14e84ad2ce213d430b847f0a9a156408a915b298e491a08ac035185245546d191630a1a31443fe859481fb00d47b481091e1d01f68988291241500e619c802d80720bc403e800b005a03f403a8631289a55a40f940fd801600b4029984b096658f49fb911680fb002c016807d00ea0fa203ec053309612cc9fb812c805b00b401cc8ad007100b601c800b005a14bc5ae807d283a12ccc2580fd044e15c40ab8c0b040a064c3c4868f237503f600a858b0dd232043028221068e0dbc11681170fa611cc691869d02fe4b6a03ec4b3298e072a016c02d03f618142bb8f853096005403e8018805b00b42598114805b02dc259802d01fa0d3a016c5f90aee3e142978c53005a071a08ac0fd04d100e601c9059007204540059707006a13cc31884ad0916233c93a9733205900e60058039022a06e48ef970709e6) (q (ReplayFast.packedGroup 6 0x87c4db8853111a01840af85bb0006003c10081f703f60afc0ce8c49016a1eec0be97770bbe075c465854f169607b2007c0450a1a003a03ac22b29ca08ca031c047043e26dc429929700c61304a7281df03ee4c0400280f303f651cc505810707e5011e0238045808a07e2023c053000a12cc9fb81ca808b00140e5804500ea011410f84c7008e124c28481fb001f4eac0074075a69a087a022c003000a00dc0298075008a02240af810b013e0174190827b0119027e03a8201000a01d4044810b00a600dc943885d108e4c4a044c00306aa09bc03bc4e7074501160228005281e12b4b2281ca80eb00140e5949105ee16ec002804503965ccc0b781f6808b0ce436a8050803b00140e5400fa9ca07da005c5152cc9001602281d300160b5c2dd82d905b6139c00797070006007402980370402081c0d980750daa03cc19c827f02de07dc93782552e4607ec0b69581273e21440028193108e0d9403982bf08ce05d4083810d04c20a649ba88c903ae113c3e58b5480eb003cba9970700c31b5419c400590a2219c4238855113609fc156833525220efc00284ad1079003eb8381f9001e011400e84b327e65c1c0fd860f00c254ec62485092b760d92030c01d09664fccb8381fb09ce054c12a939f24de064c4f281f6808b5c1c028400f80165c1c001801d00a6003c1bb82af00ea5cbc190400fae0e028416b806109ce5c1c00e803706520c9c044925d0c6212cc30788d12d0e4d12005c01d0016139cb83800f008a07e2007c01d0016139c49c885b109e5604b8380370146003c0a9400b80ee5c1c001801d06ee1bb419080750016027c9379419046e216cb91884f2b020a2204fd70700ea002c00182a906a605c2005c00b055d01deb83801d00a6000403b85bb013e029c426885124ea234c05c941903260aa44f281710512069415740a7ae0e0004ac08289015a0d94b1887d9055e4d4402e409fae0e0074273893910b6213cac081fb003a139c49c885b109e5c1c01b80ad2c220d9203bc01d013e12b4080809f095a5c1c000801d006e0a04ade80bd108a0aa4427958100ee0a24bb18364813f5c1c00e809f014e4ddc42d884f00ee0d9406080adaec602b2060c2f72e0e0c62056d707003a183c624845102a655f412c926f05f9029e04f801d05ee5c1c00083d3006e0a2414080a7055249bc05e823709665c8c15740a7a70e2454a589552813f5c1c000801d00a605b4ac0884d24ea4a1ca0c835305520a040b7949709660aba047c481025d022625993f323650116259804480ef05ac1534045806e24e44b5885b109e2344c1c957c803b011410f80770002035400e81f880ef01dc36a8045067101de0228051800606da022c9e1003a186420f8e72803b5c1c10f81f3003a13049c0401d80ee01140a9801d13c20bdc2dd8075006e028413a80510112023c2608105064614341dc8635024e4d9c46788d524e221a494b80e904a9023e4f081fa8113027c1b24051851a278417b85bb090608d419d80ef00a211cc233810f06ca007c78a893480a327840778235023a0bdc2dd95ef095a04140908d250342177c2f19393041a043c3168158808b0474022846702ea080c17b85bb0982018c9c081df26ad011600e89e106ca0bdc2dd84c100c6539439c938103be09d49ab8e430712027c07781211a9a043a00ec08f095a2784bb2836502d65ed408e80a7008a008c00e8088808b2784bb2808f016e12b406c836502d65ed4053860f023a139c01b80ad0576011496c970104a60144316864112f2122c98c8315119e064c16a80c0815b0d940b597b501e5029e14680f2811f2784bb283650c1e047417b85bb27025fec0829391131e09d4047809f024208d41c49444811f0bdc2dd81d880ef023c03b409f8c6a0ab4056408f93c2120c00581b680ef120c0058e7c80db0ce4159801880d7084c1ae4061875a006202fc16302a1016e1fc941f031100860fc82f1126a0952001c00b000652e401040398986124c248856b002e4d24a9f402180020ce4005800300c2017c01c802105e25fdc036402180b600e40108003001601ac12a807705da0b841ef82e480ef002c001806b0072087c93781f680db51140fb406b8586004a02dc00b269a000c03580390a3201b41b282b3004201dc42a89192966183c04782f104aa0334426927124ea226cbb08149043e014c4fe819324fe1ba402d408f86ca0acc2bb8001009a4d740ff897509a2064c12a88f705e101ae005934d00720084035407792be3f5c170406b843e07dc12a926f05e10186192817080bf008412a403984fa0004001800b0072006402592bb2d3a0a749bd80a70c9e602201cc00b070e0084000803902b6006201cc00300164aec1848021068e06849a683510a32183c1c3800105ba12e43aa86270f324cf400b808f094e0a6c13f865526920d94a1594a90ad60cd42db81f12b362e02010c0012a26000ca0e800b0972000419c803900be5fdc00580030042186c23997f900c20ff4b918b3d0f0a087c02981fb07320294429929710a2211c42a889b01e607dc178863304fe15bc0b68005271e01ca030c3fd00d5016e168810f066a016a010c03900be0084bfb81f705e22a940eb405f80160ff40019723013e00044e4805f0c3611cc06d83d71679017e001803900165c8c000806106ca07ec0fb82f103ae) (ReplayFast.packedGroup 6 0x32fc0fc4015800e0024028800f064607dc097887d04aa43541784011853a00e2003c0390012001c24081f8800f0a1465f829d07160d2c07982f106ca1e3c2678011000e1a7c2c5833501ee26cc28480908013072c01280510052002400a4029805212e40148025255e000c0fa402980520bc401a822b2992096201ad4e5004b0bc4014808b06460144273802521364e8c43d887d10be00d44df81a8806b00a401c80510b16568c6518331011e0be2012c02901160c8c01c80510b1600d411993a310f621f442f8025060a568c6518337011e0bf201ac0290072162c2f28ca304aa34940fc40298396016401a82f10072568c02c802906ca01442738003012e07dc19c8047028e07e202cd4e505e201640e5821f299207e202cc0030499011e2b784810d12011a014c1cb00723104014803585e2087c14881f6801b143417840098012003427380350011015e00781f680270b5c9bb94e9288608ac00988a4801315c434484e7013204bc004887d3051011ea5d8f74808b1b8402840438ade07da01ac011273900a6178803729ca087c61f801c802b0ce402884e7006e00540e580351a7e5a04178821f02f2014c0144035805a03cc00a81cb00a202dc1b294e5043e00d41008395054100d6a72821f005a03cc01b93df179a07e2016c0b1006d0076bbe81f8802b00143038019001f00b430382010c0e003c12a80150c0e0bc200ac01d005a005430386050a1a00fc01a8365126a12b4021846d08b62724bf94043803a181c302850d007e00d41b28157019a15c40e985b90086082c08380e510c6219c93888ff26164e8cb4b859b033e0f041e3878d0682243c47a85b90a5e14a4607829d2d75010e00e802d002a181c302850d007e00d41b28935095a04140ab80cd0ae2120c0c981bb274621e4938886711f603942cd81070f0a1e344c7843113b65fca01ac157019a05fc2338209041a064c0838874805b007401a86ef0c0e000c01a801d096600b201ac2f703e6181c10f402d806a2914174401d803a60b400e802d00a21b6c133403980a21b84100402d800606dc0168037800a0062016c6e106724f7c100401dae0e07e2007c1732b3a31ea002c00f000a22b401b400f91ba00da002c0052e0e00da002c063008a00dc00e800f09ce0014016901920ca40bc08c819d273e418c0a481650c1615f42d991ad01d61ecc8dd402d807200b401b801d000a02dc021908f2076413408c90892fce5f8483b4043807200dc00e8057000a40b482081192e66415c42d97e711a249748294039800a4164007801d006e00b401c8053000a010c016805880871cc4426927528da40b201cc005280a1b54a5c9076805b003c00e8037005a00e402184c32d7e1afc0028b850a464164c31902c805b00dcb838037003a003c2738057008e06749cf802d2ce22f02016c057003a011c08c8073005a00dc0028c6920ad00b601b8045003a003c273802d2e0e431484d88a512ee4e7a016c063008a42ec02290c5057e00dc00e802f005a5afc67781e7095a0b54040402d808a007484d82870232216c42788d101da00b2039c00520a5018e370800e80b3001482d4057800a4162022c01d000a011442692752c264162023c005205900b601b801d001e139c002957d005a052430c8467096601f2022c01d005e3434002803920ad010e0029056807359c401bc00505e100ae2b795a0803b0014715400f80064174002c00f097a000c01596712cfe00e4007802b097a59fcb3880050006007401b8ea9034e3aba002c00f097a59fc00780452ce2010c001801d0216014c01b8005249254bc9fb88510966211c91480730f2e09fc8d140458086011c02291e6808f011400180050006010c00780472ce24922023c0030086003c023861724ad011e001801d008626dc429929710aa246400784bd02be1e24be994df09a214242869229092658d4026862d22ea1aaa022c8ad001d010e001805314fa007201cc005003a003c25e89b7109a037473b4005800a00740a780530085001600784bd170a0e840078b850a5e13142968523097a272400e815f000a02842499635002e54fc38b93d52ece0d6cbf686172c0a011408580390c7e02ec4e3818915f62bdc3418afc8073042c029800f2c0a12f424980172a7e0134b1a815f00724d242ef93fb008e1b54923404780a6042c01b952f27ee214442380730d062852022c00f097a58d44e49605008e3a9402280bb01cd011e27398411d56011c2f58422808f392436a8058808b3ab436b8eb0803b007400784bd000a59fc890401d803a003c0228005220a446c5c2804d01ea599a022c00f2ce2003c25e800509de177c7bc911e80572374007401d803a003c00288dd1ca100760029405223600140078b85003a426c937852f2241007600e800500ee1b540078b85005616ec25b89c909de14e429680bb2c6900ae0029122803b0014892400f800a072c028800f008e26dc10f884d29ca49d4c3081f6801f000c0db801d00c201144db8853252e003c015807500ae07ec98081f680af0d944db885110ce213493a815f0b7600dc2be820100c607dc19a805728da075c0048c832a1d01d60fb983d04a900ae0238114801f011c08a8045136e213493880610b76003c03a820100560afc05a81f7307a1b741164075936e214c94b8047049e4c0403a400f808e))) (q (ReplayFast.packedGroup 6 0xa2202ad7cf0069014ea688338809300d4042802103f20f9c0e5804909662afa024ca2d156207940f08add0ab6284a01fc03526c6534400282f70b76014c02c804f00b6012402b92b500aa00d415c8d7d007d015601a81f9010a00842ef8603006e016417b85bb256a01541b9876704465584abb87190fca20943c282f109661b541aa978d0511016e0578034806f0cc419b832f062215bc01b405999ee00d202ac035010a0b8c22e985880a700d4a68800500a60bdc2dd80850092015c02a92b505c60c7418d82b92579015e07d803480ab00d417b85bb256a0dcc3b3803310561dc402a96b500a1015601a941f1b3a073a029c7090e265fe44a78bd680a3090c1b9404fad6a00d200dc1c101920b9c00d404b8f1a1e248e24049806a01940de80c4804719a433f8afe802f248c01a4007806a001c0e1801d031206440e08583283e184402d8fc707ea005c01180c6808f0cbc36a82e8808b027401a4043ac7a0082020d735276d00fec29831e807307042ec89371b7d0086a68821e8027004c00e88ad0042072a013c58b003a009a010d4e5043e5ca40fc977d05e1004e4568012803b181cb3080128037507ca6585d8800f071468c40038162000c0e580f3006a0014003803903f2006c0fd8021095a5eb46d4401b85e200e4002825502aa001c19a803507720604b5e933f2a56087c100827b003e075c9508acf052e2c2a001c0390002001401f82010582074c1928007000607ec1c980b500aa0bc412a8001003a0174087801b02410076066801d1656218c938948d03ed00fe01c83a5003a111417b80050772074c003800303f600fc02088df06865aec52b8a1104f6042c05f4041807200140e98007000607ec17b8445074a00fc02087af0d62314c00f81d6808300e42228005077201041c98a23006a013c33789228083074c00e806f07720bdc9908293003a0bdc03782f107360eca01fc3b9037229c43d78343022204da002c007006a4d8c0028039077205ec2be803f19aa518a01fc035279e06d42a6967a807b33dc6d74007ae5a012c01a809b0002061c67b84b9191e09dc00340398072012cba483652e5a00e601c803d0cc20d9201ed671007353441b28cd7000b07ec00281ca806f058c53d4035a9a2004a019c7672ba100b603081b6805307ec38281f6803b00a410f400f82ca05a418940058026003c17882150009003e0fc82f10a1a003c00c974703ed003e0248002800b007410f400383f2003c00982f10006143406694ad000a087c9f792c700d2218c93893a30326032c016800105ce544a016c4ad0059001628680030b1600146648001193a00d41b14003846e000c00096b52a25003e12a86bf0066003c10f4035807e15c4abe89052b6221440ee83da806707e417884b3258d00c61738a07019254dc03281bf10c9000e00182448053004c014800f836e1b840078012805b5964154402980023322013c38f02c60b72012c025069e054c1634025804a0d1c0a582dc804b054c0a6825680371f2c27185eb2271004e00181c8801f0214100400d8daa0aa2003c069041d001602f823102960b92001c0030daa0032001c005000647a402880070bf213d2003c005000e477c4568012800b0014b38800e802b567c055400f800a185c007800d0006001c3749250801f001c8f286d70019001600980150396000c0db800f000a0094006801b09021394344933b28aa0952012c21f002a072c0078031003700146b081f8802b0014007804500260f8c00a801b257601c200dcd61064d0056002804500260f8c0298015001a000c240801b06425404113401b800a004c00a800f2b3e0d9412a800d0902139400181a102aa4f1434481b6802b0014006869f2a26001c08981fa800b001401b400f801e001c82b400face20bc2006d4d1006e003400783388027001c0fd400f800e07ec00d800f19ae0d92007c003036e003c100801b267e005400780130dca075a009c60f0f5e247ca848d2f0a12009442d8012804b01ec1788255007a060a009d37700260c1200dc1cb002a003c001821d03a619841b2801b0afa0eac012832105d24bec222833501f1009605b81d30cc2000c177839525f611ec1cb8a848037003c330801b06c9005600a818506ca05ec007801b816e000c17781b7072a08041d48254802b06040e5400faa56072c16082f70b76568c001800f05160ba405a803302160a0c0598003029206140bd8365046e0cd422480e2801f0bc4a2795a3030a05ec1b2801510b601ec007401589ce087c39f825480230dc41af812316d9003e10f8b2b04a90036007800d005a0ce2007c00d000a02c40078005053a001c05b8003002236149038e8902365f9c013913123f204249054011802a00448e24015ad8e0012008c00723c200448638005079212f44e44011800e4784001811f000a0a7408d8125016e000c17783a92245003eb3e8005800e00141fb400da9a203ca003d4d1000d0026239861b2a42006c0c79657052a1ec4b78813a800f00dc00380570011001e00380390012335c007944f02e60d94006804105e2143419a82550342393467d400f8072001c9ef81f8800f001c19c400d800e03cc0588338800f014404b8689000e004400a8483001e003409080bf294e233c1f39366801b003c021801500a200341db400f801e002200ac009002a) (q (ReplayFast.packedGroup 6 0x58a412a400b800e001412a803510a64a5c001800703f20254240884d0ae6236c27180c300b20bdc2dd800d010a0084017814d032e003cb2d868d019e03440d9801103ae002c01481fb0a16179404397728023138c3e585eb2f11002e17b85bb0e0218b4005400f829a0102006c035000622b40fc9659095a1ee419c80352cb212b4007800d0c6a03ca006c03500060214010802f0916236442b8013014601140a4800d295e09a2007c0352cb212b400180a1000a527c1e2862d004a516a006c045000602840028149004e0534a578230801700d400180852df60082001c00300161864b3780028017000c003c005006a08f45c140038006013c016400380060062002d4d1000a006401a800b000a53440038365001a0214010802f001e000400881f900aa05940518853111a00540c981c12c7a0ccc6ca8336802b00d44a0800e8023164c01a400f806a5f3c01a94d1001607e40038383010a0084017800506ca003c008804700aa042c224977d014658f400a8853111a07a40f7819313ca590a007c017006a003ca68800b0382007a007d4d1001a075a005c0352f9e011401a800b0afa0014a688007001a0bdc2dd8085001e00f40eb81cb27ba00841788019006a0d940b0810b089200041c495c510a622340f4819302720322007d4d1001a075c01a8045000e002c034800f05d6035c00682e72a0a36ec34d87e105ee53442dd8cf7019615f400283650da2189c3cc8211009a1efca15934925de0b4c036930301e2024c0a48132801f002c2be803a801700d40228017037e0034a6882f70b76001c002801b00020164005861f00460d9400784b90422035c0c8940f0a5a092c139849109b62b3c28e85870f8256da005c045006a07042c1800b1b7e136ca658039157609ca011c0350bbe04f42ec81c10361006e003800d0f8653441b28005003600c419983110f1a008a00dc035001a53442ef801b027900c601a94d1001a1b54018861f0382032417381b680635344006800706ca0fb4c13400f8702003c1a74023806a034c0c893270c3e04f45b7400580b6008c15c94d1000a001c1b2800d006600dc3e18030806f00d40039370806753440028338804700d49b194d1000a001c00680850042550495681f900460cc41998311065e12cc0259810804700d4011814929a24d8c95681f9000e0034aa083650c620fb40fd81d703960bc42f88b4880630fb423f83e715d1008e01a94d126c64ab40028007001a55043e18365275a4c9c23f83390c3e04f41f683e718b5001e01a8033001a0bdca6885bb010a008402c8069002e07040de8007000a567c057817904724d4c09e81f9006e11fc2308048800f534400c80352d6a001c011857d29a200ec01881f880770114313879909b601349274023806a0b24003c0a1004600ec01a858303820bdc2dd803f000e050201fc0350382076a01dd4d1001a00cc01f803b061a02a400a403f801a534413586dd06a900eea68800d006604f41788035010a0084a988853111a2aaa019c03529a200ca011d4d103f600d400680230382160c01d82e305be01a41a4969f29b100ee0708034804700d4a6880230067098c0ae4023a9a201440db81f903ee138c01a94d1010a00840e5821102ce248c29182f1032604c2008c00d29a20044141401580ae0c42008c6d50665003601a800d0c1a005400881ad02ee4de2008c035001a1834a688085006607e428c8011006a534401981f9001a008c3d5879f05ee16ec25c86130f3253e46034033806a003401187ab0f3e00fc17b94d10b7600cc01d806b0c261c9497b8655269d00ce01f8031806a02140188020804700d4a68800d0afa014c0fc860d007e0bdc2dd8085004200cc0348055008601ac16e80fd05ce0bac08588d9096603240ea812910960d3432c8b5d0a8e008c03c4043806a534401f800d0afa014c0fc8055010a0084021832f0966042c0af89b710a2211c5688078808700d4042804280ab00d4042802105ee0d3c096833080a71464a44403f801a0bdc2dd80b5039a1abc6dd4031ac7a014a006c03500ba534401f801929a2003402a81f90062014601a94d1010a0084028805f2a62214446993b301e5017ea6881ca80a353440fd4031806a00fc006803100aa014c15d82f729a216ec02c80df010a00840fc8051019206f40df9853062e432423783650702017c385808326a9017e1d88db903220512028c03505760bdca6885bb01be000417182df00a2196c94e87192cae0ec402f9853256a0c7a02fc035037a500a028c03505be0b8c0348223095614cc028405d83821872018c00d007e534401a8085004207e4b1e8018801b00d4018803f29a2017c25c805d001a5f24173805905ee16ec10887550192148c29981d5256a064c3b3801929a207eca6881f7006a5344bfb8085004200bc0528853252e213446d81cb0ade059c2f287950b8e1e14aef405f80ba0034a688142806300d402e800d00b20bdc2dd803080bb00d417b85bb035a11cc30d80672ff2082c68c8116801b0174a68805f0396534401f804700d626dc429888d067200d403480850042003402b85e52e3e49e202fc05905ee16ec02f80350972084429685390176124202fc045006a016402e82f70b7612e41088c070a6614b413980bb09b612444918587278206fc32b805080bb5ca401a40578daa) (ReplayFast.packedGroup 3 0x14d1000a00040014005836e1b8400284bd09e60012001c0032a2500161008003800e5c1c01a96b5006a001c00e82f70b76000c050800500d233dc49180fb18ce064c0db800d051e002c178825503ee07ec47b93f909c60a7c43b89070056075c00483392fee00d4006800705ee16ec03f400d806a001c00e892303260d941788003000a0e7c17b85bb1a0e09540fb80cd291621ec429846d00061f6481f80f3053e594a005c323061615d41184007800e072c0278007036e002c01a8005047d002e00386d50672001c02c82f70b7600340fc800f001607da007c003000a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok40122 : (runProg 6 (evenMask 217) (s40122,get4 s40122 0) p40122).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1.H1 := by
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
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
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
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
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
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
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
  have Z672 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z673 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z675 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z685 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z686 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z699 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z732 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z733 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z744 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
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
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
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
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z833 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z852 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z878 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z909 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z911 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z913 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z914 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z916 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z918 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z935 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z947 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z964 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z977 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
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
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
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
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1168 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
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
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1331 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.pinC 26 0 (by decide))
  have Z1361 := (m.pinC 26 1 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24] (by decide))
  have Z1363 := (m.upC 26 0 [27, 30] (by decide))
  have Z1367 := (m.upC 26 0 [24, 30] (by decide))
  have Z1369 := (m.upC 26 0 [24, 10] (by decide))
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
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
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
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1477 := (m.upC 28 1 [29, 30, 60] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1489 := (m.upC 28 1 [30, 12, 60] (by decide))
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
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1522 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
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
  have Z1616 := (m.upC 31 0 [30, 15, 63] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1625 := (m.upC 31 0 [27, 15, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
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
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1881 := (m.upC 36 0 [38, 4] (by decide))
  have Z1882 := (m.upC 36 0 [32, 44] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1902 := (m.upC 36 1 [44, 4] (by decide))
  have Z1903 := (m.upC 36 1 [52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2155 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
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
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2350 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2403 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2405 := (m.lowC 46 0 [47, 44, 42, 62, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2438 := (m.upC 47 0 [46, 45, 63] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2443 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2445 := (m.upC 47 0 [46, 63, 15] (by decide))
  have Z2449 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2451 := (m.upC 47 0 [45, 63, 15] (by decide))
  have Z2455 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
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
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2584 := (m.upC 49 1 [53, 57, 33] (by decide))
  have Z2585 := (m.upC 49 1 [53, 57, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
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
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2708 := (m.upC 52 0 [53, 60, 36] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2714 := (m.upC 52 0 [54, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2861 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2864 := (m.upC 55 0 [54, 51, 63] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2867 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2868 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2873 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2874 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2876 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2877 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2879 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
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
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3161 := (m.upC 61 0 [60, 63, 45] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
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
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3281 := (m.upC 63 0 [59, 55, 47] (by decide))
  have Z3282 := (m.upC 63 0 [59, 55, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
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
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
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
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3974 := (m.poolC true [7, 11] [4] 1 0 (by decide))
  have Z3978 := (m.poolC true [7, 13] [4] 1 0 (by decide))
  have Z3982 := (m.poolC true [7, 14] [4] 1 0 (by decide))
  have Z3983 := (m.poolC true [7, 14] [32] 0 0 (by decide))
  have Z3986 := (m.poolC true [7, 19] [4] 1 0 (by decide))
  have Z3990 := (m.poolC true [7, 21] [4] 1 0 (by decide))
  have Z3994 := (m.poolC true [7, 22] [4] 1 0 (by decide))
  have Z3998 := (m.poolC true [7, 25] [4] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 28] [4] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [4] 1 0 (by decide))
  have Z4010 := (m.poolC true [7, 35] [4] 1 0 (by decide))
  have Z4014 := (m.poolC true [7, 41] [4] 1 0 (by decide))
  have Z4021 := (m.poolC true [7, 47] [4] 0 0 (by decide))
  have Z4022 := (m.poolC true [7, 47] [4] 1 0 (by decide))
  have Z4026 := (m.poolC true [7, 49] [4] 1 0 (by decide))
  have Z4038 := (m.poolC true [7, 59] [4] 1 0 (by decide))
  have Z4042 := (m.poolC true [7, 61] [4] 1 0 (by decide))
  have Z4046 := (m.poolC true [7, 62] [4] 1 0 (by decide))
  have Z4062 := (m.poolC true [11, 21] [4] 1 0 (by decide))
  have Z4070 := (m.poolC true [11, 25] [4] 1 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [4] 1 0 (by decide))
  have Z4082 := (m.poolC true [11, 35] [4] 1 0 (by decide))
  have Z4090 := (m.poolC true [11, 42] [4] 1 0 (by decide))
  have Z4094 := (m.poolC true [11, 47] [4] 1 0 (by decide))
  have Z4098 := (m.poolC true [11, 49] [4] 1 0 (by decide))
  have Z4102 := (m.poolC true [11, 50] [4] 1 0 (by decide))
  have Z4110 := (m.poolC true [11, 59] [4] 1 0 (by decide))
  have Z4114 := (m.poolC true [11, 61] [4] 1 0 (by decide))
  have Z4126 := (m.poolC true [13, 19] [4] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [4] 1 0 (by decide))
  have Z4150 := (m.poolC true [13, 35] [4] 1 0 (by decide))
  have Z4154 := (m.poolC true [13, 41] [4] 1 0 (by decide))
  have Z4178 := (m.poolC true [13, 59] [4] 1 0 (by decide))
  have Z4182 := (m.poolC true [13, 61] [4] 1 0 (by decide))
  have Z4186 := (m.poolC true [13, 62] [4] 1 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [4] 1 0 (by decide))
  have Z4214 := (m.poolC true [14, 35] [4] 1 0 (by decide))
  have Z4222 := (m.poolC true [14, 42] [4] 1 0 (by decide))
  have Z4226 := (m.poolC true [14, 47] [4] 1 0 (by decide))
  have Z4234 := (m.poolC true [14, 50] [4] 1 0 (by decide))
  have Z4242 := (m.poolC true [14, 59] [4] 1 0 (by decide))
  have Z4246 := (m.poolC true [14, 61] [4] 1 0 (by decide))
  have Z4250 := (m.poolC true [14, 62] [4] 1 0 (by decide))
  have Z4254 := (m.poolC true [19, 21] [4] 1 0 (by decide))
  have Z4390 := (m.poolC true [22, 42] [4] 1 0 (by decide))
  have Z4410 := (m.poolC true [22, 59] [4] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [4] 1 0 (by decide))
  have Z4430 := (m.poolC true [25, 35] [4] 1 0 (by decide))
  have Z4438 := (m.poolC true [25, 42] [4] 1 0 (by decide))
  have Z4442 := (m.poolC true [25, 47] [4] 1 0 (by decide))
  have Z4446 := (m.poolC true [25, 49] [4] 1 0 (by decide))
  have Z4458 := (m.poolC true [25, 59] [4] 1 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [4] 1 0 (by decide))
  have Z4463 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4466 := (m.poolC true [25, 62] [4] 1 0 (by decide))
  have Z4470 := (m.poolC true [28, 31] [4] 1 0 (by decide))
  have Z4474 := (m.poolC true [28, 35] [4] 1 0 (by decide))
  have Z4482 := (m.poolC true [28, 42] [4] 1 0 (by decide))
  have Z4486 := (m.poolC true [28, 47] [4] 1 0 (by decide))
  have Z4502 := (m.poolC true [28, 59] [4] 1 0 (by decide))
  have Z4514 := (m.poolC true [31, 35] [4] 1 0 (by decide))
  have Z4518 := (m.poolC true [31, 41] [4] 1 0 (by decide))
  have Z4522 := (m.poolC true [31, 42] [4] 1 0 (by decide))
  have Z4526 := (m.poolC true [31, 47] [4] 1 0 (by decide))
  have Z4530 := (m.poolC true [31, 49] [4] 1 0 (by decide))
  have Z4542 := (m.poolC true [31, 59] [4] 1 0 (by decide))
  have Z4546 := (m.poolC true [31, 61] [4] 1 0 (by decide))
  have Z4550 := (m.poolC true [31, 62] [4] 1 0 (by decide))
  have Z4554 := (m.poolC true [35, 41] [4] 1 0 (by decide))
  have Z4558 := (m.poolC true [35, 42] [4] 1 0 (by decide))
  have Z4562 := (m.poolC true [35, 47] [4] 1 0 (by decide))
  have Z4566 := (m.poolC true [35, 49] [4] 1 0 (by decide))
  have Z4570 := (m.poolC true [35, 50] [4] 1 0 (by decide))
  have Z4578 := (m.poolC true [35, 59] [4] 1 0 (by decide))
  have Z4582 := (m.poolC true [35, 61] [4] 1 0 (by decide))
  have Z4586 := (m.poolC true [35, 62] [4] 1 0 (by decide))
  have Z4590 := (m.poolC true [41, 42] [4] 1 0 (by decide))
  have Z4594 := (m.poolC true [41, 47] [4] 1 0 (by decide))
  have Z4598 := (m.poolC true [41, 49] [4] 1 0 (by decide))
  have Z4610 := (m.poolC true [41, 59] [4] 1 0 (by decide))
  have Z4614 := (m.poolC true [41, 61] [4] 1 0 (by decide))
  have Z4618 := (m.poolC true [41, 62] [4] 1 0 (by decide))
  have Z4622 := (m.poolC true [42, 47] [4] 1 0 (by decide))
  have Z4626 := (m.poolC true [42, 49] [4] 1 0 (by decide))
  have Z4630 := (m.poolC true [42, 50] [4] 1 0 (by decide))
  have Z4638 := (m.poolC true [42, 59] [4] 1 0 (by decide))
  have Z4642 := (m.poolC true [42, 61] [4] 1 0 (by decide))
  have Z4646 := (m.poolC true [42, 62] [4] 1 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [4] 1 0 (by decide))
  have Z4662 := (m.poolC true [47, 59] [4] 1 0 (by decide))
  have Z4666 := (m.poolC true [47, 61] [4] 1 0 (by decide))
  have Z4669 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [4] 1 0 (by decide))
  have Z4682 := (m.poolC true [49, 59] [4] 1 0 (by decide))
  have Z4686 := (m.poolC true [49, 61] [4] 1 0 (by decide))
  have Z4698 := (m.poolC true [50, 59] [4] 1 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [4] 1 0 (by decide))
  have Z4726 := (m.poolC true [59, 62] [4] 1 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 49] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 49] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 50] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 49] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 50] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 49] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 25, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 50] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 28, 42] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 28, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 28, 50] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 50] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 50] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 41, 49] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 42, 49] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 42, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 47, 49] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 49, 50] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 49, 59] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 49, 61] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 49, 62] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 50, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 50, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 49, 61] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 50, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 49] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 49, 61] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 50, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 49, 61] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 50, 61] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5890 := (m.poolC false [12] [24, 58] 0 1 (by decide))
  have Z5894 := (m.poolC false [15] [24, 58] 0 1 (by decide))
  have Z5902 := (m.poolC false [20] [24, 58] 0 1 (by decide))
  have Z5910 := (m.poolC false [29] [24, 58] 0 1 (by decide))
  have Z5922 := (m.poolC false [39] [24, 58] 0 1 (by decide))
  have Z5930 := (m.poolC false [45] [24, 58] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [24] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [24] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [58] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [24] 1 0 (by decide))
  have Z5963 := (m.poolC false [3, 9] [58] 0 0 (by decide))
  have Z5966 := (m.poolC false [3, 12] [24] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [24] 1 0 (by decide))
  have Z5977 := (m.poolC false [3, 20] [24] 0 0 (by decide))
  have Z5978 := (m.poolC false [3, 20] [24] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 29] [24] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [24] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [58] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 39] [24] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [58] 0 1 (by decide))
  have Z6005 := (m.poolC false [3, 45] [24] 0 0 (by decide))
  have Z6006 := (m.poolC false [3, 45] [24] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 45] [58] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 46] [24] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 53] [24] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 53] [58] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 63] [24] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [58] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [24] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [24] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [58] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 12] [24] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 12] [58] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [58] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 20] [24] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 20] [58] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [24] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 39] [24] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [58] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 45] [24] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 45] [58] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 46] [24] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 46] [58] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 53] [24] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 53] [58] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 54] [24] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 54] [58] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 63] [24] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [58] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [24] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [24] 1 0 (by decide))
  have Z6117 := (m.poolC false [6, 20] [24] 0 0 (by decide))
  have Z6118 := (m.poolC false [6, 20] [24] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 23] [58] 0 1 (by decide))
  have Z6126 := (m.poolC false [6, 29] [24] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [24] 1 0 (by decide))
  have Z6138 := (m.poolC false [6, 39] [24] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 45] [24] 1 0 (by decide))
  have Z6150 := (m.poolC false [6, 46] [24] 1 0 (by decide))
  have Z6152 := (m.poolC false [6, 46] [58] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 53] [58] 0 1 (by decide))
  have Z6162 := (m.poolC false [6, 54] [24] 1 0 (by decide))
  have Z6164 := (m.poolC false [6, 54] [58] 0 1 (by decide))
  have Z6166 := (m.poolC false [6, 63] [24] 1 0 (by decide))
  have Z6168 := (m.poolC false [6, 63] [58] 0 1 (by decide))
  have Z6169 := (m.poolC false [9, 12] [24] 0 0 (by decide))
  have Z6170 := (m.poolC false [9, 12] [24] 1 0 (by decide))
  have Z6172 := (m.poolC false [9, 12] [58] 0 1 (by decide))
  have Z6173 := (m.poolC false [9, 15] [24] 0 0 (by decide))
  have Z6176 := (m.poolC false [9, 15] [58] 0 1 (by decide))
  have Z6181 := (m.poolC false [9, 20] [24] 0 0 (by decide))
  have Z6182 := (m.poolC false [9, 20] [24] 1 0 (by decide))
  have Z6185 := (m.poolC false [9, 23] [24] 0 0 (by decide))
  have Z6189 := (m.poolC false [9, 29] [24] 0 0 (by decide))
  have Z6190 := (m.poolC false [9, 29] [24] 1 0 (by decide))
  have Z6192 := (m.poolC false [9, 29] [58] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 33] [24] 1 0 (by decide))
  have Z6201 := (m.poolC false [9, 39] [24] 0 0 (by decide))
  have Z6202 := (m.poolC false [9, 39] [24] 1 0 (by decide))
  have Z6203 := (m.poolC false [9, 39] [58] 0 0 (by decide))
  have Z6204 := (m.poolC false [9, 39] [58] 0 1 (by decide))
  have Z6209 := (m.poolC false [9, 45] [24] 0 0 (by decide))
  have Z6210 := (m.poolC false [9, 45] [24] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 45] [58] 0 1 (by decide))
  have Z6214 := (m.poolC false [9, 46] [24] 1 0 (by decide))
  have Z6216 := (m.poolC false [9, 46] [58] 0 1 (by decide))
  have Z6221 := (m.poolC false [9, 53] [24] 0 0 (by decide))
  have Z6222 := (m.poolC false [9, 53] [24] 1 0 (by decide))
  have Z6223 := (m.poolC false [9, 53] [58] 0 0 (by decide))
  have Z6224 := (m.poolC false [9, 53] [58] 0 1 (by decide))
  have Z6229 := (m.poolC false [9, 63] [24] 0 0 (by decide))
  have Z6230 := (m.poolC false [9, 63] [24] 1 0 (by decide))
  have Z6232 := (m.poolC false [9, 63] [58] 0 1 (by decide))
  have Z6233 := (m.poolC false [12, 15] [24] 0 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [24] 1 0 (by decide))
  have Z6236 := (m.poolC false [12, 15] [58] 0 1 (by decide))
  have Z6237 := (m.poolC false [12, 17] [24] 0 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [24] 1 0 (by decide))
  have Z6241 := (m.poolC false [12, 20] [24] 0 0 (by decide))
  have Z6242 := (m.poolC false [12, 20] [24] 1 0 (by decide))
  have Z6245 := (m.poolC false [12, 23] [24] 0 0 (by decide))
  have Z6249 := (m.poolC false [12, 29] [24] 0 0 (by decide))
  have Z6250 := (m.poolC false [12, 29] [24] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 33] [24] 1 0 (by decide))
  have Z6261 := (m.poolC false [12, 39] [24] 0 0 (by decide))
  have Z6262 := (m.poolC false [12, 39] [24] 1 0 (by decide))
  have Z6263 := (m.poolC false [12, 39] [58] 0 0 (by decide))
  have Z6264 := (m.poolC false [12, 39] [58] 0 1 (by decide))
  have Z6269 := (m.poolC false [12, 45] [24] 0 0 (by decide))
  have Z6270 := (m.poolC false [12, 45] [24] 1 0 (by decide))
  have Z6273 := (m.poolC false [12, 46] [24] 0 0 (by decide))
  have Z6274 := (m.poolC false [12, 46] [24] 1 0 (by decide))
  have Z6276 := (m.poolC false [12, 46] [58] 0 1 (by decide))
  have Z6282 := (m.poolC false [12, 53] [24] 1 0 (by decide))
  have Z6289 := (m.poolC false [12, 63] [24] 0 0 (by decide))
  have Z6292 := (m.poolC false [12, 63] [58] 0 1 (by decide))
  have Z6293 := (m.poolC false [15, 17] [24] 0 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [58] 0 1 (by decide))
  have Z6297 := (m.poolC false [15, 20] [24] 0 0 (by decide))
  have Z6298 := (m.poolC false [15, 20] [24] 1 0 (by decide))
  have Z6300 := (m.poolC false [15, 20] [58] 0 1 (by decide))
  have Z6301 := (m.poolC false [15, 23] [24] 0 0 (by decide))
  have Z6305 := (m.poolC false [15, 29] [24] 0 0 (by decide))
  have Z6317 := (m.poolC false [15, 39] [24] 0 0 (by decide))
  have Z6318 := (m.poolC false [15, 39] [24] 1 0 (by decide))
  have Z6325 := (m.poolC false [15, 45] [24] 0 0 (by decide))
  have Z6326 := (m.poolC false [15, 45] [24] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 53] [24] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 53] [58] 0 1 (by decide))
  have Z6341 := (m.poolC false [15, 54] [24] 0 0 (by decide))
  have Z6344 := (m.poolC false [15, 54] [58] 0 1 (by decide))
  have Z6345 := (m.poolC false [15, 63] [24] 0 0 (by decide))
  have Z6349 := (m.poolC false [17, 20] [24] 0 0 (by decide))
  have Z6350 := (m.poolC false [17, 20] [24] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 23] [58] 0 1 (by decide))
  have Z6357 := (m.poolC false [17, 29] [24] 0 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [24] 1 0 (by decide))
  have Z6369 := (m.poolC false [17, 39] [24] 0 0 (by decide))
  have Z6370 := (m.poolC false [17, 39] [24] 1 0 (by decide))
  have Z6377 := (m.poolC false [17, 45] [24] 0 0 (by decide))
  have Z6381 := (m.poolC false [17, 46] [24] 0 0 (by decide))
  have Z6382 := (m.poolC false [17, 46] [24] 1 0 (by decide))
  have Z6397 := (m.poolC false [17, 63] [24] 0 0 (by decide))
  have Z6401 := (m.poolC false [20, 23] [24] 0 0 (by decide))
  have Z6402 := (m.poolC false [20, 23] [24] 1 0 (by decide))
  have Z6405 := (m.poolC false [20, 29] [24] 0 0 (by decide))
  have Z6406 := (m.poolC false [20, 29] [24] 1 0 (by decide))
  have Z6410 := (m.poolC false [20, 33] [24] 1 0 (by decide))
  have Z6417 := (m.poolC false [20, 39] [24] 0 0 (by decide))
  have Z6418 := (m.poolC false [20, 39] [24] 1 0 (by decide))
  have Z6419 := (m.poolC false [20, 39] [58] 0 0 (by decide))
  have Z6420 := (m.poolC false [20, 39] [58] 0 1 (by decide))
  have Z6425 := (m.poolC false [20, 45] [24] 0 0 (by decide))
  have Z6426 := (m.poolC false [20, 45] [24] 1 0 (by decide))
  have Z6429 := (m.poolC false [20, 46] [24] 0 0 (by decide))
  have Z6430 := (m.poolC false [20, 46] [24] 1 0 (by decide))
  have Z6438 := (m.poolC false [20, 53] [24] 1 0 (by decide))
  have Z6441 := (m.poolC false [20, 54] [24] 0 0 (by decide))
  have Z6442 := (m.poolC false [20, 54] [24] 1 0 (by decide))
  have Z6444 := (m.poolC false [20, 54] [58] 0 1 (by decide))
  have Z6445 := (m.poolC false [20, 63] [24] 0 0 (by decide))
  have Z6448 := (m.poolC false [20, 63] [58] 0 1 (by decide))
  have Z6449 := (m.poolC false [23, 29] [24] 0 0 (by decide))
  have Z6461 := (m.poolC false [23, 39] [24] 0 0 (by decide))
  have Z6464 := (m.poolC false [23, 39] [58] 0 1 (by decide))
  have Z6469 := (m.poolC false [23, 45] [24] 0 0 (by decide))
  have Z6473 := (m.poolC false [23, 46] [24] 0 0 (by decide))
  have Z6488 := (m.poolC false [23, 54] [58] 0 1 (by decide))
  have Z6494 := (m.poolC false [29, 33] [24] 1 0 (by decide))
  have Z6509 := (m.poolC false [29, 45] [24] 0 0 (by decide))
  have Z6512 := (m.poolC false [29, 45] [58] 0 1 (by decide))
  have Z6513 := (m.poolC false [29, 46] [24] 0 0 (by decide))
  have Z6524 := (m.poolC false [29, 53] [58] 0 1 (by decide))
  have Z6526 := (m.poolC false [29, 54] [24] 1 0 (by decide))
  have Z6538 := (m.poolC false [33, 39] [24] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [58] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 45] [24] 1 0 (by decide))
  have Z6550 := (m.poolC false [33, 46] [24] 1 0 (by decide))
  have Z6558 := (m.poolC false [33, 53] [24] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 54] [58] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 63] [24] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 63] [58] 0 1 (by decide))
  have Z6605 := (m.poolC false [39, 45] [24] 0 0 (by decide))
  have Z6606 := (m.poolC false [39, 45] [24] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 45] [58] 0 1 (by decide))
  have Z6610 := (m.poolC false [39, 46] [24] 1 0 (by decide))
  have Z6618 := (m.poolC false [39, 53] [24] 1 0 (by decide))
  have Z6620 := (m.poolC false [39, 53] [58] 0 1 (by decide))
  have Z6622 := (m.poolC false [39, 54] [24] 1 0 (by decide))
  have Z6624 := (m.poolC false [39, 54] [58] 0 1 (by decide))
  have Z6626 := (m.poolC false [39, 63] [24] 1 0 (by decide))
  have Z6628 := (m.poolC false [39, 63] [58] 0 1 (by decide))
  have Z6653 := (m.poolC false [45, 46] [24] 0 0 (by decide))
  have Z6654 := (m.poolC false [45, 46] [24] 1 0 (by decide))
  have Z6656 := (m.poolC false [45, 46] [58] 0 1 (by decide))
  have Z6662 := (m.poolC false [45, 53] [24] 1 0 (by decide))
  have Z6664 := (m.poolC false [45, 53] [58] 0 1 (by decide))
  have Z6670 := (m.poolC false [45, 63] [24] 1 0 (by decide))
  have Z6672 := (m.poolC false [45, 63] [58] 0 1 (by decide))
  have Z6678 := (m.poolC false [46, 53] [24] 1 0 (by decide))
  have Z6680 := (m.poolC false [46, 53] [58] 0 1 (by decide))
  have Z6682 := (m.poolC false [46, 54] [24] 1 0 (by decide))
  have Z6688 := (m.poolC false [46, 63] [58] 0 1 (by decide))
  have Z6703 := (m.poolC false [53, 54] [58] 0 0 (by decide))
  have Z6706 := (m.poolC false [53, 63] [24] 1 0 (by decide))
  have Z6712 := (m.poolC false [54, 63] [58] 0 1 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 12] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 20] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 29] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 45] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 53] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 12, 63] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 45] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 45] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 20, 46] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 20, 63] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 45, 46] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 45, 54] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 45, 63] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 46, 53] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 46, 63] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 20] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 53] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 20, 45] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 20, 63] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 45, 54] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 46, 53] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [6, 9, 20] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 53] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [6, 9, 54] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 12, 20] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 12, 29] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 12, 46] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 12, 53] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 12, 54] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 15, 20] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 45] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 46] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 20, 23] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 20, 33] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 20, 39] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 20, 45] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 20, 53] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 20, 54] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 20, 63] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 45] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 39, 46] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 45, 53] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 45, 54] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 46, 53] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 46, 54] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 12, 53] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 20, 45] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [9, 20, 46] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 20, 54] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 29, 54] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 45, 54] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 46, 53] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 46, 54] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 46, 63] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 53, 54] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 54, 63] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 53] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 29] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [12, 17, 39] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 45] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [12, 17, 46] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [12, 17, 53] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [12, 17, 54] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [12, 17, 63] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [12, 20, 29] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 20, 33] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 20, 45] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [12, 20, 46] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [12, 20, 53] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [12, 20, 63] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 33] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 53] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 29, 33] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [12, 29, 54] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 33, 45] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 33, 46] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 33, 53] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 33, 54] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 33, 63] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [12, 39, 53] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 39, 54] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 45, 53] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 46, 53] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 46, 54] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 46, 63] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [12, 53, 54] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 53, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 54, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 20, 29] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 20, 33] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 20, 39] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 20, 45] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 20, 46] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 20, 53] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 20, 54] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 20, 63] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 29, 54] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 45, 53] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 45, 54] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 46, 53] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 46, 54] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 20, 45] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 20, 46] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 20, 63] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 45, 46] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 45, 54] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 46, 53] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 46, 54] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 46, 63] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [20, 23, 45] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [20, 23, 46] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [20, 23, 54] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [20, 23, 63] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [20, 29, 45] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [20, 29, 46] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [20, 29, 54] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [20, 29, 63] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [20, 33, 45] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [20, 33, 46] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [20, 33, 54] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [20, 39, 45] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [20, 39, 46] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [20, 39, 54] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [20, 39, 63] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [20, 45, 46] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [20, 45, 53] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [20, 45, 54] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [20, 45, 63] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [20, 46, 53] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [20, 46, 54] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [20, 53, 54] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [20, 54, 63] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 45, 54] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 46, 53] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 46, 54] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [29, 45, 54] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 45, 54] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 46, 54] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 46, 63] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 45, 54] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 46, 53] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [45, 46, 53] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [45, 46, 54] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [45, 53, 54] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [45, 53, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [45, 54, 63] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [46, 53, 54] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [46, 53, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [46, 54, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  intro h8 h21 h38 h52 h56 h72 h74 h85 h99 h102 h103 h108
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u21 := negOk (f:=f) (i:=21) (fun eq => h21 ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u99 := posOk (f:=f) (i:=99) ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mpr h99)
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u1 := Z1
  have u65 := Z2
  have u27 := Z1360
  have u91 := Z1361
  have u35 := (R u99 Z1765 99)
  have u37 := Z1871
  have u101 := Z1872
  have u44 := (R u108 Z2223 108)
  have u116 := (R u52 Z2647 52)
  have u120 := (R u56 Z2859 56)
  have u57 := Z2912
  have u121 := Z2913
  have u97 := (R u101 (R u99 (R u65 Z1698 65) 99) 101)
  have good : Claims4 f s40122 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3277,Z7160,(R u1 Z3 1)⟩,⟨Z822,Z4670,Z7664,Z822⟩,⟨Z1539,Z5556,Z1539,Z1539⟩,⟨(R u108 Z2466 108),(R Z6714 u74 74),(R u108 Z2466 108),(R u108 Z2466 108)⟩⟩,⟨⟨Z181,Z3462,(R Z7269 u74 74),Z181⟩,⟨(R u52 Z1008 52),(R (R Z4812 u8 8) u72 72),(R u52 Z1008 52),(R u52 Z1008 52)⟩,⟨(R u37 (R u1 Z1666 1) 37),(R (R Z5978 u21 21) u85 85),(R u37 (R u1 Z1666 1) 37),(R u37 (R u1 Z1666 1) 37)⟩,⟨(R u56 (R u52 Z2666 52) 56),Z6819,(R u56 (R u52 Z2666 52) 56),(R u56 (R u52 Z2666 52) 56)⟩⟩,⟨⟨(R u91 Z557 91),Z3746,Z7396,(R u91 Z557 91)⟩,⟨(R u56 Z1208 56),Z5065,(R u56 Z1208 56),(R u56 Z1208 56)⟩,⟨(R u121 Z2102 121),(R Z6202 u74 74),(R u121 Z2102 121),(R u121 Z2102 121)⟩,⟨(R u57 Z2918 57),(R (R Z6933 u21 21) u85 85),(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨Z712,Z4126,Z7509,Z712⟩,⟨(R u27 Z1400 27),Z5195,(R u27 Z1400 27),(R u27 Z1400 27)⟩,⟨(R u101 Z2316 101),Z6397,(R u101 Z2316 101),(R u101 Z2316 101)⟩,⟨(R u121 Z3150 121),(R Z7043 u74 74),(R u121 Z3150 121),(R u121 Z3150 121)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3309,(R Z7182 u74 74),(R u65 Z25 65)⟩,⟨Z896,(R (R Z4756 u8 8) u72 72),Z7754,Z896⟩,⟨(R u27 Z1565 27),Z5645,(R u27 Z1565 27),(R u27 Z1565 27)⟩,⟨(R u121 Z2516 121),Z6745,(R u121 Z2516 121),(R u121 Z2516 121)⟩⟩,⟨⟨Z247,Z3538,Z7299,Z247⟩,⟨Z1106,(R (R Z4842 u8 8) u72 72),Z1106,Z1106⟩,⟨(R u99 Z1811 99),(R Z6036 u74 74),(R u99 Z1811 99),(R u99 Z1811 99)⟩,⟨(R u56 Z2755 56),Z6861,(R u56 Z2755 56),(R u56 Z2755 56)⟩⟩,⟨⟨(R u108 Z611 108),Z3835,(R (R Z7418 u21 21) u85 85),(R u108 Z611 108)⟩,⟨Z1254,Z5089,Z1254,Z1254⟩,⟨(R Z2168 u74 74),Z6234,(R Z2168 u74 74),(R Z2168 u74 74)⟩,⟨(R u121 Z2943 121),Z6956,(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨Z739,Z4390,Z7558,Z739⟩,⟨(R Z1469 u21 21),Z5315,(R Z1469 u21 21),(R Z1469 u21 21)⟩,⟨Z2359,(R (R Z6442 u21 21) u85 85),Z2359,Z2359⟩,⟨Z3188,Z7068,Z3188,Z3188⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3341,(R (R (R Z7202 u21 21) u74 74) u85 85),(R u1 Z45 1)⟩,⟨Z921,(R (R Z4774 u8 8) u72 72),Z7815,Z921⟩,⟨Z1616,Z5758,Z1616,Z1616⟩,⟨Z2585,Z6767,Z2585,Z2585⟩⟩,⟨⟨Z326,Z3602,(R (R Z7324 u21 21) u85 85),Z326⟩,⟨Z1137,(R (R Z4863 u8 8) u72 72),Z1137,Z1137⟩,⟨(R u108 (R u99 Z1853 99) 108),Z6096,(R u108 (R u99 Z1853 99) 108),(R u108 (R u99 Z1853 99) 108)⟩,⟨(R u56 Z2811 56),Z6890,(R u56 Z2811 56),(R u56 Z2811 56)⟩⟩,⟨⟨Z666,Z3881,Z7448,Z666⟩,⟨Z1351,Z5127,Z1351,Z1351⟩,⟨(R u108 Z2254 108),Z6273,(R u108 Z2254 108),(R u108 Z2254 108)⟩,⟨(R u121 Z2976 121),Z6979,(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩,⟨⟨Z765,Z4514,(R (R Z7582 u21 21) u85 85),Z765⟩,⟨Z1504,Z5379,Z1504,Z1504⟩,⟨Z2401,Z6538,Z2401,Z2401⟩,⟨Z3207,Z7092,Z3207,Z3207⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3390,(R Z7230 u74 74),(R u65 Z117 65)⟩,⟨(R u27 Z941 27),(R (R Z4793 u8 8) u72 72),(R u27 Z941 27),(R u27 Z941 27)⟩,⟨Z1643,Z5866,Z1643,Z1643⟩,⟨(R u52 Z2650 52),(R (R Z6793 u21 21) u85 85),(R u52 Z2650 52),(R u52 Z2650 52)⟩⟩,⟨⟨Z478,Z3666,Z7357,Z478⟩,⟨Z1181,(R (R Z4887 u8 8) u72 72),Z1181,Z1181⟩,⟨(R u37 Z1962 37),Z6164,(R u37 Z1962 37),(R u37 Z1962 37)⟩,⟨(R u56 (R u52 Z2866 52) 56),(R Z6914 u74 74),(R u56 (R u52 Z2866 52) 56),(R u56 (R u52 Z2866 52) 56)⟩⟩,⟨⟨Z683,(R (R Z4021 u8 8) u72 72),Z7486,Z683⟩,⟨(R u91 Z1383 91),Z5155,(R u91 Z1383 91),(R u91 Z1383 91)⟩,⟨(R u108 Z2270 108),Z6326,(R u108 Z2270 108),(R u108 Z2270 108)⟩,⟨(R Z3075 u44 44),Z7022,(R Z3075 u44 44),(R Z3075 u44 44)⟩⟩,⟨⟨Z789,Z4590,(R (R Z7620 u21 21) u85 85),Z789⟩,⟨Z1520,Z5431,Z1520,Z1520⟩,⟨Z2437,Z6626,Z2437,Z2437⟩,⟨Z3260,Z7115,Z3260,Z3260⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R u56 Z3281 56),Z7165,(R u1 Z9 1)⟩,⟨(R Z827 u72 72),Z4722,Z7676,(R Z827 u72 72)⟩,⟨Z1545,Z5592,Z1545,Z1545⟩,⟨Z2471,Z6721,Z2471,Z2471⟩⟩,⟨⟨(R Z188 u72 72),Z3470,(R Z7280 u74 74),(R Z188 u72 72)⟩,⟨Z1021,(R (R Z4827 u8 8) u72 72),Z1021,Z1021⟩,⟨(R Z1734 u38 38),Z5998,(R Z1734 u38 38),(R Z1734 u38 38)⟩,⟨(R u37 Z2703 37),Z6826,(R u37 Z2703 37),(R u37 Z2703 37)⟩⟩,⟨⟨Z567,Z3754,Z7400,Z567⟩,⟨(R u56 Z1216 56),Z5074,(R u56 Z1216 56),(R u56 Z1216 56)⟩,⟨Z2117,(R Z6210 u74 74),Z2117,Z2117⟩,⟨(R u121 Z2930 121),Z6938,(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨(R Z719 u74 74),Z4178,Z7525,(R Z719 u74 74)⟩,⟨(R u27 Z1404 27),Z5221,(R u27 Z1404 27),(R u27 Z1404 27)⟩,⟨Z2325,(R (R Z6406 u21 21) u85 85),Z2325,Z2325⟩,⟨Z3172,(R Z7050 u74 74),Z3172,Z3172⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z3314 u120 120),(R Z7187 u74 74),(R u65 Z31 65)⟩,⟨Z905,(R (R Z4760 u8 8) u72 72),Z7761,Z905⟩,⟨(R u27 Z1572 27),Z5677,(R u27 Z1572 27),(R u27 Z1572 27)⟩,⟨(R u121 Z2532 121),(R Z6750 u74 74),(R u121 Z2532 121),(R u121 Z2532 121)⟩⟩,⟨⟨(R Z272 u38 38),Z3550,Z7308,(R Z272 u38 38)⟩,⟨Z1110,(R (R Z4847 u8 8) u72 72),Z1110,Z1110⟩,⟨(R u99 (R Z1815 u97 97) 99),(R (R Z6050 u21 21) u85 85),(R u99 (R Z1815 u97 97) 99),(R u99 (R Z1815 u97 97) 99)⟩,⟨Z2771,Z6872,Z2771,Z2771⟩⟩,⟨⟨Z639,Z3860,Z7424,Z639⟩,⟨(R u57 (R u27 Z1270 27) 57),Z5093,(R u57 (R u27 Z1270 27) 57),(R u57 (R u27 Z1270 27) 57)⟩,⟨(R (R Z2195 u35 35) u44 44),(R (R Z6241 u21 21) u85 85),(R (R Z2195 u35 35) u44 44),(R (R Z2195 u35 35) u44 44)⟩,⟨(R u57 Z2947 57),(R (R Z6960 u21 21) u85 85),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z749,Z4438,Z7565,Z749⟩,⟨Z1477,Z5326,Z1477,Z1477⟩,⟨Z2368,Z6449,Z2368,Z2368⟩,⟨Z3195,Z7072,Z3195,Z3195⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3355,(R Z7209 u74 74),(R u65 Z67 65)⟩,⟨Z925,(R (R Z4781 u8 8) u72 72),Z7835,Z925⟩,⟨Z1622,Z5776,Z1622,Z1622⟩,⟨(R Z2589 u116 116),Z6773,(R Z2589 u116 116),(R Z2589 u116 116)⟩⟩,⟨⟨(R (R Z350 u72 72) u103 103),Z3614,(R (R Z7331 u21 21) u85 85),(R (R Z350 u72 72) u103 103)⟩,⟨Z1141,(R (R Z4869 u8 8) u72 72),Z1141,Z1141⟩,⟨(R u108 Z1862 108),Z6114,(R u108 Z1862 108),(R u108 Z1862 108)⟩,⟨Z2850,Z6898,Z2850,Z2850⟩⟩,⟨⟨Z671,(R (R Z3974 u8 8) u72 72),Z7462,Z671⟩,⟨(R Z1357 u74 74),Z5132,(R Z1357 u74 74),(R Z1357 u74 74)⟩,⟨(R u108 Z2258 108),Z6289,(R u108 Z2258 108),(R u108 Z2258 108)⟩,⟨(R u121 Z2980 121),Z6990,(R u121 Z2980 121),(R u121 Z2980 121)⟩⟩,⟨⟨Z772,Z4530,(R (R Z7587 u21 21) u85 85),Z772⟩,⟨Z1508,Z5385,Z1508,Z1508⟩,⟨Z2406,Z6558,Z2406,Z2406⟩,⟨Z3211,(R (R Z7096 u21 21) u85 85),Z3211,Z3211⟩⟩⟩,⟨⟨⟨(R u99 (R u65 Z127 65) 99),Z3417,(R Z7236 u74 74),(R u99 (R u65 Z127 65) 99)⟩,⟨(R u91 Z967 91),(R (R Z4798 u8 8) u72 72),(R u91 Z967 91),(R u91 Z967 91)⟩,⟨Z1647,(R (R Z5902 u21 21) u85 85),Z1647,Z1647⟩,⟨(R u56 (R u52 Z2654 52) 56),Z6803,(R u56 (R u52 Z2654 52) 56),(R u56 (R u52 Z2654 52) 56)⟩⟩,⟨⟨Z484,Z3691,Z7371,Z484⟩,⟨Z1193,(R (R Z4892 u8 8) u72 72),Z1193,Z1193⟩,⟨Z2011,(R Z6170 u74 74),Z2011,Z2011⟩,⟨(R u56 (R u52 Z2870 52) 56),Z6918,(R u56 (R u52 Z2870 52) 56),(R u56 (R u52 Z2870 52) 56)⟩⟩,⟨⟨Z687,(R (R Z4042 u8 8) u72 72),(R (R Z7490 u21 21) u85 85),Z687⟩,⟨(R u91 Z1388 91),Z5165,(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨(R u108 Z2274 108),Z6344,(R u108 Z2274 108),(R u108 Z2274 108)⟩,⟨(R Z3100 u116 116),Z7028,(R Z3100 u116 116),(R Z3100 u116 116)⟩⟩,⟨⟨(R Z798 u8 8),Z4614,(R (R Z7625 u21 21) u85 85),(R Z798 u8 8)⟩,⟨Z1525,Z5442,Z1525,Z1525⟩,⟨Z2444,Z6656,Z2444,Z2444⟩,⟨Z3265,Z7129,Z3265,Z3265⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3291,Z7172,(R u1 Z16 1)⟩,⟨(R u1 Z840 1),(R (R Z4740 u8 8) u72 72),Z7695,(R u1 Z840 1)⟩,⟨Z1549,Z5601,Z1549,Z1549⟩,⟨Z2475,Z6729,Z2475,Z2475⟩⟩,⟨⟨(R Z192 u72 72),Z3475,(R Z7285 u74 74),(R Z192 u72 72)⟩,⟨Z1032,(R (R Z4832 u8 8) u72 72),Z1032,Z1032⟩,⟨(R (R Z1759 u97 97) u102 102),Z6008,(R (R Z1759 u97 97) u102 102),(R (R Z1759 u97 97) u102 102)⟩,⟨(R Z2722 u21 21),Z6840,(R Z2722 u21 21),(R Z2722 u21 21)⟩⟩,⟨⟨(R Z589 u44 44),Z3763,Z7406,(R Z589 u44 44)⟩,⟨Z1232,Z5078,Z1232,Z1232⟩,⟨(R Z2140 u44 44),(R Z6221 u74 74),(R Z2140 u44 44),(R Z2140 u44 44)⟩,⟨(R u121 Z2934 121),Z6944,(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R Z723 u74 74),Z4214,Z7540,(R Z723 u74 74)⟩,⟨(R u91 Z1424 91),Z5271,(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨Z2345,(R (R Z6419 u21 21) u85 85),Z2345,Z2345⟩,⟨Z3179,Z7056,Z3179,Z3179⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3319,(R Z7191 u74 74),(R u1 Z37 1)⟩,⟨Z909,(R (R Z4765 u8 8) u72 72),Z7768,Z909⟩,⟨(R u91 Z1586 91),Z5709,(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨(R u52 Z2553 52),(R Z6754 u74 74),(R u52 Z2553 52),(R u52 Z2553 52)⟩⟩,⟨⟨(R (R Z296 u72 72) u102 102),Z3572,Z7314,(R (R Z296 u72 72) u102 102)⟩,⟨Z1114,(R (R Z4853 u8 8) u72 72),Z1114,Z1114⟩,⟨Z1831,Z6072,Z1831,Z1831⟩,⟨Z2788,Z6877,Z2788,Z2788⟩⟩,⟨⟨Z645,Z3866,Z7431,Z645⟩,⟨(R u121 (R u91 Z1296 91) 121),Z5100,(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,⟨(R u108 Z2203 108),Z6250,(R u108 Z2203 108),(R u108 Z2203 108)⟩,⟨(R u57 Z2951 57),(R (R Z6966 u21 21) u85 85),(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨Z754,Z4462,(R (R Z7570 u21 21) u85 85),Z754⟩,⟨(R Z1495 u85 85),Z5352,(R Z1495 u85 85),(R Z1495 u85 85)⟩,⟨(R Z2377 u102 102),Z6473,(R Z2377 u102 102),(R Z2377 u102 102)⟩,⟨Z3199,Z7079,Z3199,Z3199⟩⟩⟩,⟨⟨⟨Z88,Z3375,(R (R (R Z7215 u21 21) u74 74) u85 85),Z88⟩,⟨Z929,(R (R Z4785 u8 8) u72 72),Z7842,Z929⟩,⟨Z1629,Z5804,Z1629,Z1629⟩,⟨(R Z2593 u116 116),(R (R Z6780 u21 21) u85 85),(R Z2593 u116 116),(R Z2593 u116 116)⟩⟩,⟨⟨(R u1 Z424 1),Z3633,Z7337,(R u1 Z424 1)⟩,⟨(R Z1145 u85 85),(R (R Z4875 u8 8) u72 72),(R Z1145 u85 85),(R Z1145 u85 85)⟩,⟨(R u37 Z1885 37),Z6126,(R u37 Z1885 37),(R u37 Z1885 37)⟩,⟨(R (R Z2857 u103 103) u120 120),(R Z6902 u74 74),(R (R Z2857 u103 103) u120 120),(R (R Z2857 u103 103) u120 120)⟩⟩,⟨⟨Z675,(R (R Z3986 u8 8) u72 72),Z7467,Z675⟩,⟨(R u27 Z1367 27),Z5141,(R u27 Z1367 27),(R u27 Z1367 27)⟩,⟨(R u108 Z2262 108),(R (R Z6297 u21 21) u85 85),(R u108 Z2262 108),(R u108 Z2262 108)⟩,⟨(R u57 (R u27 Z3003 27) 57),Z6998,(R u57 (R u27 Z3003 27) 57),(R u57 (R u27 Z3003 27) 57)⟩⟩,⟨⟨Z776,Z4554,(R (R Z7594 u21 21) u85 85),Z776⟩,⟨Z1512,Z5400,Z1512,Z1512⟩,⟨Z2424,Z6605,Z2424,Z2424⟩,⟨Z3239,(R (R Z7104 u21 21) u85 85),Z3239,Z3239⟩⟩⟩,⟨⟨⟨Z161,Z3434,(R Z7246 u74 74),Z161⟩,⟨(R u91 Z980 91),(R (R Z4802 u8 8) u72 72),(R u91 Z980 91),(R u91 Z980 91)⟩,⟨Z1651,Z5954,Z1651,Z1651⟩,⟨(R u56 (R u52 Z2658 52) 56),(R (R Z6807 u21 21) u85 85),(R u56 (R u52 Z2658 52) 56),(R u56 (R u52 Z2658 52) 56)⟩⟩,⟨⟨(R u27 Z522 27),Z3716,Z7376,(R u27 Z522 27)⟩,⟨(R Z1198 u85 85),(R (R Z4901 u8 8) u72 72),(R Z1198 u85 85),(R Z1198 u85 85)⟩,⟨(R (R (R Z2059 u72 72) u102 102) u103 103),(R (R (R Z6181 u21 21) u74 74) u85 85),(R (R (R Z2059 u72 72) u102 102) u103 103),(R (R (R Z2059 u72 72) u102 102) u103 103)⟩,⟨(R u56 Z2874 56),Z6922,(R u56 Z2874 56),(R u56 Z2874 56)⟩⟩,⟨⟨Z691,Z4078,(R (R Z7496 u21 21) u85 85),Z691⟩,⟨(R u91 Z1392 91),Z5177,(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨(R u37 Z2285 37),Z6356,(R u37 Z2285 37),(R u37 Z2285 37)⟩,⟨(R u121 Z3132 121),Z7035,(R u121 Z3132 121),(R u121 Z3132 121)⟩⟩,⟨⟨Z804,Z4630,Z7638,Z804⟩,⟨Z1529,Z5453,Z1529,Z1529⟩,⟨Z2451,Z6672,Z2451,Z2451⟩,⟨(R u56 Z3269 56),Z7135,(R u56 Z3269 56),(R u56 Z3269 56)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3300,(R Z7176 u74 74),(R u65 Z20 65)⟩,⟨(R u65 Z872 65),(R (R Z4752 u8 8) u72 72),Z7743,(R u65 Z872 65)⟩,⟨(R u27 Z1554 27),Z5615,(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨(R u108 Z2479 108),Z6734,(R u108 Z2479 108),(R u108 Z2479 108)⟩⟩,⟨⟨(R u37 (R u1 Z212 1) 37),Z3491,(R Z7292 u74 74),(R u37 (R u1 Z212 1) 37)⟩,⟨(R Z1039 u116 116),(R (R Z4837 u8 8) u72 72),(R Z1039 u116 116),(R Z1039 u116 116)⟩,⟨(R (R Z1763 u97 97) u102 102),Z6026,(R (R Z1763 u97 97) u102 102),(R (R Z1763 u97 97) u102 102)⟩,⟨(R u101 Z2738 101),Z6847,(R u101 Z2738 101),(R u101 Z2738 101)⟩⟩,⟨⟨(R u108 Z600 108),Z3816,(R (R Z7412 u21 21) u85 85),(R u108 Z600 108)⟩,⟨(R (R Z1250 u72 72) u120 120),Z5083,(R (R Z1250 u72 72) u120 120),(R (R Z1250 u72 72) u120 120)⟩,⟨(R u108 Z2154 108),(R Z6229 u74 74),(R u108 Z2154 108),(R u108 Z2154 108)⟩,⟨(R u121 Z2939 121),Z6949,(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨Z729,Z4242,Z7545,Z729⟩,⟨(R u91 Z1428 91),Z5301,(R u91 Z1428 91),(R u91 Z1428 91)⟩,⟨(R Z2353 u38 38),(R (R Z6429 u21 21) u85 85),(R Z2353 u38 38),(R Z2353 u38 38)⟩,⟨Z3183,Z7063,Z3183,Z3183⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3327,(R Z7197 u74 74),(R u1 Z41 1)⟩,⟨Z914,(R (R Z4769 u8 8) u72 72),Z7807,Z914⟩,⟨(R u91 Z1596 91),Z5750,(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨Z2573,(R Z6761 u74 74),Z2573,Z2573⟩⟩,⟨⟨(R Z321 u8 8),Z3589,Z7319,(R Z321 u8 8)⟩,⟨Z1133,(R (R Z4858 u8 8) u72 72),Z1133,Z1133⟩,⟨(R u108 (R u99 Z1846 99) 108),Z6084,(R u108 (R u99 Z1846 99) 108),(R u108 (R u99 Z1846 99) 108)⟩,⟨(R (R Z2803 u102 102) u120 120),(R Z6884 u74 74),(R (R Z2803 u102 102) u120 120),(R (R Z2803 u102 102) u120 120)⟩⟩,⟨⟨Z654,Z3875,Z7441,Z654⟩,⟨Z1330,Z5115,Z1330,Z1330⟩,⟨(R u108 Z2250 108),Z6263,(R u108 Z2250 108),(R u108 Z2250 108)⟩,⟨(R u57 Z2956 57),Z6972,(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨Z759,Z4474,(R (R Z7576 u21 21) u85 85),Z759⟩,⟨Z1500,Z5361,Z1500,Z1500⟩,⟨Z2382,Z6512,Z2382,Z2382⟩,⟨Z3203,Z7085,Z3203,Z3203⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3382,(R (R (R Z7222 u21 21) u74 74) u85 85),(R u1 Z99 1)⟩,⟨Z933,(R (R Z4789 u8 8) u72 72),Z7852,Z933⟩,⟨Z1636,Z5816,Z1636,Z1636⟩,⟨(R u99 Z2639 99),Z6787,(R u99 Z2639 99),(R u99 Z2639 99)⟩⟩,⟨⟨Z466,Z3641,Z7347,Z466⟩,⟨Z1167,(R (R Z4881 u8 8) u72 72),Z1167,Z1167⟩,⟨(R u101 Z1903 101),Z6150,(R u101 Z1903 101),(R u101 Z1903 101)⟩,⟨(R u56 Z2862 56),(R Z6907 u74 74),(R u56 Z2862 56),(R u56 Z2862 56)⟩⟩,⟨⟨Z679,(R (R Z4002 u8 8) u72 72),Z7478,Z679⟩,⟨(R u91 Z1379 91),Z5150,(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨(R u108 Z2266 108),Z6305,(R u108 Z2266 108),(R u108 Z2266 108)⟩,⟨(R u121 (R u91 Z3029 91) 121),Z7011,(R u121 (R u91 Z3029 91) 121),(R u121 (R u91 Z3029 91) 121)⟩⟩,⟨⟨Z781,Z4570,(R (R Z7609 u21 21) u85 85),Z781⟩,⟨Z1516,Z5409,Z1516,Z1516⟩,⟨(R Z2432 u103 103),Z6618,(R Z2432 u103 103),(R Z2432 u103 103)⟩,⟨Z3252,Z7108,Z3252,Z3252⟩⟩⟩,⟨⟨⟨(R Z166 u8 8),Z3445,(R Z7255 u74 74),(R Z166 u8 8)⟩,⟨(R u52 Z999 52),(R (R Z4806 u8 8) u72 72),(R u52 Z999 52),(R u52 Z999 52)⟩,⟨Z1655,(R Z5963 u74 74),Z1655,Z1655⟩,⟨(R u52 Z2662 52),(R (R Z6813 u21 21) u85 85),(R u52 Z2662 52),(R u52 Z2662 52)⟩⟩,⟨⟨(R u91 Z546 91),Z3724,Z7389,(R u91 Z546 91)⟩,⟨Z1202,Z4906,Z1202,Z1202⟩,⟨(R u57 Z2067 57),(R Z6190 u74 74),(R u57 Z2067 57),(R u57 Z2067 57)⟩,⟨(R u56 (R u52 Z2878 52) 56),Z6929,(R u56 (R u52 Z2878 52) 56),(R u56 (R u52 Z2878 52) 56)⟩⟩,⟨⟨Z705,Z4098,Z7502,Z705⟩,⟨(R u27 Z1396 27),Z5185,(R u27 Z1396 27),(R u27 Z1396 27)⟩,⟨(R u101 Z2307 101),Z6370,(R u101 Z2307 101),(R u101 Z2307 101)⟩,⟨(R u121 Z3142 121),(R Z7039 u74 74),(R u121 Z3142 121),(R u121 Z3142 121)⟩⟩,⟨⟨Z813,Z4650,Z7649,Z813⟩,⟨Z1534,Z5478,Z1534,Z1534⟩,⟨(R u108 Z2462 108),Z6688,(R u108 Z2462 108),(R u108 Z2462 108)⟩,⟨(R u56 Z3273 56),Z7149,(R u56 Z3273 56),(R u56 Z3273 56)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R u56 Z3278 56),Z7161,(R u1 Z5 1)⟩,⟨(R Z824 u72 72),Z4682,Z7665,(R Z824 u72 72)⟩,⟨Z1540,Z5584,Z1540,Z1540⟩,⟨(R u108 Z2467 108),(R (R Z6718 u21 21) u85 85),(R u108 Z2467 108),(R u108 Z2467 108)⟩⟩,⟨⟨Z182,Z3463,(R Z7270 u74 74),Z182⟩,⟨Z1010,(R (R Z4814 u8 8) u72 72),Z1010,Z1010⟩,⟨Z1712,Z5986,Z1712,Z1712⟩,⟨(R u52 Z2667 52),Z6821,(R u52 Z2667 52),(R u52 Z2667 52)⟩⟩,⟨⟨(R u91 Z558 91),Z3749,Z7397,(R u91 Z558 91)⟩,⟨(R u56 Z1210 56),Z5066,(R u56 Z1210 56),(R u56 Z1210 56)⟩,⟨(R u121 Z2106 121),(R Z6203 u74 74),(R u121 Z2106 121),(R u121 Z2106 121)⟩,⟨(R u57 Z2924 57),Z6934,(R u57 Z2924 57),(R u57 Z2924 57)⟩⟩,⟨⟨Z713,Z4146,Z7510,Z713⟩,⟨(R u27 Z1401 27),Z5198,(R u27 Z1401 27),(R u27 Z1401 27)⟩,⟨(R u101 Z2317 101),(R (R Z6401 u21 21) u85 85),(R u101 Z2317 101),(R u101 Z2317 101)⟩,⟨Z3155,(R Z7045 u74 74),Z3155,Z3155⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R Z3311 u120 120),(R Z7183 u74 74),(R u65 Z26 65)⟩,⟨Z898,(R (R Z4757 u8 8) u72 72),Z7756,Z898⟩,⟨(R u27 Z1566 27),Z5656,(R u27 Z1566 27),(R u27 Z1566 27)⟩,⟨(R u121 Z2519 121),Z6747,(R u121 Z2519 121),(R u121 Z2519 121)⟩⟩,⟨⟨(R (R Z269 u8 8) u38 38),Z3539,Z7301,(R (R Z269 u8 8) u38 38)⟩,⟨Z1107,(R (R Z4843 u8 8) u72 72),Z1107,Z1107⟩,⟨(R (R u99 (R Z1812 u97 97) 99) u103 103),Z6038,(R (R u99 (R Z1812 u97 97) 99) u103 103),(R (R u99 (R Z1812 u97 97) 99) u103 103)⟩,⟨Z2758,Z6862,Z2758,Z2758⟩⟩,⟨⟨(R Z612 u74 74),Z3854,(R (R Z7420 u21 21) u85 85),(R Z612 u74 74)⟩,⟨(R u57 (R u27 Z1258 27) 57),Z5090,(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,⟨Z2170,Z6236,Z2170,Z2170⟩,⟨(R u121 Z2944 121),Z6957,(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨Z742,Z4410,Z7559,Z742⟩,⟨Z1470,Z5316,Z1470,Z1470⟩,⟨Z2362,(R (R Z6444 u21 21) u85 85),Z2362,Z2362⟩,⟨Z3192,(R (R Z7069 u21 21) u85 85),Z3192,Z3192⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3351,(R Z7203 u74 74),(R u65 Z62 65)⟩,⟨Z922,(R (R Z4776 u8 8) u72 72),Z7816,Z922⟩,⟨Z1618,Z5759,Z1618,Z1618⟩,⟨Z2586,Z6768,Z2586,Z2586⟩⟩,⟨⟨Z343,Z3603,(R (R Z7326 u21 21) u85 85),Z343⟩,⟨Z1138,(R (R Z4865 u8 8) u72 72),Z1138,Z1138⟩,⟨(R u108 Z1855 108),Z6098,(R u108 Z1855 108),(R u108 Z1855 108)⟩,⟨(R u56 Z2815 56),Z6891,(R u56 Z2815 56),(R u56 Z2815 56)⟩⟩,⟨⟨Z668,Z3882,Z7450,Z668⟩,⟨(R Z1354 u74 74),Z5128,(R Z1354 u74 74),(R Z1354 u74 74)⟩,⟨(R u108 Z2255 108),Z6274,(R u108 Z2255 108),(R u108 Z2255 108)⟩,⟨(R u121 Z2977 121),Z6980,(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨Z768,Z4518,(R (R Z7583 u21 21) u85 85),Z768⟩,⟨Z1505,Z5380,Z1505,Z1505⟩,⟨Z2403,Z6540,Z2403,Z2403⟩,⟨Z3208,Z7093,Z3208,Z3208⟩⟩⟩,⟨⟨⟨(R u99 (R u65 Z118 65) 99),Z3412,(R Z7232 u74 74),(R u99 (R u65 Z118 65) 99)⟩,⟨(R u27 Z945 27),(R (R Z4794 u8 8) u72 72),(R u27 Z945 27),(R u27 Z945 27)⟩,⟨Z1644,Z5872,Z1644,Z1644⟩,⟨(R u52 Z2651 52),Z6794,(R u52 Z2651 52),(R u52 Z2651 52)⟩⟩,⟨⟨Z480,Z3670,Z7359,Z480⟩,⟨Z1182,(R (R Z4888 u8 8) u72 72),Z1182,Z1182⟩,⟨(R u37 Z1972 37),Z6166,(R u37 Z1972 37),(R u37 Z1972 37)⟩,⟨(R u56 Z2867 56),(R Z6915 u74 74),(R u56 Z2867 56),(R u56 Z2867 56)⟩⟩,⟨⟨Z684,(R (R Z4022 u8 8) u72 72),Z7487,Z684⟩,⟨(R u91 Z1384 91),Z5159,(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨(R u108 Z2271 108),Z6338,(R u108 Z2271 108),(R u108 Z2271 108)⟩,⟨(R u108 Z3090 108),Z7024,(R u108 Z3090 108),(R u108 Z3090 108)⟩⟩,⟨⟨Z790,Z4594,(R (R Z7621 u21 21) u85 85),Z790⟩,⟨Z1521,Z5432,Z1521,Z1521⟩,⟨Z2438,Z6628,Z2438,Z2438⟩,⟨Z3262,Z7118,Z3262,Z3262⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),(R u56 Z3282 56),Z7166,(R u1 Z10 1)⟩,⟨(R Z828 u72 72),Z4726,Z7679,(R Z828 u72 72)⟩,⟨Z1546,Z5595,Z1546,Z1546⟩,⟨(R u108 Z2472 108),Z6723,(R u108 Z2472 108),(R u108 Z2472 108)⟩⟩,⟨⟨(R Z189 u72 72),Z3471,(R Z7281 u74 74),(R Z189 u72 72)⟩,⟨Z1026,(R (R Z4828 u8 8) u72 72),Z1026,Z1026⟩,⟨(R Z1735 u38 38),Z6000,(R Z1735 u38 38),(R Z1735 u38 38)⟩,⟨(R u37 Z2708 37),Z6829,(R u37 Z2708 37),(R u37 Z2708 37)⟩⟩,⟨⟨Z576,Z3756,Z7401,Z576⟩,⟨(R u56 Z1219 56),Z5075,(R u56 Z1219 56),(R u56 Z1219 56)⟩,⟨Z2134,(R Z6212 u74 74),Z2134,Z2134⟩,⟨(R u121 Z2931 121),Z6940,(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨(R Z720 u74 74),Z4182,Z7526,(R Z720 u74 74)⟩,⟨(R u91 Z1421 91),Z5233,(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨Z2329,(R (R Z6410 u21 21) u85 85),Z2329,Z2329⟩,⟨Z3173,(R Z7051 u74 74),Z3173,Z3173⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u97 97),(R Z3315 u120 120),(R Z7188 u74 74),(R (R u65 Z34 65) u97 97)⟩,⟨Z906,(R (R Z4761 u8 8) u72 72),Z7762,Z906⟩,⟨(R u91 Z1580 91),Z5678,(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨(R Z2537 u97 97),(R (R (R Z6751 u21 21) u74 74) u85 85),(R Z2537 u97 97),(R Z2537 u97 97)⟩⟩,⟨⟨Z290,Z3563,Z7309,Z290⟩,⟨Z1111,(R (R Z4848 u8 8) u72 72),Z1111,Z1111⟩,⟨(R (R u99 (R Z1817 u97 97) 99) u103 103),(R (R Z6052 u21 21) u85 85),(R (R u99 (R Z1817 u97 97) 99) u103 103),(R (R u99 (R Z1817 u97 97) 99) u103 103)⟩,⟨(R Z2778 u38 38),Z6873,(R Z2778 u38 38),(R Z2778 u38 38)⟩⟩,⟨⟨Z640,Z3861,Z7426,Z640⟩,⟨(R u121 (R u91 Z1284 91) 121),Z5095,(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,⟨(R u108 Z2197 108),(R (R Z6242 u21 21) u85 85),(R u108 Z2197 108),(R u108 Z2197 108)⟩,⟨(R u57 Z2948 57),(R (R Z6961 u21 21) u85 85),(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨Z751,Z4442,Z7566,Z751⟩,⟨Z1483,Z5331,Z1483,Z1483⟩,⟨Z2371,Z6461,Z2371,Z2371⟩,⟨Z3196,Z7074,Z3196,Z3196⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3359,(R Z7210 u74 74),(R u65 Z68 65)⟩,⟨Z926,(R (R Z4782 u8 8) u72 72),Z7836,Z926⟩,⟨Z1625,Z5780,Z1625,Z1625⟩,⟨(R Z2590 u116 116),Z6774,(R Z2590 u116 116),(R Z2590 u116 116)⟩⟩,⟨⟨(R Z352 u103 103),Z3619,Z7332,(R Z352 u103 103)⟩,⟨(R Z1142 u85 85),(R (R Z4870 u8 8) u72 72),(R Z1142 u85 85),(R Z1142 u85 85)⟩,⟨(R u37 Z1879 37),(R (R Z6117 u21 21) u85 85),(R u37 Z1879 37),(R u37 Z1879 37)⟩,⟨(R (R Z2853 u103 103) u120 120),Z6899,(R (R Z2853 u103 103) u120 120),(R (R Z2853 u103 103) u120 120)⟩⟩,⟨⟨Z672,(R (R Z3978 u8 8) u72 72),Z7463,Z672⟩,⟨(R Z1358 u74 74),Z5133,(R Z1358 u74 74),(R Z1358 u74 74)⟩,⟨(R u108 Z2259 108),Z6292,(R u108 Z2259 108),(R u108 Z2259 108)⟩,⟨(R u121 Z2981 121),Z6993,(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨Z773,Z4542,(R (R Z7589 u21 21) u85 85),Z773⟩,⟨Z1509,Z5387,Z1509,Z1509⟩,⟨Z2409,Z6564,Z2409,Z2409⟩,⟨Z3219,(R (R Z7097 u21 21) u85 85),Z3219,Z3219⟩⟩⟩,⟨⟨⟨(R u99 (R u65 Z129 65) 99),Z3420,(R Z7238 u74 74),(R u99 (R u65 Z129 65) 99)⟩,⟨(R u91 Z970 91),(R (R Z4799 u8 8) u72 72),(R u91 Z970 91),(R u91 Z970 91)⟩,⟨Z1648,Z5910,Z1648,Z1648⟩,⟨(R u52 Z2655 52),Z6804,(R u52 Z2655 52),(R u52 Z2655 52)⟩⟩,⟨⟨Z485,Z3692,Z7372,Z485⟩,⟨Z1194,(R (R Z4893 u8 8) u72 72),Z1194,Z1194⟩,⟨(R u56 Z2028 56),(R Z6172 u74 74),(R u56 Z2028 56),(R u56 Z2028 56)⟩,⟨(R u56 (R u52 Z2871 52) 56),(R (R Z6919 u21 21) u85 85),(R u56 (R u52 Z2871 52) 56),(R u56 (R u52 Z2871 52) 56)⟩⟩,⟨⟨Z688,(R (R Z4046 u8 8) u72 72),(R (R Z7491 u21 21) u85 85),Z688⟩,⟨(R u91 Z1389 91),Z5171,(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨(R u108 Z2275 108),Z6345,(R u108 Z2275 108),(R u108 Z2275 108)⟩,⟨(R u57 Z3106 57),Z7029,(R u57 Z3106 57),(R u57 Z3106 57)⟩⟩,⟨⟨(R Z799 u8 8),Z4618,(R (R Z7630 u21 21) u85 85),(R Z799 u8 8)⟩,⟨Z1526,Z5443,Z1526,Z1526⟩,⟨Z2445,Z6662,Z2445,Z2445⟩,⟨(R u56 Z3266 56),Z7131,(R u56 Z3266 56),(R u56 Z3266 56)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3293,(R Z7173 u74 74),(R u1 Z17 1)⟩,⟨(R Z852 u21 21),(R (R Z4745 u8 8) u72 72),Z7720,(R Z852 u21 21)⟩,⟨Z1550,Z5606,Z1550,Z1550⟩,⟨Z2476,Z6730,Z2476,Z2476⟩⟩,⟨⟨(R Z193 u72 72),Z3477,(R Z7286 u74 74),(R Z193 u72 72)⟩,⟨Z1036,(R (R Z4833 u8 8) u72 72),Z1036,Z1036⟩,⟨(R (R Z1760 u97 97) u102 102),Z6010,(R (R Z1760 u97 97) u102 102),(R (R Z1760 u97 97) u102 102)⟩,⟨(R u101 Z2729 101),Z6842,(R u101 Z2729 101),(R u101 Z2729 101)⟩⟩,⟨⟨(R Z590 u44 44),Z3784,Z7408,(R Z590 u44 44)⟩,⟨Z1238,Z5079,Z1238,Z1238⟩,⟨(R u108 Z2144 108),(R Z6222 u74 74),(R u108 Z2144 108),(R u108 Z2144 108)⟩,⟨(R u121 Z2935 121),(R (R Z6946 u21 21) u85 85),(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨Z724,Z4222,Z7541,Z724⟩,⟨(R u91 Z1425 91),Z5282,(R u91 Z1425 91),(R u91 Z1425 91)⟩,⟨Z2348,(R (R Z6420 u21 21) u85 85),Z2348,Z2348⟩,⟨Z3180,Z7057,Z3180,Z3180⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3321,(R Z7192 u74 74),(R u1 Z38 1)⟩,⟨Z910,(R (R Z4766 u8 8) u72 72),Z7803,Z910⟩,⟨(R u91 Z1590 91),Z5735,(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨(R u52 Z2554 52),(R Z6756 u74 74),(R u52 Z2554 52),(R u52 Z2554 52)⟩⟩,⟨⟨(R (R Z297 u72 72) u102 102),Z3575,Z7315,(R (R Z297 u72 72) u102 102)⟩,⟨Z1115,(R (R Z4854 u8 8) u72 72),Z1115,Z1115⟩,⟨(R u52 Z1834 52),Z6078,(R u52 Z1834 52),(R u52 Z1834 52)⟩,⟨Z2797,Z6881,Z2797,Z2797⟩⟩,⟨⟨Z647,Z3868,Z7432,Z647⟩,⟨Z1307,Z5101,Z1307,Z1307⟩,⟨(R u108 (R u99 Z2205 99) 108),Z6254,(R u108 (R u99 Z2205 99) 108),(R u108 (R u99 Z2205 99) 108)⟩,⟨(R u57 Z2952 57),(R (R Z6968 u21 21) u85 85),(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨Z755,Z4463,(R (R Z7572 u21 21) u85 85),Z755⟩,⟨Z1496,Z5353,Z1496,Z1496⟩,⟨(R Z2379 u102 102),Z6488,(R Z2379 u102 102),(R Z2379 u102 102)⟩,⟨Z3200,Z7080,Z3200,Z3200⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3376,(R (R (R Z7217 u21 21) u74 74) u85 85),(R u1 Z89 1)⟩,⟨Z930,(R (R Z4786 u8 8) u72 72),Z7846,Z930⟩,⟨Z1631,Z5808,Z1631,Z1631⟩,⟨(R Z2620 u35 35),Z6782,(R Z2620 u35 35),(R Z2620 u35 35)⟩⟩,⟨⟨(R u65 Z443 65),Z3635,Z7338,(R u65 Z443 65)⟩,⟨(R Z1146 u85 85),(R (R Z4876 u8 8) u72 72),(R Z1146 u85 85),(R Z1146 u85 85)⟩,⟨(R (R u37 Z1888 37) u38 38),Z6130,(R (R u37 Z1888 37) u38 38),(R (R u37 Z1888 37) u38 38)⟩,⟨(R Z2858 u103 103),(R (R (R Z6904 u21 21) u74 74) u85 85),(R Z2858 u103 103),(R Z2858 u103 103)⟩⟩,⟨⟨Z676,(R (R Z3990 u8 8) u72 72),Z7474,Z676⟩,⟨(R u27 Z1369 27),Z5146,(R u27 Z1369 27),(R u27 Z1369 27)⟩,⟨(R u108 Z2263 108),(R (R Z6298 u21 21) u85 85),(R u108 Z2263 108),(R u108 Z2263 108)⟩,⟨(R u57 (R u27 Z3012 27) 57),Z6999,(R u57 (R u27 Z3012 27) 57),(R u57 (R u27 Z3012 27) 57)⟩⟩,⟨⟨Z777,Z4558,(R (R Z7595 u21 21) u85 85),Z777⟩,⟨Z1513,Z5401,Z1513,Z1513⟩,⟨Z2427,Z6606,Z2427,Z2427⟩,⟨Z3245,(R (R Z7105 u21 21) u85 85),Z3245,Z3245⟩⟩⟩,⟨⟨⟨(R Z162 u8 8),Z3437,(R Z7249 u74 74),(R Z162 u8 8)⟩,⟨(R u91 Z982 91),(R (R Z4803 u8 8) u72 72),(R u91 Z982 91),(R u91 Z982 91)⟩,⟨Z1652,Z5958,Z1652,Z1652⟩,⟨(R u56 (R u52 Z2659 52) 56),(R (R Z6808 u21 21) u85 85),(R u56 (R u52 Z2659 52) 56),(R u56 (R u52 Z2659 52) 56)⟩⟩,⟨⟨(R u27 Z531 27),Z3718,Z7383,(R u27 Z531 27)⟩,⟨Z1199,(R (R Z4902 u8 8) u72 72),Z1199,Z1199⟩,⟨(R (R (R (R Z2060 u72 72) u102 102) u103 103) u120 120),(R (R (R Z6182 u21 21) u74 74) u85 85),(R (R (R (R Z2060 u72 72) u102 102) u103 103) u120 120),(R (R (R (R Z2060 u72 72) u102 102) u103 103) u120 120)⟩,⟨(R u56 Z2875 56),Z6924,(R u56 Z2875 56),(R u56 Z2875 56)⟩⟩,⟨⟨Z699,Z4082,(R (R Z7498 u21 21) u85 85),Z699⟩,⟨(R u91 Z1393 91),Z5180,(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨(R u37 Z2290 37),Z6357,(R u37 Z2290 37),(R u37 Z2290 37)⟩,⟨(R u121 Z3136 121),Z7036,(R u121 Z3136 121),(R u121 Z3136 121)⟩⟩,⟨⟨Z806,Z4638,Z7644,Z806⟩,⟨Z1530,Z5462,Z1530,Z1530⟩,⟨Z2455,Z6678,Z2455,Z2455⟩,⟨Z3270,Z7136,Z3270,Z3270⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3302,(R Z7177 u74 74),(R u65 Z21 65)⟩,⟨(R Z878 u85 85),(R (R Z4753 u8 8) u72 72),Z7745,(R Z878 u85 85)⟩,⟨(R u27 Z1558 27),Z5619,(R u27 Z1558 27),(R u27 Z1558 27)⟩,⟨(R u108 Z2480 108),(R (R Z6735 u21 21) u85 85),(R u108 Z2480 108),(R u108 Z2480 108)⟩⟩,⟨⟨(R u101 (R u65 Z227 65) 101),Z3495,(R (R Z7294 u21 21) u85 85),(R u101 (R u65 Z227 65) 101)⟩,⟨(R Z1040 u116 116),(R (R Z4838 u8 8) u72 72),(R Z1040 u116 116),(R Z1040 u116 116)⟩,⟨(R u99 Z1799 99),Z6028,(R u99 Z1799 99),(R u99 Z1799 99)⟩,⟨(R u101 Z2740 101),Z6857,(R u101 Z2740 101),(R u101 Z2740 101)⟩⟩,⟨⟨Z608,Z3823,(R (R Z7413 u21 21) u85 85),Z608⟩,⟨(R (R Z1251 u72 72) u120 120),Z5085,(R (R Z1251 u72 72) u120 120),(R (R Z1251 u72 72) u120 120)⟩,⟨(R u108 Z2155 108),(R Z6230 u74 74),(R u108 Z2155 108),(R u108 Z2155 108)⟩,⟨(R u121 Z2940 121),Z6951,(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨Z732,Z4246,Z7552,Z732⟩,⟨(R u91 Z1429 91),Z5305,(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨(R Z2354 u38 38),(R (R Z6430 u21 21) u85 85),(R Z2354 u38 38),(R Z2354 u38 38)⟩,⟨Z3184,Z7065,Z3184,Z3184⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3331,(R Z7199 u74 74),(R u1 Z42 1)⟩,⟨Z916,(R (R Z4770 u8 8) u72 72),Z7809,Z916⟩,⟨(R u91 Z1597 91),Z5751,(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨Z2574,(R Z6762 u74 74),Z2574,Z2574⟩⟩,⟨⟨(R Z322 u8 8),Z3591,(R (R Z7320 u21 21) u85 85),(R Z322 u8 8)⟩,⟨Z1134,(R (R Z4860 u8 8) u72 72),Z1134,Z1134⟩,⟨(R u99 Z1848 99),Z6090,(R u99 Z1848 99),(R u99 Z1848 99)⟩,⟨(R Z2804 u102 102),Z6886,(R Z2804 u102 102),(R Z2804 u102 102)⟩⟩,⟨⟨Z656,Z3876,Z7442,Z656⟩,⟨Z1331,Z5116,Z1331,Z1331⟩,⟨(R u108 Z2251 108),Z6264,(R u108 Z2251 108),(R u108 Z2251 108)⟩,⟨(R u121 Z2973 121),Z6974,(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩,⟨⟨Z760,Z4482,(R (R Z7577 u21 21) u85 85),Z760⟩,⟨Z1501,Z5373,Z1501,Z1501⟩,⟨Z2388,Z6513,Z2388,Z2388⟩,⟨Z3204,Z7087,Z3204,Z3204⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3384,(R (R (R Z7224 u21 21) u74 74) u85 85),(R u1 Z100 1)⟩,⟨Z934,(R (R Z4790 u8 8) u72 72),Z934,Z934⟩,⟨Z1640,Z5841,Z1640,Z1640⟩,⟨(R Z2642 u116 116),Z6788,(R Z2642 u116 116),(R Z2642 u116 116)⟩⟩,⟨⟨Z471,Z3661,Z7351,Z471⟩,⟨Z1168,(R (R Z4882 u8 8) u72 72),Z1168,Z1168⟩,⟨(R (R (R u101 (R Z1904 u97 97) 101) u102 102) u103 103),Z6152,(R (R (R u101 (R Z1904 u97 97) 101) u102 102) u103 103),(R (R (R u101 (R Z1904 u97 97) 101) u102 102) u103 103)⟩,⟨(R u56 Z2863 56),(R Z6909 u74 74),(R u56 Z2863 56),(R u56 Z2863 56)⟩⟩,⟨⟨Z680,(R (R Z4006 u8 8) u72 72),Z7480,Z680⟩,⟨(R u91 Z1380 91),Z5151,(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨(R u108 Z2267 108),Z6317,(R u108 Z2267 108),(R u108 Z2267 108)⟩,⟨(R u121 (R u91 Z3038 91) 121),Z7013,(R u121 (R u91 Z3038 91) 121),(R u121 (R u91 Z3038 91) 121)⟩⟩,⟨⟨Z783,Z4578,(R (R Z7610 u21 21) u85 85),Z783⟩,⟨Z1517,Z5415,Z1517,Z1517⟩,⟨(R Z2433 u103 103),Z6620,(R Z2433 u103 103),(R Z2433 u103 103)⟩,⟨Z3257,Z7110,Z3257,Z3257⟩⟩⟩,⟨⟨⟨(R Z167 u8 8),Z3446,(R Z7256 u74 74),(R Z167 u8 8)⟩,⟨Z1001,(R (R Z4807 u8 8) u72 72),Z1001,Z1001⟩,⟨Z1656,Z5966,Z1656,Z1656⟩,⟨(R u52 Z2663 52),(R (R Z6815 u21 21) u85 85),(R u52 Z2663 52),(R u52 Z2663 52)⟩⟩,⟨⟨(R u91 Z550 91),Z3742,Z7390,(R u91 Z550 91)⟩,⟨Z1203,Z4911,Z1203,Z1203⟩,⟨(R u121 Z2093 121),(R Z6192 u74 74),(R u121 Z2093 121),(R u121 Z2093 121)⟩,⟨(R u56 Z2879 56),Z6930,(R u56 Z2879 56),(R u56 Z2879 56)⟩⟩,⟨⟨Z706,Z4102,Z7504,Z706⟩,⟨(R u27 Z1397 27),Z5190,(R u27 Z1397 27),(R u27 Z1397 27)⟩,⟨(R u101 Z2310 101),Z6377,(R u101 Z2310 101),(R u101 Z2310 101)⟩,⟨(R u121 Z3143 121),(R (R (R Z7040 u21 21) u74 74) u85 85),(R u121 Z3143 121),(R u121 Z3143 121)⟩⟩,⟨⟨Z815,Z4662,Z7650,Z815⟩,⟨Z1535,Z5506,Z1535,Z1535⟩,⟨Z2463,Z6703,Z2463,Z2463⟩,⟨Z3274,Z7150,Z3274,Z3274⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R u56 Z3279 56),Z7162,(R u1 Z6 1)⟩,⟨(R Z825 u72 72),Z4686,Z7673,(R Z825 u72 72)⟩,⟨Z1542,Z5587,Z1542,Z1542⟩,⟨(R u108 Z2468 108),Z6719,(R u108 Z2468 108),(R u108 Z2468 108)⟩⟩,⟨⟨Z183,Z3465,(R Z7271 u74 74),Z183⟩,⟨Z1016,(R (R Z4815 u8 8) u72 72),Z1016,Z1016⟩,⟨Z1726,Z5990,Z1726,Z1726⟩,⟨(R u52 Z2671 52),Z6823,(R u52 Z2671 52),(R u52 Z2671 52)⟩⟩,⟨⟨Z560,Z3750,(R (R Z7398 u21 21) u85 85),Z560⟩,⟨Z1212,Z5072,Z1212,Z1212⟩,⟨(R u121 Z2109 121),(R Z6204 u74 74),(R u121 Z2109 121),(R u121 Z2109 121)⟩,⟨(R u57 Z2925 57),Z6935,(R u57 Z2925 57),(R u57 Z2925 57)⟩⟩,⟨⟨Z717,Z4150,Z7519,Z717⟩,⟨(R u27 Z1402 27),Z5199,(R u27 Z1402 27),(R u27 Z1402 27)⟩,⟨(R u101 Z2320 101),(R (R Z6402 u21 21) u85 85),(R u101 Z2320 101),(R u101 Z2320 101)⟩,⟨Z3158,(R Z7047 u74 74),Z3158,Z3158⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R Z3312 u120 120),(R Z7185 u74 74),(R u65 Z28 65)⟩,⟨Z901,(R (R Z4758 u8 8) u72 72),Z7757,Z901⟩,⟨(R u27 Z1570 27),Z5661,(R u27 Z1570 27),(R u27 Z1570 27)⟩,⟨(R u121 Z2525 121),(R Z6748 u74 74),(R u121 Z2525 121),(R u121 Z2525 121)⟩⟩,⟨⟨(R (R Z270 u8 8) u38 38),Z3542,Z7304,(R (R Z270 u8 8) u38 38)⟩,⟨Z1108,(R (R Z4844 u8 8) u72 72),Z1108,Z1108⟩,⟨(R (R u99 (R Z1813 u97 97) 99) u103 103),Z6040,(R (R u99 (R Z1813 u97 97) 99) u103 103),(R (R u99 (R Z1813 u97 97) 99) u103 103)⟩,⟨(R u56 Z2764 56),Z6869,(R u56 Z2764 56),(R u56 Z2764 56)⟩⟩,⟨⟨Z618,Z3858,(R (R Z7421 u21 21) u85 85),Z618⟩,⟨(R u57 (R u27 Z1267 27) 57),Z5091,(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,⟨(R Z2193 u44 44),Z6237,(R Z2193 u44 44),(R Z2193 u44 44)⟩,⟨(R u121 Z2945 121),Z6958,(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨Z744,Z4426,Z7560,Z744⟩,⟨(R Z1472 u21 21),Z5318,(R Z1472 u21 21),(R Z1472 u21 21)⟩,⟨Z2365,(R (R Z6445 u21 21) u85 85),Z2365,Z2365⟩,⟨Z3193,Z7070,Z3193,Z3193⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3352,(R Z7205 u74 74),(R u65 Z64 65)⟩,⟨Z923,(R (R Z4777 u8 8) u72 72),Z7817,Z923⟩,⟨Z1620,Z5760,Z1620,Z1620⟩,⟨Z2587,Z6769,Z2587,Z2587⟩⟩,⟨⟨(R (R Z348 u72 72) u103 103),Z3604,(R (R Z7327 u21 21) u85 85),(R (R Z348 u72 72) u103 103)⟩,⟨Z1139,(R (R Z4866 u8 8) u72 72),Z1139,Z1139⟩,⟨Z1857,Z6100,Z1857,Z1857⟩,⟨Z2843,Z6893,Z2843,Z2843⟩⟩,⟨⟨Z669,Z3883,Z7451,Z669⟩,⟨Z1355,Z5129,Z1355,Z1355⟩,⟨(R u108 Z2256 108),Z6276,(R u108 Z2256 108),(R u108 Z2256 108)⟩,⟨(R u121 Z2978 121),Z6982,(R u121 Z2978 121),(R u121 Z2978 121)⟩⟩,⟨⟨Z770,Z4522,(R (R Z7585 u21 21) u85 85),Z770⟩,⟨Z1506,Z5381,Z1506,Z1506⟩,⟨Z2404,Z6546,Z2404,Z2404⟩,⟨Z3209,Z7094,Z3209,Z3209⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3413,(R Z7233 u74 74),(R u65 Z125 65)⟩,⟨(R u27 Z947 27),(R (R Z4796 u8 8) u72 72),(R u27 Z947 27),(R u27 Z947 27)⟩,⟨Z1645,Z5890,Z1645,Z1645⟩,⟨(R u56 (R u52 Z2652 52) 56),Z6796,(R u56 (R u52 Z2652 52) 56),(R u56 (R u52 Z2652 52) 56)⟩⟩,⟨⟨Z481,Z3689,Z7360,Z481⟩,⟨Z1183,(R (R Z4889 u8 8) u72 72),Z1183,Z1183⟩,⟨(R u37 Z1973 37),Z6168,(R u37 Z1973 37),(R u37 Z1973 37)⟩,⟨(R u56 Z2868 56),(R Z6916 u74 74),(R u56 Z2868 56),(R u56 Z2868 56)⟩⟩,⟨⟨Z685,(R (R Z4026 u8 8) u72 72),Z7488,Z685⟩,⟨(R u91 Z1385 91),Z5162,(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨(R u108 Z2272 108),Z6340,(R u108 Z2272 108),(R u108 Z2272 108)⟩,⟨(R u108 Z3094 108),Z7025,(R u108 Z3094 108),(R u108 Z3094 108)⟩⟩,⟨⟨Z793,Z4598,(R (R Z7622 u21 21) u85 85),Z793⟩,⟨Z1522,Z5437,Z1522,Z1522⟩,⟨Z2439,Z6653,Z2439,Z2439⟩,⟨Z3263,Z7122,Z3263,Z3263⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3283,Z7170,(R u1 Z11 1)⟩,⟨(R Z829 u72 72),(R (R Z4733 u8 8) u72 72),Z7680,(R Z829 u72 72)⟩,⟨Z1547,Z5596,Z1547,Z1547⟩,⟨(R u108 Z2473 108),Z6725,(R u108 Z2473 108),(R u108 Z2473 108)⟩⟩,⟨⟨(R Z190 u72 72),Z3472,(R Z7282 u74 74),(R Z190 u72 72)⟩,⟨Z1027,(R (R Z4829 u8 8) u72 72),Z1027,Z1027⟩,⟨(R Z1737 u38 38),Z6005,(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨(R u37 Z2712 37),Z6833,(R u37 Z2712 37),(R u37 Z2712 37)⟩⟩,⟨⟨Z579,Z3757,Z7403,Z579⟩,⟨(R Z1222 u8 8),Z5076,(R Z1222 u8 8),(R Z1222 u8 8)⟩,⟨Z2135,(R Z6214 u74 74),Z2135,Z2135⟩,⟨(R u121 Z2932 121),Z6941,(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨Z721,Z4186,Z7529,Z721⟩,⟨(R u91 Z1422 91),Z5257,(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨Z2341,(R (R Z6417 u21 21) u85 85),Z2341,Z2341⟩,⟨Z3174,Z7054,Z3174,Z3174⟩⟩⟩,⟨⟨⟨Z35,(R Z3316 u120 120),(R (R (R Z7189 u21 21) u74 74) u85 85),Z35⟩,⟨Z907,(R (R Z4762 u8 8) u72 72),Z7766,Z907⟩,⟨(R u91 Z1584 91),Z5691,(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨Z2541,(R Z6752 u74 74),Z2541,Z2541⟩⟩,⟨⟨(R Z294 u72 72),Z3564,Z7310,(R Z294 u72 72)⟩,⟨Z1112,(R (R Z4849 u8 8) u72 72),Z1112,Z1112⟩,⟨Z1818,Z6062,Z1818,Z1818⟩,⟨Z2784,Z6875,Z2784,Z2784⟩⟩,⟨⟨Z643,Z3862,Z7428,Z643⟩,⟨(R u121 (R u91 Z1293 91) 121),Z5096,(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,⟨(R u108 (R u99 Z2198 99) 108),Z6245,(R u108 (R u99 Z2198 99) 108),(R u108 (R u99 Z2198 99) 108)⟩,⟨(R u57 Z2949 57),(R (R Z6963 u21 21) u85 85),(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩,⟨⟨Z752,Z4446,(R (R Z7567 u21 21) u85 85),Z752⟩,⟨Z1489,Z5338,Z1489,Z1489⟩,⟨Z2374,Z6464,Z2374,Z2374⟩,⟨Z3197,Z7076,Z3197,Z3197⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3372,(R Z7212 u74 74),(R u65 Z71 65)⟩,⟨Z927,(R (R Z4783 u8 8) u72 72),Z7840,Z927⟩,⟨Z1626,Z5786,Z1626,Z1626⟩,⟨(R Z2591 u116 116),Z6776,(R Z2591 u116 116),(R Z2591 u116 116)⟩⟩,⟨⟨(R u1 Z411 1),Z3620,Z7333,(R u1 Z411 1)⟩,⟨(R Z1143 u85 85),(R (R Z4873 u8 8) u72 72),(R Z1143 u85 85),(R Z1143 u85 85)⟩,⟨(R u37 Z1881 37),(R (R Z6118 u21 21) u85 85),(R u37 Z1881 37),(R u37 Z1881 37)⟩,⟨(R (R Z2855 u103 103) u120 120),Z6900,(R (R Z2855 u103 103) u120 120),(R (R Z2855 u103 103) u120 120)⟩⟩,⟨⟨Z673,(R (R Z3982 u8 8) u72 72),Z7465,Z673⟩,⟨(R u27 Z1362 27),Z5135,(R u27 Z1362 27),(R u27 Z1362 27)⟩,⟨(R u108 Z2260 108),Z6293,(R u108 Z2260 108),(R u108 Z2260 108)⟩,⟨(R u121 Z2982 121),Z6995,(R u121 Z2982 121),(R u121 Z2982 121)⟩⟩,⟨⟨Z774,Z4546,(R (R Z7591 u21 21) u85 85),Z774⟩,⟨Z1510,Z5388,Z1510,Z1510⟩,⟨Z2418,Z6566,Z2418,Z2418⟩,⟨Z3233,(R (R Z7099 u21 21) u85 85),Z3233,Z3233⟩⟩⟩,⟨⟨⟨(R u99 (R u65 Z130 65) 99),Z3432,(R Z7242 u74 74),(R u99 (R u65 Z130 65) 99)⟩,⟨(R u91 Z971 91),(R (R Z4800 u8 8) u72 72),(R u91 Z971 91),(R u91 Z971 91)⟩,⟨Z1649,Z5922,Z1649,Z1649⟩,⟨(R u52 Z2656 52),Z6805,(R u52 Z2656 52),(R u52 Z2656 52)⟩⟩,⟨⟨Z512,Z3696,Z7374,Z512⟩,⟨(R Z1195 u85 85),(R (R Z4895 u8 8) u72 72),(R Z1195 u85 85),(R Z1195 u85 85)⟩,⟨(R (R Z2033 u8 8) u38 38),(R Z6173 u74 74),(R (R Z2033 u8 8) u38 38),(R (R Z2033 u8 8) u38 38)⟩,⟨(R u56 (R u52 Z2872 52) 56),Z6920,(R u56 (R u52 Z2872 52) 56),(R u56 (R u52 Z2872 52) 56)⟩⟩,⟨⟨Z689,Z4062,(R (R Z7493 u21 21) u85 85),Z689⟩,⟨(R u91 Z1390 91),Z5175,(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨Z2276,(R (R Z6349 u21 21) u85 85),Z2276,Z2276⟩,⟨(R u57 Z3112 57),Z7030,(R u57 Z3112 57),(R u57 Z3112 57)⟩⟩,⟨⟨(R Z801 u8 8),Z4622,(R (R Z7632 u21 21) u85 85),(R Z801 u8 8)⟩,⟨Z1527,Z5451,Z1527,Z1527⟩,⟨Z2449,Z6664,Z2449,Z2449⟩,⟨Z3267,Z7132,Z3267,Z3267⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3294,(R Z7174 u74 74),(R u1 Z18 1)⟩,⟨(R u65 Z859 65),(R (R Z4748 u8 8) u72 72),Z7721,(R u65 Z859 65)⟩,⟨Z1551,Z5607,Z1551,Z1551⟩,⟨Z2477,(R Z6731 u74 74),Z2477,Z2477⟩⟩,⟨⟨(R u37 (R u1 Z201 1) 37),Z3488,(R Z7290 u74 74),(R u37 (R u1 Z201 1) 37)⟩,⟨(R Z1037 u116 116),(R (R Z4835 u8 8) u72 72),(R Z1037 u116 116),(R Z1037 u116 116)⟩,⟨(R (R Z1761 u97 97) u102 102),Z6018,(R (R Z1761 u97 97) u102 102),(R (R Z1761 u97 97) u102 102)⟩,⟨(R u101 Z2732 101),Z6843,(R u101 Z2732 101),(R u101 Z2732 101)⟩⟩,⟨⟨Z596,Z3799,Z7409,Z596⟩,⟨(R Z1248 u72 72),Z5081,(R Z1248 u72 72),(R Z1248 u72 72)⟩,⟨(R u108 Z2145 108),(R Z6223 u74 74),(R u108 Z2145 108),(R u108 Z2145 108)⟩,⟨(R u121 Z2936 121),Z6947,(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨Z726,Z4226,Z7543,Z726⟩,⟨(R u91 Z1426 91),Z5283,(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨(R Z2350 u38 38),(R (R Z6425 u21 21) u85 85),(R Z2350 u38 38),(R Z2350 u38 38)⟩,⟨Z3181,Z7058,Z3181,Z3181⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3322,(R Z7194 u74 74),(R u1 Z39 1)⟩,⟨Z911,(R (R Z4767 u8 8) u72 72),Z7805,Z911⟩,⟨(R u91 Z1591 91),Z5736,(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨(R u52 Z2557 52),(R Z6758 u74 74),(R u52 Z2557 52),(R u52 Z2557 52)⟩⟩,⟨⟨(R Z298 u102 102),Z3578,Z7317,(R Z298 u102 102)⟩,⟨(R Z1117 u21 21),(R (R Z4856 u8 8) u72 72),(R Z1117 u21 21),(R Z1117 u21 21)⟩,⟨(R u52 Z1837 52),Z6080,(R u52 Z1837 52),(R u52 Z1837 52)⟩,⟨(R (R Z2800 u102 102) u120 120),Z6882,(R (R Z2800 u102 102) u120 120),(R (R Z2800 u102 102) u120 120)⟩⟩,⟨⟨Z648,Z3873,Z7438,Z648⟩,⟨Z1324,Z5112,Z1324,Z1324⟩,⟨(R u99 Z2207 99),Z6261,(R u99 Z2207 99),(R u99 Z2207 99)⟩,⟨(R u57 Z2953 57),(R (R Z6969 u21 21) u85 85),(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨Z757,Z4466,(R (R Z7573 u21 21) u85 85),Z757⟩,⟨(R Z1498 u85 85),Z5354,(R Z1498 u85 85),(R Z1498 u85 85)⟩,⟨(R Z2380 u102 102),Z6494,(R Z2380 u102 102),(R Z2380 u102 102)⟩,⟨Z3201,Z7083,Z3201,Z3201⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3378,(R (R (R Z7219 u21 21) u74 74) u85 85),(R u1 Z90 1)⟩,⟨Z931,(R (R Z4787 u8 8) u72 72),Z7847,Z931⟩,⟨Z1634,Z5814,Z1634,Z1634⟩,⟨(R u99 Z2632 99),Z6783,(R u99 Z2632 99),(R u99 Z2632 99)⟩⟩,⟨⟨(R u65 Z450 65),Z3637,Z7340,(R u65 Z450 65)⟩,⟨Z1148,(R (R Z4877 u8 8) u72 72),Z1148,Z1148⟩,⟨(R u101 Z1901 101),Z6138,(R u101 Z1901 101),(R u101 Z1901 101)⟩,⟨(R u56 (R u52 Z2860 52) 56),(R Z6905 u74 74),(R u56 (R u52 Z2860 52) 56),(R u56 (R u52 Z2860 52) 56)⟩⟩,⟨⟨Z677,(R (R Z3994 u8 8) u72 72),Z7476,Z677⟩,⟨(R u27 Z1377 27),Z5147,(R u27 Z1377 27),(R u27 Z1377 27)⟩,⟨(R u108 Z2264 108),(R (R Z6300 u21 21) u85 85),(R u108 Z2264 108),(R u108 Z2264 108)⟩,⟨(R u57 (R u27 Z3014 27) 57),Z7000,(R u57 (R u27 Z3014 27) 57),(R u57 (R u27 Z3014 27) 57)⟩⟩,⟨⟨Z778,Z4562,(R (R Z7606 u21 21) u85 85),Z778⟩,⟨Z1514,Z5403,Z1514,Z1514⟩,⟨(R Z2429 u103 103),Z6608,(R Z2429 u103 103),(R Z2429 u103 103)⟩,⟨Z3246,(R (R Z7106 u21 21) u85 85),Z3246,Z3246⟩⟩⟩,⟨⟨⟨(R Z163 u8 8),Z3441,(R Z7251 u74 74),(R Z163 u8 8)⟩,⟨Z989,(R (R Z4804 u8 8) u72 72),Z989,Z989⟩,⟨Z1653,Z5960,Z1653,Z1653⟩,⟨(R u56 (R u52 Z2660 52) 56),(R (R Z6810 u21 21) u85 85),(R u56 (R u52 Z2660 52) 56),(R u56 (R u52 Z2660 52) 56)⟩⟩,⟨⟨(R u91 Z541 91),Z3719,Z7385,(R u91 Z541 91)⟩,⟨(R Z1200 u85 85),(R (R Z4903 u8 8) u72 72),(R Z1200 u85 85),(R Z1200 u85 85)⟩,⟨(R (R (R (R Z2061 u72 72) u102 102) u103 103) u120 120),(R Z6185 u74 74),(R (R (R (R Z2061 u72 72) u102 102) u103 103) u120 120),(R (R (R (R Z2061 u72 72) u102 102) u103 103) u120 120)⟩,⟨(R u56 (R u52 Z2876 52) 56),Z6926,(R u56 (R u52 Z2876 52) 56),(R u56 (R u52 Z2876 52) 56)⟩⟩,⟨⟨Z700,Z4090,(R (R Z7499 u21 21) u85 85),Z700⟩,⟨Z1394,Z5181,Z1394,Z1394⟩,⟨(R u37 Z2291 37),Z6362,(R u37 Z2291 37),(R u37 Z2291 37)⟩,⟨(R u121 Z3137 121),(R Z7037 u74 74),(R u121 Z3137 121),(R u121 Z3137 121)⟩⟩,⟨⟨Z807,Z4642,Z7646,Z807⟩,⟨Z1532,Z5463,Z1532,Z1532⟩,⟨(R Z2458 u44 44),Z6680,(R Z2458 u44 44),(R Z2458 u44 44)⟩,⟨Z3271,Z7146,Z3271,Z3271⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3303,(R Z7178 u74 74),(R u65 Z22 65)⟩,⟨Z883,(R (R Z4754 u8 8) u72 72),Z7746,Z883⟩,⟨(R u27 Z1560 27),Z5636,(R u27 Z1560 27),(R u27 Z1560 27)⟩,⟨Z2481,Z6737,Z2481,Z2481⟩⟩,⟨⟨(R u101 (R u65 Z233 65) 101),Z3512,Z7296,(R u101 (R u65 Z233 65) 101)⟩,⟨(R Z1041 u116 116),(R (R Z4839 u8 8) u72 72),(R Z1041 u116 116),(R Z1041 u116 116)⟩,⟨(R u99 Z1800 99),Z6030,(R u99 Z1800 99),(R u99 Z1800 99)⟩,⟨(R Z2748 u85 85),Z6858,(R Z2748 u85 85),(R Z2748 u85 85)⟩⟩,⟨⟨(R u108 Z609 108),Z3830,(R (R Z7415 u21 21) u85 85),(R u108 Z609 108)⟩,⟨(R (R Z1252 u72 72) u120 120),Z5086,(R (R Z1252 u72 72) u120 120),(R (R Z1252 u72 72) u120 120)⟩,⟨(R u108 Z2157 108),(R Z6232 u74 74),(R u108 Z2157 108),(R u108 Z2157 108)⟩,⟨(R u121 Z2941 121),Z6953,(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨Z733,Z4250,Z7554,Z733⟩,⟨(R u91 Z1430 91),Z5312,(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨(R Z2355 u38 38),(R (R Z6438 u21 21) u85 85),(R Z2355 u38 38),(R Z2355 u38 38)⟩,⟨Z3186,Z7066,Z3186,Z3186⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3337,(R Z7200 u74 74),(R u1 Z43 1)⟩,⟨Z918,(R (R Z4771 u8 8) u72 72),Z7810,Z918⟩,⟨(R u91 Z1598 91),Z5752,(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨Z2577,(R Z6763 u74 74),Z2577,Z2577⟩⟩,⟨⟨(R Z323 u8 8),Z3593,(R (R Z7321 u21 21) u85 85),(R Z323 u8 8)⟩,⟨Z1135,(R (R Z4861 u8 8) u72 72),Z1135,Z1135⟩,⟨(R u108 (R u99 Z1849 99) 108),Z6092,(R u108 (R u99 Z1849 99) 108),(R u108 (R u99 Z1849 99) 108)⟩,⟨(R (R Z2805 u102 102) u120 120),Z6887,(R (R Z2805 u102 102) u120 120),(R (R Z2805 u102 102) u120 120)⟩⟩,⟨⟨Z660,Z3879,Z7445,Z660⟩,⟨Z1344,Z5120,Z1344,Z1344⟩,⟨(R u108 Z2252 108),Z6269,(R u108 Z2252 108),(R u108 Z2252 108)⟩,⟨(R u121 Z2974 121),Z6976,(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩,⟨⟨Z761,Z4486,(R (R Z7578 u21 21) u85 85),Z761⟩,⟨Z1502,Z5376,Z1502,Z1502⟩,⟨Z2389,Z6524,Z2389,Z2389⟩,⟨Z3205,Z7089,Z3205,Z3205⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3385,(R (R (R Z7225 u21 21) u74 74) u85 85),(R u65 Z115 65)⟩,⟨Z935,(R (R Z4791 u8 8) u72 72),Z935,Z935⟩,⟨Z1641,Z5851,Z1641,Z1641⟩,⟨(R u56 (R u52 Z2648 52) 56),Z6790,(R u56 (R u52 Z2648 52) 56),(R u56 (R u52 Z2648 52) 56)⟩⟩,⟨⟨Z472,Z3663,Z7354,Z472⟩,⟨(R Z1170 u21 21),(R (R Z4883 u8 8) u72 72),(R Z1170 u21 21),(R Z1170 u21 21)⟩,⟨(R u37 Z1960 37),Z6160,(R u37 Z1960 37),(R u37 Z1960 37)⟩,⟨(R u56 (R u52 Z2864 52) 56),(R Z6911 u74 74),(R u56 (R u52 Z2864 52) 56),(R u56 (R u52 Z2864 52) 56)⟩⟩,⟨⟨Z681,(R (R Z4010 u8 8) u72 72),Z7481,Z681⟩,⟨(R u91 Z1381 91),Z5152,(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨(R u108 Z2268 108),Z6318,(R u108 Z2268 108),(R u108 Z2268 108)⟩,⟨(R u121 (R u91 Z3040 91) 121),Z7014,(R u121 (R u91 Z3040 91) 121),(R u121 (R u91 Z3040 91) 121)⟩⟩,⟨⟨Z784,Z4582,(R (R Z7611 u21 21) u85 85),Z784⟩,⟨Z1518,Z5416,Z1518,Z1518⟩,⟨(R Z2434 u103 103),Z6622,(R Z2434 u103 103),(R Z2434 u103 103)⟩,⟨Z3258,Z7112,Z3258,Z3258⟩⟩⟩,⟨⟨⟨Z175,Z3449,(R Z7266 u74 74),Z175⟩,⟨(R u52 Z1002 52),(R (R Z4810 u8 8) u72 72),(R u52 Z1002 52),(R u52 Z1002 52)⟩,⟨Z1657,Z5974,Z1657,Z1657⟩,⟨(R u56 (R u52 Z2664 52) 56),(R (R Z6816 u21 21) u85 85),(R u56 (R u52 Z2664 52) 56),(R u56 (R u52 Z2664 52) 56)⟩⟩,⟨⟨(R u91 Z554 91),Z3743,Z7391,(R u91 Z554 91)⟩,⟨(R u56 Z1205 56),Z4918,(R u56 Z1205 56),(R u56 Z1205 56)⟩,⟨(R u121 Z2096 121),(R Z6194 u74 74),(R u121 Z2096 121),(R u121 Z2096 121)⟩,⟨(R u57 Z2915 57),Z6931,(R u57 Z2915 57),(R u57 Z2915 57)⟩⟩,⟨⟨Z707,Z4110,Z7506,Z707⟩,⟨(R u27 Z1398 27),Z5191,(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨(R u101 Z2311 101),Z6381,(R u101 Z2311 101),(R u101 Z2311 101)⟩,⟨(R u121 Z3144 121),(R Z7041 u74 74),(R u121 Z3144 121),(R u121 Z3144 121)⟩⟩,⟨⟨Z816,Z4666,Z7661,Z816⟩,⟨Z1537,Z5507,Z1537,Z1537⟩,⟨Z2464,Z6706,Z2464,Z2464⟩,⟨(R u56 Z3275 56),Z7151,(R u56 Z3275 56),(R u56 Z3275 56)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3280,Z7164,(R u1 Z7 1)⟩,⟨Z826,Z4698,Z7675,Z826⟩,⟨Z1543,Z5591,Z1543,Z1543⟩,⟨Z2470,Z6720,Z2470,Z2470⟩⟩,⟨⟨Z187,Z3469,(R Z7278 u74 74),Z187⟩,⟨Z1018,(R (R Z4826 u8 8) u72 72),Z1018,Z1018⟩,⟨(R Z1733 u38 38),Z5992,(R Z1733 u38 38),(R Z1733 u38 38)⟩,⟨Z2700,Z6824,Z2700,Z2700⟩⟩,⟨⟨Z565,Z3752,Z7399,Z565⟩,⟨(R u56 Z1214 56),Z5073,(R u56 Z1214 56),(R u56 Z1214 56)⟩,⟨(R Z2112 u97 97),(R Z6209 u74 74),(R Z2112 u97 97),(R Z2112 u97 97)⟩,⟨(R u57 Z2929 57),Z6936,(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨(R Z718 u74 74),Z4154,Z7523,(R Z718 u74 74)⟩,⟨(R u27 Z1403 27),Z5205,(R u27 Z1403 27),(R u27 Z1403 27)⟩,⟨(R u101 Z2322 101),(R (R Z6405 u21 21) u85 85),(R u101 Z2322 101),(R u101 Z2322 101)⟩,⟨Z3161,(R Z7048 u74 74),Z3161,Z3161⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3313,(R Z7186 u74 74),(R u65 Z29 65)⟩,⟨Z904,(R (R Z4759 u8 8) u72 72),Z7758,Z904⟩,⟨(R u27 Z1571 27),Z5674,(R u27 Z1571 27),(R u27 Z1571 27)⟩,⟨(R u121 Z2529 121),(R Z6749 u74 74),(R u121 Z2529 121),(R u121 Z2529 121)⟩⟩,⟨⟨(R (R Z271 u8 8) u38 38),Z3545,(R (R Z7307 u21 21) u85 85),(R (R Z271 u8 8) u38 38)⟩,⟨Z1109,(R (R Z4846 u8 8) u72 72),Z1109,Z1109⟩,⟨(R (R u99 (R Z1814 u97 97) 99) u103 103),Z6044,(R (R u99 (R Z1814 u97 97) 99) u103 103),(R (R u99 (R Z1814 u97 97) 99) u103 103)⟩,⟨(R u56 Z2768 56),Z6871,(R u56 Z2768 56),(R u56 Z2768 56)⟩⟩,⟨⟨Z621,Z3859,(R (R Z7422 u21 21) u85 85),Z621⟩,⟨(R u57 (R u27 Z1269 27) 57),Z5092,(R u57 (R u27 Z1269 27) 57),(R u57 (R u27 Z1269 27) 57)⟩,⟨(R (R Z2194 u35 35) u44 44),Z6238,(R (R Z2194 u35 35) u44 44),(R (R Z2194 u35 35) u44 44)⟩,⟨Z2946,(R (R Z6959 u21 21) u85 85),Z2946,Z2946⟩⟩,⟨⟨Z747,Z4430,Z7564,Z747⟩,⟨Z1476,Z5325,Z1476,Z1476⟩,⟨Z2367,(R (R Z6448 u21 21) u85 85),Z2367,Z2367⟩,⟨Z3194,Z7071,Z3194,Z3194⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3353,(R Z7207 u74 74),(R u65 Z65 65)⟩,⟨Z924,(R (R Z4778 u8 8) u72 72),Z7834,Z924⟩,⟨Z1621,Z5774,Z1621,Z1621⟩,⟨(R Z2588 u116 116),Z6771,(R Z2588 u116 116),(R Z2588 u116 116)⟩⟩,⟨⟨(R (R Z349 u72 72) u103 103),Z3613,(R (R Z7329 u21 21) u85 85),(R (R Z349 u72 72) u103 103)⟩,⟨Z1140,(R (R Z4867 u8 8) u72 72),Z1140,Z1140⟩,⟨(R u108 Z1859 108),(R Z6102 u74 74),(R u108 Z1859 108),(R u108 Z1859 108)⟩,⟨Z2845,Z6896,Z2845,Z2845⟩⟩,⟨⟨Z670,Z3886,Z7452,Z670⟩,⟨(R Z1356 u74 74),Z5131,(R Z1356 u74 74),(R Z1356 u74 74)⟩,⟨(R u108 Z2257 108),Z6282,(R u108 Z2257 108),(R u108 Z2257 108)⟩,⟨(R u121 Z2979 121),Z6986,(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨Z771,Z4526,(R (R Z7586 u21 21) u85 85),Z771⟩,⟨Z1507,Z5383,Z1507,Z1507⟩,⟨Z2405,Z6550,Z2405,Z2405⟩,⟨Z3210,(R (R Z7095 u21 21) u85 85),Z3210,Z3210⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3415,(R Z7235 u74 74),(R u65 Z126 65)⟩,⟨(R u91 Z964 91),(R (R Z4797 u8 8) u72 72),(R u91 Z964 91),(R u91 Z964 91)⟩,⟨Z1646,Z5894,Z1646,Z1646⟩,⟨(R u56 (R u52 Z2653 52) 56),Z6800,(R u56 (R u52 Z2653 52) 56),(R u56 (R u52 Z2653 52) 56)⟩⟩,⟨⟨Z482,Z3690,Z7361,Z482⟩,⟨Z1184,(R (R Z4891 u8 8) u72 72),Z1184,Z1184⟩,⟨(R u37 Z1974 37),(R Z6169 u74 74),(R u37 Z1974 37),(R u37 Z1974 37)⟩,⟨(R u56 Z2869 56),Z6917,(R u56 Z2869 56),(R u56 Z2869 56)⟩⟩,⟨⟨Z686,(R (R Z4038 u8 8) u72 72),(R (R Z7489 u21 21) u85 85),Z686⟩,⟨(R u91 Z1387 91),Z5163,(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨(R u108 Z2273 108),Z6341,(R u108 Z2273 108),(R u108 Z2273 108)⟩,⟨(R u108 Z3097 108),Z7026,(R u108 Z3097 108),(R u108 Z3097 108)⟩⟩,⟨⟨Z796,Z4610,(R (R Z7624 u21 21) u85 85),Z796⟩,⟨Z1524,Z5441,Z1524,Z1524⟩,⟨Z2443,Z6654,Z2443,Z2443⟩,⟨Z3264,Z7126,Z3264,Z3264⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R u56 Z3284 56),Z7171,(R u1 Z15 1)⟩,⟨(R u1 Z833 1),(R (R Z4735 u8 8) u72 72),Z7691,(R u1 Z833 1)⟩,⟨Z1548,Z5600,Z1548,Z1548⟩,⟨(R u108 Z2474 108),Z6726,(R u108 Z2474 108),(R u108 Z2474 108)⟩⟩,⟨⟨Z191,Z3473,(R Z7284 u74 74),Z191⟩,⟨Z1029,(R (R Z4831 u8 8) u72 72),Z1029,Z1029⟩,⟨Z1752,Z6006,Z1752,Z1752⟩,⟨(R u37 Z2714 37),Z6836,(R u37 Z2714 37),(R u37 Z2714 37)⟩⟩,⟨⟨(R Z588 u44 44),Z3760,Z7405,(R Z588 u44 44)⟩,⟨Z1229,Z5077,Z1229,Z1229⟩,⟨(R Z2138 u44 44),(R Z6216 u74 74),(R Z2138 u44 44),(R Z2138 u44 44)⟩,⟨(R u121 Z2933 121),Z6943,(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨(R Z722 u74 74),Z4210,Z7530,(R Z722 u74 74)⟩,⟨(R u91 Z1423 91),Z5261,(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨Z2342,(R (R Z6418 u21 21) u85 85),Z2342,Z2342⟩,⟨Z3178,(R (R Z7055 u21 21) u85 85),Z3178,Z3178⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3317,(R Z7190 u74 74),(R u1 Z36 1)⟩,⟨Z908,(R (R Z4763 u8 8) u72 72),Z7767,Z908⟩,⟨(R u91 Z1585 91),Z5705,(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨(R u52 Z2544 52),(R Z6753 u74 74),(R u52 Z2544 52),(R u52 Z2544 52)⟩⟩,⟨⟨(R (R Z295 u72 72) u102 102),Z3570,Z7312,(R (R Z295 u72 72) u102 102)⟩,⟨Z1113,(R (R Z4852 u8 8) u72 72),Z1113,Z1113⟩,⟨(R u52 Z1830 52),Z6070,(R u52 Z1830 52),(R u52 Z1830 52)⟩,⟨Z2786,Z6876,Z2786,Z2786⟩⟩,⟨⟨Z644,Z3863,Z7429,Z644⟩,⟨(R u121 (R u91 Z1295 91) 121),Z5099,(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,⟨(R u108 (R u99 Z2201 99) 108),Z6249,(R u108 (R u99 Z2201 99) 108),(R u108 (R u99 Z2201 99) 108)⟩,⟨(R u57 Z2950 57),(R (R Z6965 u21 21) u85 85),(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨Z753,Z4458,(R (R Z7568 u21 21) u85 85),Z753⟩,⟨(R Z1494 u85 85),Z5341,(R Z1494 u85 85),(R Z1494 u85 85)⟩,⟨(R Z2376 u102 102),Z6469,(R Z2376 u102 102),(R Z2376 u102 102)⟩,⟨Z3198,Z7077,Z3198,Z3198⟩⟩⟩,⟨⟨⟨(R Z87 u74 74),Z3373,(R Z7213 u74 74),(R Z87 u74 74)⟩,⟨Z928,(R (R Z4784 u8 8) u72 72),Z7841,Z928⟩,⟨Z1627,Z5796,Z1627,Z1627⟩,⟨Z2592,Z6778,Z2592,Z2592⟩⟩,⟨⟨(R u1 Z417 1),Z3632,Z7335,(R u1 Z417 1)⟩,⟨(R Z1144 u85 85),(R (R Z4874 u8 8) u72 72),(R Z1144 u85 85),(R Z1144 u85 85)⟩,⟨(R u37 Z1882 37),Z6124,(R u37 Z1882 37),(R u37 Z1882 37)⟩,⟨(R (R Z2856 u103 103) u120 120),(R Z6901 u74 74),(R (R Z2856 u103 103) u120 120),(R (R Z2856 u103 103) u120 120)⟩⟩,⟨⟨Z674,(R (R Z3983 u8 8) u72 72),Z7466,Z674⟩,⟨(R u27 Z1363 27),Z5136,(R u27 Z1363 27),(R u27 Z1363 27)⟩,⟨(R u108 Z2261 108),Z6296,(R u108 Z2261 108),(R u108 Z2261 108)⟩,⟨Z2998,Z6996,Z2998,Z2998⟩⟩,⟨⟨Z775,Z4550,(R (R Z7592 u21 21) u85 85),Z775⟩,⟨Z1511,Z5389,Z1511,Z1511⟩,⟨Z2420,Z6568,Z2420,Z2420⟩,⟨Z3234,(R (R Z7101 u21 21) u85 85),Z3234,Z3234⟩⟩⟩,⟨⟨⟨Z141,Z3433,(R Z7245 u74 74),Z141⟩,⟨(R u91 Z977 91),(R (R Z4801 u8 8) u72 72),(R u91 Z977 91),(R u91 Z977 91)⟩,⟨Z1650,Z5930,Z1650,Z1650⟩,⟨(R u52 Z2657 52),(R (R Z6806 u21 21) u85 85),(R u52 Z2657 52),(R u52 Z2657 52)⟩⟩,⟨⟨(R u27 Z518 27),Z3710,Z7375,(R u27 Z518 27)⟩,⟨(R Z1197 u85 85),(R (R Z4896 u8 8) u72 72),(R Z1197 u85 85),(R Z1197 u85 85)⟩,⟨(R (R (R Z2058 u102 102) u103 103) u120 120),(R Z6176 u74 74),(R (R (R Z2058 u102 102) u103 103) u120 120),(R (R (R Z2058 u102 102) u103 103) u120 120)⟩,⟨(R u56 Z2873 56),Z6921,(R u56 Z2873 56),(R u56 Z2873 56)⟩⟩,⟨⟨Z690,Z4070,(R (R Z7495 u21 21) u85 85),Z690⟩,⟨(R u91 Z1391 91),Z5176,(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨(R u37 Z2278 37),(R (R Z6350 u21 21) u85 85),(R u37 Z2278 37),(R u37 Z2278 37)⟩,⟨(R u57 Z3118 57),Z7034,(R u57 Z3118 57),(R u57 Z3118 57)⟩⟩,⟨⟨(R Z803 u8 8),Z4626,Z7637,(R Z803 u8 8)⟩,⟨Z1528,Z5452,Z1528,Z1528⟩,⟨Z2450,Z6670,Z2450,Z2450⟩,⟨Z3268,Z7134,Z3268,Z3268⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3297,(R (R (R Z7175 u21 21) u74 74) u85 85),(R u65 Z19 65)⟩,⟨(R u65 Z866 65),(R (R Z4751 u8 8) u72 72),Z7742,(R u65 Z866 65)⟩,⟨Z1552,Z5611,Z1552,Z1552⟩,⟨(R u108 Z2478 108),Z6732,(R u108 Z2478 108),(R u108 Z2478 108)⟩⟩,⟨⟨(R u37 (R u1 Z207 1) 37),Z3489,(R Z7291 u74 74),(R u37 (R u1 Z207 1) 37)⟩,⟨(R Z1038 u116 116),(R (R Z4836 u8 8) u72 72),(R Z1038 u116 116),(R Z1038 u116 116)⟩,⟨(R Z1762 u97 97),Z6020,(R Z1762 u97 97),(R Z1762 u97 97)⟩,⟨(R u101 Z2734 101),Z6846,(R u101 Z2734 101),(R u101 Z2734 101)⟩⟩,⟨⟨(R u108 Z598 108),Z3803,(R (R Z7411 u21 21) u85 85),(R u108 Z598 108)⟩,⟨(R Z1249 u120 120),Z5082,(R Z1249 u120 120),(R Z1249 u120 120)⟩,⟨Z2148,(R Z6224 u74 74),Z2148,Z2148⟩,⟨(R u121 Z2938 121),Z6948,(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨Z728,Z4234,Z7544,Z728⟩,⟨(R u91 Z1427 91),Z5297,(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨(R Z2351 u38 38),(R (R Z6426 u21 21) u85 85),(R Z2351 u38 38),(R Z2351 u38 38)⟩,⟨Z3182,Z7060,Z3182,Z3182⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3326,(R Z7196 u74 74),(R u1 Z40 1)⟩,⟨Z913,(R (R Z4768 u8 8) u72 72),Z7806,Z913⟩,⟨(R u91 Z1592 91),Z5737,(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨Z2560,(R Z6759 u74 74),Z2560,Z2560⟩⟩,⟨⟨Z300,Z3579,Z7318,Z300⟩,⟨Z1132,(R (R Z4857 u8 8) u72 72),Z1132,Z1132⟩,⟨(R u99 Z1845 99),Z6082,(R u99 Z1845 99),(R u99 Z1845 99)⟩,⟨(R (R Z2802 u102 102) u120 120),Z6883,(R (R Z2802 u102 102) u120 120),(R (R Z2802 u102 102) u120 120)⟩⟩,⟨⟨Z650,Z3874,Z7439,Z650⟩,⟨Z1329,Z5113,Z1329,Z1329⟩,⟨(R u99 Z2214 99),Z6262,(R u99 Z2214 99),(R u99 Z2214 99)⟩,⟨(R u57 Z2955 57),(R (R Z6970 u21 21) u85 85),(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨Z758,Z4470,(R (R Z7575 u21 21) u85 85),Z758⟩,⟨(R Z1499 u85 85),Z5360,(R Z1499 u85 85),(R Z1499 u85 85)⟩,⟨(R Z2381 u102 102),Z6509,(R Z2381 u102 102),(R Z2381 u102 102)⟩,⟨Z3202,Z7084,Z3202,Z3202⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3380,(R (R (R Z7221 u21 21) u74 74) u85 85),(R u1 Z91 1)⟩,⟨Z932,(R (R Z4788 u8 8) u72 72),Z7848,Z932⟩,⟨Z1635,Z5815,Z1635,Z1635⟩,⟨(R u99 Z2636 99),Z6785,(R u99 Z2636 99),(R u99 Z2636 99)⟩⟩,⟨⟨(R Z455 u74 74),Z3639,Z7343,(R Z455 u74 74)⟩,⟨Z1158,(R (R Z4880 u8 8) u72 72),Z1158,Z1158⟩,⟨(R u101 Z1902 101),Z6146,(R u101 Z1902 101),(R u101 Z1902 101)⟩,⟨(R u56 Z2861 56),(R Z6906 u74 74),(R u56 Z2861 56),(R u56 Z2861 56)⟩⟩,⟨⟨Z678,(R (R Z3998 u8 8) u72 72),Z7477,Z678⟩,⟨(R u91 Z1378 91),Z5148,(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨(R u108 Z2265 108),Z6301,(R u108 Z2265 108),(R u108 Z2265 108)⟩,⟨(R u57 (R u27 Z3015 27) 57),Z7010,(R u57 (R u27 Z3015 27) 57),(R u57 (R u27 Z3015 27) 57)⟩⟩,⟨⟨Z780,Z4566,(R (R Z7607 u21 21) u85 85),Z780⟩,⟨Z1515,Z5405,Z1515,Z1515⟩,⟨(R Z2430 u103 103),Z6610,(R Z2430 u103 103),(R Z2430 u103 103)⟩,⟨Z3251,Z7107,Z3251,Z3251⟩⟩⟩,⟨⟨⟨(R Z164 u8 8),Z3443,(R Z7254 u74 74),(R Z164 u8 8)⟩,⟨Z992,(R (R Z4805 u8 8) u72 72),Z992,Z992⟩,⟨Z1654,(R Z5962 u74 74),Z1654,Z1654⟩,⟨(R u52 Z2661 52),(R (R Z6812 u21 21) u85 85),(R u52 Z2661 52),(R u52 Z2661 52)⟩⟩,⟨⟨(R u91 Z544 91),Z3722,Z7387,(R u91 Z544 91)⟩,⟨Z1201,Z4905,Z1201,Z1201⟩,⟨(R (R (R Z2062 u72 72) u103 103) u120 120),(R Z6189 u74 74),(R (R (R Z2062 u72 72) u103 103) u120 120),(R (R (R Z2062 u72 72) u103 103) u120 120)⟩,⟨(R u56 (R u52 Z2877 52) 56),Z6927,(R u56 (R u52 Z2877 52) 56),(R u56 (R u52 Z2877 52) 56)⟩⟩,⟨⟨Z701,Z4094,(R (R Z7500 u21 21) u85 85),Z701⟩,⟨(R u27 Z1395 27),Z5184,(R u27 Z1395 27),(R u27 Z1395 27)⟩,⟨(R u101 Z2304 101),Z6369,(R u101 Z2304 101),(R u101 Z2304 101)⟩,⟨(R u121 Z3138 121),(R Z7038 u74 74),(R u121 Z3138 121),(R u121 Z3138 121)⟩⟩,⟨⟨Z809,Z4646,Z7647,Z809⟩,⟨Z1533,Z5471,Z1533,Z1533⟩,⟨(R Z2460 u44 44),Z6682,(R Z2460 u44 44),(R Z2460 u44 44)⟩,⟨(R u56 Z3272 56),Z7147,(R u56 Z3272 56),(R u56 Z3272 56)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3306,(R Z7180 u74 74),(R u65 Z24 65)⟩,⟨Z894,(R (R Z4755 u8 8) u72 72),Z7747,Z894⟩,⟨(R u27 Z1564 27),Z5641,(R u27 Z1564 27),(R u27 Z1564 27)⟩,⟨Z2485,Z6738,Z2485,Z2485⟩⟩,⟨⟨(R u101 (R u65 Z238 65) 101),Z3527,Z7297,(R u101 (R u65 Z238 65) 101)⟩,⟨Z1095,(R (R Z4841 u8 8) u72 72),Z1095,Z1095⟩,⟨(R u99 Z1801 99),(R Z6034 u74 74),(R u99 Z1801 99),(R u99 Z1801 99)⟩,⟨Z2753,Z6860,Z2753,Z2753⟩⟩,⟨⟨(R u108 Z610 108),Z3833,(R (R Z7417 u21 21) u85 85),(R u108 Z610 108)⟩,⟨(R (R Z1253 u72 72) u120 120),Z5087,(R (R Z1253 u72 72) u120 120),(R (R Z1253 u72 72) u120 120)⟩,⟨Z2160,Z6233,Z2160,Z2160⟩,⟨(R u121 Z2942 121),Z6954,(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨Z735,Z4254,Z7555,Z735⟩,⟨Z1446,Z5314,Z1446,Z1446⟩,⟨Z2358,(R (R Z6441 u21 21) u85 85),Z2358,Z2358⟩,⟨Z3187,Z7067,Z3187,Z3187⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3339,(R Z7201 u74 74),(R u1 Z44 1)⟩,⟨Z920,(R (R Z4772 u8 8) u72 72),Z7811,Z920⟩,⟨Z1606,Z5754,Z1606,Z1606⟩,⟨Z2584,(R (R Z6766 u21 21) u85 85),Z2584,Z2584⟩⟩,⟨⟨(R Z324 u8 8),Z3596,(R (R Z7322 u21 21) u85 85),(R Z324 u8 8)⟩,⟨Z1136,(R (R Z4862 u8 8) u72 72),Z1136,Z1136⟩,⟨(R u99 Z1851 99),Z6094,(R u99 Z1851 99),(R u99 Z1851 99)⟩,⟨Z2806,(R (R Z6888 u21 21) u85 85),Z2806,Z2806⟩⟩,⟨⟨Z665,Z3880,Z7447,Z665⟩,⟨Z1348,Z5125,Z1348,Z1348⟩,⟨(R u108 Z2253 108),Z6270,(R u108 Z2253 108),(R u108 Z2253 108)⟩,⟨(R u121 Z2975 121),Z6977,(R u121 Z2975 121),(R u121 Z2975 121)⟩⟩,⟨⟨Z764,Z4502,(R (R Z7580 u21 21) u85 85),Z764⟩,⟨Z1503,Z5377,Z1503,Z1503⟩,⟨Z2392,Z6526,Z2392,Z2392⟩,⟨Z3206,Z7090,Z3206,Z3206⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3386,(R Z7228 u74 74),(R u65 Z116 65)⟩,⟨Z936,(R (R Z4792 u8 8) u72 72),Z936,Z936⟩,⟨Z1642,Z5854,Z1642,Z1642⟩,⟨(R u52 Z2649 52),Z6792,(R u52 Z2649 52),(R u52 Z2649 52)⟩⟩,⟨⟨Z475,Z3665,Z7356,Z475⟩,⟨Z1180,(R (R Z4886 u8 8) u72 72),Z1180,Z1180⟩,⟨(R u37 Z1961 37),Z6162,(R u37 Z1961 37),(R u37 Z1961 37)⟩,⟨(R u56 (R u52 Z2865 52) 56),(R Z6912 u74 74),(R u56 (R u52 Z2865 52) 56),(R u56 (R u52 Z2865 52) 56)⟩⟩,⟨⟨Z682,(R (R Z4014 u8 8) u72 72),Z7482,Z682⟩,⟨(R u91 Z1382 91),Z5154,(R u91 Z1382 91),(R u91 Z1382 91)⟩,⟨(R u108 Z2269 108),Z6325,(R u108 Z2269 108),(R u108 Z2269 108)⟩,⟨(R u121 (R u91 Z3041 91) 121),Z7015,(R u121 (R u91 Z3041 91) 121),(R u121 (R u91 Z3041 91) 121)⟩⟩,⟨⟨Z787,Z4586,(R (R Z7618 u21 21) u85 85),Z787⟩,⟨Z1519,Z5417,Z1519,Z1519⟩,⟨Z2435,Z6624,Z2435,Z2435⟩,⟨Z3259,Z7113,Z3259,Z3259⟩⟩⟩,⟨⟨⟨Z176,Z3460,(R Z7267 u74 74),Z176⟩,⟨(R u52 Z1005 52),(R (R Z4811 u8 8) u72 72),(R u52 Z1005 52),(R u52 Z1005 52)⟩,⟨Z1658,(R (R Z5977 u21 21) u85 85),Z1658,Z1658⟩,⟨(R u56 (R u52 Z2665 52) 56),(R (R Z6817 u21 21) u85 85),(R u56 (R u52 Z2665 52) 56),(R u56 (R u52 Z2665 52) 56)⟩⟩,⟨⟨(R u91 Z555 91),Z3745,Z7395,(R u91 Z555 91)⟩,⟨Z1206,Z5048,Z1206,Z1206⟩,⟨(R u121 Z2100 121),(R Z6201 u74 74),(R u121 Z2100 121),(R u121 Z2100 121)⟩,⟨(R u57 Z2916 57),Z6932,(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨Z711,Z4114,Z7507,Z711⟩,⟨(R u27 Z1399 27),Z5192,(R u27 Z1399 27),(R u27 Z1399 27)⟩,⟨(R u101 Z2313 101),Z6382,(R u101 Z2313 101),(R u101 Z2313 101)⟩,⟨(R u121 Z3149 121),(R Z7042 u74 74),(R u121 Z3149 121),(R u121 Z3149 121)⟩⟩,⟨⟨Z819,Z4669,Z7662,Z819⟩,⟨Z1538,Z5508,Z1538,Z1538⟩,⟨Z2465,Z6712,Z2465,Z2465⟩,⟨Z3276,Z7158,Z3276,Z3276⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p40122 ok40122)
