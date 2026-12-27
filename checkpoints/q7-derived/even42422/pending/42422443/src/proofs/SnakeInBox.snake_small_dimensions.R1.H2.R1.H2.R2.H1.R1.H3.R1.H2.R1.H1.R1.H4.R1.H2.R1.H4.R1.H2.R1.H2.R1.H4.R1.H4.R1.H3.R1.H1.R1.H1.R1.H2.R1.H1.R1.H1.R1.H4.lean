import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1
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
private def s25794 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 109962706092076) (lf 57349) (lf 57349)) (node (lf 1008911880453062808) (lf 8781541969884674048014) (lf 1008911880453062808) (lf 1008911880453062808)) (node (lf 1026937276696404100) (lf 1802332) (lf 1026937276696404100) (lf 1026937276696404100)) (lf 16443416757)) (node (node (lf 106507) (lf 8412553066105004310580) (lf 106507) (lf 106507)) (node (lf 828759099802157192) (lf 103364025614356) (lf 828759099802157192) (lf 828759099802157192)) (node (lf 9003002017000365523092) (lf 8781650085962545086532) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 1157564758855778496)) (node (node (lf 31337759285257) (lf 107761266884616) (lf 31337759285257) (lf 31337759285257)) (node (lf 103916265447589) (lf 8117450182627737239578) (lf 103916265447589) (lf 103916265447589)) (lf 70925010329681) (lf 3359031)) (node (node (lf 103914654638229) (lf 8781532961585907662860) (lf 103914654638229) (lf 103914654638229)) (node (lf 139100905971869) (lf 96768029491236) (lf 139100905971869) (lf 139100905971869)) (lf 1941613) (lf 3408231))) (node (node (node (lf 1089541) (lf 126455917625396) (lf 1089541) (lf 1089541)) (node (lf 88255274414894044026257412) (lf 6936669407425293664276) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 14027399367) (lf 7674728336952530599984) (lf 14027399367) (lf 14027399367)) (lf 70926889492573)) (node (node (lf 1215997190170861578) (lf 8707502788712033533960) (lf 1215997190170861578) (lf 1215997190170861578)) (node (lf 103915728511117) (lf 8781587009179482718228) (lf 103915728511117) (lf 103915728511117)) (node (lf 14295834777) (lf 9445732873716808532038) (lf 14295834777) (lf 14295834777)) (lf 3244301)) (node (node (lf 10805780617) (lf 8707863076682223829000) (lf 10805780617) (lf 10805780617)) (node (lf 1368215) (lf 8707863086577828479002) (lf 1368215) (lf 1368215)) (lf 17248821469) (lf 3195205)) (node (node (lf 52229017165851) (lf 6936642382528994508814) (lf 52229017165851) (lf 52229017165851)) (node (lf 12953575611) (lf 8117450188125295378468) (lf 12953575611) (lf 12953575611)) (lf 7449960551) (lf 3473779))) (node (node (node (lf 11074117765) (lf 139650862661696) (lf 11074117765) (lf 11074117765)) (node (lf 1368103) (lf 8707583860102396117012) (lf 1368103) (lf 1368103)) (node (lf 1630351) (lf 8707863098672456384560) (lf 1630351) (lf 1630351)) (lf 9445872513900345000124)) (node (node (lf 83418980732527781374738436) (lf 84671522357256) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 97318524477583) (lf 6936696432321592819738) (lf 97318524477583) (lf 97318524477583)) (node (lf 53332555817045) (lf 130856648556636) (lf 53332555817045) (lf 53332555817045)) (lf 3293461)) (node (node (lf 18143888236565) (lf 84671790792716) (lf 18143888236565) (lf 18143888236565)) (node (lf 16711688377) (lf 120957017227296) (lf 16711688377) (lf 16711688377)) (lf 126459139874978) (lf 3211601)) (node (node (lf 122606352326799) (lf 6936696425724523053070) (lf 122606352326799) (lf 122606352326799)) (node (lf 96718788228421268288241712) (lf 114361021104176) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (lf 8657936433) (lf 15033172035))) (node (node (node (lf 11208351879) (lf 138553901154406) (lf 11208351879) (lf 11208351879)) (node (lf 26940786663433) (lf 120956211920916) (lf 26940786663433) (lf 26940786663433)) (node (lf 1744981) (lf 122058407919676) (lf 1744981) (lf 1744981)) (lf 8658083965)) (node (node (lf 1677910035) (lf 120955406614536) (lf 1677910035) (lf 1677910035)) (node (lf 11215908654132681343016) (lf 129752707727386) (lf 11215908654132681343016) (lf 11215908654132681343016)) (lf 123160135106716) (lf 3277089)) (node (node (lf 33537050976269) (lf 107761535320076) (lf 33537050976269) (lf 33537050976269)) (node (lf 68723839311931) (lf 8191237162221244547104) (lf 68723839311931) (lf 68723839311931)) (lf 1062975421309026468) (lf 3244381)) (node (node (lf 35736342732825) (lf 130851414065166) (lf 35736342732825) (lf 35736342732825)) (node (lf 9445602264933595545760) (lf 129755526299716) (lf 9445602264933595545760) (lf 9445602264933595545760)) (lf 2007157) (lf 95668115193886)))) (node (node (node (node (lf 155655) (lf 105564793733166) (lf 155655) (lf 155655)) (node (lf 11208532131) (lf 120955809267726) (lf 11208532131) (lf 11208532131)) (node (lf 12027736542807803314182) (lf 1818718) (lf 12027736542807803314182) (lf 12027736542807803314182)) (lf 17249018101)) (node (node (lf 1206980094170578948) (lf 5682227753418909384712) (lf 1206980094170578948) (lf 1206980094170578948)) (node (lf 59926672416805) (lf 8191237155624174780436) (lf 59926672416805) (lf 59926672416805)) (node (lf 1540278906820018198) (lf 140750642741316) (lf 1540278906820018198) (lf 1540278906820018198)) (lf 3227907)) (node (node (lf 84122774184073) (lf 7674737322161552801800) (lf 84122774184073) (lf 84122774184073)) (node (lf 846777897163456660) (lf 8781532969282489057306) (lf 846777897163456660) (lf 846777897163456660)) (lf 53332555735073) (lf 3522871)) (node (node (lf 121508719763613) (lf 114358605185036) (lf 121508719763613) (lf 121508719763613)) (node (lf 9298023808194401632412) (lf 114360215797796) (lf 9298023808194401632412) (lf 9298023808194401632412)) (lf 59930565189677) (lf 3539303))) (node (node (node (lf 4630585349) (lf 105565599039546) (lf 4630585349) (lf 4630585349)) (node (lf 125906229436579) (lf 8117261028144852451348) (lf 125906229436579) (lf 125906229436579)) (node (lf 114912455598217) (lf 8707746005082144538672) (lf 114912455598217) (lf 114912455598217)) (lf 68726792364093)) (node (node (lf 1812111379) (lf 7674512142180183867400) (lf 1812111379) (lf 1812111379)) (node (lf 130304812884133) (lf 8781641052375011262484) (lf 130304812884133) (lf 130304812884133)) (node (lf 1008923978503880856) (lf 8781713137456840015942) (lf 1008923978503880856) (lf 1008923978503880856)) (lf 3162383)) (node (node (lf 1269787) (lf 130851011411976) (lf 1269787) (lf 1269787)) (node (lf 3825639465) (lf 130852219371546) (lf 3825639465) (lf 3825639465)) (lf 141302345474209) (lf 3342661)) (node (node (lf 17044242358287) (lf 8191020979543525720078) (lf 17044242358287) (lf 17044242358287)) (node (lf 12819325103) (lf 108862657576996) (lf 12819325103) (lf 12819325103)) (lf 7449927727) (lf 3408249))) (node (node (node (lf 13221798021) (lf 138551887888456) (lf 13221798021) (lf 13221798021)) (node (lf 6912532515) (lf 7231862348601457147924) (lf 6912532515) (lf 6912532515)) (node (lf 1071978771065127054) (lf 8781713125362212110384) (lf 1071978771065127054) (lf 1071978771065127054)) (lf 2089087)) (node (node (lf 99516339626131) (lf 90169080578056) (lf 99516339626131) (lf 99516339626131)) (node (lf 131403519221903) (lf 6493992588950267789338) (lf 131403519221903) (lf 131403519221903)) (node (lf 53332555767837) (lf 140752387571806) (lf 53332555767837) (lf 53332555767837)) (lf 3424537)) (node (node (lf 15944730714125) (lf 84671790792716) (lf 15944730714125) (lf 15944730714125)) (node (lf 1414197357230645274) (lf 130852622024736) (lf 1414197357230645274) (lf 1414197357230645274)) (lf 59930162274341) (lf 3162451)) (node (node (lf 122606218076303) (lf 7231862345302922264590) (lf 122606218076303) (lf 122606218076303)) (node (lf 106115691323553) (lf 129754184122416) (lf 106115691323553) (lf 106115691323553)) (lf 1657385143260282928) (lf 109961363914776))) (node (node (node (lf 9740205143286557491204) (lf 139654889193596) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 10920724719606218145828) (lf 130851816718356) (lf 10920724719606218145828) (lf 10920724719606218145828)) (node (lf 12544308438262509879316) (lf 7674737355146901635140) (lf 12544308438262509879316) (lf 12544308438262509879316)) (lf 8658034785)) (node (node (lf 5838659603) (lf 130851011411976) (lf 5838659603) (lf 5838659603)) (node (lf 106114751766697) (lf 7674638252865355120666) (lf 106114751766697) (lf 106114751766697)) (lf 1826911) (lf 3195173)) (node (node (lf 85837127663781805736280084) (lf 1146892) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 68723839311925) (lf 9445615759235775758368) (lf 68723839311925) (lf 68723839311925)) (lf 1612349146651181094) (lf 3162463)) (node (node (lf 10625756950164884652056) (lf 8707655914397899292686) (lf 10625756950164884652056) (lf 10625756950164884652056)) (node (lf 565315) (lf 122059079008326) (lf 565315) (lf 565315)) (lf 8389566549) (lf 136350046027806)))) (node (node (node (node (lf 77978150488493595035746308) (lf 136351119769646) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 24741763391523) (lf 9445732842930482954254) (lf 24741763391523) (lf 24741763391523)) (node (lf 1646665) (lf 1949806) (lf 1646665) (lf 1646665)) (lf 8523833403)) (node (node (lf 94568470126724) (lf 8781280757807751200776) (lf 94568470126724) (lf 94568470126724)) (node (lf 33538124849165) (lf 9445615752638705991700) (lf 33538124849165) (lf 33538124849165)) (node (lf 14967038103) (lf 114362497499206) (lf 14967038103) (lf 14967038103)) (lf 3547567)) (node (node (lf 10268893321) (lf 114358336749576) (lf 10268893321) (lf 10268893321)) (node (lf 1098981675319459988) (lf 8781541976481743814682) (lf 1098981675319459988) (lf 1098981675319459988)) (lf 12987084341976450596896) (lf 3309885)) (node (node (lf 121508719730829) (lf 122055186694156) (lf 121508719730829) (lf 121508719730829)) (node (lf 4362592303) (lf 129753378816036) (lf 4362592303) (lf 4362592303)) (lf 13429788191944845590572) (lf 3309933))) (node (node (node (lf 2483200005) (lf 138550948364346) (lf 2483200005) (lf 2483200005)) (node (lf 99517413499013) (lf 6051252713483388846100) (lf 99517413499013) (lf 99517413499013)) (node (lf 876635) (lf 8781541988576371720240) (lf 876635) (lf 876635)) (lf 141304224653533)) (node (node (lf 14161191059) (lf 8707529810309797806088) (lf 14161191059) (lf 14161191059)) (node (lf 1062952877965025444) (lf 8781650059574266019860) (lf 1062952877965025444) (lf 1062952877965025444)) (node (lf 6376104027) (lf 122059750096976) (lf 6376104027) (lf 6376104027)) (lf 3293455)) (node (node (lf 85232590957989897477251082) (lf 9445804897225986129928) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 3825541145) (lf 90170691190816) (lf 3825541145) (lf 3825541145)) (lf 141302345375905) (lf 3342663)) (node (node (lf 86441664369572614550798358) (lf 6493947546356924235790) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 17114325167) (lf 120957285662756) (lf 17114325167) (lf 17114325167)) (lf 139654017630382) (lf 3539321))) (node (node (node (lf 1543626759) (lf 138552693194836) (lf 1543626759) (lf 1543626759)) (node (lf 11745419427) (lf 90169885884436) (lf 11745419427) (lf 11745419427)) (node (lf 15034097864) (lf 8781532987974186729532) (lf 15034097864) (lf 15034097864)) (lf 141304358887647)) (node (node (lf 117110136316053) (lf 8191093033839028895752) (lf 117110136316053) (lf 117110136316053)) (node (lf 1071961176664227982) (lf 96767358402586) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 12839366271999406669852) (lf 140753327095916) (lf 12839366271999406669852) (lf 12839366271999406669852)) (lf 3195163)) (node (node (lf 51129237069837) (lf 8117288045344570212364) (lf 51129237069837) (lf 51129237069837)) (node (lf 138001528610971) (lf 8781442900588476366880) (lf 138001528610971) (lf 138001528610971)) (lf 130307497681061) (lf 3359063)) (node (node (lf 8191210140627843104918) (lf 96766553096206) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 106115557105825) (lf 1540156) (lf 106115557105825) (lf 106115557105825)) (lf 811091) (lf 92369446043676))) (node (node (node (lf 110512261111941) (lf 8264952078723155656732) (lf 110512261111941) (lf 110512261111941)) (node (lf 97318121824393) (lf 8117360107336654782484) (lf 97318121824393) (lf 97318121824393)) (node (lf 121510330785941) (lf 114362363281476) (lf 121510330785941) (lf 121510330785941)) (lf 141304359002337)) (node (node (lf 14429642899) (lf 8117360100739585015816) (lf 14429642899) (lf 14429642899)) (node (lf 105564995961004) (lf 8707655920994969059354) (lf 105564995961004) (lf 105564995961004)) (lf 12913288357932669026390) (lf 3408169)) (node (node (lf 121506840682651) (lf 8191147079233580695564) (lf 121506840682651) (lf 121506840682651)) (node (lf 139101174472891) (lf 8781587015776552484896) (lf 139101174472891) (lf 139101174472891)) (lf 130857387475110) (lf 3342687)) (node (node (lf 10625756967207516209176) (lf 8781496933888400261134) (lf 10625756967207516209176) (lf 10625756967207516209176)) (node (lf 1613893) (lf 140750776959046) (lf 1613893) (lf 1613893)) (lf 16712114405) (lf 102265856147496)))) (node (node (node (node (lf 1204359) (lf 105565196386356) (lf 1204359) (lf 1204359)) (node (lf 55528894308389) (lf 5903651739295679725588) (lf 55528894308389) (lf 55528894308389)) (node (lf 44535120437257) (lf 140753461313646) (lf 44535120437257) (lf 44535120437257)) (lf 17114816699)) (node (node (lf 94568470126724) (lf 6936615357632695353352) (lf 94568470126724) (lf 94568470126724)) (node (lf 11068532865974057410596) (lf 9445624759837960749076) (lf 11068532865974057410596) (lf 11068532865974057410596)) (node (lf 14430052505) (lf 8781641079862801956934) (lf 14430052505) (lf 14430052505)) (lf 3227913)) (node (node (lf 101715094446217) (lf 8707854069482969071624) (lf 101715094446217) (lf 101715094446217)) (node (lf 1515687) (lf 8781587012478017601562) (lf 1515687) (lf 1515687)) (lf 17248821471) (lf 3408193)) (node (node (lf 8117414155484147122316) (lf 140746884644876) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 8523341883) (lf 8781442902787499622436) (lf 8523341883) (lf 8523341883)) (lf 15906668716) (lf 3457393))) (node (node (node (lf 10000343173) (lf 123158187999296) (lf 10000343173) (lf 10000343173)) (node (lf 8412490009117514285188) (lf 7674566191972782178324) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 1958097) (lf 120958090969136) (lf 1958097) (lf 1958097)) (lf 139104664395965)) (node (node (lf 46730922074131) (lf 6493947543058389352456) (lf 46730922074131) (lf 46730922074131)) (node (lf 61026184060943) (lf 140747421515796) (lf 61026184060943) (lf 61026184060943)) (node (lf 6376087635) (lf 122060555403356) (lf 6376087635) (lf 6376087635)) (lf 3178773)) (node (node (lf 102265185861787) (lf 7674512144379207122956) (lf 102265185861787) (lf 102265185861787)) (node (lf 12416622745) (lf 103364830920736) (lf 12416622745) (lf 12416622745)) (lf 7181459491) (lf 3260747)) (node (node (lf 122606352326811) (lf 8191048001141289992206) (lf 122606352326811) (lf 122606352326811)) (node (lf 35738221944865) (lf 140748495257636) (lf 35738221944865) (lf 35738221944865)) (lf 8657952849) (lf 3359103))) (node (node (node (lf 10134560903) (lf 138553498501216) (lf 10134560903) (lf 10134560903)) (node (lf 15503515783) (lf 103364025614356) (lf 15503515783) (lf 15503515783)) (node (lf 6107619411) (lf 114361826410556) (lf 6107619411) (lf 6107619411)) (lf 1153061708313116862)) (node (node (lf 7822230220957885309074) (lf 96766150443016) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 3288719401) (lf 114359544709146) (lf 3288719401) (lf 3288719401)) (lf 139103322218709) (lf 3440927)) (node (node (lf 51129505521685) (lf 7231862344203410636812) (lf 51129505521685) (lf 51129505521685)) (node (lf 137451571470490) (lf 8781496943784004911136) (lf 137451571470490) (lf 137451571470490)) (lf 130307497435301) (lf 3490135)) (node (node (lf 1318945) (lf 120955809267726) (lf 1318945) (lf 1318945)) (node (lf 141300197695665) (lf 114362363281476) (lf 141300197695665) (lf 141300197695665)) (lf 2056419) (lf 109961632350236))) (node (node (node (lf 900812293645844612) (lf 8265006123018195828766) (lf 900812293645844612) (lf 900812293645844612)) (node (lf 101716705222793) (lf 8781442893991406600212) (lf 101716705222793) (lf 101716705222793)) (node (lf 14295802005) (lf 8707854102468317904964) (lf 14295802005) (lf 14295802005)) (lf 141304224555201)) (node (node (lf 7895918115861830975622) (lf 8117414143935113560072) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 33538930286629) (lf 8117414153830718210074) (lf 33538930286629) (lf 33538930286629)) (lf 1843297) (lf 3440943)) (node (node (lf 103914386186381) (lf 103363488743436) (lf 103914386186381) (lf 103914386186381)) (node (lf 139101174472885) (lf 8781650066171335786528) (lf 139101174472885) (lf 139101174472885)) (lf 8255283307) (lf 3391845)) (node (node (lf 1008894837821505688) (lf 8707745986390446866446) (lf 1008894837821505688) (lf 1008894837821505688)) (node (lf 125908377215173) (lf 129756331606096) (lf 125908377215173) (lf 125908377215173)) (lf 16980549845) (lf 139649252048936))))) (node (node (node (node (node (lf 155653) (lf 138550008840236) (lf 155653) (lf 155653)) (node (lf 2617548835) (lf 8117504219226196017166) (lf 2617548835) (lf 2617548835)) (node (lf 125358554259588) (lf 129757136912476) (lf 125358554259588) (lf 125358554259588)) (lf 2039929)) (node (node (lf 122891) (lf 9372080995515052818484) (lf 122891) (lf 122891)) (node (lf 1417261) (lf 8781496937186935144468) (lf 1417261) (lf 1417261)) (node (lf 1761367) (lf 9445732872617296904260) (lf 1761367) (lf 1761367)) (lf 1157563659344150720)) (node (node (lf 31338296188937) (lf 8707745983091911983112) (lf 31338296188937) (lf 31338296188937)) (node (lf 101716973625493) (lf 8191237158922709663770) (lf 101716973625493) (lf 101716973625493)) (lf 53332689952801) (lf 3424567)) (node (node (lf 121506840682645) (lf 8191246158425383026700) (lf 121506840682645) (lf 121506840682645)) (node (lf 139100905906333) (lf 103365099356196) (lf 139100905906333) (lf 139100905906333)) (lf 7315742821) (lf 3424615))) (node (node (node (lf 872488965) (lf 136351522422836) (lf 872488965) (lf 872488965)) (node (lf 88255274414894044227608580) (lf 7231817312605183361044) (lf 88255274414894044227608580) (lf 88255274414894044227608580)) (node (lf 114912455614601) (lf 8117450194722365145136) (lf 114912455614601) (lf 114912455614601)) (lf 70926889492541)) (node (node (lf 9961448981879698046982) (lf 8781289765007005958152) (lf 9961448981879698046982) (lf 9961448981879698046982)) (node (lf 130304812916909) (lf 8191345242015231868948) (lf 130304812916909) (lf 130304812916909)) (node (lf 16711950537) (lf 129755660517446) (lf 16711950537) (lf 16711950537)) (lf 3260685)) (node (node (lf 12416458905) (lf 8781650052977196253192) (lf 12416458905) (lf 12416458905)) (node (lf 104465954029718) (lf 8781650062872800903194) (lf 104465954029718) (lf 104465954029718)) (lf 15101304993) (lf 3227973)) (node (node (lf 18144022421519) (lf 7231790287708884205582) (lf 18144022421519) (lf 18144022421519)) (node (lf 12953575599) (lf 8191237164420267802660) (lf 12953575599) (lf 12953575599)) (lf 8523735147) (lf 3506547))) (node (node (node (lf 13221601413) (lf 123158724870216) (lf 13221601413) (lf 13221601413)) (node (lf 2751782947) (lf 90169885884436) (lf 2751782947) (lf 2751782947)) (node (lf 1958111) (lf 129754184122416) (lf 1958111) (lf 1958111)) (lf 9445872513899808129212)) (node (node (lf 83418980840614172431630340) (lf 8781343808202534502408) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 131403519221927) (lf 7231844337501482516506) (lf 131403519221927) (lf 131403519221927)) (node (lf 68725987057755) (lf 140752253354076) (lf 68725987057755) (lf 68725987057755)) (lf 3326229)) (node (node (lf 18143888236557) (lf 6936669403027247153164) (lf 18143888236557) (lf 18143888236557)) (node (lf 16711622825) (lf 122056528871456) (lf 16711622825) (lf 16711622825)) (lf 1876069) (lf 3244369)) (node (node (lf 122608365609119) (lf 7231844330904412749838) (lf 122608365609119) (lf 122608365609119)) (node (lf 96718788228421268288176160) (lf 120958090969136) (lf 96718788228421268288176160) (lf 96718788228421268288176160)) (lf 7315529777) (lf 1144001175226966046))) (node (node (node (lf 1122313) (lf 139653412798566) (lf 1122313) (lf 1122313)) (node (lf 26940786647049) (lf 122055723565076) (lf 26940786647049) (lf 26940786647049)) (node (lf 51132995625029) (lf 129754989428796) (lf 51132995625029) (lf 51132995625029)) (lf 8658083961)) (node (node (lf 2080579607) (lf 122054918258696) (lf 2080579607) (lf 2080579607)) (node (lf 97318524526761) (lf 130852219371546) (lf 97318524526761) (lf 97318524526761)) (lf 1135030266232471708) (lf 3326241)) (node (node (lf 51129237020685) (lf 108861046964236) (lf 51129237020685) (lf 51129237020685)) (node (lf 33539064504365) (lf 107762877497376) (lf 33539064504365) (lf 33539064504365)) (lf 1099004218327990436) (lf 3277149)) (node (node (lf 53328528777241) (lf 7231916388498450808846) (lf 53328528777241) (lf 53328528777241)) (node (lf 9445602264933595480224) (lf 130855037943876) (lf 9445602264933595480224) (lf 9445602264933595480224)) (lf 8121131109) (lf 105563719991326)))) (node (node (node (node (lf 286727) (lf 109962840309806) (lf 286727) (lf 286727)) (node (lf 15235063971) (lf 122055320911886) (lf 15235063971) (lf 15235063971)) (node (lf 12027736550504384708614) (lf 129757271130206) (lf 12027736550504384708614) (lf 12027736550504384708614)) (lf 17249018041)) (node (node (lf 1206988890263601156) (lf 7231754255613330292744) (lf 1206988890263601156) (lf 1206988890263601156)) (node (lf 33538393350157) (lf 107762072190996) (lf 33538393350157) (lf 33538393350157)) (node (lf 14967038163) (lf 8781713136357328388164) (lf 14967038163) (lf 14967038163)) (lf 3252619)) (node (node (lf 10268893333) (lf 8117459179931387346952) (lf 10268893333) (lf 10268893333)) (node (lf 1098981675520925860) (lf 9445615755937240875034) (lf 1098981675520925860) (lf 1098981675520925860)) (lf 70925010313249) (lf 3359035)) (node (node (lf 103914386137229) (lf 8781587004781436207116) (lf 103914386137229) (lf 103914386137229)) (node (lf 9298010295745849426076) (lf 120957285662756) (lf 9298010295745849426076) (lf 9298010295745849426076)) (lf 68726792478765) (lf 3441003))) (node (node (node (lf 1409392645) (lf 125356808634426) (lf 1409392645) (lf 1409392645)) (node (lf 99517413531813) (lf 8191048004439824875540) (lf 99517413531813) (lf 99517413531813)) (node (lf 13490495625) (lf 8781532981377116962864) (lf 13490495625) (lf 13490495625)) (lf 141304224768237)) (node (node (lf 10109185061857406386195) (lf 8117233999950018412552) (lf 10109185061857406386195) (lf 10109185061857406386195)) (node (lf 130303739076749) (lf 9445723839029763080212) (lf 130303739076749) (lf 130303739076749)) (node (lf 1117015867253227672) (lf 9445804931310846591046) (lf 1117015867253227672) (lf 1117015867253227672)) (lf 3211535)) (node (node (lf 17044376608787) (lf 140746616209416) (lf 17044376608787) (lf 17044376608787)) (node (lf 8120639541) (lf 140747824168986) (lf 8120639541) (lf 8120639541)) (lf 17248821457) (lf 3162439)) (node (node (lf 34636696870927) (lf 81373390077966) (lf 34636696870927) (lf 34636696870927)) (node (lf 12819325087) (lf 8781541981979301953572) (lf 12819325087) (lf 12819325087)) (lf 8523735087) (lf 3424633))) (node (node (node (lf 1105927) (lf 139651399532616) (lf 1105927) (lf 1105927)) (node (lf 6912598055) (lf 7674584206371291693076) (lf 6912598055) (lf 6912598055)) (node (lf 1712209) (lf 7305793462074738245692) (lf 1712209) (lf 1712209)) (lf 70927023726687)) (node (node (lf 86321931657349) (lf 7231862342004387381256) (lf 86321931657349) (lf 86321931657349)) (node (lf 1071961176731410598) (lf 7231862351899992031258) (lf 1071961176731410598) (lf 1071961176731410598)) (node (lf 68725987057693) (lf 8781713150650979549278) (lf 68725987057693) (lf 68725987057693)) (lf 3490073)) (node (node (lf 33537051025429) (lf 8781343810401557757964) (lf 33537051025429) (lf 33537051025429)) (node (lf 1414197357364863002) (lf 7231916398394055458848) (lf 1414197357364863002) (lf 1414197357364863002)) (lf 64328208785445) (lf 3391829)) (node (node (lf 122608365592731) (lf 8191093037137563779086) (lf 122608365592731) (lf 122608365592731)) (node (lf 141300197744817) (lf 107764756545596) (lf 141300197744817) (lf 141300197744817)) (lf 1657395038999150640) (lf 138548666662936))) (node (node (node (lf 9740205152082650513412) (lf 9371954879332323426328) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 10920724719606218145800) (lf 140747421515796) (lf 10920724719606218145800) (lf 10920724719606218145800)) (node (lf 14832804051) (lf 108864805060676) (lf 14832804051) (lf 14832804051)) (lf 8658034753)) (node (node (lf 5838725143) (lf 140746616209416) (lf 5838725143) (lf 5838725143)) (node (lf 864788446912544936) (lf 8117360110635189665818) (lf 864788446912544936) (lf 864788446912544936)) (lf 53332690034775) (lf 3227941)) (node (node (lf 88521223397525) (lf 130851279847436) (lf 88521223397525) (lf 88521223397525)) (node (lf 95507501207548606221221916) (lf 108862389141536) (lf 95507501207548606221221916) (lf 95507501207548606221221916)) (lf 130857387704518) (lf 3211615)) (node (node (lf 87046201075363972919820312) (lf 7231970431693979353102) (lf 87046201075363972919820312) (lf 87046201075363972919820312)) (node (lf 581699) (lf 1622086) (lf 581699) (lf 581699)) (lf 7852564565) (lf 138549069316126)))) (node (node (node (node (lf 1106053) (lf 138550143057966) (lf 1106053) (lf 1106053)) (node (lf 55528088969251) (lf 129751902421006) (lf 55528088969251) (lf 55528088969251)) (node (lf 44535120453701) (lf 2097280) (lf 44535120453701) (lf 44535120453701)) (lf 8255266875)) (node (node (lf 10470137988) (lf 5460875831733246869512) (lf 10470137988) (lf 10470137988)) (node (lf 59927477723173) (lf 8117459186528457113620) (lf 59927477723173) (lf 59927477723173)) (node (lf 999917328870719638) (lf 8707800060372300988486) (lf 999917328870719638) (lf 999917328870719638)) (lf 3383707)) (node (node (lf 88520954912905) (lf 8781587002582412951560) (lf 88520954912905) (lf 88520954912905)) (node (lf 516153) (lf 9445624763136495632410) (lf 516153) (lf 516153)) (lf 15101321437) (lf 3211583)) (node (node (lf 8117288054694580748428) (lf 8781650055176219508748) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 8523358271) (lf 130852890460196) (lf 8523358271) (lf 8523358271)) (lf 139104127590573) (lf 3285391))) (node (node (node (lf 4630683653) (lf 139650460008506) (lf 4630683653) (lf 4630683653)) (node (lf 125906229436549) (lf 87970862596116) (lf 125906229436549) (lf 125906229436549)) (node (lf 1486246157188874250) (lf 114361021104176) (lf 1486246157188874250) (lf 1486246157188874250)) (lf 141304224653501)) (node (node (lf 10403111059) (lf 8781316786604770230280) (lf 10403111059) (lf 10403111059)) (node (lf 1433647) (lf 9445732846229017837588) (lf 1433647) (lf 1433647)) (node (lf 6241869907) (lf 129756331606096) (lf 6241869907) (lf 6241869907)) (lf 3326223)) (node (node (lf 85232590957988797898440714) (lf 78074720927756) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (node (lf 8120639529) (lf 7674584212968361459744) (lf 8120639529) (lf 8120639529)) (lf 6913040483) (lf 3375433)) (node (node (lf 88521357615255) (lf 6936669404126758780942) (lf 88521357615255) (lf 88521357615255)) (node (lf 17114325151) (lf 122056797306916) (lf 17114325151) (lf 17114325151)) (lf 8657952877) (lf 3187075))) (node (node (node (lf 2617368583) (lf 139652339056726) (lf 2617368583) (lf 2617368583)) (node (lf 15503515811) (lf 8707601874500905631764) (lf 15503515811) (lf 15503515811)) (node (lf 5839167571) (lf 8117459208518689669180) (lf 5839167571) (lf 5839167571)) (lf 1153061709118554334)) (node (node (lf 117110136348821) (lf 90169080578056) (lf 117110136348821) (lf 117110136348821)) (node (lf 1450033) (lf 103364428267546) (lf 1450033) (lf 1450033)) (node (lf 12839492374438441861148) (lf 140753461313646) (lf 12839492374438441861148) (lf 12839492374438441861148)) (lf 3277083)) (node (node (lf 51131384569883) (lf 87970325725196) (lf 51131384569883) (lf 51131384569883)) (node (lf 104466222637210) (lf 7231970441589584003104) (lf 104466222637210) (lf 104466222637210)) (lf 125909316706469) (lf 3408215)) (node (node (lf 8191210140627843104910) (lf 103363622961166) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 141300197728433) (lf 129754989428796) (lf 141300197728433) (lf 141300197728433)) (lf 1666398940121808978) (lf 94568469331996))) (node (node (node (lf 110512261243017) (lf 9371954881531346681884) (lf 110512261243017) (lf 110512261243017)) (node (lf 101716705222821) (lf 8191147083631627206676) (lf 101716705222821) (lf 101716705222821)) (node (lf 14832804037) (lf 8781587035567761784900) (lf 14832804037) (lf 14832804037)) (lf 141304359002305)) (node (node (lf 10671546503) (lf 96766150443016) (lf 10671546503) (lf 10671546503)) (node (lf 105564995961000) (lf 8781442897289941483546) (lf 105564995961000) (lf 105564995961000)) (lf 12913288357932669026334) (lf 3457321)) (node (node (lf 86322065875085) (lf 96766418878476) (lf 86322065875085) (lf 86322065875085)) (node (lf 103916399665325) (lf 9445669802431304302624) (lf 103916399665325) (lf 103916399665325)) (lf 1071983720075411622) (lf 3490145)) (node (node (lf 106113677910173) (lf 7674728318260832927758) (lf 106113677910173) (lf 106113677910173)) (node (lf 11953868501719538221060) (lf 120960238452816) (lf 11953868501719538221060) (lf 11953868501719538221060)) (lf 16712114389) (lf 105564391079976)))) (node (node (node (node (lf 1335431) (lf 109963242962996) (lf 1335431) (lf 1335431)) (node (lf 88253503491431971867082756) (lf 6051225691885624573972) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 1477224663142154248) (lf 7231970450385677025328) (lf 1477224663142154248) (lf 1477224663142154248)) (lf 139654890217658)) (node (node (lf 1171471) (lf 7231763262812585050120) (lf 1171471) (lf 1171471)) (node (lf 103915728511141) (lf 8117504222524730900500) (lf 103915728511141) (lf 103915728511141)) (node (lf 15101239497) (lf 122059079008326) (lf 15101239497) (lf 15101239497)) (lf 3326217)) (node (node (lf 10268876937) (lf 8781641045777941495816) (lf 10268876937) (lf 10268876937)) (node (lf 1515671) (lf 120956614574106) (lf 1515671) (lf 1515671)) (lf 15101321377) (lf 3522881)) (node (node (lf 8117414157133615890572) (lf 5682263785514463297550) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 4228243487) (lf 7231970443788607258660) (lf 4228243487) (lf 4228243487)) (lf 16913375404) (lf 3482023))) (node (node (node (lf 11074084997) (lf 126456722931776) (lf 11074084997) (lf 11074084997)) (node (lf 8412526037914533249156) (lf 8117288049742616723476) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 1712271) (lf 8707854091473201627184) (lf 1712271) (lf 1712271)) (lf 139104127525053)) (node (node (lf 46731190542357) (lf 7231817306008113594376) (lf 46731190542357) (lf 46731190542357)) (node (lf 61026049777679) (lf 8781713109969049321492) (lf 61026049777679) (lf 61026049777679)) (node (lf 8255168603) (lf 8781650099156684619868) (lf 8255168603) (lf 8255168603)) (lf 3195157)) (node (node (lf 102265051635858) (lf 81373255860236) (lf 102265051635858) (lf 102265051635858)) (node (lf 16711622837) (lf 107762877497376) (lf 16711622837) (lf 16711622837)) (lf 15504023779) (lf 3293515)) (node (node (lf 88521357582479) (lf 84671925010446) (lf 88521357582479) (lf 88521357582479)) (node (lf 70922862567473) (lf 8781713118765142343716) (lf 70922862567473) (lf 70922862567473)) (lf 8657952817) (lf 3383707))) (node (node (node (lf 11208302727) (lf 139653010145376) (lf 11208302727) (lf 11208302727)) (node (lf 8486285992611741450374) (lf 107762072190996) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 102157552558725185994768402) (lf 8191345264005464424508) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (lf 1148555359906676926)) (node (node (lf 7822230218758660702340) (lf 103363220307976) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 4362477615) (lf 120956614574106) (lf 4362477615) (lf 4362477615)) (lf 139103322218653) (lf 3522847)) (node (node (lf 33537319477261) (lf 7674584201973245181964) (lf 33537319477261) (lf 33537319477261)) (node (lf 1548349) (lf 7305793446681575456800) (lf 1548349) (lf 1548349)) (lf 134705543946405) (lf 3539287)) (node (node (lf 18144022470681) (lf 122055320911886) (lf 18144022470681) (lf 18144022470681)) (node (lf 141300197695649) (lf 120959433146436) (lf 141300197695649) (lf 141300197695649)) (lf 2056403) (lf 116558702215196))) (node (node (node (lf 7379454317793297612932) (lf 8412724190796216795166) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 828759099802173604) (lf 7231970434992514236436) (lf 828759099802173604) (lf 828759099802173604)) (node (lf 16443416725) (lf 8781641078763290329156) (lf 16443416725) (lf 16443416725)) (lf 1157564759124410592)) (node (node (lf 1253401) (lf 103363220307976) (lf 1253401) (lf 1253401)) (node (lf 33538661720085) (lf 103364428267546) (lf 33538661720085) (lf 33538661720085)) (lf 53332690051153) (lf 3522863)) (node (node (lf 121506572230797) (lf 8781496932788888633356) (lf 121506572230797) (lf 121506572230797)) (node (lf 106115557073053) (lf 129753110380576) (lf 106115557073053) (lf 106115557073053)) (lf 7449960547) (lf 3424613)) (node (node (lf 8265006124671624773784) (lf 8781532962685419290638) (lf 8265006124671624773784) (lf 8265006124671624773784)) (node (lf 125358554284229) (lf 130855843250256) (lf 125358554284229) (lf 125358554284229)) (lf 16980549813) (lf 98967589650476))))) (node (node (node (node (node (lf 286725) (lf 98967723868206) (lf 286725) (lf 286725)) (node (lf 6644080675) (lf 114358739402766) (lf 6644080675) (lf 6644080675)) (node (lf 1630279) (lf 130856648556636) (lf 1630279) (lf 1630279)) (lf 1693423836756607032)) (node (node (lf 221195) (lf 9298167925027583557696) (lf 221195) (lf 221195)) (node (lf 33538393350181) (lf 7674728321559367811092) (lf 33538393350181) (lf 33538393350181)) (node (lf 52232641470535) (lf 129755526299716) (lf 52232641470535) (lf 52232641470535)) (lf 3162371)) (node (node (lf 10330428900450345598996) (lf 8781532959386884407304) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 103915996881045) (lf 107762474844186) (lf 103915996881045) (lf 103915996881045)) (lf 70925010329633) (lf 3473719)) (node (node (lf 103914654638221) (lf 108861046964236) (lf 103914654638221) (lf 103914654638221)) (node (lf 7084401006900703232156) (lf 107763145932836) (lf 7084401006900703232156) (lf 7084401006900703232156)) (lf 8389501035) (lf 3457383))) (node (node (node (lf 1409359877) (lf 138550545711156) (lf 1409359877) (lf 1409359877)) (node (lf 99517145063587) (lf 7305604288900155785236) (lf 99517145063587) (lf 99517145063587)) (node (lf 13490512009) (lf 8191237171017337569328) (lf 13490512009) (lf 13490512009)) (lf 70926889361469)) (node (node (lf 95668115988614) (lf 81372987424776) (lf 95668115988614) (lf 95668115988614)) (node (lf 130304007577741) (lf 120956211920916) (lf 130304007577741) (lf 130304007577741)) (node (lf 15101141145) (lf 130855172161606) (lf 15101141145) (lf 15101141145)) (lf 3293453)) (node (node (lf 12416393353) (lf 9445732839631948070920) (lf 12416393353) (lf 12416393353)) (node (lf 1515577) (lf 9445732849527552720922) (lf 1515577) (lf 1515577)) (lf 141302345474257) (lf 3260741)) (node (node (lf 34636831121423) (lf 7674512145478718750734) (lf 34636831121423) (lf 34636831121423)) (node (lf 12953575583) (lf 107763145932836) (lf 12953575583) (lf 12953575583)) (lf 7449960495) (lf 3252619))) (node (node (node (lf 11074183301) (lf 125357748158536) (lf 11074183301) (lf 11074183301)) (node (lf 3154452519) (lf 6493992585651732906004) (lf 3154452519) (lf 3154452519)) (node (lf 1826959) (lf 130853695766576) (lf 1826959) (lf 1826959)) (lf 9335178535360133824700)) (node (node (lf 83418980840616371454885892) (lf 7674566185375712411656) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 105015240155279) (lf 8117288053041151606810) (lf 105015240155279) (lf 105015240155279)) (node (lf 53332555816989) (lf 129757271130206) (lf 53332555816989) (lf 53332555816989)) (lf 3375385)) (node (node (lf 33537319477275) (lf 7674539165976971395084) (lf 33537319477275) (lf 33537319477275)) (node (lf 67624059232283) (lf 1310752) (lf 67624059232283) (lf 67624059232283)) (lf 59930162520133) (lf 3260753)) (node (node (lf 87421577519247) (lf 8117288046444081840142) (lf 87421577519247) (lf 87421577519247)) (node (lf 96718788228421268019740704) (lf 122057602613296) (lf 96718788228421268019740704) (lf 96718788228421268019740704)) (lf 8657707057) (lf 85772107743256))) (node (node (node (lf 40134926082057) (lf 138555109113976) (lf 40134926082057) (lf 40134926082057)) (node (lf 31338833158153) (lf 1212436) (lf 31338833158153) (lf 31338833158153)) (node (lf 64327672045637) (lf 130854501072956) (lf 64327672045637) (lf 64327672045637)) (lf 8658083937)) (node (node (lf 5838675991) (lf 1114120) (lf 5838675991) (lf 5838675991)) (node (lf 106114751783085) (lf 7231916395095520575514) (lf 106114751783085) (lf 106114751783085)) (lf 138553499295900) (lf 3359011)) (node (node (lf 51131384569877) (lf 120955675049996) (lf 51131384569877) (lf 51131384569877)) (node (lf 68723570860085) (lf 8707745996286051516448) (lf 68723570860085) (lf 68723570860085)) (lf 1099008066820014244) (lf 3293533)) (node (node (lf 53330676293657) (lf 8117360104038119899150) (lf 53330676293657) (lf 53330676293657)) (node (lf 9445602264933327044768) (lf 140750642741316) (lf 9445602264933327044768) (lf 9445602264933327044768)) (lf 8121131093) (lf 123155906297886)))) (node (node (node (node (lf 548871) (lf 123156980039726) (lf 548871) (lf 548871)) (node (lf 124255955353763) (lf 8707863079980758712334) (lf 124255955353763) (lf 124255955353763)) (node (lf 127007083520135) (lf 130856782774366) (lf 127007083520135) (lf 127007083520135)) (lf 140754200461496)) (node (node (lf 1206988891270258698) (lf 7305541231908302716936) (lf 1206988891270258698) (lf 1206988891270258698)) (node (lf 59927477755949) (lf 8707745989688981749780) (lf 59927477755949) (lf 59927477755949)) (node (lf 14430134471) (lf 9445804930211334963268) (lf 14430134471) (lf 14430134471)) (lf 3326211)) (node (node (lf 88520954929289) (lf 108860778528776) (lf 88520954929289) (lf 88520954929289)) (node (lf 1098981675520925844) (lf 7674737332057157451802) (lf 1098981675520925844) (lf 1098981675520925844)) (lf 70925010214945) (lf 3391803)) (node (node (lf 121506572181645) (lf 120955675049996) (lf 121506572181645) (lf 121506572181645)) (node (lf 9298023808193998979228) (lf 122056797306916) (lf 9298023808193998979228) (lf 9298023808193998979228)) (lf 8389501029) (lf 3539307))) (node (node (node (lf 2483134469) (lf 126456320278586) (lf 2483134469) (lf 2483134469)) (node (lf 125905692598437) (lf 84672327663636) (lf 125905692598437) (lf 125905692598437)) (node (lf 14027399305) (lf 8117459201921619902512) (lf 14027399305) (lf 14027399305)) (lf 139105067180253)) (node (node (lf 10134659219) (lf 8191020976244990836744) (lf 10134659219) (lf 10134659219)) (node (lf 130304812884109) (lf 122055723565076) (lf 130304812884109) (lf 130304812884109)) (node (lf 1117010369560772760) (lf 120960238452816) (lf 1117010369560772760) (lf 1117010369560772760)) (lf 3244303)) (node (node (lf 50031738740763) (lf 8781713103371979554824) (lf 50031738740763) (lf 50031738740763)) (node (lf 4362543145) (lf 8781713113267584204826) (lf 4362543145) (lf 4362543145)) (lf 15101206689) (lf 3211591)) (node (node (lf 52228882915343) (lf 8707529813608332689422) (lf 52228882915343) (lf 52228882915343)) (node (lf 17114325179) (lf 114360215797796) (lf 17114325179) (lf 17114325179)) (lf 61030076833839) (lf 3449251))) (node (node (node (lf 1006706695) (lf 123159530176596) (lf 1006706695) (lf 1006706695)) (node (lf 11745435815) (lf 8117306064141126238228) (lf 11745435815) (lf 11745435815)) (node (lf 6510223433) (lf 8117450201319434911804) (lf 6510223433) (lf 6510223433)) (lf 14093889002893577404478)) (node (node (lf 99516339658901) (lf 7674584199774221926408) (lf 99516339658901) (lf 99516339658901)) (node (lf 1071953480082833550) (lf 8191093043734633545754) (lf 1071953480082833550) (lf 1071953480082833550)) (node (lf 68725718556701) (lf 9445804944504986124382) (lf 68725718556701) (lf 68725718556701)) (lf 3522841)) (node (node (lf 51129237069845) (lf 6936696424625011425292) (lf 51129237069845) (lf 51129237069845)) (node (lf 105016045559963) (lf 7674638256163890004000) (lf 105016045559963) (lf 105016045559963)) (lf 13134604257418382426148) (lf 3424597)) (node (node (lf 7010483411371519295630) (lf 8707601871202370748430) (lf 7010483411371519295630) (lf 7010483411371519295630)) (node (lf 141300197744801) (lf 108864268189756) (lf 141300197744801) (lf 141300197744801)) (lf 958563) (lf 139648178307096))) (node (node (node (lf 9740205152083657170950) (lf 9150359765465805717532) (lf 9740205152083657170950) (lf 9740205152083657170950)) (node (lf 97318121824421) (lf 7231916391796985692180) (lf 97318121824421) (lf 97318121824421)) (node (lf 14295916741) (lf 8781541999571487998020) (lf 14295916741) (lf 14295916741)) (lf 70926620958785)) (node (node (lf 10671562903) (lf 7231916385199915925512) (lf 10671562903) (lf 10671562903)) (node (lf 864788446912544936) (lf 8191147086930162090010) (lf 864788446912544936) (lf 864788446912544936)) (lf 53332690001951) (lf 3309861)) (node (node (lf 88521223397517) (lf 7231916387398939181068) (lf 88521223397517) (lf 88521223397517)) (node (lf 95509714816837451367415836) (lf 8191291205416773091360) (lf 95509714816837451367415836) (lf 95509714816837451367415836)) (lf 130857387704486) (lf 3277151)) (node (node (lf 10625756967207516225564) (lf 8117414147233648443406) (lf 10625756967207516225564) (lf 10625756967207516225564)) (node (lf 680003) (lf 129755660517446) (lf 680003) (lf 680003)) (lf 7852564533) (lf 139648580960286)))) (node (node (node (node (lf 1204357) (lf 139649654702126) (lf 1204357) (lf 1204357)) (node (lf 55528357404707) (lf 130851414065166) (lf 55528357404707) (lf 55528357404707)) (node (lf 40136939708425) (lf 130857722298476) (lf 40136939708425) (lf 40136939708425)) (lf 17114833147)) (node (node (lf 11543879812) (lf 5682236760618164142088) (lf 11543879812) (lf 11543879812)) (node (lf 59926403915789) (lf 108861583835156) (lf 59926403915789) (lf 59926403915789)) (node (lf 16711868629) (lf 8191345269503022563398) (lf 16711868629) (lf 16711868629)) (lf 3178761)) (node (node (lf 101715631349909) (lf 8191345235418162102280) (lf 101715631349909) (lf 101715631349909)) (node (lf 1396149973103722518) (lf 8117504225823265783834) (lf 1396149973103722518) (lf 1396149973103722518)) (lf 141302345490653) (lf 3350935)) (node (node (lf 8117414157133615939732) (lf 129751768203276) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 4228341807) (lf 7231916400593078714404) (lf 4228341807) (lf 4228341807)) (lf 16913375460) (lf 3375473))) (node (node (node (lf 4630814725) (lf 109964048269376) (lf 4630814725) (lf 4630814725)) (node (lf 6641602578041397330052) (lf 6936696429023057936404) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 1712327) (lf 8781587024572645507120) (lf 1712327) (lf 1712327)) (lf 141304224522429)) (node (node (lf 1220629) (lf 9445399573259522048008) (lf 1220629) (lf 1220629)) (node (lf 26941189316623) (lf 129752305074196) (lf 26941189316623) (lf 26941189316623)) (node (lf 8255152219) (lf 130855843250256) (lf 8255152219) (lf 8255152219)) (lf 3358995)) (node (node (lf 837756402579759250) (lf 8781289767206029213708) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 12953526453) (lf 90170691190816) (lf 12953526453) (lf 12953526453)) (lf 6778806307) (lf 3162443)) (node (node (lf 88521357615247) (lf 7231817309306648477710) (lf 88521357615247) (lf 88521357615247)) (node (lf 1581121) (lf 8781650068370359042084) (lf 1581121) (lf 1581121)) (lf 7449976913) (lf 3219847))) (node (node (node (lf 4764852231) (lf 125359358771296) (lf 4764852231) (lf 4764852231)) (node (lf 11745419399) (lf 8781388850795878055956) (lf 11745419399) (lf 11745419399)) (node (lf 6107603027) (lf 108864268189756) (lf 6107603027) (lf 6107603027)) (lf 1153061709118554302)) (node (node (lf 6641530511650192507012) (lf 8707601867903835865096) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 26941189365801) (lf 107762474844186) (lf 26941189365801) (lf 26941189365801)) (lf 12839492372788973043740) (lf 3326235)) (node (node (lf 18143888187405) (lf 8781370831999322030092) (lf 18143888187405) (lf 18143888187405)) (node (lf 137451705696443) (lf 8117414157129253093408) (lf 137451705696443) (lf 137451705696443)) (lf 134706081079493) (lf 3424599)) (node (node (lf 8191210140627843072142) (lf 107761669537806) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 141300197728417) (lf 130854501072956) (lf 141300197728417) (lf 141300197728417)) (lf 2056437) (lf 95667980976156))) (node (node (node (lf 756688309476966532) (lf 8264925058224903012382) (lf 756688309476966532) (lf 756688309476966532)) (node (lf 97318121808009) (lf 96766955749396) (lf 97318121808009) (lf 97318121808009)) (node (lf 14832803989) (lf 8191345268403510935620) (lf 14832803989) (lf 14832803989)) (lf 141304224751841)) (node (node (lf 14429708439) (lf 8781442887394336833544) (lf 14429708439) (lf 14429708439)) (node (lf 105564995944616) (lf 7231970438291049119770) (lf 105564995944616) (lf 105564995944616)) (lf 12913288357932668993566) (lf 3506473)) (node (node (lf 103914386186389) (lf 7231970430594467725324) (lf 103914386186389) (lf 103914386186389)) (node (lf 139100906021037) (lf 120957017227296) (lf 139100906021037) (lf 139100906021037)) (lf 7449976939) (lf 3514795)) (node (node (lf 123708011454621) (lf 8191237152325639897102) (lf 123708011454621) (lf 123708011454621)) (node (lf 11953940559313576148996) (lf 122059750096976) (lf 11953940559313576148996) (lf 11953940559313576148996)) (lf 16712114357) (lf 109962437656616)))) (node (node (node (node (lf 1335443) (lf 123157382692916) (lf 1335443) (lf 1335443)) (node (lf 88255274414894044227608610) (lf 84672327663636) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 13490512069) (lf 103365904662576) (lf 13490512069) (lf 13490512069)) (lf 2072701)) (node (node (lf 1215988393071165446) (lf 8190993954647226564616) (lf 1215988393071165446) (lf 1215988393071165446)) (node (lf 97318390243469) (lf 114359142055956) (lf 97318390243469) (lf 97318390243469)) (node (lf 15101239449) (lf 8707863110767084290118) (lf 15101239449) (lf 15101239449)) (lf 3178765)) (node (node (lf 12416393365) (lf 9445723832432693313544) (lf 12416393365) (lf 12416393365)) (node (lf 1564839) (lf 8781641055673546145818) (lf 1564839) (lf 1564839)) (lf 141302345490641) (lf 3547567)) (node (node (lf 1302559) (lf 6051198666989325418510) (lf 1302559) (lf 1302559)) (node (lf 8523341871) (lf 103365099356196) (lf 8523341871) (lf 8523341871)) (lf 138554371768492) (lf 3359091))) (node (node (node (lf 13221568645) (lf 136352327729216) (lf 13221568645) (lf 13221568645)) (node (lf 8412526040113556504708) (lf 8191075026037589147668) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 1827015) (lf 8781641067768174051376) (lf 1827015) (lf 1827015)) (lf 9445872513900345131228)) (node (node (lf 46732801155093) (lf 7674539163777948139528) (lf 46732801155093) (lf 46732801155093)) (node (lf 61027123585039) (lf 9445795896623801139220) (lf 61027123585039) (lf 61027123585039)) (node (lf 6376087579) (lf 9445732885811436437596) (lf 6376087579) (lf 6376087579)) (lf 3227925)) (node (node (lf 102265185853586) (lf 8781316788803793485836) (lf 102265185853586) (lf 102265185853586)) (node (lf 12953526441) (lf 108862389141536) (lf 12953526441) (lf 12953526441)) (lf 15369789603) (lf 3342667)) (node (node (lf 122606352326807) (lf 8707556835206096961550) (lf 122606352326807) (lf 122606352326807)) (node (lf 70922862567457) (lf 103365904662576) (lf 70922862567457) (lf 70922862567457)) (lf 7449747505) (lf 3441023))) (node (node (node (lf 13355786375) (lf 136354743648356) (lf 13355786375) (lf 13355786375)) (node (lf 1384489) (lf 108861583835156) (lf 1384489) (lf 1384489)) (node (lf 14430134419) (lf 120958896275516) (lf 14430134419) (lf 14430134419)) (lf 2105473)) (node (node (lf 7822230220957683957892) (lf 108860778528776) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 3288703017) (lf 122056126218266) (lf 3288703017) (lf 3288703017)) (lf 139103053717661) (lf 3178785)) (node (node (lf 51129505521677) (lf 90169349013516) (lf 51129505521677) (lf 51129505521677)) (node (lf 35738222026805) (lf 7674728328156437577760) (lf 35738222026805) (lf 35738222026805)) (lf 1099008066820260036) (lf 3178845)) (node (node (lf 53328528793629) (lf 1163278) (lf 53328528793629) (lf 53328528793629)) (node (lf 141300197630113) (lf 122058944790596) (lf 141300197630113) (lf 141300197630113)) (lf 1859795) (lf 123155772080156))) (node (node (node (lf 900812294652502150) (lf 9371954882630858309662) (lf 900812294652502150) (lf 900812294652502150)) (node (lf 792726454291169416) (lf 7305757411287486660628) (lf 792726454291169416) (lf 792726454291169416)) (node (lf 134705007206597) (lf 122058944790596) (lf 134705007206597) (lf 134705007206597)) (lf 1157564759124410560)) (node (node (lf 18143619768329) (lf 8781496930589865377800) (lf 18143619768329) (lf 18143619768329)) (node (lf 11363716799950966136852) (lf 8781496940485470027802) (lf 11363716799950966136852) (lf 11363716799950966136852)) (lf 70925010329693) (lf 3309873)) (node (node (lf 121508719730843) (lf 7674728317161321299980) (lf 121508719730843) (lf 121508719730843)) (node (lf 139101174472861) (lf 130852622024736) (lf 139101174472861) (lf 139101174472861)) (lf 8255299691) (lf 3457381)) (node (node (lf 1008911880453079196) (lf 7674737325460087685134) (lf 1008911880453079196) (lf 1008911880453079196)) (node (lf 116561655931012) (lf 140751448047696) (lf 116561655931012) (lf 116561655931012)) (lf 16443547861) (lf 102266124582956))))) (node (node (node (node (node (lf 548869) (lf 102266258800686) (lf 548869) (lf 548869)) (node (lf 1306097770557636643) (lf 8191345238716696985614) (lf 1306097770557636643) (lf 1306097770557636643)) (node (lf 12027664485213765386246) (lf 140752253354076) (lf 12027664485213765386246) (lf 12027664485213765386246)) (lf 206716307144760)) (node (node (lf 1155085) (lf 9371954901322555981888) (lf 1155085) (lf 1155085)) (node (lf 26941055082509) (lf 8117450179329202356244) (lf 26941055082509) (lf 26941055082509)) (node (lf 1540282755446358038) (lf 130855037943876) (lf 1540282755446358038) (lf 1540282755446358038)) (lf 3195139)) (node (node (lf 88520954929301) (lf 9445615746041636225032) (lf 88520954929301) (lf 88520954929301)) (node (lf 134702322458773) (lf 8707745992987516633114) (lf 134702322458773) (lf 134702322458773)) (lf 70925010313297) (lf 3506487)) (node (node (lf 121506840682637) (lf 8117504218126684389388) (lf 121506840682637) (lf 121506840682637)) (node (lf 9298023808194401697948) (lf 108862657576996) (lf 9298023808194401697948) (lf 9298023808194401697948)) (lf 7315742765) (lf 3506535))) (node (node (node (lf 2483101701) (lf 139650057355316) (lf 2483101701) (lf 2483101701)) (node (lf 99517413499043) (lf 7674539170375017906196) (lf 99517413499043) (lf 99517413499043)) (node (lf 14027399365) (lf 107763951239216) (lf 14027399365) (lf 14027399365)) (lf 68727329235005)) (node (node (lf 1204243) (lf 7231790284410349322248) (lf 1204243) (lf 1204243)) (node (lf 103915460010125) (lf 8707854076080038838292) (lf 103915460010125) (lf 103915460010125)) (node (lf 1117015867253227720) (lf 140750776959046) (lf 1117015867253227720) (lf 1117015867253227720)) (lf 3326221)) (node (node (lf 6789122479188201341064) (lf 129751499767816) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 4362543157) (lf 129752707727386) (lf 4362543157) (lf 4362543157)) (lf 123709890896033) (lf 3293509)) (node (node (lf 52229017165839) (lf 8117234003248553295886) (lf 52229017165839) (lf 52229017165839)) (node (lf 17114341567) (lf 8781532974780047196196) (lf 17114341567) (lf 17114341567)) (lf 8523735143) (lf 3375481))) (node (node (node (lf 13221666949) (lf 126457259802696) (lf 13221666949) (lf 13221666949)) (node (lf 6912548903) (lf 6936714443421567451156) (lf 6912548903) (lf 6912548903)) (node (lf 1958031) (lf 140749300564016) (lf 1958031) (lf 1958031)) (lf 9445872510601273245884)) (node (node (lf 86321931657363) (lf 87970057289736) (lf 86321931657363) (lf 86321931657363)) (node (lf 131404458762415) (lf 87971265249306) (lf 131404458762415) (lf 131404458762415)) (node (lf 51133398294557) (lf 130856782774366) (lf 51133398294557) (lf 51133398294557)) (lf 3408153)) (node (node (lf 51129505521691) (lf 8117261023746805940236) (lf 51129505521691) (lf 51129505521691)) (node (lf 1414197357364871227) (lf 129753110380576) (lf 1414197357364871227) (lf 1414197357364871227)) (lf 64328745918533) (lf 3342673)) (node (node (lf 105014032031887) (lf 87970459942926) (lf 105014032031887) (lf 105014032031887)) (node (lf 96718788228420168508112928) (lf 1441840) (lf 96718788228420168508112928) (lf 96718788228420168508112928)) (lf 1657395038999380016) (lf 95667712540696))) (node (node (node (lf 9740061028098481635332) (lf 139654620758136) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 31339370061833) (lf 129752305074196) (lf 31339370061833) (lf 31339370061833)) (node (lf 51132995510293) (lf 140750105870396) (lf 51132995510293) (lf 51132995510293)) (lf 8658067553)) (node (node (lf 2080563219) (lf 129751499767816) (lf 2080563219) (lf 2080563219)) (node (lf 106114751783081) (lf 7305703371390492999706) (lf 106114751783081) (lf 106114751783081)) (lf 138553297895580) (lf 3457315)) (node (node (lf 51131384569869) (lf 122055186694156) (lf 51131384569869) (lf 51131384569869)) (node (lf 35738221977645) (lf 8781532972581023940640) (lf 35738221977645) (lf 35738221977645)) (lf 1892455) (lf 3342685)) (node (node (lf 10625612834976808796184) (lf 96766553096206) (lf 10625612834976808796184) (lf 10625612834976808796184)) (node (lf 9445602263833815416992) (lf 120959567364166) (lf 9445602263833815416992) (lf 9445602263833815416992)) (lf 8121131061) (lf 125354929586206)))) (node (node (node (node (lf 286739) (lf 126455514972206) (lf 286739) (lf 286739)) (node (lf 1351717) (lf 8781650056275731136526) (lf 1351717) (lf 1351717)) (node (lf 1035945575462789254) (lf 1933420) (lf 1035945575462789254) (lf 1035945575462789254)) (lf 2056315)) (node (node (lf 9887652997285959254020) (lf 76974940848136) (lf 9887652997285959254020) (lf 9887652997285959254020)) (node (lf 59926672416781) (lf 8781532965983954173972) (lf 59926672416781) (lf 59926672416781)) (node (lf 14967038151) (lf 8191291226307494019142) (lf 14967038151) (lf 14967038151)) (lf 3514795)) (node (node (lf 10805780631) (lf 8191291192222633558024) (lf 10805780631) (lf 10805780631)) (node (lf 1098979476296204436) (lf 108861986488346) (lf 1098979476296204436) (lf 1098979476296204436)) (lf 12987084341976450695200) (lf 3195197)) (node (node (lf 121508719730837) (lf 8781641047976964751372) (lf 121508719730837) (lf 121508719730837)) (node (lf 4362592315) (lf 1343524) (lf 4362592315) (lf 4362592315)) (lf 7315693613) (lf 3244397))) (node (node (node (lf 4630618117) (lf 136351925076026) (lf 4630618117) (lf 4630618117)) (node (lf 125906229469349) (lf 8781343814799604269076) (lf 125906229469349) (lf 125906229469349)) (node (lf 936859236700815496) (lf 108863462883376) (lf 936859236700815496) (lf 936859236700815496)) (lf 139105067049149)) (node (node (lf 10403094675) (lf 81372987424776) (lf 10403094675) (lf 10403094675)) (node (lf 846773498580074636) (lf 8707863083279293595668) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 1117015867118911640) (lf 8781641085360360095824) (lf 1117015867118911640) (lf 1117015867118911640)) (lf 3260687)) (node (node (lf 85232590831888008332066826) (lf 9445795890026731372552) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 8120705081) (lf 9445795899922336022554) (lf 8120705081) (lf 8120705081)) (lf 17248821409) (lf 3227975)) (node (node (lf 86441664234464075638292494) (lf 84671925010446) (lf 86441664234464075638292494) (lf 86441664234464075638292494)) (node (lf 12819226783) (lf 8781587017975575740452) (lf 12819226783) (lf 12819226783)) (lf 17114718383) (lf 3473785))) (node (node (node (lf 4764803079) (lf 125358553464916) (lf 4764803079) (lf 4764803079)) (node (lf 15503532199) (lf 8191093040436098662420) (lf 15503532199) (lf 15503532199)) (node (lf 184724396580936) (lf 107764756545596) (lf 184724396580936) (lf 184724396580936)) (lf 14093889002893577273406)) (node (node (lf 117108525703317) (lf 8117306057544056471560) (lf 117108525703317) (lf 117108525703317)) (node (lf 1071961176731410574) (lf 90170288537626) (lf 1071961176731410574) (lf 1071961176731410574)) (node (lf 12839492374438441861204) (lf 130857722298476) (lf 12839492374438441861204) (lf 12839492374438441861204)) (lf 3162395)) (node (node (lf 33537051025421) (lf 7231844329804901122060) (lf 33537051025421) (lf 33537051025421)) (node (lf 138001528627387) (lf 96767761055776) (lf 138001528627387) (lf 138001528627387)) (lf 130307497681093) (lf 3490133)) (node (node (lf 8191075032088930599054) (lf 8781388847497343172622) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 106115557171377) (lf 120958896275516) (lf 106115557171377) (lf 106115557171377)) (lf 1007699) (lf 86871887822876))) (node (node (node (lf 9740205152083657170948) (lf 7084360458003596869660) (lf 9740205152083657170948) (lf 9740205152083657170948)) (node (lf 92919941079177) (lf 7674638249566820237332) (lf 92919941079177) (lf 92919941079177)) (node (lf 14295916693) (lf 8191291225207982391364) (lf 14295916693) (lf 14295916693)) (lf 141304359002361)) (node (node (lf 10671546515) (lf 7674638242969750470664) (lf 10671546515) (lf 10671546515)) (node (lf 97318457409704) (lf 96767358402586) (lf 97318457409704) (lf 97318457409704)) (lf 69825498701855) (lf 3375401)) (node (node (lf 103914654638235) (lf 8117360102938608271372) (lf 103914654638235) (lf 103914654638235)) (node (lf 95509714830349899516968988) (lf 114359947362336) (lf 95509714830349899516968988) (lf 95509714830349899516968988)) (lf 127008761233574) (lf 3318163)) (node (node (lf 10625756967207516225560) (lf 103363622961166) (lf 10625756967207516225560) (lf 10625756967207516225560)) (node (lf 811075) (lf 130855172161606) (lf 811075) (lf 811075)) (lf 16980582645) (lf 95668786282536)))) (node (node (node (node (lf 1335429) (lf 102266661453876) (lf 1335429) (lf 1335429)) (node (lf 55528357437477) (lf 140747018862606) (lf 55528357437477) (lf 55528357437477)) (node (lf 44535120453641) (lf 140753327095916) (lf 44535120453641) (lf 44535120453641)) (lf 16980598971)) (node (node (lf 11544002701) (lf 78074452492296) (lf 11544002701) (lf 11544002701)) (node (lf 59927477723149) (lf 8781541973183208931348) (lf 59927477723149) (lf 59927477723149)) (node (lf 14430150809) (lf 120959567364166) (lf 14430150809) (lf 14430150809)) (lf 3211529)) (node (node (lf 10805780629) (lf 120955406614536) (lf 10805780629) (lf 10805780629)) (node (lf 1564857) (lf 114359544709146) (lf 1564857) (lf 1564857)) (lf 123710025212065) (lf 3375425)) (node (node (lf 8117414157133615939724) (lf 130851279847436) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 4228341791) (lf 8117360116132747804708) (lf 4228341791) (lf 4228341791)) (lf 138554371768492) (lf 3441009))) (node (node (node (lf 9463472261) (lf 116561118134336) (lf 9463472261) (lf 9463472261)) (node (lf 8412526040113757855906) (lf 7231844334202947633172) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 1827025) (lf 8191345257408394657840) (lf 1827025) (lf 1827025)) (lf 139104664527069)) (node (node (lf 15944596496403) (lf 84671522357256) (lf 15944596496403) (lf 15944596496403)) (node (lf 34637904994319) (lf 130851816718356) (lf 34637904994319) (lf 34637904994319)) (node (lf 6241869851) (lf 140751448047696) (lf 6241869851) (lf 6241869851)) (lf 3391763)) (node (node (lf 86871888846994) (lf 6493920523659648335884) (lf 86871888846994) (lf 86871888846994)) (node (lf 12416622761) (lf 96767761055776) (lf 12416622761) (lf 12416622761)) (lf 7181492323) (lf 3195211)) (node (node (lf 105014166282395) (lf 8117261024846317568014) (lf 105014166282395) (lf 105014166282395)) (node (lf 35738222010401) (lf 129753378816036) (lf 35738222010401) (lf 35738222010401)) (lf 7449976881) (lf 3416479))) (node (node (node (lf 9597689991) (lf 136354475212896) (lf 9597689991) (lf 9597689991)) (node (lf 15503581351) (lf 96766955749396) (lf 15503581351) (lf 15503581351)) (node (lf 5704933395) (lf 8781541995173441486908) (lf 5704933395) (lf 5704933395)) (lf 1153061709118423230)) (node (node (lf 7822122132367603810436) (lf 9445471630853560107016) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 3288719405) (lf 108861986488346) (lf 3288719405) (lf 3288719405)) (lf 12839492374438441811996) (lf 3375389)) (node (node (lf 33537319477269) (lf 6493992581253686394892) (lf 33537319477269) (lf 33537319477269)) (node (lf 1126004373065261210) (lf 103364830920736) (lf 1126004373065261210) (lf 1126004373065261210)) (lf 134706081079461) (lf 3473751)) (node (node (lf 8191210140077751713934) (lf 114358739402766) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 106115288670369) (lf 108864805060676) (lf 106115288670369) (lf 106115288670369)) (lf 2007267) (lf 98966515908636))) (node (node (node (lf 900803497552822404) (lf 9297969747952281223198) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 101716168319113) (lf 8707655917696434176020) (lf 101716168319113) (lf 101716168319113)) (node (lf 16443416773) (lf 120959433146436) (lf 16443416773) (lf 16443416773)) (lf 141304224751809)) (node (node (lf 14429642887) (lf 7231970428395444469768) (lf 14429642887) (lf 14429642887)) (node (lf 1482805) (lf 7305757414586021543962) (lf 1482805) (lf 1482805)) (lf 1144037465621446814) (lf 3440941)) (node (node (lf 121506572230805) (lf 8117414146134136815628) (lf 121506572230805) (lf 121506572230805)) (node (lf 106115557138589) (lf 122056528871456) (lf 106115557138589) (lf 106115557138589)) (lf 7315742819) (lf 3375461)) (node (node (lf 864779649745649816) (lf 107761669537806) (lf 864779649745649816) (lf 864779649745649816)) (node (lf 11953940565910645915652) (lf 1704016) (lf 11953940565910645915652) (lf 11953940565910645915652)) (lf 16980549861) (lf 138549740404776)))) (node (node (node (node (lf 89070240841860) (lf 125356405981236) (lf 89070240841860) (lf 89070240841860)) (node (lf 88255274378863047984037892) (lf 6493947549655459119124) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 110514274869385) (lf 7305793455477668479024) (lf 110514274869385) (lf 110514274869385)) (lf 68727731888189)) (node (node (lf 1215997189164187654) (lf 78074452492296) (lf 1215997189164187654) (lf 1215997189164187654)) (node (lf 130304007577765) (lf 8707800032884510294036) (lf 130304007577765) (lf 130304007577765)) (node (lf 16711852233) (lf 8781650087062056714310) (lf 16711852233) (lf 16711852233)) (lf 3195149)) (node (node (lf 101715631349897) (lf 122054918258696) (lf 101715631349897) (lf 101715631349897)) (node (lf 1564823) (lf 122056126218266) (lf 1564823) (lf 1564823)) (lf 15101305041) (lf 3178821)) (node (node (lf 18144022454287) (lf 81373390077966) (lf 18144022454287) (lf 18144022454287)) (node (lf 96114251527134608856825886) (lf 8781496945983028166692) (lf 96114251527134608856825886) (lf 96114251527134608856825886)) (lf 1957999) (lf 3391859))) (node (node (node (lf 10000375941) (lf 138551351017536) (lf 10000375941) (lf 10000375941)) (node (lf 8412526040113757855876) (lf 87970862596116) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 1958087) (lf 122057602613296) (lf 1958087) (lf 1958087)) (lf 9445872513900345131196)) (node (node (lf 83417800140907063963435012) (lf 8191047997842755108872) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 11142328850567662002214) (lf 9445804903823055896596) (lf 11142328850567662002214) (lf 11142328850567662002214)) (node (lf 1810525) (lf 129757136912476) (lf 1810525) (lf 1810525)) (lf 3277077)) (node (node (lf 1286173) (lf 5903651734897633214476) (lf 1286173) (lf 1286173)) (node (lf 12953526425) (lf 114359947362336) (lf 12953526425) (lf 12953526425)) (lf 15504007331) (lf 3178833)) (node (node (lf 105014166282383) (lf 9445426598155821203470) (lf 105014166282383) (lf 105014166282383)) (node (lf 70922862469153) (lf 107763951239216) (lf 70922862469153) (lf 70922862469153)) (lf 8657936465) (lf 3473791))) (node (node (node (lf 10134610055) (lf 138553766936676) (lf 10134610055) (lf 10134610055)) (node (lf 22542605918217) (lf 114359142055956) (lf 22542605918217) (lf 22542605918217)) (node (lf 117661972979858) (lf 8781641074365243818044) (lf 117661972979858) (lf 117661972979858)) (lf 70927023841401)) (node (node (lf 7822230220957885309060) (lf 114358336749576) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 4362477609) (lf 1261594) (lf 4362477609) (lf 4362477609)) (lf 138553499295956) (lf 3211553)) (node (node (lf 51131384602653) (lf 96766418878476) (lf 51131384602653) (lf 51131384602653)) (node (lf 35738222026797) (lf 8117450185926272122912) (lf 35738222026797) (lf 35738222026797)) (lf 1099008066820260004) (lf 3195229)) (node (node (lf 53328528793625) (lf 129751902421006) (lf 53328528793625) (lf 53328528793625)) (node (lf 7121298999747529801888) (lf 1605700) (lf 7121298999747529801888) (lf 7121298999747529801888)) (lf 137455329886418) (lf 138548935098396))) (node (node (node (lf 900812294652502148) (lf 7379562415175108132908) (lf 900812294652502148) (lf 900812294652502148)) (node (lf 828755251310133384) (lf 8117414150532183326740) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 121510330671253) (lf 8707863109667572662340) (lf 121510330671253) (lf 121510330671253)) (lf 1157564759124213952)) (node (node (lf 18143619751945) (lf 8191237149027105013768) (lf 18143619751945) (lf 18143619751945)) (node (lf 11363716797751741415444) (lf 7674728324857902694426) (lf 11363716797751741415444) (lf 11363716797751741415444)) (lf 53332690051105) (lf 3391797)) (node (node (lf 88521223348365) (lf 107761535320076) (lf 88521223348365) (lf 88521223348365)) (node (lf 139100905971885) (lf 140748226822176) (lf 139100905971885) (lf 139100905971885)) (lf 13355992209000642732130) (lf 3359079)) (node (node (lf 1008911880453079192) (lf 108861181181966) (lf 1008911880453079192) (lf 1008911880453079192)) (node (lf 125357748953220) (lf 122060555403356) (lf 125357748953220) (lf 125357748953220)) (lf 16443547829) (lf 105564659515436))))))
set_option maxRecDepth 524288 in
private def p25794 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1ad6372820681571ad405546878d6e02aa008c68700211a3634680108d131a2400846858d0a00426fcc16d012533a60418ce89bef00f41ff479388c213823b6c7930ed935660408149015235640474df580ba044c01c8df3884a01da6f8c323022a0c0c06a455b8e421a5a23ec04908fa156c2014def8a4636826f6c41d1b11191e13c82710c8d017e089894704f209c46c2805f03ed082616082089bd706d409b81fd003202cc1e483d7014a0b041914de988e6100a02fcd8507920b9c191805f0149379e09082009bcb00f42398de388560ff26eac1131ba937861eb8dd6813f015404183eb0d2e1aac396806900d6027404f840701ca0e6c1228cec9bbf00bc14a85490d15377604186970d5601a404e80fb1bb706740fc4dd780b2375a6ecc3c9058e0bca6ebc05b064537566ea80d699db3654034833119d9375600c80749a4334841344dd3830e36a234dc7150d352e0e24180fb095101fe14a8b8280fb01f4009807e8c7f17dc31f4daf88e601241fe4d8f8c52134a11fc04f1b2908de11f8017046d07160e2832295f3363c2c84709862a1c7438449778cfe36bc34046d18f6a1b424a6c01d01b5250e560894d1286051c4bb4ac19582050c0ae8af895832d540a88ac09ba31a5c34fc7b50d3d373e1478bd29b9b01241ff4dcb877e319a3b1c7630f261c926e4c1b51b39254655a84671909251e02b803900e90d5e1d58356927f24fc0ad814502be251a49fc95102ce054c49f495192a2053c562450b8a16134a6e3c6e103cd371608b81f88f071eb43c14d558a2635526e1c03f02e6370605780dc9b7f006c11c4dbd8ebe1d0235dc69700df1ed435d406d80de00040364dbb8d461b840f846bd8f4a1af2367c6cf0f661c7a3aac7ad0ea90b2e12682ca8dbb1b3c3d986dc9b73015c01b80789b6f148427246e38e2a1b8a6dac3b903d91e7601e842b07fd1d2e3ce874a9b6702a405f4db18bae17643224daf8bde19126d6c3ab1b57185c1aa4da9806e024a6d3c0fb00cd1c3e3da870e9b4b13f42694da3822601da353c7150d4d368623984e08dc31e4c3704bf18a1a2fc23dec7bd0e051d7e3da875e8e071c0c18a47bd8f5a1ef26cfccff09a5367605781369b37061c0494d998046022a6cbc18904013656011806a8da71e4c3694d9388f2035a6c8c29b05d5363e3c887648dfb1dbc37e4d8d8e8e113a6a9c02f1aa5362e00a80989b13011c23f83fc9b0f02040158155011136160dd81bf0645360e1238cd48f231dbc3c84657875a195a1b9c373061a0c2c1a98045044e02bc00f4d81807a10ac2004d7f819a35f619c830c9af7045c0fd4d7980d21aa635487b30d2935de08b82009aeb0c6c18b81d69ae7145c272473d8e7a10ca6b8c7210e8135be0178d6d811635ae2278d698d4e1c543a34d678a4613926b2c08b0d4201ac34cc7a50d31288623084de8f7328843dc4d638e320bf26b0c31b062e07326afc4bd035a04ba6aecd510115356e35587218f6a1c826acc12f1aaf338434e4d539aa602226aac47509c1354e1f98d518d4e1c543944d4f8e5e1e943564d4d823601da385c7bb0e15352e0a88a229a93093c2b74d47863e049a6a2c5f7067a0de4117830a9a8703ac22984889a83048403b43e5874a0f9269fc3430c1933b6134831519da1bba69ec5fb061d34ee07580ca9a73059c540456b8a7615aa69bc3a70cb1194e30a86529a6b1edc3a54d3386f20cd42fd830c94431eec3d346f386661bca3d5c7ad0f551bce13586078c0e1bcc3cd87ae8e370cd418641d3828628820e7c1cf063e074a36fc1e90d3e1ed436f46918d221c6a698c51f09c11b263d686c89a5f054448b4d2d8196091c3c2ccd50eaf1d5c3cd87849a5717d419d860c8f3b1edc36346938d261e742e94d298a7615ba38cc7190dff1edc37f46578c32195a380c6930e020c523bfc7bb0efd349e082831519da1b12692c5ef0c191e663cd87989433057450c4d2385860c8a365c151028628ea347c68f0d95232e466841311952e0608d807a92bf2e045e4829512bd2ef614b8bbc9a431dfc3dd86ee8ea31eec3a842cf8c2a1952166c2cd063a0b3a12dc523022e060c10042098412096a35fc7930d7d191e0db81b30645190e32385d50c850d6630b83588acb17dc322855f8bb2157a1e2c3c5062a33b438b456184a614fc2b643e78ac2175c2b243e387ce0c5c1f14d1f862e0c7413f4d1d830611fc2704d1b830e346602180929a2f17f42ae4d15874e195a689c17f1a21033e0678d11807e024a1e5c3d907960c8a687c2ab1a1b010404a478f8f1e1c8e3d287229a1700fc0c680929a13010c1ff4d0780860252682c29d01290a06127857084fb09f418c82809a0704fc273468b81161a84345872307e934063518cff8f261d8a67ec3e90a920fd267dc3e90a9200d41fa46ed8ede1bb267cc43908760b4267bc2b919e1087e016821f011702040454cf5806a098c20a8cf3809e01aa678c083013d33be243879f8ba61d4c3db879e8e571ecc3954ced8f761c02675c27500f133a602a809e99cf1a74672c7b30d51338e086832299c31ecc36746eb8da21ed4355421f843e1a843d286ea8ee71dd43b940cb88a6121a063c0c70196007a66fc24f064533761d6861906ad15ce12b857299b716a412582be99b3093c2b64cd78a6615321e0c32706ba0f0266ac5330ad1) (q (ReplayFast.packedGroup 6 0x3c7e0ae80889e3b3c242274123830e3a12087c123021e0c8a78dce0f0d293c660b581b91b393c5e0e081fc9e2b0f741004f1387ba0bd2788ce0f0e7d3c36284819f1e1a113a787c6b30e8d3c3639f8ce50f493c2e284844e9e131a6c3a34f078ca213da782c04f1caf008c72b4f038c62137a780c72f0e8536f66de84d69dff12dc3824e29815238a277ec02b01153bee28a84e49df3006403d4ef78d661cf277ac029082a1e946adcd5b07e907260e48d9c9de712946d04cf5882a00a467a4ef18c3a1672777c11b128d3bb612e82ee9dd71a6c0354ee98032036a67accf50a92380a773c72107e91b9e3c886e68f631c243d84ee5806a15241fb4ee380aa0272677c4b5096600a420a840700d203941f983f5080e1024232853319dd35560c68d5484a711e41294ee18572028276fc13b1b5a04da76ec17b01253b6e2338e450ec6338a76cc32b0c093b5e39287290d7e1a6c76ac0c1001201a232ac46107e518660548eae875b18641d686548ba71dcc2e94ed3876a0bca768c04d00663a242ad8e449d9f0eac09d4e4580663912766c2a501293b2e0d384ff1d3d3b262a785550bbd10ce67f84329d8f338c74b8ec58d661d9a74cc025009a3a2434a8ce51d313b0e0cf87a48a7f11cc129c41d07f90836129853f04193b0628984de9d7f06746ce4111824a04441914dff896e3abc27f8ce11bfd3af616280a49d7739c40474eb980ae1eea75bc03b00ae33aa671c4ff19c53ad60bb8eb3815e04ea758c6970d3e1ed2114c229003d3abe0d08ead897a04ba755c52109bd395e0aa8e571d1107160e381c49d2302bc7488d9c9d531cec2e94e918276071c7484ea7848e34846c14d3588a6121c2348d350ea53a960238ea388f20ff2065c7090eb6121c06584b309a11b7636e81e89c1b12dc0cf8e0d025d3a860d381e89d3f3a5c0f48e9d8dc21aba5c0c03917011ade0bb86b69d3700ec03b4e99833e027274bc1a70139122e245845e9d2b01540cf81431d27027467380889d2336ac2734e558ab23952747c5590f653a3602680689d1739c40444e8981fe01a2743c2ab00820262742c2a5012d3a0e6a88d529d030a1c0454e7f835a1da273ece6f19d139ee0d680a0844b089400f4e7981aa180406b4e778a52139273ac1210f7539ce0458e719aa20fd2737c6ab0d3e022a736c0d501ae18041854e6b8bfe0c42734c0a902921d3a733c54307e9364e0238d929ccb37ec731c6a900cd394600e82389b9b15646e640df850e098c728823e81b3037c00a80d89cc336646e88d949cbf002c10f4e5d8246080272dc533048e15a42f587810e6e153272cc3a91b55162e0a4858a9caf37440444e55853e1662729c28719ea39466e88d989c9f058c233876e9c9b1c8434c8e239c463662725c1ad013937a602485591bd139266738ce89c2b00f470a4e478c621652722c46707e5045614f81149c870a946834e41833a0ed40ff4e3f8d3a023a71ec0490ab2100a71dcce7011d38e634186811c6f185432d4739875a186432d47138a9a1ce43894e3588f2100a719c6d3086538c62a185989c5f0fa402784150d1a1ca41f94e2d8ab60fca715c12100e938a625e873d0daa04ba713c46d08ee177a08ac03b04ea0bbc6ec82f50586047c08a4ce38962134208fc11f19c5389635380889c4700bc20a823f042e0fd2710c03d08f2378a70fc72d1c3b1a7c0444e1b81f6386623080c09c2f010414e80909c2b107c02e80769c2702a40a6812e9c2303bc079801e9c1f339404e4e0d8da61abc04e458b815204ba103c545040d162623380330b16162426a87631aa5382e00c80769c131c7c703c4b70dc938160188223018a150c23084029c07156c1fa4e01824201f26ffc75d09a137f66eb80748fab0b343ea4dfb809a33da1fcc0190036375c181823b07f2036a6f8c3dd03fd3786258873c9bbf0f741794dc982c600ac0474d5f8862134a6acc16b0d6d354e23383f6821b04343bd4ced808a37c2099c4b7015204ca3ddc03b04ea01d23dbc3c91bc11ed601180888f67011c23f84028f5b12f43b447a5809a027208acde100e9041e083811506451e8e0268cf08d6f02bc06b4207840e1ada3d0c619075a0d523cdc2b919d11e360d6874f0f17002404e477d803a03523bdc27104f20c8a3bcc04d0d3a33946784775804633b23b7c0811aa51a2e017868a8ed300ac6ac475987d2377a3a7c0851abd1b2e0a486ca87e70fa41f943f787d20fda1fac3e907e9102e1f5840a826702140994131810a04c2204c3eb081104be042812e8143020c05040a38106028a04ec0830139101e1f5840687830e3c1e0408981020222046c0810119023e040808e8e3b05ac6e446fb8e3a1bea36dc71d0db51b3638e86cc8e071eb4381474d8f5a1dea38ac7ad0e991a3638a868c8dab1c5436a46c38e2a1b0a359c7150d651c163da870480231ed400846e98f6a1ba23a4c7750eb11cee3ba874e840f1e6c10347398f361df2343c7b70d0d1cde3db87788e1b1edc38646b58f761ad2055c7bb01551c463b787108d131e94344472f8f4a1cba22dc7b308b51b963d986e48d0b1ecc34247358f661da22e9c7a30ba51c4e3d085d28aff1e342bf47078f1615fa22dc74908b510ce39c84328e0b1cdc21946e78e7610ca372c73508650e7e389839e862b1c1c18a46b78e0a0c52103c6e7040d) (ReplayFast.packedGroup 6 0x5ac0db85ed074207ea833c03902263562832c1b7079207f266cc53b19b1418e0908d96a0c310945c04feb808a3faa741c02f1d063d1282fc1071ef51e4e7ec87931e8141761f4876ea0b7010c04c505982ee367282bc41f1bed41560278f98a0a73dac7855051882e3f52760c63b1db63b040e84edb82fa139a1a6c1591db504d60b7834d036e04d2086d05100ee043403c505180b6016408f877b00f9413e1568094a09b12c47b74da38072368a825c1130f7533ae01d8cea9b9335446e44d4180ae3502824c5830dc9411e2098cfa8cab19542704ddd809a3772822c069073609140718774a08713ec2275041809a3a5a81fc4b109a518660a086189b1b3bc426942ab85561672361c509083200a423380ff02b2363434d86c31da93bb61598eeca07b0fac8144e35808e38d281dc1711bdd1d162688cff0e8940e601e841f07f940de38f872919ca1a6c67882d900d540d67228104a067140c2275031882a3d52817c04308e60ff2816cd8b026d3bae7758728a05714b4228502989621b9274fc1a71d3d3966054900886eb0dd472c45ed815e04d217ec5ed05f9250e49f89429afb13b469d40d18c0203446be5027849616a466a45e38bc60ccc302464f8732193a3d8c0e30f61409619a90238bf60c2a810c29517111c2e38587b4a03f18d4272501d86420b42758c023009a3ac4035501b866e17fc117830ea033150c745464f8c2213bc3275017874a0f8280ac33b0bea0c2a15fc7030df20afa809c2b305e54046319859aa01f0a8c2cd500d8c76166a6a6c0391a99402e3598770a01306b43a786eb1f150dee1bd83e2a00f00ec1808277046940160bd80989d0300b474046398c72177a801c143011140060b98d10854f010415380949fff0ce41844ffd89ce126c2724fbf8f460914026809d004601a4071839b1f7d068e02881a301393fee08d807c9e373c6c0344dc1808a11d41828dc09b7f004c6df4ff981f613e40ff4ff785f620927fac0370129365e1e88d969fe7126c03e4ff1830a0a840484fef82f636a2059c0b3036604da7f6c33706113fae18282349fd306041ea838c821302b408480da9fcf09d417a4fe58aae15442ef4401807a100217fc32b05fd3f8e0d287a497071a8434c869d0e56013c0348b83080d1c4e2ba857d0e253f8615680969fbf12dc0a3812e9bc700dc6f14d8f82be13fc2588d8e9fbb056c0474fdb805210641f94fd9805e0fca7ebc2c50582043c6c281fe9fab013c2044fd3851e022a3c9c13f0f253f4629584509c4b134c71287669f9f03ec1004fcd8c66165a7e5c5151e053f260118fb89f8f05ec2704fc58f1a1a727e1c435086e124a7e0c419009a1a743508ce50d3233c404e806b1f32038c1cd82451f7f0cc46934fbd829e1e327ddc04308053ee60268f1d9e3a01a27dbc04f082a01a27dac01d002e036a4a6c045129a08f2303c60704d13ece22984688e8b1d142274d6b9ad60222774c1431e810fee20e83fa9a8f1064227433f867e351c1f047db808a036c00e823a8f8b00e4774807486bf0d7c40c40bd8f8a1f5c05e87da9f6302a43a74faf835a1e927d6c16101113eae26d88428c7b061c04b45f9831e036226cc4d90bf218f27d4c3b30cb13e9e0c880989f3f0a5c7cf4fa5809a3c6c0354fa3981e3e8614b8bd09283250414b8ae09f3f0a445c84f9d8052380c7cc46fb8df61e227cdc3f51ae2113a7ccc419005201a27cbc02f011535e60268d7919e13e560c48f938c6a138a3c6cce119ca1e32446c04d00aa2232745c02f1d153e4639183f481e303c400f4f8f809a028a7c6c39d0e013e2e02a80a29f1300cc1f94f87915e2a2c20c8a9c9db3179c76c4f858f561e5a7c1c02f1aba0fca7c0c0271eff01340354f7d829e02327bdc04501a91a2e1f4868a9ef333946744f778dd61d3a07cc015002603e2707c5750dc91c2e0268e0f0d390d1e38583469eeb06041ea81fa9ee7054425b812e9ee300dc03b4f6f82c63d1468084d09edb3d1c2098f6b8e821c847224f6989621c126f3c3dd1bcd3d9e350869f0e461d041f9844f08c213e42714f6580aa10227b1c2d51b313d860178f1e9ebf00dc7664f5d8c9613ca7adc1911eb30a8404b41c387a20bc20dec1c3037a1dea7abc171026d3d5602a84069ea704cc062836509a93d4631484d49c2712dc7094f4f8ec613527a6c52f07aa08027a5c6d50ecd3d263b184d085ab008c02687a3013a3654034839b01c60b5412287749e8f104c7854f458056058c0444f43809e101a7a0c02f01111ae607f81410152030435c8ce51d853cfe03b807901da1dea2b6c2570ad91bce03286f29e7b093413d4251803e09441914253808e094a79dc39d0c993ce6209844e9def061c27041f583ea0ddc1f04381870235fa6d2c4b11b493a9e04181ad097a3bdc04e4cfd8d421a7c3918cfd1d4e0fd279bc62d09bd3cd6016829501153cce1d9865a9e6314847814f2f8c3a166a682c0411a093cb62e387970eab1e0c3aa8f2b8ad217442434ea7809e1a5c396806900d610241988ea699df013c2588cee9d9f3b3c6ce46f184d21bc42a64f29809e395c01483e90d2e1cb43a08069080e113c07e850303c602243b786a11a6a1c8c2f583f49bd705c46f5473782e21382378c7370de13c9e01f818d01313a260128e889e4b05cc6ce4f239e4235a47854f218046))) (q (q (ReplayFast.packedGroup 6 0x1a9434e86a11f061a2c388869908c2119423185430a8a01a424580fb05ee0c146ac8c59162e059c314836d18be1e341a285d30a2140d61ee802f206a104488d89111b3214bc34e86a119ca1a64026911f01f6404e8098066a2430acc3d14d239bb2348a88fc1ff033a027281ac3dd223e14c488d9117122e10dc48f825b115e39fc81a88c0a22f00bc6cc804d222d447e1ee802f122232b46cc804d0a52445e34e86a119ca1a64034806b01f6097488b511d81da07f281ac171206a0802887c5b51251411639f874319ca1a6416a4a19943227726adc08b0d421a6434e8ce50b6a24a402687a3013a41140354a1987ba286447284191ab5380e017808b0d3e1d0434e83e9089e3e0c3458e030982300250cca19005e022c34f83dd221e239288dc53108a1446608f8dfca0930a6c17a4e03810241226adc04d050600bc6ad82b305da0974035858f1c05356e01787a30b1e356a88bc1ff05e63e3e0ce82b31f1d4456071839b0eeb0aec3ba4cfd805e33f2889c5490b21444634f87210f25443e02686970d563654809c7a304ba404a051c19d0145142e310850aa21b00bc26f84e508c204fc6a8510b82fa139248dc8b308ce246a850c30521413a460bb8e90a21305dc273510782920222882c08f0a8639c281fc4ff207d440e0c784e2a203097417b82369f27063c7c94f5188ce12c47a850ff8a4611d42714dab87420dc46d550fd8306138a1dfc3bf153943ee08b85230306138c0fd837901b1435e08b847521ad43e620a823e817302e403450f7953a32c43d68b16877f32445b78f05122107be28283bf03dd43d62a48bac8afb146478344bba1e62fda248c57d09761b9207cc49101f143ce5e390f18b86303a486c41308322432877c43d1811396e2098bea9c9b1d043a18e4d1cb543b60c484e2a1d70cd419150e98a861a2a873d0e3198943961438b90a1c7140c6b750dd8076350223dd0dd1bf10c1e23d830701b53d2e86c8f4b1c2543862228bc4a1bf39143b190d8a1bb00540da816d026d436e2228c0aa1b312dc233814d09a140d625084e08d9b1d6c3669034a1af060c06b50d5822e360e0c0830501b134b602780291a5a01aa39dcfb30e76360a696cf43081241540728d2c8e2715ec38943818ce60b3a068c0d10702137a186c0d1061a17ec27150d3a04603626d9c14501fe0bec6d94b7387ea1e3e3c78590815b02b400f43bb87762dca677c3e90e5633bc37250d1803a3dea3a4c7491a753b5e3a484868fb700a407f8e4508ce056476b448b80d201ac07d825d0fb511be237848aa19f11d48584d2180521d0439083f50e861a6439f872b009e3f5482a806b1b06091c0818d20a19b0acc2d850cb9e12351a72dc04f00521d0439f87430e421cac34c8fdb07ea3f5472d806aa1932dd47228a3e891702c424550c784161502862c4531d523eca85cc0dd003a08f205cc0b90d093ace0b98eb28e771cec3c34cd78e8640ca3bbccd719aa1dfc3bb4119823242e2714c0851c51430e2a48b34a183142465c50bfa0663312048c18b012109de2818cc484df09dc1378322a17b05d409d50bb81da0c8a85cc3031ef542be0d090aea16f063c2704d719ae233ea85ac5b5188942ce2de8ccea14f00ec13b90a6a1630c142fc50af828a36d2856c4b7215926162098984a15b051c26850ab8a26064427050a982f6139a853c303046942963c885909c67021425e8e330c31424e0ac9092a14702bc0b980d6a14302bc0ba8f7aa127119c6714ac5810a424a1efc3a507bd28a664884151221286620c88e48d97056c0f642338d9608cc0aa8163158908ce3658a19145108a611982289a6708dc69982f49ca30054728434d967e2fd452f834d17e52b0630c88b683a7056c0aa81d2927f021c49f8ac097130a445c44c5f805e054462f909f9a02023a62fc4b702a2134a62dc30503022d561e8838c963b2d540a7816716392d5657e815118bd072609f815b02aa2b0462d81c914fd28d65aa816702c628d25aacb5502c228ea7a4c4671e9239126a8c08f1aa20fca84ec2c5037e0292367ce450d9e384a84dc5b91985249627d8507124942662098c96928f044c4a350978546372631d859699bf3724722456185464032139c15d19c508e62b0823904e6337a84ad0732065424e25e86e4929b0c144a6823701f60974036509181fe3a2400480be860309cc180508f897a0684098508d81de03b47bd508b8832011411b823d04ba00747bd80dd01f61184036855b1fb532f6281850d197942266d5813a9acf06246b350878c7605f428f84e4a10b02bc022830501b9420e11e801d022e3dea180c301046d42062ea85d90ac541fe41085a7104d0cf617782f1067a09fa83ec6850d29409631d81891ae53bc62a18ef09fbb0c1411b4e2f805238ba706c1471c193e7620c8f9c9cff12f473f4dff828e37fa2c4c4310b113eb60198fac9efb008c7ee46b9804a1ae2727c2971ef92ef61478bbc80ff0a5c03f41f5866a07d222dc3e91c9d0fb61f6845a9aa700cc6a941098072042217fc5e705fd3e562948f9482670534099437986f2409283dc04307f90e062fd83808be317c469f507987a20bd283bc7b7040141d602e842319d541ce6b883f4a0e303b40ea506f82e21392836c63b1db541ae2d584f28d131a243565069833a17b26e2c4fd1eb917b62968dc4836f) (ReplayFast.packedGroup 6 0x370609f814302ba055456f8c011b8229927ebc02f159e0c147f58543003a0fd47bd872901f61a6c746494d85362532036c0ff00d9345e5fb88e505a600bc68b85b5011633f473a8d17005e39444ee8e6781161a7c3a0869d19ca3374690c7a503be113a68bcd210a61082e0228305159e3fac00e820b1a2e0372690ce511cce27741698e090b3e348473ac44117d501b603691012121399e2c0804d1e46395c2c78c011f46299486780fb1f3939460838b449c1316d46084e078e46399a701c72b010215d47a18cef1a693646395869c9a431d640278d2119fa351c3da858f03c63e726bbc3d305d92ea65d48cfc83b71d0439f87430d3e339434c87b50f4a076c7464d5b87a60bc2093c0ed024d07c60ad81f08d6b015c84e80a503761ad2440c16f03ed041e0838447110133b63958f42962b059c0a78b1498bf0f742978fd6910322046084b7387ba0bc2440c10710db10ec3e2c5b517ed1ad63bd8e008c0f239420a8bea8b1305ac67644d9888a331a232c44711d10c0614d8300861b15245b9430387a23642083c4d9020e08ee208902a81a3006c11d8dbf05360344186412d80ba39d208fc05d081d041e26c843909b2047c23281070a62083c09682d3005e0c0c2c48cd3175224ac13a842d1c011626169802f0b12337c2d991151982023c2938451086a10b46528cfd125116262d98ab689b304b460985bf17ed0c0e50b85b31429047e298829b08ca041c01789dd023e04fc0c4808f0d421c8c1fa85430f8a1ad413a8dbf1ce9047e1e8853105363f9c017846507a214c414d89dd023e1624096892b087208de2d98928823f2774298829b08ca041c09682d3005e13644408cdf023e181c11b81891c0632b208fc29b07a209d417582c3058e047c1814607a092244211bc20f005e02041f4804d1b3233743458f830d3a1a842a185470d3201ac12e8331046e34ac44080bb017221b4121860691032a742df8ab88f8b3ac43ddc25d14311ad64578cdf122d16266cc869d0d42339434c8f8e89b30a6c1e8820f05a63f9c6ad8911175232d2232c4651f41047e08f801b0f751196083802f01020fa4532846507ea1c7c26c813f031205bc6008adf0b12381a26cc02f08ca0fd4394869b0e3e339429889dd07a20a0c26c44658a6227740838a65025a304c2df8bf70506150c22d8c0103120c041e8852708ca07f46cb819d0d6a00ec13a82eb1ca236fc1d782508d6b03ec0178f1b11c919b62919062860700ec13a888085ef382472241078a6204b408389dd182643a46bb85bf06060bdc34543038c4610e462c42f78a8600bc87486b5027e023c350872307e6118417b88e5022609d482587c500b6016418142f7805e04fc04786a10e460fcc23086991aee16040c1864302d6013424582f71a5600bc04786a50e222f446008adf06de317c33688648d6b43a4022820f0d6a239408982752096006402d80591ef60c0e1818dd906451ad62a282d3005e02041f4804d1b3233747c1869d0d4203ec230869901ae01ac05383310d0a090c13486b50ddd43a660985b3182135de6bb8c130b7e10e45fb4d77805e43a410782d3159e304413a8ba911c92d562968d76820f3e840c083d113ba0a0c298812d005e041c1fa871f0e52339434d84d99fce3e3c472410787a20a0c0c08305070a2d5430b80450b02150c11b823d04da00747bd80dd020e13641d581fca23f149c272511d9a722a9288ccc5902c22a7288bcc6702c22ae288acab702c231927c7c04d1d1a365407d825d03ee3e3c1754f1b809a3c6a87ec8fb02ce245a87ac68b21af15245c74fdd860a3f72868c01d002e037282fc6970d560b52824c5bf11d540d627c844ea00f045c0c1847521a643fa676c0af19d93f768688fea9f2b00548444f8783063752739c0af21ad0ea61d4905e9cbf05840474cdd9b3237447464ba98a223662567c29b1fb928661e89048891f150c739412d825a123c50c8295052e10441ee802f0a5e048403e82011be209d409f819d173a02246cb818102de1a745d88a51159e33847094a19891e04b44ee812107ba104488d8a19005e01f412e852f040237c409f808f0d3a339466e819d1f0e2fdc2098e5f17513e1e2a490f508262ea266ec19d04ba10f46fa8cdd0a92397e72f809c99bb29445d98e7f0c8e2b3a50cc41104ea3802247c48f025a10b488d4881a00e4462247c48f0a61174e14a8b8e8a631d645c7448f825a0f7413a8fe705e60a0c4ee8bf7056609d4017808b0d3a16d46728c1119e23764161804b023e1eea1a2c9ab19be2822096ca1913ba0d14298841122360f74488852f145243d4208802f07e201345d682951b321a9434e86a10f22339439183f708c204b46568d531f0e045c254848f196202740ce81ad03f605ac58b412d88c233945d682950a5e43d42c083f107ce02041f48f9518b210fc65a85750b221b9404e861d0d0619fc27190fd202a05c454e8b1719ba0bec09688808a630f742e9853111ca028e88b828305ea0bc412e82b30145174e3ac8bac8a23013434e86a119ca1a6404e8cf1222a01a21a2c9dd14320d12232d11d04010d16232834505060f745fb853105ea0bc412e82b311ca028e0268eb11b2a04fc34a81fd19ca028a1a2c34508cb104488d8bf6868b40d41ee865d068a14c488b88e4868b337c0ec802f12222a746cc804d008a)) (q (ReplayFast.packedGroup 6 0x277400880b51af6239421a802f01161a8434c869d0e5633947c18cdd062a2faa6bdc9dd002202d4472874b17ed34be23a81830e93148c2704315805e3dfc198804d20623f547718ce901ca091c1cd82d5062a3a5c3a44d2d862e0b4216ac331009a1e8c04e824505a9349e49289150a0224724e0c15d02ce270267ec02f02ce427c62a4c5b83020f441004c558c4a36925ced0511a5a16846774b5585463f3258bc02f01161a8439183f50d3e1d0434e872b19ca3e0c1d4844e959f339439583a88a6b00e47c34243848614d4378474b9b3200bc7338fc085ab038c1cd8d2683c711a43a5810480230a0c0088acf162e0b5446b813f02b609d40f18b4485ab2774008829105aa056c5aa42d5805e022434e86a119ca1a6416a88e496ab2c5c008814f02ce2d140228adf1ce6300258bc01105222e3a567c01106b63e8a3abc62509ad00465e8828300221b5c3ab88d79c623a2a467c13f20311d5e0ae8561180100465e880110eae233c1388b4503020a0c08983d103ee0bc41d78cf8919f0a0c83c8b448eaf1d5c09f8181118e271c7588e8b04ba150c10b8acf16691d5e0088b4501cf0f445aa401180222f4436b80e717ed185e21e8cb881cf158467e8c008023277400880e717a10ea63ba858c83c7044c01c807503c641da073c0e717ed078e08980391fe63752073c0e7168907761828feb003a046c06a40e78302044c1e881f70402067427c844f0e7e33947718df517d50046017801101ce316447d89ef03ba3a2c0448eb10d3e085c82f40e7802227745fb828301ce078c0178e8b0112150c34e86a10d3e339434c87411e16425c22b891683c7077447240e781a200bc49380e703ba083c70e905e83bb00bc0ed812b1a8d039e06888e70506034401781db089e02ac1fa812b01123ac434f821701cd04ae0ee81e31e3500460088bd081571c7c3948ce50d36115a008c283005e004410783050156271c5b788c720be1a7c390808907ea04fc2a1908a81570c1414180d1005e060462d83d1070a02ac319863b0256185c44f8a0521163f9417a82f1016209b41d4412b825624446568fd7119e097434b8eb10e4205441f98b1708c24212095c181060a00bc095854307ea1ca4391869b0e86113c3ab88cf805e3f5c12e8f7e8257011484140ab841e0a0c01789271966284c84585431dce417a008c283005e1b5c4ee801107ea3a2c38f872919ca1a6c0558457118d02ae394869b0e3e339409f8283005e0f440558f8f122100460088b44815706041e88561025500465fb86d70a860f44141802f1b920044044869f0e82113c2cb86330156085c7588757922e141c4954011850606042a186d71b92239405a802f171e085410b80111d7e3e9236bc0d1181d115e0268f7f1dda33c2095c7230e861ca434d871f050600bc1f48081089e04ac15982ed04ba3dfc4709043098a1b942d2816991c6110c474412b8e461d0c22784f90e3e3394050819d1af5039e82f88d4815700bc044869f0e8202ac46b88cd119e141c22740ab805e022434e8ce51d62097489082ec80231d5c01783e90102013403586970d321c84008874307e6115c05581510992113c56c40ab809a01ac34b80111f4a04ac073816901561b5a45bc695047d1d5e69788b6841712f40d68f5c825701347d2806b025641f2068c0d1087635f2068c7570a8a35f4105802f1ca22e7483a8c5502b6023c34e80d117d6339402a8e97068b10dc60440d1805e1d5c7288545041635f45ce90751c1231540ad808f0d421c8c1fa854304ea00ec1a2842d0a3e33ac03e812501a1315601789ef18aa0154045869d19ca10dc74b8c609c1315146be8b9d04ea345a5cece5104162e740ad8e089d53069c7714e09805e1d5c04786a10e46435c1fa4b9d8eb22e726becd7d17ed380e08881c51d7935f66be84470eae00bc728808b0b6a1a7c3a0903309b135f65fb8e510eae00bc045868b1f0616d434e869f19ca1cac3a090331afa2774227858d17d535f621e843f198d335602e90608eaf082c7d045d38ace43322c6cf651eaa3b8c674824b19aa1d5c6be42c785820b1408842c385860b1a105c5810a8a380c14d85d304ea082c2c6868a9c07174c87a4dc1887a2faa105c29b005e0fc41058acf027e44126cec1751b390f4e1e982f49b5b38245fb4d69885a33aa699c19d1dc5345e2168ffa8ba7174c7288d1714c9174e2a285d304ea0a0c2c083f1159e150c745813f04150b1e16383229a2f05542c78e8a99fb3c2c5d4cd691ec1151e1fa83f30a8611842a3477599d216a47b24547808a0a6c182818f2171151603688e4879f0f3c1754455a0b23ad46d6910880db345c21d802f00da022c35086990d3a33943ac8d1705a611542a284350eea013466e8e5701fa2a542a38cfc8eeb26ac78289fe8a8f01343ba4545886a2ea222ac02f00da022c16980b51a66115467e8bea88ab1d64017808b17521a8439186990d3a339434585450a8e3e0c1698455009a337407e877488ab15d4395802f08aa27fa5d4c10705a600bc4e38ba916d534ce21a8d168b1b150c699858d1005115602784551e860394034494d81ca34d23bacfe30eea33c222ac72b01020fa47078f431c0633bc22a8fb309223aa2298c4f908a101b62c0802f07d20a0c72885311f4637040448e8b0ede1a842a184610d321af44a6806d14c9) (ReplayFast.packedGroup 6 0x27b413b810905460f3c0cb8bf683a30a8c0e882f10b3602bc1b890bc832f35bc8068bd282132fdc01c802f010e3e0c0458d6f08c21a8427c872307ea150c2ca902301b6036408480af0162065c24981e71a4a12aa13bc1e5024a01cc1388279017a00e402b80a5033a11144f6844716de35f4094827703a30a8c17885990b360e941be8d4503a203bc06a43cf8546356a13bc02f04ee12fc23a8a9f011e04fc8698ffc84ef04a40178087032e24fc736808f014e1a7454f8ce11ee5079e23a8f30824b3bbc05ec057088a029422081e513da03440178447024a09e4138807317ee09dc66f8f83011635bc23086a109f21424281850d0e460fd42a185990b2a0a8c69e81e719923e0c2308f31106a02f455141e7827e13840e44125888a27b409281e717ee35bc281850d05e60f6466441e785de049422089ed00ae11143e480a505462fdc7c18d6f08c2142428182f3074a0f847988cb8824b11040f2844713da015c22287c9014a079c18d8317024a074403a801514620a8c1e74a31805e28c40478b6f146a12fc54f4a31827e422451841e785de11040f2844713da11143e481e7063a2dbc151802f146a12fc54f808f146218c41f082f2946b00bc51a808f0d421c8c86441e780ae11140f380a4946304fc7fe8a34906b00bc043813f0336023c31886a11c0e16523e4c0d104ed1ad60688cb316f6331455a9033148e1d02173d0e716f5079e0ce8a3f16ee1eb46be41e583ca079c5fb8e0104f2111c62f821683cf1ad40f2c9ed03ce28c45a282e7058a0b040178bf702221f2441a81e103ca35aa518c1e7058a0b0451841e780ae111475b89ed1a9a29040f38b451017202c423ca651b0e1a7c3a090331811202e5c48c590ac20d320f3c441088e079c140827104f2290402b8d4d088a02944f68bf719be202c6b788470a0616a46634cdf9afa28fc0178cdf02922a7c0474d7d838a2b1a0f3cc9d03cd324e31d910a83cf015c6a6844513da324c0f38a9d1ade140c55641e79926015c03e80fb014a06740178155011e1a8c3708ed303cd324e02b8d4d147e290402b807d014a27b4017844719be2dbc54f808f029205846494d678c624432649c0ed16ea2b1c5ab81c70c763b0424e910a953f1a8439183f308c22df45ba8f310b722dfa520c44113da03442238a9f0502202c42385a9199d09de5208b7b005e0554047869f0e8232cc64982771e712a7e02b8d4d13da034454f8c9d85060bba54fc445005e29045bd8155011e1a7c3a090bf1965290654f8a4121c62aba649cc9320663272698c00f044118e631a910a8c5f18bc31c4d2397da0a545c34cbda0422fe25e9c509197901fe03f8bd293db10ec2208e5b17ed27166628ab5164e32fc2588768938327044e2815b13d9235e182804511ad33be0c0863b21fd325e0268e8897a73e7c5e9478b833e1e2c7ef48d787ea0fcc2a1846121711d2e08b90ce8cb311d47c940e788ea34c2051c18101cd004605180110cb1199e1488bd08cb3299422d8c00818339143928cff0d7e119c36780a921b206747fc80c084873b8c64b40b7995a116c54e40a3814602dc6bd8bf6816f004436b89dd014602dc0178243011635bc58b86a10e460fd42a185950c6219642868503194e10f4664465996d62dfc21e850116ed0f5e5a2850d1825090e36b89dd0022028c2b080b714ca233c2a18e8b02aa05845ab40b7816e34fc5fb40b7805e02dc04586a10e460fd42a18b170b2a18c410b843f17d502de6778a65050602dc121816111ad090e69f8c58816f0a0c05b88d6842f304c2dc8c10816f33bc532813f02c2052457d80b30242148c30b820120ca18c41eb877b222e0bbc69185b92229028e00889dd01a20b4c532824300221b5c4ee8a650146239406882d3009a085c72b81610ac22d5a051c0d105a602dc3a584370872149c2b080a30cb20a0c121c24311c9196601785990a860fd474580ab02c223ea051c8af155a2adc05183c907ae0f7432c8ab90c96216c333866910d23494433474b92222a741218217223218ec6b340b781a20b4c29180b70e96239205bc56114ca034416980b7042e239205bc161016e23ea696c3f51a2f150c2ce4cef83120f44151863b071a425c80d9078948f034422d8cbf0d3e361c7d68b7b0cda318a518c11100f9233e1418598900318c430b4255948e056c518425184a209541914243805e0fa40458f830d42090c7c8476f94b20a44521474b805e022c350872307ea3e0c1f4874b048717ac04586a10d321a740408242842f00bc1f482168d1b0c6469646178b2e233c272448f9a8e00bc04087410e7e1d0c34f87210d32388c72683f507e633bc2f584630e2502de017813f016e1952121ccdd009a3dfc19880b90426090a10bce8b0ede022435086990d3a17ac040804d1d623a3405c8217091d02de026802f07d2020439487210d36417c7468f7f042202dc346448f8202090a18ac0bb07e5004601780110dae277418a848f0c2e00e47c184610236345c216827504f2353440080190546165481180da9af710b428f84509a7f14b45f8c42d08a1185e6bd8bf117ee00bc045869f0e822c5c30b8f0b20862dac21e8b768c2f2dd464b90330c2d2fc66bd8bf71f06118401c8b171ade13e42ca86370c62046c69f8bf116d534fe02e842500f634fc2574d7b9bea2fdc58b8bea862b)))) (q (q (ReplayFast.packedGroup 6 0x9542ba8b6f1b0e32b434e9029088a32c212ac1c9017a10140e28c711966373420883be828b05143504239804601a46e88efc839307140e48239111e104c0278953127603fc8298f9d131a150c2dc85b51332391c4ca4239839202f40e28255094608e445785450826055474585b90a86391c4954545832e245a251c56b04ab104c0e2854504aa186c532425588262dec51f829f0176116c6a385b916ea13e44008b7e81771d043a1869f0e421a643da8fdb017641520e4c0bd038a072412a888f12fe24ec20b804f1d121a643a18f0b0b6a16e44c68995133218c414f85590b2d09564a981c9817a07145a281c91202395411cc5b5124d07262cf84171e463c145458aa508e638f46d68ab4817b071425180bd0392292c59988cd0c36256a0e4c95d082607142a28b3504720724469423991aa186c52941c9832e00bc209861b1e52293434f87210f6a022c1fa82550506150c6e440bd97ee128c05e81c904721f262da899484730714209888f1276013c8298e89131a1a5c34c87210e863f6c2dc903308c226647e589908393254c05ec4a3168a1ef40cb8413038a151449388af122e16e411c892b017a072211cc41304711ef60cb8081082600d41f5804f1e0a3ca434f87210116388c7ed83f50d2a1a642a582150e561d0c3428f43206603a60748d348edf150c2ca44a3894617e45fb8b45082e013c3de85b50edd1ef620b8f0514c91dbe4ca893b1d121a643a18f0b0b7226344cc876988e63cc236bc6310b2d1ad617d88708947128c5fb897f16c6105c7828a8a8cfb105c7824667882e31c230dc4151e0917e60e288e48ad70714463453d838a22ba28ac2a102f2025a251c1c512010f6631484d6846717ec18841c5838a3ae409081c51d6e10ac11981c500be34144bf4233838a3adc215823300be0e162228c7c846708cc02f8b628467071413a8eef0466071475b841120661d0434f8d8700be296a1b8c3b70f7908ce0e28eb70856071402f80571ad231c20e3c03d085635020e2c05706e210ec1c28371038a015c1ec41c5838a0dc40e38447094608cc49e44a3838a0dc40e384a3088e08cc2228992894707141b8803d038e111c2518233085637944aa894b131e02a46ff84db88c20ff2251c371007a015c215807900ee09e41388e02838b0dc402b81c507b3427416241c5838e071422384d8838b071c2238ab7038e0dc40e281c7088e2d220e2c03d00ae111c1ec8d870d3a1a7c67087410c3240cc2088079165209e413881c51d7a0d321ecc44717f50dc60e3805f088e321a0e3c1c700ae0dc41c2c42b1a99071e02b81c7213a0dc4162c03d085604320e3c1c706e208ce68382a11a32015c2158de51b72065413c827105c6071405241c7887625a40e3805f046611145288ba5166a2ecc01e842b1bca140c1fe8bb108c24132119cbad038f08cc148828310da017c02b8bf7058a02941ec803d0856379479f807907fe071c1d583a52036064c1c2866687b3313c64283cf07a716e464442c580be015c16082c5069a2f7a119c96910da0dc41e98057014a0674222803d085637941ff8f3f07fa071c1d583b308da271411981931d921f4c2c9861a87a7015c16082c5069b00f4215834c86e3017c5ef434d822201da175cbcb05222e12048c2a1012107962098ca480bf017c2238c1080bf10ec3e2805f181d051639183f6824b26144c4405f80be04267af8968815b3ffc03e407192f205144a9405f887602b40848071024a060402f4125821201c44a3827900ae412c8038125042e11145e88c13181233f46004125928e09c413c8d8504ed04265fb844707e20794038844500ae42740908eb9024a042403881211d72085e3338b8e82132fdc532807102423ae4223844503ca015c84e83f1021204961e88125042d0b1e0da8880842f111c10b410980e2111c08481b504ee085a084c0710242111402b89ed005e021c56f8149011e1a8439183f50a860b1c3b4819d014a04242cc42c7897a302213bc1210a5e37c20e8c3dd0a520802084c59505ca07dc0ff84db033101c603880ad93da1b5a038c10903a20a0c03882c505820fc402b827700723bbc13c80ac84ef27b413b82c7088a0d32163cb4513da1114423427784ee07940e8828313da0b1a173c02f0e4234b2163c63b212e185c2a1849b1a063a2a13bc1d1168a27b43b7823982aa3a2c2a188ce841305540ae815b14fd07462228b4513da2fdc6b785090a0632e40e4c02f011635bc35085030a1a1c8c1fa85430b2a18c466441258c662d54840865b0cfe128c33e40ad8b32166c2fb85630a7a02b419141099d720b1c03840bd8a2a359a03fc2a307a501ce29086310cfd01c60f289ed01a2110422280bd050601c4084827500e62d1c03f8cbd1a461ad40cb8c03024a0bc20cbcba91e8d049623a818f09ce0de42fc4071817a015c052844503ca27b4084827500e201cc5a2880b024a2e240e88c58824b27b40f28057014a111405e810904ea2d14405807300e207445a289ed00ae029422280bd021209d4405827905060494718802f1d1642540ae81c8824b0a0c0f3901705e1042664e80bd888a27b405e827502123bbc35a410980ae029405e8eb901da09d401d8441088e0a7c17583a50212082408841098ad608e205ec44513da034405e82e7196502f622081e5024a01cc13c80bd088a) (q (ReplayFast.packedGroup 6 0x37543fb82e3019e204c42f8d09086a0a045c788610b52333c2a48c86868734140489015104a00fc04a8ecd05a6344c22580b51bbe1fdc17182e9093e204c41f8327068621842d480cf10be3eec81387810efe1bfc3ca82fd0b9617241de90c316c50d0e1a1824f085a09fa6efd015104a37565c786f38432217c067ca4b07cd03365c780cd104a179c10c86f310be1f2c1f380cf07f9033606980cd10a21f2c2f286f29b8f40046898db9887610dc0e7478b8f163c2a6d6c02f110212e682e8e8b0d3e12e46d64db79dc63c3c79c4dad8e823ce26c2c0231c3e3d926bec1430f1a1a747744d2b80aa358a257cd2b095d1bae73486eb1f5d35ae0b1854c9ad3013c5cd4d678e423772567c06922221a5a25ccacf0d39107e38486e509ea1d6c25c8488822301f403c805b02210f1e44081511f890f167c285ca866f0cdc811432d865a091c1e243c3876238da189c3c706260f0a08fc05d083e00f470a8079092e336408f4d6580aa3a5c672873f082240ca6b1d0331e1e3a5a679c02704c633ca03dc03d083e017403d4d5f84c62e3a6add0d7189d355e5258a808dbb068436e4bb98a5e2ee2423cf5b108d01b60ec806c9a8b0fac5624307808a0c1a69ec47521f534d62e190b29453170c85a490d921a28a2692c5171ded348e0578ece9a23060c87f4d03804a3b5267ec1971e5133b62138dae99bf1aac34f8e80997b03fc5234cb3834e1c2a023c047022e11e46ac458d99ca1cac2c64c9d833e306a62fc4251a99306e0268f111a8d162e20b84bd220e162c34e84ed19d92f4e0418ce50dca003474b46dd8c32140c0a080ff0db92ee61ed8e5c976f0fac7074bb39e322bd258bc413162d1e2e3a0878b0e7d2ec6013826300d50efe43683be975b098c7c0417f82fe385a5d4c3d909752e960118e669737105c78e43cb85e6016c02c83ca970710447e84a4b808e292a5b7cdc70d5d2cd6213902e818300cc0604b33802a382a54fc28f21c929462ba8ea6802f006c00b8078949b0e8c1d781fe828b00bc0a2808e9497109c7514a4782b23b2a0c5c18b1fc1290602a8ec6946b06b470986eb1dc51f96282864b0fca3ea442d4a3184e60574763876700021a9c78f458b8056162c6ab91068dbf055436f8d8693db05ec68c49c582f60a9482d49938c6239da4c7c6311b6d0b6e0d384fb096213443ae876719ca1b8c05082db03d9261612d818310020de487f497982ca3d424aecfbb20b6164c27340b9804a02e24adc2c91bbd251e1568fa68f171b44672878a927f1aac39687748a231a746728dfb0a2124460c58d1091ab06e47ab48d3855a4042466c1510f691e46011808e8b23067c77143f9811a1a94351879119fe357c2c8410d80720434089904b04ea0fe2463c8c705160a1c5cd48c798360a445ca423d808a0c1411e488182a20222438c14f0516023a0edc023082e076c1418e6690db105c791484782f6148c6cd84e520ca3e5241ac521203d20060c181171001202e368812e900311d406c405f80be00423edc63b21d91f4e0c28fe08f93071425d47c582da36a23dec4fb2099196e32d867a8efb00bc745808b027e3d9a3a6c037209d1c5620b8e888def339c7a04457882600420edc023082e076c22b844f02561ed2362c2a10329186e2c287048bf318a47fb445780461a743508ce50d32115a2b5c69f0e421a6c711454d805635aa2a2c35d1ac60f02253c50318f90f6620c80d087af057c1ec40a7814e386214cc06d1689079e0118081082e013c1f58d6501161a74350869f0e561a643a090511e8601a422785a101ca0cc4372810508b213ac3628751090d01b603685f8817b150c7cd406d817a0f5c05e8bf700da25a40f384171e4630020f3c29903ce056c2518bd083cf105c3da85b90d3e1d04819844503ce332214cc4171e460a640238d8908fe129c09f81430b6a2c9c77986b6894f105c3da85b50d3e1d0481990da80db2fdc20b806d017a10140e284a7085e25fc7918c7708ea15140ad8143189e41b458245458046105c3da85b91706148464444a78b6a3212251c18f0c7611fc273448b8ab238d2234c023060a0114027823f00d2097407d877d1fd501b605e806d07af00fc7668bf70b6a303a14cc5b5180501b60148415017a02d4169848b06b62fdc036858112d2065c3de83bf1e520a6439086f71fb60fd43a687150bd615342e8846880db0f5c20a81c50f921ef40368b9087af0a6c4b4819707ad122e05e8bf7005210544b481971e521a7c39080891fb6056c0a18461179e3a445694091807e02421ebc415009e3ca4390830500520fd41f988d70a86118409f848b1ba23d021dfc029082a022c34f8f28817b2d141df8bf7017a07143e285f90a8a0f5c2518ab51c862a2a251c027082e013c74484a30d2e3d6c0378bdf1a32341c0bd82a5164e36cc63143d794ca10141f8842f082e013c07f8e891f3a1a5c34a86990a861c8439587431fb641447a18d4708c2169c24184f9094e212c60783d70cde0a942cb45458a8a2edc7218ba48a8b105c0278a51176e03fc3ed8f9d1762150c72385b91771128e20b804f1d121a643a18f0b1806390c5ed43bf9a0a02f212ac411205d0726230907a817b07244c481c9038a24440e48405038a02f451483be817b072405e825516de2a740278c711cae10446d7425583922a7404081c907d6) (ReplayFast.packedGroup 6 0x872193c4b109f6119c722871f0e4a40f467f8585099d0c96090805d084a3dc218ec1a709621424355876b20d6028218cc6211b490c3620b854c86171acc82042ff834e3c6a17ecce71d2d0ba60178e6f1d2d0b962d08fd485c700a420a804f1e722e6c3a0873f0e861c84395869907e63d0c035846301ca0cc4366848685ab00a47388d9884b33c840ae8dba84af3b7c2cd424f834e3b82122c71f0e46339439587431dc63d54276844e8483339434c82d51b2908ae1158336844718c479884e508c204fc82e421d88ce3dba10ccd310189083620980d08183053406041eb8c62138a0dec5091b7a3c2a07cce01037a380409081ff0f6e0f2403b80f90ef5019e0138066800b088c002821c818f2e3c61c8263122d01d668580c7041a01d431481eb086a2f9a0f5c43b1a2600fc6858ecd018e083410c80750c5207ac21b83eb010a2ffc4ec81a1097a090447087a50c361aaa120c20d018e01d43148d0b0c46301c10dc42d1fa107ae10680c700ea18a4685900115b501d6106803f1d9a342c8008093027e031c68980950432341430e8283087210dc21d8435039e2b845f68c031722305460589df0c4a12dc27f81a1182e01d47c586af0eda13cc324852b0cfe0b9443a40758482000c00781a1056609143b587710da21ba437186b3211e3b0c1b0836511ce07ac10d80fb04ba0f2c03a4245834241aa120c1a11d5e4024368876b20d508665a38629168108360488d131672342c0488c5d012200fc80080c71d9a318c57d820d1a0a344c3108c67086e31840d084ff149614ac1f38db910f5083601f8ecd0122318c6828a4b1ab507d618d831f07c107362ea855e81a7430c5bd40cf99f6033439284311b3d033601a830c8193069c0cf8b1e818f400401f80951a1602447668d05016a031c1ac80c9019a0b4c321865d01a6191410682e3019d034e2fb85ef04ae20bc42e8327049d033e32180cf0c2a183c2ec81cd087210d406941cd871e0e4440340d38cba112c0e680d3102a20cc2d4835d18c907360e681f51a92203a0e6cd4910c5033e30a860f066e190c32e844b100a033c4138391039908361da86430cba0b4c179824104ae191410c838f041a4054122420d841a208a12bc5ef0bf6208a120c6430cba0c9c12086450bee17bc417885d049f0f041ae871905f90906321865d0c1e08641c783c106ba0d1c38b42198c2a183c2ec865d089620cc1c984390ada20b4069c5a70399033606483b51a16024401f8ecd0c86197480083591a0a0b4c05a80cd05e6090406987f11db21ea437f82ff04321594415424186b20cbc1da8241071e0e4c40b88330bf6185432242418c8619742258241048a19142f085d70c0a1ebc3cc85cb0b3e10dc21a83c30ae641fa122c44b0bb2183c30a8827087210d40e685730b4e2082120c6030c8617ec3228615048108368118319062e33e2069c32f0bce1512067c8050b56209a066cd05012203241da8d0b007e3b343218603019a1a046858091007e3b342958642819b180c1da86430ce210dc22884391c7210b468f40c99a16024401f8ecd0c8619748008359012a3414169844b019a0b8c1748337101220a440c80cf107a0cac76c80c90f5e20ec3cc85cb0b3e10d414040cf872a190c32e844b0cde083442040cd9a16024401f8ecd0c8640041ac80951a0a112c06780cd064a0ccc1949023104619dc40c40cf8c86197416987f30fe219cc17287f90fde0e6410640cd9a16024401f8ecd0c861974800835901260b4c689844b019a20a417980cf107a034c3d787990482172c33883b10b3e10dc71c42418a561a02069ced90c0a20642f280d3106d033e321865d089619bc33a8841086e20e44bb8439087610d42ec81cf0ae61f8c41d864f0b4e033a066cd0b012200fc76686430cba40041ac80951a0a344c33982e50cf20de433b8437087210ec0e780cd0fd2219c40888570b5613bc5078b23033e2de2066c4372002344c21d81cf019a201c3f0880d100a205432787b91db10336169844b019a20cc40b85ab078a3b62066c4372002344c21d81cf08a20b4c2258395048a0334106c61103eb16ac0e6c64d019f172c3cc87be819b1fb44138ed90f4e1c0407180eb0f9a126442940c7819e219401f8093012a0b4c06387f705c60ba4409883f065e19ac22580c910c2093c06687af0f32172c2cf84350ae103363028ed90bca209406988508193092c2d481cc818f03340678865007e024c800809501223b3468282d31a26112c1998b8f018e218412380c905ca204c2d481cd0cba198c334886910b20e9c0fa86f3104907362e587970f061eac2b485cd0c0903268008d13019e219441f866b18261a0c28e8b4518122b7c0d08dc70fd5031e120820d06660974169844b086a0c2c1908319063a096412b8353018e007c40982f3087620c43e580c9072a0f840e688250cba1fac3d88ed8861715bc5c785d70a76217c10c882501920c2c00f8335081a20fc335834284830b4c2258241048a204c172883f0cd62e3c12f8343084623921a1cd290ae2217c2cf83c50bc503360678865007e025421c8451086a0d0c3fb80cd0482091c2b88860819b00fc04a8093019e2194424843908a210d41a187f71d9a341416980cc86870b8c1748281102620fc430866b0b5214ac66940cf807e02540488ecd1a0a405441283430872))) (q (q (ReplayFast.packedGroup 6 0x51e0a384d3096e110c81f89b8828f057c0a3480b888e227a19cc80b1b860ce4811490d982216f45e347859e8e1cfc3958ce5082601546b1864d19d23d943c28f5491ef021477f40e981d21a12463c3051fd611e408d8fb490eb10ac01e887490fb02043f485d690f70bec31487df04661f5a43ac4790236360403e8b33045e036a3bec42b02362ccc6c9476f8856373230bc63b05cd077601c81dc85cf0b9c141876f0ef90b9e17387411e7213e430b48699a2e3a2a432c2af0b3102b67f680ac90c7104c02f486184de37f2428cf771c95206e17d842b1bc6214440d485d8c62311a42dc41321bd1e1669d82b50f091e863d085b090b3119c26848578c921aaa419c1ad1065214e03786e91c09214623b83108e630a847d3456b8e5a15ac398484d804e1d0439f87430e421a641fa83f300d6084c05c460d82961832381c4ed1e8519ce20b87750e7d18560418027009e105c1f587410e7e1d0c672872b0d3233a477190511e8601ac125839b01d6099438187090db21e242b485370e0a3da425b81b08b5f013c20b873f0e86174c34c84430b5e1854035825d05da19cc68a44e38c6a138a3d5c4fb1ad5174e0278ce50e5633c42e990508bdf410c27d87aa84c309842f7484981c60e6c15f4841835a054474943f780520fda200c46108010dce057803f1d6604dc69181d5062e03b40798e7906e603523f2c4e9034e1f9232bc0551c1a000c74a43ad875a110c32b483f882e33ca41ec88f02c622ba41dd0511b22366241ac191106920de0ad829701191fae0ae87ea894f129c5b1431d834e0c72419c4fb1b6d20c679c8f01081120be80a818101ed20b615c882b805e39f2413cd351452310a412c02f1d75208e5e082b913ad208620a8cfc903300a47db46c583121b1240ac2ad1b91204e15190109023071447d48078896201a407c02f07e9202e01f90a2885310a438b4381874e0e02247c413091d027e011809e8a23008c28848078b022ea2402c1e519691fe60138db28fef06b456344cf899e2f823f9cb4b15ca050453643a192c20e845e542cf87660b3a3a2c9d50e8a2efa3f8c8c712ea25b414289588fdb054457a47eb834e3a4a3f4c58520791dd6672872b0ee91f3e0118d788f9b104c01783f31f061c7c16b8f788973104c25c8f40866f0cdc06d47cb8b7a334a3dfcce71b31199e0a586668f730a5c314808f1a021352333c0330ccd1ec602784150052391438f872919ca1cac34d8ce91dc63d940358069044f0e6c071824702020afa00fc227003d0fee23983fa8eaf141c3ab409d80aa069c04e87af9d3a36d23d5c6490e811ea627d8c608f4f3004338c16314c90dfe258837e891b19c46a58a8688bf3d3c6a94395802a123422f437f89fa38921a6cc670516311a13cc39513cd0446088827904e2375c1a642fd85fa361a088c03d085604421bbc3770e3508ae1bf822a89c711cc27145f38be60d02347c68f02090f7e6b083de8f3315642cc4795a1023cca3c0c2a11fe9168e016829101150c7625880830a120c747b485a50b4602843bcd00b09e51dde0bb80e68ee318c414f859a8e8b0ae45f147198ac6167238bc03d07f91c062ba8bee8dff16e458946f384760042366c633060a0aa47f446c58a52407a235c4e509c211ac317414982922b7a35cc09b00210f2e1e58d988cf3041c63146759fa6339c67b467182c6052458d466f8e820a0c173431b85920bc218bc31b062e0752335c263004e164a333c0a9096e119c722871f0e4a338435f8cff1ea5198e20b8f0a8cbf05e4150905a84171414105464f874a0752326c09d1e1e3c2a324c75f1e5e134a322c2a50131188621580f98a3603e203cc4fb09621d1200bc27500f2005c03e82350bfe35fa06fc41701bd186e0268029083240da308c41920861cac5ce460f9eee3eba306cfaf035a12f4054847190161aaa06ec0b1008a063c182847101b917d62138dcc8bdf16f43bb90508b2701347bf86a919ed157668386c51a310ebe14a8d9886830d043064383875e42ea19dc5ef0706164c6d8855c81ef17d419d830e81e303dc07846058ca6166a301c1910c7613922f3c1911fc1179620a80108bc70a942cc45e18aea1cf22ebc4b109f638922e6c143033e1f3a24dc49f09361a0a2e5c52d0b93109c22845739d32072435c45718ef236622b7c64b0a0a21f22b6c0230116374487c455f84ea0cca2a2c1851a310d1e026808b174a0d1c730451d809a3e72277c85710b2197c42d44cf977e0a3c4b044cd805e35741fb44cb8b360f9a24cc295181d108e5e182871715103616e8c3887c30f84543815516bd0f860ae8163146d01e613a807887972a7c4af43c9806e02621e2c1ad1e9501e601d8dbf00f10de662c88f7082e312a1b2c13f06f20d921e1c01112d10f060e2893300be27da1d8c15b029e2b0a0a3c147136508c60b18a8a803f08c400f4071876201c44a443b187622bec0ad8ac68763053c0a18b5687430a5c5f04393921a0e4c3338c6a87330e9c8754395802227da1c9c90d12010e460118cdc86f31334265884c85830e841aa406180c20b0405243658fbe2144264885886c30d8461585b518410d862e185b718e5072620881c886b300a4758845b068e02221a9c04101250d1e35086990d3a33947df434382a236b2199c121085601f2197c05d024237ca195c4b109f6) (ReplayFast.packedGroup 6 0x2d140e481a5171e110c2d78d0b0b02105c2e18bdf008611cc20181cd03be3e9c1508831187e1a6466b41df8b022f440ef817b1f8e139c17fc5210c7d077e01381df0a0635a407f8a6483bf013c58f8aad0e2a1aec3fc41a5834a104c2c0844b1a162e3c01a8549212a110c25d81df123e07144ed41df882600d42a49095208e1ca434d804f0e2a298a0e4cb450392342c0ef8619156a2e3c0188be11bca40bc2398927082215cc07f8b2705fe3f1c2898cc48c332e3c4bb8443082e009c30c82ff01fe2a2c6b2902e8c3331f455684730ae62c7c0bd895c8bc7110c66241df80aa104c6b18648839307240ef85af888e197a1dec4471425077e0e48d0b168a110c22389f7141626ac68c86dd02f626ea0e4cb45171e112c68581c903be16bc1de8a128b5f3d7c40543bd8f92239a0efc413171e112c25d80350886202c01b8947088e282c4f389ab13de40cc14283b905f6055c3a086d10e1e1c8430c836f07e626ec30e8461215107262cf84bf0cc6143428181df077a111c0e443bd8886111c3a38a1083bf12fc2cf86630a06143427c804f082643cc22181df0d2e3a2441f8a7283bf00d403787211fb60fd423085431f8e20547238c6115661fe459241c9877a26b2053c1c9013a077c5a285e30b6a2e3c4b68055082e16bc0138d630b7e113c27c80a708e6331c7e38d5516523a6455b40a7990232346aa8835156e31447448e9901fe055c34b8b091e3601bc0ce80a68bc72d142da896d171e342c55b802701fe35a419cc503055b136450a41df839202745a281df034b06945c741df8b6a16042258b8f0976342c0ef88e9038a27820efd0470e521a6c209804f1d1229a20e4c1c9181d029e0bd85131f8e029c09b41c9813a07244868f5f11c907260e48b45171e077c156874706720a9479383d3138a29942b98ade86732f8c1528f27138a2adc2b98b28855b105c608866b178d077e20b8055097e358c19c8f390a1a077c2a18e470bc60ab2482c299097507260e48c0e877b00d4209804f1d1203fc34b8d6900de1c8427c85031fb6283423090ab1f8e318c3fc89bc8433086462383bd183921e60e788789063013c20b883f1d1229d20e4cb8f0b2220c43a381c9120a25da4a6c91f1bca31f2482cb45082e013c48287470c6216f461384731d5524163a38c4517621a643a18905089d1d1e31882a50b35072601a8b450392140c60441c98826148479c87410e8e1c8437183f3039211847e38bd115be2f1c8578c08920b140c66348318b222d14225894d054a3d7c41889a11366341c48249a1854a112c4d089d9853216e450b49a19e4e341c04b8a8f190205ec36e8b0890630a947938f5f097e112c41889a113670a6444f49a19ebe24a2418c44b10620a644d0850d0a0628424d0c0351ad203fc4cf497797be25d66f288e492db24a46f28c86929b25b44a685b912db31144afc5c519a525362de8c469063198c39dc50d0a063332331c027009e105c6b488311e7203fc3a0873f0e860ce4390872b0d3242547ed8f4300d6152c39d465f913e37944fb4591888a2772156c7cb188d072631d82ad128e0084696409d813a25a45a28c01181e16444a681c90b862f1c32f8bd10cc630242da844318211be66088649888630220e4cb4503922b7a2c8cc0f18022d145c7864917bd0726284878b0392164476290ac87930a840bc83c8834b170c2da80550826411c6b1871f19ca1cac7718ce903463d947aa81a50496336c3aa86f88c93435c324494d981e215e2da884598221e2622389dc8f0b0fc486b83e7085e21121ffc629008641ec1ff84610a862be41eb476582f23462331cea91d8a363a2d7c41700aa358c01380830e7e1d0c672872b0d3233a40d18fe320a23d0c7bf824b04ca1c243c4875b090e174422c8bb70ad1163607f82fe83bf3bd40ef851c81973f6c1fa883f0b1a1a5204ec09d0212032a0a3c0151df1032e600809d12d20a945a285090196111c2cc8543171e19240a38901113e416c221813f123e12c442b8ea8828f0a942cc8543171e19242cd861d088e198c0a380270b5e1d0482d875f027e110c81f8a0a8c93104c7a3803520e5051e152859b0c3a111c2848417009e198c3a087430ebe1a647448765004e16bc4d1818b2002051a065cb45171e1e14472844b054a25342848417009e198c0138d690e821cfc3a180ff020603f43af8ce50e561a647a1806b04be257c82d813f0c923f8c6b180ca8c9304fc15289ab200226ec25b864892bf27dc5458f0d20022c124a6c2991a0e321a3c2cb4508263d1c01a87410e420fd42a185e28ecb2724524878b20022b2a3b0c24b1e590ce6014804f08261d0439f87430e421cac34c8fdb07ea3d0c82a8e890a96253216dc7750d2908661dc8dca813b0ce44868969168a1e143a68b8f17be10ac6f18e211bee11842a1809d088e110c4af8219187e29044f3421992be302416d8ce313de26ac3b28761050a00c417d86ed0d7a08624afc15902be2a0204ecc3918ba2a94223844302ae282465c850301391e165a28b8f088e30043c288f313ce105c0278d6312b11e165a288e50cc63c2441f4339968a24344b48b8f006a167c2098c011eda14247a387410ebe1c841fa83f30a8611842ca8599055a111c19c80551ac61e144acc443187d134e2218cb8867318740a38443067226a44d0815f207d)) (q (ReplayFast.packedGroup 6 0x48c53340bf817e08b44ae42058082366a05fc0bf0b0243c205fc0bf15bd080e05488db11c6052c28d40bf80f2346c03c8187017e04be7438c0e817f43c41018079030e374c22584050fa60b4c2178b8f04fa1f643fa814b04c623ea03ccc0100d7021c20281bd040a01e40978adf00d6202c5328d0500863fc45e88b8f1a0a010c7f8881a80d7303c6828b8f0b6a211410180431fe2239401283eb0b6a346409f8d070506076430a844f09f201ac47b858517a20bec05f406b804a013c16986970d561cb4035806919d23b8c1139050817f02a403786d10e1e02fc709836f01f63902097c0791c86081203cc12f00f108b668790f0829b341c2158333045a342204ac509168901e65e38adf04060b8c0438405037a01e45ef8095038e277204acb8f008605340548545012a0a0c4728bd104c620fc17d88530d2d0b8e56f8203146a16f437c424b90622e3a124cce50e5633a47b282b50a6e15a43c18706840b01e45ef42039016299203cc087080a06f403c8c0083571aec504413180aa02141f590470e3e339439586851dc633a47b28205040606ac124407980f207641f581311c8a1c7c3918ce50e561d0c2da82f7208606c44dd8447165104c64058a2d00f2092c0ec880b0b6a0ddc22f829d026226ac2238ab6826300a41f5883301560b8c7ed83f50262160c47b445f8b8629d21bbc07904960104405845f053a385c45282751c56006c6df82350bfe0ddc17a445f8b5e01e2125c5810896101412580630f09102682181b087531dfc3a88f2a872f1c848238a42849716040ec844b07d610141cb8e450e3e1c8c672872b0e8616d42e1904305ee0ea40d889bb038a1e120d8cee319d23d947aa839b049603ac0d887550db10ea6579844315d90bde2338085096e0bdc0a685850b06117a1cbc80b0b5e28b41cb880b0a7a26aa1cbc5b5096e0b4c4058a43010a0fac823871f19ca1cac3728ee319d23d942bb81ab0496092666d86fb0ad104ce2218a7280f301e46828079025f112c68784ba80f3300403c8029009e04bc16981331c8a1c7c39487230e561a6c3a18409080e3e640358f392086039412e82470a0e3cb4060877504923c4c1528ae0849326fc2228b248267202c516880b156a202c1528e85027e04cc12489ab088a298a124c2a5096e17ba099c029015638c41fa41318d561cb41d4412f80f204bc014804f02623914394869b00d6357c5774131901628b2097c04f07d602140978e4508ce02a40a686cf05ee1c7c39287291c5e338439586bf0d3614e40998409080e340c30983970b42092407281010e1215fa097c12f00c60fc422584051abe09f421787f480f301e409888e11ebe32fa28dc05510a104c603c81311c8a1c7c3918ce50e863ce482184f90a0e030428d84450e9e3d7c09089bd165e34cc6f8474f8e3e22543ba84431185146e45f8f5f1641030633380c107ba0f44633413180f2202c0988f5f156904c640588a480f3202c03c8131088a30e428d8a1f1362391438f877508862bca28dc12f10b6199c0608507183a0f54623413180f2202c0988aeb143e22ac5764131987204bc42d866709f630743e98c40825f202c53a4079825e111422584bb0fa6202c0988da9027e146c5168b1b08ce01e458f451b9802299442d86670f5104c646088e11016247c09888ae825f04bc3a7889f141226ec090851b10161ec44d686cf0cce22723d8c7d30f62199c4f747b1901626aa3a7c74f0b7a110c571474f83b21d3c60081210b7a146c3d886cf0cce06740fc818511a7110c5ea47b18b7a202c2218a688e9f245c40587b0825f202c097874f140e26a450689b90cce1f4c630474f90161d3c4db899b11573dac821474f9016282427d90df135504c627d885a825f04bc56e812f10161d3c098489d833a318c0c281f88e9f202c6d4818518c22ab43338bfe8263248448a88ad113a216c4698924825f04bc122880b15b6391450e412f848a015440583eb106606b47258ea7097a36dc35586ad0da21cbc7b28f550a6e04bc6d4813f0e9e04c400180a90c260fcc1fa85eb218904be48c88ab1a4e02a4469812f029623e24d0c029009e0fac1228ea70b060fd24aec405128f021c04e480b9a16202a486cd3d1aea401a44ecc610cce22fa3d8c7b1114a236472285bd048a05a23d8c89d1c8a1c7c30d87750f61227652b8a430b7a18540658f38911f39542218b0290632054608866b11c920562cf88e50c2a110c8218c08819700a430d80ca901710140438d1303791d9630a90428e8f27a4450883f1399162605985888e2b110c44e46bb838a238230cc4f91bb906f604e861912d234140de42ff838a27720dec5af168a0bfc35d81bd181d1aee5a2878905fe14246878c8508263db46db878b156a06747928b2686a30d442ef42ab8b6a28520dece870ab2373471e813f082211840de861d055518fe2de8c268c3302744b484e70b6a139c68285c318890a9e1538c648b5f160487944e79a1e303a201c02921290bfe6878cbe83bf343c64241cd8dba24ea0e4c5c312e5029e4bf8de5111d02764b4809d014e06965a281c90b0206940ef8055088616bc0bd8619008611cc2018da10eca139c0e682fe8c33112c63e8d631b520e4a2d7c055168a032477186ad0d3216bc81784111ac6253464b8d0b155916be02a8c7d1ac60a8620b897683bf) (ReplayFast.packedGroup 6 0x277209cc0cb00d601e40bd880b010e101409c814d08c21384291809c829b170c4fc8747006638b209cc5c3135904be0bd89930a2e35cc6929025037218b409c83ad058213dc24b81fa81972f1c065807900d605ec7438087080a02746e98993025e1714291880b00d601e40bd8a6b09c211845f2814d11d504be035807902f6032c7438405010e37bc04e40cb904e032c2d7844300d6374c5a28d2b1989032e035807902f60d4c042806b00f205ec094880b010e101404e81d9025e032c0ef8c290a46138423083771f11077e2028087013a077c48185bd125a01ac03c817b0a4613842308f890886091449041df880a021c04e806b00f205ec29184e108c22f840a6c61b1f11032e5298a8d116229dc41f866b0196432a097c5c3080a021c04e806b00f205ec29184e50b7e311c31a82b11b163b7a042c06b13da01e2035cc01010a021c202812f1c2e01ac116812f010a385c14e8041010e101420880171fe206f2035c06b02da06f2097c12f010a0534171841303bd0b8e0438405037a01ac3e2822c829b021c20281bd025e0e5c0a6422d845a04bc0428087080a06f470b816d0a7a01e2116c087080a06f4116812f010a0b8c20b84131a1e240a171c085089601ac0b68e87097508b60438405037a0534097853c829b04bc035847b029a170c4e8414d88f604a40ec808300aa053411682e30e8a0c9c722871f0b6a0cd2171c12903b2167c2e182e320860cd4221871f1c8a3092171c7410e4239145df422d889633c43558ce50b861c8439f8e45208608b41b0414d9016117a097c087080a04bc0de814d010904be0428d0505c602140978411082e373449342e3810e101404282e3029a06f2171c0851a0a04bc20b824b8b8623ca042cc01010e101404281bd0826105c208880b05c6092c29c89011ebe321229cc5391fe200dc29e453988261044405853d038a2e3c5458c4f0a7205b44fb8b0501f228d463e453982ca21ea125c24b1a0e390c684907b0a8a3464141854308c204fc2b28ab511ce14e45c745658a8a17f41888e4314ca2e3c2b285f917a114f6225840507250b8e04282e3072f104c5ef42e385c6021c2028085037a0e5c20880431a822772171cbc7010e10140de83970f8a0b8a29cc03118c62c9c17d80a90666031412e86c10dda00121cbc085082e2392097c5af010a01e40438405037a05b40974085810a01e40438405037a11ec504853d0a720e5c0428079010e10140de847b02da3a142bf89f71426411c39185bf0e863ce482184f90242160a2bfc07902da3a1423d880b0afe27e445089ad1c8a1ca4391869b0e86415479c904301f613e428385828aff01e40b6847b0afe411c2da87290e4616fc34d87431e72410c27c858301f620642c2c7151145160e0fc820103720f74508457f80f211ec4ea453d8a720e5c04280791016021c20281bd08f605b429e8e850e4627343a185b52086273c22189ca8a7b2724722899c8a7301e40438405037a1f145c78079010e10140de847b072e021440589e7135627dc44f8e450ab620fa1cbc079010e10140de824b82da3462042c087080a06f403c816d010a3a141258c0300f205b468c8e8503b204a44058be1156a39141bbc71f048a1dd419a424b86ee01e40ec8129171e092c2da8079070b05b468c8c86849716d41254377971e167c0ec80790252092c03c816d1a322f7a125d0470e3e091419a41b18d561cb40d8422d88863092042c085045a092c5e3433599ca1cac0d8424b83b216f40318b8f10623302116c079045a1f14479422d810a01e43e285bd12510216042822d0b3e07642218c01171e1d9461f422d80f21f140ec824b180102fe553904308862aba042c0790f8a2e3c0ec881511c101e603c80bf010a08b422389ae85ef346c4a3407980f234141bb4079817e021403c822d8b6a2b8a03cc405010e027403c8d1b017e02142218b8f160a411c1228adc817f0ddc6828377010a01e40438405013a048c5934085817e0bdc042422783b2257205fc5af044d0216113807910162d146e98187072e0ddc7ad8d1b1c2e02fc1168335010a14e41c289d48a73160422584050f0902162da8be30b6a2e4c04285b502962f5219ac44b1a36101422389d5030e385c6e983098b021e12116c1871c2e3d6c6e9889710222324098c14b05f61f5c7ff8309066a148c10040bf86ee2d1403c81871b36008470b8d1b1eb60e5c6e98227017e14e411681310a2e34946ee84610e423e24101c5b517c504c610180a917ba16d40988bb4845b089c03c8405168a374c1cb83771eb6346c0c382030896110c630814b045914e61138079168a374c887822700f22d146e9839706ee3d6c68d81870406366c0108e17015202fc2cf844311fe04c44684203815213a428d814b179626841014085809e02a404283eb208e213438f844f19c21cac3818eac872f2d1429c8079044e1604405844b0976346c4cf844714b6202c6e981871c2e22941cb869720aa16d407d85bf03a22afa29cc079168a061c6e982271016366c68d8021114a14e453185171a4a110c6ee84610e4216d47ed8a8e8a73268452d4227844e0ddc17bc40503b2021c682809c844f01e45a28d1b168a01e411382f706ef02fc5e342f79eb6048c6314227968a089c0a58079030e374c2258405045b10bc3ec4227901601e405f8b4514ae))))) (q (q (q (ReplayFast.packedGroup 6 0x20417f81b901fa0b0420b804f1cc23f547a180691ada0974132825f01ca141c1258f2d01be16a42d384b5096e12cc24387530eb61c3434886db0e120d2418981af073d092e2da82e281fb1a7c3a0802d00d6410c2088417113e23ec07e892705463a942cd883d0c3a175a07ec69f0e82410c20b84e90b0216d422380fc837300b404586a10d321a7439586a50e222d14040807905a6059c0dc82c1082e013c7308fd51e8601a46b6825d04be039417285071e5a079c06f82fb0986092a172c5b50b7e0b8e2c88a0b198e256c66442c1913e111448f41b982ce0d6c34f87410d4633fc03c84fb208606e42eb8417125618741ee852f0d0620e480a836910390aee0b382b189b61342150c5070ec1070e15181c28533112c0e284450726410c63e42878e5601541f582bb0b4a16a4372840b096a12cc24387530eb61c34384834b076e0be41b5413982ba18a41eb813907f1095620b825484c33ac411f8151066a1a5210bc41701020fac49f869f0112131438285a50b4233a46a78fd4835319cc30a40fd805a24b479a869d0102248c0d4887d1166054402388c0814f01e40538b4501fa076c4bb40fd814e01e410b8bdf168a112c130867d01fa0a444ee8299088e31942518ab681fb013c20b8581168a00b4169844b011639846b6869d0d42097c28685030e561a647ea8f4300d203f4796876913b10986225865f0532111c4b6421780f2029c225885714260a642238cce814f09845ef80a70a4611cc3ed8216814f0a84016807905a6029c12a8d6d01161a743958f5519ca3b8c276869f127e25b4221894c814f00b404586a10d321a741508d6d0d4e2f7c13082b1009e3984034826504be40ec3b482870582111c05342c1857e111466485b9198d0afe50b85b914290a1e3958f431faa076415f82868563379432f84450ed22534280892a84c30a84130849900f225d4169825520761e2415842bf8b3e039404083eb09d61cf429b84470ad226ec3c3858b0d1d0ac6016808b0d3a01e416982551ada0a1c15785b505590abe86d8a12850f013c3958407010213ac06f8b290b16261455b4261805a321414a8f350b6a1a746438ce50e56098422389f684c335b477184431eaa13b463e425580aa00b404583911cc21a743ba826504be339467488491dc5092e1b6836f071e0cb206fc3eb01bd01e603c8bc68493104c30b422d8a46210a03cc06b00f225a2113cf970d421a6434e872b08263e0c34585eb0b86098487c407980f216f41138b8f050e104c58b8d6f045a09242228c0109f63022124ca0909f6029a116ca151982111427d8cc6844f2e3c03c841300d60a1c345854321e60b9c31d886480f301e45e341df89d61b9206fc6e50e560b9203cc5bd00f2304204ed03b029101e65ef814d00f22e3c04e80df178d027604e8bc683930704783409d813a00f42158447037b28241fe8ea508c226ac3de80a78886282a04ec0a7171d01e65c78079013a06f461380df81be25da0dec09d171e01e402a8de5037a23cc20b89591bca23cc6b18b452076261457786eb14e906f66f280a781be239204ecb8f00f201ac202809d014e25cc4bf883f20761a54221894919ca3ebc4c84079980201e45e341b982ce31520d4c4fb096200ac0b18f451c4a1fa434e40798c92053403c84fb171e00b41438d6d08222f7c01e8ea507fa11843de8a64834b0f54157414d80d625a209cc543080101e603c88e4825f18ac713407980aa167c20b8079004604bc09f87b51d623614749869d0d42091c672872b0d3233c47a1806907360b640758331057d04be03c859f025e30e406f8b8e82630b64724412f8046105c02a886d168a02140979043089e13e42838ddd188e1a7c4408089066a059c34a8c1d00d20f547e7412f90da105c3a0873f0e86185434f8ce50d323d8a042c86d168a008c20b8055010a032c22784f91bba1a7c4408d99066a0b7445b40cb8e821d0c34f86991b320b746ca4085a08613ec39f8d6d19ca0b5c6784079882e167c0358405013a076403c895712de1854821844312e101e603c806b131a101404e81d90b3e2e3c20b805507d62eb401382630c2a1a5c34a8fa520863394395833519e23f547a181a911ee0ad429b82490ad2173c76b878680f301e4472813f00aa105c06580230f6a170c749869d0d3e16fc39585d30e82311c7aa844f0ca213b461f40798496101420b807903b206f47918ba50b860a545cb4079882e2d1403c80cb0046170c0428417172e2b2409788cc80f32d142cf80791e322d1420b8131004602145c74131882e01ac5c785c312de1d944b84079968a105c03c80250196170c0988085852a021479a4131972e3d14097c69f013d032e03581c880f3105c03c80230b86291414a8346810b35b434f861880f301ac2e1893680d702146828087080a01e40358087080a061c04e4079813a02140358da90196202c22584051eb6211c03c84171196104c1bc88bb0262229a065c08500d6010c065829d200a095403c40cb80d6101417b4085810a0e5c0428411205e01aa042c06b00f205ec0428b4506a6089a042c0cb010a01e423d89e6810b01ac03c8fef00d601e40bd8353029a01e40438405010a0274035844b080a11ec0978448810b021403c8087080a04e423d809c829b01ac03c817b06a601ac03c8405029a11ec0d2414d8196) (q (ReplayFast.packedGroup 6 0x21720bbc1770f4e05320bbc04702ee1dbc12f4177808e1dbc00f8bdf029a104c2de8a7508b630e200fc26502ee007c66740ed853603b2132c04704ca21d4139410d84ea376408642a184ea0a6c463427384ca011c0bb827504e60a1e1998b4484e705dc00f81c5029a284c02a8ab505fa178a132c14d02ee071400f84571909007e023876f04be007c0de8c8683bb31ec0b18a8e837b218c0a6411582ba0554554401f808e0a7c13a806b037a403408a8261003e01c208ac047053e40340a68115168a056c0aa8a80837b011c0a68115168a05740aa81dd04ca053443181bc84cb011c0a6811510c60f820eec13f053e071413a89c103ba269a130c4750a69097e0a6825f09722f7a12fc06b04ab07141e0841313ed06f60238115168a0a7c12a81bd18ed095613a803b080a10445c0801b00b601646df90a7046a34a416182ed073216c20dec14d0cae01540238f0b1ac6193439f819d19ca1cac4478ce91eca02bc15981bc84972ad40b18cbe82ef05dc60782458ede011a114c15d02c605445a28a8d1e322c1a10ac16702c605446308bb314f5084e1458bce82ef2f7c0bb8213181e0534209824905ce18c458b834d0b8a2f1a109c177089612ec10989e7088e3112109c413029a0b9c318895f0b8a08462238a16803f110c00f417797be05dc5a28845029a084410987cd08c2104c65f834312a2419c5934213829a12e4209804718760d0c22d816715e2044c53b4211829a12e42098047042230e41a1845b02ce2bbc53a8113983a044c8504211829a2c5c14184b908261f3414585c505ae33a43558ce50e421cfc4078f390a8613242cb8c5d0c66330a0fbc245101d05de5ef814d032e3002079cae521423072076cfeb031e0c14868401f82ee416405784471a46075407980ed211a428400f82291dbe16720f5c2a91f99078e23c8d82838307042be41bd8ace36743d0813c837323f40e289f081ef0e3407b8682835f14bc78a419b8a5e379a082c52103d5040e27d8d6c81d311c477140c58152052c0624079882e0b6a023c047029901b6209869d0d421cac34c87231faa43e482a8fd9101e091c19885330bd61bc2023cb8f00f2011c2098011005e020422583eb020a065c0368103009e0efc2b588210cc619f4203869f0e42140c7ec880f1c46152c10a80e90d2904160238b45020604142d18047082601e40088f41035e30041068445033630220d7c079008e104c008820d02d226140d4cab504922a020cdc4fb091d05a609f804f005e104c05d81491e7206d427c81f901f62b3a082c56b0826013c203808107d61a74350869f0d321c8c3a090f920aa3f6440782650426039430884530a9602e40f1410380f2011c209805f11c9011e0238b8e81fb008c027841701021a74350869f0e561a643a08fd51e8601a46ca9033089e039408182470a1a09a479686ef01be1d4422c848681c709a41d486ee81c3005476f40a7831211aa023c079005a029c5ef804701c20a5414880fd00aa30040ae85091e3e3a4c351869f034e33fc3a0844f082206a407140fd889603f42848f1f10da1a7c3a0844f0822066a07eca0900da111c66040e1814e01e45ef804701c2076c07e88e5020a00b4045869f0e823c2c208815d00f21a8c67f8169035300f42848c0f07fa118426b861d201e2f420b4c02d01161a746728ea902ba00b4045869d19ca3b8c674839b0102068c74a86a50e2219241438c10820b00b404585b50d3a339475486f881fb029c60040e1805a022c34f8741008e01e422580e110da3c2c20880fd020a05a40cdc19b038a00f450989ef037a204c15f416990da01e42da82ff02d1041603c8047005a038407e808b0d3e1d04785841110da14240ae806b089604140cdc89f00da1192082c35b03b2071401e8717037a282c23b8479057e0c444d5819b0a321ad207ec02d01161a7c3a08f0b082221b4284815d0d4633fc34e8273096240fc43e84610c3a03f438b8927201e23ea07ec8e5007a0aea070c08b0d3e1d0434e872b089606ac50484171faa01b46b690330ace33042868cb9059216c43288cc2808f2d14016808100f20b4c1f58c01035e0a0c14a8291037203f402a81f701c602244408f45008e0f4447284170352113c28382170b8e098419a879704ba099410886950d920bb403482b3020a33a4070868881c7015403c82d30d3a1a8434f8ce50e561a643a08ce91dc6239420b80691faa3d0c227893f01c60a820fbcc0111ca105c0d4904281fb03f42c88c0881fb00b45a28c01052206e404083eb09f603f44408f4511ca105c0278d6920861cfc3a1872b0d323d0c6ca80e5090a099410881050d0a1a1c363404795f6011c88e41b9885603e417f8c090856048401e807700b2012c5998e01108206e40448f45027e1df4540877b026a28b20dcc42b024200f403b804b0d3a3394771819d04ee07dc12541af80f230045a282d3035e0954472802d01161a746728ee3033a015401e842b01f209dc0dc81f71812092e2158e010242210412f824a83ef048409f81630efa07dc1e88a8084bf12c427d842b0d4633fc34e87350bae1344330846109e2360424185f10959092e090842b1666319c5958135058906e604586a319fe059c0dc8cc909b61d5a0dcc1670d4633fc27d84b1056106be016808b0d3e1a8434c869d0e5601e46008b4505a6) (ReplayFast.packedGroup 6 0x40c04682d3008e3c8c5a281c502ce05440b181bd13d626d412a89a2837b053404682d3028e07140b1813f037a105c7918b450046013c081804700d6072c3a181c90d32079c6ca80690506097407d83a107a23f74163848c8397054409f844f208613e410a83d11e2e07f40da8b02839302340a38417029a3c8c5a282d3038a059c0de804f0206011c03587410e861a7c34c8d991b2a0a0c12e81c905920c0c1d041c5829a008c02784170102011c10787b50d3a1a8434f872b0d321d047a18fd51b2a01a482182470662039413486ef0efe1d4424385d10966037c2b441bd828e02340de841705a609e40a641bd829a02340818147082e3c8c5a281c502c6054409f81bd04e62a2a0e4c13f028e105c081814d008e07742348c50838b10140a687b50d3e1d0414c4147828e040e0818c0083730534023820f00da3d02081c413011a053406882d3020607ac089c14d0226104c04084c50992141c27d8fd90e3e1ca439580df0d363d0c7ea90f920aa03941238f2c8207040c0dc814d02ce104c22d805b1126065c44c41b9882602340818447088a07148218413029a0204023820f07d61d0439f87211fb2203c2f584c708c61b94389814d02ce016c0dc8197123507160a681670826116c02d8c61032e22b2081c14d01020fac7a0869d0826417434f87411e72130437290431d16118c2f5805b038a16142238102838b011c107871282071114491408d8206053404681bd020631dc0a681c5082e1ed434f8741089e13e434e872b1e86120c0818f232086141c5a281c90b7a278c2228c24839327dc63e8c890392321a0e2c147020705340e28807038a040c046814d0396084c60e89e502c2056c0a78a71168a1c745754213829a011c1078213044d072e209814d02ce04340f58c1d05ba132487c855b1fb10716081808d029a016c87e41038b5e05347a0805b008e083c0e28103122d0716089813980b62392081c139039503ce08b80f2811b16bc04681c504622f6c09f805b029a01ac0ae8151168a099420b802304e608a463f84cf020509ce20b814d008e0aa436684690d321d0c227850704aa2c2a132c89b0e3a22ea118cc77046205320e2c08d027e016c0a680470896104c01781c5032e12ec15488d70e521a6c2348916832f05340178413027e016c023819702a204345a2828311ae1ca434d84691182095608b90a0838b0234023844b038a12ec154824504aa165c3198c390b8a330a12ac04f082605342a1880f0e521a9c34d8d99081a3652122c05b11c107160a6805b0826116c08688a503d613240e28fd883d7123c0a641c5809e104c0a687290d36365416e8a74821b3e0c2648d6e811b02340868c77008e016c0a6844b080a07ac0e288ed12061b342e2890683d705345a2886d028d04360468c7700b60534023844b080a04345a28147038b105c02787b50d421a7c34c87411b2a113c283842f1912321461383d505520b7416f887e828f016c480410d80b6053422584050a1221b445383930a99023602d814d008e104c82e8f411d16118434f85430e823ce40468b4521aa011c0a6805b1e82104c7458543041e112c0e2810d09760aa42cb8633028e072e113806c838b053402d84131d16150c2258283021a12ec2cb86330272051e47885c5123904e60a68f410d421a642098047041e013c6ca82dd00d9044e209814d1e821a7434f87410d421c8c34c8e8b20ba0204308410d829a104c22d8f410d3a1a7c3a086a10e461a64745905d00b6020430888ae811b112c0cb88210a1a12ec0f5891c80bf18bc2ef8323069e0e2a02dc047039621d40e5804700b609d4143808d0396017c0a6408d80b6011c13a814d048a04340898b45209604e4046869d19ca33a415987b705e5044e0e5810d04aa053400f8139011a1a74351869f19ca33fc3a08ea90b6a044a09cc255003e16047d1814c821b09140e5805b029a007c10681c5008e09544f78139168a04341554139838a018c0a388370d3e1d043518cff052e142478584110271095612281cb008e0a8402d40ed88fe03b2122c1cb048a011c2af805a848b2d141228255003e16040a68fa3011a1a74351869f19ca33fc3a08ea90b6a053400f81cb0227044c2848f0b082204e44698c6084ab2d14122804700b60a6c13a801f029a29946c3869d19ca33a42df82b31aee304a122c2ff00b5072e0a6801f00b608345ef40f382ce05440794177860a06047bd41478cbe282202fc15d02aa017a089cde509a6330202fcde51549016e2d7801e80b311b41fe401f981e007c023817702260164747805f08261dc41e94059808e017c2088dcd0826044c14f827502ee007c0a6806b07d6095463b811b1c022e040a38b450036016c02c8dbf060e195c18e90a7064615445828c7d039604f4237835080bf011c3b7811300be2f7a0decc7702ce313a089c01f0226099402381771d1e2f7a089c245072e06f40bb8047029a0ac461c815d02a2059c5a2811315dd097e1458bd0837b007c5ef814d09723d042de869f1872279c3a0904321c105de00f804702ee09cc0de8de9080a011c2cf81c504ea00ec0a6844b04be05540a48b451c56006446a8448837b011c1398177037a37a4545405f80be0532139c177003e09cc15880470ab216e47238c46856316f400f427382ee007c31f8265829a104c17385bd0b72))) (q (q (ReplayFast.packedGroup 6 0x2fc20b8047011a1ed4011806d089e04ac5a281130175011e05f805b029a04e404e8023082e02ec0898b45008e017c2da83391ad9011e023805b029a04e404e85c3017e02ec0898b450046013c20b820f0b3e017c6cc8e61107635b434e86a1048e140c39586991e8601a419880e501c5017e023805b017e02ec3d9855308fa032c0a6809d05060a5c5e8830501ba063c86780ed023a042c136805e817f02ec0a68139019602fc04687b514ca05240a6813903b62d1481d805a817f032c05d814d02720274011804f082e299472b8b45017e16fc2da8cd3142a14a46f5814916520c342c584d8817f04e4027809d029a105c72b8b450b8602fc0118081008e083c1f5859f0b7e037c6cc8e61107635b411c869d048e040439582691e861bbc37a877f0ee615a4287857703bd037e2c082831f4627741e8831a819716bc04e40bb817e300204ec0bf008e016c09c8417029a032c04687b5004601b4227812b168a0274089848b1805027606f80bb0272105c0a680cb011a1ed4011806d089e04ac5a2805b013a2ad206fc139029a032c04687b5049602ee02d80471bd2016c0238139029a105c065808d1b3202ec05f81308197016c0a6804701be040c0868d8908fe1ecc2a98113168a032c09f815b18c603cc85840cb808e016c06f810d02262d140658139029a083c07e87b48227060c6f7410d820604ca065c0bf0206037c02d814d0272105c02780cb089e13e465f8a13088a347466290331689040e08180df821a04bc09c814d02262ad433e8b450266037c0b08c630d8a051e66785b919a1037e097810d022604e40a68ab50cfa2d14099841701021ed41868c43199e284c34e84f901be37ac2188b271a8a0aba099c0bf197d044e05f805b0226011a098ce55187104be08680bf00b6011c1de81139caa37a461c410d829a04e401180bf082e016c023810d0cfa2d140898131051636646b6869d0b8a1cac7ea8567025e32fc157903b0b162c9a097c5591c7a37a4863812f198504c66318de918b9044e09c814d0cfa2d1405f804700b604c40a48113207632fa098c139029a19f45a280bf00b6011c18685c509f2044c65f8cd10312138a089c2a90f3104365528de9156902fe0a681390046105c02d8081008e0fac7918b45017e044c046810d1b3201b47a2888102ce113c82182170176141c26281330b0e04c2099c1330916332c78c8b2c82672aec53c8a83157e15645aa4113817e044c09c814d0b8607140998151082e3c8c5a285b5142a1c7459441138266053408981670272105c7918b4500b6011c24581968267044c338814c822702fc09c8417029a013c0e280cb0b7a410c15640bf8272105c0a68f2301020fac2cf80bf0b8607140a88113011a3664036844f2086161c26281318e0a06c2089c14d0272105c05f85c3038a059c0a881631e462d140a38131008e02fc09c814d0b86071420b8f23168a058c0a3811300b504c64e9871d15a502fe09c8417029a3c8c5a2805b008e04c4046810d1b32059c05d80bf026639540cb41338226307205fc14d0272105c098808d00da410c7a284bf00b6011c0998e55017d04ce0a68139082e02346cc80bb026504c60988139082e05347918b4500b6011c245816902ce065e0898c6282d304c4023805b091604e420b814d1e462d1402787b5038a1a7406585c50e56410c6688f43090605a2098c139082e05347918b4500b6011c09881471e8a1eac6b5869d0a0e1cac7a18fd50906159c10881691c7a431c097c12f0b2905a666281c11425051e22389aa8263105c2ac8ab50f560aba089c11703c5040e02d848b008d03ce252846a80f301e446c405b80b62f7a05dc2dd05ae08fc3548ce8811b05340278417008e083c34e86a10d3e339434c8ce91b2a0b6404f406d829a366420b8047041e4112035c28b1795016e0a6805b041a16ba02dc139082e016c0a68047041e01b416981b900d61a5c396882121f241547a18fd5168a0cc4123801101ca09a40b4811280d704e403682d303720534046806b0d3e3e5c05d8c6308ae3eb40ad814f168a250438e8a6680db023409c80f3082e0534023820f0d2e1cb441090f920aa3d0c7ea80e50662091c0818c1d00da09a47d681138d1e1bd2081c14d0d2e43e4023820f05ba089a079c44b097602ee09c8417029a1c8440785430d3e233c7cb408d829a04e4023808d01761ca4390869b104243e43dd8b44817703cc09c82d3037204fc0a68023008e0a6c02d824908ae105c40785470a860c0405d8f3909f2040c1e88a191b2e07f4178826d0705040e2258b45120a19f455d40bb829a04e402d835b017503ce0a6844708ad02ee05d81a8811b053402d824921e502162a1823c80f30a2c46d405b9802016c20b808d029a011c791810d027e05440898085053604c423486950d3201e4672872b0e861022042c08d00b6043409f8103082e05347918b45008e04c404280f28263023402d810d020608c2089c14d011a016c08681630206105c7918b4500aa085427d90431f921cfc1208742810b16f4042410d882e05343da81c502623ac2081c417029a3c8c25c8343021a040c6728ce9022616d42c781f70669044e0f582d70225016e122808d00b624040a684130972059c22d805b114a065c46d41038826053438f873f1fb2132479c408d820631dc0a68147082e) (ReplayFast.packedGroup 6 0xb1c030810f213a006409a41459c86303a099c573161d04c62208214824b03cc60840fd8896077c63340f388960402078c2a51d9a025c01f819481df0a9481640ed89622f4a071c50901fe09641da8f450d421a6434e8ce50056013480940df847e367206dd0d707ce1f9a06cc62901ab152477280d50e4e10c485240d59e9e3b92065c15f09fe069c3d7824e81770a2c6e740b78202329203dcab7165239a4663405b808e326a001c1e7000501660238be680af0ae4602400397ee011c6e08002803f10f4117400380b612ec001801f188e04043e58cb6803f071c080844908560484297803d07fa1e742aa854f00b21dbc03d805d19b2103c24a85df0c56166c0d286828007304c00184bb00ae25cc00f81010b7a265a02bc4bb000610942978057016e18c405d8e4720de11042a18f0308c2166c14184cd184a29b44f18e7f15c902de613801f1bea087461f40578976000c00f84250a5e040402b86310176391c83784410a863c0c230859b050613342de89fb19022a3c73f8b0880af12ec001801f0006040402b85bd190d02c60588c4d029e2c02058c1670fd9015e0808df50b7a331c660832b156d007e5e0898918e214bc21280570c621b1405d906f18b21104065802f0516007c04740578a5e040402b83d50c661a0c33f86090c161ce46fa80d5027e05bc220802f003e022202bcc591bea063c2208101196a32b42028063051600bc04786a319fe1a7467283e9010232c454e8a05092212c4814845b10b2119c67b8ee10af6106c26a800909da1ccc31383ed0d25007e098869c800712ec00f8002807314bc111401f807230bc2c0801e807304042c0801f0b7a3292001c4bb196e000c362800318e22f0462c89890a5e18c48378d1101960a2c723854314420512001c52f0242000c02b80d907aa18cc341867f0c12182c5ec89891866048406c81010e72035409f8039024204040ff81bb1e66176c24984810952104405b4039820200e44fe81ed191d00e67a0869d19ca02c401c828310d1036662c819901b230844be8c6f15fe2a141458ddb0f5903660cc8c5903f2067406d80d91865036e0928987128a199c49c40d998b20a2c87b4057800614bc090810100ae0f540b7863303f619fc304860b0e7203561c3838905520c3a052c2390cb5015e0018bd90a5e048408080d5036a015c0ff80a507b60364619818f18b2262414581a9104a11842a185950b3219dc1ba84ab01e204f206cc41101da437479e40d5831e31644c48c3305163244058cf410d3a339401c81a901621e6c0e440b181c6280a01cc8050f362812001ccb10006060407e400381e600e429781210202316406f80d500063bbc6a08057050203640ff81bf037638e4137882f093e02c48408f3306ae19fc19d813281b30f340f982cb014902c601c8eef0a5e04840ff81bf037638e4137882f0c12036c7da80b10a82177c315859481ab00e4297812103f208045dc83cd1bae37f46d1841101aa09bc638898918b22e240d4882508c2150c06c90230b29035601c832101de09ec11280d48007316406f8265184225f46348aff13e60a2c001426581be275c4c481ed9e821a74672878d15d22c343cd8b1881e702bc0b580390a5e04840798f4d177239b2061c4ff0962363c061875d0aea2f4a061c1a70962363c0af875d0ece339439a8bd30dc63a5c0d180a109e615e40f680531e760e741b8400f801e030a10ecc39096213ec10e8a74849b10646ee424b929e0ec45a942499f7a1a74727424781f6091628181128483011c4ff423f9a4641c4850423d92f21d8c722415d87d205746fd42398d060e9c33d4231808e328a0fdc6811c720ecc0fd412b804604aa117c04712c508a60238a5c844f348c2c442178b862fda10ac04717d503c600e80f0842743045bb42118a4219620aec6b30365047e82b811f207103960ae8f611a020392106c10116f907de0ae8f2f0bad07ae0a787b483cf2fdc0efc5b903bd078e0238bd683bf040460841dd883235ba0edc2f505e2075e126868d04fd072e0b3862506fd072665784671541071612e81528383106420141bd9abe24a2078c01501e106e62a890c6836f11d488140178076005a0d9c0830bc1034e0698b62836338440eb40f188ba03c424941a1834227d45b0819f1605068606e89c3034226d20cbc6690cca219a0c7c18f18b104ce0cb8132835300bc6a84197832e0d8c1af4197902e0d9c41440df81be31620c7c18f130e059449c418f82ce058454d40df962a037c4c34169853e155c117871b05e904c60988ad882a701347bf86a919e105465458c7d160a1b745b1414d82b2040a09cc0ff009a291a099c7fb0ffa0d743ff413193ae1e345fa412f8a062d12095c04d0fd5047602e8c5e8233055c4374113834e1b7a086c50d0a063282072c46701ca3a0a085c0352129016e192805a8207354c3b18858820310fc02dc05b17d5016601e842b00b103f60908f4c81e702bc08c803b03f206dc0d9886081db104470040e59de2135a071c4671349000e28d878d000638fa06fc153128903760d387f6819705240a78a26817f00ac72f40bb8a463444400811708ea18c4257409d855205dc00e823c811b00ac0aa8e3b1d2d01b62fa8b8e80bf017c62c40699a1e25a202fc21907762d3202dc04717ed013e0148eeb07e9011e02d814d0272)) (q (ReplayFast.packedGroup 6 0x148c0c1825b08ea045c4c2804501ae07e435b801d074a06c2070c1e10f8d01961f18118800b239409285bd0009018616b82dd02a5016e0bd8e17054a362c09b8edf02760eac1aa85d50bb21c6200cc549020500165e38005005210641f8844b0032016c030844100ca0a940918097168a011c0608445021a351c3a0872107ea150c2ce842f1f550306318859a817f05ec76e80e109c90196002805b00c211046828047083203bc5f6406180b6006400280290832018422280bf008e1104032810d1a8e1d0434f872107e60fd42308543045e3d047748d8702b6425c53e845515ed01960238065130607042a18e46817f1114225810108320fc42208b4512d2011c01c842f017e32ac64f8501045902fe20c8039008e02ae2dc8ca680cb18c420c822309f2351c33781dc80c300140308c0e80b7277402d80650032001420c804d01560a9479380c11ac6298c02684191ac60a9401480ff1d323ee428e84f90a1a150c30186d7017e2c92060c123168902ae026805b00ca006400284190156358c66280c1053a038a060c04d0832358c79380c1008240140768e99163d03b602684191ac62ab2060c04d0832358c01480ed01fe325c74c8fb90d2e13e439083f308c23f1c59080c1159903b602684191ac62abc0608a4e8157019400c8005168a148c0c38419005202ac32a40bf82f6401400a81371dbe067427284f91835016e02d843d0481016e22580050032019405f8419008e016c08082a51e4e03b4289843d168a2a5c74c80f5162103b61528f27017e0fc4289843d168a03d4076877101e503d6301817b1b163b7c27240f38c62132c36b40ed808e10640768e990dfd03b60238a251532143464e405b800a006403280ed1aaa110c02380bf083210f45a28ca9152e030474c8bab00b62c42076c0470b6a03b205fc123030e349428b84611fb61c840798443017e2782079c029049900660238e75003103be225830881db10f4651401981e60062071cb8f018310642a48cfb0a3a1c7c3918ce50e863482055c02908321c8c3908743206a093200ccc01003200140558a150182038c4d586c3138d038e05f82a5018200fc8008645027e00a420c89c70a123c2c3a0872107ea150c4dd875f096e3632060c4191a2602fc742816d135616e406089ba817f16d450940ab800a006460080ab083202fc5328ed1168902fe20c9001168a1e2c56f40ab817e00a420c8c0f054a344c0558e4514c902fe01484190b6a02fc5c7829d02fe02ac7228ab6817f16d420c854919f6147438f872301f616fc67287430f4a351c0ce84f903fe0f7460c401980ca00144b48c0108323c8c5a280470832110422280bf0e821a7c7a088cd02ce2b5c00c8bcc817f011c8218c9a80f729341684065800a10641e1406187b225a2002c005178d016e0bd8e1680930a5c05f400591ca03cc002804903c6390c11880470b6a3292024c441000a018402481e300b2346c023805b13fe27b402180651a362d140238133152901960c68645181d016e5a2804700b616d4500405b808e40bc2088473009a358c2da8c9f1aaa144c54b8fc70ae62c42024c00500c2016c032807b190e012407180ed13ee05ec21e8b6301ea03fc07786af0dc231f40d3850303d2055c6428561189d03be3d29041033a03bc63f40f5951a263c2dc8a9081db038c024843d02a1038e0918be080f7016c63b40658406016e021853f1801012601f818d0c8a2f82002c0f30009004e0a187b4800b2f7c10a8441042a10f40308005008e27fc117804700b2013402d8013168a0bf46b184111b122a52009d03b008e34bc58786eb1529001603080051802012415585b500f6331c026841d0a7e004c2398395002a36bc1fd8ded0046019407a80ed01ba1aac749869f02923cd452a406580ca366434e8ce520822d2203dc5b5083a36bc6f68473207603dc0328d990d3a338403d4065852a0a5c5cf4049980201242da89348093259c20e84730a7e0e54009801507f637b4024806501ea043a032c049009a37b42da897b12aa24f428180e2809337b4239903b01ee16d44bd893d0c1a252a002c005009215842398065028d03de0c4874880cb18d47554049997e204c84d8cc0800b30042398ded0a7e0fec0108049072a0014631899514262e3c0268291198a2ad4375808d164e40ec5bd40058a8603dc27c85230a4203f409a8b8f057e168c14886a50d3a1a8c6b686ed19ca1b843d182b3000a097403282f3076a07c45a24005800a0bec53241358896077c4cc40f582fa3b6c09b813b0756075407a862f0a76103a087c953129207344c840f788e63cdc76440ed81ba1e92071c0ff02ae3a7a030c061178d030e2df80c280ff339403f406180c2239203fc1a700fe03b2040c68d04a101fe2d280a080c32f7c092813100c216d40a2406192d201844ee8215080a107421e804d00463a94532807f1e8a3a4c34e86a319ca33fc3d18c0917a216ac2d2873502ce020427d84b10bae13c481484d10bd2187c2298d4307de1e7a03fc1631a7101862da8061042a01fc499841d087a3a940268953132232f449d407f80c2085420e80e30b3e0afc50983cf00fe37340eb40e3968a094c21e80e302562ab2030c5b5042a25a420e85b9181e094c6e6806113ba008c026884121dd018615183d118262b7c297863302de03da00cc3d1036a) (ReplayFast.packedGroup 6 0x1462c40ef800a262a072c00516e103560028bf881a3001461a40cf800a2db2064c005121d03160028b5c8187001452f40bd800a2a8205bc005115102d60028a38815b001453740ab800a244a050c005195d02560028afe8123001456c407d800a2c6203dc005117901ce0028ae880d3001446f405d800a2f02029c00517e501460028bd8808f00145fb403b800a2ff201cc005167d00de0028bfa805b0014484401f800a231200dc00511dd002e0028bae800f2624002c13113ba001401b811d000e0014225803700ba007c2128e9b01f610f4005802d0202331c1228ab68017112c002800b05a6000c016820c8017007c016800708960404002801b006e017421e84251d3603ec08d8039001601ec08a8f410d461b847508cc6801700b42258101188a002c00d8037000a001c02e844b003e109474d811b01f610f40168101053e030439d8cc702262ada01cc01f005a001c225810101e60014615827500f9006e0168007000a006c02e842519d6112c08080390009006e00f8047005a0014003803b0896002c08080f318da30c40f28b45005e09d414f801b1e2638ac64c8cab1b7e141c05e403980062d4201bc047089602dc016c5bd178e001c0028275008e00b466a8bea805b00dc04d80730022104401c800b000e0a7c002802d00a2017421e8e9b01f60242028c04703b2002c84c809501ca2a5201cc00b000e0a7c0028275008e030401c8cd5015500e601b809b00e60044208800b000e0a7c0608005005a011c055805d087a3a6c07d85b915720914664403780e6002c003829f000a09d4016804701e600dc6358c77087a335463e8a8b005607da01bc00b000e0a7c07980c107a500b65a2800b089600140018007053e09d4789804700760cbc055401f800e01a4005401b800e002c0028275053e00ec7158dbf003608d4130866d02d1003610c8878800f112c0808c11006e16f400380fd003e00341f48038801b007c05680fd000e16f401b80f3172a3094016831d001a1faa01cc31d1789001e00383e901fa00dc00f831d1811007e0288c00800f03f400f80f3006e001c01680391e3e1a7403f8bdc807303cc0288bda800f03f400f8051006e03cc5d08ba3063a01fc003869d1e3d007e002800b1ebe00e41f4801f00a200dc4c8831d1319007e002800b1ebe007a028c5bd178e00dc07e80ad019e2e3c604809b00221134017800b07d2011c2b08bd1034e020c0ad85a31d261a74351805100a6339439a86e101421b2c15e85a50b560edc20f40ad8b7a01cc5e3407b889604042848503197501ce0028109001500e600280ad001500de5a280370896001402381010072033c0398ca51982047421e8ab70656331a039c44b000a000c01c80cf013616e400884111c02304c002804701362fac08e807a8073112c08080cf00e600e40f38cd280e7033c002844b0006026c2dc8011082203e40398c128073112c0058101007201cc21e880480f70014225800304e204840058f5f020214bc13b819b00f6191c0e1819880e703cc22580050006002c0808072815b3d7c06a40739c8e0f7413b879500e500de01b8b4480b30bec06240378016001422581090005005e0cf8e928017303c002801708961f2400585b5006d005e023800508961f244ff800b8b86005c002844b042a0174005805900062d3c21e8425023a30fc74d824714e901660058005042a005c02c827519aa001402e80d10822041c74d8b4501f610f4048ca65048a302202cc005001609d410a801700b203f466a800500ba03cc2128e9b01f62a2c0ec80f3094e044c63e407d800a0174079843d084a33546408e9b048e2a3a02cc00b042a03cc5b1812d0009002e8798215002e0164083802f000a011c03190d7171e0a5479a86a50d3a1bb46728735168a068c21e8c0905d2069c281800b00a6028410f8221065209ac37787511f1a13d427984590911016610a80f30b6a03ba00bc0fd019e25a400b8047178e16f45f5843f182100de21f8a14802f341400b800508961f2407983e721ae0324085803700b202b403e8091200227bc0e781a70fcd01f600280ad135601f454040ad96ae024451f405980b2140c05684b1029902b600280630356317403ec1a7021d01660028b7516ae271c27d83c507922b1a01bc00508961f2400b80f307ce03240858b8f006e018c02c80ad200204bc0e78b45016a06ac08e807c816b03cc0d380da815b28fc55280c3135501661ad8b8f21ae001405a80d905f6016440f84250159042e00280370e62342c5328bd1171e435c00282fb168a042c20880ad103d03265c790d701e60f9c00b8005006e2ddc0238c9b00ba032465c8213021a215420880771a9a12745568467109d032600b8b77000a112c3e48a0b01e63fbc0e780c901b5005e00280371ba63fc460481191c2e05fc00b813f0822049462e8a81096213ec7a4412594ca08f46004119800a00dc7f88bd11a262e3c0028037065e046406c8228823300146e98c0081b30a4c233816501b1043e3f383c9039d0356079897e819f03cc5ef40179c2e0a7400b407da1ae00141ad86290526057c06a80cf08c2119c2088413152a046c599807d066e217a086cd711e15040e144828d173d03f621e821481ef05ec27240f5863e4072079c44b0202085408f800481df10fc64340ed93ba038e15c8c1081af)))) (q (q (q (ReplayFast.packedGroup 6 0x292c5a28ee917b502760948009010e28ec0c985cc811b011c04680b70232027205bc51f08ea42da04ec00915163ba45a2408d808e00240c4808d19da1d2c04e8ab50c76447a04ec8e50046013401580090aea19d4539819514d90236472802b010e023467783ca811b01fc00486c50b762ae203fc00914ad01de08d841108a10116148814f0f2100f62588dc48057045401e8be3022a01146608115006e0454663811500561ddc04d80d715c635f45a4404f833a04840c185ec808b04540158115006e045403b8ae303ca045401e8077016e013c0228023011a027408b852d00fe3d040b380e3020e3cd47e98b9881c72eec6318e8118b6312205dc16b0bd9027602680230fd62d22046c1e5022a00f403b80b7009e011402680230fd62d2412a807f1b323d0405d81670cf2307203fc16b00fd011602680230fd612c400b8c8b1612045c0468ba7008a09546ac8c5108c2059c3dc408d82d60ebc03fc69d19ca41a43d2404f886a045465281e5009a02dc01187eb00ee12fc01e811500fe023420a80e3158e0d6408b813f163a0274027818e81c7105402680230fd62d241ac825502ce2f52046c09b002e2c24040825518561d14628828b0ae101fe6438b930136394c2f28c4480ef079408a8023009a2104663403d822a00ac52580368057002455b40299e3e01fc34e4009808e10d40044017822a2d9a004c00900522d12004c02b01c6005c02a80091bca237200bc02b039200240718047002e33b46f2803d05fa318414888d0807b379404688e2802f011c0718009002e05f428f8da0802f005c01581c90012038c17e8de5117d00ae0e4804d034900260e48101005604c40048f1f0d3a01fc5f44009826232540d3804701c6109c0aa802b1b0e0bf438586a10096002448586bd085200f470d8076826300ac0e681b481c7038c5ef411f886e303208cc51f0b91038e0718bc70232015417e811e8233046408a80470136147c008841103923f446538c9b028a329208cc119023d04b621b8bfe823f0d1402341199b0e1a8c67f869d19ca069c849824281c7046408a80e2823304646c3869d19ca33a402f41199b0e1a74672824f0f36011c21b8be8802f05540158016805300a40234101822a304205bc115198d029e1f481b2813f04546604079822a321a02fc115194900a6014902a809301343df8cf68053109c08a8029082201e42108c87023e00a403c8049160a1bac21b8c7c809300a402f802b022a321c08c8c270a5a3214208807902e2027c6ee8c4f0d3e012204fc3d102de03ea014c05f00f2029c293809f0822026c0088115199e311401484211949027e05384110136004405b82b9188610843ac8c2f2222027a053c4110136004422d8115198202dc15c8c3880bf040403c841100be02dc15c809b00222f1a02fc1010842109c2968115082201e409680a7086e158463e8c4f0dd60584582906f02e21cdc318805f0fba127c0cb8c88814f01e40158c6b184e37ec08d866b0d5a14443978f650ace06e40538c4f02c205d2096c1010842109c2088079023f10dc0418c6b18ee31f41f581631e8a12c409840b583fe04fc05a4101884e045420881010d72321a080c427022a321c08a841100f2311404d80ed016f00ac3d187cf0d561a7c39083151e8101e603c8d3f11c901e60348101013601e408f80b7089101e6028809b00f20044208902b03da01a203cc1ed11e6079c2db81ed00f210d4034407983ce07b409681f103ce07b403488dd00f214b40f781630292324c47041f183da239a0f7c6f70f3507b669f804683cf079408a8d3f006d079608a8928837f0a2c7be40cf834e06fc82040b78c42000a05ac19d0e1502ce0a1870a805b02d430680ce803f00b400f807b019202cc05b41e381060c2c0e0418183022dd20efcf611689077661f8b4f025623ca0eaccbf198a1fac5bd41cd80aa1fac60441c9886e011a027c54304ba013a0e3cb37167a33d459841c187d237820dfc4ff0ef106ee552812b147d06d602a82fd17fd03ee07d81fc81d70c645854095908e3d6c04a860d01e502e621a8c9a805300a47e986a10d321a743958ce5051e0134041882b1dc640c415b82b501d60fa414784151ca615b416a8f830172099c10341b181fe069c8208e9d03dd06ae0c3819f86a62e3a074c0a90282067c07441a9977a0ba20d2c2fd1811068e69f8b44827734fc5ba40b38152050428d4081815e05ac14f8045027602cc1368080815b01cc30680ac8337435c02841999ba601a207dc0fb040106561f48ea6831f0aa47ee4181963635f465c410b8772042a040c2ef05ea0e8c040417f9cd60c443008fba829b0ae40a6417585161e420b4c1851eb1057e2db8c2482a716cc64141518a923b94149878e829b357c3f740df82ea037a0a2c65d0289051e0b9837280b7271402d41458b3e1f9209dc16b044d04de5de8d98826b194c26f4133859a2032098cd850d3a339437285ad0f4504be66f8dfa825b20b446e412596ca16dc5a540fb81f606740118f1a8243067482c80dc8237357c2c941198b6e3212047c297011d045621c810082270ee414282e0821f009c02682631cc9043618885fb0c0242a2085c35b03b2067c3f083df10110426292863881fb098c731400f85260bec007822080bf149c88f82cf070207f2002c00500bd03e6002882281e7) (ReplayFast.packedGroup 6 0x1540118b450057069c74b900b0079008e6448b7f005e00a200ecd3f0012292c51f8a4b086e10a42308009155a28c45524013813603b45e34011801200ac472804700260074024804514960044011804f00c2057c092812b00d90186027802300220074009804711ca01340388061158e01ac0d44061809e008c03040718046013c022801d0026011c576877703ba30da027c0450026011c47280710eee2c7c027870b027e039a038c07100462394600812b168901c602388e5008a292c04d8bdd0bca02e2011c011008e0114525809b004601c408380fa80e300740098ad1008e007402280710047008c00e8bc50046011408b80470a5a004452588e50056041c0408152804712fc0228117008e14b40088049003a004c472802b0b3e01fc05180810c86008c09f816706ca080463385f31a6e13f427740238a5a045c04081071496008c3858089033a1a8c2f68cff02d603aa040c3dd016a06ba03fc5751496020c03f81370d4e0704613407f822e14b45258bbf0aea020c0e086b30f4a06747ba85b3188d0046024801d17920114024804711ca008c04d807f0022104404080a301ae446c6318cbf198a072c66840818092004c59388e5009201140238023009a1ddc0ea407f808e01145258c85009301fc0238049084e40ac52588e5001206ec556407f808e0124213902b14962394004851f1b4204fc5568cb3147d01b65728a6d0eee308a024c04900d901c63bb8bc280db00745e34061808e01843bb801d11ca30fc59b812b1871018600e807e80930124023809b0de6011c024806111ca01340048c09168a410417481a70d560a0c385869f0e4204fc0368071015e095a038c15b0412147c21a8793082a29f2036cc0911ca0124030804700da421c00481ba80db23946048b450256011c02480610eee3002030c04700262394030806d01c62b740438ac701ba1c2c09f81d301ce250a036c01d00262b42030c01d00260184568406b8012287c563812b016e2baa030c01315ba0a8c02388e50046018481581c320f2104415981c480c3004c4728ac7025615840c0404980262b54472802300120124045869d19ca1e940ce8a5b008e1ddc47280bb00c1012600e804711ca008c015859f0012026c02480890e161a7467287a300d61d1452d80470eee2394015859f01360bac040806080d72f745df8a5b034e028c59d40498092007402380850eee01ac0518bbe80d72394030cbdd17b604ac59d404985d6011c0048a5b0eee01240b38bda8093011c3bb801d11ca00ac2cf809b18c23074626808102562d4a00ec013008e23940158dfb0d561a7c00e804900c201c40368a4b0eee36647408bdb02562d1408b806b015e05dc5c2406d809201b4042c00914b501b601588e5008e0124030812f00d901c60048071144617d40978a1a80e3292c5824061809a008c33a800914ce292c5f0404980562394023804500c237ec355869f1b32026c02480711d0210d45c3407184be095406f406180262b7a024cdfb0d561a7c6cc8023082a0182022c00914c90076472802b1bf61aac34f8013008e002400e8c61008a298c56e87771d022ffc5c6825503bd0116023808514962f7200ec28b037e1e447cb8167003a28ac5518a3d20762a2200eca4b16061ddc63a401391ca008c0158013008a318400e8dfb19ce21c200ec013008a31840a78071008e2394015800914e6292c6128f410d3a339400e404580562394023801300e202347d786ab0d3e008c1e38009013a01140588ced00d60122058c8e51f5e1aac34f80230012011c0098071011a0f1c04e804510e204a4043809b01621fc453d8791121a050c12540b18012355a022cc1d008a02c45228a4b172902c66768bbe813b008c04788711785023e6268a4b14fd02367d786ab0d3e008c1e38f41027e053c5e7800901ce2962038c0130252011c472802b010e02747d784bd0d561acc34f8721011a0fa46cc8f4103660a0c0a78c630b32150c4078411205601c2046c8e5013a3ebc355869f00460f1c0d68047011a292c00981290136046404780d7016202cc5a940b1949609245f0408f816231340478c788233239404e8023078e011c0468a4b0056026c08c8bdb14962d8c7d786af0eda1aac34f820b02861e4414180c117c9046652580fb81ae31da04ec047011a292c04e8c7d008e038e04d86f2813b2394009809d0d3a33947618b42813b07ac630408d802623940048085035a2a040a7870a810b0024556401391ca0024009869d19ca3ebc531808511ca004c34e8ce51d863ebc02380a316850216472802b00261a746728faf003b37ec5e24013808e239400e80850a3e004c1e88189047603ea009c08d00260024519401380262392046c047010a147c00e88e5004600ac2cf8a4b08ea08440db80a3026a18ec801809b0252073c472804d005602345b08b6903422d9432585750f863a9a046c8e5009a00ac1f48b7b14a22dda042c01d11ca008c4408047010a023477480a316810236023808514962394011888118ed021647280231102021200ec8e500462204004808d003a2982042c00914c1007601588e50046220404681190d561c8404e8047003a292c63b401d822e23946cc80e3050643540bb8461003a02141fb41199bf63ebc61b40e391ca108c6cc409d811a239401188810252011c04d81cf013a)) (q (ReplayFast.packedGroup 6 0x3042cd859903b618dc26e8341067e158c25585dd03ea3f0a00ccb45003a0024607809b0056083c013859f0032048c166827d178e083c0a688e4804f00640048c0f0006007408a851f0bce342c4748bd5017e29a421b8ae30c1a303200cc009003a374c5a240098006005400c813b0012005448b40198012005448b81d9022a303c00e8003002a026c7af821b0e9a0b3410c83e31012015c5e14009822a00fc022802b004e005402a800908221634552400980aa013c01f804500520024607801d000600540188019086a016200cc02b004e303c00e80031d0a04fc00c4059802a308c0118c2c80ab013c00e8003002a01d45e1403189d229c454382a51fa210d43028aab00622a4a027c03f008a410435886fd0052303c00e80030056005415c810f0cd6015407f804f03162982027c08f082a10d46294045800600540964009807e000c01580150012011408780ff149610dc5514045800600746078e43002a10dc61b4009807e0134015820f002a000c00e8c0f1c86018c06390410d5a1a6403380ff001100fe00a809f002a018c01f8b750b3e303c030801c807f00540318003005619ac5a0852d086a17243038c76807b063407340318c9610544254005802a00044b24003802200ac00a80d500a6001400187d301e5000e08a8037007a01740028d0b1ba600fc01e80030b7600ea001c5230c62041477d906f08c200c43558002806301bc061809100620162001cdfb00060322002c039007e00f408a820f03b2179c07980451a16043400280d1017a263c1dc82fb00c9001604d81d90bce045416680f9131e0f8c0028808808b00f42f3804501e500fe01f819101e605ec01e804581360454166803701f201740858090807f061c5a2403d824600e41528f2701863d7c01e8e8502f601a47618090807b1aac03785e71ebe016c07980690ff2024201ac01500a500ae5c784e7003900a600a8cc0804700cc20a858c803301342c680ff082214c474f4015803a00a46828b8f008e040400c8023084e10dc7e8802b008e10dc00a4023808e10dc0118015803200546624023804600640238101086e00ae2d98cc880470064023804f1fa2086c21b84110046247c7688c7c8047011c00e8029086e01d45564019802a011c00e802900ea040402784b109fe006409c90410d66008c55a8575036600fc29587c08047040402784b10032033c3258139002a011c00e802900ea109c0118fd11579006602784ff008e007401480750202076425f8019084e15746838fd10a2a0a0c01585750b660ffc633402b805612fc00a8029008e007400c84271fa2013c0ec80750aba14543218d0502fe069c0808c6305f6239c60b864b0c4a044444183b310ed00ae00c8023002a011c00e802900ea2ad2011c029008e00742138fd100ea04042d98a6a8033013c0d384b1002a011c00e802900ea040404180190056296c023801d00521e0400a80750202020c533802314b100ae25888b1114e15d42a483e9006a1c14372876b0e3e00f41fa8b831169006602784ff0962011c0ac80191fa2086c2088f4912010066022804f02b213fc2588015005624bc00c8906805700540148101003a020c3c08c67191200ac6074045809e05640d384b1002a040401e876b0ebe424c2858be0802b007401482a5002a166a01fc4b1008e007401480750202013c09c80cf03c6192c5484015808e00740148115009e076425f809b1d9a005474282a5086e3d7c68281db06fa36ac0788045067a0c8401f4045886e03d401fc64f027900a6023843700523022017c03f02e6051c04c4029809e069c27f84e902020454023801d01362f1c15c8ee101961abc3b6803d005e00a429581328053319c48882cd03b21f840e7831707ca00a409380e1101100be0278bc70202069c15c84e9022a076400e8047013610b46d48fd1008a0b340bc802e804715d4314802280ab098c089404f809e23945a2804f00aa01ac6078bc7003a344c532801d008e01b46828b8f01b2172c5ef406d803a05a45e8406b803a045425f806181362f1c3e98d0f1c860a942cc859b0bee42043208f1303ae2dca02ac01d009e0b4c02a8c0f1a1e2e3c1318115013609f416680130fdd015600e8047168a10d468981c9022a16dc02a8d0d012e06140b6810300c218a4035880304661fec17d8b8e80c300746898b9f00e201b202ac01d008e10d468981c9022a0154030806d00f6315c0388cf5070901ee2a28bef19ea2f8a038cc57150628d457e406d803a327c6308cf50a8a2f8a030c055003a011c21a8d13039204540368cc7022a0182035c115156201ac517406d8c52098c6898df902da010c0368a9719ea2a3a036c16505f61f7c3e8822b0fad01ae08a860d156d015600e8d130392045402a8c0d171e01046fc806194d218345714055803a0a9c5c9404f8346011a025c3e907d62d6a024c11516f9011606585bb18cd00ae25883e90aea00aa011c3e90dce008a017c1cf0fc1000e15c8dfb1dc239ec03d800301b900ae2198978805305e43ea40238526444a00ec00112d10046003800180020724008400994962982000c0471af6000408a8009156e008c000801d1a7e10b408a8d4d0096321c5be802f0fd6047a011c09f0003300400e84371812011410d8d3f0012008c0248029000200aa024ca3f023a2daa022c21b1a7e) (ReplayFast.packedGroup 5 0x32007c003001a16dc00f800b0a3e00740078da9188e1414006864b034e008400f84e9022a026c00980f70ca615bc439831707ca049c44381e110d5004e00e800b001e36a4001802d14ca00342ba83e91c6622e4011843515cd003e0068021003e002c00e819107c6147c01a400d805a008400f800b003a13a404d8013034e003c623851f0a0a00dc7fa8da91fde0dec0c8800c806f04540058a6511ea008c21a8c30801f004c0108003006e0f8c10c85c1001d00de009801f003a299408a81911b5223a40d88c1880270084024400f834e008400f801d14ca13a408a809b18ce055c009800f1b5224c201ac4e90006045410c8009188e307432586230a0a221c3298884805b007c005801d005a00c659a8078805b002c00e801f0042147c59a8c89028a2cea015cf5b017d00a65638e5916b5008600f801d1a3600ac03c801d003e08145c78029003e00740058d9b0042061c293800308a210446b38cfa8057007c00e800b0c7a0a0c0c38527000615d4015802d08a23ff4208861d019900b600e81ab003d00ae00e801f1a362f7a014c01f003a374c0018115046e24aa00fc0151801003e0d380ff16de4102005c01500a600a401c8115006e299400e800b0006007c1f485751c663fbc048400b801601a408a8037001e00a401c401b9f8e03dc230861d02a1003e001857514ca007c1f4801d01fe410471986ab0d5e01bc37486e1001e03cc41a803b0b66000a007c1a714ca007c01983f1003a000c0ab81e909f202440bd8fc71c2e11840cd800f171d002e00e8a65000604540058edd01260644079801b015a18342db807c8037000c08a801a8017000c08a800b003702ac2db801a80170074020802914ca007c0198115009a00ac06880e5001603fc07e90408057002402e401f803e000c2c084ba803f00a400e84e9005601440218de50a7e27b400f402b94ca009400e802909d200ac2c68411205e0142015c0c500861cc407989ed005a2b1a014c01d14ca009c01a81990052017468d8094805300740138035033201340148003022a0fa401580d114a201ca015c01d006a00a45328f5b01e6024400183e9022a06b40a58e290aea00da014c01d0006160425d8015108e014a013c2170005006625e815c802705ec0e787e2801316dc001c0090006147c08a801903b200246078003003a00ac107809b0052009c015820f000600746078009022a00c42f3801903b20f8c0094031966a18c421b8fd10b2a3cc4840849f0149004e00e8009181e179c00c80030062086400940318c623f4424d8f308027026c08a82cd10120454009402997e2000a013c51f1a16179c59a82a51d0a))) (q (q (ReplayFast.packedGroup 4 0x16dc005843514ca007400f80131fde000c08a805f1252008c67a8b8f040a2df2009c00b003a29942748003022a026c00980211a7e36a421a81cf01ba04fc01284bd1f621b5400b83e9005a38a4380811501d22df200bc01d001600846d4813f14ca004c00f8b351a7e026c27481cf01ba00940548435022a005c60f87452011005e7d886d30d5e12f408a8029002e03a46364029849e0ae40144025822a2ca408a809b059a2bbc15c87e0804300840128003022a16dc59440258042004c57740218026008408a88f3001224a2010ca65004a02a40d6801d0016007c009800d0f4a183c30686ad027e050434c802b004100b60538002805704fc59a8525000610d41a9802b00ee1b140e387f28057000c2db8c1c804304540248205188a013408a8c65037a369c7a640138016007c0068525003a114420884351eb634145328003022a160459a801300422b1c02580d316c600cc1fa871f19c22b147d8857502962d62010c18703a2128477b4013803a002c00f8b35001a149410d8451082229940098b051d322402009c01d0016007c0018d05001a149410d84510822299401990d70b1a0fd438f8ce11581003600f800b003a13a400185810136008401683f1001a341400781cf01ba036a007c51f00550036006800f00422d3a006c0030b6e) (ReplayFast.packedGroup 3 0x44c68011001e002c000877712910046008800f8016011c01e800b008e01d45258d13001a01342748003022a005404d8c3d184615d41f48ea7005e2baa006c00d002a014c0058d0b001d0036007800b007a003c0058075001a005461c400f802a00044c6800b0022292c001811500021ddc6bd888b112222241f48575086a2234753400d801a0454000800912d5003608a801500123304004800b022a06346d488e880170074005801f166a0034009800f184e0024006800b003e00c400e400d8016007c009801d001e045400b8c450006007400f801300160034292800f0212005c60e8575003605ec0cf40178006)) (q (ReplayFast.packedGroup 2 0x540008009180900060058001007a00040058115002a002468580a08003001c013800d000e000c007800b022a00040028777132e00644a4400f8016004c004c009000f000400780070016003c008800114962582009c115000203bc52589808023003c08a8001132e000c1f4800d009a15d4753800f002a) (ReplayFast.packedGroup 0 0x47087627740e48c09022a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok25794 : (runProg 6 (evenMask 217) (s25794,get4 s25794 0) p25794).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.H4 := by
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
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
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
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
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
  have Z247 := (m.sepC 5 (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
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
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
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
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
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
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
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
  have Z738 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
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
  have Z766 := (m.upC 14 1 [12, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z800 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z802 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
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
  have Z878 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z884 := (m.upC 17 0 [16, 19, 21] (by decide))
  have Z887 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z890 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z909 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z911 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z914 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z918 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z935 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z938 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z951 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z973 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z977 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1006 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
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
  have Z1148 := (m.sepC 22 (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1156 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1168 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1318 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1331 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.pinC 26 0 (by decide))
  have Z1361 := (m.pinC 26 1 (by decide))
  have Z1363 := (m.upC 26 0 [27, 30] (by decide))
  have Z1377 := (m.lowC 26 0 [27, 24, 30, 18, 10, 58] (by decide))
  have Z1379 := (m.upC 26 1 [27, 30] (by decide))
  have Z1380 := (m.upC 26 1 [27, 18] (by decide))
  have Z1381 := (m.upC 26 1 [27, 10] (by decide))
  have Z1387 := (m.upC 26 1 [30, 18] (by decide))
  have Z1388 := (m.upC 26 1 [30, 10] (by decide))
  have Z1390 := (m.upC 26 1 [18, 10] (by decide))
  have Z1393 := (m.lowC 26 1 [27, 24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1457 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1477 := (m.upC 28 1 [29, 30, 60] (by decide))
  have Z1489 := (m.upC 28 1 [30, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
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
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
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
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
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
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1894 := (m.upC 36 1 [38, 32] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1897 := (m.upC 36 1 [38, 4] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2159 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2350 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2403 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2407 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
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
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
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
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2506 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2558 := (m.upC 49 0 [53, 57, 33] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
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
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2708 := (m.upC 52 0 [53, 60, 36] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2714 := (m.upC 52 0 [54, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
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
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2861 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2867 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2868 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2873 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2874 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2879 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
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
  have Z3052 := (m.sepC 59 (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3177 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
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
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3281 := (m.upC 63 0 [59, 55, 47] (by decide))
  have Z3282 := (m.upC 63 0 [59, 55, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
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
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3483 := (m.bitC 16 3 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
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
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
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
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z4023 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 49] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 50] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 25, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 50] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 28, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 28, 50] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 50] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 50] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 41, 49] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 42, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 47, 49] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 49, 59] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 49, 61] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 50, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 50, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 47, 49] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z6433 := (m.poolC false [20, 51] [24] 0 0 (by decide))
  have Z6434 := (m.poolC false [20, 51] [24] 1 0 (by decide))
  have Z6435 := (m.poolC false [20, 51] [58] 0 0 (by decide))
  have Z6436 := (m.poolC false [20, 51] [58] 0 1 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 12] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 20] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 46] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 45] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 20, 46] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 20, 63] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 45, 46] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 45, 54] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 45, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 46, 53] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 46, 63] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 20, 45] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 45, 54] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 46, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [6, 9, 20] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 53] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 12, 20] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 12, 29] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 12, 46] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 12, 53] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 46] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 20, 23] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 20, 33] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 20, 39] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 20, 45] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 20, 46] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 20, 51] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 20, 53] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 20, 54] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 45, 51] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 46, 51] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 46, 53] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 46, 54] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 20, 45] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [9, 20, 46] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 20, 54] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 20, 63] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 29, 54] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 45, 54] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 46, 53] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 46, 54] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 46, 63] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 53, 54] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 54, 63] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [12, 17, 46] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 51] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [12, 20, 29] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 20, 33] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 20, 45] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [12, 20, 46] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 20, 51] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [12, 20, 53] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 51] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 53] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 23, 54] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 29, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 29, 34] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 29, 51] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [12, 29, 54] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 33, 45] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 33, 46] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 33, 53] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 33, 54] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 33, 63] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 34, 63] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 39, 54] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 45, 51] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 45, 54] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 46, 51] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 46, 53] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 46, 54] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 46, 63] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 51, 53] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 51, 54] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [12, 53, 54] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 53, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 20, 29] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 20, 33] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 20, 34] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 20, 39] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 20, 45] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 20, 46] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 20, 53] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 20, 54] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 29, 54] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 46, 54] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 20, 45] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 20, 46] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 46, 51] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 46, 54] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [20, 23, 45] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [20, 23, 46] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [20, 29, 34] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [20, 29, 45] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [20, 29, 54] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [20, 33, 45] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [20, 33, 46] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [20, 33, 54] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [20, 33, 63] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 34, 45] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 34, 46] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [20, 34, 63] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [20, 39, 45] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [20, 39, 46] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [20, 39, 54] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [20, 39, 63] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [20, 45, 46] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [20, 45, 51] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [20, 45, 53] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [20, 45, 54] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [20, 45, 63] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [20, 46, 51] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [20, 46, 53] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [20, 46, 54] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [20, 51, 54] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [20, 51, 63] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [20, 53, 54] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [20, 53, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [20, 54, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 45, 54] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 46, 53] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 54] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [29, 45, 54] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [29, 46, 51] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 51, 54] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 45, 54] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 46, 53] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 46, 54] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 46, 63] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 45, 54] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 46, 53] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 54, 63] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 45, 54] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [45, 46, 51] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [45, 46, 54] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [45, 51, 54] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [46, 51, 53] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [46, 51, 63] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [46, 53, 54] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [46, 54, 63] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  intro h8 h21 h38 h52 h56 h72 h85 h103 h108 h116
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u21 := negOk (f:=f) (i:=21) (fun eq => h21 ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u27 := Z1360
  have u91 := Z1361
  have u37 := Z1871
  have u101 := Z1872
  have u102 := (R u103 (R u101 Z1889 101) 103)
  have u97 := (R u103 (R u101 Z1894 101) 103)
  have u109 := (R u103 (R u101 Z1895 101) 103)
  have u117 := (R u103 (R u101 Z1896 101) 103)
  have u69 := (R u103 (R u101 Z1897 101) 103)
  have u39 := (R u103 Z1958 103)
  have u44 := (R u108 Z2223 108)
  have u120 := (R u56 Z2859 56)
  have u57 := Z2912
  have u121 := Z2913
  have u25 := (R (R (R (R Z6433 u21 21) u52 52) u85 85) u116 116)
  have u89 := (R (R (R (R Z6434 u21 21) u52 52) u85 85) u116 116)
  have u59 := (R (R (R (R Z6435 u21 21) u52 52) u85 85) u116 116)
  have u123 := (R (R (R (R Z6436 u21 21) u52 52) u85 85) u116 116)
  have good : Claims4 f s25794 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R (R Z4803 u8 8) u72 72),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R Z829 u72 72),Z7143,(R Z829 u72 72),(R Z829 u72 72)⟩,⟨(R Z1762 u97 97),(R (R (R (R Z7619 u21 21) u52 52) u85 85) u116 116),(R Z1762 u97 97),(R Z1762 u97 97)⟩,(R u121 Z2982 121)⟩,⟨⟨(R u37 (R u1 Z201 1) 37),Z5592,(R u37 (R u1 Z201 1) 37),(R u37 (R u1 Z201 1) 37)⟩,⟨(R Z1041 u116 116),(R (R Z7244 u52 52) u116 116),(R Z1041 u116 116),(R Z1041 u116 116)⟩,⟨Z2168,Z7761,Z2168,Z2168⟩,(R Z3315 u120 120)⟩,⟨⟨Z579,(R (R Z6844 u52 52) u116 116),Z579,Z579⟩,⟨Z1344,Z7356,Z1344,Z1344⟩,Z2443,Z3572⟩,⟨⟨Z709,Z6999,Z709,Z709⟩,⟨Z1545,(R (R Z7489 u21 21) u85 85),Z1545,Z1545⟩,Z2753,Z3786⟩⟩,⟨⟨⟨Z35,(R (R Z4833 u8 8) u72 72),Z35,Z35⟩,⟨Z908,Z7177,Z908,Z908⟩,⟨(R u108 Z1849 108),Z7644,(R u108 Z1849 108),(R u108 Z1849 108)⟩,Z3172⟩,⟨⟨(R (R Z324 u8 8) u39 39),Z6745,(R (R Z324 u8 8) u39 39),(R (R Z324 u8 8) u39 39)⟩,⟨Z1135,Z7270,Z1135,Z1135⟩,⟨(R u108 Z2264 108),Z7790,(R u108 Z2264 108),(R u108 Z2264 108)⟩,Z3375⟩,⟨⟨(R u108 Z609 108),Z6875,(R u108 Z609 108),(R u108 Z609 108)⟩,⟨(R u91 Z1390 91),Z7389,(R u91 Z1390 91),(R u91 Z1390 91)⟩,(R u108 Z2473 108),Z3633⟩,⟨⟨Z728,Z7042,Z728,Z728⟩,⟨(R u91 Z1580 91),Z7525,(R u91 Z1580 91),(R u91 Z1580 91)⟩,(R u56 Z2807 56),Z3839⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z4858 u8 8) u72 72),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z936,Z7199,Z936,Z936⟩,⟨(R u103 (R u101 Z1997 101) 103),Z7679,(R u103 (R u101 Z1997 101) 103),(R u103 (R u101 Z1997 101) 103)⟩,Z3207⟩,⟨⟨Z481,(R (R Z6775 u52 52) u116 116),Z481,Z481⟩,⟨Z1180,Z7296,Z1180,Z1180⟩,⟨Z2330,(R (R Z7838 u52 52) u116 116),Z2330,Z2330⟩,Z3418⟩,⟨⟨Z672,(R (R Z6919 u21 21) u85 85),Z672,Z672⟩,⟨(R u91 Z1427 91),(R (R Z7417 u21 21) u85 85),(R u91 Z1427 91),(R u91 Z1427 91)⟩,(R (R Z2537 u97 97) u117 117),Z3690⟩,⟨⟨Z759,Z7071,Z759,Z759⟩,⟨Z1628,(R (R Z7570 u21 21) u85 85),Z1628,Z1628⟩,(R u56 Z2874 56),(R (R Z4023 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R Z4896 u8 8) u72 72),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z995,(R (R Z7221 u21 21) u85 85),Z995,Z995⟩,⟨Z2117,(R (R Z7723 u52 52) u116 116),Z2117,Z2117⟩,(R u56 Z3266 56)⟩,⟨⟨(R u27 Z515 27),(R (R Z6812 u21 21) u85 85),(R u27 Z515 27),(R u27 Z515 27)⟩,⟨(R Z1222 u8 8),(R (R Z7329 u21 21) u85 85),(R Z1222 u8 8),(R Z1222 u8 8)⟩,(R (R Z2377 u102 102) u109 109),Z3472⟩,⟨⟨Z688,(R (R Z6961 u21 21) u85 85),Z688,Z688⟩,⟨Z1504,Z7448,Z1504,Z1504⟩,(R Z2590 u116 116),Z3745⟩,⟨⟨Z789,(R (R Z7105 u21 21) u85 85),Z789,Z789⟩,⟨Z1655,(R (R Z7594 u21 21) u85 85),Z1655,Z1655⟩,Z2946,(R (R Z4770 u8 8) u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R (R Z4815 u8 8) u72 72),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u65 Z859 65),(R (R Z7159 u52 52) u116 116),(R u65 Z859 65),(R u65 Z859 65)⟩,⟨(R Z1788 u39 39),(R (R (R (R Z7623 u21 21) u52 52) u85 85) u116 116),(R Z1788 u39 39),(R Z1788 u39 39)⟩,(R u108 Z3090 108)⟩,⟨⟨(R (R Z269 u8 8) u38 38),Z6715,(R (R Z269 u8 8) u38 38),(R (R Z269 u8 8) u38 38)⟩,⟨Z1108,Z7252,Z1108,Z1108⟩,⟨(R (R Z2194 u44 44) u59 59),(R (R Z7765 u52 52) u116 116),(R (R Z2194 u44 44) u59 59),(R (R Z2194 u44 44) u59 59)⟩,Z3321⟩,⟨⟨Z593,Z6848,Z593,Z593⟩,⟨(R Z1354 u89 89),Z7360,(R Z1354 u89 89),(R Z1354 u89 89)⟩,Z2450,Z3579⟩,⟨⟨Z713,(R (R Z7012 u52 52) u116 116),Z713,Z713⟩,⟨Z1550,(R (R Z7493 u21 21) u85 85),Z1550,Z1550⟩,Z2760,Z3792⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z4838 u8 8) u72 72),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z918,Z7182,Z918,Z918⟩,⟨Z1857,Z7649,Z1857,Z1857⟩,Z3178⟩,⟨⟨(R u1 Z411 1),Z6756,(R u1 Z411 1),(R u1 Z411 1)⟩,⟨Z1139,Z7281,Z1139,Z1139⟩,⟨(R u108 Z2271 108),Z7794,(R u108 Z2271 108),(R u108 Z2271 108)⟩,Z3382⟩,⟨⟨Z618,(R (R Z6879 u52 52) u116 116),Z618,Z618⟩,⟨(R u27 Z1396 27),(R (R Z7393 u52 52) u116 116),(R u27 Z1396 27),(R u27 Z1396 27)⟩,Z2477,Z3641⟩,⟨⟨Z735,Z7048,Z735,Z735⟩,⟨(R u91 Z1590 91),(R (R Z7535 u52 52) u116 116),(R u91 Z1590 91),(R u91 Z1590 91)⟩,(R u56 Z2813 56),Z3859⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z4866 u8 8) u72 72),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u27 Z951 27),Z7205,(R u27 Z951 27),(R u27 Z951 27)⟩,⟨(R u103 Z2009 103),Z7685,(R u103 Z2009 103),(R u103 Z2009 103)⟩,Z3211⟩,⟨⟨Z491,(R (R Z6793 u21 21) u85 85),Z491,Z491⟩,⟨Z1184,Z7308,Z1184,Z1184⟩,⟨Z2342,(R (R Z7845 u52 52) u116 116),Z2342,Z2342⟩,Z3434⟩,⟨⟨Z676,(R (R Z6928 u52 52) u116 116),Z676,Z676⟩,⟨(R (R Z1472 u21 21) u25 25),(R (R Z7421 u21 21) u85 85),(R (R Z1472 u21 21) u25 25),(R (R Z1472 u21 21) u25 25)⟩,Z2560,Z3697⟩,⟨⟨Z765,Z7085,Z765,Z765⟩,⟨Z1640,(R (R Z7575 u21 21) u85 85),Z1640,Z1640⟩,(R u56 (R Z2882 u52 52) 56),(R (R Z4741 u8 8) u72 72)⟩⟩,⟨⟨⟨(R Z163 u8 8),(R (R Z4903 u8 8) u72 72),(R Z163 u8 8),(R Z163 u8 8)⟩,⟨(R Z1011 u52 52),(R (R Z7225 u21 21) u85 85),(R Z1011 u52 52),(R Z1011 u52 52)⟩,⟨(R Z2140 u44 44),Z7733,(R Z2140 u44 44),(R Z2140 u44 44)⟩,(R u56 Z3281 56)⟩,⟨⟨(R u27 Z528 27),(R (R Z6816 u21 21) u85 85),(R u27 Z528 27),(R u27 Z528 27)⟩,⟨Z1238,Z7335,Z1238,Z1238⟩,Z2382,Z3489⟩,⟨⟨Z694,(R (R (R (R Z6967 u21 21) u52 52) u85 85) u116 116),Z694,Z694⟩,⟨Z1513,Z7452,Z1513,Z1513⟩,(R (R Z2616 u52 52) u59 59),Z3750⟩,⟨⟨(R Z799 u8 8),Z7115,(R Z799 u8 8),(R Z799 u8 8)⟩,⟨(R u37 (R u1 Z1666 1) 37),(R (R Z7600 u21 21) u85 85),(R u37 (R u1 Z1666 1) 37),(R u37 (R u1 Z1666 1) 37)⟩,(R u57 Z2952 57),(R (R Z4781 u8 8) u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R Z4823 u8 8) u72 72),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z884,Z7166,Z884,Z884⟩,⟨Z1818,(R (R (R (R Z7628 u21 21) u52 52) u85 85) u116 116),Z1818,Z1818⟩,(R u57 Z3118 57)⟩,⟨⟨(R (R Z294 u69 69) u72 72),Z6729,(R (R Z294 u69 69) u72 72),(R (R Z294 u69 69) u72 72)⟩,⟨Z1112,Z7256,Z1112,Z1112⟩,⟨(R u108 Z2203 108),(R (R Z7772 u52 52) u116 116),(R u108 Z2203 108),(R u108 Z2203 108)⟩,Z3339⟩,⟨⟨(R u108 Z600 108),(R (R Z6859 u52 52) u116 116),(R u108 Z600 108),(R u108 Z600 108)⟩,⟨(R Z1358 u89 89),Z7368,(R Z1358 u89 89),(R Z1358 u89 89)⟩,(R Z2460 u44 44),Z3603⟩,⟨⟨Z717,(R (R Z7027 u52 52) u116 116),Z717,Z717⟩,⟨(R u27 Z1558 27),(R (R Z7498 u21 21) u85 85),(R u27 Z1558 27),(R u27 Z1558 27)⟩,(R Z2778 u38 38),Z3816⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R Z4847 u8 8) u72 72),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z926,Z7188,Z926,Z926⟩,⟨(R u37 Z1885 37),Z7658,(R u37 Z1885 37),(R u37 Z1885 37)⟩,Z3198⟩,⟨⟨(R u65 Z441 65),Z6761,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R Z1143 u85 85),Z7285,(R Z1143 u85 85),(R Z1143 u85 85)⟩,⟨(R u37 Z2278 37),(R (R Z7808 u52 52) u116 116),(R u37 Z2278 37),(R u37 Z2278 37)⟩,Z3388⟩,⟨⟨Z642,Z6883,Z642,Z642⟩,⟨(R u27 Z1402 27),(R (R Z7398 u21 21) u85 85),(R u27 Z1402 27),(R u27 Z1402 27)⟩,Z2481,Z3651⟩,⟨⟨Z747,Z7056,Z747,Z747⟩,⟨(R u91 Z1597 91),(R (R Z7553 u52 52) u116 116),(R u91 Z1597 91),(R u91 Z1597 91)⟩,(R (R Z2854 u117 117) u120 120),Z3864⟩⟩,⟨⟨⟨(R u1 Z99 1),(R (R Z4874 u8 8) u72 72),(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R u91 Z973 91),(R (R Z7211 u52 52) u116 116),(R u91 Z973 91),(R u91 Z973 91)⟩,⟨(R (R (R Z2063 u72 72) u102 102) u120 120),Z7695,(R (R (R Z2063 u72 72) u102 102) u120 120),(R (R (R Z2063 u72 72) u102 102) u120 120)⟩,Z3245⟩,⟨⟨Z501,Z6801,Z501,Z501⟩,⟨(R Z1200 u85 85),(R (R Z7320 u21 21) u85 85),(R Z1200 u85 85),(R Z1200 u85 85)⟩,⟨(R Z2351 u38 38),(R (R Z7850 u52 52) u116 116),(R Z2351 u38 38),(R Z2351 u38 38)⟩,Z3443⟩,⟨⟨Z680,Z6940,Z680,Z680⟩,⟨Z1489,Z7432,Z1489,Z1489⟩,Z2574,Z3716⟩,⟨⟨Z773,(R (R Z7095 u21 21) u85 85),Z773,Z773⟩,⟨Z1646,(R (R (R (R Z7584 u21 21) u52 52) u85 85) u116 116),Z1646,Z1646⟩,(R u57 Z2926 57),(R (R Z4752 u8 8) u72 72)⟩⟩,⟨⟨⟨Z183,Z5120,Z183,Z183⟩,⟨Z1021,Z7232,Z1021,Z1021⟩,⟨Z2150,(R (R Z7744 u52 52) u116 116),Z2150,Z2150⟩,Z3293⟩,⟨⟨(R u91 Z554 91),Z6823,(R u91 Z554 91),(R u91 Z554 91)⟩,⟨(R (R Z1251 u72 72) u120 120),Z7340,(R (R Z1251 u72 72) u120 120),(R (R Z1251 u72 72) u120 120)⟩,(R Z2403 u39 39),Z3509⟩,⟨⟨Z701,Z6977,Z701,Z701⟩,⟨Z1530,Z7466,Z1530,Z1530⟩,(R (R Z2645 u116 116) u123 123),Z3757⟩,⟨⟨(R Z803 u8 8),Z7126,(R Z803 u8 8),(R Z803 u8 8)⟩,⟨Z1712,(R (R Z7604 u21 21) u85 85),Z1712,Z1712⟩,(R u121 Z2974 121),(R (R Z4787 u8 8) u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z4827 u8 8) u72 72),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z898,Z7173,Z898,Z898⟩,⟨Z1831,(R (R Z7632 u21 21) u85 85),Z1831,Z1831⟩,(R u121 Z3144 121)⟩,⟨⟨(R (R Z298 u69 69) u102 102),Z6737,(R (R Z298 u69 69) u102 102),(R (R Z298 u69 69) u102 102)⟩,⟨(R Z1117 u21 21),Z7264,(R Z1117 u21 21),(R Z1117 u21 21)⟩,⟨(R u108 Z2258 108),Z7785,(R u108 Z2258 108),(R u108 Z2258 108)⟩,Z3353⟩,⟨⟨Z605,Z6871,Z605,Z605⟩,⟨(R u91 Z1380 91),Z7375,(R u91 Z1380 91),(R u91 Z1380 91)⟩,(R u108 Z2467 108),Z3615⟩,⟨⟨Z722,(R (R Z7033 u52 52) u116 116),Z722,Z722⟩,⟨(R u27 Z1566 27),Z7510,(R u27 Z1566 27),(R u27 Z1566 27)⟩,(R (R (R Z2802 u102 102) u117 117) u120 120),Z3829⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z4852 u8 8) u72 72),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z932,Z7194,Z932,Z932⟩,⟨(R u103 (R u101 Z1987 101) 103),(R (R Z7674 u52 52) u116 116),(R u103 (R u101 Z1987 101) 103),(R u103 (R u101 Z1987 101) 103)⟩,Z3203⟩,⟨⟨Z463,Z6767,Z463,Z463⟩,⟨Z1158,(R (R Z7289 u52 52) u116 116),Z1158,Z1158⟩,⟨(R u37 Z2287 37),(R (R Z7833 u52 52) u116 116),(R u37 Z2287 37),(R u37 Z2287 37)⟩,Z3412⟩,⟨⟨(R (R Z668 u69 69) u109 109),Z6909,(R (R Z668 u69 69) u109 109),(R (R Z668 u69 69) u109 109)⟩,⟨(R u91 Z1423 91),(R (R Z7412 u21 21) u85 85),(R u91 Z1423 91),(R u91 Z1423 91)⟩,(R u57 Z2506 57),Z3666⟩,⟨⟨Z754,Z7063,Z754,Z754⟩,⟨Z1620,(R (R Z7563 u52 52) u116 116),Z1620,Z1620⟩,(R u56 Z2867 56),Z3880⟩⟩,⟨⟨⟨(R u65 Z116 65),(R (R Z4887 u8 8) u72 72),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u91 Z982 91),(R (R Z7216 u21 21) u85 85),(R u91 Z982 91),(R u91 Z982 91)⟩,⟨(R u57 Z2076 57),(R (R Z7708 u52 52) u116 116),(R u57 Z2076 57),(R u57 Z2076 57)⟩,(R Z3262 u123 123)⟩,⟨⟨Z508,(R (R Z6806 u21 21) u85 85),Z508,Z508⟩,⟨(R u56 Z1208 56),(R (R Z7324 u21 21) u85 85),(R u56 Z1208 56),(R u56 Z1208 56)⟩,Z2367,Z3463⟩,⟨⟨Z684,Z6949,Z684,Z684⟩,⟨(R (R Z1498 u85 85) u89 89),Z7442,(R (R Z1498 u85 85) u89 89),(R (R Z1498 u85 85) u89 89)⟩,Z2586,Z3722⟩,⟨⟨Z777,(R (R Z7101 u21 21) u85 85),Z777,Z777⟩,⟨Z1650,(R (R Z7589 u21 21) u85 85),Z1650,Z1650⟩,(R u121 Z2939 121),(R (R Z4758 u8 8) u72 72)⟩⟩,⟨⟨⟨(R Z190 u72 72),Z5261,(R Z190 u72 72),(R Z190 u72 72)⟩,⟨Z1032,Z7236,Z1032,Z1032⟩,⟨(R u108 Z2158 108),Z7756,(R u108 Z2158 108),(R u108 Z2158 108)⟩,Z3306⟩,⟨⟨Z560,Z6833,Z560,Z560⟩,⟨Z1318,Z7347,Z1318,Z1318⟩,Z2435,Z3539⟩,⟨⟨Z705,(R (R Z6988 u52 52) u116 116),Z705,Z705⟩,⟨Z1539,Z7481,Z1539,Z1539⟩,(R u37 Z2708 37),Z3776⟩,⟨⟨(R Z825 u72 72),Z7134,(R Z825 u72 72),(R Z825 u72 72)⟩,⟨Z1752,(R (R Z7609 u21 21) u85 85),Z1752,Z1752⟩,(R u121 Z2978 121),(R (R Z4798 u8 8) u72 72)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R Z4811 u8 8) u72 72),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u1 Z833 1),Z7146,(R u1 Z833 1),(R u1 Z833 1)⟩,⟨(R (R Z1763 u97 97) u102 102),(R (R Z7620 u21 21) u85 85),(R (R Z1763 u97 97) u102 102),(R (R Z1763 u97 97) u102 102)⟩,Z3052⟩,⟨⟨(R u37 (R u1 Z207 1) 37),Z5652,(R u37 (R u1 Z207 1) 37),(R u37 (R u1 Z207 1) 37)⟩,⟨Z1095,Z7246,Z1095,Z1095⟩,⟨Z2170,Z7762,Z2170,Z2170⟩,(R Z3316 u120 120)⟩,⟨⟨Z582,Z6845,Z582,Z582⟩,⟨Z1347,Z7357,Z1347,Z1347⟩,Z2444,Z3575⟩,⟨⟨Z710,Z7004,Z710,Z710⟩,⟨Z1546,(R (R Z7490 u21 21) u85 85),Z1546,Z1546⟩,(R u56 Z2754 56),Z3787⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R Z4835 u8 8) u72 72),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z909,Z7178,Z909,Z909⟩,⟨Z1851,Z7646,Z1851,Z1851⟩,Z3173⟩,⟨⟨(R Z326 u39 39),Z6746,(R Z326 u39 39),(R Z326 u39 39)⟩,⟨Z1136,Z7278,Z1136,Z1136⟩,⟨(R u108 Z2266 108),(R (R Z7791 u52 52) u116 116),(R u108 Z2266 108),(R u108 Z2266 108)⟩,Z3376⟩,⟨⟨(R u108 Z610 108),Z6876,(R u108 Z610 108),(R u108 Z610 108)⟩,⟨(R (R u91 (R Z1393 u89 89) 91) u123 123),Z7390,(R (R u91 (R Z1393 u89 89) 91) u123 123),(R (R u91 (R Z1393 u89 89) 91) u123 123)⟩,(R u108 Z2474 108),Z3635⟩,⟨⟨Z729,Z7043,Z729,Z729⟩,⟨(R u91 Z1584 91),Z7526,(R u91 Z1584 91),(R u91 Z1584 91)⟩,(R u56 Z2808 56),Z3840⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z4861 u8 8) u72 72),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u27 Z938 27),(R (R Z7202 u21 21) u85 85),(R u27 Z938 27),(R u27 Z938 27)⟩,⟨(R u103 (R u101 Z1998 101) 103),(R (R Z7682 u52 52) u116 116),(R u103 (R u101 Z1998 101) 103),(R u103 (R u101 Z1998 101) 103)⟩,Z3208⟩,⟨⟨Z483,Z6777,Z483,Z483⟩,⟨Z1181,Z7297,Z1181,Z1181⟩,⟨Z2332,(R (R Z7839 u52 52) u116 116),Z2332,Z2332⟩,Z3420⟩,⟨⟨Z673,Z6921,Z673,Z673⟩,⟨(R u91 Z1429 91),(R (R Z7418 u21 21) u85 85),(R u91 Z1429 91),(R u91 Z1429 91)⟩,Z2541,Z3691⟩,⟨⟨Z760,Z7072,Z760,Z760⟩,⟨Z1630,(R (R Z7572 u21 21) u85 85),Z1630,Z1630⟩,(R u56 Z2875 56),Z4251⟩⟩,⟨⟨⟨Z141,(R (R Z4897 u8 8) u72 72),Z141,Z141⟩,⟨Z1001,(R (R Z7222 u21 21) u85 85),Z1001,Z1001⟩,⟨Z2122,(R (R Z7727 u52 52) u116 116),Z2122,Z2122⟩,(R u56 Z3269 56)⟩,⟨⟨(R u27 Z518 27),(R (R Z6813 u21 21) u85 85),(R u27 Z518 27),(R u27 Z518 27)⟩,⟨Z1228,(R (R Z7330 u21 21) u85 85),Z1228,Z1228⟩,(R Z2378 u109 109),Z3475⟩,⟨⟨Z689,(R (R Z6962 u21 21) u85 85),Z689,Z689⟩,⟨Z1505,(R (R Z7449 u52 52) u116 116),Z1505,Z1505⟩,(R Z2591 u116 116),Z3746⟩,⟨⟨Z790,Z7108,Z790,Z790⟩,⟨Z1656,(R (R Z7595 u21 21) u85 85),Z1656,Z1656⟩,(R u57 Z2948 57),(R (R Z4773 u8 8) u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),(R (R Z4816 u8 8) u72 72),(R u1 Z10 1),(R u1 Z10 1)⟩,⟨(R u65 Z866 65),(R (R Z7163 u52 52) u116 116),(R u65 Z866 65),(R u65 Z866 65)⟩,⟨(R Z1791 u39 39),(R (R Z7624 u21 21) u85 85),(R Z1791 u39 39),(R Z1791 u39 39)⟩,(R u108 Z3097 108)⟩,⟨⟨(R (R Z270 u8 8) u38 38),Z6721,(R (R Z270 u8 8) u38 38),(R (R Z270 u8 8) u38 38)⟩,⟨Z1109,(R (R Z7253 u52 52) u116 116),Z1109,Z1109⟩,⟨(R u108 Z2197 108),Z7766,(R u108 Z2197 108),(R u108 Z2197 108)⟩,Z3322⟩,⟨⟨(R u108 Z595 108),Z6850,(R u108 Z595 108),(R u108 Z595 108)⟩,⟨(R Z1355 u89 89),Z7361,(R Z1355 u89 89),(R Z1355 u89 89)⟩,Z2451,Z3589⟩,⟨⟨Z714,Z7014,Z714,Z714⟩,⟨Z1551,(R (R Z7495 u21 21) u85 85),Z1551,Z1551⟩,Z2762,Z3805⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R Z4843 u8 8) u72 72),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z920,Z7183,Z920,Z920⟩,⟨(R u108 Z1859 108),Z7650,(R u108 Z1859 108),(R u108 Z1859 108)⟩,Z3186⟩,⟨⟨(R Z429 u25 25),Z6758,(R Z429 u25 25),(R Z429 u25 25)⟩,⟨Z1140,Z7282,Z1140,Z1140⟩,⟨(R u108 Z2272 108),Z7796,(R u108 Z2272 108),(R u108 Z2272 108)⟩,Z3384⟩,⟨⟨Z619,(R (R Z6880 u52 52) u116 116),Z619,Z619⟩,⟨(R u27 Z1398 27),(R (R Z7394 u52 52) u116 116),(R u27 Z1398 27),(R u27 Z1398 27)⟩,(R u108 Z2478 108),Z3642⟩,⟨⟨Z738,(R (R Z7049 u52 52) u116 116),Z738,Z738⟩,⟨(R u91 Z1591 91),Z7537,(R u91 Z1591 91),(R u91 Z1591 91)⟩,(R u56 Z2815 56),Z3860⟩⟩,⟨⟨⟨Z88,(R (R Z4867 u8 8) u72 72),Z88,Z88⟩,⟨(R u27 Z954 27),Z7207,(R u27 Z954 27),(R u27 Z954 27)⟩,⟨Z2011,Z7688,Z2011,Z2011⟩,Z3219⟩,⟨⟨Z496,Z6796,Z496,Z496⟩,⟨(R Z1196 u85 85),Z7310,(R Z1196 u85 85),(R Z1196 u85 85)⟩,⟨Z2345,Z7846,Z2345,Z2345⟩,Z3437⟩,⟨⟨Z677,Z6930,Z677,Z677⟩,⟨(R (R Z1473 u21 21) u25 25),Z7424,(R (R Z1473 u21 21) u25 25),(R (R Z1473 u21 21) u25 25)⟩,Z2561,Z3708⟩,⟨⟨Z766,Z7090,Z766,Z766⟩,⟨Z1641,(R (R Z7578 u21 21) u85 85),Z1641,Z1641⟩,(R u56 (R Z2884 u52 52) 56),(R (R Z4749 u8 8) u72 72)⟩⟩,⟨⟨⟨(R Z164 u8 8),Z5041,(R Z164 u8 8),(R Z164 u8 8)⟩,⟨(R Z1014 u52 52),(R (R Z7226 u21 21) u85 85),(R Z1014 u52 52),(R Z1014 u52 52)⟩,⟨(R u108 Z2144 108),(R (R Z7737 u52 52) u116 116),(R u108 Z2144 108),(R u108 Z2144 108)⟩,(R u56 Z3282 56)⟩,⟨⟨(R u27 Z531 27),(R (R Z6817 u21 21) u85 85),(R u27 Z531 27),(R u27 Z531 27)⟩,⟨(R Z1248 u72 72),Z7337,(R Z1248 u72 72),(R Z1248 u72 72)⟩,Z2383,Z3491⟩,⟨⟨Z698,(R (R Z6969 u21 21) u85 85),Z698,Z698⟩,⟨Z1521,(R (R Z7457 u52 52) u116 116),Z1521,Z1521⟩,(R (R Z2641 u116 116) u123 123),Z3752⟩,⟨⟨Z800,Z7118,Z800,Z800⟩,⟨(R u37 (R u1 Z1672 1) 37),(R (R (R (R Z7601 u21 21) u52 52) u85 85) u116 116),(R u37 (R u1 Z1672 1) 37),(R u37 (R u1 Z1672 1) 37)⟩,(R u57 Z2954 57),(R (R Z4782 u8 8) u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R Z4824 u8 8) u72 72),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z887,(R (R Z7167 u52 52) u116 116),Z887,Z887⟩,⟨Z1819,(R (R (R (R Z7629 u21 21) u52 52) u85 85) u116 116),Z1819,Z1819⟩,(R u57 Z3123 57)⟩,⟨⟨(R (R (R Z295 u69 69) u72 72) u102 102),Z6731,(R (R (R Z295 u69 69) u72 72) u102 102),(R (R (R Z295 u69 69) u72 72) u102 102)⟩,⟨Z1113,Z7259,Z1113,Z1113⟩,⟨(R Z2222 u123 123),Z7773,(R Z2222 u123 123),(R Z2222 u123 123)⟩,Z3341⟩,⟨⟨Z602,Z6861,Z602,Z602⟩,⟨(R u27 Z1363 27),Z7369,(R u27 Z1363 27),(R u27 Z1363 27)⟩,(R u108 Z2462 108),Z3608⟩,⟨⟨Z719,Z7029,Z719,Z719⟩,⟨(R u27 Z1560 27),(R (R Z7499 u21 21) u85 85),(R u27 Z1560 27),(R u27 Z1560 27)⟩,Z2797,Z3823⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z4848 u8 8) u72 72),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z929,(R (R Z7189 u21 21) u85 85),Z929,Z929⟩,⟨(R (R (R u37 Z1888 37) u38 38) u39 39),(R (R Z7663 u52 52) u116 116),(R (R (R u37 Z1888 37) u38 38) u39 39),(R (R (R u37 Z1888 37) u38 38) u39 39)⟩,Z3199⟩,⟨⟨(R u65 Z443 65),Z6762,(R u65 Z443 65),(R u65 Z443 65)⟩,⟨Z1148,Z7286,Z1148,Z1148⟩,⟨(R u37 Z2281 37),(R (R Z7812 u52 52) u116 116),(R u37 Z2281 37),(R u37 Z2281 37)⟩,Z3390⟩,⟨⟨Z643,(R (R Z6897 u52 52) u116 116),Z643,Z643⟩,⟨(R u27 Z1403 27),Z7403,(R u27 Z1403 27),(R u27 Z1403 27)⟩,(R u57 Z2490 57),Z3652⟩,⟨⟨Z751,Z7057,Z751,Z751⟩,⟨(R u91 Z1598 91),(R (R Z7557 u52 52) u116 116),(R u91 Z1598 91),(R u91 Z1598 91)⟩,(R u56 Z2861 56),Z3866⟩⟩,⟨⟨⟨(R u1 Z100 1),(R (R Z4882 u8 8) u72 72),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R u91 Z977 91),Z7212,(R u91 Z977 91),(R u91 Z977 91)⟩,⟨(R u57 Z2067 57),Z7699,(R u57 Z2067 57),(R u57 Z2067 57)⟩,(R Z3258 u123 123)⟩,⟨⟨Z504,(R (R Z6802 u52 52) u116 116),Z504,Z504⟩,⟨Z1201,(R (R Z7321 u21 21) u85 85),Z1201,Z1201⟩,⟨(R Z2353 u38 38),(R (R Z7851 u52 52) u116 116),(R Z2353 u38 38),(R Z2353 u38 38)⟩,Z3446⟩,⟨⟨Z681,(R (R Z6942 u52 52) u116 116),Z681,Z681⟩,⟨(R (R Z1494 u85 85) u89 89),Z7434,(R (R Z1494 u85 85) u89 89),(R (R Z1494 u85 85) u89 89)⟩,Z2577,Z3718⟩,⟨⟨Z774,(R (R Z7096 u21 21) u85 85),Z774,Z774⟩,⟨Z1647,(R (R Z7585 u21 21) u85 85),Z1647,Z1647⟩,(R (R u57 (R Z2929 u25 25) 57) u59 59),(R (R Z4753 u8 8) u72 72)⟩⟩,⟨⟨⟨Z187,Z5177,Z187,Z187⟩,⟨Z1026,Z7233,Z1026,Z1026⟩,⟨(R u108 Z2154 108),Z7746,(R u108 Z2154 108),(R u108 Z2154 108)⟩,Z3294⟩,⟨⟨(R u91 Z555 91),(R (R Z6825 u52 52) u116 116),(R u91 Z555 91),(R u91 Z555 91)⟩,⟨(R (R Z1252 u72 72) u120 120),Z7341,(R (R Z1252 u72 72) u120 120),(R (R Z1252 u72 72) u120 120)⟩,(R Z2406 u39 39),Z3512⟩,⟨⟨Z702,(R (R Z6978 u52 52) u116 116),Z702,Z702⟩,⟨Z1531,Z7467,Z1531,Z1531⟩,(R Z2646 u123 123),Z3762⟩,⟨⟨Z806,Z7129,Z806,Z806⟩,⟨(R Z1734 u38 38),(R (R Z7606 u21 21) u85 85),(R Z1734 u38 38),(R Z1734 u38 38)⟩,(R u121 Z2975 121),(R (R Z4788 u8 8) u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R Z4828 u8 8) u72 72),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z904,Z7174,Z904,Z904⟩,⟨(R (R Z1843 u44 44) u52 52),Z7633,(R (R Z1843 u44 44) u52 52),(R (R Z1843 u44 44) u52 52)⟩,(R (R Z3155 u109 109) u117 117)⟩,⟨⟨Z300,Z6738,Z300,Z300⟩,⟨Z1132,Z7266,Z1132,Z1132⟩,⟨(R u108 Z2260 108),(R (R Z7787 u52 52) u116 116),(R u108 Z2260 108),(R u108 Z2260 108)⟩,Z3359⟩,⟨⟨(R u108 Z606 108),Z6872,(R u108 Z606 108),(R u108 Z606 108)⟩,⟨(R u91 Z1381 91),(R (R Z7384 u52 52) u116 116),(R u91 Z1381 91),(R u91 Z1381 91)⟩,(R u108 Z2468 108),Z3619⟩,⟨⟨Z723,Z7037,Z723,Z723⟩,⟨(R u27 Z1570 27),Z7512,(R u27 Z1570 27),(R u27 Z1570 27)⟩,(R (R (R Z2803 u102 102) u117 117) u120 120),Z3830⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R Z4854 u8 8) u72 72),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z933,Z7196,Z933,Z933⟩,⟨(R u103 (R u101 Z1988 101) 103),Z7675,(R u103 (R u101 Z1988 101) 103),(R u103 (R u101 Z1988 101) 103)⟩,Z3204⟩,⟨⟨Z472,Z6769,Z472,Z472⟩,⟨Z1167,Z7290,Z1167,Z1167⟩,⟨(R u37 Z2290 37),Z7835,(R u37 Z2290 37),(R u37 Z2290 37)⟩,Z3413⟩,⟨⟨(R (R Z669 u69 69) u109 109),(R (R Z6913 u52 52) u116 116),(R (R Z669 u69 69) u109 109),(R (R Z669 u69 69) u109 109)⟩,⟨(R u91 Z1424 91),(R (R Z7413 u21 21) u85 85),(R u91 Z1424 91),(R u91 Z1424 91)⟩,(R u121 Z2516 121),Z3668⟩,⟨⟨Z755,(R (R Z7064 u52 52) u116 116),Z755,Z755⟩,⟨Z1621,Z7564,Z1621,Z1621⟩,(R u56 Z2868 56),Z3881⟩⟩,⟨⟨⟨(R u65 Z117 65),(R (R Z4888 u8 8) u72 72),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z985,(R (R Z7217 u21 21) u85 85),Z985,Z985⟩,⟨Z2086,Z7718,Z2086,Z2086⟩,(R Z3263 u123 123)⟩,⟨⟨Z509,(R (R Z6807 u21 21) u85 85),Z509,Z509⟩,⟨(R u56 Z1210 56),(R (R Z7326 u21 21) u85 85),(R u56 Z1210 56),(R u56 Z1210 56)⟩,Z2371,Z3467⟩,⟨⟨Z685,Z6951,Z685,Z685⟩,⟨Z1500,Z7444,Z1500,Z1500⟩,Z2587,Z3724⟩,⟨⟨Z778,(R (R Z7102 u21 21) u85 85),Z778,Z778⟩,⟨Z1651,(R (R Z7591 u21 21) u85 85),Z1651,Z1651⟩,(R u121 Z2940 121),(R (R Z4759 u8 8) u72 72)⟩⟩,⟨⟨⟨Z191,Z5292,Z191,Z191⟩,⟨(R Z1037 u116 116),Z7238,(R Z1037 u116 116),(R Z1037 u116 116)⟩,⟨(R u108 Z2159 108),Z7757,(R u108 Z2159 108),(R u108 Z2159 108)⟩,(R Z3311 u120 120)⟩,⟨⟨Z565,(R (R Z6835 u52 52) u116 116),Z565,Z565⟩,⟨Z1324,(R (R Z7349 u52 52) u116 116),Z1324,Z1324⟩,Z2437,Z3543⟩,⟨⟨Z706,Z6990,Z706,Z706⟩,⟨Z1540,(R (R Z7483 u52 52) u116 116),Z1540,Z1540⟩,(R u37 Z2712 37),Z3778⟩,⟨⟨Z826,Z7135,Z826,Z826⟩,⟨(R (R Z1759 u97 97) u102 102),(R (R Z7610 u21 21) u85 85),(R (R Z1759 u97 97) u102 102),(R (R Z1759 u97 97) u102 102)⟩,(R u121 Z2979 121),(R (R Z4800 u8 8) u72 72)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R (R Z4813 u8 8) u72 72),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u1 Z840 1),(R (R Z7148 u52 52) u116 116),(R u1 Z840 1),(R u1 Z840 1)⟩,⟨Z1765,(R (R Z7621 u21 21) u85 85),Z1765,Z1765⟩,(R (R Z3074 u52 52) u59 59)⟩,⟨⟨(R u37 (R u1 Z212 1) 37),Z5736,(R u37 (R u1 Z212 1) 37),(R u37 (R u1 Z212 1) 37)⟩,⟨Z1106,Z7249,Z1106,Z1106⟩,⟨Z2181,(R (R Z7763 u52 52) u116 116),Z2181,Z2181⟩,Z3317⟩,⟨⟨(R Z588 u44 44),Z6846,(R Z588 u44 44),(R Z588 u44 44)⟩,⟨Z1350,(R (R Z7358 u52 52) u116 116),Z1350,Z1350⟩,Z2445,Z3577⟩,⟨⟨Z711,(R (R Z7005 u52 52) u116 116),Z711,Z711⟩,⟨Z1547,(R (R Z7491 u21 21) u85 85),Z1547,Z1547⟩,(R u56 Z2755 56),Z3789⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R Z4836 u8 8) u72 72),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z911,Z7179,Z911,Z911⟩,⟨(R u108 Z1853 108),Z7647,(R u108 Z1853 108),(R u108 Z1853 108)⟩,Z3174⟩,⟨⟨(R (R Z347 u69 69) u72 72),(R (R Z6751 u21 21) u85 85),(R (R Z347 u69 69) u72 72),(R (R Z347 u69 69) u72 72)⟩,⟨Z1137,(R (R Z7279 u52 52) u116 116),Z1137,Z1137⟩,⟨(R u108 Z2267 108),(R (R Z7792 u52 52) u116 116),(R u108 Z2267 108),(R u108 Z2267 108)⟩,Z3378⟩,⟨⟨(R u108 Z611 108),Z6877,(R u108 Z611 108),(R u108 Z611 108)⟩,⟨Z1394,Z7391,Z1394,Z1394⟩,Z2475,Z3637⟩,⟨⟨Z732,Z7045,Z732,Z732⟩,⟨(R u91 Z1585 91),(R (R Z7527 u52 52) u116 116),(R u91 Z1585 91),(R u91 Z1585 91)⟩,(R u56 Z2810 56),Z3854⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z4862 u8 8) u72 72),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u27 Z941 27),Z7203,(R u27 Z941 27),(R u27 Z941 27)⟩,⟨(R u103 (R u101 Z1999 101) 103),(R (R Z7683 u52 52) u116 116),(R u103 (R u101 Z1999 101) 103),(R u103 (R u101 Z1999 101) 103)⟩,Z3209⟩,⟨⟨Z484,Z6785,Z484,Z484⟩,⟨Z1182,Z7301,Z1182,Z1182⟩,⟨Z2333,(R (R Z7843 u52 52) u116 116),Z2333,Z2333⟩,Z3432⟩,⟨⟨Z674,Z6924,Z674,Z674⟩,⟨Z1457,(R (R (R (R Z7419 u21 21) u52 52) u85 85) u116 116),Z1457,Z1457⟩,Z2547,Z3692⟩,⟨⟨Z761,Z7076,Z761,Z761⟩,⟨Z1631,(R (R Z7573 u21 21) u85 85),Z1631,Z1631⟩,(R u56 Z2879 56),(R (R Z4733 u8 8) u72 72)⟩⟩,⟨⟨⟨Z161,(R (R Z4901 u8 8) u72 72),Z161,Z161⟩,⟨Z1003,(R (R (R (R Z7223 u21 21) u52 52) u85 85) u116 116),Z1003,Z1003⟩,⟨Z2134,(R (R Z7728 u52 52) u116 116),Z2134,Z2134⟩,(R u56 Z3272 56)⟩,⟨⟨(R u27 Z522 27),(R (R (R (R Z6814 u21 21) u52 52) u85 85) u116 116),(R u27 Z522 27),(R u27 Z522 27)⟩,⟨Z1229,Z7333,Z1229,Z1229⟩,(R (R Z2379 u102 102) u109 109),Z3477⟩,⟨⟨Z690,(R (R Z6965 u21 21) u85 85),Z690,Z690⟩,⟨Z1507,Z7450,Z1507,Z1507⟩,(R Z2593 u116 116),Z3747⟩,⟨⟨Z796,Z7112,Z796,Z796⟩,⟨Z1657,(R (R Z7596 u21 21) u85 85),Z1657,Z1657⟩,(R u57 Z2949 57),(R (R Z4777 u8 8) u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),(R (R Z4819 u8 8) u72 72),(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R (R Z878 u85 85) u89 89),Z7164,(R (R Z878 u85 85) u89 89),(R (R Z878 u85 85) u89 89)⟩,⟨Z1801,(R (R Z7625 u21 21) u85 85),Z1801,Z1801⟩,(R (R Z3100 u116 116) u123 123)⟩,⟨⟨(R (R Z271 u8 8) u38 38),Z6722,(R (R Z271 u8 8) u38 38),(R (R Z271 u8 8) u38 38)⟩,⟨Z1110,Z7254,Z1110,Z1110⟩,⟨(R u108 Z2198 108),Z7768,(R u108 Z2198 108),(R u108 Z2198 108)⟩,Z3327⟩,⟨⟨Z596,(R (R Z6852 u52 52) u116 116),Z596,Z596⟩,⟨(R Z1356 u89 89),Z7362,(R Z1356 u89 89),(R Z1356 u89 89)⟩,Z2455,Z3591⟩,⟨⟨Z715,(R (R Z7023 u52 52) u116 116),Z715,Z715⟩,⟨Z1552,(R (R Z7496 u21 21) u85 85),Z1552,Z1552⟩,(R u56 Z2764 56),Z3809⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z4844 u8 8) u72 72),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z922,(R (R Z7184 u52 52) u116 116),Z922,Z922⟩,⟨(R u108 Z1862 108),Z7654,(R u108 Z1862 108),(R u108 Z1862 108)⟩,Z3192⟩,⟨⟨(R u65 Z434 65),Z6759,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1141,(R (R Z7283 u52 52) u116 116),Z1141,Z1141⟩,⟨(R u108 Z2273 108),(R (R Z7804 u52 52) u116 116),(R u108 Z2273 108),(R u108 Z2273 108)⟩,Z3385⟩,⟨⟨Z634,Z6881,Z634,Z634⟩,⟨(R u27 Z1399 27),Z7395,(R u27 Z1399 27),(R u27 Z1399 27)⟩,(R u108 Z2479 108),Z3644⟩,⟨⟨Z739,Z7050,Z739,Z739⟩,⟨(R u91 Z1592 91),(R (R Z7542 u52 52) u116 116),(R u91 Z1592 91),(R u91 Z1592 91)⟩,Z2819,Z3861⟩⟩,⟨⟨⟨(R u1 Z89 1),(R (R Z4869 u8 8) u72 72),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u91 Z967 91),Z7209,(R u91 Z967 91),(R u91 Z967 91)⟩,⟨(R u56 Z2028 56),Z7691,(R u56 Z2028 56),(R u56 Z2028 56)⟩,(R Z3233 u59 59)⟩,⟨⟨Z497,Z6798,Z497,Z497⟩,⟨(R Z1197 u85 85),Z7315,(R Z1197 u85 85),(R Z1197 u85 85)⟩,⟨Z2348,Z7848,Z2348,Z2348⟩,Z3439⟩,⟨⟨Z678,Z6935,Z678,Z678⟩,⟨Z1476,Z7426,Z1476,Z1476⟩,(R Z2563 u52 52),Z3710⟩,⟨⟨Z771,Z7092,Z771,Z771⟩,⟨Z1642,(R (R Z7579 u21 21) u85 85),Z1642,Z1642⟩,(R u57 Z2916 57),(R (R Z4750 u8 8) u72 72)⟩⟩,⟨⟨⟨(R Z166 u8 8),Z5099,(R Z166 u8 8),(R Z166 u8 8)⟩,⟨Z1016,Z7228,Z1016,Z1016⟩,⟨(R u108 Z2145 108),Z7739,(R u108 Z2145 108),(R u108 Z2145 108)⟩,Z3283⟩,⟨⟨(R u91 Z544 91),Z6819,(R u91 Z544 91),(R u91 Z544 91)⟩,⟨(R Z1249 u120 120),Z7338,(R Z1249 u120 120),(R Z1249 u120 120)⟩,Z2389,Z3495⟩,⟨⟨Z699,Z6972,Z699,Z699⟩,⟨Z1525,Z7463,Z1525,Z1525⟩,(R (R Z2642 u116 116) u123 123),Z3754⟩,⟨⟨(R Z801 u8 8),Z7122,(R Z801 u8 8),(R Z801 u8 8)⟩,⟨(R u37 (R u1 Z1677 1) 37),(R (R Z7602 u21 21) u85 85),(R u37 (R u1 Z1677 1) 37),(R u37 (R u1 Z1677 1) 37)⟩,(R u57 Z2955 57),(R (R Z4783 u8 8) u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z4825 u8 8) u72 72),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z890,(R (R Z7168 u52 52) u116 116),Z890,Z890⟩,⟨Z1822,(R (R Z7630 u21 21) u85 85),Z1822,Z1822⟩,(R u121 Z3132 121)⟩,⟨⟨(R (R (R Z296 u69 69) u72 72) u102 102),Z6732,(R (R (R Z296 u69 69) u72 72) u102 102),(R (R (R Z296 u69 69) u72 72) u102 102)⟩,⟨Z1114,(R (R Z7261 u52 52) u116 116),Z1114,Z1114⟩,⟨(R u108 Z2252 108),Z7782,(R u108 Z2252 108),(R u108 Z2252 108)⟩,Z3351⟩,⟨⟨Z603,Z6869,Z603,Z603⟩,⟨(R (R u27 (R Z1377 u25 25) 27) u59 59),Z7371,(R (R u27 (R Z1377 u25 25) 27) u59 59),(R (R u27 (R Z1377 u25 25) 27) u59 59)⟩,Z2464,Z3613⟩,⟨⟨Z720,(R (R Z7031 u52 52) u116 116),Z720,Z720⟩,⟨(R u27 Z1564 27),Z7502,(R u27 Z1564 27),(R u27 Z1564 27)⟩,(R (R (R Z2800 u102 102) u117 117) u120 120),Z3826⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z4849 u8 8) u72 72),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z930,Z7191,Z930,Z930⟩,⟨(R u103 (R u101 Z1985 101) 103),Z7665,(R u103 (R u101 Z1985 101) 103),(R u103 (R u101 Z1985 101) 103)⟩,Z3200⟩,⟨⟨Z459,Z6763,Z459,Z459⟩,⟨Z1154,(R (R Z7287 u52 52) u116 116),Z1154,Z1154⟩,⟨(R u37 Z2284 37),(R (R Z7813 u52 52) u116 116),(R u37 Z2284 37),(R u37 Z2284 37)⟩,Z3401⟩,⟨⟨(R Z665 u69 69),Z6899,(R Z665 u69 69),(R Z665 u69 69)⟩,⟨(R u91 Z1421 91),(R (R Z7407 u52 52) u116 116),(R u91 Z1421 91),(R u91 Z1421 91)⟩,(R u57 Z2497 57),Z3661⟩,⟨⟨Z752,Z7058,Z752,Z752⟩,⟨Z1606,Z7559,Z1606,Z1606⟩,(R u56 Z2862 56),Z3868⟩⟩,⟨⟨⟨(R u1 Z101 1),(R (R Z4883 u8 8) u72 72),(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R u91 Z979 91),Z7213,(R u91 Z979 91),(R u91 Z979 91)⟩,⟨(R u57 Z2070 57),(R (R Z7701 u52 52) u116 116),(R u57 Z2070 57),(R u57 Z2070 57)⟩,(R Z3259 u123 123)⟩,⟨⟨Z506,Z6803,Z506,Z506⟩,⟨Z1202,(R (R Z7322 u21 21) u85 85),Z1202,Z1202⟩,(R Z2354 u38 38),Z3449⟩,⟨⟨Z682,Z6944,Z682,Z682⟩,⟨(R (R Z1495 u85 85) u89 89),Z7438,(R (R Z1495 u85 85) u89 89),(R (R Z1495 u85 85) u89 89)⟩,Z2584,Z3719⟩,⟨⟨Z775,(R (R Z7097 u21 21) u85 85),Z775,Z775⟩,⟨Z1648,(R (R Z7586 u21 21) u85 85),Z1648,Z1648⟩,(R u121 Z2931 121),(R (R Z4754 u8 8) u72 72)⟩⟩,⟨⟨⟨(R Z188 u72 72),Z5228,(R Z188 u72 72),(R Z188 u72 72)⟩,⟨Z1027,(R (R Z7234 u52 52) u116 116),Z1027,Z1027⟩,⟨(R u108 Z2156 108),Z7754,(R u108 Z2156 108),(R u108 Z2156 108)⟩,Z3302⟩,⟨⟨(R u91 Z557 91),Z6827,(R u91 Z557 91),(R u91 Z557 91)⟩,⟨(R (R Z1253 u72 72) u120 120),Z7343,(R (R Z1253 u72 72) u120 120),(R (R Z1253 u72 72) u120 120)⟩,(R Z2407 u39 39),Z3514⟩,⟨⟨Z703,Z6982,Z703,Z703⟩,⟨Z1535,(R (R Z7475 u52 52) u116 116),Z1535,Z1535⟩,(R u37 Z2703 37),Z3763⟩,⟨⟨Z819,Z7132,Z819,Z819⟩,⟨(R Z1735 u38 38),(R (R Z7607 u21 21) u85 85),(R Z1735 u38 38),(R Z1735 u38 38)⟩,(R u121 Z2976 121),(R (R Z4789 u8 8) u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R (R Z4831 u8 8) u72 72),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z905,(R (R Z7175 u21 21) u85 85),Z905,Z905⟩,⟨(R u108 Z1846 108),(R (R Z7639 u52 52) u116 116),(R u108 Z1846 108),(R u108 Z1846 108)⟩,Z3158⟩,⟨⟨(R (R Z322 u8 8) u39 39),Z6743,(R (R Z322 u8 8) u39 39),(R (R Z322 u8 8) u39 39)⟩,⟨Z1133,(R (R Z7268 u52 52) u116 116),Z1133,Z1133⟩,⟨(R u108 Z2262 108),Z7788,(R u108 Z2262 108),(R u108 Z2262 108)⟩,Z3372⟩,⟨⟨(R u108 Z607 108),Z6873,(R u108 Z607 108),(R u108 Z607 108)⟩,⟨(R u91 Z1387 91),Z7386,(R u91 Z1387 91),(R u91 Z1387 91)⟩,Z2469,Z3620⟩,⟨⟨Z724,Z7039,Z724,Z724⟩,⟨(R u27 Z1571 27),(R (R Z7518 u52 52) u116 116),(R u27 Z1571 27),(R u27 Z1571 27)⟩,(R (R Z2804 u102 102) u117 117),Z3833⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z4856 u8 8) u72 72),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z934,Z7197,Z934,Z934⟩,⟨(R u103 (R u101 Z1995 101) 103),Z7676,(R u103 (R u101 Z1995 101) 103),(R u103 (R u101 Z1995 101) 103)⟩,Z3205⟩,⟨⟨Z475,Z6771,Z475,Z475⟩,⟨Z1168,Z7291,Z1168,Z1168⟩,⟨(R u37 Z2291 37),Z7836,(R u37 Z2291 37),(R u37 Z2291 37)⟩,Z3415⟩,⟨⟨(R (R Z670 u69 69) u109 109),Z6915,(R (R Z670 u69 69) u109 109),(R (R Z670 u69 69) u109 109)⟩,⟨(R u91 Z1425 91),(R (R Z7414 u21 21) u85 85),(R u91 Z1425 91),(R u91 Z1425 91)⟩,(R u121 Z2523 121),Z3670⟩,⟨⟨Z757,Z7065,Z757,Z757⟩,⟨Z1622,(R (R Z7567 u21 21) u85 85),Z1622,Z1622⟩,(R u56 Z2869 56),Z3883⟩⟩,⟨⟨⟨(R u65 Z118 65),(R (R Z4891 u8 8) u72 72),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z989,(R (R Z7218 u21 21) u85 85),Z989,Z989⟩,⟨(R u121 Z2106 121),(R (R Z7719 u52 52) u116 116),(R u121 Z2106 121),(R u121 Z2106 121)⟩,Z3264⟩,⟨⟨Z510,(R (R Z6809 u21 21) u85 85),Z510,Z510⟩,⟨(R u56 Z1214 56),(R (R Z7327 u21 21) u85 85),(R u56 Z1214 56),(R u56 Z1214 56)⟩,Z2374,Z3469⟩,⟨⟨Z686,(R (R Z6955 u52 52) u116 116),Z686,Z686⟩,⟨Z1501,Z7445,Z1501,Z1501⟩,(R Z2588 u116 116),Z3742⟩,⟨⟨Z781,(R (R (R (R Z7103 u21 21) u52 52) u85 85) u116 116),Z781,Z781⟩,⟨Z1652,(R (R Z7592 u21 21) u85 85),Z1652,Z1652⟩,(R u121 Z2942 121),(R (R Z4761 u8 8) u72 72)⟩⟩,⟨⟨⟨(R Z192 u72 72),Z5297,(R Z192 u72 72),(R Z192 u72 72)⟩,⟨(R Z1038 u116 116),Z7239,(R Z1038 u116 116),(R Z1038 u116 116)⟩,⟨Z2160,(R (R Z7759 u52 52) u116 116),Z2160,Z2160⟩,(R Z3312 u120 120)⟩,⟨⟨Z570,Z6837,Z570,Z570⟩,⟨(R Z1330 u25 25),Z7351,(R Z1330 u25 25),(R Z1330 u25 25)⟩,Z2438,Z3550⟩,⟨⟨Z707,Z6993,Z707,Z707⟩,⟨Z1542,(R (R Z7484 u52 52) u116 116),Z1542,Z1542⟩,(R u37 Z2714 37),Z3780⟩,⟨⟨(R Z827 u72 72),Z7137,(R Z827 u72 72),(R Z827 u72 72)⟩,⟨(R (R Z1760 u97 97) u102 102),(R (R Z7611 u21 21) u85 85),(R (R Z1760 u97 97) u102 102),(R (R Z1760 u97 97) u102 102)⟩,(R u121 Z2980 121),(R (R Z4801 u8 8) u72 72)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R (R Z4814 u8 8) u72 72),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R (R Z852 u21 21) u25 25),Z7158,(R (R Z852 u21 21) u25 25),(R (R Z852 u21 21) u25 25)⟩,⟨(R Z1787 u39 39),(R (R Z7622 u21 21) u85 85),(R Z1787 u39 39),(R Z1787 u39 39)⟩,(R (R (R Z3076 u44 44) u52 52) u59 59)⟩,⟨⟨Z247,Z5737,Z247,Z247⟩,⟨Z1107,Z7251,Z1107,Z1107⟩,⟨(R (R Z2193 u44 44) u59 59),(R (R Z7764 u52 52) u116 116),(R (R Z2193 u44 44) u59 59),(R (R Z2193 u44 44) u59 59)⟩,Z3319⟩,⟨⟨Z592,Z6847,Z592,Z592⟩,⟨Z1353,Z7359,Z1353,Z1353⟩,Z2449,Z3578⟩,⟨⟨Z712,Z7010,Z712,Z712⟩,⟨Z1549,(R (R Z7492 u21 21) u85 85),Z1549,Z1549⟩,(R u56 Z2757 56),Z3791⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z4837 u8 8) u72 72),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z914,Z7180,Z914,Z914⟩,⟨(R u108 Z1855 108),(R (R Z7648 u52 52) u116 116),(R u108 Z1855 108),(R u108 Z1855 108)⟩,Z3177⟩,⟨⟨Z406,Z6754,Z406,Z406⟩,⟨Z1138,Z7280,Z1138,Z1138⟩,⟨(R u108 Z2270 108),(R (R Z7793 u52 52) u116 116),(R u108 Z2270 108),(R u108 Z2270 108)⟩,Z3380⟩,⟨⟨Z612,(R (R Z6878 u52 52) u116 116),Z612,Z612⟩,⟨(R u27 Z1395 27),(R (R Z7392 u52 52) u116 116),(R u27 Z1395 27),(R u27 Z1395 27)⟩,Z2476,Z3639⟩,⟨⟨Z733,Z7047,Z733,Z733⟩,⟨(R u91 Z1586 91),Z7529,(R u91 Z1586 91),(R u91 Z1586 91)⟩,(R u56 Z2811 56),Z3858⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z4863 u8 8) u72 72),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u27 Z945 27),Z7204,(R u27 Z945 27),(R u27 Z945 27)⟩,⟨(R u103 (R u101 Z2000 101) 103),(R (R Z7684 u52 52) u116 116),(R u103 (R u101 Z2000 101) 103),(R u103 (R u101 Z2000 101) 103)⟩,Z3210⟩,⟨⟨Z486,(R (R Z6789 u52 52) u116 116),Z486,Z486⟩,⟨Z1183,(R (R Z7303 u52 52) u116 116),Z1183,Z1183⟩,⟨Z2336,(R (R Z7844 u52 52) u116 116),Z2336,Z2336⟩,Z3433⟩,⟨⟨Z675,Z6926,Z675,Z675⟩,⟨(R (R Z1469 u21 21) u25 25),(R (R Z7420 u21 21) u85 85),(R (R Z1469 u21 21) u25 25),(R (R Z1469 u21 21) u25 25)⟩,Z2558,Z3696⟩,⟨⟨Z764,(R (R Z7078 u52 52) u116 116),Z764,Z764⟩,⟨Z1632,(R (R (R (R Z7574 u21 21) u52 52) u85 85) u116 116),Z1632,Z1632⟩,(R u56 (R Z2881 u52 52) 56),(R (R Z4737 u8 8) u72 72)⟩⟩,⟨⟨⟨(R Z162 u8 8),(R (R Z4902 u8 8) u72 72),(R Z162 u8 8),(R Z162 u8 8)⟩,⟨Z1006,(R (R Z7224 u21 21) u85 85),Z1006,Z1006⟩,⟨Z2135,(R (R Z7729 u52 52) u116 116),Z2135,Z2135⟩,(R u56 Z3278 56)⟩,⟨⟨(R u27 Z524 27),(R (R Z6815 u21 21) u85 85),(R u27 Z524 27),(R u27 Z524 27)⟩,⟨Z1232,Z7334,Z1232,Z1232⟩,(R (R Z2380 u102 102) u109 109),Z3483⟩,⟨⟨Z691,(R (R Z6966 u21 21) u85 85),Z691,Z691⟩,⟨Z1511,Z7451,Z1511,Z1511⟩,Z2594,Z3749⟩,⟨⟨(R Z798 u8 8),(R (R Z7114 u52 52) u116 116),(R Z798 u8 8),(R Z798 u8 8)⟩,⟨Z1658,(R (R Z7599 u21 21) u85 85),Z1658,Z1658⟩,(R u57 Z2950 57),(R (R Z4778 u8 8) u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R (R Z4821 u8 8) u72 72),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z883,Z7165,Z883,Z883⟩,⟨(R Z1815 u97 97),(R (R (R (R Z7627 u21 21) u52 52) u85 85) u116 116),(R Z1815 u97 97),(R Z1815 u97 97)⟩,Z3105⟩,⟨⟨(R Z272 u38 38),(R (R Z6727 u52 52) u116 116),(R Z272 u38 38),(R Z272 u38 38)⟩,⟨Z1111,Z7255,Z1111,Z1111⟩,⟨(R u108 Z2201 108),Z7771,(R u108 Z2201 108),(R u108 Z2201 108)⟩,Z3337⟩,⟨⟨(R u108 Z598 108),Z6858,(R u108 Z598 108),(R u108 Z598 108)⟩,⟨(R Z1357 u89 89),(R (R Z7366 u52 52) u116 116),(R Z1357 u89 89),(R Z1357 u89 89)⟩,(R Z2458 u44 44),Z3599⟩,⟨⟨Z716,Z7025,Z716,Z716⟩,⟨(R u27 Z1554 27),(R (R (R (R Z7497 u21 21) u52 52) u85 85) u116 116),(R u27 Z1554 27),(R u27 Z1554 27)⟩,(R u56 Z2766 56),Z3813⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z4846 u8 8) u72 72),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z924,Z7186,Z924,Z924⟩,⟨(R Z1867 u116 116),(R (R Z7656 u52 52) u116 116),(R Z1867 u116 116),(R Z1867 u116 116)⟩,Z3194⟩,⟨⟨(R u65 Z437 65),(R (R Z6760 u52 52) u116 116),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R Z1142 u85 85),Z7284,(R Z1142 u85 85),(R Z1142 u85 85)⟩,⟨(R u108 Z2275 108),Z7806,(R u108 Z2275 108),(R u108 Z2275 108)⟩,Z3386⟩,⟨⟨Z640,Z6882,Z640,Z640⟩,⟨(R u27 Z1401 27),Z7396,(R u27 Z1401 27),(R u27 Z1401 27)⟩,(R u108 Z2480 108),Z3645⟩,⟨⟨Z746,(R (R Z7055 u21 21) u85 85),Z746,Z746⟩,⟨(R u91 Z1596 91),Z7544,(R u91 Z1596 91),(R u91 Z1596 91)⟩,(R u103 Z2852 103),Z3862⟩⟩,⟨⟨⟨(R u1 Z92 1),(R (R Z4870 u8 8) u72 72),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u91 Z971 91),Z7210,(R u91 Z971 91),(R u91 Z971 91)⟩,⟨(R (R (R Z2033 u8 8) u38 38) u39 39),(R (R Z7693 u52 52) u116 116),(R (R (R Z2033 u8 8) u38 38) u39 39),(R (R (R Z2033 u8 8) u38 38) u39 39)⟩,(R Z3234 u59 59)⟩,⟨⟨Z498,Z6800,Z498,Z498⟩,⟨(R Z1198 u85 85),(R (R Z7316 u52 52) u116 116),(R Z1198 u85 85),(R Z1198 u85 85)⟩,⟨(R Z2350 u38 38),(R (R Z7849 u52 52) u116 116),(R Z2350 u38 38),(R Z2350 u38 38)⟩,Z3441⟩,⟨⟨Z679,Z6936,Z679,Z679⟩,⟨Z1477,(R (R Z7430 u52 52) u116 116),Z1477,Z1477⟩,Z2573,Z3713⟩,⟨⟨Z772,Z7093,Z772,Z772⟩,⟨Z1643,(R (R Z7582 u21 21) u85 85),Z1643,Z1643⟩,(R u57 Z2924 57),(R (R Z4751 u8 8) u72 72)⟩⟩,⟨⟨⟨(R Z167 u8 8),Z5116,(R Z167 u8 8),(R Z167 u8 8)⟩,⟨Z1018,Z7230,Z1018,Z1018⟩,⟨(R u108 Z2147 108),Z7743,(R u108 Z2147 108),(R u108 Z2147 108)⟩,Z3291⟩,⟨⟨(R u91 Z550 91),Z6821,(R u91 Z550 91),(R u91 Z550 91)⟩,⟨(R (R Z1250 u72 72) u120 120),(R (R Z7339 u52 52) u116 116),(R (R Z1250 u72 72) u120 120),(R (R Z1250 u72 72) u120 120)⟩,Z2392,Z3508⟩,⟨⟨Z700,Z6976,Z700,Z700⟩,⟨Z1526,(R (R Z7464 u52 52) u116 116),Z1526,Z1526⟩,(R (R Z2644 u116 116) u123 123),Z3756⟩,⟨⟨(R Z802 u8 8),(R (R Z7124 u52 52) u116 116),(R Z802 u8 8),(R Z802 u8 8)⟩,⟨(R u37 (R u1 Z1678 1) 37),(R (R Z7603 u21 21) u85 85),(R u37 (R u1 Z1678 1) 37),(R u37 (R u1 Z1678 1) 37)⟩,(R u121 Z2973 121),(R (R Z4785 u8 8) u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z4826 u8 8) u72 72),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z896,(R (R Z7169 u52 52) u116 116),Z896,Z896⟩,⟨Z1825,(R (R Z7631 u21 21) u85 85),Z1825,Z1825⟩,(R u121 Z3138 121)⟩,⟨⟨(R (R (R Z297 u69 69) u72 72) u102 102),(R (R Z6735 u21 21) u85 85),(R (R (R Z297 u69 69) u72 72) u102 102),(R (R (R Z297 u69 69) u72 72) u102 102)⟩,⟨Z1115,Z7263,Z1115,Z1115⟩,⟨(R u108 Z2253 108),(R (R Z7783 u52 52) u116 116),(R u108 Z2253 108),(R u108 Z2253 108)⟩,Z3352⟩,⟨⟨(R u108 Z604 108),(R (R Z6870 u52 52) u116 116),(R u108 Z604 108),(R u108 Z604 108)⟩,⟨(R u91 Z1379 91),(R (R Z7373 u52 52) u116 116),(R u91 Z1379 91),(R u91 Z1379 91)⟩,Z2465,Z3614⟩,⟨⟨Z721,(R (R Z7032 u52 52) u116 116),Z721,Z721⟩,⟨(R u27 Z1565 27),Z7506,(R u27 Z1565 27),(R u27 Z1565 27)⟩,(R (R Z2801 u117 117) u120 120),Z3828⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z4850 u8 8) u72 72),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z931,Z7192,Z931,Z931⟩,⟨(R u103 (R u101 Z1986 101) 103),Z7673,(R u103 (R u101 Z1986 101) 103),(R u103 (R u101 Z1986 101) 103)⟩,Z3201⟩,⟨⟨Z460,(R (R Z6766 u21 21) u85 85),Z460,Z460⟩,⟨Z1156,(R (R Z7288 u52 52) u116 116),Z1156,Z1156⟩,⟨(R u37 Z2285 37),(R (R Z7814 u52 52) u116 116),(R u37 Z2285 37),(R u37 Z2285 37)⟩,Z3403⟩,⟨⟨(R (R Z666 u69 69) u109 109),Z6905,(R (R Z666 u69 69) u109 109),(R (R Z666 u69 69) u109 109)⟩,⟨(R u91 Z1422 91),(R (R Z7411 u21 21) u85 85),(R u91 Z1422 91),(R u91 Z1422 91)⟩,(R u57 Z2499 57),Z3663⟩,⟨⟨Z753,Z7062,Z753,Z753⟩,⟨Z1618,(R (R Z7561 u52 52) u116 116),Z1618,Z1618⟩,(R u56 Z2863 56),Z3875⟩⟩,⟨⟨⟨(R u65 Z115 65),(R (R Z4886 u8 8) u72 72),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u91 Z980 91),(R (R Z7215 u21 21) u85 85),(R u91 Z980 91),(R u91 Z980 91)⟩,⟨(R u57 Z2074 57),Z7703,(R u57 Z2074 57),(R u57 Z2074 57)⟩,(R Z3260 u123 123)⟩,⟨⟨Z507,Z6805,Z507,Z507⟩,⟨(R u56 Z1205 56),(R (R Z7323 u21 21) u85 85),(R u56 Z1205 56),(R u56 Z1205 56)⟩,(R Z2355 u38 38),Z3451⟩,⟨⟨Z683,Z6947,Z683,Z683⟩,⟨(R Z1496 u89 89),(R (R Z7440 u52 52) u116 116),(R Z1496 u89 89),(R Z1496 u89 89)⟩,Z2585,Z3721⟩,⟨⟨Z776,(R (R Z7099 u21 21) u85 85),Z776,Z776⟩,⟨Z1649,(R (R Z7588 u21 21) u85 85),Z1649,Z1649⟩,(R u121 Z2932 121),(R (R Z4755 u8 8) u72 72)⟩⟩,⟨⟨⟨(R Z189 u72 72),Z5245,(R Z189 u72 72),(R Z189 u72 72)⟩,⟨Z1029,Z7235,Z1029,Z1029⟩,⟨(R u108 Z2157 108),(R (R Z7755 u52 52) u116 116),(R u108 Z2157 108),(R u108 Z2157 108)⟩,Z3303⟩,⟨⟨(R u91 Z558 91),Z6829,(R u91 Z558 91),(R u91 Z558 91)⟩,⟨Z1307,Z7344,Z1307,Z1307⟩,(R Z2431 u109 109),Z3530⟩,⟨⟨Z704,Z6986,Z704,Z704⟩,⟨Z1538,(R (R Z7479 u52 52) u116 116),Z1538,Z1538⟩,(R u37 Z2706 37),Z3775⟩,⟨⟨(R Z824 u72 72),(R (R Z7133 u52 52) u116 116),(R Z824 u72 72),(R Z824 u72 72)⟩,⟨(R Z1737 u38 38),(R (R (R (R Z7608 u21 21) u52 52) u85 85) u116 116),(R Z1737 u38 38),(R Z1737 u38 38)⟩,(R u121 Z2977 121),(R (R Z4797 u8 8) u72 72)⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u69 69) u97 97),(R (R Z4832 u8 8) u72 72),(R (R (R u65 Z34 65) u69 69) u97 97),(R (R (R u65 Z34 65) u69 69) u97 97)⟩,⟨Z906,Z7176,Z906,Z906⟩,⟨Z1848,Z7643,Z1848,Z1848⟩,Z3168⟩,⟨⟨(R (R Z323 u8 8) u39 39),(R (R Z6744 u52 52) u116 116),(R (R Z323 u8 8) u39 39),(R (R Z323 u8 8) u39 39)⟩,⟨Z1134,Z7269,Z1134,Z1134⟩,⟨(R u108 Z2263 108),Z7789,(R u108 Z2263 108),(R u108 Z2263 108)⟩,Z3373⟩,⟨⟨Z608,(R (R Z6874 u52 52) u116 116),Z608,Z608⟩,⟨(R u91 Z1388 91),(R (R Z7388 u52 52) u116 116),(R u91 Z1388 91),(R u91 Z1388 91)⟩,(R u108 Z2472 108),Z3632⟩,⟨⟨Z726,(R (R Z7040 u21 21) u85 85),Z726,Z726⟩,⟨Z1577,Z7520,Z1577,Z1577⟩,Z2806,Z3835⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z4857 u8 8) u72 72),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z935,(R (R Z7198 u52 52) u116 116),Z935,Z935⟩,⟨(R u103 (R u101 Z1996 101) 103),(R (R Z7678 u52 52) u116 116),(R u103 (R u101 Z1996 101) 103),(R u103 (R u101 Z1996 101) 103)⟩,Z3206⟩,⟨⟨Z480,Z6774,Z480,Z480⟩,⟨(R Z1170 u21 21),Z7292,(R Z1170 u21 21),(R Z1170 u21 21)⟩,⟨Z2329,(R (R Z7837 u52 52) u116 116),Z2329,Z2329⟩,Z3417⟩,⟨⟨Z671,Z6917,Z671,Z671⟩,⟨(R u91 Z1426 91),(R (R Z7415 u21 21) u85 85),(R u91 Z1426 91),(R u91 Z1426 91)⟩,(R u121 Z2529 121),Z3689⟩,⟨⟨Z758,Z7067,Z758,Z758⟩,⟨Z1626,(R (R Z7568 u21 21) u85 85),Z1626,Z1626⟩,(R u56 Z2873 56),Z3884⟩⟩,⟨⟨⟨(R u65 Z125 65),(R (R Z4892 u8 8) u72 72),(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z992,(R (R Z7219 u21 21) u85 85),Z992,Z992⟩,⟨(R (R Z2112 u97 97) u109 109),Z7721,(R (R Z2112 u97 97) u109 109),(R (R Z2112 u97 97) u109 109)⟩,Z3265⟩,⟨⟨Z511,(R (R Z6810 u21 21) u85 85),Z511,Z511⟩,⟨(R u56 Z1219 56),(R (R (R (R Z7328 u21 21) u52 52) u85 85) u116 116),(R u56 Z1219 56),(R u56 Z1219 56)⟩,(R (R Z2376 u102 102) u109 109),Z3470⟩,⟨⟨Z687,(R (R Z6959 u21 21) u85 85),Z687,Z687⟩,⟨Z1502,Z7447,Z1502,Z1502⟩,(R Z2589 u116 116),Z3743⟩,⟨⟨Z784,(R (R Z7104 u21 21) u85 85),Z784,Z784⟩,⟨Z1653,(R (R (R (R Z7593 u21 21) u52 52) u85 85) u116 116),Z1653,Z1653⟩,(R (R u121 (R Z2945 u89 89) 121) u123 123),(R (R Z4766 u8 8) u72 72)⟩⟩,⟨⟨⟨(R Z193 u72 72),Z5454,(R Z193 u72 72),(R Z193 u72 72)⟩,⟨(R Z1039 u116 116),Z7242,(R Z1039 u116 116),(R Z1039 u116 116)⟩,⟨Z2161,Z7760,Z2161,Z2161⟩,(R Z3314 u120 120)⟩,⟨⟨Z576,Z6843,Z576,Z576⟩,⟨(R Z1331 u25 25),Z7354,(R Z1331 u25 25),(R Z1331 u25 25)⟩,Z2439,Z3564⟩,⟨⟨Z708,(R (R Z6997 u52 52) u116 116),Z708,Z708⟩,⟨Z1544,(R (R Z7485 u52 52) u116 116),Z1544,Z1544⟩,(R Z2722 u21 21),Z3784⟩,⟨⟨(R Z828 u72 72),(R (R Z7141 u52 52) u116 116),(R Z828 u72 72),(R Z828 u72 72)⟩,⟨(R (R Z1761 u97 97) u102 102),(R (R Z7618 u21 21) u85 85),(R (R Z1761 u97 97) u102 102),(R (R Z1761 u97 97) u102 102)⟩,(R u121 Z2981 121),(R (R Z4802 u8 8) u72 72)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p25794 ok25794)
