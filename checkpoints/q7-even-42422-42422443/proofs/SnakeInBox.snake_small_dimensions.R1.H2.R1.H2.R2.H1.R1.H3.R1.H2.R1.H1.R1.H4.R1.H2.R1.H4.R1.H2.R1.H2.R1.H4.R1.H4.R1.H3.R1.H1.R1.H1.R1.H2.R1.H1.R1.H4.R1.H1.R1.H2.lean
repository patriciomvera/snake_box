import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H4_R1_H1_R1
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
private def s38012 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3293443) (lf 7231817312605183361044) (lf 57349)) (node (lf 1384489) (lf 1116985075893731368) (lf 1384489) (lf 1384489)) (node (lf 125908377215173) (lf 837764095133827116) (lf 125908377215173) (lf 125908377215173)) (node (lf 61029808136231) (lf 17180917811) (lf 61029808136231) (lf 61029808136231))) (node (node (lf 1269899) (lf 3375413) (lf 882790194729222170) (lf 1269899)) (node (lf 1974441) (lf 900822189384204346) (lf 1974441) (lf 1974441)) (node (lf 5436465167) (lf 1116998268757999680) (lf 5436465167) (lf 5436465167)) (node (lf 110620845065368920025317422) (lf 103358119886856) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 7895918115861830975622) (lf 3342687) (lf 999906875724562474) (lf 7895918115861830975622)) (node (lf 12416524441) (lf 1144030862913814612) (lf 12416524441) (lf 12416524441)) (node (lf 14967038151) (lf 122052099334156) (lf 14967038151) (lf 14967038151)) (node (lf 16712114357) (lf 1062930883167813644) (lf 16712114357) (lf 16712114357))) (node (node (lf 10551960982613777399830) (lf 963853892469833752) (lf 8781650087062056714310) (lf 10551960982613777399830)) (node (lf 139100905906333) (lf 6641584557038233780252) (lf 139100905906333) (lf 139100905906333)) (node (lf 1135028616360984732) (lf 16577232932) (lf 1135028616360984732) (lf 1135028616360984732)) (node (lf 139104664395965) (lf 738671705165299726) (lf 139104664395965) (lf 139104664395965)))) (node (node (node (lf 1597573) (lf 3293453) (lf 9932455956) (lf 1597573)) (node (lf 90067113590792198824411146) (lf 94567328907308) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 127008023060679) (lf 1080958476085887020) (lf 127008023060679) (lf 127008023060679)) (node (lf 8255299691) (lf 129749619933192) (lf 8255299691) (lf 8255299691))) (node (node (lf 14161191059) (lf 3277117) (lf 122056126218266) (lf 14161191059)) (node (lf 93089501971846011145191444) (lf 900825483422752832) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 1513271052884099144) (lf 9298239993616737894484) (lf 1513271052884099144) (lf 1513271052884099144)) (node (lf 62129856946257) (lf 999906875724562440) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 50029859676187) (lf 3244397) (lf 14764703786) (lf 50029859676187)) (node (lf 105016045559963) (lf 131950724382816) (lf 105016045559963) (lf 105016045559963)) (node (lf 16711753881) (lf 107764152565774) (lf 16711753881) (lf 16711753881)) (node (lf 1693423836756623476) (lf 90165322481676) (lf 1693423836756623476) (lf 1693423836756623476))) (node (node (lf 1286297) (lf 864776899690758172) (lf 129757136912476) (lf 1286297)) (node (lf 8523341871) (lf 7379508363183486566428) (lf 8523341871) (lf 8523341871)) (node (lf 1004422578034032798) (lf 882808889044140092) (lf 1004422578034032798) (lf 1004422578034032798)) (node (lf 141304358756543) (lf 1153006175592333326) (lf 141304358756543) (lf 141304358756543)))) (node (node (node (lf 4630585349) (lf 3490073) (lf 9932767252) (lf 4630585349)) (node (lf 11068532865973856010252) (lf 963865987097739310) (lf 11068532865973856010252) (lf 11068532865973856010252)) (node (lf 13490503876) (lf 7379562419573154644020) (lf 13490503876) (lf 13490503876)) (node (lf 68727060930605) (lf 738671705165299720) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 83418980732527781374738436) (lf 3211591) (lf 8117414159328276348964) (lf 83418980732527781374738436)) (node (lf 516119) (lf 1135012668542779456) (lf 516119) (lf 516119)) (node (lf 51132995624981) (lf 16575987720) (lf 51132995624981) (lf 51132995624981)) (node (lf 811091) (lf 1062970465587003400) (lf 811091) (lf 811091))) (node (node (lf 8043618171440365453450) (lf 3539315) (lf 122058407919676) (lf 8043618171440365453450)) (node (lf 33539064438813) (lf 1080990363735162982) (lf 33539064438813) (lf 33539064438813)) (node (lf 104576584825608357357961242) (lf 135799618797588) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 17114816747) (lf 12616957964) (lf 17114816747) (lf 17114816747))) (node (node (lf 29140078370853) (lf 774706006654812190) (lf 29140078370853) (lf 29140078370853)) (node (lf 1441187619047702584) (lf 9298059818845317169180) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 15504023779) (lf 1112510067527876678) (lf 15504023779) (lf 15504023779)) (node (lf 70927023808577) (lf 891820483057057806) (lf 70927023808577) (lf 70927023808577)))) (node (node (node (lf 2617368583) (lf 3375401) (lf 6936714446720102334490) (lf 2617368583)) (node (lf 16040583343) (lf 98965375418420) (lf 16040583343) (lf 16040583343)) (node (lf 1925327) (lf 9298239976024551850036) (lf 1925327) (lf 1925327)) (node (lf 139104127590573) (lf 990876586591076360) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 1677910035) (lf 3490133) (lf 11006509092) (lf 1677910035)) (node (lf 1515577) (lf 1117002668079775816) (lf 1515577) (lf 1515577)) (node (lf 14832804037) (lf 120958292295688) (lf 14832804037) (lf 14832804037)) (node (lf 1728691) (lf 103358119657484) (lf 1728691) (lf 1728691))) (node (node (lf 14832345243) (lf 3383707) (lf 122058944790596) (lf 14832345243)) (node (lf 95509714830349899516968988) (lf 1144050654123114616) (lf 95509714830349899516968988) (lf 95509714830349899516968988)) (node (lf 53332555767837) (lf 12013748250) (lf 53332555767837) (lf 53332555767837)) (node (lf 114852675792889672121417788) (lf 129749620490252) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 6641602578041397330052) (lf 783718703467708456) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 1597507) (lf 9371720695450234617886) (lf 1597507) (lf 1597507)) (node (lf 13134604257418382180388) (lf 999920075568562268) (lf 13134604257418382180388) (lf 13134604257418382180388)) (node (lf 141304359002305) (lf 655374) (lf 141304359002305) (lf 141304359002305))))) (node (node (node (node (lf 548869) (lf 3449251) (lf 8707556838504631844884) (lf 548869)) (node (lf 10920724715757726105608) (lf 1144006673658003496) (lf 10920724715757726105608) (lf 10920724715757726105608)) (node (lf 8412670172896167502018) (lf 8855301941074556616748) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 131407143297191) (lf 939622408) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 9887652997285959254020) (lf 3522869) (lf 108861986488346) (lf 9887652997285959254020)) (node (lf 434227) (lf 102263910301754) (lf 434227) (lf 434227)) (node (lf 7449862223) (lf 9150666030031676768320) (lf 7449862223) (lf 7449862223)) (node (lf 140203907735727) (lf 120952453414920) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 10330428896601853558792) (lf 3375461) (lf 108857020432426) (lf 10330428896601853558792)) (node (lf 1531963) (lf 1026938372113596502) (lf 1531963) (lf 1531963)) (node (lf 118211661586583) (lf 1466380) (lf 118211661586583) (lf 118211661586583)) (node (lf 16443547861) (lf 846761396367736844) (lf 16443547861) (lf 16443547861))) (node (node (lf 14966579355) (lf 1035911486507892760) (lf 999920069864292432) (lf 14966579355)) (node (lf 9298023808194401632412) (lf 9150341751067296202780) (lf 9298023808194401632412) (lf 9298023808194401632412)) (node (lf 69825498701911) (lf 135802974158890) (lf 69825498701911) (lf 69825498701911)) (node (lf 9445872513900345000124) (lf 891794094777597966) (lf 9445872513900345000124) (lf 9445872513900345000124)))) (node (node (node (lf 1597575) (lf 3244303) (lf 103364025614356) (lf 1597575)) (node (lf 90068884532267569981440010) (lf 1026927928967725100) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 8486466157489772093634) (lf 9298185928430976794668) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 15906726115) (lf 84664140283912) (lf 15906726115) (lf 15906726115))) (node (node (lf 7748434236364146507923) (lf 3375425) (lf 140747824168986) (lf 7748434236364146507923)) (node (lf 103916265447589) (lf 963875882702389312) (lf 103916265447589) (lf 103916265447589)) (node (lf 6107603027) (lf 1135024762163822678) (lf 6107603027) (lf 6107603027)) (node (lf 1657386792662171728) (lf 108857020432392) (lf 1657386792662171728) (lf 1657386792662171728))) (node (node (lf 85231410240267290920763402) (lf 3211631) (lf 15972810794) (lf 85231410240267290920763402)) (node (lf 1126004373065261234) (lf 138547794247776) (lf 1126004373065261234) (lf 1126004373065261234)) (node (lf 136353804779672) (lf 417806) (lf 136353804779672) (lf 136353804779672)) (node (lf 17249018101) (lf 103358119886860) (lf 17249018101) (lf 17249018101))) (node (node (lf 105563720745112) (lf 900827138327379996) (lf 9445804943405474496604) (lf 105563720745112)) (node (lf 12953575599) (lf 9371756723147742019612) (lf 12953575599) (lf 12953575599)) (node (lf 9371950412022486253726) (lf 12617441340) (lf 9371950412022486253726) (lf 9371950412022486253726)) (node (lf 9445881521099734106334) (lf 11006148622) (lf 9445881521099734106334) (lf 9445881521099734106334)))) (node (node (node (lf 2483200005) (lf 3244315) (lf 120956211920916) (lf 2483200005)) (node (lf 130304812884133) (lf 1080959577409585198) (lf 130304812884133) (lf 130304812884133)) (node (lf 647179) (lf 9150449850652492824628) (lf 647179) (lf 647179)) (node (lf 13429788193594314407980) (lf 891794094777597960) (lf 13429788193594314407980) (lf 13429788193594314407980))) (node (node (lf 99516339626131) (lf 3195211) (lf 882795692287361060) (lf 99516339626131)) (node (lf 1515699) (lf 954873081494143048) (lf 1515699) (lf 1515699)) (node (lf 64327672045589) (lf 98416222961672) (lf 64327672045589) (lf 64327672045589)) (node (lf 2056437) (lf 1062971565098647560) (lf 2056437) (lf 2056437))) (node (node (lf 33537051025429) (lf 3424633) (lf 140750105870396) (lf 33537051025429)) (node (lf 35738221977629) (lf 1135033559263707238) (lf 35738221977629) (lf 35738221977629)) (node (lf 14832853147) (lf 9933086740) (lf 14832853147) (lf 14832853147)) (node (lf 16846119099) (lf 990899676335603724) (lf 16846119099) (lf 16846119099))) (node (node (lf 88253503491431971867082756) (lf 900827138461597726) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 1441222253865320504) (lf 1080949679992864796) (lf 1441222253865320504) (lf 1441222253865320504)) (node (lf 8634112179769926238370) (lf 16577511494) (lf 8634112179769926238370) (lf 8634112179769926238370)) (node (lf 70926889590897) (lf 13153894414) (lf 70926889590897) (lf 70926889590897)))) (node (node (node (lf 108862792450183) (lf 3506473) (lf 9445471640749164757018) (lf 108862792450183)) (node (lf 12953444521) (lf 1026927929504596020) (lf 12953444521) (lf 12953444521)) (node (lf 1925339) (lf 8855301948771138011194) (lf 1925339) (lf 1925339)) (node (lf 9298240007368015970476) (lf 1153006175592333320) (lf 9298240007368015970476) (lf 9298240007368015970476))) (node (node (lf 2080563219) (lf 3473751) (lf 9445732855025110859812) (lf 2080563219)) (node (lf 8120639541) (lf 1144024265844047944) (lf 8120639541) (lf 8120639541)) (node (lf 14295802005) (lf 2023432) (lf 14295802005) (lf 14295802005)) (node (lf 8121131109) (lf 122052099031052) (lf 8121131109) (lf 8121131109))) (node (node (lf 12684861589) (lf 3539327) (lf 130855037943876) (lf 12684861589)) (node (lf 103916399599773) (lf 6346382606463792283672) (lf 103916399599773) (lf 103916399599773)) (node (lf 12839366271999406669852) (lf 1153057304628690970) (lf 12839366271999406669852) (lf 12839366271999406669852)) (node (lf 141304224768189) (lf 1062970465587003404) (lf 141304224768189) (lf 141304224768189))) (node (node (lf 8412526040113556504708) (lf 878307491728326696) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 811075) (lf 9298023791147809767454) (lf 811075) (lf 811075)) (node (lf 134706081079493) (lf 16577691740) (lf 134706081079493) (lf 134706081079493)) (node (lf 141304224751809) (lf 14764703758) (lf 141304224751809) (lf 141304224751809))))) (node (node (node (node (lf 286739) (lf 3178761) (lf 738671708118220820) (lf 286739)) (node (lf 101166412513444) (lf 878300894926897196) (lf 101166412513444) (lf 101166412513444)) (node (lf 8412670172895966150788) (lf 900814489917128748) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 1108016365720617126) (lf 2818670600) (lf 1108016365720617126) (lf 1108016365720617126))) (node (node (lf 9961593105864873598986) (lf 3473719) (lf 999883785980477466) (lf 9961593105864873598986)) (node (lf 1482931) (lf 1080971125435793466) (lf 1482931) (lf 1482931)) (node (lf 16040714439) (lf 9372062987713613070400) (lf 16040714439) (lf 16040714439)) (node (lf 9372026984762366017742) (lf 130849266024456) (lf 9372026984762366017742) (lf 9372026984762366017742))) (node (node (lf 1261038683667202056) (lf 3359079) (lf 1062958370958917674) (lf 1261038683667202056)) (node (lf 67624059232299) (lf 1135024763170685014) (lf 67624059232299) (lf 67624059232299)) (node (lf 16711868629) (lf 129750358917132) (lf 16711868629) (lf 16711868629)) (node (lf 1040503) (lf 999883785980035084) (lf 1040503) (lf 1040503))) (node (node (lf 122608365592731) (lf 1135014318682636312) (lf 14898937936) (lf 122608365592731)) (node (lf 4362592315) (lf 7379472334386467536924) (lf 4362592315) (lf 4362592315)) (node (lf 69825364451359) (lf 122057803939882) (lf 69825364451359) (lf 69825364451359)) (node (lf 2089087) (lf 1062930883167813646) (lf 2089087) (lf 2089087)))) (node (node (node (lf 1335443) (lf 3358995) (lf 8117450179329202356244) (lf 1335443)) (node (lf 59926403964965) (lf 1116999921515298860) (lf 59926403964965) (lf 59926403964965)) (node (lf 8486466157489704943750) (lf 9372062976718496792620) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 1941613) (lf 107756703039496) (lf 1941613) (lf 1941613))) (node (node (lf 46730922074131) (lf 3547567) (lf 882795691481841700) (lf 46730922074131)) (node (lf 134702322458773) (lf 1026926277485690944) (lf 134702322458773) (lf 134702322458773)) (node (lf 14430150867) (lf 1144046255204073568) (lf 14430150867) (lf 14430150867)) (node (lf 17248952559) (lf 1153030364848504840) (lf 17248952559) (lf 17248952559))) (node (node (lf 85232590957989897410068490) (lf 3441009) (lf 107764756545596) (lf 85232590957989897410068490)) (node (lf 1548349) (lf 1080989264223535204) (lf 1548349) (lf 1548349)) (node (lf 6241869907) (lf 130853897093134) (lf 6241869907) (lf 6241869907)) (node (lf 2056315) (lf 120952453414924) (lf 2056315) (lf 2056315))) (node (node (lf 87650737709102135901454371) (lf 1080949681804935196) (lf 8781713150650979549278) (lf 87650737709102135901454371)) (node (lf 17114325179) (lf 7379562406379015110684) (lf 17114325179) (lf 17114325179)) (node (lf 70925010313297) (lf 13153894451) (lf 70925010313297) (lf 70925010313297)) (node (lf 9408965512754617893054) (lf 5369053198) (lf 9408965512754617893054) (lf 9408965512754617893054)))) (node (node (node (lf 13221666949) (lf 3375389) (lf 8707863083279293595668) (lf 13221666949)) (node (lf 61026049810471) (lf 837768496066019380) (lf 61026049810471) (lf 61026049810471)) (node (lf 12175328519692063621130) (lf 9298059832039456702516) (lf 12175328519692063621130) (lf 12175328519692063621130)) (node (lf 139104396091627) (lf 9932275720) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 117110136348821) (lf 3342667) (lf 8707745998485074772004) (lf 117110136348821)) (node (lf 2023609) (lf 109960491696200) (lf 2023609) (lf 2023609)) (node (lf 12544308434414017740820) (lf 98417296834568) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 2056439) (lf 17180917768) (lf 2056439) (lf 2056439))) (node (node (lf 51131384569883) (lf 3539321) (lf 999906875724660804) (lf 51131384569883)) (node (lf 68723839311901) (lf 1117024658312331376) (lf 68723839311901) (lf 68723839311901)) (node (lf 14698569883) (lf 98416625795098) (lf 14698569883) (lf 14698569883)) (node (lf 68727731888189) (lf 1153029265336860684) (lf 68727731888189) (lf 68727731888189))) (node (node (lf 99517145063587) (lf 107212987695134) (lf 99517145063587) (lf 99517145063587)) (node (lf 17248559295) (lf 9150666010240467468316) (lf 17248559295) (lf 17248559295)) (node (lf 55531981545509) (lf 1466448) (lf 55531981545509) (lf 55531981545509)) (node (lf 70926889525313) (lf 108857020432398) (lf 70926889525313) (lf 70926889525313)))) (node (node (node (lf 9740205143286557491204) (lf 3244331) (lf 84667764391962) (lf 9740205143286557491204)) (node (lf 12953428137) (lf 1116991672963498036) (lf 12953428137) (lf 12953428137)) (node (lf 14832738501) (lf 7822320312737077985344) (lf 14832738501) (lf 14832738501)) (node (lf 62129856929895) (lf 891802890870751240) (lf 62129856929895) (lf 62129856929895))) (node (node (lf 10671562903) (lf 3178845) (lf 882808885621522474) (lf 10671562903)) (node (lf 3825541145) (lf 116561319559252) (lf 3825541145) (lf 3825541145)) (node (lf 134704470204565) (lf 140754065293320) (lf 134704470204565) (lf 134704470204565)) (node (lf 8389566549) (lf 140746078404620) (lf 8389566549) (lf 8389566549))) (node (node (lf 990895282651873428) (lf 783709907374686232) (lf 13288210502) (lf 990895282651873428)) (node (lf 106115557138589) (lf 7379472332187444281368) (lf 106115557138589) (lf 106115557138589)) (node (lf 139103053766869) (lf 1112496871106445348) (lf 139103053766869) (lf 139103053766869)) (node (lf 141304224719085) (lf 1071978764487606284) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 3154452519) (lf 963862688562855976) (lf 3154452519) (lf 3154452519)) (node (lf 1859779) (lf 1134999473396383784) (lf 1859779) (lf 1859779)) (node (lf 1099008066820260036) (lf 14899142750) (lf 1099008066820260036) (lf 1099008066820260036)) (node (lf 1157564759124410560) (lf 1071978764487606286) (lf 1157564759124410560) (lf 1157564759124410560))))) (node (node (node (node (lf 1106053) (lf 3178765) (lf 846758097832984596) (lf 1106053)) (node (lf 58826892337187) (lf 864785690951942188) (lf 58826892337187) (lf 58826892337187)) (node (lf 98530627489893313900199942) (lf 9298113870836938735660) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 7315742819) (lf 5368807432) (lf 7315742819) (lf 7315742819))) (node (node (lf 1812127763) (lf 3391803) (lf 8191345245313766752282) (lf 1812127763)) (node (lf 1482805) (lf 1135014320964337722) (lf 1482805) (lf 1482805)) (node (lf 62128917192783) (lf 9150666034429723279432) (lf 62128917192783) (lf 62128917192783)) (node (lf 9372026984762097385646) (lf 12616957960) (lf 9372026984762097385646) (lf 9372026984762097385646))) (node (node (lf 1253525) (lf 3506535) (lf 655402) (lf 1253525)) (node (lf 67623924883483) (lf 125353654517856) (lf 67623924883483) (lf 67623924883483)) (node (lf 16711868569) (lf 135800021008398) (lf 16711868569) (lf 16711868569)) (node (lf 2089207) (lf 1153006175592333324) (lf 2089207) (lf 2089207))) (node (node (lf 12953313437) (lf 774704902311346204) (lf 15972810832) (lf 12953313437)) (node (lf 4228341807) (lf 9297933718055750565916) (lf 4228341807) (lf 4228341807)) (node (lf 140202699612375) (lf 974890) (lf 140202699612375) (lf 140202699612375)) (node (lf 141304358985967) (lf 84667764260878) (lf 141304358985967) (lf 141304358985967)))) (node (node (node (lf 1089541) (lf 3375385) (lf 108861583835156) (lf 1089541)) (node (lf 33538124849165) (lf 1144021519279570988) (lf 33538124849165) (lf 33538124849165)) (node (lf 44535120453641) (lf 837768493180338228) (lf 44535120453641) (lf 44535120453641)) (node (lf 59930565189677) (lf 114696) (lf 59930565189677) (lf 59930565189677))) (node (node (lf 46732801155093) (lf 3260741) (lf 1062939679261016100) (lf 46732801155093)) (node (lf 9002857884217955877012) (lf 1080969473014235200) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 14698569875) (lf 9298276037806919712880) (lf 14698569875) (lf 14698569875)) (node (lf 958515) (lf 129749620490248) (lf 958515) (lf 958515))) (node (node (lf 120409073901723) (lf 3391859) (lf 12617121852) (lf 120409073901723)) (node (lf 68723839311931) (lf 1135032459752079460) (lf 68723839311931) (lf 68723839311931)) (node (lf 8255168603) (lf 98416223141908) (lf 8255168603) (lf 8255168603)) (node (lf 17114833147) (lf 140746078633996) (lf 17114833147) (lf 17114833147))) (node (node (lf 24741763391523) (lf 1135014318951071772) (lf 140753461313646) (lf 24741763391523)) (node (lf 9371810785588751483038) (lf 8855301932278463594524) (lf 9371810785588751483038) (lf 9371810785588751483038)) (node (lf 6913040483) (lf 1062957276212330564) (lf 6913040483) (lf 6913040483)) (node (lf 70927023841377) (lf 891816085010481166) (lf 70927023841377) (lf 70927023841377)))) (node (node (node (lf 1543577607) (lf 3522847) (lf 140747421515796) (lf 1543577607)) (node (lf 61027123585039) (lf 900818890849321012) (lf 61027123585039) (lf 61027123585039)) (node (lf 1925325) (lf 1116991671688233012) (lf 1925325) (lf 1925325)) (node (lf 132507057823917) (lf 846761396367736840) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 7822230218758660702340) (lf 3260753) (lf 8707755005684329529380) (lf 7822230218758660702340)) (node (lf 1564839) (lf 1035937874786959432) (lf 1564839) (lf 1564839)) (node (lf 14295916693) (lf 5369126920) (lf 14295916693) (lf 14295916693)) (node (lf 2056403) (lf 81365202747404) (lf 2056403) (lf 2056403))) (node (node (lf 51131384569869) (lf 3416479) (lf 8191345268403510935620) (lf 51131384569869)) (node (lf 68723570745373) (lf 1144046256076603504) (lf 68723570745373) (lf 68723570745373)) (node (lf 68725987057755) (lf 135800021450778) (lf 68725987057755) (lf 68725987057755)) (node (lf 68727329366109) (lf 1153030364848504844) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 125905692598437) (lf 1134993976845107230) (lf 125905692598437) (lf 125905692598437)) (node (lf 17248559293) (lf 9372062967922403770396) (lf 17248559293) (lf 17248559293)) (node (lf 64328208785445) (lf 129754385449040) (lf 64328208785445) (lf 64328208785445)) (node (lf 70926620958785) (lf 1062958370958917646) (lf 70926620958785) (lf 70926620958785)))) (node (node (node (lf 106507) (lf 3408175) (lf 8117414153830718210074) (lf 106507)) (node (lf 16174817453) (lf 1144013270727770164) (lf 16174817453) (lf 16174817453)) (node (lf 1695823) (lf 9298113881832055013440) (lf 1695823) (lf 1695823)) (node (lf 69826572574767) (lf 11006148616) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 14429642899) (lf 3342685) (lf 1062952873400696874) (lf 14429642899)) (node (lf 12416622761) (lf 1117009265149542484) (lf 12416622761) (lf 12416622761)) (node (lf 12618104419007622332438) (lf 107764152565772) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 7852433461) (lf 882786895388639244) (lf 7852433461) (lf 7852433461))) (node (node (lf 52228882915343) (lf 878307490654584856) (lf 8707854103567829532742) (lf 52228882915343)) (node (lf 139101174472861) (lf 7822284261949826400280) (lf 139101174472861) (lf 139101174472861)) (node (lf 995415378645057692) (lf 999897534573559844) (lf 995415378645057692) (lf 995415378645057692)) (node (lf 141304224653501) (lf 17180917772) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 15503515811) (lf 1026913083346157608) (lf 15503515811) (lf 15503515811)) (node (lf 55530236715013) (lf 7379508371979579588652) (lf 55530236715013) (lf 55530236715013)) (node (lf 9003074083391570215076) (lf 15972810803) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3162371) (lf 17180917774) (lf 3162371) (lf 3162371)))))) (node (node (node (node (node (lf 90117) (lf 3318163) (lf 693635711844433940) (lf 90117)) (node (lf 22542605918217) (lf 1116999921246863400) (lf 22542605918217) (lf 22542605918217)) (node (lf 125907571875973) (lf 9297996777246626889772) (lf 125907571875973) (lf 125907571875973)) (node (lf 13208400242012121219110) (lf 17181335680) (lf 13208400242012121219110) (lf 13208400242012121219110))) (node (node (lf 1206980094170578948) (lf 3391797) (lf 8117450182627737239578) (lf 1206980094170578948)) (node (lf 1974465) (lf 900827140340645946) (lf 1974465) (lf 1974465)) (node (lf 6375989319) (lf 1135012667535917120) (lf 6375989319) (lf 6375989319)) (node (lf 110621361578709332567638062) (lf 107756703268872) (lf 110621361578709332567638062) (lf 110621361578709332567638062))) (node (node (lf 1253401) (lf 3375457) (lf 13153894442) (lf 1253401)) (node (lf 16711622825) (lf 1144030866671910996) (lf 16711622825) (lf 16711622825)) (node (lf 14967038103) (lf 122053777408012) (lf 14967038103) (lf 14967038103)) (node (lf 16980549861) (lf 1071938082556772364) (lf 16980549861) (lf 16980549861))) (node (node (lf 10551960982613777367054) (lf 83572212629528) (lf 129755660517446) (lf 10551960982613777367054)) (node (lf 7084401006900703232156) (lf 6862945485923151052828) (lf 7084401006900703232156) (lf 7084401006900703232156)) (node (lf 1826911) (lf 103366105989162) (lf 1826911) (lf 1826911)) (node (lf 139104127525053) (lf 81366679191566) (lf 139104127525053) (lf 139104127525053)))) (node (node (node (lf 1138823) (lf 3326221) (lf 7231970434992514236436) (lf 1138823)) (node (lf 90068884478223274941366282) (lf 94564442988588) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 127007083520135) (lf 1116987273641721900) (lf 127007083520135) (lf 127007083520135)) (node (lf 7449960491) (lf 130849265778696) (lf 7449960491) (lf 7449960491))) (node (node (lf 10403111059) (lf 3309885) (lf 8707863086577828479002) (lf 10403111059)) (node (lf 93091568025198314593337380) (lf 900827140743299136) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 1513271053890756686) (lf 9372026969911710318676) (lf 1513271053890756686) (lf 1513271053890756686)) (node (lf 70926084202577) (lf 13153894408) (lf 70926084202577) (lf 70926084202577))) (node (node (lf 50031738724379) (lf 3260781) (lf 1062970465587003434) (lf 50031738724379)) (node (lf 138001394393243) (lf 131954482479200) (lf 138001394393243) (lf 138001394393243)) (node (lf 136353804878024) (lf 12013142030) (lf 136353804878024) (lf 136353804878024)) (node (lf 13872528070710259515448) (lf 999889283538255884) (lf 13872528070710259515448) (lf 13872528070710259515448))) (node (node (lf 12953297049) (lf 864776894858919964) (lf 130856648556636) (lf 12953297049)) (node (lf 8523341855) (lf 810733701276532764) (lf 8523341855) (lf 8523341855)) (node (lf 1144036915530088606) (lf 1112511166368432188) (lf 1144036915530088606) (lf 1144036915530088606)) (node (lf 140204578824415) (lf 90162772344846) (lf 140204578824415) (lf 140204578824415)))) (node (node (node (lf 1409392645) (lf 3522841) (lf 1062930883168305172) (lf 1409392645)) (node (lf 12684992677) (lf 95666840535086) (lf 12684992677) (lf 12684992677)) (node (lf 647235) (lf 7822284277342989189172) (lf 647235) (lf 647235)) (node (lf 68726792429613) (lf 81366679191560) (lf 68726792429613) (lf 68726792429613))) (node (node (lf 83418980840616371656237074) (lf 3227975) (lf 103365099356196) (lf 83418980840616371656237074)) (node (lf 319511) (lf 1135014321366990912) (lf 319511) (lf 319511)) (node (lf 46734814781461) (lf 12012601352) (lf 46734814781461) (lf 46734814781461)) (node (lf 811059) (lf 1071977664975962120) (lf 811059) (lf 811059))) (node (node (lf 8043618172539877081226) (lf 3252619) (lf 8707863105269526151228) (lf 8043618172539877081226)) (node (lf 68723570860077) (lf 1080990367493259366) (lf 68723570860077) (lf 68723570860077)) (node (lf 14967087323) (lf 990890334245060628) (lf 14967087323) (lf 14967087323)) (node (lf 17114816731) (lf 1062952873400696844) (lf 17114816731) (lf 17114816731))) (node (node (lf 55528357437477) (lf 810734803673841694) (lf 55528357437477) (lf 55528357437477)) (node (lf 11806492703664705601592) (lf 954848889352650780) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 15772459235) (lf 13288128563) (lf 15772459235) (lf 15772459235)) (node (lf 70927023743073) (lf 107757508788238) (lf 70927023743073) (lf 70927023743073)))) (node (node (node (lf 4764852231) (lf 3408169) (lf 738675006653104154) (lf 4764852231)) (node (lf 130854635823270) (lf 98962489499700) (lf 130854635823270) (lf 130854635823270)) (node (lf 1695883) (lf 9372026952319524274228) (lf 1695883) (lf 1695883)) (node (lf 9298240007368016167116) (lf 999883785980035080) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 2080579607) (lf 3359063) (lf 1062939679261327396) (lf 2080579607)) (node (lf 4362543157) (lf 1117002671837872200) (lf 4362543157) (lf 4362543157)) (node (lf 16443482325) (lf 417800) (lf 16443482325) (lf 16443482325)) (node (lf 9224480056518695862450) (lf 108856348885004) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 103914386186389) (lf 3408255) (lf 8781650085962545086532) (lf 103914386186389)) (node (lf 106115557187765) (lf 1144050657881211000) (lf 106115557187765) (lf 106115557187765)) (node (lf 68725987057693) (lf 10335739930) (lf 68725987057693) (lf 68725987057693)) (node (lf 114852675792886373586534460) (lf 140746078945292) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 8412526040113757855906) (lf 810740301231980584) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 565315) (lf 7379508364282998194206) (lf 565315) (lf 565315)) (node (lf 130307497681093) (lf 14764703795) (lf 130307497681093) (lf 130307497681093)) (node (lf 141304358969585) (lf 129749620490254) (lf 141304358969585) (lf 141304358969585))))) (node (node (node (node (lf 155655) (lf 3514795) (lf 9445426601454356086804) (lf 155655)) (node (lf 1333096278779019272) (lf 1144021519011135528) (lf 1333096278779019272) (lf 1333096278779019272)) (node (lf 7822338331541218279556) (lf 9150449846254446313516) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 1108016365720846534) (lf 81365202731016) (lf 1108016365720846534) (lf 1108016365720846534))) (node (node (lf 9961448981879698046982) (lf 3359031) (lf 8707755000186771390490) (lf 9961448981879698046982)) (node (lf 483379) (lf 107214866743354) (lf 483379) (lf 483379)) (node (lf 6375989263) (lf 9298239982621621616704) (lf 6375989263) (lf 6375989263)) (node (lf 140203773485231) (lf 122052099260424) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 1261038683667218452) (lf 3391845) (lf 990900775847247914) (lf 1261038683667218452)) (node (lf 34638710399019) (lf 1035945571368353878) (lf 34638710399019) (lf 34638710399019)) (node (lf 122609976533143) (lf 974860) (lf 122609976533143) (lf 122609976533143)) (node (lf 16443547829) (lf 882790193923571724) (lf 16443547829) (lf 16443547829))) (node (node (lf 14966579351) (lf 1080947482781679640) (lf 14764703824) (lf 14966579351)) (node (lf 9298010295745849426076) (lf 6641602571436743295004) (lf 9298010295745849426076) (lf 9298010295745849426076)) (node (lf 53332690001951) (lf 12013142058) (lf 53332690001951) (lf 53332690001951)) (node (lf 9445872513899808129212) (lf 81369229328398) (lf 9445872513899808129212) (lf 9445872513899808129212)))) (node (node (node (lf 1204363) (lf 3260687) (lf 8781496937186935144468) (lf 1204363)) (node (lf 1417261) (lf 1080958477897957420) (lf 1417261) (lf 1417261)) (node (lf 7896134315035445444742) (lf 9150666019036560490540) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 16846266603) (lf 90162369511432) (lf 16846266603) (lf 16846266603))) (node (node (lf 1220629) (lf 3408193) (lf 8781713113267584204826) (lf 1220629)) (node (lf 101716973625493) (lf 105562445185088) (lf 101716973625493) (lf 101716973625493)) (node (lf 5704933395) (lf 9150621006130030886998) (lf 5704933395) (lf 5704933395)) (node (lf 1657395039200723024) (lf 13288128520) (lf 1657395039200723024) (lf 1657395039200723024))) (node (node (lf 85232590831888008332066826) (lf 3285391) (lf 17180917802) (lf 85232590831888008332066826)) (node (lf 9224227824150620029082) (lf 138551552344160) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 136353670561944) (lf 1466382) (lf 136353670561944) (lf 136353670561944)) (node (lf 16712114361) (lf 107756703268876) (lf 16712114361) (lf 16712114361))) (node (node (lf 1335331) (lf 85771235885084) (lf 129757271130206) (lf 1335331)) (node (lf 17114341567) (lf 7084387479601361141788) (lf 17114341567) (lf 17114341567)) (node (lf 53332690051153) (lf 16577429564) (lf 53332690051153) (lf 53332690051153)) (node (lf 9445881521099734106302) (lf 103358119886862) (lf 9445881521099734106302) (lf 9445881521099734106302)))) (node (node (node (lf 4630683653) (lf 3277083) (lf 8707854076080038838292) (lf 4630683653)) (node (lf 129754989961380) (lf 1080971124630487086) (lf 129754989961380) (lf 129754989961380)) (node (lf 745539) (lf 9298023803242437673012) (lf 745539) (lf 745539)) (node (lf 13429788191944845590572) (lf 81369229328392) (lf 13429788191944845590572) (lf 13429788191944845590572))) (node (node (lf 99516339658901) (lf 3244363) (lf 8117450188125295378468) (lf 99516339658901)) (node (lf 1564857) (lf 954873085252239432) (lf 1564857) (lf 1564857)) (node (lf 64327135043605) (lf 135799618306056) (lf 64327135043605) (lf 64327135043605)) (node (lf 2007267) (lf 1153043558988234760) (lf 2007267) (lf 2007267))) (node (node (lf 51129237069845) (lf 3449251) (lf 8781713131959281877052) (lf 51129237069845)) (node (lf 68723839311925) (lf 1135033563021803622) (lf 68723839311925) (lf 68723839311925)) (node (lf 14967070931) (lf 16577101844) (lf 14967070931) (lf 14967070931)) (node (lf 9372081034554964132026) (lf 999906875724562444) (lf 9372081034554964132026) (lf 9372081034554964132026))) (node (node (lf 88255274378863047984037892) (lf 954849991749959710) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 1441222253865304120) (lf 1116978477548699676) (lf 1441222253865304120) (lf 1441222253865304120)) (node (lf 1876069) (lf 1112518863621029958) (lf 1876069) (lf 1876069)) (node (lf 70926889590881) (lf 1062957271447273486) (lf 70926889590881) (lf 70926889590881)))) (node (node (node (lf 22541666164743) (lf 3522857) (lf 846761396367867930) (lf 22541666164743)) (node (lf 1433769) (lf 1035926879670681652) (lf 1433769) (lf 1433769)) (node (lf 1794187) (lf 9298023806540972556346) (lf 1794187) (lf 1794187)) (node (lf 9298226494919463764140) (lf 90162772344840) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 5838659603) (lf 3490135) (lf 129753378816036) (lf 5838659603)) (node (lf 4362543145) (lf 1144024269602144328) (lf 4362543145) (lf 4362543145)) (node (lf 16443416725) (lf 135805524606984) (lf 16443416725) (lf 16443416725)) (node (lf 8121131093) (lf 114700) (lf 8121131093) (lf 8121131093))) (node (node (lf 14832345237) (lf 13087014923) (lf 140750642741316) (lf 14832345237)) (node (lf 139100906021037) (lf 6641530511643681980440) (lf 139100906021037) (lf 139100906021037)) (node (lf 12839492374438441861148) (lf 98417296883748) (lf 12839492374438441861148) (lf 12839492374438441861148)) (node (lf 139105067180253) (lf 1153042459476590604) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 8412526040113757855876) (lf 900812293779554344) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 1614019) (lf 1080950779504492574) (lf 1614019) (lf 1614019)) (node (lf 134706081079461) (lf 1153057309057876060) (lf 134706081079461) (lf 134706081079461)) (node (lf 141303956250817) (lf 1062970465587003406) (lf 141303956250817) (lf 141303956250817))))) (node (node (node (node (lf 548883) (lf 3211529) (lf 8117306064141126238228) (lf 548883)) (node (lf 25841543503907) (lf 837764098019508268) (lf 25841543503907) (lf 25841543503907)) (node (lf 1630279) (lf 8855337969871575646252) (lf 1630279) (lf 1630279)) (node (lf 9076870067985174806694) (lf 103358119641096) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 1204243) (lf 3506487) (lf 10335420442) (lf 1204243)) (node (lf 1532083) (lf 1116994971498381370) (lf 1532083) (lf 1532083)) (node (lf 16040845519) (lf 9372081002112122585152) (lf 16040845519) (lf 16040845519)) (node (lf 9372026984762366017710) (lf 140746078633992) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 10268893333) (lf 3408231) (lf 1071965570347876394) (lf 10268893333)) (node (lf 67624059232283) (lf 1135024766928781398) (lf 67624059232283) (lf 67624059232283)) (node (lf 14430150809) (lf 135805524606988) (lf 14430150809) (lf 14430150809)) (node (lf 974951) (lf 10334978060) (lf 974951) (lf 974951))) (node (node (lf 999903581552459926) (lf 1143997877564981272) (lf 1062971565098647632) (lf 999903581552459926)) (node (lf 4362592303) (lf 7822194192156302082076) (lf 4362592303) (lf 4362592303)) (node (lf 69825364418591) (lf 135804584968234) (lf 69825364418591) (lf 69825364418591)) (node (lf 70927023726687) (lf 738675003700232206) (lf 70927023726687) (lf 70927023726687)))) (node (node (node (lf 1597587) (lf 3391763) (lf 107762072190996) (lf 1597587)) (node (lf 33538124898317) (lf 1135001673426501676) (lf 33538124898317) (lf 33538124898317)) (node (lf 1646665) (lf 1080959575597514798) (lf 1646665) (lf 1646665)) (node (lf 62129722712165) (lf 108856348885000) (lf 62129722712165) (lf 62129722712165))) (node (node (lf 46731190509587) (lf 3178821) (lf 891802890870800420) (lf 46731190509587)) (node (lf 9002857885867424759972) (lf 1026927930309902400) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 14698586323) (lf 1135043453861691488) (lf 14698586323) (lf 14698586323)) (node (lf 17248952557) (lf 120952453726216) (lf 17248952557) (lf 17248952557))) (node (node (lf 102815008792731) (lf 3457393) (lf 8707746011679214305340) (lf 102815008792731)) (node (lf 35738222026805) (lf 1080989267981631588) (lf 35738222026805) (lf 35738222026805)) (node (lf 8255152219) (lf 140749501890574) (lf 8255152219) (lf 8255152219)) (node (lf 8523849851) (lf 122052099260428) (lf 8523849851) (lf 8523849851))) (node (node (lf 11208532131) (lf 1080971123422527516) (lf 9445804944504986124382) (lf 11208532131)) (node (lf 12819226783) (lf 7822284264148849655836) (lf 12819226783) (lf 12819226783)) (node (lf 1585337444088922204) (lf 13154803780) (lf 1585337444088922204) (lf 1585337444088922204)) (node (lf 2105473) (lf 344078) (lf 2105473) (lf 2105473)))) (node (node (node (lf 13221798021) (lf 3359007) (lf 9445732846229017837588) (lf 13221798021)) (node (lf 34637770743823) (lf 878304193998700596) (lf 34637770743823) (lf 34637770743823)) (node (lf 1695949) (lf 9371846808334429126708) (lf 1695949) (lf 1695949)) (node (lf 139104127639781) (lf 1062930883167813640) (lf 139104127639781) (lf 139104127639781))) (node (node (lf 6641530511650192507012) (lf 3178833) (lf 8117459195324550135844) (lf 6641530511650192507012)) (node (lf 1564851) (lf 109964249792584) (lf 1564851) (lf 1564851)) (node (lf 12544308438262509764628) (lf 3422896136) (lf 12544308438262509764628) (lf 12544308438262509764628)) (node (lf 2023635) (lf 1071986461069115400) (lf 2023635) (lf 2023635))) (node (node (lf 33537050976269) (lf 3187075) (lf 13153992772) (lf 33537050976269)) (node (lf 33538661785629) (lf 1117024662070427760) (lf 33538661785629) (lf 33538661785629)) (node (lf 16846119067) (lf 846775146571595802) (lf 16846119067) (lf 16846119067)) (node (lf 70926889492573) (lf 990900775847247884) (lf 70926889492573) (lf 70926889492573))) (node (node (lf 125905424130211) (lf 1026907585788018718) (lf 125905424130211) (lf 125905424130211)) (node (lf 12953559225) (lf 9298239962830412316700) (lf 12953559225) (lf 12953559225)) (node (lf 64328745918533) (lf 974928) (lf 64328745918533) (lf 64328745918533)) (node (lf 70926889394241) (lf 990900775847247886) (lf 70926889394241) (lf 70926889394241)))) (node (node (node (lf 9740205152082650513412) (lf 3309867) (lf 10335109146) (lf 9740205152082650513412)) (node (lf 1417385) (lf 1116999922052169780) (lf 1417385) (lf 1417385)) (node (lf 15906480325) (lf 900825485033406528) (lf 15906480325) (lf 15906480325)) (node (lf 62129856929839) (lf 90165322481672) (lf 62129856929839) (lf 62129856929839))) (node (node (lf 10268893319) (lf 3195229) (lf 891816085010481194) (lf 10268893319)) (node (lf 8120639529) (lf 1026937272601968724) (lf 8120639529) (lf 8120639529)) (node (lf 9003002017000365523092) (lf 98417296834572) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 8389566517) (lf 693635708220506124) (lf 8389566517) (lf 8389566517))) (node (node (lf 1302559) (lf 810731505138958360) (lf 1062958370958999622) (lf 1302559)) (node (lf 139101174472885) (lf 7084360455804573614104) (lf 139101174472885) (lf 139101174472885)) (node (lf 139103053717661) (lf 98417297195044) (lf 139103053717661) (lf 139103053717661)) (node (lf 141304224719069) (lf 1153043558988234764) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 6912548903) (lf 92368305651752) (lf 6912548903) (lf 6912548903)) (node (lf 1613893) (lf 1144006672785342504) (lf 1613893) (lf 1613893)) (node (lf 1099008066820260004) (lf 15838576691) (lf 1099008066820260004) (lf 1099008066820260004)) (node (lf 1157564759124345024) (lf 1153043558988234766) (lf 1157564759124345024) (lf 1157564759124345024))))) (node (node (node (node (lf 1138821) (lf 3195149) (lf 882786895388819476) (lf 1138821)) (node (lf 58827831877675) (lf 878307491996762156) (lf 58827831877675) (lf 58827831877675)) (node (lf 98531217785703672605851654) (lf 963864884700430380) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 8255283307) (lf 120952453169160) (lf 8255283307) (lf 8255283307))) (node (node (lf 82814444134824463330082835) (lf 3522875) (lf 120956614574106) (lf 82814444134824463330082835)) (node (lf 33538930286613) (lf 1144016569262653498) (lf 33538930286613) (lf 33538930286613)) (node (lf 62128917192777) (lf 9298239987019668127816) (lf 62128917192777) (lf 62128917192777)) (node (lf 9372022478413690945710) (lf 1062952873400696840) (lf 9372022478413690945710) (lf 9372022478413690945710))) (node (node (lf 1515673) (lf 3539303) (lf 129749620490282) (lf 1515673)) (node (lf 94905178124558541550665770) (lf 125357412614240) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 16711852233) (lf 98417296834574) (lf 16711852233) (lf 16711852233)) (node (lf 2023655) (lf 846766893925957644) (lf 2023655) (lf 2023655))) (node (node (lf 1302681) (lf 878296495806578716) (lf 17180917840) (lf 1302681)) (node (lf 4228341791) (lf 6641611578635998052380) (lf 4228341791) (lf 4228341791)) (node (lf 140202699612319) (lf 2023466) (lf 140202699612319) (lf 140202699612319)) (node (lf 141304358985951) (lf 990876586591076366) (lf 141304358985951) (lf 141304358985951)))) (node (node (node (lf 872488965) (lf 3408153) (lf 8781541973183208931348) (lf 872488965)) (node (lf 59927477723173) (lf 810743599766863918) (lf 59927477723173) (lf 59927477723173)) (node (lf 44535120437257) (lf 8412553066105004310580) (lf 44535120437257) (lf 44535120437257)) (node (lf 68726792478765) (lf 129749619949576) (lf 68726792478765) (lf 68726792478765))) (node (node (lf 46732801187861) (lf 3293509) (lf 1071946878649974820) (lf 46732801187861)) (node (lf 516153) (lf 1080971125838446656) (lf 516153) (lf 516153)) (node (lf 8043744303020015894674) (lf 9372063014101892137072) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 974931) (lf 140746078945288) (lf 974931) (lf 974931))) (node (node (lf 6862900449933387776138) (lf 3424627) (lf 1062952873400860732) (lf 6862900449933387776138)) (node (lf 33539064504365) (lf 1135032463510175844) (lf 33539064504365) (lf 33539064504365)) (node (lf 6376087579) (lf 891811142442729492) (lf 6376087579) (lf 6376087579)) (node (lf 16980599019) (lf 882808885621522444) (lf 16980599019) (lf 16980599019))) (node (node (lf 29139809902627) (lf 1144000076588236828) (lf 29139809902627) (lf 29139809902627)) (node (lf 1581121) (lf 9150449837458353291292) (lf 1581121) (lf 1581121)) (node (lf 7181475939) (lf 1112519962998456388) (lf 7181475939) (lf 7181475939)) (node (lf 70927023841345) (lf 990895278289027086) (lf 70927023841345) (lf 70927023841345)))) (node (node (node (lf 2617319431) (lf 3359011) (lf 8781713109969049321492) (lf 2617319431)) (node (lf 11142328850567594852390) (lf 900827139937992756) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 1679499) (lf 1135006070466150452) (lf 1679499) (lf 1679499)) (node (lf 139104396091597) (lf 882790193923571720) (lf 139104396091597) (lf 139104396091597))) (node (node (lf 7822230220957683957892) (lf 3293521) (lf 8781541981979301953572) (lf 7822230220957683957892)) (node (lf 1564823) (lf 1035937878545055816) (lf 1564823) (lf 1564823)) (node (lf 121510330785989) (lf 12013142024) (lf 121510330785989) (lf 121510330785989)) (node (lf 2056371) (lf 84664140283916) (lf 2056371) (lf 2056371))) (node (node (lf 10478164998020038606868) (lf 3441021) (lf 120959433146436) (lf 10478164998020038606868)) (node (lf 95507501207548606221221916) (lf 1144046259834699888) (lf 95507501207548606221221916) (lf 95507501207548606221221916)) (node (lf 53332555816989) (lf 990890334647713818) (lf 53332555816989) (lf 53332555816989)) (node (lf 68726792364093) (lf 120952453726220) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 125906229469349) (lf 1144021518340046878) (lf 125906229469349) (lf 125906229469349)) (node (lf 1581241) (lf 9372080982320913285148) (lf 1581241) (lf 1581241)) (node (lf 13134604257418382426180) (lf 129750358917200) (lf 13134604257418382426180) (lf 13134604257418382426180)) (node (lf 70926084087873) (lf 1071965570347876366) (lf 70926084087873) (lf 70926084087873)))) (node (node (node (lf 122891) (lf 3440943) (lf 103364428267546) (lf 122891)) (node (lf 1974445) (lf 1144021519816441908) (lf 1974445) (lf 1974445)) (node (lf 5436465223) (lf 9371900858127027437632) (lf 5436465223) (lf 5436465223)) (node (lf 61030076833839) (lf 1062939679260966920) (lf 61030076833839) (lf 61030076833839))) (node (node (lf 10671546503) (lf 3162463) (lf 1071960072789655594) (lf 10671546503)) (node (lf 12416622745) (lf 1117009268907638868) (lf 12416622745) (lf 12416622745)) (node (lf 12618104422856248573974) (lf 135802839924748) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 16980582645) (lf 81369229328396) (lf 16980582645) (lf 16980582645))) (node (node (lf 52228882882575) (lf 900803497686532120) (lf 8781641079862801956934) (lf 52228882882575)) (node (lf 103915996946589) (lf 9298023787849274884120) (lf 103915996946589) (lf 103915996946589)) (node (lf 1135028616763703452) (lf 11006271524) (lf 1135028616763703452) (lf 1135028616763703452)) (node (lf 141304224522429) (lf 1071986461069115404) (lf 141304224522429) (lf 141304224522429))) (node (node (lf 15503581351) (lf 1035920282600914984) (lf 15503581351) (lf 15503581351)) (node (lf 11953868501719538221060) (lf 810742497369554988) (lf 11953868501719538221060) (lf 11953868501719538221060)) (node (lf 1099008066820014244) (lf 15973376110) (lf 1099008066820014244) (lf 1099008066820014244)) (node (lf 3195139) (lf 1153052355081388046) (lf 3195139) (lf 3195139)))))) (node (node (node (node (node (lf 155653) (lf 3326211) (lf 8117261028144852451348) (lf 155653)) (node (lf 31338833158153) (lf 1134999474403246120) (lf 31338833158153) (lf 31338833158153)) (node (lf 125908377247941) (lf 7379562415175108132908) (lf 125908377247941) (lf 125908377247941)) (node (lf 13208400238163494748198) (lf 17180917879) (lf 13208400238163494748198) (lf 13208400238163494748198))) (node (node (lf 1206988890263601156) (lf 3473717) (lf 107762474844186) (lf 1206988890263601156)) (node (lf 1080969475363537064) (lf 954865384912748602) (lf 1080969475363537064) (lf 1080969475363537064)) (node (lf 7449731143) (lf 1144019866924875840) (lf 7449731143) (lf 7449731143)) (node (lf 140203907735783) (lf 108856349114376) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 13745439023113) (lf 3490145) (lf 1062957271447273514) (lf 13745439023113)) (node (lf 16711622809) (lf 117657073090646) (lf 16711622809) (lf 16711622809)) (node (lf 14430036119) (lf 135804584968204) (lf 14430036119) (lf 14430036119)) (node (lf 16980549845) (lf 1153002877057400844) (lf 16980549845) (lf 16980549845))) (node (node (lf 10671579287) (lf 107212585041944) (lf 130855172161606) (lf 10671579287)) (node (lf 9298023808194401697964) (lf 7084306414808068325404) (lf 9298023808194401697964) (lf 9298023808194401697964)) (node (lf 53332690034775) (lf 135802302988330) (lf 53332690034775) (lf 53332690034775)) (node (lf 9445872513900345131228) (lf 846758097832804366) (lf 9445872513900345131228) (lf 9445872513900345131228)))) (node (node (node (lf 1204359) (lf 3162383) (lf 7305757411287486660628) (lf 1204359)) (node (lf 90068884532267570048622602) (lf 107213927219244) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 127008023109831) (lf 1135001672419639340) (lf 127008023109831) (lf 127008023109831)) (node (lf 8255266859) (lf 140746078388232) (lf 8255266859) (lf 8255266859))) (node (node (lf 14161207443) (lf 3211583) (lf 129752707727386) (lf 14161207443)) (node (lf 93091568025198314593337364) (lf 954868683447631936) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 1513271053890756680) (lf 9372081013107238862932) (lf 1513271053890756680) (lf 1513271053890756680)) (node (lf 70926084186193) (lf 1062957271447273480) (lf 70926084186193) (lf 70926084186193))) (node (node (lf 50031738740763) (lf 3309933) (lf 14898937898) (lf 50031738740763)) (node (lf 138001528610971) (lf 136348770959456) (lf 138001528610971) (lf 138001528610971)) (node (lf 117661972889752) (lf 120958292295694) (lf 117661972889752) (lf 117661972889752)) (node (lf 1693419988264583224) (lf 11006148620) (lf 1693419988264583224) (lf 1693419988264583224))) (node (node (lf 1581213) (lf 878307490923020316) (lf 140752253354076) (lf 1581213)) (node (lf 96114251527134608856825886) (lf 9150395794262824747036) (lf 96114251527134608856825886) (lf 96114251527134608856825886)) (node (lf 1144036915530023070) (lf 12616958003) (lf 1144036915530023070) (lf 1144036915530023070)) (node (lf 140204578824383) (lf 846766893925957646) (lf 140204578824383) (lf 140204578824383)))) (node (node (node (lf 2483134469) (lf 3162395) (lf 1153002877057892372) (lf 2483134469)) (node (lf 15906218149) (lf 107214061436974) (lf 15906218149) (lf 15906218149)) (node (lf 745551) (lf 864790090944610356) (lf 745551) (lf 745551)) (node (lf 13429788193594314408036) (lf 846758097832804360) (lf 13429788193594314408036) (lf 13429788193594314408036))) (node (node (lf 83418980840616371454885892) (lf 3424585) (lf 8707709969688055742500) (lf 83418980840616371454885892)) (node (lf 974871) (lf 1144019867797536832) (lf 974871) (lf 974871)) (node (lf 64327672045637) (lf 16576004104) (lf 64327672045637) (lf 64327672045637)) (node (lf 679987) (lf 1153042459476590600) (lf 679987) (lf 679987))) (node (node (lf 1286173) (lf 3375481) (lf 129754989428796) (lf 1286173)) (node (lf 68723570860061) (lf 1117019160754192486) (lf 68723570860061) (lf 68723570860061)) (node (lf 14832853203) (lf 999897533499818004) (lf 14832853203) (lf 14832853203)) (node (lf 17114816699) (lf 1071960072789655564) (lf 17114816699) (lf 17114816699))) (node (node (lf 55528894308389) (lf 864777999202385950) (lf 55528894308389) (lf 55528894308389)) (node (lf 11806492703664705601592) (lf 8855392004271011168284) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 15772475619) (lf 13289021510) (lf 15772475619) (lf 15772475619)) (node (lf 70927023743041) (lf 990899676335603726) (lf 70927023743041) (lf 70927023743041)))) (node (node (node (lf 13355901063) (lf 3424553) (lf 90170288537626) (lf 13355901063)) (node (lf 12953444525) (lf 107214464090164) (lf 12953444525) (lf 12953444525)) (node (lf 1794243) (lf 9372062981116543303732) (lf 1794243) (lf 1794243)) (node (lf 9298240007368016167084) (lf 10334978056) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 1677910023) (lf 3408215) (lf 120957285662756) (lf 1677910023)) (node (lf 3825639465) (lf 1135017066589290568) (lf 3825639465) (lf 3825639465)) (node (lf 14832803989) (lf 1466376) (lf 14832803989) (lf 14832803989)) (node (lf 2007157) (lf 5368823820) (lf 2007157) (lf 2007157))) (node (node (lf 121506572230805) (lf 3441023) (lf 9445732872617296904260) (lf 121506572230805)) (node (lf 139101174472891) (lf 1144052853146370172) (lf 139101174472891) (lf 139101174472891)) (node (lf 68725718556701) (lf 1112518860668239898) (lf 68725718556701) (lf 68725718556701)) (node (lf 141304224768237) (lf 999920069864292364) (lf 141304224768237) (lf 141304224768237))) (node (node (lf 8412490009117514285188) (lf 837761898996252712) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 581699) (lf 8855247890182446678046) (lf 581699) (lf 581699)) (node (lf 130307497681061) (lf 14765416540) (lf 130307497681061) (lf 130307497681061)) (node (lf 141304358969537) (lf 140746078945294) (lf 141304358969537) (lf 141304358969537))))) (node (node (node (node (lf 286727) (lf 3547567) (lf 6936714443421567451156) (lf 286727)) (node (lf 11342766245) (lf 878297596391964716) (lf 11342766245) (lf 11342766245)) (node (lf 8412634141899923931268) (lf 9298023798844391161900) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1108016365720846502) (lf 84664140267528) (lf 1108016365720846502) (lf 1108016365720846502))) (node (node (lf 9961593097067773902854) (lf 3408183) (lf 8781541976481743814682) (lf 9961593097067773902854)) (node (lf 417827) (lf 1035930178205564986) (lf 417827) (lf 417827)) (node (lf 7449731087) (lf 9372026958916594040896) (lf 7449731087) (lf 7449731087)) (node (lf 140203773452463) (lf 344072) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 10330428896601853558792) (lf 3457381) (lf 999907975236206634) (lf 10330428896601853558792)) (node (lf 34638710399003) (lf 1080981567642140758) (lf 34638710399003) (lf 34638710399003)) (node (lf 9076798001593970114710) (lf 2023436) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 16443416757) (lf 84667764260876) (lf 16443416757) (lf 16443416757))) (node (node (lf 14966841503) (lf 1116976279800709144) (lf 1062970465587003472) (lf 14966841503)) (node (lf 9298023808193998979228) (lf 6862963500321660567580) (lf 9298023808193998979228) (lf 9298023808193998979228)) (node (lf 69825498701855) (lf 120958292295722) (lf 69825498701855) (lf 69825498701855)) (node (lf 9335178535360133824700) (lf 990873288056143886) (lf 9335178535360133824700) (lf 9335178535360133824700)))) (node (node (node (lf 1335435) (lf 3293455) (lf 7305793440084505690132) (lf 1335435)) (node (lf 33538124898341) (lf 1080971124496269356) (lf 33538124898341) (lf 33538124898341)) (node (lf 8486430125394151096454) (lf 9298239971626505338924) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 16040943843) (lf 2818686984) (lf 16040943843) (lf 16040943843))) (node (node (lf 15944596496403) (lf 3440961) (lf 9445795899922336022554) (lf 15944596496403)) (node (lf 103915996881045) (lf 105559559266368) (lf 103915996881045) (lf 103915996881045)) (node (lf 6107619411) (lf 1117024657037197408) (lf 6107619411) (lf 6107619411)) (node (lf 141303419363565) (lf 1062958370958917640) (lf 141303419363565) (lf 141303419363565))) (node (node (lf 85232590957989897477251082) (lf 3309935) (lf 7305793462074738245692) (lf 85232590957989897477251082)) (node (lf 1126003273486450842) (lf 139647305891936) (lf 1126003273486450842) (lf 1126003273486450842)) (node (lf 1794139) (lf 974862) (lf 1794139) (lf 1794139)) (node (lf 17249018041) (lf 108856349114380) (lf 17249018041) (lf 17249018041))) (node (node (lf 2885984291) (lf 85768349966364) (lf 130856782774366) (lf 2885984291)) (node (lf 12819325103) (lf 7822257242551085383708) (lf 12819325103) (lf 12819325103)) (node (lf 70925010329693) (lf 107764152664132) (lf 70925010329693) (lf 70925010329693)) (node (lf 9445881521099733975230) (lf 107756703268878) (lf 9445881521099733975230) (lf 9445881521099733975230)))) (node (node (node (lf 4630814725) (lf 3293467) (lf 9445723839029763080212) (lf 4630814725)) (node (lf 1433647) (lf 1116988374428614702) (lf 1433647) (lf 1433647)) (node (lf 876611) (lf 7822320306140008218676) (lf 876611) (lf 876611)) (node (lf 13429788193594314358828) (lf 990873288056143880) (lf 13429788193594314358828) (lf 13429788193594314358828))) (node (node (lf 117108525703317) (lf 3260747) (lf 8191237164420267802660) (lf 117108525703317)) (node (lf 1515687) (lf 963880280748900424) (lf 1515687) (lf 1515687)) (node (lf 12544308438262509879364) (lf 84665818103816) (lf 12544308438262509879364) (lf 12544308438262509879364)) (node (lf 2007251) (lf 15838576648) (lf 2007251) (lf 2007251))) (node (node (lf 33537051025421) (lf 3473785) (lf 108864805060676) (lf 33537051025421)) (node (lf 35738221912093) (lf 1144040758518464614) (lf 35738221912093) (lf 35738221912093)) (node (lf 16846151899) (lf 1153057304226037780) (lf 16846151899) (lf 16846151899)) (node (lf 2072701) (lf 13153894412) (lf 2072701) (lf 2072701))) (node (node (lf 88255274414894044026257412) (lf 963877533244899358) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 1581247) (lf 1134992876326617116) (lf 1581247) (lf 1581247)) (node (lf 59930162520133) (lf 135804584968272) (lf 59930162520133) (lf 59930162520133)) (node (lf 70926889590849) (lf 1071964470836232206) (lf 70926889590849) (lf 70926889590849)))) (node (node (node (lf 40134926082057) (lf 3162411) (lf 882790193923702810) (lf 40134926082057)) (node (lf 1581231) (lf 1080962875944468532) (lf 1581231) (lf 1581231)) (node (lf 1925259) (lf 1080966172667281466) (lf 1925259) (lf 1925259)) (node (lf 9298240007367613317292) (lf 846766893925957640) (lf 9298240007367613317292) (lf 9298240007367613317292))) (node (node (lf 5838725143) (lf 3539287) (lf 130852890460196) (lf 5838725143)) (node (lf 4362543129) (lf 963886877818667092) (lf 4362543129) (lf 4362543129)) (node (lf 134705007206597) (lf 130853897093128) (lf 134705007206597) (lf 134705007206597)) (node (lf 8121131061) (lf 129749619949580) (lf 8121131061) (lf 8121131061))) (node (node (lf 14832607389) (lf 756688309610414104) (lf 990900775847329862) (lf 14832607389)) (node (lf 139100906021021) (lf 6862891440528599253016) (lf 139100906021021) (lf 139100906021021)) (node (lf 12839492372788973043740) (lf 846775147242684452) (lf 12839492372788973043740) (lf 12839492372788973043740)) (node (lf 139105067180221) (lf 14898937868) (lf 139105067180221) (lf 139105067180221))) (node (node (lf 1368103) (lf 900827139132686376) (lf 1368103) (lf 1368103)) (node (lf 1630403) (lf 1134993975838244894) (lf 1630403) (lf 1630403)) (node (lf 130307497435301) (lf 14898937907) (lf 130307497435301) (lf 130307497435301)) (node (lf 1157564759124410608) (lf 1071977664975962126) (lf 1157564759124410608) (lf 1157564759124410608))))) (node (node (node (node (lf 548899) (lf 3227913) (lf 90169885884436) (lf 548899)) (node (lf 32438747504683) (lf 878304193461829676) (lf 32438747504683) (lf 32438747504683)) (node (lf 56630687899719) (lf 7896161321232462676012) (lf 56630687899719) (lf 56630687899719)) (node (lf 1925227) (lf 107756703023112) (lf 1925227) (lf 1925227))) (node (node (lf 1543675923) (lf 3522871) (lf 1062934181703188506) (lf 1543675923)) (node (lf 1466531) (lf 1116999922454822970) (lf 1466531) (lf 1466531)) (node (lf 53331750412361) (lf 1080973869248675912) (lf 53331750412361) (lf 53331750412361)) (node (lf 8855513644349823500462) (lf 882808885621522440) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 1253527) (lf 3424615) (lf 120952453726250) (lf 1253527)) (node (lf 34638576050203) (lf 1144031962425442390) (lf 34638576050203) (lf 34638576050203)) (node (lf 16711868617) (lf 140754065293324) (lf 16711868617) (lf 16711868617)) (node (lf 974935) (lf 1062934181702746124) (lf 974935) (lf 974935))) (node (node (lf 10671595673) (lf 756690508633669660) (lf 1153043558988234832) (lf 10671595673)) (node (lf 4362592287) (lf 774704904257503260) (lf 4362592287) (lf 4362592287)) (node (lf 105785658228184424664186958) (lf 417834) (lf 105785658228184424664186958) (lf 105785658228184424664186958)) (node (lf 115457138711704186634747966) (lf 882790193923571726) (lf 115457138711704186634747966) (lf 115457138711704186634747966)))) (node (node (node (lf 1597603) (lf 3227925) (lf 8707745989688981749780) (lf 1597603)) (node (lf 59927477723179) (lf 1135014320024813612) (lf 59927477723179) (lf 59927477723179)) (node (lf 44535120453701) (lf 9372026949020989390894) (lf 44535120453701) (lf 44535120453701)) (node (lf 68727060930667) (lf 5368823816) (lf 68727060930667) (lf 68727060930667))) (node (node (lf 29139004497941) (lf 3195205) (lf 90165322530852) (lf 29139004497941)) (node (lf 9002857885867424759956) (lf 1035933476740448320) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 14698602707) (lf 1144050653250650208) (lf 14698602707) (lf 14698602707)) (node (lf 140753663541484) (lf 122052099571720) (lf 140753663541484) (lf 140753663541484))) (node (node (lf 102814874558611) (lf 3482023) (lf 9445615774628938547260) (lf 102814874558611)) (node (lf 35738222026797) (lf 1117018061242564708) (lf 35738222026797) (lf 35738222026797)) (node (lf 6241869851) (lf 806229005626982420) (lf 6241869851) (lf 6241869851)) (node (lf 8389615675) (lf 344076) (lf 8389615675) (lf 8389615675))) (node (node (lf 15235063971) (lf 1116978478823964700) (lf 130857722298476) (lf 15235063971)) (node (lf 17114325167) (lf 864776896805077020) (lf 17114325167) (lf 17114325167)) (node (lf 1585337444088922192) (lf 13154312260) (lf 1585337444088922192) (lf 1585337444088922192)) (node (lf 70927023841401) (lf 130849266024462) (lf 70927023841401) (lf 70927023841401)))) (node (node (node (lf 1105927) (lf 3440927) (lf 129752305074196) (lf 1105927)) (node (lf 61026049810447) (lf 864790093830291508) (lf 61026049810447) (lf 61026049810447)) (node (lf 1679555) (lf 8855392017465150701620) (lf 1679555) (lf 1679555)) (node (lf 139104396091621) (lf 1071938082556772360) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 7822122132367603810436) (lf 3211601) (lf 8191246171619522560036) (lf 7822122132367603810436)) (node (lf 1466535) (lf 1026930675532202056) (lf 1466535) (lf 1466535)) (node (lf 14832804051) (lf 12012830728) (lf 14832804051) (lf 14832804051)) (node (lf 2023603) (lf 1153051255569743880) (lf 2023603) (lf 2023603))) (node (node (lf 51129237020685) (lf 3219847) (lf 1071964470836330564) (lf 51129237020685)) (node (lf 68723570810925) (lf 1135039056821846128) (lf 68723570810925) (lf 68723570810925)) (node (lf 1810525) (lf 882803943590625306) (lf 1810525) (lf 1810525)) (node (lf 70926889492541) (lf 13288128524) (lf 70926889492541) (lf 70926889492541))) (node (node (lf 125906229436579) (lf 1035914785042776094) (lf 125906229436579) (lf 125906229436579)) (node (lf 1581245) (lf 9372026939125384740892) (lf 1581245) (lf 1581245)) (node (lf 64328745918501) (lf 2023504) (lf 64328745918501) (lf 64328745918501)) (node (lf 70926621089889) (lf 999907975236206606) (lf 70926621089889) (lf 70926621089889)))) (node (node (node (lf 9740205152083657170950) (lf 3326251) (lf 1062934181702877210) (lf 9740205152083657170950)) (node (lf 16174653609) (lf 1135006071473012788) (lf 16174653609) (lf 16174653609)) (node (lf 15906611405) (lf 8855337980866691924032) (lf 15906611405) (lf 15906611405)) (node (lf 69826572574823) (lf 990882084149297160) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 14429659287) (lf 3277149) (lf 990895278289027114) (lf 14429659287)) (node (lf 8120639513) (lf 1035944471856726100) (lf 8120639513) (lf 8120639513)) (node (lf 1761367) (lf 16576233484) (lf 1761367) (lf 1761367)) (node (lf 7852564565) (lf 738671705165299724) (lf 7852564565) (lf 7852564565))) (node (node (lf 17044242358287) (lf 837753102903230488) (lf 8191345269503022563398) (lf 17044242358287)) (node (lf 106115557073053) (lf 9150395792063801491480) (lf 106115557073053) (lf 106115557073053)) (node (lf 139103053652125) (lf 990890335318802468) (lf 139103053652125) (lf 139103053652125)) (node (lf 141304224719037) (lf 15838576652) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 6912598055) (lf 92365419733032) (lf 6912598055) (lf 6912598055)) (node (lf 55531042054213) (lf 6862999537914772619308) (lf 55531042054213) (lf 55531042054213)) (node (lf 1062975421309026468) (lf 15839158380) (lf 1062975421309026468) (lf 1062975421309026468)) (node (lf 1157564758855909568) (lf 15838576654) (lf 1157564758855909568) (lf 1157564758855909568))))) (node (node (node (node (lf 1204357) (lf 3244301) (lf 891794094777778196) (lf 1204357)) (node (lf 58827026554915) (lf 900827139401121836) (lf 58827026554915) (lf 58827026554915)) (node (lf 98531217821735768159698950) (lf 8855401020266358947884) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 7315742763) (lf 122052099014664) (lf 7315742763) (lf 7315742763))) (node (node (lf 10134659219) (lf 3178813) (lf 8707854079378573721626) (lf 10134659219)) (node (lf 33538661720085) (lf 1144021520219095098) (lf 33538661720085) (lf 33538661720085)) (node (lf 12396716473473078771784) (lf 9372026963314640552008) (lf 12396716473473078771784) (lf 12396716473473078771784)) (node (lf 1974385) (lf 1071960072789655560) (lf 1974385) (lf 1974385))) (node (node (lf 17044376608787) (lf 3178861) (lf 140746078945322) (lf 17044376608787)) (node (lf 94905178124558541550665754) (lf 126453166162016) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 14295834777) (lf 12012830734) (lf 14295834777) (lf 14295834777)) (node (lf 2023639) (lf 882795691481792524) (lf 2023639) (lf 2023639))) (node (node (lf 12953313433) (lf 837755301926486044) (lf 1153052355081388112) (lf 12953313433)) (node (lf 8523341883) (lf 6862999529118679597084) (lf 8523341883) (lf 8523341883)) (node (lf 140202699579551) (lf 140754065293354) (lf 140202699579551) (lf 140202699579551)) (node (lf 141304358887647) (lf 10334978062) (lf 141304358887647) (lf 141304358887647)))) (node (node (node (lf 1409359877) (lf 3424537) (lf 990873288056635412) (lf 1409359877)) (node (lf 59926403915789) (lf 864786795295408174) (lf 59926403915789) (lf 59926403915789)) (node (lf 1477224663142154308) (lf 8855274923874838855732) (lf 1477224663142154308) (lf 1477224663142154308)) (node (lf 68727060930661) (lf 140746078404616) (lf 68727060930661) (lf 68727060930661))) (node (node (lf 46732801122309) (lf 3342661) (lf 7231970443788607258660) (lf 46732801122309)) (node (lf 417815) (lf 1116998270033264704) (lf 417815) (lf 417815)) (node (lf 1744981) (lf 9372081028500401651824) (lf 1744981) (lf 1744981)) (node (lf 1007715) (lf 999920069864292360) (lf 1007715) (lf 1007715))) (node (node (lf 8043492070650799079562) (lf 3473779) (lf 120958896275516) (lf 8043492070650799079562)) (node (lf 33539064504349) (lf 1144039659006836836) (lf 33539064504349) (lf 33539064504349)) (node (lf 6107586587) (lf 81369229582356) (lf 6107586587) (lf 6107586587)) (node (lf 16980599003) (lf 891816085010481164) (lf 16980599003) (lf 16980599003))) (node (node (lf 55528088969251) (lf 1144021518205829148) (lf 55528088969251) (lf 55528088969251)) (node (lf 70922862583869) (lf 8855337961075482624028) (lf 70922862583869) (lf 70922862583869)) (node (lf 6778806307) (lf 1153057307447263300) (lf 6778806307) (lf 6778806307)) (node (lf 70927023808625) (lf 12616957966) (lf 70927023808625) (lf 70927023808625)))) (node (node (node (lf 4764803079) (lf 3227941) (lf 9445795896623801139220) (lf 4764803079)) (node (lf 11142328850567594819598) (lf 954862086377865268) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 1695939) (lf 1144013269855109172) (lf 1695939) (lf 1695939)) (node (lf 139104396091565) (lf 891797393312530440) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 7822230220957885309060) (lf 3342673) (lf 990882084149657636) (lf 7822230220957885309060)) (node (lf 2023615) (lf 1080973871060746312) (lf 2023615) (lf 2023615)) (node (lf 121510330785941) (lf 7986610184) (lf 121510330785941) (lf 121510330785941)) (node (lf 1859795) (lf 90162369511436) (lf 1859795) (lf 1859795))) (node (node (lf 10537361557) (lf 3539325) (lf 8707854102468317904964) (lf 10537361557)) (node (lf 95509714830349899919622172) (lf 1135043454868357240) (lf 95509714830349899919622172) (lf 95509714830349899919622172)) (node (lf 51133398294557) (lf 1112511164086730778) (lf 51133398294557) (lf 51133398294557)) (node (lf 114852675792889672658419772) (lf 122052099571724) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 125905424130181) (lf 774711504212951080) (lf 125905424130181) (lf 125905424130181)) (node (lf 17248559289) (lf 7895981169550786134046) (lf 17248559289) (lf 17248559289)) (node (lf 13134604257418382426148) (lf 140746078945331) (lf 13134604257418382426148) (lf 13134604257418382426148)) (node (lf 141304359002361) (lf 1153030364848504846) (lf 141304359002361) (lf 141304359002361)))) (node (node (node (lf 221195) (lf 3457327) (lf 8707709964190497603610) (lf 221195)) (node (lf 1581225) (lf 864793392365174842) (lf 1581225) (lf 1581225)) (node (lf 6376005711) (lf 1026926274868412480) (lf 6376005711) (lf 6376005711)) (node (lf 69826438291503) (lf 1071946878649925640) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 14429708439) (lf 3277151) (lf 891820483057057834) (lf 14429708439)) (node (lf 16711622837) (lf 1135023663659057236) (lf 16711622837) (lf 16711622837)) (node (lf 14967038163) (lf 12013142028) (lf 14967038163) (lf 14967038163)) (node (lf 16712114405) (lf 990873288056143884) (lf 16712114405) (lf 16712114405))) (node (node (lf 52231030431759) (lf 900827138058944536) (lf 122059079008326) (lf 52231030431759)) (node (lf 139100905971885) (lf 1080947480969609240) (lf 139100905971885) (lf 139100905971885)) (node (lf 1135028616763637916) (lf 12013830180) (lf 1135028616763637916) (lf 1135028616763637916)) (node (lf 139104664527069) (lf 1153051255569743884) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 15503515783) (lf 1080956278874701864) (lf 15503515783) (lf 15503515783)) (node (lf 11953940559313576148996) (lf 9297969755648862617644) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 1892455) (lf 15972884590) (lf 1892455) (lf 1892455)) (node (lf 3227907) (lf 6051225691885624573972) (lf 3227907) (lf 3227907)))))) (node (node (node (node (node (lf 286725) (lf 3416479) (lf 84672327663636) (lf 286725)) (node (lf 1333096278779019300) (lf 1135014319756378152) (lf 1333096278779019300) (lf 1333096278779019300)) (node (lf 125908377182341) (lf 864785692898099244) (lf 125908377182341) (lf 125908377182341)) (node (lf 131407143526599) (lf 17181892736) (lf 131407143526599) (lf 131407143526599))) (node (node (lf 1206988891270258698) (lf 3506485) (lf 9445615755937240875034) (lf 1206988891270258698)) (node (lf 1466419) (lf 963872584167505978) (lf 1466419) (lf 1466419)) (node (lf 5302181903) (lf 9298185939426093072448) (lf 5302181903) (lf 5302181903)) (node (lf 132507192058031) (lf 5369053192) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 31337759285257) (lf 3514795) (lf 1071964470836232234) (lf 31337759285257)) (node (lf 9150449853405299277976) (lf 117660831187030) (lf 9150449853405299277976) (lf 9150449853405299277976)) (node (lf 122609976631495) (lf 417804) (lf 122609976631495) (lf 122609976631495)) (node (lf 16980549813) (lf 84665214124044) (lf 16980549813) (lf 16980549813))) (node (node (lf 12819095707) (lf 1026904287253135384) (lf 140750776959046) (lf 12819095707)) (node (lf 9298023808194401697948) (lf 8855193845887406506012) (lf 9298023808194401697948) (lf 9298023808194401697948)) (node (lf 53332690034719) (lf 107764152565802) (lf 53332690034719) (lf 53332690034719)) (node (lf 9445872513900345131196) (lf 882786895388639246) (lf 9445872513900345131196) (lf 9445872513900345131196)))) (node (node (node (lf 1335431) (lf 3211535) (lf 8117414150532183326740) (lf 1335431)) (node (lf 90068884532266470469812234) (lf 1026915282369413164) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 127008023044231) (lf 1144008871808598060) (lf 127008023044231) (lf 127008023044231)) (node (lf 16040960235) (lf 81365202747400) (lf 16040960235) (lf 16040960235))) (node (node (lf 14161240211) (lf 3350935) (lf 130852219371546) (lf 14161240211)) (node (lf 93091568007182266614972436) (lf 954870336271843392) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (node (lf 5839167571) (lf 1080981565830070358) (lf 5839167571) (lf 5839167571)) (node (lf 1657395039200723052) (lf 1153029265336860680) (lf 1657395039200723052) (lf 1657395039200723052))) (node (node (lf 50031738707987) (lf 3342701) (lf 15838576682) (lf 50031738707987)) (node (lf 855787295844221082) (lf 136352529055840) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 136353804877976) (lf 135804450734094) (lf 136353804877976) (lf 136353804877976)) (node (lf 1693423836756623416) (lf 1062939679260966924) (lf 1693423836756623416) (lf 1693423836756623416))) (node (node (lf 1581209) (lf 900805696709787676) (lf 8781713149551467921500) (lf 1581209)) (node (lf 12953575611) (lf 9297969746852769595420) (lf 12953575611) (lf 12953575611)) (node (lf 1144036915261587614) (lf 12617932860) (lf 1144036915261587614) (lf 1144036915261587614)) (node (lf 140203773386943) (lf 999889283538255886) (lf 140203773386943) (lf 140203773386943)))) (node (node (node (lf 4630618117) (lf 3195163) (lf 8191345242015231868948) (lf 4630618117)) (node (lf 15906349229) (lf 1035923581135798318) (lf 15906349229) (lf 15906349229)) (node (lf 876623) (lf 8855301945472603127860) (lf 876623) (lf 876623)) (node (lf 13429734148749317144620) (lf 882786895388639240) (lf 13429734148749317144620) (lf 13429734148749317144620))) (node (node (lf 83418980840616371656237060) (lf 3162443) (lf 8781496945983028166692) (lf 83418980840616371656237060)) (node (lf 93696104730989123072213014) (lf 1144021520621748288) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (node (lf 51132995510293) (lf 81367283171336) (lf 51132995510293) (lf 51132995510293)) (node (lf 111830139851395718072385586) (lf 14898937864) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 15944730714125) (lf 3408249) (lf 130854501072956) (lf 15944730714125)) (node (lf 35738221977645) (lf 1117019164512288870) (lf 35738221977645) (lf 35738221977645)) (node (lf 16846135515) (lf 12013699092) (lf 16846135515) (lf 16846135515)) (node (lf 16846250171) (lf 107757508788236) (lf 16846250171) (lf 16846250171))) (node (node (lf 55528894341157) (lf 900806796221415454) (lf 55528894341157) (lf 55528894341157)) (node (lf 1441222253865320508) (lf 9298113862040845713436) (lf 1441222253865320508) (lf 1441222253865320508)) (node (lf 15504007331) (lf 13288529990) (lf 15504007331) (lf 15504007331)) (node (lf 70927023611969) (lf 999906875724562446) (lf 70927023611969) (lf 70927023611969)))) (node (node (node (lf 13356032135) (lf 3457321) (lf 8707601877799440515098) (lf 13356032135)) (node (lf 1433773) (lf 1026919680415924276) (lf 1433773) (lf 1433773)) (node (lf 1925315) (lf 864793389479493690) (lf 1925315) (lf 1925315)) (node (lf 8855504637150434525356) (lf 1062934181702746120) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 5838675991) (lf 3424599) (lf 122056797306916) (lf 5838675991)) (node (lf 3825639449) (lf 1135017070347386952) (lf 3825639449) (lf 3825639449)) (node (lf 16443416773) (lf 974856) (lf 16443416773) (lf 16443416773)) (node (lf 8389599349) (lf 120952453185548) (lf 8389599349) (lf 8389599349))) (node (node (lf 121508719730843) (lf 3473791) (lf 129755526299716) (lf 121508719730843)) (node (lf 139100906021045) (lf 1144052856904466556) (lf 139100906021045) (lf 139100906021045)) (node (lf 12839492374438441861204) (lf 1071955127940530202) (lf 12839492374438441861204) (lf 12839492374438441861204)) (node (lf 141304224768221) (lf 14764703756) (lf 141304224768221) (lf 141304224768221))) (node (node (lf 8412526037914533249156) (lf 864783496760524840) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 680003) (lf 7379562407478526738462) (lf 680003) (lf 680003)) (node (lf 125909316706469) (lf 14764925020) (lf 125909316706469) (lf 125909316706469)) (node (lf 141304224751857) (lf 999920069864292366) (lf 141304224751857) (lf 141304224751857))))) (node (node (node (node (lf 548871) (lf 3383707) (lf 7231862348601457147924) (lf 548871)) (node (lf 12416524453) (lf 810742500255236140) (lf 12416524453) (lf 12416524453)) (node (lf 8412670170696942895236) (lf 7822320301741961707564) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 1108012517094375590) (lf 90162369495048) (lf 1108012517094375590) (lf 1108012517094375590))) (node (node (lf 9961593105863866925062) (lf 3424567) (lf 990876586591518746) (lf 9961593105863866925062)) (node (lf 417811) (lf 1080966174479351866) (lf 417811) (lf 417811)) (node (lf 14966972615) (lf 9298276011418640646208) (lf 14966972615) (lf 14966972615)) (node (lf 140203773255855) (lf 129749620178952) (lf 140203773255855) (lf 140203773255855))) (node (node (lf 1261038683667218440) (lf 3539301) (lf 13288128554) (lf 1261038683667218440)) (node (lf 33539064422427) (lf 1117010364661170262) (lf 33539064422427) (lf 33539064422427)) (node (lf 14430150857) (lf 129749620252684) (lf 14430150857) (lf 14430150857)) (node (lf 991351) (lf 990876586591076364) (lf 991351) (lf 991351))) (node (node (lf 122606218076311) (lf 1134990678310223896) (lf 1153042459476590672) (lf 122606218076311)) (node (lf 1564735) (lf 7084324429206577840156) (lf 1564735) (lf 1564735)) (node (lf 52232909938719) (lf 122052099334186) (lf 52232909938719) (lf 52232909938719)) (node (lf 9445872510601273245884) (lf 9932275726) (lf 9445872510601273245884) (lf 9445872510601273245884)))) (node (node (node (lf 1597579) (lf 3326223) (lf 882786896194338836) (lf 1597579)) (node (lf 24741897609229) (lf 1116987274916986924) (lf 24741897609229) (lf 24741897609229)) (node (lf 8486466154191170060422) (lf 9372026947921477763116) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 16846282987) (lf 103358119657480) (lf 16846282987) (lf 16846282987))) (node (node (lf 29138736029715) (lf 3522881) (lf 846766893926006820) (lf 29138736029715)) (node (lf 134702859460773) (lf 107215269396544) (lf 134702859460773) (lf 134702859460773)) (node (lf 6107586579) (lf 1135039055815114848) (lf 6107586579) (lf 6107586579)) (node (lf 16175194349) (lf 1071965570347876360) (lf 16175194349) (lf 16175194349))) (node (node (lf 85232590957988797898440714) (lf 3375473) (lf 8117450201319434911804) (lf 85232590957988797898440714)) (node (lf 1126004372998078618) (lf 139651063988320) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 6376104027) (lf 2023438) (lf 6376104027) (lf 6376104027)) (node (lf 1153058410315284664) (lf 5369053196) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 2886000675) (lf 107212853477404) (lf 140752387571806) (lf 2886000675)) (node (lf 12819325087) (lf 9297996768450533867548) (lf 12819325087) (lf 12819325087)) (node (lf 70925010329681) (lf 135802840023108) (lf 70925010329681) (lf 70925010329681)) (node (lf 9445881518900173848766) (lf 108856349114382) (lf 9445881518900173848766) (lf 9445881518900173848766)))) (node (node (node (lf 11074183301) (lf 3326235) (lf 122055723565076) (lf 11074183301)) (node (lf 25841409253391) (lf 1135014320159031342) (lf 25841409253391) (lf 25841409253391)) (node (lf 876635) (lf 900818887963639860) (lf 876635) (lf 876635)) (node (lf 132507057873125) (lf 999880487445102600) (lf 132507057873125) (lf 132507057873125))) (node (node (lf 117110136316053) (lf 3293515) (lf 107763145932836) (lf 117110136316053)) (node (lf 1515671) (lf 963880284506996808) (lf 1515671) (lf 1515671)) (node (lf 12544308438262509879316) (lf 98416625664008) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 2007219) (lf 15972810760) (lf 2007219) (lf 2007219))) (node (node (lf 51129237069837) (lf 3506553) (lf 990899676335702084) (lf 51129237069837)) (node (lf 68723839311917) (lf 1144040762276560998) (lf 68723839311917) (lf 68723839311917)) (node (lf 14967070875) (lf 806234503587856410) (lf 14967070875) (lf 14967070875)) (node (lf 68727732019293) (lf 1062957271447273484) (lf 68727732019293) (lf 68727732019293))) (node (node (lf 88255274414894044227608580) (lf 86870747512862) (lf 88255274414894044227608580) (lf 88255274414894044227608580)) (node (lf 17248559295) (lf 1144000075715575836) (lf 17248559295) (lf 17248559295)) (node (lf 59930162520101) (lf 655411) (lf 59930162520101) (lf 59930162520101)) (node (lf 70926889525345) (lf 1153029265336860686) (lf 70926889525345) (lf 70926889525345)))) (node (node (node (lf 9740061028098481635332) (lf 3195179) (lf 891797393312661530) (lf 9740061028098481635332)) (node (lf 1974447) (lf 1080971125033140276) (lf 1974447) (lf 1974447)) (node (lf 8634058124478226382986) (lf 1135009369001033786) (lf 8634058124478226382986) (lf 8634058124478226382986)) (node (lf 1957999) (lf 882795691481792520) (lf 1957999) (lf 1957999))) (node (node (lf 10268893331) (lf 3359067) (lf 140748495257636) (lf 10268893331)) (node (lf 8120705081) (lf 116557561462868) (lf 8120705081) (lf 8120705081)) (node (lf 121510330671253) (lf 135805658841096) (lf 121510330671253) (lf 121510330671253)) (node (lf 8389566565) (lf 130849265795084) (lf 8389566565) (lf 8389566565))) (node (node (lf 121508719730837) (lf 774702708119928856) (lf 999907975236288582) (lf 121508719730837)) (node (lf 106115557138605) (lf 7084252369413516525592) (lf 106115557138605) (lf 106115557138605)) (node (lf 12839492374438441811996) (lf 882803944261713956) (lf 12839492374438441811996) (lf 12839492374438441811996)) (node (lf 139105067049149) (lf 1062971565098647564) (lf 139105067049149) (lf 139105067049149))) (node (node (lf 2751782947) (lf 954855489308098600) (lf 2751782947) (lf 2751782947)) (node (lf 1728707) (lf 864783493874843688) (lf 1728707) (lf 1728707)) (node (lf 134705543946405) (lf 14899634270) (lf 134705543946405) (lf 134705543946405)) (node (lf 9482770506747171700928) (lf 14898937870) (lf 9482770506747171700928) (lf 9482770506747171700928))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3326217) (lf 9445471637450629873684) (lf 77978150488493595035746308)) (node (lf 58827026571307) (lf 864785695783780396) (lf 58827026571307) (lf 58827026571307)) (node (lf 98531217821735768226848834) (lf 954857685445673004) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 7449976939) (lf 108856348868616) (lf 7449976939) (lf 7449976939))) (node (node (lf 1812111379) (lf 3359035) (lf 1153006175592775706) (lf 1812111379)) (node (lf 1466515) (lf 1135009370007896122) (lf 1466515) (lf 1466515)) (node (lf 62127843434569) (lf 1135017065582428232) (lf 62127843434569) (lf 62127843434569)) (node (lf 9372026984762365821102) (lf 990895278289027080) (lf 9372026984762365821102) (lf 9372026984762365821102))) (node (node (lf 12416393365) (lf 3457383) (lf 122052099571754) (lf 12416393365)) (node (lf 67624193450011) (lf 1144031966183538774) (lf 67624193450011) (lf 67624193450011)) (node (lf 14430052505) (lf 98416222961678) (lf 14430052505) (lf 14430052505)) (node (lf 2040055) (lf 1071941381091704844) (lf 2040055) (lf 2040055))) (node (node (lf 1302685) (lf 774704907143184412) (lf 15838576720) (lf 1302685)) (node (lf 8523358271) (lf 9150359765465805717532) (lf 8523358271) (lf 8523358271)) (node (lf 105785658228184424664121374) (lf 1466410) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 115457138711704186634616894) (lf 891797393312530446) (lf 115457138711704186634616894) (lf 115457138711704186634616894)))) (node (node (node (lf 7158066364012550996100) (lf 3277077) (lf 9445615752638705991700) (lf 7158066364012550996100)) (node (lf 59926403964941) (lf 1144008872681259052) (lf 59926403964941) (lf 59926403964941)) (node (lf 40136939708425) (lf 7084387492795500675124) (lf 40136939708425) (lf 40136939708425)) (node (lf 62129722712109) (lf 122052099031048) (lf 62129722712109) (lf 62129722712109))) (node (node (lf 46731190542357) (lf 3227973) (lf 11006197796) (lf 46731190542357)) (node (lf 9002839869819446395028) (lf 1035935129564659776) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 14430134419) (lf 1144052852273938528) (lf 14430134419) (lf 14430134419)) (node (lf 1007733) (lf 655368) (lf 1007733) (lf 1007733))) (node (node (lf 102815008776339) (lf 3359091) (lf 108864268189756) (lf 102815008776339)) (node (lf 35738222026781) (lf 1117018065000661092) (lf 35738222026781) (lf 35738222026781)) (node (lf 6376087635) (lf 806234503185203220) (lf 6376087635) (lf 6376087635)) (node (lf 8523833403) (lf 129749620178956) (lf 8523833403) (lf 8523833403))) (node (node (lf 1351717) (lf 1116999920441557020) (lf 140753327095916) (lf 1351717)) (node (lf 17114325151) (lf 8412580074508629049372) (lf 17114325151) (lf 17114325151)) (node (lf 1859683) (lf 16577495108) (lf 1859683) (lf 1859683)) (node (lf 70927023841393) (lf 882808885621522446) (lf 70927023841393) (lf 70927023841393)))) (node (node (node (lf 1006706695) (lf 3490079) (lf 130851816718356) (lf 1006706695)) (node (lf 61026049777679) (lf 878307492533633076) (lf 61026049777679) (lf 61026049777679)) (node (lf 1794253) (lf 1080962874132398132) (lf 1794253) (lf 1794253)) (node (lf 132507057823949) (lf 84665214124040) (lf 132507057823949) (lf 132507057823949))) (node (node (lf 7822230220957885309074) (lf 3244369) (lf 108862657576996) (lf 7822230220957885309074)) (node (lf 1466519) (lf 1026930679290298440) (lf 1466519) (lf 1466519)) (node (lf 14295916741) (lf 16576233480) (lf 14295916741) (lf 14295916741)) (node (lf 2056419) (lf 1153052355081388040) (lf 2056419) (lf 2056419))) (node (node (lf 51131384569877) (lf 3391869) (lf 1153029265336959044) (lf 51131384569877)) (node (lf 68723570810909) (lf 1135039060579942512) (lf 68723570810909) (lf 68723570810909)) (node (lf 53332555817045) (lf 891811142845382682) (lf 53332555817045) (lf 53332555817045)) (node (lf 70926889361469) (lf 1062958370958917644) (lf 70926889361469) (lf 70926889361469))) (node (node (lf 99517413531813) (lf 1116979578335592478) (lf 99517413531813) (lf 99517413531813)) (node (lf 17248559293) (lf 9298275991627431346204) (lf 17248559293) (lf 17248559293)) (node (lf 59930162274341) (lf 129749620490291) (lf 59930162274341) (lf 59930162274341)) (node (lf 70926621089857) (lf 13288128526) (lf 70926621089857) (lf 70926621089857)))) (node (node (node (lf 9740205152083657170948) (lf 3457325) (lf 7231970438291049119770) (lf 9740205152083657170948)) (node (lf 1581229) (lf 1135014320561684532) (lf 1581229) (lf 1581229)) (node (lf 129757137707204) (lf 8855392024062220468288) (lf 129757137707204) (lf 129757137707204)) (node (lf 62129856897071) (lf 999889283538255880) (lf 62129856897071) (lf 62129856897071))) (node (node (lf 10671546515) (lf 3293533) (lf 12616957994) (lf 10671546515)) (node (lf 12953526453) (lf 1080980468130512980) (lf 12953526453) (lf 12953526453)) (node (lf 12618104422856248672278) (lf 103366105989132) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 7852564533) (lf 846758097832804364) (lf 7852564533) (lf 7852564533))) (node (node (lf 34636696870927) (lf 864774700667502616) (lf 120959567364166) (lf 34636696870927)) (node (lf 139101174472877) (lf 7379562404179991855128) (lf 139101174472877) (lf 139101174472877)) (node (lf 1135028616763703500) (lf 990882085961695268) (lf 1135028616763703500) (lf 1135028616763703500)) (node (lf 141304224653533) (lf 15972810764) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 15503532199) (lf 107213658783784) (lf 15503532199) (lf 15503532199)) (node (lf 46734143692805) (lf 7084360466799689891884) (lf 46734143692805) (lf 46734143692805)) (node (lf 1099004218327990436) (lf 15838666860) (lf 1099004218327990436) (lf 1099004218327990436)) (node (lf 1157563659344281792) (lf 15972810766) (lf 1157563659344281792) (lf 1157563659344281792))))) (node (node (node (node (lf 1335429) (lf 3260685) (lf 81369229508628) (lf 1335429)) (node (lf 58827831894059) (lf 954857688331354156) (lf 58827831894059) (lf 58827831894059)) (node (lf 118211393167559) (lf 9371909854331165917228) (lf 118211393167559) (lf 118211393167559)) (node (lf 7449960547) (lf 98312) (lf 7449960547) (lf 7449960547))) (node (node (lf 10403094675) (lf 3195197) (lf 9445723842328297963546) (lf 10403094675)) (node (lf 64325524299797) (lf 900825487919087680) (lf 64325524299797) (lf 64325524299797)) (node (lf 1513262256791076936) (lf 1135023662652194900) (lf 1513262256791076936) (lf 1513262256791076936)) (node (lf 70926084202605) (lf 107757508788232) (lf 70926084202605) (lf 70926084202605))) (node (node (lf 32437673631771) (lf 3195245) (lf 999920069864292394) (lf 32437673631771)) (node (lf 94905178115550791936065562) (lf 126456924258400) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 16711852185) (lf 103366105989134) (lf 16711852185) (lf 16711852185)) (node (lf 2039929) (lf 891802890870751244) (lf 2039929) (lf 2039929))) (node (node (lf 1581215) (lf 878304192388087836) (lf 122060555403356) (lf 1581215)) (node (lf 4228243487) (lf 7084360458003596869660) (lf 4228243487) (lf 4228243487)) (node (lf 1144036915530088654) (lf 882808885621522483) (lf 1144036915530088654) (lf 1144036915530088654)) (node (lf 141304358887615) (lf 1062934181702746126) (lf 141304358887615) (lf 141304358887615)))) (node (node (node (lf 2483101701) (lf 3473689) (lf 999880487445594132) (lf 2483101701)) (node (lf 59927477723149) (lf 900827139535339566) (lf 59927477723149) (lf 59927477723149)) (node (lf 13490512069) (lf 9297996781644673400884) (lf 13490512069) (lf 13490512069)) (node (lf 62129722662957) (lf 693635708220506120) (lf 62129722662957) (lf 62129722662957))) (node (node (lf 83417800140907063963435012) (lf 3162439) (lf 7305757420083579682852) (lf 83417800140907063963435012)) (node (lf 516135) (lf 1116999922857476160) (lf 516135) (lf 516135)) (node (lf 51132995625029) (lf 1466487) (lf 51132995625029) (lf 51132995625029)) (node (lf 1007667) (lf 14764703752) (lf 1007667) (lf 1007667))) (node (node (lf 8043618172539944263818) (lf 3506547) (lf 8707854098070271393852) (lf 8043618172539944263818)) (node (lf 68723570860085) (lf 1144039662764933220) (lf 68723570860085) (lf 68723570860085)) (node (lf 8255135771) (lf 81371847065620) (lf 8255135771) (lf 8255135771)) (node (lf 16980598971) (lf 990895278289027084) (lf 16980598971) (lf 16980598971))) (node (node (lf 55528357404707) (lf 756691608145297438) (lf 55528357404707) (lf 55528357404707)) (node (lf 70922862567481) (lf 9150485866255372320796) (lf 70922862567481) (lf 70922862567481)) (node (lf 7181492323) (lf 990900781685899334) (lf 7181492323) (lf 7181492323)) (node (lf 70927023808609) (lf 1062952873400696846) (lf 70927023808609) (lf 70927023808609)))) (node (node (node (lf 1543626759) (lf 3309861) (lf 9445804903823055896596) (lf 1543626759)) (node (lf 16040452263) (lf 963869285632622644) (lf 16040452263) (lf 16040452263)) (node (lf 1794255) (lf 9150666023434607001652) (lf 1794255) (lf 1794255)) (node (lf 139104127590605) (lf 84667764260872) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 1237015) (lf 3391829) (lf 999889283538616356) (lf 1237015)) (node (lf 9076653869361316282518) (lf 1080973874818842696) (lf 9076653869361316282518) (lf 9076653869361316282518)) (node (lf 117112149942421) (lf 16576544776) (lf 117112149942421) (lf 117112149942421)) (node (lf 1859763) (lf 2818686988) (lf 1859763) (lf 1859763))) (node (node (lf 12684861595) (lf 3359103) (lf 9445723865418042146884) (lf 12684861595)) (node (lf 95509714816837451367415836) (lf 1135043458626453624) (lf 95509714816837451367415836) (lf 95509714816837451367415836)) (node (lf 68725987057749) (lf 10335182874) (lf 68725987057749) (lf 68725987057749)) (node (lf 114852675792889672658288700) (lf 655372) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 125906229436549) (lf 878296496611885096) (lf 125906229436549) (lf 125906229436549)) (node (lf 2105537) (lf 774706003769131038) (lf 2105537) (lf 2105537)) (node (lf 13134604253569890156580) (lf 140746079264848) (lf 13134604253569890156580) (lf 13134604253569890156580)) (node (lf 141304359002353) (lf 122052099571726) (lf 141304359002353) (lf 141304359002353)))) (node (node (node (lf 352267) (lf 3506479) (lf 7305793443383040573466) (lf 352267)) (node (lf 16174817449) (lf 878307492936286266) (lf 16174817449) (lf 16174817449)) (node (lf 7449747535) (lf 1080969471202164800) (lf 7449747535) (lf 7449747535)) (node (lf 110621361578709332567834702) (lf 1153011673150554120) (lf 110621361578709332567834702) (lf 110621361578709332567834702))) (node (node (lf 14429642887) (lf 3318163) (lf 107757508788266) (lf 14429642887)) (node (lf 16711688377) (lf 1135023667417153620) (lf 16711688377) (lf 16711688377)) (node (lf 14430134471) (lf 16576544780) (lf 14430134471) (lf 14430134471)) (node (lf 16712114389) (lf 9932275724) (lf 16712114389) (lf 16712114389))) (node (node (lf 10551960965571011592206) (lf 954846693215076376) (lf 8707863110767084290118) (lf 10551960965571011592206)) (node (lf 139100905971869) (lf 1134990677303361560) (lf 139100905971869) (lf 139100905971869)) (node (lf 9298154428528259072156) (lf 11006828580) (lf 9298154428528259072156) (lf 9298154428528259072156)) (node (lf 139104664527037) (lf 693635708220506126) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 8486285992611741450374) (lf 1080971124227833896) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 11953940565910645915652) (lf 7084387488397454164012) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 61029808365639) (lf 16577839214) (lf 61029808365639) (lf 61029808365639)) (node (lf 3252619) (lf 6936669407425293664276) (lf 3252619) (lf 3252619)))))))
set_option maxRecDepth 524288 in
private def p38012 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x39bc4c3897f15e62b240e2806d1cf1261e4ea81c5130e2ce456a80b90abe28060368e4c93ab28044c7c9d5131d280605c90131c82157c0368ae493e300b401187ab0f5a1a24342850324792786016870100361bf40f386ff0df613ec235845b15da2c2458881c5160a15dc4eac55f21c917ee27d82e105fe0c144ea85fb0a3614445668aa91302282403683910666496c08745fb89f6275418282ff05c20b2c16480810bf625fc5768aa50a2a2b24577806d0fa61f1c57e8b01021e1ce441e832f10122a14456839106660f024eac2fd060a0bfc17082cb05921c5c040897314aa297c28a8a5914c201b43ed87d30f8e29b453a8a79021e1ce441c832f0f56203c52886890d0a222c1458391147629ac0f888418e260b1a2fdc02b00360bf418280d90bf61c4c54380b91a9117ee17f82cd059613ec4ea8841155228242fd81f11482098c343868d161a1f1458a484189f627c454380b90056006c17e830501b20bfc28a89e10036008c182851509f627544f88a8701721be401582fd01b20b8416782cd05961c5c2318081005e210436b860f0c1a48240c98a010fb61f4c4fd87390d0a2d52500cad11402273a4fdc7d30f8e202c39f8b6493ab27c4015801b05fa0c1406c82cf059602044fd819313a9210616582c901020cbc27d89f1150e02e437c82e1059a29244058b2d15121f142fd8b2103e2290c343826290170a243e38a9b02160ccc42082a51016221a524c2cb05920204197801b060a145417e872b0e2e13ec01687ab0f5a1a1434684fd0dc617040f38e6f0fb62a3c52481f10bf52a1e18282ff05961c5c4bb898913f3260c91587db0f8e262c4c987390d0a1eaa4f8c02b00360bf418280d905fe0b2c164808103e627c42fd89f914130b2c1648081150e0cbc3a2873f162a1eec58849d593122c2c4ea80b90a2a2b64500c06d248927ee015801b05fa0c1406c89fb13122c2c05c8515137e2b624fdc02b00360bf418280d905fe0b2c164808103e627c42fd89fb13f327e44ba922b0e7e0cba4fcc0b913f127ee16582c908d6118c0408a87065e1d142cf49f985960b240408515137e2b4454087c7065e1d1457449f1860a0bfc55489770a2a27be05c89e1953e26fe0368e508bf71be414483050e560bfc170845b005e006c1c88333058e222c4078881054a0a8c05c81b7038207144c0896f130e1454205922b0cc217ea27dc08114021c5c92b89fd13e627e44f3922d0f8e1bec504872f0e720b2416582e1060a0bf43d687ab065e25b44f185830d121a144f2828913c227ec1c8871303ea13ec4f885110b3a27bc4df80b901c6497608589eb858e479441c44fb8e26039c1638893101623ac8e684fb13de105428d89ea93f327cc92b89fd0e2e0204016802305fe1cbc36486cf0dca1bf437d86ff0e0227e450289ef13c61ee41448a0907561eb43d5832f0b061a2434289e513f607fc39a87130b720b7c06f850313e2129c8f591cca4b70f0492cc83d129622b292bc9f30e2e1f6c3e789e7140a0bfc92ac6fb0e5d24ce49a8932a4a706743d652518db60b7a927c2f10416043c4338935107d49368dd880d1235492e01580230a06062c08052498e721b8a0cec46b08c606742d0524791520f02922c0811c4e393c0bc8e3ea4871c641da87ad0f5e1b6c12f82de9cdf116c00d802f081a260c5778b1914c22b441fa81c51cdd490639c8785048e1e2291fcabd0fb62c9291ec1ff05bd48ee4058840a4732d7490c8a92a46f16740c95235964a11ac2318abd12ce1f4c38c9234a3970a4c8e5523596ba1ce43d487ab076e1682919c2930e321d143714a27944e070c0e08a66944f289c0e28a0ea4632ac40e18a16a45f0a4415942b785220ada916ca0513ce1f4c4f9522b9306263c3e98976a453085439a831b85160c6a8e5c7452395489e0e18206a44b24444b08860a44708dc30e8648a4432584471521f8e721eaa737c06d1cdd48760d981fe906f24ac41b521b8a9204f23c7c78f0d921e2a90cc2930e7e0cb290bc6d70be548561498326a4271c143c652118726483e1e482c7241b4794454520b8e3607e42e3860c8beb17d436585fa9f2f321465887d7196932e66448cb90f7632ea7c4c16b09de15e21eec14502aa053c7c48f970312027c09e43cf87ba0f3c16f52098a0210aa903c921116f250c45b52058e2a13ea12ec25d24070b1c43d92019296223a216c3ed0859259e5b08b250f8e2af243ec967126a21f28ffc1f70c21088e03f822290db254c43647ff810a20743ff88b707f947f62b591fb903e47e649588f4a3ef0f8c2eb83fc90e70f8c2eb804d07f9200e4018872a3eb189c237485f91fe217a8f9c54b0dc521be4aa886ea3af475c43751f18a9e11ba8e9c04523a6021603c8084a3df01ec04751ed89ee47ae36388e523d3256449c48bf92a622fa8f3c2c7110247964b0888aa3c721b44a98818a3c3018c04751df903247764a98824a3b7254c42251d9908e475e4aa8826a3ab249447f8820a3a7072c8e8c81d10bb250c42e51cf8abe1bc43af4905920e24128e6c4a709ed472e1d8832ea3930ec43a2832aa38f074c0ee8036a38b1c64346861383f6184a8e1c67703ea096a8e0c1f70c1903d628680f50a5546fe1718289038e0d1c1514cab8e261c5465551bd85c60ccc1e151bb8b72180a390c70f0e412dd617182ed16e9) (ReplayFast.packedGroup 6 0xb3417f897b14aa29ac3ed87c70c2229b43428a7891130c640ce82bd0e2e13ec53088890dfa1cbc17f8a55130e1f6c3e38a6d14f2195439c878513261e1a444c31914c2297427a802f005611ac25d871708da00b453388890a4225cc07389750e5e0b2416582ff14aa261c3ed87c714da29e439c86e30f561a142e449758e2a1c5c36486fb130e29d43e787b914da29e41d587ab0f5a19bc342858314d647340f991bb11d323a448bc935122d222618c8a67005e116c00d841114c2297438b846b0a4a296418283f50e5e1bec53a85770abe456a405c7170dfa272c166872e86331c5c38082fd0e5d0676016829900361c5c18c872f0dfa079c37f86fb0dca1b3c36484fb05ca0a2415e87150102202c4ba819d15fa2bcc3e787b9038a2bdc58083ab065e1eac542866f0d0a0cfc57a82a303e64934444419d89f60af438b83190e5e1b9437e86fb0dfe00b414c801b03ce25d4405845b005e104436786c909ea008c4c58b390f9e1ee45988b3d07561eac3d686850d1206740ff924b05bd262e22d846b0aee13d438b81c51312262c2908ae50f722ba41d592529317071417282990056006c06c898f05121c5407380b9054e404c44085ad101e271a4bac45b005e006c208829900562bbc58c81c513122b4429080d912ea260a405c02f08b6006c20882990056202c5778b19038a2624568852101b248ac4bac0b92029202e405802f08b6006c20882e50fa6275459c81c512ea48ac2908ae513130fd486749758512039c05c82a7137e042a4b8c9591075202e22d846b0aee00bc00d8411053200ac5528aab15622b040e2855f21960fd454f852101b248ac05c9012863313ec1728299057a1c5438b802b00360b2c17f872b060a25c428d80d906322a9455589770172039c4058ac512ea1ce43d68583239a238e471880f1072042a4bacaa5155611ac22d85771582157c824480b89ea11ac23187910b12167c827431989ea00bc015846b0976006c14c80d9059e0b2c16487151316039c4058aef094e1be405c83190dae25d4544873f24662ca43dd8b2c92eb1be417282890e2a020419982a51f1e401c440880f11c647342c181790326273a18cc2e50512020419786e3151216dc19982a52042401c4408319126f203c49b86c69017039c16682cb05920b9438a84f501021f6c3e3898913860cbc4058af716021a144ba480b81ce1c5437c80b90216202c41c87ad101e160c4e3c8e32399270e07387150dae271c30784a70172104c08584f9244220e24c4c7c7005e00ac23584bb05ca262436b89c70df202e44e1923313f5271e4ea87391601270e3e982e505121be405c810b101620e439c880f16922a5c44581f313852626231802f0f8e00ac23584bb05ca11b4040802d065e1b8c2e489c70b421eb44c449c78fa60a644e38a9713aa0ccc05c8197070e40a24e3c46b08b6271c3c481970af1271e4c987850cc2065c1c1499388d6116c4e3498b805e00ac23584bb08da116c016922b130627e43ed87c71316264c39c86e30b9219543c28787138f05b42bc49c387220b1a4dfc97f1075262658086f90172202a4bac2cd05961eac36b860c92e30c1417f82cd05960b2414c82bd0e2a13d438b84fb08c600bc0168023003610ac4b880e712ea01b44bd8989156a272c0f389bf156126260368463004600bc21582cf059a0b2c2358081138626242cf8193138e272c58e87c71699272e2e0860e938f0a64016801b03ce020471c8e651d8e39e40bc81c513a5270e22d802f0036270c3ed8b1d1d563adc30784350b82103475149c3853200b400d8b410c1e17040f38b31137f071473c4989859a0b2c16482e5051202044c48b1d0fa6043c5a488390e72203c19787ab11162a343448391148e07c416349898d0a18424bdc4151d5525d6172828901022a7c56887d30fb61f1c5728add15d21ce419787ab15021a141c8833315b207cc163920d078125c627a8463004600bc215808112ee48ac4c1897b0fb61f1c4c589930e720cbc3d589750d0a1a244c48971082a443c10a827b12dd2606455897f92b2220a2fdc7450f590b06407888b058d0af638b897f0e5e17ec16082bd05fa0c1417f82e1137e146c28a8aed14be2aa44c086f90172282419982a51106201c45583c0937f1c5c4bf872f0bf60b0c16082fd060a0bfc17084fb137e144452f8aa913022b34504806d06660f041058865915a252c43249bf8e2e1cbc17e83050056006c06c89c314c22bbc4c189bf15a1270e38b872f060a149417e82ff059e0b2c04089d9138e29544b987c701c629e491b89c2938f006c01587170e5e0bf418280d905fe271c55289ef12ed26fe05c89be938f006c01587170e5e0bf418280d9058a0b0c16082cf059602043e389e101c6271c4e59237160127863e3830505c20b2c164871701022a1c4c98739065e1eac3d689750cde13f437183330b6e0f0430188a91223258448849c781c602e44e389bf15d1271e39c87ad0b3a26fc4e349d98056006c06c846b08b60204915857701c6261c4ea80b913c22b044ec87c7032616745b249e18fa6157c5008a9e93ab2bf43e98aa4930f29d43e98a5492ff13ec235845b0df61bfc380897f14ba297c53a85150a322964530857712e601b42af8ebe92ff00b4380801b0dfa079c37f86fb09f611ac22d802b13c2145428c857701b2)) (q (ReplayFast.packedGroup 6 0x19540f2861105730a4415c496d810248643c387070e060694308c22b005a006c0f08aa513ce25dc53e8a55246202e419d900c8223043c38f8463005e008c27284e109c618440b681110ede0f540d4883d12f61f543ec8ab9158a1c641db897512d925ee087883d0e3e118c017802315562cb43eb8719076e25d4590896d8f5614a43428431088120f63df87c115550dbe040829306dd18464c689d5131202041e6921513ae1f543e587bf12da20f453a861106762a5a4b6c22b005a006c4c481e10ae625ec4b6899513ca278c1a080b513c240641178ef692f708ac016801b131207844ec897b13c20d4c1a08a5092f708ac0e08a2714da25ec53c49ef8e721e1a4f0c081201a41840a38f1a93b30a0c4d849d7845600b400d81e113e6260c5448a6103820cec8068611016a15cc4d549d5857a15cc0d489d515561f5c3e08b21165a1c6439c83b70f0e1abc3d549d581024864115802d00361f543df87d9158a279c55c8a7d13421ce41a087870caa079491890c2931b2634510827713a72aac3eb827b1641270e4338935129926363ea819d04ee0a0c515498985220bdc15a419d833a1f543df87d9158a285c55c87390cba1e1a4bdc7390caa1e1a4b3c37306fa0dd650b87d914410446198846b08b615f415e8375022220f41b88610907b27cc3e58a048c23145c53087cb14e9145e179870f05121bb40e08725054613ee4bf8946857b067459487cd155506763e587d91581044651087cb1465043e27d819d057a29c4087811103422c944c6851701722be42b986108a2f2c9428b861196ba1f4c0d28abc8a2f26340b682e5051202042b9921915f2149c54986f913a6275c071810b1076201c44182a5054e0cec0db81c5145e2cd4330824a8223043c27d819d057a29c4172846b08b626d428b85790afa18444c680b5107a270c44188071076042c08880e700da2764587483d94e202d4040921915260cf48144611821e116c2358579033a2c94231802f0046144c28e8b0f08562b840d3819b247e48d44b389d70b422d44342858b168a10548be45178056006c27280da821f0af40ce84fb08b600bc00d8b25021e046430885130a2e2be4570840b107a25ec4c38b51034e48fa4bdcb5d0fa62af40d1897a930f1c0c32a85f10dae1e1241eca71005a006c59a81e7038a2622308c10f033a2c94231845b005e008c00d81a7157a48fc4b392350fa62d445ae86850e7210c41508523107a1e143818610907b116c017801b0caa1846208844085431c143578784821f067427d82bd130e26d408785270a5206945928463005e008c55e923f12ce48d43e98b510d0a2d7421887390e0a1842087c19d09f60af44c389b5131a2c9453880810056006c4e989d701c627540d28abd0fa60e545ae8739021e05c43c484eb01b1043e172828906620e0451781c1078222ac45688071012220c41e82a1021e02e40368af913b3143c57049d5834a259a4e9c19913a5261e4c68a7105ca051405a89871386220c403883b0216039c0718b0f13ae067c4e9c96712eb0edc4ba49c386620b9414482a1054a07043798a2f16ba0ddc91f827b16a1261e4da8a710102261c1ab833d2471261e4da8a71010200ac00d898d01a602d477b88899ffe053c81342bd833a02044c389b513860af40b8837f06e22d7455e87d316490af64e1819d130e26d415e829108d6116c016801b02da15dc38382b505720bdc91f896716a21ce44448786938706744c389b502d606744c389b502d206944e149c78e0e1e224e1cb25157a259c3e98b5d131f1c1c39c8788901b20344574987857a00ac00d8145130e046406a4987828a0af4235845b0af2067415e898715f1262e0a38f6492e715e42b08972930f25cc2b08b2492f726d422d8af908d62d742bf856512e70204824909b028e3d9a420c94b10790dbe1d38326857b067427d8b2512e62d4415e8b0f0a1e144c570898d00da0dbc55e89670fa62d7439c8841076a0edc52689d703e2038c927484180da1c744ba87ab13ae1a140718b4503e6493a1b7c4fb033a0af45878513131a0bc42878ae100da1c744b98b51164a1c3414882f705662d743dc8b61075627c43a28a9312ea275c071810f1072203c44588410f5e1a143448b45149a1c4c1b748418e8a2a4c4ba89d707360a2c36b871d0a02140c3d1860b05be2d140f6884092eb020407e923685670bdc3868291005a006c15942bd833a25cc5a88b25052211ac231808109ea0af416e86d10e320cbc2cf8b6112ce2a4c3dc858916ba364c6ae8373061e368a4b9cb250e1a0a443e787c3247e2d745b082f706e61ce415a84e50f110af60ce84fb05060af2159c37305660ad4272878f1113195432e81e486df0a2c17882f7052207c41cc82c7111622344078807107222641b782b50156042a1b7c39906620dcc1b78b5d245228ba15ec4f5164a1c341488463005e008c55e8967246a1f4c342868916ba2d142188a4d0e7207cc1c982bd11122634067851d056a2b841be8367082a28bc5498215221d2226342873909ea118c01780230862040c294861188821abc2708784857b0bac38a84f5052211ac231808105960bec19787ad131a2a4c2d080e705160b1c445880f11520f0419b81971369067627d8463005e008c38b82bd09ea067418c88890a36147c37f842b14b225cc3978a6100da) (q (ReplayFast.packedGroup 6 0x19243a683d90d621fca52ec47108f645da52ac1fd08f612047e0484b9256212a528c1891f3529363588696948f1e742d241fd947a283c23f848103fa291a524c7690eea1b8a523c45708a614042cf879d08ef3f342388fec83fb11fc240845708aa114c2aa84770a0210fc2cf842908561c643ce87a103fa019469882df0236290e39685289483289c0424a3d88fa12047f74a3b823228de27480d4945f1d6c5174a33823213a404f805101a928be11f81590c9247540434a2b852e0a5401b4a27a3aa192250fc7f70d121fc2507c47d08e6458450f847308f6120450785011f81287e23a847309023f1450bc4810b623f3a507c47308fe120422b84530b3e1e747e64995808e2652504c05108e213bc2054a0583e646ea500c0430112475432349fd91fe24922d3c053081d168e2d3845f0b4527ee23084690b4117ee38c83b10bf51eb638c87ac81970a4406582fb05690c9e149832693f304640d449f3835a474a4f8c071104b20944a9881093cf0b3c165819291a3234422849e5916a23524f1c04713c302144eec49f13ab208c45388dc864f0ebc19349d3810a20740398815928620524e7c8271397255448f41118f6604424c0c98105490c76145811f06392716145831c92bf25844af49c18a7605e409549bb932602124d5c827116b255445a49a18256265e8ed8818932b020c1fd89939046229c45e495d9186250c41448af915e22c44ae498d81720a9244bc961112d1c9e38787269307076c1c1497b829e40020fbc1f70c1d220e4da87bd1375201e40388830549252605c903289f303b425384f88223043c4a481110e5e16da4bac71724a925ce5a88b610f862c924b7c5010b41259e26a86e292930a0408748678db21e2241ec16b0af11cbe38b830324a918461da86948b6f16dc5908b510fb22ae22dbd23f0b6e1f5455545b78fae1f64590438f8c221f543df8b58857b1c5c181872e85431c5c39741ed8232034a088c27d021f0af4088810f0e1e046c08c88670b6e0e3c4f98aab05e61f5c59081ed05421ae437286eb0dda2bbc530819b0a260adc4e78b05036e0e540768809840e0b1c8f2886085430bcc38780810e4a252440481a1033622b44d589cf072a0f04198833724322a220f6c1ed03e607c458e82a114850e3e08787d910ce044415e85b7071e144c5528119034220f44d0438f93ce0bcc39c87190e1e11ac2318aa90342066c4d089c50b42162c07687ad071e0ec41da8a7d147a0a2c08f81f111170604163920110a920f6235845b028a25ca2dbc83d0b6d219e0d38110901f0564814478b82ae3c3a15ec111021e069c15e42a585120a92374c7190e721ea228bc95911bd0de64d087d713610dd6148837305ee1c1c15a436f8e36272a159d25902150a8634283b504c509e649a8866833b0b1c445880f128a1c92088c10f022206741508a21056609e415e42b394420acc4c189f3005a00ac00d873904ee2aac3eb8b210cba1e2c3c2896706ea1c0c53089ab01a6079c58c80b5038a2632159c9d5165a1ef441e82b316410a860ce8111021e1f543e5851706de0a841bc436f940a27744fe82b386ee19743c742a18a2e043c3e5819d054228cc13cc27913a50a8628b810f0faa06740888081005a006c39c82a114560ddc1b7878f13261e240b88a8f0cc21c1c4d881e7166229b419e81c513290a8628b8739033a0444087871f005a00ac00d82a10a4e1c1415987890f0a0dd41bb865501a6265c4b781e1141e289c05a90148543145c1d587190e721eac0ce8111021e25d44bd82a10dd125ee1d5871905220bdc4f846e9810200b4015801b01b21ba43c781710cba195450f899703c2283c51380bb20291ba6040837506ca0ddc50f89971426270450780bb0ac2047c8024517821e1f643df87d5033a044438f82bd142e2ae4562865d0e721e2c3c283810e0a149c4ba81a8833b043c0ce883d0a2e16de56287d91659145e087819d057a044439c85b713e62aac3eb8b2105e61c3c28b8a610e0e1e243c2833106ce19545448b1907221ba44bd49d9915a275e4a589488a2f0d1c28b45b7821e0af411580810faa1f6455c89e70b6e295428b83310676486453e45b785e61ce438c870f08d6118c14887070f0a18c432a923115621ba43928947100e242c2ee85b70b721b8c55a86850f561ea41db84fd0b410676087811107aa06724eac9d5165a1ed459449d58f961efc5b249d393a62c843e58b5493a71f243ea8b28931b02048098ffd029e3bd20cec22b033a1f543e587bf050626324cac081218241840a78f1a932700ac00d87390f121c1438380d8931b11b422d8b5916aa1e3c39c866712ef1c0c3c4419d834a0672308cb210f7a2cb20cec36f151227cc4d58341033a0a0c590419d8f7a1f245968b290a2e1ce44e38a60822311ac22d81110af205ac0ce43798faa1efc5ac8279146d0676087811108b611ac2bb85790c220dd40d2819d13a628820cec02d00361f640ce8a170e0e1c0c3be81e704950dd61bc838106e91846087871f0222149c22d846b0af218440d2883c8c23020422d846b0aee264c90c85790e1e18444f98aef165a2a2417986eb12ea273c1cd897715560cd44bdc3c1115a20244a4872492ef116c23581a50af125b691d894e8c231f543ec86110e720694562461181024864115802d003625b43be81a51572) (ReplayFast.packedGroup 6 0x281604f80d4940315142a385e70dc527063a283b1065126860bc8935001602324cac03101a5258602b881923ba47ba4acd1ef001a088a4abc03b160925562498a8492a701e44ca494b80f228023ffc0470ffd03d638e80f49287010c4d0494188f62bda49fc47b15e524f61f18b089277124c5234939892629f227cc71509f124d603e89c0921b1c4c502490b891e4822110c07f0441089e03f8226920f1c4c8dd46058e261812301c7130c050fee1f183fa845301fc114422580fe08921ffc3e307fd0ff61f183fc89ef1c5427b47238e2a4732387c70f0e451c9638787248f2f1c443cb47958e221e5220ec3e508390c7e145831e826301f4098412980fa04a2097c07d025d04b603e812c882f0f9420b441b87ca106a095c07d0255024603d809085470a2415142a785120a9a045c07b0115023603d808c88330f9420c48ff872246f2041c0790105021e03c8086811301e404448c7852629b2458c49314a1226e458889a90d722c4435485991622162421c8b11085229e4a588c69067252c4194805914e201243ac8a710e9213e453884e905f229c417489192aa224200bc955002d23ae48388ea91c3241c47048fb926a243243bc93510ed23be4ac89388ff725643fd48cf92b2255a466c959121522664ac88988a8325842a041b192c206c204dc9610135214e4b08852914723fc45147fd92861ff2461c943118522364a9888c8ff3254c3fc48cb92a623ea363c9410d8d232649f86c6918f24ec36348a5927a1b1a2a0c8ef0a81114646684509127232c228489191921142447c8cf08a122364638450874b22941d242c791260b1a42dc891058d20ce44782c69063223416341b190b606c204dc83101351fee419809a802f1fec00b4805900a005a400c801002d1ff63fe80168ff31fe400b4b4d890e01ec8f041f78e3607da5a4c719243d169e1f585a6968b020490d4b418e3647fa09fc081027d04ee040813a828302040a041438102050a218c3ed086110a61f684288f531c643d44b3d85de2dd2197c293065d0cb6149832c8f631c643d847ab8e321eaa09ec081027912ee1f784ba88170fac20547af8e321eba054c29701510ad614882b48c1f1c6c30746138e36184a305c71b0c152ce637b91be964b1c6c8e0460d8e361832217c3ed085d10ae1f6842a8b930fc42e4440987d61022208c3eb0821103e1f5840e881b0fac206450d8e3a143236ac3eb16490f7636a83dc94130fac5044b358fce1cba087c7b3021d2cc63878caa925712f42bc48fd925623f24d0c079028e025c4d0808883ff18240ff4b2d85be045c15580d2965322d44094b0d87c62c341fd4b2580a611c427685ef08212c86248846e95bb151c56e4b1d87da10fc5044a5f88e2297a4b7c48f12dd2c66229845f0af12c563a6857a925b23fc4964b1188e20fac2708410961f1e4c34141bb837602fa586c0b700e12c2e02781e4811f018c03d83e51026209c460807100e60234047841901ce0e7c0f88b049613011c11e85d70ffd2bde03c8af6960b11240388b0185e2202257ec4930a86168257cd225040d2bd621a804715ea128257bc03b15ed205e453881695ef2bcc57ac8d51036020a579c43909412bbe8a085af22712bb611e8237215d2ba61f5847109c2014c2054ae58eb615aa570c05d089107ae16386c723d222320f1c1eb003e078a56ec5450dc5225616388b1112929d63f98a750fe9211e4aa884695b300c406c4ad59026206e4aa881a95a30fbc2374acd87d6014c2064ac9a25e1d4c89a4ac585264722560caaf158e1efc55f44438096111422184c70ada0fec47ac8f5125622e255ec5430af12ae655c8f6502a23c4255cc14d02b2426255ac7430f592ac63ad864886570a4c1d7832a95570a4c1954aa982060a6406c491592962452552c4b10dc524e649c86c6953f425c187911c9537009c0f24857920e215a54bc569152723cc46a491f923e255446a4077897a15fa03ac077000201d2547c4ed09b625c2462c94b11892a360628835928620d2422c84512a622ca473c94b11cd0ca614983289513150c2be4a878dc648543a549718c5e18b437148df92e2237a542c54314a227bc2d24a81806611ba53ec7a70b491b2e36586d70f1929e63ce869694eb1bec3c64a7188e23e22536c73f065129ae1f886e2913f255444f4a678b5a15aa530c4ef01a9228649588a09047229c4114a5f89c215e252ec84110f523ce4aa88f294ab150c2d24a518a86291a51ec081013e486a50bc03b0931283e01d80848933111c52044958e3a1c642d444778e3a1c642cf43dd85aa1b7c30641fd942e283c23881fd07ba126424a847f0902115c22a845308ee34947738d270a0210fc51e85a10b3e10a40338065031a294434282df0236065c2928bbd09d2051c7c64a3d88aa114c51e4a17941e11c40fe847d233d283e2408fc883fb0f740fe847d0932125423f84810b62283c50b4a3d887e4822507c45708aa114c7788ffb1fe6140421f85a10b3e10a40c486851f42053c0cb8bbc889300ec03943dd83fa11ec2408fc11fba11c42d88fd283fb283c23d8499090211242238a3d03fa295423883dd124a3f647e98a2f1dc5249623d84811f710f7623d849908fe1204224844714ba3b8c492845708b63f641ee8a5f010d24967ed8fd9124a297e11b8fae924b1e7441088ff124a)))) (q (q (ReplayFast.packedGroup 6 0x4932276c7fd1039136e315862909da136c371531fa3be48b298ed1bb11a54c6e41788dca617223446952b9812e14d47c64aa9902e23723fdc0170ff620c2492c79d0b45025622084332272249401c805100a63d0474c8079226e40a487b90c307ca11ec02e822f035a4c2c04288211032207442f880323ba22fc3fc881508360254570807103e6081405781cd1552188c33b8222955336a46d2890712363ef444a8253148d249622084332572249427484110b9645147a091371d3243dc2f6807907ca017401d90c3045e06b404288211032207442f87f9102a07340498aa900e127ce11789f2a62b024c00b4b118eee15da492d2b9088210cc89c89251b5645147a08da7226e3a6481490f700f20f9401d805d262a4c2498588211032207440d869d10be205446a8071093e4c5c86181ad0ff2024c04b80af20f607342e58b11082244f428d92090b6216ac331914922820f7c3fa81890a9e1e8498cc8c702854c5e2f68245082248243335315a2723a6489b8da71b5608ac11790c30bda2c44208913d24120554333869d1281072e0d681caa627230c46b52b988664ae2988c03b0c8e4c3e8ea8084a61b275404253078a6a224295cd30725723ef2985c4a111aa206c98552b9a27201ec2408f411b4a44dc6d48e9921ee0f9402e803b141e187440c881d1036477445f888d102a23540478b4d011a1064570849f04a6093c0768587095a081495c530b941e3914984c04301094c1e7a0823721ed4ae695c84f6a60b189c34b5303905e23424d5c9ab07f94c0604e82de96c32d844474aab8e7e2aaa97fc39904b94a062429280a39b47341fe52fd916a0ff297dc54d0a964b6a97cc04d0bae0ffa97bc61d11194bd6031848701194bce282842aa3db14cc2988041086e106403880e707f60ff420c841b098a16e48f652f18c3a224296bc4e925ad4bbe30e8222a5db0c2411352a782824a9c09e52eb85d21c3a974c25516994b9e25e83faa5cb1d141d887aa9193241446452e382e629b2970c3af0281493e025924ea5bf154c96ec55125b7178c2f486e28bff0e7c0fa85ff03d54b6627092d7887e102a96ac8b707f54b4e0b98b08a5a31c0c2f952cf8912223217dc2fb05694b360b2809f02814b2e2a18576a593204c40d8b04a58f092c5c852c583aa00da0ddc1bb0ff14b0e28282dea54b188c11148e188e64a9229fc53d0a7e133c47088c895f307cc57c890ca583014495fc47309d2102a95ec9711fb14aee30e8237044e478c04352b9912a23b295bd1d701214a7e1f6929ea56b05cc04652b380ce0b7a958c3af06514abe27e84baa55b02348ef8082a557024c0a152a98c4e3f660408fd8a54f0ebc46352a58bda486a951c05700e14a8694b8082a133172c84c529f8c4e2c8294ec99316e9250e0bc8942a537122c0bc8090a533021494bc99307f94a5631592938c521b8a948c18902794a3e04b814712694a360f081e50bd60ad2945c41b049a17f434a5289845e39be31181ad1cdd4a1e41188d0a50b154c584528395ba1b8c315846ea503188c448527f8b960ff293ec3eb08e611ba93dc4ff097549e62458a46946f014451b4acd88e62b3292dc48b24b549de27f80a1097549d601881e4959b17b45664b0b96160ad206ec41b12ba2d3206bc0dd003a035a939ca0f15aa1122933c4750bd6179493352718ed61b8a937c5510dc549b62dc81f30c061bd448988cd0bb949ae23a866315a31df43b58add15a21b8a934c04f03ca00c406a526795ba15f42bc876b12cd49961d688c6a4c7053c09650c1828e430290dc627048a486a930c155098e254a92fc8b5102a47068e08a0e9477014451d525b82f2023292cc0530bda2c4292bc40d081611bc2f185e90966153437152558ee21b8a4acc8211032200c8ee8958a4a700348f7524f898e0fea926c7f924972064044524580a617b4208523f8e721ec291ec3b10e8a1ec291cc5c10c1948de2ee88fb114948d65238447044548c63ee8788a45b123412a8a46a457114c2308666a453245c42d522589d2104290fc62724371abc333520d90961142904c62b0c52480626b84e70dc547fe29a812ea3e314bc2b451e98a1604028f2c8bd23c3208c04151cd917e22ca8e4c50502014706023843715c2070c1fe51bf8e0a1e227fdcffb065546f63ce859e8657025c0a5812a81f71d2419540f781ee03ec01b51bba3ba023289ac84b10560232860c097025542be0c38141118e15f284cc74d0c95404e8eb82229ffb1c242794ffb908a2dd27f6c1ad04453f6e459853511193f6624991f09f9b10cc2e5840c9f73181c206840b0e1217ca7d7c46912753e8628084289f371f6c2b54f8d8c3a06b440288d09f132ca41fe4f11897a102a77ac87511a13b9e47789129dc705745844e6f84aa088a34dc69b0b4610762fe84f50839368e29788d09b2706cc01b4d5d8a6a04b226fc4df0dc534c60aa80430111349e0288410940b05745024cab8bce17bc3714bbd8a9e24ea5bac4c707fd2d9637e85c10be52cb60278b2c96c324b43404b59a3b614d45ac812a96bb476c29a812f16b3004c4464b558a6a2d4604b812e913717f43c8867e86371b1c44d831a9613027c09e4b058076020a57bc77312e12bce238805109de1042542c18b05bd29f629d894294db015c04641178226045c16f4a51892210aa523c05723dd) (ReplayFast.packedGroup 6 0x2ef4876534ba76a26b42ba90cf08e243947929369202a4dd440d88d5103e47e440c91db00f211cc87590e1274a15ac26487530eb643bc861934b20ca4ddc9d493b709454dde2ba90cf21c211cc8758f2500f211c48729369202a4dd440c93bd21da2ef4873847d26ed4d2e1ec8bb50e9a43045aa817326960c240d48bcb070e046c39482b6a6d34ed42ba90cf08e643ac23890e526d2419429a939d2772430c0b493af103e47e49dd856b0ea64eaa9dec61708fe22329ddd3b9218605a49ce8575219e11c487290e10b624eae877811927554ee69ce8575219e11c4872936920ca14d49da8f2500f211cc87590e108ae08fc3ad8087103e47e42b585b10b5643bc873893b21da185c3508a2ea73b43849ce936920ca4ee49d7d3b50aea433c23990eb275e3c929dcc1730aea433c23890e50a6a4ed440c91dd23b604ac005808d1f514da69da8575219e3c9403c847321d611c487290e108ae05749b48b09010e06249d48819103e206c87391f911aa14bc2d5856b094626b49dbc63511194ed62ba90cf08e643ac792847121ca115c0a28155029e40548329369161239e40b993a900763ea404293b380ae46ec40c53b18b96103a526c79d14994ebe9b48086a75b05cc2d045758aea43829d5c3d903514ea60c48fa90916439a9d3d1db23ba05cc0c4808d20ca002c31dc14f0a6a04aa2bad39d0aea4394963863aa74b05549ba8b15a3f615a22bad39d07c611d458a816121d63c940a2906500f24dac40c857521ce14ec9bb4575962a0514792847521d64e749d286a50aea43ba9d2d36b1036235496384a08aeb11d48758b150aea116422b84531b0235f434e86a121da22c43ce91bd01fa1fcc34b825f079d4dde9bb888ca74314d42b55395a7023ea29b9c52f08fa2242978c07f25e118ee9ca88d323ba4dcc31d81731f52023402b8e78962b11d423890e121d63c948678b1521de1a949d290e108e24b1c867539ba73a43829cbc47d08fe11ec87390ed272e435a58ac471219e438458a92c7887639e258ac471219e3c9423a90eb21c24e843bd90c3047e2c549cd92c71cf14e8623a93a121d54e969b48b14a747144421553a188e2433c792804727324e7e40e88b707f612f42bd539ba1c211c48678f25008e115c11f8153029a021480a906510322c248ee8fa902e639e42408a6ca58f438487586a521de11c4867843b07c63c944a984bd0af61dec3b3877321d611c48678f25008e438421d936b103a22dc1fe863f07c6254c25e92c727364e762408fa8a73711c48678f25008e438421d881d116e0ff4319881923ba208c35090ed0d4a43bc34e83e300f22be446890d7273609345238fa8a737116422b84531b0235f434a86970842181c3ce86e321ce12ec29d80a720c91606031841a8af715ec22b8580a7334da404253978a0246f29cad373093d4e4e3c98596a7230c041084a27944e02229c7c16116894e360318418a717153c0c485a0a7131d6c2b6432b8a6a0caa9c3c8f50ad94e1642788f8a70723d42b449d593aa128a857d0af02794e0601d937f80ae291c046844900e24df61cf80e326f707c44ab537191a6127a9adc61d044d2c5602380851036235440e88b708ae0fec25084bd162a126231dc45908ae116c229863b21ca4d6c23a90cf21c23c94875849f008e235446b881b102a020c0428145047e430c1ea81a9020639e49518fa88c77115c9b890cf08e643ac8708f25093e01e446a88d3103623cc9ba90151dc6419429a814f0106021c2b580090c7622329bac04302aa020a9b8c45707c64dc49ba9064a6e34dc446a849f21c14dde30e90b6a6e74ddc8328e7926e63ea29bcc05d08314dde2d590e707c6115c0c493759dc640549308f24a6e7015c0208d7f1af64dc4409882700e201cc8f7808d05e207c40ba817710114dc640d936d1e494dbe4f283faa6db053c9b5c0470105082e175820aa6d308dc85b410d854e26fc086466d86320782332c66508b219b29b3c1fb0c194d962a7813e8417082c432c86507914d8e39d873d08dd4afe028843f257d4d861d08794a6bf006401381e8a6bb10d424f535b87d611c423753598dda1c924e2c7371389263637882ed069626329abc7df076a1a245a4496d8dd6042c4b6870ea6ab1eec1cb83c4a6a70e541e2535186fe032a9a7c0e3269b02e4085534b872a27663e682ef13b14d2624084a1263647ba9a3c6270cd14c0e39c87ac94cf14bc53351f780f605e429d930301192be640e881b116e47dc57c83fca68b150c9a1c49308dd4d0656e876b0aed4cfe022823d01094cf6989893ea6770edc3d853398e9a15da99bc6150e9a19a28f8c5ab23e14cd645f881523d94cce3538931122b245447386030d8213da57cc05d10262304038807308360bc457c4ee79dce24328f6c05d0a5e47b2998c27911094b869708b0890c7081c43185dca65f155c1fd532d88d2199a466c1610a9215e2431c8cd10c54cae31f83fc961b010446a88d7103622d440a8b0d0105276638789d9078513c626a84e32529137e27884dea6532aa424f53278236045416f51bd892646f2992d1bb10214bb6437881b00f2187411b8891010a14b400392ed0281048e437881b00f2187411b8891010e02140918007044d4c8e22891f90acd4c860ae818916114a4e33686670e764a4a948c54f2521493603c822f035a)) (q (ReplayFast.packedGroup 6 0x18c8ee88bf251647ba425c07d0c3a08d41878451111e212c401812f00224d6a959c04108760fea8f0c04707f5452e27093faa28722fc8ee8063271a023427a93aca277015c9c081c30891194623a84690ca215fa7f1c05d083524ae0a2892a9f7f0fec47a85669e87479c4c648f98ad6478447c4ead814e12ea485c3ed087e242a74dc3ed1215376e1e982849baf1de43324b15962a021a624c543162311d45884bb3a5fe089a5d2c2e726992c36076872289a7157c37884d2877f00eca0a427980ca4aca0ddc9a110310676a0b93f90efa1c1438187810df606ec0ce8279232e459c9fd8471007a10fc04a8f7502a6020c8c1881d102a206445f847b00ba106403884f50206149a13cceb91d363a94238841127f610fc01c8e211d5a054c041847b04f106760dd941727f21df438287810df6067475c9145077e216e2408e3a877f012c13c93ff1c4109e640c881b117e235424f84a10b5e1a8c7648ed30a86124c71d8b0d09ea14049c68eac833b505c02583e303764fe4383877d0e061d34372885b033a3d846ed8dd71fc601e40a993ff12a64a8402b88211032207426188a3102a01c42248107020a02e405882010ff216f40f781bd21c6078c115836106be446c1de831103d5067642d941700960fcc0dd93f90e0e1df438286fb0dca0efc776848100ae06742d78f6f0a862ecc25087db0faa1a8c7bd849304f201c440891dd117e02340b98ba50b4109e605581030a4e13d42808f570832230445a93bb016e09e25d9c8d311ae22fc40a80710206149c5d2c4f50a0210647ab419d80ae12046878d1100960fcc0559415093e041c08288d511a6235c45a91dd102a4eec04691ef00e602e41cf81f1033a31621dfd41700964fe4383877d0df6054c9ff881b11aa0efc7fa4b0d8a4e066c2d043bf8902015c24f84a10fb61f541df485b8376505c9fc87070efa1e0437d86c922763d0c7df848100ae2c3424f84a10b5e1f6c3ea86a32286452c2a183bf028a051c83e8189027e24e419443bf80960f8c4a98083103a20540388279817231240d28ba483771df43c091450df61c0c382877d27f2505c21993fb22ce3b34219843b086e012c1f18f611bb6375c7f1917300f2054c9ff852b0a46015c2808819103a040c0d0819b034e464c8ee8815106a2ecc24589a123de023403783bf077a42540f8817b271e216c04982790376081aa0fc543091e167aa0bc7070efa1c14a0b541d8876015c2408819103a477440a91ef011a01cc9f180e3073e07c4a0dc2f124b950660a689a0a82f41540b5811901ad505602b848126534ca4038540581ea148a621c05d086e01c2600c031003e036256cc04f15b207a24e1c20713861c925dbc43325412de62fd8c0096e74cc415348d991b2127a5b7d40516de02dc5b949dd93ba020a5b9c0b518852dbe5b98b6e96430fb4590482580ae1204536882527c52dce5b980bb16f12ece5d88bb307ea2eda540ca810281504e21f8408a82310ec24f540f89f60a9aa06c47108214ac60a092b10279502e02780d9281300c40f35407890e4e32a02cb6f173e02e45d954038902127aa00c17914d94ffe0a98082a7fb08e404453fb88e210229fcc77d0ee646da9fbc7830f0217c29fac16f01ad1bae375870ea7e73ea47e485d71fe94fc665593ef80a610429f6c34d06a60d0461b4bf597ea0cf45c58333171d0cf65fa8337067a2fda85cc23f21714fae1229346a7d3015c9928072a79b4f34893823f21ed4f3611b823322892ffe04b8043279a04ba5facb8d17ea0d245ff53d785260a449eb53e782da0e2285cc233047242e2601d3e7181a2ff41998c02a7cf4f9c5ff833f17ed4f9e19c834b17e94eee78093bb1e9d03c6078819281e73f5c0bc908881df03cc0778036a7cb05ac277805101b54f8e21d804100e14f860238084a7bf12048f753dd890227c602b89f123dd4f6e672843b1b654f660b6877b0af54f5e0b683d90ef60e1a9eac8d3094126868ed91dd091626829e9c6ad268d3a867188ea11286391a950c04725414f4645b83fca79f03e401b53cd9096207c04453cba08210d481c53c99e4a175c7ba53c78ee61c242bd408b80ae022a105c39303e2082a481c95f12054f160f89210a787120404853c1890212829dfc9e509414eee02583faa7733944819843b20814bae37692ea9377011c4dd83faa76f11ec25053b58e361c6434853af80ae01ca9d5c14d010d4ea602780d2a74f027406947ff87c61ffa9bbc46508d60b5c0348a2aa6d34a6c49ad1d912694c0602780d701aa0a44980534b903202122bac50d084214aa0fec575219e11cc87590e126ee43b43508fa90aea433c23890e51e4a4da480a937510362354870934b03fa12842d590e71032115c22993a70b4214049ced0d7272f10e473c53778aea433c23890e521c24d2c2d590e70b6243bc0fe8f2526d240549ba881908ae24ec9d38fa8a69715d4867847121ca3c949b4901526ea206c46a881f23f24ed423990eb21c2115c9bb856b0ea643bc9a5939709454d2e2ba90cf1e4a4da480a847121ca4dd440c91db26ee4d2c23990eb103e47e49da856b0eb6430c0af9065218205cc04b875321de438422b86a121da24ec87389351f514dde2ba90cf08e243947929369202a4dd440d88d508e643ac87084450a5e14d425190e720ca1a94350818921de) (q (ReplayFast.packedGroup 6 0x2c3aa13c7030bed506ea4d88d2a7ff0ff44f2c9e5293d01de03b8d28a7db0ab40f148a1846622829e2c15128354eee11f93baa7570bac9e2410d85ce0432926c045249947de24591f69ff7012c7fd4b5d80fa2d725acc07d16b14e363749488a56f095495b5377829e509a19ed3ed0679250e29d894297ff051c5ff496d85ea25b29a7c2e7269d4a0603f9280945f01e4517536d847e52e29acc487271913ee17484faa6a314d4a17444d802a113296bc04b27fd4abe11f93aa95db08fc576526185aa4dda8f4c06523d12ef61f1926081370a3c04d41b1851a06c25bac04b16e92d56174947a92e70e5ca3a4581890e16021cec39d12e52716174935892530e744e249098a964aba362c05125ad1b0e0c48bbc8d7f052c5aa42f786e60bda35cc70726a1150637e82bc845311843344077a8d20a2c1468247297e11d43c194b10c2a11a43138df9045219942e5807726da365203bc04710e2200c45b882107fe01dc9b54229a962189c6fc848d08d21854a34878308ea18c4663804707c601ec36286bf0d721b0c145828d0d3a365412a822910e2200c43788b7104220b44478929010a4dac0488683045e051409085910afe150425e89090bba0ffa03bc14500ed52c6a34878308ea091c02383e300f60a2c146866b0cd2172c3578df9091a365412a8623045221c440188b7104220b444783ff26d6024409094b0a9970a2c14694c98c46089a098d1d90261531ea6384a0a8a711d4a294b0b9616078aa34cda5008e0f8c03d828f051a3654a348ce2a98f27941fe5469846651a2a58c4bd2962357aa62c54902c215f2a5fccc71bc552f633991eea6db0954114534b8ffa20a26c7c5ad2725334e02794be999b045c0694cc79b9e363c9b694bd198e334c6664d8f8902011c1f1807b051e0a3402b87f909da22cc46992b30ac25042669cdcf008e0f8c03d828f051a53143fc934b264212041f1807b051e0a343fc87fd11a620a48f7808d02e63b8c2968893042e334c6c785ab28214db60a7936d132e47faa62c05719c547fe147828b23fd13b6147828d008e13b49b546118c221a42a5ec047051e0a249ba84c7297950ae027942aa53b011c94e9374a98710cc9e054c18b62128aa5fc2ad1b26045c9d454bd82aa2a36546881c92574784495936aa9770f8c4a948dd89020f8c03d828f051a015c21d80410942201446e4a3d82ca28f2a5cc28b051205643ad835ea96f151c96d54b580ba4f8aa59c47b08723f8aa58c54902ce15faa57c15f0642061c09d54ad8312153c0af813ca95714bc9d24993932634c2a54c6331119529e247846ea94b10d443952e7a5ce2c62a51d1df280152860718956a93f11f42d5849e94d70fbc5354fa1888a127a44dc48f0a023e8444d85a2a93b11fc35084a0a9370f942978483111948960289224a643153c99054998a92058452f52d98a5e15b246cc56908fa47e446c524588e6491209cc47125b103ee09c80faa92f493c085538d886e4e32a4ac5010a49524e245808ca4ff49fc33354918a5e4b3a34cc48f0926182a349c69908c21a4a27dd47b09f64baaa47c09f0275364e1f680671b2552360aa81531d2d522e2fb84730be5140e28185a0880b10142f8847509e552263d785fb07560e22345c68b0d1e11ba3afc7350ebd521e37787350c7a1d72a42c58b1619033e38680cf05f5520e0fa8677120d520645689d70e4d51fe27282b4a8fb147c069547b8dda0a8a17bc2f728f31c1c9174fa3846e3e8aa33c16d28cd51560409454a8ef0ed43d754758f7651ce3998796a8e31f441e552418df649029d9d3b316091e564af87949427099c50952b980924ae2436c86d23b60894110844f002204ba95bc48d256e39baa1cc48d287151be98d929aa8db24b4a35c8db094547468e881cc93b31b9c4ec546980ae13b404254278a6a509c4cb8086962b14d458a54678ef615f2a32c01b005629824b9c7370f2d0e3e1c78972a59300ec02b92c900e54fae35793eaa8c70be438581db056d51862e592a0a8b351640955235903247744108803246921961758865040d516e17e82b481cb0394a2d545f85fa1c04917545d890e4a2a450c14d061e02241af88a1103d26d6236845b048a19a21bcc3791369516e071944b28b31114046531fa63e2c12a2bc6b30ef219a2a2ac3ad2429514e3c18668a8a3003c8f7544f846e0222480c82f120151363c086e2a8970264071812aa893141430482dea803122ca00543380ba10e4a19893e900f20c437b8806a88f123c7d05439a87247baa22c501283d506e03e830f0c462d72549ca930ad54c2e52381f100ae023401d807101c60e7ca0d449da6161272a21c3af05bd510638080caa64b4c94038543f80ae00ec25088d511a6235c40d91dd102a2c140468071028a50f60b9943b820606a2899d1051e9e08cc8994a9b80322a6aa1cc82d125a1a0aa1bc5c10c1550d62408057094250ce5548072909b10e449f8aa915c111362258013089a50bc187884d2863200c113542f861e0544097542d8146061409e542b855a0782a14c16907b20e32a13c14f025550968fd8086a84717ac2f286e2a84327549ba54178b5611f425153f988fe11f48b1532d88ae4cb29ddc75b0c2e289a9d6c60708594d3623f86a109452a06040855306462a028a1c48722854bfe23f84a08c43185c3109236a517) (ReplayFast.packedGroup 6 0x3a6457c8e5106162c642bc805f08b24a2c34b86951d561e7c30493268617065c0b088b11cca5394763405f82a6093c12689bb097a011c042881923ba208445184810f664e7c58c857903521dcc22c817306161a5c0468b6f0fba017c59e921095f34f640b58b190af2116434b879d13823b1c96694e31cc90c4602b808d00e205cc2c380e3116237b46f8895680b7011c0428819090201e41f1805b04bb011c042881b11aa207440a881923ba12041f1849f13761ffca5485571d7e378c6f3912100ae291c0468071049e094ca50405b88763a3475f861d111a14d42978e650d863b1a006c63107e600349f995ab00b324f47d187fe801b56ac0238af91f6a003445e88232b4a4f82006c66f15f256ac1ef87b3008e01e41f183fd07f654f46948d2d1c723ecc2e985cd097a08fc30e80851042206440e89fd11462054ad38f8f0986054c5b5857b0e9a1dcc911830b001a040c05c8b8b04e6099c188400d82a6011c11f8085103a20d440a882110061874038800d0016016402d932b044e02fc1cc829b04b92dae0cb816111623e74a728fee8623054c11f84bd0f6615ec3a6877306162dbc5b5831117012dae0a980b9066601c400692ba86232dac5cd810527550c2e1988299056a0d841af82e106220c2cad4c93711520f22ad3c04702d6013cabf874d0232035c502829911423e727dad5a7046e08fc7da953d87f63ef425e93d895f356a41ef80470d622be445e88232b4a021257cc66f2b5618c402383fb1c723fa47d984bd098e08dc7c780850232206c57c88d51fae527c2488fef0f3a14043fa87f30b3e168c37d873d032e54f43c655ab887638e2ad4d5a52b4d3ed69df8fb4ab4f011c71c8ff708765612ad2c2371f65568e2eb95a18c2e1a84323559f849a0a12acec48d2b3709544acc959010956669378142a4a7120404288211032200c8ee925325dd4dbe9b784a0ab2f231c4e087f2ab2b0b3413153bb82b24eeaac9c52d2b2305cc4b754a980f21204a5493c086b74eac1ad49ab80ae08ac02389ab049a0a14100943500e618fc7c451bb82e646ea4d5c057008e12049a48a470c7e26aaac7c24b050956360b981a8ab17038c1cf825712ad2be60238af890db0c3c0a6886d2495562640d88b51255259e27189668e231c44389867eaa2f0ab4a8b5587828e020a9dfc6a108fe4efaac2c6a108fe4c3229fc5350a7d54560b09514a713131c2979388ab070f640af81a8ab0313942bd4365874e0d94463557f82d615eaabec11902d615ec0d482f701ad557e08c84e52abd55ee21b8ae086ef0ddc0d45531aa6201c253ed041232229f4849557987e206d401b557785220362abac5d721c155ce30e9118aae31c0c2fc49038f2e240c2d9526d886a10ec755525f91aa235c92f926c95f311ec57c556f82da15ea7fdc5351ff52d862fe8b60aadb55a49c2832aaad7493c47a95698a6a131c0a58568aacf0aac06b5565965a0aaca0455638e3a1c642d152f780fe4bda252c5b1094955864768843292d557e0b580d4aabb0464aadc1692a7b0ab406b462180ba01040399379083652d4073953c8c3f187c31055598d1a168aaabc77b0fed555638b8528aaa751e406b520787fa481c325555186420b7a8f6c3e3117e47b4446554f80624ea2aa6c617090a2232aa5c617090a2242aa4c3ab0f5d502e038807302060804a05553f89b254fa9fac4e527e9551e12686928e8f13f4371432d8e8e0cb2aa2c5772a8714443f655418c1210c2936c05d08f6010446a88d311ae22d445f881525660ff47f1926d00e554fe0508908aa7b1c8c474890caa7706d42e452cf80fe4b3aa9cc4fd237954ae03e952aaa6f185c32455358f461d2aa99c03103d154c605887f8aa5f01f4a724225861e0892a96c37b03cd54ae29a93bcaa5321bc97755278f3a1fd2995c00d00024cac111552582c60502a91c7910fdd3fb630e82311fd9548629a81511095547e01881e0a7eb0ab49fa551d886a3d52a8dc29d06c154660518142aa2f027c0b193a8aa2b152409f54e380fa538aa89d171086e3adaa88d50f0af21e0456e550f8afa15ec2718adca59b152496652c583be4b1293ac01d24e9543610782ab03c5542e119823921695426023814f2a0a541e8fd8088aa0b14d40a7856aaa070ab40b4950187aa0e32a7fc45708d219a2328c4750cca19443355383898e4e0c92750fb829a054c71f50bba1f6431c11990ba9cc714d42978e62a9fb1a8c8d24ecb8b5616c476550fb847208bc87d54fb848e1e0c33249939326493aa7cc047261b4c3425054f788ea1e0ca7ad4d528a553ce38d8430a8a7091ca2952a5835a4a92941c475250553c674d8ec6a9df11d433184690aed08a62298228a9db12149bc54eb9d1a08cc74c54e9a1c2539e1179118a9cb11f4a71c53b11194b3e2978623259d52261079488a9c30a5c1498140965310ec02781e303d2080401893a901b6040c25e807516524acaa6fc435276d53760b685490af9536604f816329b1536e04f94d9809e0ab406d54d78e16046417d526f8aa649baa6ac4690af9534e0f4803102324ea2a68c4331d35533e46a9416a99b47e453354bf93aa020aa5cc4ff0dc552c6010803503c1522615481e2a45f1c2c917547b870a057c19754758d921b5c2fb54698e3a03f416f542f8ff22042587c4750f0605b454444898912))))) (q (q (q (ReplayFast.packedGroup 6 0x3adc02381450112207445b83fb097a20545e2815d1a52015ca058299135644620d8c0471a522f1402781b71d6e1734023807907c6015c5078cc71376206440e8103097a205406b8a0501aa01cc14c809305e21fe40f7820710c206c44d5c9ab227131f65e281b7008e481c8dc8e011c0a31f47685207808e34a490392d58eaa44e2903c0471a5246640238d290d3e249c4118a0f1d6d2f1602383d5048605a4156950107061d341849207225634a488c4a2780b251240068ff925aa3ef47d9861d0eaa013c0239509144e2f140ac94e4aa133fe43528fe0a9cb3fa46718f9ca5ab512402c804707aa090c0b482ad2a020e0c3a683091f66481e027861d240e172c0f480310356036c11384bd25aa21c2a24d4490c624f32a54cda51b5206dc9e088d311ae477440a93811d315126ad2823700b20034023944907fa22dc46b912b2232528635293c0a89308ac15685cb0c7e078c1008e8d286a44629f9c1532279203e4079048a73f44e40a99040a71345240a99058a64b415c0a991468c73015c9924059801a18e402c537f82b23afa31cc05f0c721ffa49ec52f0acd18e6aba804700f20f8c240893d21de07f469486a527822354469881b116a020c1fe83fb028a18e425e888d0a5a15742bc90e49f333e640a38f8a9f4b08f411f8fa4a6571a947fc40598c620fcc9f980589bf30ab46fc530f86ce050295dc237203d44ee45a88d311ae0ff48ee881522754a664098827270104160828956877b01e40a98105017254c41b081af077a255a945c29105260e0a7dac48127824c6c0484fa382a605648264dfd823205ac27295532b0137e6aa7942a9a531a941854ce78eaa054c5134ce3813e557a34fc69f2a6d331e5078ad5254531f65cd8a0e9877090c9f64bc58eaa053451348c98b964a622dac7170e321fd2185c4812619017e11b823d216d0036006805f061616d434e86b11d6e55d48709199047a185c98845b58b6a0f7c75b95132aea10cc02383f300ae438411e8a0f1042206440e89fd23ba22dc1ff84bd1192462c5ba93b9023214942809191091602340b981790352057484948c9897a4774870823d2aea18c41f985f500f20f8c9ec91391192466430b848d0c962234046874d0fee1fcc2bd957f28be05848209093158a0a740928c3a919312f46e98dd11b9e3754aba87b30cde23245b7957d0e9a4104325864d0986132c30c861b0d5624cc45245b5927a4382185c05f001a0c2c75b86b10b6a2f0e8cc8a0f103247740e54b9b891a015c40c881d23ba205404691ef2b1601c2185c05f001a0c2a5c0c047261d2dbe24887f70fe61cb43cf8b6b84f210aca24842c967b09e474d430b861616d611b9118861701e41f1830b0b6a544c75b8a0f00ae20648ee8b3d2332185c2469491111a0234ac99190967b16d42198eb7141e207c8fc881d106a20648ed91dd1042200c02b951306160f7c02391190c3a232459e81a90206046482084c702aa03040498011012e089c849830902752cf688c855507be011c0a28b3d2082131c5b5909302e214d45ff8097048615b418480c50e9a0a641c24b6b828a057c36191392712464259ec14502d2057489c9093061e4d4400892ba919337446ea8173011a122c8c8879d031a3a6c3fa872d04f116d618587b31326331c0238eb71ba641045078057009e208440c881d13761ffc4518815097a131425f85cb0b9a01c4a05810305320ab45029139212605643ad835f2a12268418988c90b690c2e75b918b141e20648ee830b1d6e283c40e88151032476c8ee80571ba6373c1ef87b3008e01e41f191190c3a2dac08181a10336046403788b12082464459e848b23ee05ec4468a4721264eac29685870b2204fc6428c07048627025b5ceb700ae011c1f18af920822cf40b988b1035246440b091f721252cf60468445091643048c886c321252be60b5804f27ea1394abf80d7140a44e43a6829913572284849430ba332072e916911880bf00347f0405b8486540a006c3df001a016c02f823d1cf210ec59e86b11355017e02d8047001a021441089fd00be072c21d8ecf2b4639e20e5c047127a0c2a02fc0470c620fcc2fa83df0f66017c21d8e790bae072c746420b8e5a0b7a0e5c0851042217c4fe861d24a6072c323820b093631f202fc6b107be24f402f405b801a06dc02d8af9046e2dac21d8e8c96d708fc023848107be01e41f18b3d1d9e3a6430b86a12782235440d88b51122020c1fd855d097a4f6475f4b3d808e12044d5869d2782237446a88db11a6235c45a892d23ba20541fe93810c721c446fe4af9801a016c0db8047061610ec76783119d1a0954929430b810a207440a881923ba1204ac28df91d9e37f49bf405b87be1ac402d82371d1a10ec4d5405b8d6206dc023848107be01e41f983e3010a208440c89fd00b6017c21d843527b63a346748eab0c3a494c446830b049a14b418893b9167a15ec3a6864b27b20fd474c815315f12cf624884e309aa25c434b86950f32181c3714af9978a126c5e1431189ca2be202fc05b008e021440d88d5103a205440c91dd09020f8c24f87ff2952017c7468057148e023403981f1073e0c4202fc05b137612f49ec83e3008e021440c87ff10362354a54852d09024c3431e86330b9a174c254849f103a20548ee807924a609341278253062233a46718ce719ca) (ReplayFast.packedGroup 6 0x8ac03b804707c601e485b8d7f03fa439494c921f116a43b41fd86230aba22424fcc78308ea53544fc5393801a43ac97fc22f224d3a467d48e75845e3eca6bbc69d0d5e4bfc7fb49f98f0611d43354851845e3a1a10cc8b711ae22f440b88b5116608ac02383e300f21204a0193c110a209341428201275e08640a7949f0b62156c44682170ce63a4c72b8e8b0d863a42428c48111664774048817313f108666bb822f1d11022e0238083103623540458e7f1ce639d42d894028117011c041881d102a20648ee92a3287a022a074d393008e0f8c03c805700e6204c40a88b5002e235c1fd84ab01d2053c2b0940320e103a688a848101d1022e02b808b00e60934100828482b74774523411d80ae01cc40b93e9023a048410c88d081d3015c0398813002e4fa408e80e902b6026c42853939cae053c7444d779cea35dc94c532b8d464bfa97cc48d0a7605e49c9411d80ae4fa4039811d285d19463c186509273064449c52d58bfa551a474c581280e4bd45a681f5120e23a4a42526987561a5a929c3fd07f6172c25e92689c03097c700520d852e55da903c1730275058e0b18b089fb7011cace4f9b85220a540f04e0582e64bd2700c26105bd126611f84989a532d3433b858099cf093434b4c3b808e30ec156942b0b9600c41fe93a9117a040c40b92a2990f090c0b39275168930a645f88189787257c3cb4b81861e4d6c008812896d722fc9bc4af982b2053484749c38a5a050a43cd2cf02b2492a34fc2432911193617989c28a6f3b4421b9186899706244b743bd9d3210dc89b43119ca24c84732425da99a207a0e7c48b111901663a9869e801b0034265919b09963adc18881cf00b2132c21991190c3a544c1de80471fc237546e88057141e208440c881d103e27f48ee91db102a20d48fc8b6b04ba0804107806f020619348c5887922724b5457c864b0ba60fd42e685368c9b1d4c32583f517021114245856d232205140a7864d03512e068ee951300f20f8c446808d0a5a14bc0b98bc290f305b49fa81a9208205cc0468445091643048c8864d8312424a12ec05908660c4426581cf2a2637546e88b6b077a3f84507881f23f2207441a882113fa206402b91190c3a003443c869d0c9a4b5432585cb0ba60fd42e6825c96d712441e683db16d509760238af922722e0429b918b0ada111412e45379ba23754a89843304ba122c8c88e9b0a02507c3d3827884bb47746e78dd32a26011c03c83e312b22234046825d049e094c2968173020604644b790412322031c29c853702f60a6c0f54af9a2724e7c0ac811915f2462a5c0d5130866046c5c0825d0916464474d85010032009c2948c0b8632079a12ed1dd2a26011c03c83e3111a0234296817304ba462c5338bc392de464212ec1a915f225bc0b09041232209748494b8185960b341678dd11baa05149cf804f2ac91936507881923ba10cc88c9513008e0f54121864d050a122c12691910116511c28081732ab121e66e88dd50c3a124432392230b961d343a992d519ce462c1ea824302da4f9c54d9489085610b428985050c12510c0d4464d87aa090c142824d12b1132e02c800d08763b4402c843b039e0ef400680470d4a56ac746808509021874410881b13fa235432392230946172c3a687550ea61f2c3e98e991d7e0f54121956f09c6302ca4482a08987090c14241cf839e2f0c75b41cf978655d431883f30bea0c4433783bd00b2003402390e11fc2466c6e98dcf1702015c50788211032207440f885f23ba22dc8fc92f9097a34a489c92d50c9a192c223844f0c3a186430d8a47011a05cc1cf8e01039e4ee4abe878f190e09dc61441cf8986132c14e88ef039e21e4101825a990f466c8c5878f190d380689c939f02b255f48c54d2999ce55cc3254ce78e9a1d4cab7918a990f3e6c6434bc3877a011c042881d116e20844fe80590876003473c85d725f212f476886a50c9a1d343aa87531d3255bc75f431186223adc18883bd17863f82188c05908763b3c02c843b077a011c18895aa978b05cc9b247ff8e160bea24cc2371d010ef611b8e8d00b208dc21d911884bb01e429d920d251d06c60c383b8820b1dbc3c08add0dc6135427f8b1909760094215405984ba2f140d88059036e003402384991fb60ef47008e052712466c895808924a620741278253102a481c02b8105198d0ef60238fdb036e0f8c69492d52272374c6e7939f223202244108819103a228c40a88b707f6481c02b83bd198d12667fc8f8f1fc23ef47d9932b0c3a339a12ec49900b2090c5e281b1036e00340238fdb1326481c3ff816d04ba462a903ceb71a523b427edd0411a5241623ffc1b7008e01e41f18057141e331c3ff89bb1032207440d85cb0ba6205446a807304020bc40f183191fb602dca988b9703de270a7edd0412942416224cc1b11f1e2f140068fe12656264c7f4804729f226ec24c84bd0e9a55ba63ece5113263afa5e2c23700b206dcad2800d2256446411b8d951b321204a5088d311ae477440a93811d19289e7ed924e935733a467282de836301640069449144e2f1463e81b10ffe466c2e685d3225618747028e010156011c03c83e30902021418592531376278c40c869d049a12f4446852d0aae46940b58b190af2116434b89c1259a14fc85441b1978a011c69492d50ffe172c0238d290362)) (q (ReplayFast.packedGroup 6 0x207440d92a112a6217c40a883511aa172c25e8d771f6653bc11987771ff24cac7fb921b00d63ea24fcc08b1f1e0c5c23a82470f0605b44fc85cb2542051ca6e8f9c862f022c0068ff5001a465c0068ecd20aa12046fb8df3008e0f8c03c8057017e072c18883fb016602dc89392a3062e4f7260ed50b227127ee23d935c8ca3011c1f180851376207432893d092db1f6ca8d40bf808e021440e88b707fa26ec1f18651058901ae0d6829d2a620724005806b017d24de27e89fa8ca31bd4042881d102a206403c86508abb157411982391cd5072e02383e3039524ce14288c9859a3af241fd4fb218a39b208ec0470239039607283fa900b011c89d88d48e3f11d433294ff218a15f230fc47b282211ec023807911aa234c46b881b116a20548e0925f07fa0fec8f686f5097e187a354c479008e051418892e68ca3331c02b93af05e254c40f7c1bd03dd072e95089530106207440a88190dea01e402b92c9254654c40e181ca862f204c10980168623015c02383e300f222f445a881725324a8c9d781b9015a20120e5c10703dd039602b88b3117a477440b93928133053c4d0408b8116011c46481cb01320c5c04580ab008e0f8c03c80851376206440d88d50ca2039475b8ebf090224dc4f185b1293e3aac2ab8ed11d8e22347ed848f0622185474c8e8d24ba21b43ce8ce681cb02ac04583170132072c3288077001a0b148c5800d015601dc1628047010a207440a89bb1032477445f8cc71d9645c46e993af05e2040c45b83fd23b612f4639848d0916464499085012126149c0a780e50e3e525c41c883f244224cc90286a9183a329c12282470abe438488c896d227119460238085103a205440c91dd00ee1a74357830b23323adc6e9848d198e31cc9d741cb89ca0c5c23a8099011605ac7f886510af2152487c824503964cb292ece8d0a7e3b3a0e5c047010a20648ee869d0d5e0c2c8cc81cb1d6d194612386509d97011c9d7848726b21c546394ebd8596098a639c2f100ae291c04681f118e530766098c2b0a2a307264ac057148e02340f8839f058120ee04f815d02811aee7658ebd0b5e3b12267c031003e30040d080da858b26ec0238085103a22dc1fe86f5102a20648ee848113c60c2c1f18079198e4ebc64a8a4705e20b1435d810b107e20ec4998517099e16c42ab86a70ce6223287ccdfd13ce55f2223c445088e34b60978011044d25b60e288a081330c5c7f08e390116011c042881b11aa35dc40e88b707fa172c40c91db137634b403b811921f23fa4a4f8fef26423e740a7896d1f7a02647d9496d897a02ac12381691fb6035c18c896ca1f326ec25e84751fe255fc7f7877708fa3fe42d789e29fe3150c41e4b97808e0564a83862092db14d45ca8b69172e16c4a25896c9087210c08546218eae299a0f5d3b708f652cc310867123d902660a789bb097e011c042881d116e0ff437a88151032476c410880310da4d441878011001602646ae822700e2274c1cf86250b760bc40f881ea844309341104fdb848e375a4abc47f1fe124de0238085103a22dc1fe881b11aa206445f91dd13760c2c47494028b7b477445f88e88a7f188c7ed43178116003402383e300f20c5c0db8df31bee3fd47668cc7141e015c40c881d1376205445b9127275e0ff417886f503de1fe491a80e1049e14fa0f7c1ef0b7a218a29fc25312ad0c5e04580ab001a011c1f180791be637dc7fa90eb1d9a331c5078057103220744dd91db102a22dc9d783fd05e2080c0de86f50ba21fe4070810b095620e441d82c1013624dc28b81770a7e0c5c93184ce992b283c023941c98e7038c1cf925c91bf133c46f810a843332543e88c7281174b4c87c808b047208cc198928b00ee011c0418819103a477440a94eb2232366410c528ba516022c119814d02b2013c8398ce322414b4e04582331f654a2e0459253847208cc85b50f981160cc49e650d98eae15ba862c14528c141d604f815d01a5419e862822f21f13a4611791209cdb011c4fc85cb07fa22dc46b93c10d3a53da6d2d111045e4362594d075045e419a474cd2911d1047695080832592206c0e19298811708ac006804707c601e40459139228a3a647de8da51b52120473681b72532206c45a808307fa05142e58e910d3a4cb487b8b29040204749f492d320f52ca659492529d231204a544e6da18608bc87b4c3b8ab62232594c103034e567c9ee455d9cda08bc740408b81160ab4115800d008e05a4a8183d507061cfc9458e910ef21e0c594855d1d6e462c61d93b90402204c96488b5029e0fec84984bd29b515760b482ad008e4bf42e583fd117a22dc40b88d7280615749dcc047187608049d752fd809e534a594c04f1c723f846978fe91652508c2e580a125424ea406d814f033612cc5848f9c9d2306dc11580471d9a37cc6fb91971fea2ca424085cb25fa4a6210cc4812701022e006804702d20f54748808b07fa4a8445988bd23ba205c9dc94e900ee22dc46b816907aa4f0434e94f704314ee6766919700ae4e4e951848101d350f4046408ba9d24e4c2e583d502d208ac02389f901d2020c40d88d528064f0434e86650ef2022c0e192c90abb3afc2d88ed081d308ac0b485cb272627e40748e79037f08bc74640e98902172c11580ab008e157411781bf038603a4a1a93e90d3a05cc9968b088abb) (q (ReplayFast.packedGroup 6 0x200c8ed89d311610a1e034823d008a0c2c34e86a50d4234ac24080851042206440d880311aa380c6fd8d970c3a06b47f68227049a24ec6f2846327ae0a1c6b0493ba93e37bc66a84930f3a358434b814f16b211a40b9893a86170114034823d061634aa6fac16b02323c42095c847025501a60348df51b653f362408a469e23139406b4df580d24f6c0358d0899db09142fb4cd58a9e0a4c14b8cec997f124c53c4c958f0655ba63ecd2b1042200c6be8dfb2512365a231c16127a1101e313847526890a1e1878da684230a4c14883d504860e0a075c4571e225132034cdf501d634ac9ee8407007e06dc02b847309020fac1438d0918fa32fc6cb8085035a48d412a8819103a206c1268dfb0422477440a88d50c4e1abc6d3808d00d2118c1028cd5198e4c34a0180e3192a24bc35385b128193356239843326b2103489d8d4688c711247e691d280d31b7c16a82d700d2183c51584630d29101e6be8403848a5072075cd2b01d634246fa8053080609346cb825504230b541648211048e0f5414286af1bf5100e66a82c908e61b3c14982910d5e091c1ea9347243e0e0c3bc8403080e0684150852a99ab1204029803905260a4412383d50706051404188211032200c8ee8a4719aa3342075cd0901d6014c6be40eb81d634aa676c189028503ae01c93f5010a2084451880310be4f7402882871bea351c6d38473053a054c6cb9289035a37ec75e81c90c4e1abc2e586630e9a0d840758dc5087e518420440eb890220648ee8a471036235445f881d00ae01e41f28439128252cc3fe9403280e1c4c07587db275533566618ced25123352a30c019097a1384a30944d1bc9518674d8deea89b16aca55544989d2036aa21d34900020c2a4adc95b13ae4baaa1ec43500d550be0d681cd80920732a15c8d32699509e12a862304662562a0fc2330a7d507614a82910bda07a2a06c1391bc9502e21d806aa7fb11d494f53f5845e08e46c153e78f3a1fca9eec2d505a60b2416b89aa93bb010c4ee498185c60ccc4c088fe8ebf1bcc3af53d18a92538243cc23310f147568ea95a0a77f027c1919524a77308fc325539f814e32aa9c9c053027117162e2860c8d9b1b3436e84b10be64fea5c0d5230b290b1627f82c493a705cc5c044ad902a4c92242c03b00f210e402e848507ca274c042930d1032207440d88bf102a2354a5994ed00e2127c33880e705e2223408584ad0b0a20e491084f6a39b47349bc520baa56234a5a0cb41286e482c0f25389847a56129aed2cf1e694d6621992c0a67317b42399224a66b08dc042532580760ab4027805d15c201c41008103132b2654a15513f835a01fc89f530f8e263f8a162c0a705894bf62198ae895ab00ec0388ad526114b9e29c84f6a5a7235446988d7111a22d499a525f8d66497a95cc8d511ae206c45a8815160a4acc05b94b4a54b235c49f464588e21b54029940d0b96179c3228add26714a2e3508ecca4c708b4708525f8eee11d4a7784f10cc549761eb955693f311d44fc525189c21acc902c777162253bc8fac545296d47b633b92a4a3a3025c92651c18872454a89fc097061e1ff44389066a277172c75e50fb80fe4ae287cc09f25d943160a6909ca17308bc042509d808a4ff283ecf4d047a433a514ca11038a28a2833c1ad29913cf679e8239046642c279ed0bd045e43c20e6c29d03993b2e0228043201d3af60a9829d23a20222736d3bf10e536ae1f8845508ce19a4a1386669b533cb41168f3c9b4b54747af4d778d463de26a4c6690cca18a42fb40e581ca42dc11990c290cf1b344334ce78e3a149a444c889029a05648024c7d9b2e08bc6be4b8f828604f40af832895db0ebc19749f98f0653724f8d1e3254927563b7944c9327369411e8237216525b6368925092a7254c90a8bf492a72e2c0a08b8f118e0d2c5cc492b93aa0212188caed062120fe0b482ad0705137626e80a101a920f623a883c900b43ec72c81471c8904b60b487832b010046094812d00221c7e22782268d531aa40a6815921391aa683e814f227d19460599274862f0dec06c4311a172419a162c4d50975072e0f19275261d02fe2a1896e8167083c10682de8117061c190951480d7022c18b806b017e02cc00681cb1326194475f41cb80ee003482082c518f902ce05f806b062e022c059411d8a6a15b2072c22f047243da059c0b301ca2ef48c540e5a08202ce0728bbd001a120475f8bbd1bce01dc02383e300f2015c0e5831107f602cc05b92a313e2204c00b82132241039603b90491a9212040238e51100a0474a088145101e15841ea80e4817f01ac0458f8f177a3fa2035c08b062e01ac00680bf08ea3adc820865103964e7c0a3878329ba424a05fc47500ee0034023848112561a744a9883f0d52021405f89bb13c6208440e8e99097a228c45b815307fa172c92e94ef24361d343bb8e7912da3b42354c92b0d3a20fc4a9800d04561c7c35481cb29d51aa63b587770efa11d403b8153028e4e2474c8dab1b4e36a483d81110d461aa4535854923ea4c9241fc247107d254e495869d00ee003472882c5045620fc8148233204124ae240847500ee011c18593c104562354402881b116a020c96b892b028a051c2a48e6d20f520167288d49100901ae71c8fe101163e3c18b8475008e0f8c03c89f91f7a4b5c0a988211032) (ReplayFast.packedGroup 6 0x16bc251869d0d4a1a8c87590ed1e4a170c87284e10272102400d85e90bc62b7494f45c38026439c29781fd26ea055440f91f90c4215ac861874d048e4d1a2e0c63b0876433c0fe843921ae1b1480a84330026439c9cd8f251efe43ac4a590ed0922170487293750a5e16aca0b944d02aa206440f869d097a232c8fc8409081615ac2e180190e9a1d6c394842b218613d41eb8b808b8310ec86781fd0872435c219801309c204e42048019085610b428286cd0b8217cc39493c7034215d24a5c01321ce07f430b86a1282e4394270840927b2172c861823f02a6252a7bfcf250c7610e486b843b219e10cc0fe8d811afa3dfc8768fa921ca13843bb857723ea10227d4c63b0876433c0fe843921ae1b1480a93751032477485b922d1f513dfe00990e71b0235f4356909921ca16ac7bf509989c248127bfc6ad092207f436290150026439c6c08d7d26ea14bca268155103e12f48fc840b0ad600643a6842b085a141430483cf16dd170e21c90d70866004c873939b0c624d342f990ed0b82170c24886950d2210a47d4824d0f2213d402b91ef1202165231dcf250026439c9cd849f0b5e43bc250869d293e43940fe803b0c760214582822b028a353c8758d6b8eee3546a7f857c9a9f00ec9cc463b8c76015c7d4463b8076207440a80731032477400990e7273635ec6bf8fa9124e291c0be817b26f5004e7d480131cf2015c31d90e5273635ec6bf8f250076354404192c9103220748ee8815148e02349be92a28027353c86790e1273a10cc00981fd1216511c73c80191f7235aa6a7d2c721c118ee8708d4f0c753bd62e0842c9a9f4b1c867854314be39e40cb843912de435a31dcf250a864e6c6bd8d7f00d6433c31d90150086297c73c8145032e2c144b7881b011e435a31dc1fd1b19004e7bf906500fa353c40d88d5103a22dc40c939b21c2426430a862721da004c86783e3111a14d487292c7265643bc62484bd1dea0fea009d09908d207f46c08d7d2276004c87284db0812194c2bb4013a13211a430a8f7f20ca01f46a7881923b6208c9cd853511a20f9400990d71e4a564431d513ba13242dc31390ed1a9e20648ee843f21ae4ba47d45099a1c24264867913b21ae10fc89d90d7091e07f46c08d7d1216474e1f580190046495a89dd3971a9e206c46a881927363ea4250869d117e47745a685811a5209342fe90ed09261a527f8c4e51fe142668708f25258e01aa7bfcfa9216e3dfc2a78d4f103247749cd81fd1cf248b452390ed049a124c3138fd90d5e1a5c01987a30f4e2e3a7bfc54f0102353c40c91dd02e63ea49cd81fd01224bd412a90d7253e43b2788c54f01020fb4a534d4f9a9e3c9401d8e789deb011c7924d4f9a9e3c92773d4750cc5353e77390e5010605140fe8d4f15121e0c8614ee79e4a35440414d83808e0f8c03c85351b05359e41388c111aa359a6c6c4ef1fe1360e446881901f135ae0fe84330872435c48594470032019c91c840c9acf34a49e04d55909e23426a7c153029a353a6a9c90b003204e26a8c14f02aa353e832932120292a3e5478a749a731de49e94d33829e2c122e3c1f90b8e183a696c2a326620822690c2e701720a9a5fac7130b723b9a5d5c14d02a63dfa5cfcbd517a21efc5e4433d97ea0cf45d58b9d066a2e7a5d5c34706762eaa648cd21192232043e28cb499231f0c3ed8c909a431f5c3ea87bd1909347e02782ad03d1172631485c89a3b146c9d14d1baa52209a53ac3eb08e24d1249dc4750eee4f4a07cc14f010502a625b80f90151249e02b9492909f213c43a8d2c86174cf4a594211850e084414ac069001a36ca108c05300d20b5416982c9052a0b5c1498291135610e46e281391bca0844410881f13fa47e46cb82370c3a0c2c6d383d504860e1484c81e8861710cc3ad8a2f02b2192c24d85cb0ade12f42d34211807601a40428b05047e05141088da6850f34ac143830b1a36249c6b593c111a6235453a893b27ae34e268dc0690d4237ea493c069046e120414b93c12886235412a89d30246359a185c28700d20a5c1858927090234749e088d514ea34e46b589d30246353a53ad3c111aa206c4698069001a346c6c192af14ea24ea68dd3c111aa120403482971a36274c0918d529a3b01a43528e029a3701a430e8481052e4f0451788d51036274c0918a751ab5249e034800d05220a5c6908d331a3634743528d391a3e1d54493815302b2345c9f28d24924f01a4911892710462c146614d3980d218c436d86cf05260a441ea8211048605b43c2838486170a1c1858d2a8243120409188270c3a08dc03c9335010e001c0008009011a047c0908ef526b50c2e2408069001a0c2c46a88d3103624ec9eb8a75255e048c6c14a7588c601a414882971aaa35449f28237261234d249dd1dd10361204034800d05260a5c49d8d610102274c6c38d6b1b1a0fac0299375145634e402a815d240e02324e9c81b090208dc99a808700120514976493b9036120403492af024635ac6c18d8d04224dd40b48d388247206c99a800902450c2e35883df00d2003431886db05aa0b4c164829505ae0a446be8db31b2e014c11b830b1bca527c6f78cd50f3a358453a814f0422090c043816903c220746a389ab0402205402193ae861701a411b8291052e4f9423193d71a8e35846d381532612250c41088191bde)))) (q (q (ReplayFast.packedGroup 6 0x534e0b6857ca99b01a46e854b78c3a365a606c3e5090e3032a55d1dd27bd16762ce83b701fa1eb436c850c8ec710ec0208057090218fc2509349155250d446981f105e247743b1808d10c252a61cf80e305814c2e02b8481010a4c2c939412790de06b49788017024e4d6aa53c43b155116662cc8ab48c9b1b9c32654a18f961c9a9fac3ef07d611542be84f2a1db4fd45e590ed17914fd69fa8bd70f9e2f429fac7d527e935266a485f4a5ff08f497f549385e61c929bed37d0bed522e1d587aca9131d0c8f954879e163d240a58ef8983308dc89044cd929a251c47d85170bbe1b042664c17891e1102554c48115512e565ca8c171832309260bc5650ac6305a60cc561183152162358465006d36966d28f4ca8ff05e4ab6546ba8d6053c0a58f04a8d73dac0a3904c920710eca7c439b8e6616341d18902863b0e6c18e54618b1a0e8ca3949a7934e26a401b4d2788e6349aa21c7cb0f722f62730ce611c36053474b542b88a6115c2d24ab995724502577caef229121b6119886c97b71efc5ed541d97962f343da8bcea81b019c2489540a7eb1f2c5e950ed8f9243b29edc3ed07d611029ebcf131e8205447b341b3836607929e8c45508ca15e29e3c1f10c9931ee0a6815921352f1e246861718f52eb68988e9908764cf23c5c78b20523d040aa913c97272e4c5d68343178d2c362c98b0ca77f0554819539d9c3e10ec7af51c1a10a44c40a68f4ca2bb45745649144a2bb1d5c3aa915ca1db2f5c3ea8bcc9dfb08cc11f91049de743b49ce91c12299222679d82351e551e2e444878b1de6054477e478b82921e2a444c15311114ef62b2856315e14e8e0358fc8a73b43b47514cc78076331a9cdc55f23454e6633485f0972b2e545cc855f17254e5e962922ea72b010424592c9177a020c985c81d102a20648ee930a95eb053c57a537da916102a9bdc75314cd4da60bc85c293bb10e44ee53598ce23f8a65ec47b008210dc02e89fb197a235446988d7116a22fc40a83fb26f201cc25f80e705e2558427b533d80d63d0294bc041252e283a06ec063090e0372998c1030a51474e24088b3116e477445f88d718e74bd4a03858b093d1d868ee881518e611220ebc1d70ec11d063a087a88b8b123c485843f23a6019c2e294469a6334c4324532987c64b3a98ec4c727494c5e191874aa5db32ac9f886e30e1a07a28ead1d5010d4b8601f806ea58f440c1879084a42f1b2490b528198b60ccc6415257a29242a4187912aa47f0714009522782f24fa257ac47b008e01e407c85bda9764a8457a881b0b7a489a91bd2f5263627ea913c8d513f5483e313849324f9481e9de942aa40b0c6429551d9a51e4764a0051fd8a9e25ba87dc15513b9132e2a784ca9e37017465e4cb9a28630fe234945c986f01c4ac488128b7b16f440c4c1f89c64b2a606c06321f52fde07c814f03750d5e60f835706b20d4c6254357983e30341ab8bf6983f0d341a8834917f922be3e88339078622bca43476383e2489a3b0c2f928f11ade3b086b70ec5306e17e947e975f1c4c17581f3241d0f2e1da923e878f1f7437442bb87960aec1e34ba78fc61a225cecb9d06760d541a98bae973b2e9c5ce8359187d2e9e1a18341174d2f861aa8343186d2f7e22f84610e952f765ee8c1b17be164c6134bdd983e2f742c48be0983f162c2c68c1e97030cd41a78347187d28de6488b81197228dc6464311a28a0c4478d82311e5147d625e85669b1b11c46c651e58bae004a5c0c7911701265e3e0899683fb11d40fe440380a6100a3afc33f0ebd44ee02195869b570fac6d550ef89ca55f2876d26d2a2543ae1f292809aff17946bf50e7813e4b82690c6f91a410b162a882c49d97011c7654fdb8d663f6a872c16b2b0137660348dd8811f121c047469b89261a6a669c16919a53e3603f8f8ca1c311cc98b42198432325a86bc09702964da2867c43f023213a4a4a50c38a9229c285bc051023213a450250658902015c98e941096d7018c3ce849301bb1a5c348824d0bfa0372241c439090614ecac385c31032162c5b55015886610aa7d4c3e52a9929362498a4c9eff1e9c1e683b89e4b4c8483b4e7987be1fca6c0c1ad0ff123d61fe88f50ad535fe0da85c98c0e17226bec6b31ad535ee42a81809553128455492a29a9f23542ac934c9a6327f4a354cbd88f610e49944ca58d22184455a4ca3886e5172650c433177931ee11b959a98ef31dc6508c7b0fa23292650c7b70f8a31e263bcca118ee1eec6514c8f82aa47f46984c8b808a0212616c95d280d3026a9681e48d131a241da87aa81e703cc8be425d82aa34c43a9825c9703302465c8a37170130263de87c50f6e323a51bc7d70f8228da5c0c7bd0f6a322a51bc7cd1979265e3da87bf1905252e6048c2d0f7630ba366c04723ca0ffa009c01321c105962a481650af118ee2a993be8b7716ec91b45c3808643044cb958683fb1ddc2be40139cf207f4875801311aa206c6a78f2483fb004c46a881b1e4a00ec58281fd20ca053cac3814d21ca405409690c283fb004c46a881b1e4a2c140a288d7102a234c8ee939b1af635fc0fe90e526ea405408c809f146e433c21d939483fb004c46a881b1e4a2c140a281fd0a92297c867843b2b11170601e95308027004c873939b03fa36046be863b086610ec21c90cf21ae1b1480a85c121de) (q (ReplayFast.packedGroup 6 0x330c907cef300360064248842b096a4a7a8efc43305b21e9c3068ef30a0e10ba6f2d3030042006c38c87ab29124d0a6a3cde51a8e34245de8db299fb1c7439e8cfca3af35e4239840c862f036418b945ea37717dc12285f0a2270f8c46850ad8e721bec3ee8786a14715cc8df495b8f9e256a15fc207057e0f22153c73f0f19082695d904282130b9c37b81c5054e082444382c3247604221cac0e3072a0b02555c37113111fa63f482fe92b7157c35b475f92b61d7a1b4c0e7137d04ce09983af1555075e1be81d6864f0da419350678a821992802c4e10af53e8613c84309f3f1bfc17f4f9b8056006c0694f0fa00a17cc7874d2d838a01b46964f8da476042a692cd250d920bfa0fdc69103f61a5a7c4c4730bda199a701c045047202126fdc4730815171e2e3860f07e200da0fcc2df016648740fc81e09bdf3c4c7a095171dfd2c463bb84750d66091492f866929fe17ac94a84d51621378619f8b8a9bb3185c30e91129ba31c74aaa4dc5a8de505a0f6d423014207b26dfc779055a0924a144a0195e629c436a8a008a8f151c9b1857e9b4f151c2bf492b890224aa6b4ccad195e1f3463f4d6589c255ba2f9c5f3028e39922f9c5f3028e424a68cd50f2a2213544ea4cb78e3a1c6c2144b29801a45123c0c155028e426a2f9c1470be6055484d45f3828e054c83d81470086051465b85f314be13842a185450a8e4f64ab7878104221e0c2708b291a32428c856847d0b5e278268cc6a521512ca62388b290d4a08f46b493f120d12ca63c184711aca4fc45944781828e010c2f98145196e297c2a184e12ade1d343c18d1904221e0268cd30d08fa285c851478187aa369c270956f0f06297c2a3854508e234647cf93f1047a3e4a2f9ccb7086610e42388147028a297c2708ae908be102c2bd93fb00321e0c3c085f31dea422265bc147196d369e240805715524f0408188d3237606a265bccb700d6421265bc43b210932d665a8cb70f9a32126cbc6af268d0a9605d82a486030c0418185289b23194c32f846e9b0f483456e847509ba49c42bf4317862e03526bcd2fb241d35d62a894229ae735843344d6d8eca1dc45354d618eda1dfc5354d5b8e0e0ad247ac6690cce1d342e588f48a7b14f45a84d57845e4ada6a2d33d226127661c989d89a8735fc93b86e29a7722e445b91f911ae3e842b34d2191e6224499b856a893b16ac297849c824b012404b812491b316ac29788d8987f124c4598c3f1a4134de30b8481046e09544ac8007000233949774d358b565082695c597049a1e4434b41eb8876527c45f81ea9a4b1f943d5431d8e6a0c72098c179280214ec0984bdf8a9a1e6c5ef85a49a4750040bc853b012e04ae09588269a4310d48a188b2908b1afc4228b749a2f10ec9504cfd896a508a67cccf917b21f1c5e54cf98f821f645e74cf380823e249d74ced80ce18242164ab18c3a08d45584ce18c4e1abca2946518146194253cc4930d5a29e20e7c07b039d0e6e2af87b90735336e1da873926062d243c484070f0d0bfe17f82a099ab0eac55a49bf9a4226fc5d24cd18a9a167a667c37f138d0426036810899931c04a2d432782660c9a15bc70105fa0ada07fc0ff279d2dce37a8d210bbe23ec44242098dee07145b9820895570db45554cc38e821ba43344bfd88fe1a8ca604bd3845a419a515c48108fe3bba36fc3df27cd14fe676866288c7336ca6642d78c2e123446842d5845e14fa149c255008a08bc4ac42119a12084400694cc842336cc093c2d51ba233542318d0904220a1c09382d71bca01a4041882113fa3354231829305220a5c51581410a5a1b7c1ea83870e9a26ac47c8d910936488a36fc0690c620a5436d86cf0f1a1b7c5e9849b11f128ae034863119aa118c36d86cf052205740af8cf30f1a1b7c4d58d792282351414e824b17f926ae29785ab11f11b7e3ad8da685af01a404083eb05260a5c0a28141027605cc16b8cc319a23384240933f02aa206466491dd00a228ac04642d788ae10e416b86df02aa1b144d546df80d235d469286df1bc126ae0348d171a6e351436fd33f23be249a16bcdbf24c205540288d3a85ab342414882971ba2084414382d513564f9436f82d70872355c0a38d3a935705141488297199e053c0a389ab1a85333e0a28291052e356c0aa8d3513570144a2446df85220a5c9f282d71ac201a40a38d171a6e354c99f94a31a890b5e667814719910b566848211024e0a1c041881923ba10cc03486310dbe1b3c16a82d305920b5c6b08d2b135617cc2408057134210e40468def1b8a05cc74d896f003221c622b840c824f00ec0228cd0824b01ec11881ad1f1a049c3fe882710e20234092935a837706ec0424cf780ae52aa679ccf3047a08fc6b64cf399e608ec67b42959c06376414a8d09046e365a66dc00d1a1131f667c82371b0d0a5614a8dfb1a46336c67e8c7d1ae6362c645d28923ae48b24b0c961141d31f66fd82951a4633f466d803b18fa362c29f8dad00a63e6a63ec48d048a37646c586172b350a5614a8d090422004a14ac295036e342463e8c8a9bf70a546fd4d2d83e634b2a40c43b2869452ea4083c49f370a047cd4e038c625332515c055145533968eb93de852b1abc34e86b11a12339414a8dd099cb376436f86cf1ba20a1c10885f3296e10cc7018ce5007629043a9914b1bc9) (ReplayFast.packedGroup 6 0x14d47b68f1309fa06443d085a2852f0a5c053942280ef0614a8c4039878e1de427d8077009e17b42e587810072412489e8153156900e63c083c70ef213ec03b804f0bda172c01c9033101e2eda01cc78109f6013c01c85ed0e9a172c1ee8ca11d4613548a94781878e1de403b804f0bda1d342e58f671dfe3d347a084c702ae10bc2978780878f13ec2198077009e00e42f6874d078e3d9c77f8f4d1ef2131c4f2878187ba3db21e3c4fb086601dc0278039003a17b42e58b211a8e0f1c0a287ad22b641246f483fd0f0222cc4ee813d031247740b9919f124e3fa23d6c04f00ee17b401c801d0e9a172c0aa814f101e401ca5684d50f590f1e27d84330bda01dc59085cb2542456c1e3916a964313ec2198077009e00e42f6874d1d7e3a8c7288ed1098e27941ee8ec6878f17b46d98db51b6213ec2198039036e1d347e48083103e2e6c8fc916914ce0f1c8b04ab588664a848ad49e58a5e16b47df49dd8e7a35d24bdd0450b5a40fa484d04d0b5e411a1eec5ed09f62c842208019091e14041ee843091eb1e044bd903086df07ec1b7869089f701dc02785ed0b9613ec34c47ada31641048a9919102aa131c297842e8d333d7c8c59041253a454a27dc077009e00e400c801d0bda172c318806909f60f1c21b86990f5a3bfc7a68f77098e2dd421d847f26de22cc8ee88bf1d363d546948eea8f5b10dc34c87ad206645a49ba881b1d3645347798d671f911eb621d929d2542053c40794ad200d1a668ad8f67209210ec950814525221e0227dc74d086e13548ad8f672092467c21d847d07fa4a8445b815311ae44f424f87790b5e469226ac4d51dfe3d347b684c716ea10ec2d58d3a89ab13ec8b084d5206513ee21d929d07fa279482744379d7e387c751929d1ca10f1e1e386530caa0f7421b44d582aa26aa21bc4930d2110be9c38b74884b006400e84ff0976117c215441f8b5a23e21eec71b0042006c2f286530cbe1a6423793630a96508a03bc76b0eee013c010801b003a17942f686530cbe01dc2a1934508de123c20f8b2107970d4ca1143bd82a640ca1a9c967121101de5b883cb0ed61794329865f0e0618c403b871b06a60ef4212849107ba13ea1dec021003611bca668adc86a701dc5b883cb0ed61ddc3c183c7009e00e42f285ed0ca619542e5860f06a650dc0fd847909aa01ac3d6407796e20f2c3b58777078e013c010801b0bca17b4329865f0caa172c21b842f00ee11bc34885451642107ca114077809e0ef422f8479007206dc3d680772b12305447a8fd71b8e4a6247ac45f00722efc02e84f5266230da3d6cd091a1a387c7aa8bbf09ea13ee4b3852289ab3d348b0915322623a8c8b5903313ba4532217c3cb0ed600642f6842f0e3a2c8427f9422886f0f2c3b580190c620d4c217871d09fe5334a1143538ed6013c2f285ed0cbe0d4c1decdb71b66259c47a435396e21dac3bb8783078e077c027865f0cc219541de93cb0a6e110c21b90a309aa0d4c5cf81531a123434a11435386a62ad43d643538f7a1f0c62c83531795110e22184fb184e1ef46114b7187961dac3bb878303be013c0108039003600742f285ed0ca6197c33087030caa172c38b897505fe0b24182926715ba508c4b38525028a11bc48484f509fe23d460b8ef316e230145fc8c13181e304405c87db20b1305e21b8c15177e4a847aa4c1580d6387a5dfc479239923d67a68ea3119a23d221bc4371fae3d54755903922fa47644669088886f10dca758e1e97431c5c2914b218c622e824eec5af02a6277220fcef319d236dc6ea8e071a1a352c6ff8dc925724caa1e5c01d0e06197c32985ed0036008410883cb0032179420f845f19fa2b7438d84310881107e219876b08de110420f8b2112ce34340358db6964315e40d08526956b1f54632835317b11eb662e8353179d13ee3e187d51861110e6158c2f0f7e30821e5c76b0bca1c0c38b851b28462b7428a84ba878f08441e384330e721c640ef804f004200e400d85e50bda194c32f86610e0619542e5942309f60f2c3d6852d19fa15442598443156a33541da81dd0cc2195414248f59f92458481991d92109110e3a687790eee1f840b88ac5067a4504221902320ee3cec74a91d91f6d110e3c583e325423cfc7848f291dee110c47a807d108a289c7fd84c70436162c60a47ad964211021e5c7390e32013c00e86e9267648f43bc87770fc256640b8833d22620f2c7a044fb8e32522460b846e87971ddc3bc87390e32013c00e933b247a56643c592a0878f0774330865509f61eb43f083c707960a121e3c631299a197c27d87390e32077c0ee85e50bda194c33087030caa508c90783c68f5b13ec39c871903be07742f285ed0ca6197c33087030caa1eb4169942323be0f1a27dc7390bca17b4329865f0e0618c427d87a70f3a37945d0c06908c636b227dc1dd0cc2195427d8b4907564872345c7dd12ea0b2c5a444fb8f421f843bb87790e72013c2f686550b9613ecacb81df009e0074330833d02e2153c0c48b8e89f744c489e8f41253a40a21e3c7390e32013c00e81b70d160f1c374933b247a1ecc3bc87770fc2566427d468b809e008400d925f0f661de43bb87e10fba1a2a27dc17109f51a2e0db82850d1615440b88ac509f71e2c5df833d09f62e8292fc7391bca522c90ec3b50509477e00c843323be))) (q (ReplayFast.packedGroup 6 0x2b9a1e8c3eb1b660f423d0c9c10e922aba32bc7390cad0bde115831516660bdc55d87a116a61f045ad87391382271c3a48a6e8f43517c37d8a6f14d61cfc3a442f784e20bdc4ff81c514dd17fe2ff8b5716a61f3455d47818f022c9c59587c916451e063c08b570faa2d7a3c0c7cf0f962d4a3a4c3150666285454887c50fae2a749208a948e871d3418a8a1106c229bc3e287d714f6490453946e18e72195c5ad87c116a51a2e53287c714f51a0e51c8a2d0f7a28c232bc6570f8a1f5c5b14657958e1ef455f464f80da26422ffc5ff15861f2455f45ff8fae1f445af45bd8fae2c9a2cbc46507d600cc0a28597254e44bc0a790768b2f11941f58033028a05640a692a7210515be31a949a8acf0c3c0084553a3ba22fc694453d94ae0cfc53f45378a6e0cd419c8a348a6f286c1a18ac28a47148c50d833b14ad148e19a833314210c5618a8f7889f752a44308206862b0c541f6853700d5135621a848700f216f49b543d188ce11541238d7286532b0c53b833315310c561f5916a853f1c0c2f841af9e1a3bec0a58f5a8323004c11e823b1e81060e0a9909c8253322c88c40c588e21384a0940c1810215249fe406180c23db42f68f4d07c6172c06b8eff01823d9c5ba88b302523cd49678f77098e22e48fc8183116e235c29785eb0bca06441248d0d018a115c7af85ab2ad215a47898145052e04f40b98eeb20ca387a0c1c52f0e9a1de42b385ad1ef103169a3869d282e3d7a060c5ed025217949fb8d0d0bd634242e580d70322259cab7406180c23c4c0948d0d0b9617b42f585e501ae064414b94ac80c30184184812901ae3bfc2f68f4d0b9621145878f6680c3160c09483310bda3d3406b8eff00960f8c6858d07036e172c79a807f053e3c4c04b8b0f1ece131c5ba88451ff614d40a588b311720c5421791db106e0304062944b05ce1bcc151888110a60b040c18061035e1fe214fc3ff025106461248f4d1dfe18ac3b68f35053e06447b38b75116622e48fc83291eda15343a5879b1ef20f4478983ff82be06249b243d189aa55a2194c8cb0c564ca47bb83290e96115c2a993d31e263de42d69568865314bc26387910e861e647bc85ad2ad215a47898145027e3bac0b9848b0b2d06466868d0915ba064214fceff1e9a0c243a483231e2621147b3819182da0f42094c0d71dfe17b47a685cb1e8204a47b38b75116622fc27d8f13032218ac19489c1053e0ffc7b6429f8312168ca158eeb09ea3c4414f43298b9617b47a680d71dfe3d040948f6709f63c4c0c885530c562dd445c91f902ae131c1948f6d0a7a1d2c3cd8f790a463d7a29ec74d0eca15bc26a8f788653172c2f68f4d01ae3bfc7a0812907fe3d9a0c8cd0d0b9617b47a680d71dfe3d040948f6709f63c4c14b8b75117247e40ab84c71a1217942f58f5f032256640c491f11ed906467a081291ece17b47a680d71dfe131c0ab85cb16ea22e48fc8d0d1ebe148c7bc8d0928460ca416c80d71dfe17b47a681291ece1acc0c844fb89f62112291c5b121b10ffe5ba88b923f2055c263852f0ad216ac7af41299a1a34242f285eb15ba04a40b0829b07a311d43b5857c85370a5c95841299a1a17942f58d0915ba3d0406b8eff0bda172c7898097029213ec1e886d90ed60ffc45991db025205cc291923305350ffe7a68eff08ea0ffa291d1db117e2d4429d8f6d14aa168c2478eeb09ea0a7e7aa8da5280d0a6e1e8876b0c561cc47a08f1309f6035c77f8149012e34342f285eb1a122b7423a85ed1e9a012c6858d070b961d2c3c88f5f07fe22ec45988b9125a476c41b8b51025214f4222844f0a7605cc7b68bdf0f4615dc7bc8f77097a1a8c06080c5017e19fc34180e3053e0a6c2ff8f5487ff012c1ff84bd0aed0f467a08f1309f6035c77f81491a1a17942f58d090bda172ca118d091a1a29ac77f809707a222cc8ed8b51025214ec0b98f6d08ea259c05f835309fa4b2c01585a3080e1a2c220852289f70c3c79a43d19e9a012c9ce83fc823b013c156824902d2265206bc5ed1e9a387c02085cb07a21a7406b8f790d5a3d7c9ce8f7708fe531a06bce1f023217ac2f28d0d009e0f747b383d10d3a193c32a86570cb2035c2f68f4d0082172c08e84bd0dc20ff445988b923b647e427d46e18bda4e747a646d38a8219b208ece1f00820ffc45c91f9273a047206bc5ed1e9a010402780ab07c6343468485cb06620ab40b4838b1bde034c7cd80d700fa14d401980a1097a508c1ff8749116e3cd423788d708f2224c3118f7709223d5449f8f5e87a317b47a685eb0bca343402783dd0232387c0208d090b960f447bc939d07fa22cc45c91db23f213ec25e84d9284604743b6805a823b3d9c7a0875713ca3db49908f1327ae047227dcf67009e2814789853509f6035406b8093055a3d049a88f3489f705140b48f410eae15ac26ac5b11ebd0f7608c83dc87a317b47a68e1f009e343468485cb07a23db427d94230142557c7b384d51ebd13ee1e88f6d0bda3d3470f804107c6172c3b290e51ece39e49ce879907fa3ddc9ae88b289ab010421d93fe87a336fc6868d090bd654fc9909295284615343b2879b0e961fcc1e8921487bb13940b58d86878f1e9498241918b962dd44598191078e1e843cf8f6d1eee4ca479a43c785b61b8436983cf0fe50646263874d0ef23d040ab842f0a5e) (q (ReplayFast.packedGroup 6 0x2b1c2668739138a1e1c3838a56850309fc1f883eb05020a7c3a1827f062a2b0c1f591670eaa44c2140c1b711721d0c13f83f107d60cc4140838106f607645618a5713d21bcc17282a312fe251c2f886fd0d050a0645c810d02ce1d0c13f83f107d60a0418b82af0be10c5e5618315006a00841c281e10a822afc3da91cb158d0a061f883eb27ed043645c874304fe0c541f58035004204341408ac30f1e0dfc1c0831703c207a438189870a821e1432b8aba862f1d0c1408ac304fe1e3c1c0899514350436086828184fe0c541f591670ea606561f5915a821b22e43a1827f062a0fac01a8021021a06543c7837f07020a040f48703130e1b843c2428184fe1e3c1c0831507d61d2451887d91449065608686550629043645c866d0c221054086837b28bd043620a8a77021a0af41f5802100661bfc57f819513220c5c4a4419587e20fac1f685210a3207dc41b8ae6821b29dc13f85f916761bdc1f58a07038a432c086831508ca0fac22e8b2b0a3216b486681950b4104361f583ef13220a0428886ff09e62c4c05580e70a36193c086428193220fac010803315fe0c5c14045f987e20fac2fc441584fe0fc41f584150f5b1bf42f84415836e00d4010831903ce0fc41f583ed057a07dc37f8b4b0f5a148428c841515cd1eb659d85b915fe29dc5b989908c2300d401087ad0c220c640f445f98dfa17e23d6c66d146a09fc4ca466d917209fc18a878f0df61e1439f88bb11ea19b458d837f070200d401086fb11ea07a41f587ad0e9228423d6c7c506fe0e0401a80210df623d40f4833107d60b8c37b87ad132a28b450a8b3513be19f486590b1054618744408649112e248c49491f9274126561f587488f5b0fac8b3466d917209fc3c7837f070200d401086fb11ea07a43c2873907d628e453d866d167e18fc3d648f587e20fac2f8466d8df609fc3c2873911721e3c1c08a39006a0fac010866c91771bec13f8785006a1e3c1c08739062a0fac01087db0f8e28e4336cb5b22ce2cd4336907c91731d0c13f8315134a22e445d89b7135e1f4c3e389b9137a1bec39c878491771d0c4d288bb062922e63a189a5062a22e44db88bb8fb226ba45cc743134a222413f831507e20fbc38b89af0fb61f1c4d989bd11270a544ea90ac9113119422a857c90a70c54010803301a6036c28f878087530ea493447ad838e43423d0c0e3137d1d2683e916685ef0fc41f682f68e8709dc14183d504fe0c541f5874322ce1a948a9474387d628b48998889046e3bf4878472b940e2cec91f8a768da723d4a4346cf846e440a343c6870d9e2cbc3da8b2a8d9f1efc3e58b668d0f2d7c5b187b9164d1a1638284f28d07524c55f461387e20fb434386128cfb28a40e081c314d1193e3278ae68cc319845b387c7165519863e987bb165d0f461e8865596be1f64595453f876e2d221aec54106b914de3e58aae87a31f343d642f78d0a182a16cc7190e7229aa140c0b9201d09fe17b828105ee0b6432a865904fe0c541f5835d050644c429b83d10a7e286c3e68a348a7f0fc41f7866115322b0c1a387c114ee14fc5b3466187e20fbc1aa834f0f6a295c53f8ac70a7f1c2c91943d194622d7c1a78abe86bb0fc41f58035004219b4181c6fd0bed0b6617b82d904fe0fac01a802122620a04137827b060607948818a0d045a004a17bc27f05b20f441f8846708aa00bc22e864d06ba199c9358663048a14fc115864d07a20fac89891692206004c8ad8f4d05ee056433b89f1213914fe16c831507e20fb430583eb168645a4351915287a30fac6d9435d88ce115418a835d0cd236ac326827f07de508c1e8853e8c9b0fac6db453f862a0d746d5853f0c2300d401086d28c1f15040f0453f862a0b641f683f10c1614fc308860f16c61f545974611968e1ef45a7460f87d6165e33a91688a7f0c5416c835d0d06119c22a86690e7e0fb41f8860b07d62d4c5a18b5b15221f0455d853f04da292a29fc2150cfa441a1aec3f107d646ec33086fd04ee17fa181d169220609547e442d984fe0c5423383eb08ba0fb435793b5060636cc16c836f07a21e0216cc53f07d60c0c6d983ed229a09fc898845d08ce1abc9da846508aa0fc401780330cce49ac90d8663045651e4009874d1e9a0bdc2cb909d1042206445191dd0e86184430782d9118e1d241ae92c7028638147e4461184560c54233845d0c221a5434888c704ca1e843a487d5157d14fe1f583031b6609fc898845d08ce1abc9da831508aa0fc401783ed059a183c34a8691049a3f24881853f07a22b44333921b0456004c7a681ad0b2e427491a8ea28a7f119c22a866904ca17fa181c45d08ce1abc9da845507e20fac1f683190592193416683030e56183c53586cf0d221ce429f46cf88aa0fc41f583ef296217dc949464d88ce11544ba82a10dfa198a164c2c90d9e0a821e8c46708aa0fc4017845d15a21ce44bb427f87d636dc1e8827f05020fac1f68ef30c9919ae117892a8c9b091c233845507a20a546b0866b07d60fc42fb870b07da11043264845845e440a326ca1d13da296c0e0801284ff091c233845507a20a546b0866b0d5e00d4010827f0cda06dc1f683f10c16193241bcb4b082b2c4c20a914c8f5b1f4c593464d87d60fb42208ef313da2b8c56d8ae703e6193213fc31507d60fb42a0827f08823bcc5518ae30f9a) (ReplayFast.packedGroup 6 0x2bc438981f507ea2b4c2908985131a038c8f342a5872a491a13fc659082909d61f583ed1de5043642b887e816b0c543a180b5021a071e3308ac715861ee4557410d838e09d438b810d028a11941f883eb07de00cc37d827f042229ac4ea873f02820a7e14f85f31e760524785429fa04640040a68ef884ff09d437d81c7021a051413f846708aa0fac22e878f0f0a2a0436941c7853e09d40868145004200cc0e340b584ea0c6413a810d028a008401980b5038f51f406d40b58e860a9405a8a57158609d4086814504fe0c541f883eb07de22248ae838724661bfc5538565038d0a9613a86fb05920b6205ac275021a051413f846508aa0fac0108033053e02d428f857f01b60a94086814500420a7c0198275016a147c06d845508ca15fc1f58a7715fe02ec8188561165502d605a810d028a0a7c010803301a6222413f83eb054b459c086835107d6146456440b5821a051414f80210066034c3a1845507d6264453b80b50692408c1c385fb295a2a24172429f863209d2140c31716ae1f6c5954275862a0a7c1e8829f021a0a0413a831485030a7c2668523054a0a04148870705b1148e14f837b87a20c5214fc743062a2afc2918743157e133410882d90e0e0a7a152c10d028a0084019837b054913363a18315099a2b02291c53715850dee3a1831505221c1c16c837b05221c1c16c84cc853f04340a2802100660a7c152c0db09ca04340a280210066036c382874304fe0c543c28739099a0dea14fc10d0e8609fc1f583ef0502295c17486ed053e1e3c19889c5128e25fc1528685154d0a7e18a8743021a084414f837b958e1efc557429f8e721c640a2846508aa29ac382857885030c541f883eb07de1f643e087d705021c1427984cd16461c6439c829512cd0a06086827f053e1e3c1bd82810a3304340a2846500660b940a094ad0bf50dee08683eb0da609fc1f590350f1e04340a2846500660504190836b20363be4a568237260628e2172c3eb0da50a7e086814527a10a0658180bb14f509d60a2846508aa0fac0108033099a2c9c38c8739053e0a5453587050e0e15e406d8afb14e615840e3c0bb2061043613f83eb062a04340e383f10be21c0c17241c786f6071c1408315006a00840f381e90a321f5c3ec8275164514661bd81c7006a00840f481e7021a0a0418a8b2704ea0a7a1bdc315021a09fc45c828106f60f42086c1c704fe00d4010810d181610561f883eb0f59043618a810d0502080428c81c7062e1052086c10d08ca115459a85de855f00d4010860f03d1071e08688b9038e0abca2f816f056d0abe0e38281117209fc18a82af0f9a19541bdc31506fe148a157c1c7050222e413f831506f60abc291c70713de13321bdc3eb06f61d2451842af862a09fc1f587430bfe459c5af8755217a09ec518823121e1071e15781c7062a0b961e88280838f0abc1408315038e0a7c2de8b22853f1f6c3ec8b52838f0c5414082af1172043426687190ae60a7c1f883ef052a275429187d914e617d40e281c705ca09d451845f5899a11541f590bd06662a544668ac48a470a5418a84cd0e321ce453586e526ae29945938a450a4627dc0e293c68a470a5438c873914d61b941718725128e25fc59c8275144913362668b2f0f822c9a266c7d90f8e2d8a172c9f70fb2280a157c28104fe0c5415786fb05ca133485682bd13ee1f1c505451985020c5439789ff0fb627da266c717021a0fc41f782c913a90b9615786fb1172043414f85cb050209fc18a83eb05ca1b6c6b78787070219f2172c6fb0e2e0fc41f583ef13aa29ac856873f0d16071485e833315161f1c54e42af853e172c172872b055e0432172c281062a0b9418b831504fe0fac8b38755053e190c08688b9099a09ec50844cd87d607140b690bc862f1f4c3e88b2285cb0a0418a87d3021a27dc157c46508aa177a14fc281021a09fc18a82af05ca17e414f42e587d617d459d87cd166d0abe1f883eb055e55c458d87d9166d0abe1f883ef0e2e17e458d87db0f8e2ccc4498b3e853f2cec3e98b1a850309fc1f582810bea0a04086855511721d0c18a83f107de2acc14f829505ca2b0c2b98aaf154e1bd415789e9166a2afc3df8ac70e32275428c8a57138a13340e3827514350abe3a18ab305ca2b0c13f83eb053e459c14a8281021a22e41f883ef055e0e0418b89d50cfa35c2157c743117204341728ac30ae62a9c37a8aaf0502155428c8a57038a148c1578abe8a470fac140874305ca2b0c557851914ae071485e827f0df61e1c39f8a7f0496148a28cc74304fe0c54383945f0f0e2afc39c87bf158d0b963a1827f053e0fac8b3864304f6286a14fc10d11721d0c13f831515760a7c561874305c90a7e1f883eb07de2abc3e187d5158e2afc38c90ad13aa0e046dc8c7d14350a0645c80350502008414f8c0906621d0c559810d04fe119422a83eb22ce0c5c52b81e90dee0e0428c8abf0bbf0af437f8576862f0dfc1bd8ac30c86286a14fc743062a0a7c56183170a6e2afa28ccab3036e0fc401a802107da295c0f38b5503ee221455b88fb0b72177a18bc29f050204342328455006a00842bb86ff18360af40f342e5862a2aec3e78aae853f0a04086855511721d0c2b98aaf154e1d0c55981b7006a008414f8abf0e5e302a14fc6f50e8609fc14f8314855f13344e2429f8f7e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x6dc05585bd03ae0cdc4f689a705d62194a2083c905860acc4be41d982122b4c5518adf0fb60c542da846708aa0fc401a802107de00a401981f115ce1fdc23181e70c62198c0ec86fd13da48cc37182eb15061cc419c83c31156233c3ae895b0d6e1bcc56585550ac6296c13880d1134d079e0848ad315462b7c3ed831503e21fdc1f883eb0f5a07c40848ad315462b7c3ed83150fee2b9c1f8803500420fbc1f68ad70c7a1bbc0fb89ed05d6099c56d91c5147e0e4c4578a8324661c040f3426795ae2b7c4f6846708ba17f42dc81f310c6070c50e8267147e1a5428c41f783e22b9c56f863d02122b4c55187db03ee2b6c1358a3f290619dc488892f0d4d07c6231810915462b4c56f87db062a1f7457185b507e20fbc16c8a490e0e296c1d092eb12a2203447f410982122b4c141826d04fa09dc2318adf147e27b450e81f106ca2a0c10a839905e62bac3e186790e6e4d8443e825a85e71f8416c83150df61f54571410995ce042417987e515c61b9c3d983a3034e25f41818945112e119401a8021005200cc0cf81a51392269c09e831d158a2a0a1d1cae707b204221d0c9c115050bce57381090f66119422e8aeb04fa27b42ff859f159e0bcc1d08ae30dce1c844a2895f074617e21d0cadb15d62b4c2c4846708ba1fac56f86910cea46b2179c5ff15ce04243078aeb15a62b3c2c48ae70e6604243d98ae30fda0bcc30994a1147e25141d08bc28bff2b9c575873302121ecc56985ff15b6183c57187ed05e6184ca508a3f128a0e844af8797068a160c07e89c88c1f1fac29e45ff95d62b9c0848ad308ce119422a845d0bfa17fc3f5851115be55143488acb0cea4e6a2ffcae715d604243d98ad315c61b9c390894512be0d142fcc19f1391075e199833514b6075c50e41e783ce296a1d1c3a30b2651ca2fac2910e0e1b8a2f8c71719cd177e39c86fb246116f689c85bd0575171e19988ff227216f68a288a90d421e522b2c0d10ac9167637d82d8819b033438285648ae71c1416c456587d60fbc2b984f28a7b0fc41f6802f0c1514de2ac888c8a431bb429043298a6e0ca2017c467004200bc014845d00660fb40fd85c70d2114de201853c8a471c5c38c87ee8a430ba4a0792ea81fb0fbc1f680fd0a190c0e17a870e85030a040848ac283b3119c22a83f107d60c0c37e81d92731146633b91b48a2b162c58b440386960ce452943c387220ce41e1430387e20fac18142f780920bda171c40305c513b60208c42899b1ac436f4415848e515a202c71929110fd61a78be087a3011c1fe43458f72518218ec34506390e5637d87e8870f124467641098e9a04221bdc4350c3d023e01d808e86bb0cc44a943598b6a2dba18bc48716d50c46116913e85ef08e475e42e587c613b2171c05321c10b2623a8d7c855f11d46b54289808a4e2213fc3e52a950996384840483ef0fc41f681f6838f3a3c21d911a82130a0418a846508aa0a241328aaf0f9e2aec13f81c70afa0c6408441c785120c64140828904ca0c5455787cf157609fc52b81c7021109fe13f8ab3016a147c55383f50a422a8a084ca57062a1f3c55d8021006625e40848aa701b2157c05c9048821309fc55983eb07de1bfc28d84f3057a2a8c05589e900da04220e3c28104ca0a2418a8aaf0f9e2aec13f8ab30dde071c56382f7156e119422a857702da058428f86ff0a362b144bc82bd154629fc17389e9067e34b2138c3eb07de1bfc2794265862a071c14182e3079a0a2469282830512119c22a845d07da0abc13286951016198c14483ed0506119c22e82af04ca1a54405803504e20f540108c0b04950abe15782c885c72d6c3e78b2e855f0a2418c82ae8593119c22a82830cd20f5414481c708ca00cca2f82e313820b240d1819902863e7c2328455004200cc17242c987aa071c2338455050619a4144945f05c62704232857d10a60b22172c0d90aee05c2171ca3914f60d5418842c988ca00cc0a082c906221e2c4cd42c98592266c1a28a1485930d641a1899e85130c5416487cb05020a2455742c985022afc144c31505061e020e3c3150f221a1c18a81c705121edc3dc8b2285132d5c3e18b2a838f071c14485210a36264428a8b2b06322bfc5898a770b12039c05c82e711c61c8a144c27f038e0b9457341c784fe0c543dc8b1b062a1ee40e3879108ca1154010845d00660a24290851b130a145418c8af10aee2c1c2cf8a6501b202e482790490b264ef44e88199135d0a2618a87b9038e0a247cf8af085130c543dc80b507ea2b4a0e3c791038e0c52140c31507760a043c881c685030dec18a828904fe0a02144c31505020b245b382f716961c4c18c8a7705120b8c1728ae70a362bfc18b82bd0a2a14843648b1313222e9c0738a4f174a0e4c0fa89ea862f29dc59d80350042281c0f3c1e7247d0b9618c8b3b016a00d401083f515fe1bfc15e81e70e550b2618a87d306f60b2433082810d121b2415e82e485930dec16483150fa602d41f883ed0cc229142ce8393160e1c5418b854106320af40fb8b1b14ca1bfc58f828905c62bc40fa83f515a614844c280e71e850c5e18a82e505010b261bd83150fa60a0452289d105920b961728b1b04ff09fc1ae42e58b9627dc01a80210632079c91f8a6485930e4c18a87d3016a0fc41f6854106320af40fb8b1b14ca1bfc58f828905c6) (ReplayFast.packedGroup 6 0x16e445f88150bba4de4276890f01ce0bc4421429582b22b92147c6a50ea616c450b84a285031a94252427580ae120403d803f286a2aa425093490406081446a88d3139621bc8ee808d01c60e7c418883310f6096c0d682310c3a4d6c32486470e6a1bbc2e788ef07ce005c25792f084e309546728e6e84df1d9492a42678a56031c29441d980ae120446988d723ba20548f7808d275e4a8c129824f01c62c020cdc1e503c606d438686e2832b0574a474133851a0a3c3fc411582f2122c0a792ac818f1c2455240c3818e001406140fd80424b9420385fa81eb0be40ed922e819b010c2f980888067387c0aa8e50805f52cc6148a0e8053036c28e80d280434f6c1f583ed1de600bc010803300521a7423283eb08ba0fb48a68ea3127e234c8a18fc8816b11ec8a193d480430084019c02907d6454a010c0b505860fac1f68ef307d600a46db802f052a00840198ad30b56162c8ad89c92abe065c09940b580520fac8b0847d005e00a423283eb07c200cc0ca896b160e03f44e880b50cde04548b38617269a033446a88d311224dcca978591210603d459740b5816a00ba0cac02f00520fac2d5811522ce06540178295004200ccaaf81d902c24e3c099819b1ba107660ec8266816b00a405a83eb0d6245a2133c02907d642120ecc53b08fa0762099c46508aa04ca0ecc029016a119422a946707d60f8481991310292212c88141338afa0a049e8411580521acc05a40cd805e0a5401480b500420fbc01983ed2abe033438e850d022a04cc3f382810a5504ce1f783ed0a1a0b3c38e8029016a119422a9467004200ccaaf866f005e0a541f885772a1e144427181a5056a1fc491e832900520fac89840cd805e0a5401480b508aa0fc406687190fc61f7c29481a12a1d03d691e8142806b1c745d0402f84ea03d456f8211005200d41f582d915d600bc29e859715b503d656980f51596119422a8ae70aee157c0ca4035805202d43948ae30dca00a405a87b30e42251c28b894d11f62b7c372826701ea2b2c01481d901561344360803504e22b9a01ac0ab15c61b243728029016a1ecc381803515ae296c2ed81330c7e27b41398a1c83b3099c07a8acb00520fac0ec826f206507664a3851701ea2b2c0148ae703b209c62698ad284df1b2401a826e83b303d456581d904df296c05d80b9135206844be41d995ce2b7c014846708aa0fac385866315ae18f48b340f5805202d43d9846708aa0fac13a8adf01ea1b9438287290e121c342758ae715c6198c56b8a5b05d21c3c31e894d128e40d447d88cf0bc2176c14e86bd0eb903d61378275042229ac01483eb15a60acc2b9873f15d62a0c13880f522a216242c681d881eb00a405a87b30b0603d41ce85110a262594571897d13ae0baa138c27504de084453582b30e7e2a0c2b98aeb005202d456982710f6616ac1ce896513ae0b0c07a85110a262b8c4be82eb85ea1c9a161c02907d64582159c27515a609bc1088a6b04e200a41f582b3058616ac8b042c384de09d41088a6b07d60fbc138855509e62b4c57385631352034401480b5034a05740b48aa30fe62b142019138856700a405a80f50f36550a138c271032b00a40ca427184ea2b4c1598adf005202d43d983f107d60fbc1f684e50ece2b9c13882c30a3e1444305897d159e03d456d871501ce0bac57587e524662a8c54182ed05160e4419c83c5115a20cc300916885d700a41f585890cea458a161c27515ce11949fa8029016a1ecc1f883ef15c61fdc3f68aab2466296c3af8a82856700a41f583ed22990a0601480b507d60fbc38284f30ece29aa138c029016a1e64017426f80521932133cadf0052119c1f5845d0e361c649da8adb15d619d46dd41f78b5648da0f8c47b13f64c4c20d41e78082529a0ebc1a50af904ce0e2852080534f6c0144109a8be05a415b40f588ca11743cd859e819f188c6c140cd819a2cbc28a89da819b03344e88589139903362c68593160d00a613a8028806b0fc41f785f48053075c14a8109005200d43f1859d050100d608481d700522a8c5698ae30fb20bbc18a87df15ce00d406694a112a2203407a89c926a60cc41a580cf14b503d608481d70052066c01a40cd95c62b9c55182ef15a61f64565855f0dd6253c4828ad307de0fb42d98583280900d62958aa315a62b8c3ec83150fbe2b9c1f883ef006a0d2c19c8a5b15061c34919403595a62b8c55187d9062a1f7c57389d904de28fa014caa315a62bac3e38397062a079c57187f105de452c5698aeb03ce2b8c17787c7052a11941f7845d07da07c40668acb0dd6251491080290d72296c1998a83026616944e480f5161a2b3a014c33108ca115401a8021005200cc4d3857906920d3419b8a5b143a2a0c383865d054d03361988035004200a401980cd019e269c1a48a5a83e30fc401a802107de00a4019852b0e0a3744371873f15060ccc19b8a5b0aca269a0f3c7c7062a00d4010802900661f9c57381e706620d3c1a8834b067228744d38a5b150633240688acb07360c9c4e441e78f8e0c543f38ae703ce25a44068963119e1ccc8e78acb26aa0bb428f897c83cf25cc1a285830b1207664e480fd159d075e569810915462b7c3ed831503b21fcc3fa86fb15d60e5c2da83f1006a00841f780290066118c6b68a490dc61cc439f8a830b8e296c17e94791992)) (q (ReplayFast.packedGroup 6 0x51c23d89e1010a206445f940723ba4bd42c5881b1ace4c3434e852089070114042881d102a20642df847b261a27844118391024a38e402e927300e208041028203020622fc23d937901ce3f8c34e863104221384a4c85f12132120c327866f0c4e4ccc7f7810f14e9193e7fc86a31fed120e45f847b26f23f8c24186548b7f0e4409284390b7e08e42708c951d3116fe1c884330872049402280851042217c504847509c2394464a84091d3210662e5942f1d190e460228289108a11ec042930d1032477445f8fc90722154c8b4428988263bca092c12525fe193c02e8045010a207440a807108f6206445f841901ce106c389807907ca04cc410880324e6080c1028147051219bc7fa82e985d23eca241c66f01ce01e423d83e50b0a23442df86031f3a24642418f8c8513051c7fa82891fed195602e847b117e106403c85850d0a3fda327d2ff008a11ec04289e1261a206434e91dd117e38e497a94070aa6162c290c6551d9d0e4623d930d0d3a278497a8521280e162c8b04125886610e4751847b07ca38e40318a0929323b347288e65024a3a32061c29d02a6030a0a3c063008a01e423d83e5010a27849868cc724e620642a982050406477445f8133169a4bd42c09407073e038c389858b10664c2c307887b028e193a1afc05114c10c4e1af836107222eba186c36106be0c4c18695a88d0b0f94342468f886a474c61f8f728d1710d48e98c3f1edd1a269b994ce8d0f16144464685911a22fc9ac4683a93217ca29bc0790c3a14dc911441d8926018c8ee88bf23de4bd412681730d2a107457e467da932399a336c6a50b5e24aa330c3090126270a32ec1590c4115be2d5852f08f6010c0aa9375284223e42b788188cb3189c53c46579f5e32fa28cc06323ba22fc8f7851925e919562908ec68c9f025c926825a815b02b400b464d8a5e16ac54994168c87209c460860e8c7f477445f860e8c6b412c82e949f0d864142312c0630bfe113e400844f2861187e02485fe8c2735e490f43e187c2527a308d49f0c1f4bd45a68581280e0e7c0fa80ed0302245442a460b8c4e30fc93f4601916622fca59804100ba22f440b807303e64f8c23d937901ce154c99945ff8292025c03e81ad061e1ff44248b508bf3209c46088d511d2537a1f8c06307e117d61878011104d17867f890ef13ce37f22eed5672601176e1d0949e8baf506ca4f45c78926171a2e9c24927d9058e38c809f2b32270491994d90966058a2e7c3b726090be602082f88b8f1534317846e8b7b188c2b245bb88ea101c62492cb02223de21f6c3ed1e690046423886f00210b3e0268435059e11ec21a804d298d13c627885768b7310d41f9847b13f63c6c46a88d3020622d445f92b326f212f427a84410a490c4602483108b3b1df460f459791aa234c43791dd26b64bd41848bc4882f1c4c38a841685170a2c11345938c4a224217ec063293a1a84469934923ba0bf497a459183ea4cca2c6cec325d23a222c4ce990eae3b422bcc493276a47cc237457387fa0fec37a84bf0b7515ae02680128acb01f4983453d8d5e14f22b1c233010d151e7d78a4c8a7b091c3b693468a43124c0428cb91031127603c89ab293618d4a0b42f58d4a16c4a5f427f8c2e1a84031807b08f60f94a4e83ef2692127446a88d304b209fc8ee88bf0a624bd417a84188a3305cc126869a804300846c845178042151a07bc02101ed03fe01080fe8a2b008466d40ef804203ba288c021272d13ee01092a8880f008420344ed80424b12275c0212505138e010936289a700849a244d180424af2257c0211fb1129601091c688df00842374037804200da233c6170d4201e4022823d267e290440c881b1a9e3ea202cc059123e2ff2232c0a52845118e99692a688bb08b47374455a8ba16c446989fa8807213c88943f1926a496a1f7d20b29390fb6974931b29390fae21a847b294a175c0268c3f0d3a531a1f0c9a111a50f6631386ad062d0f260bc81f6878b44d46ae43c38a5e16ac2b543a3889a54821ccc05d0a8622c41cc91bc874300fc02e83e511a604cc199c8d3066622fc38994b2873305cc27a808d12ba4de21cbc03f11aa234c46b88b5102a0ff41fd8073037a17021a8c1491a450d3621c83fd19e622cc100830b28ba1a3ca458284869308b413843458b164de2193c07b007e11ec21c83e511aa234c8ee88bf0aa62d3497a94b326f250cc12b867b04b203b4102889129220c9a199c07b007e017423d843907ca235446988d723ba22fc40a8b4d25ea52cc9bc807303ea0e7c07682051066225442a891b0c0616fc44893730a6a0602194c22d285d0c9e41985351af50c7601e8016862b16ac87d430b80ba477445f93df25aa52ca181c8d323ba4f7c0fa88d7102a0764039807123860bc490142fd861607d421c943315520bc427d42f988f610e41f2893f0616531c9b7943311aa234c46b85b90ba6243497888bf102a244c48c84a926f213b447788eb01ce4b9a17ac0ed0302215447384f68587010423d843925d2076441382c328210bce23d8439298e4dbca6f830b286616e437a88d703e6205443182f109d90bbe2a191bc85d71ab484c42e9835a08c430e8bb31fd90b6623d843907ca527430b92d2859f0ff42a988b2858722d499790ea8567010423d843929be50cca63936f0616234c46b86f5098e) (q (ReplayFast.packedGroup 6 0xc7677591dd25ea05cc031807b05860f94358830b28ba1e643cf845f171e3b8c049831d1e010c9e161812508f6238431386af048a3d242998f4b064e124c2d8945d26e114ce67d862700c601ec092847b07ca0ba42d5852f293e234c8ee830b28ba4bd492d845308be08a491581731e16348439c8297028a04f2290c2c3024a143e71088e11c2912ae92c8f74893b16ac49e43999a023ccc6818398866713a4aad407380fe010402e8439024a06dc23d83e511aa235c45a83330732205495983fd03e201cc26284bf17e9121625e852487db138432242c385863dda1c8c1ef002e024c0588f010627013caaf42fd82be0c8c09f42c38586104c09282fd1dd60c4c2198ae91b490c4e1f68f7485fb3bac7ba8f671c3e0f94350807b0c2e1a247b68d071a1604940db843905fa0fbc01e83131e250b0e7bb82c30722387a161c413024a06dc23d8e1f0872341c7758f67090a342c7a682c31e6912166838d0d048a06dc2398053159a17b492292250a1e146c5a08b311dfe0b8c01e869d09420fae0ec8f34874b0074a04439980fe010445a8333256615cc2ab88908723049492c8f4d008234343188069036e0bcc5888d76866714cc2c943279e960f647a84317880e0444965430d985a4bd2174c47b104e230446a8c72830311cc257410d84b604340c042cf88ea13940b285e084ff0e3415b87f683eb1ab46eb412b998a426471e4125824a0ba400981f507223d9c6838d0d0872084423d8eeb02563ddc199849f094216c434e8f7903870f7c3ce83170fea11a4317862d0e521d1c8de412b84223bac7b3803f1a0e342c686805d087211ec13f832708aa3dd4250932b00e21a747bc81030742070c7a6847307323c4c0958eff2a7e071696d922483873bac21c847b1a16341c19384a10aa622cc44e803f00ba1154039820526563de424f82cf2566493c2e585d10bb2070c0e284bf0abe158477f8fdb26424cf41868f1287431e6c3b28e78825714d423983df042202ac04b814b025605cc0d481711fb610542f48937252904ae09592f487333bac0c4958307423d021c8c413024a07d400982e908723bac1cc8f4d08820e447ba8475161e16747f8933d05723bfc14e83a514b2101c7bb4399824a07d47758d071a16004c174843908f613841f58f77073216ec7bc8f750d4a09d21f5c12503ea150c52f816d1e823bac00982e900ba0e820fac2e907d604940098f6d1e9a07d477543eb824a3db46838d0b00260ba421c8485093a3d9ca4f832707d512760928f6d090a0ba4009803f00ba10e423d847109c25264789925b02f220a431c88c302064de427a8527093a05b46b283d527b206a44f38974893b3c4c7a085e106a23bfa242c1251dd5119e2498cb888ab10e440888150aa64a9220cc7d9188d07d603d803f00ba10e423d83e523a60ff420c91dd117e04cc1a28b4d25ea3f8c9bc89fb02fa05ec38981f50b1e235446b8891102a19ec0398907040a48a220cc439007e474c1fe92b30dea01ec02e83e51022234ca5a807313f6527c10281bd0bf2005c07080b10956237a1f5c07b0872176a1a2d1dd117e0d1497a43a580c60e861a48f34872310d473683eb1eed0c7e1ec849308aa3892189d3211dfd0ba60928e1e85771a943a98d30824b50f40928012837322fc0998fe30e26023a0a3c16d1a3104960928391008a01e423d83e50d36051c115823d047208bc73a806305760ba404180f926ea05fc1ea8e8d08720e84250849f0d3a16c424186a70a4218fc4988201040a06e44088841050a01c4126810b169a03849a542e980c611ec40c881d1036477445f881511aa2d3497a8e8d087201c47f193790942127c6b380e30b210aee34d8e8d08720e84a4f417fa0f642dc40741478d36049c02280851042206440d880323ba23540bf8147169a093467482bb1d320c7c76382e91d9a11cc12383131da216c45fe8a210c263b3a18fcce923ba4bd40b98b4d00c6049c022807907ca0454a0b949b1cca1a7430a867302be3b3c74681ad0c3a1fe4766809308e6091c09e853d25ba199a15dc045010a20648ee8b4d049a206c46a881f23f22084401833105763b1c1748ecd08e60c4c76885890b622ff4a828ecf09f63992189c6591d9e4a2474642e9808a021440c91dd25ea05cc5a6824d08ce16fc76785471da10aee0ac8045010a206c46a882110be206403c949f282e526c24e89ab08661a7430a8ecd0e9a11cc9608663083239420bfc045010a206c46a881d102a206445f882110061a6c03c847b07ca0c4c35b8e39087201749398fe326f201c425089e102660814101871301ce16c4174933323da1a1433b86750a6614d429884f711ca23b444c880d10b2225418f82bb02fe0e92174c46705d10c4e02280851036235440e8815103222fc41088a300f211ec1f281590d6e38e421c805d24e63f8c9bc80710942278410282030e26039c35c81330b624ccc2428685053a156418946b99146200c233936d05d11ade40d88d5293e10e471c469b9d223fa40a38ebe8ce3151c8b545918b62164232ac0e10215051e21c81468b7f16c4352892a8a434b24570814f0c7e2042241c43900f211ec1f28d671036020c2ad88910ce619c45a6895d1fc50e8621c8063008a01e423d83e511a60e8445f8133261e0c9a092c1250722120c2708c9501c9120e2df80450906) (ReplayFast.packedGroup 6 0x211c40d814f0a6a159407c80870436001409741eb9cca053c73040e79d020564744407186a607c401e81eb00e200ec99a910280e300f41a981eb0076017421c8079024a06dc23d83e51032207440d88bf102a23549bc8fe3089201c4a4e849f05e207cc073820710c2244491086030d82186434384f683d707c41a9837b037207ac8b340ad815a01c20dcc03d0076017421c8079024a06dc23d83e51032206c0dc41eb83d60dec03481f1007a0d4c21c812508f62c14507814504560b64250869d055e0acc172916b265645a2172c14508ea487c9f585eb0bca1dac6db91c115ba0a6a16cc03d0076017421c8079024a06dc23d83e511a6235c8ee88bf0266205420b938085670d4c01e8a0f04562c140a2843903d611ec23a87830566205446b84a10d3a3542159c353007a283c1158b05028a10e40f58125264a0acc0f89032856727e42f941f183e20d4a13dc04f19c5085e0068ecc83d70d4c0f5915b03e310e415941eb86a610e41bd803d024a0e440a2814f03e2090c0f593251022205422a91dd117e235c30841eb86f60d4c1c881eb069907c601e837b06a60e440aa815903d610e423d806304f636846cf85ab293e0efc469876111ad07ae21c847b007a00ec031807907ca135457a82e5073222fc099841703d60b643b182170c7d07ae0f581f0879322fc2c085fd23ba4bd40b98b4d049a189c357945d0d26117c91582290e321ce414b813c873310d401e88b311a647842b089fa872300f401d805d087201e409281b708f62c144a08819103a206c45f881511aa4de47f1844900e2527c0f982f101ce081c4308911244213dc36085310d0a180a1bdc35308724e8c01e43539d4610d4159c06b007907ae01e847b03d604940db82b3086a01e42ad85610b6216ac8f088b3117a22fc342881726f23f8cabd94b501ce07cc999434da2b64efc01e43458232545a0f8c05d007a10d40f8871306f50b964dd856113c507ae23d8435007a4dac40c88bf082e206c46a881d116e205495094bb00f2017417281ea864f00f423d8959169a001c809431f8ce2458218ec2ad02d24ea2186c4e521ca149c1ca81a886173e440aa8fea8607456c17cc15922610bce82a815523410b0e31d84df29b10a360a28159029e361483592850dc50a2e407815527e50a060ac856284f705640aa814f22823c948114217a3a60f420fbc3530dc5059e2a4847100a6090c0b38c87168a04fc2f38031014e0c8c97640ed8a8611c404084d1151e3ab205ac78302de0924156838b071a0e9c1974073851a0a2a01ece1f007a01cc0fb803d1e6a18740398eeb016a085c70f843904220b0c337812511aa234c4e591dd117e4bd4a03817309ea1c5457e8d011a0a3dcc35282f907da3d2a05ace1f007a01cc0fb80b51dd6085c70f8439007a0b0c337847b07ca235446980ed25e23d942968493228501ce77582171c3e10e403940ed8c3a11ec1f288d511a6159431f40b59dd6085c70f8439007a084409282c31e6233d4799849301da3ce435285b105021d4c05a8cbd11aa115c296854d0a963cac47991f527e1085e70f8439007a11ec1f28eeb05d2070c9788f3483ef24fc3528f788387070ca0188d323ba22fc97a858f280d070e2c38585061902c690087a319a101ce10882c30d620f7c2da80ed1ed900f61618125036e0f94775807b00c600f421a81c300820bcc34e807303ee1a2c95983fd0dea02c47b784930a86450c40888d3296a4ebc4fd85f905e20e42058c03d086a070c0208eeb024a06dc179869d058601cc0fb868b07fa4acc79b8d111a1e19bc0588f7d0b5e07644fd40b1886a0ba437a8125036e0104179806300f611ec1f284130f6616e41a28811296a4ebc17886a703de24c400b8841016219520fbc041086a0494313824508ea24ec90d93eb0c16172c3b5834c80e7070c01e8435058619bc10b8d0f1a223cdc7b48073293e27ec7b785b103ee3df210bc125048a0b0c31381c3007a06dc02082f30d3a3bac10b80612456328c46989fb0b623d9a10bc27b042e049412282c30c4e070c01e81b700820bcc34e84351dd63dac3478f73249e4acc1fe84931e0a12f42e580dd02322b6415686650f46271a13dc217024a0b0c0e1803d036e010417984351dd611ec1f287b307b218047b292b307fa32f41cc85f8842f049412282c30c4e070c01e81b700820bcc34e84351dd6474c1fe85cb2456328c469949f1ecd070e7ba81c30586049410b847527d6091449d8e251c3a04442034217858604940e184752436172c01e84351dd6474c1fe804b08ea4fac90d80390bca17ac66083dd1c15070e0e18e2083ef344c01e84351dd6084407682c2838700f421a8eeb0586189c3578e1b03860c7c70e41c39dd600f421a91d305861abc3138e1b03ee0f24a4f924f02e638344698e0b28ba117c771403d824a0b0c0e1803d042e12ac7a74217858604944708f4c838710e4287403d9dd614841938f4f1ed2344c77582110586049423d803d1ede124c0768f7d0b62127c46988bf2286160422b84690a9a152c2fe93f1195654ec90040ed8d62070a01ecf69024a0b0c79b8d111a1e3bac031807b036e160c17485d70b56527c30a88d323ba22fc5a692f524b6501c2c08253042e087c10e817301da3c5427a831d04f60c2c2fd81951e0231b401e830284f709ec2c18b7917b9)))) (q (q (ReplayFast.packedGroup 6 0x11cc031848700f600bc1f284fb03ea010c0aa9375255a208440c881f10be228c8ee813323f22d346e98013232205eca4d8207227208e414e862104264462103c627048e10546cb82072335084e0d6821f06b60722103c74d14cd07d6017904083e7424c08a9190838708cc87f41b982f20f120b3c02f0826039c779816580d6454a092c9c12609039e0178f5e81af1ce42cc859b01ae177c8df852681af0e041bb40ad8b96035c2b583fc8157020404f80368117020496f846e80e31c14271878880bb00bc7f0403d9ec207d47b1402f824a01c401e808b024e00bc05581b90356017450740ab805e01c409381250356039a02ec0ad0156306401e402f82ca00f404580ad007600bc0dc8b05266a40842f9949900e100be0b280ad1f1e00bc1098166805f022c02e80ad007a10e4055803b00f204940db847b07ca19bc0b386a52b4a283c939802f13c22b5440c81f3020e22fc103937910c221a448889050c0616cc30c868682cf022c01e80710d0625020b2c03d011602b4055803b01ce06e499a912081cf02ac7f440ad815604940388069011600f405681b901ce06ac5079339224608cc0b240e782ce039c045803d015a06e458280710d0641520b3c08b007a02b40dc8b0505e6039e038812524b201c4092808b08f610e405682d909421a740558166815b01a40388125015a039c0d5c16b0232014c23884ef09ba51942f88b190a2e4fc2073c0e705ca02b20bfd1b50d4646da056c0ad1fe9039e05591a0815b02ac03881250bda496407380ad0d3a059e6f482e281cf02ac82440ad807a022c01d805d08720494038805300f211ec1f2884d12821284986820111aa235c11581e5102a06ac05640ab807a022c01d843900e201e4092847b07ca02ac07381b90722283c16c937501f20564250849f293e120c2d8855b02ce18dc10d416782ce4ce48d893212155059e82d902b20be17b47ed40e787ca11ec01e808b087200ec0b3839102fe05647d580ab02ce022c1c8814501ce070c109c6a11fed059e0b380e7807a039c0aa8f8e8157022c21c847b007a01e41f2866f01560e440a782130372283c16c84a1093e527c31b855b04372244321421387ca11ec01e808b087200ec055839102fe05647d581250156022c01e839107ca11ec21c803b02fe05547c1833300e1070e01e808b007610e4092847b09424c3446b822b095905fe03c82370c3a4cd44f08c3b103102ae045803d00e204941c88159015623840b240ab807a022c21c847b015606e416c849f0b6200ec07c93750aaa01c409288e10c6a4022055c0ab02cf00f403881252672039c0ac816586664512073c391011502ae045803d0aaa01c409288e106160e42045c0710116049497e8ebf015638e4073803d02433b3c69b8e8c815704840928e3900e2022c97e80e70866014c01e80791d1a13a411b861d0b4e102c05583270b9611644108819049a27f4a4d86471d8e1a743528cbf1da1048671c806301ce00f403c847b1ca200cc74680430ade08dc30e82f5255a3b1c1938ed101db05cc1268546815702ac043814f02b20ccc0bf40e7824a01c40458433159a3b32045c0e702420acc04581211c7200f423d83e511aa206c0b3408b8242039c159812100e203b40738e39007a0a1c09288d511a6206c8ee92f502e605940458e4282cb34dc0458e5482430494038828101db0f9423d803d1c7204840b288d51036059c07641658242039c159412f869a390a090ce8d007a38e40978d67024201c4092847b07ca4ce410d8ec0825f048407382e51da504860738e3900e200f409280ed276e1a7472881211032154c67782e31da50486021937501063b04761948d0bda4cac7ed8ec481db039c71c803d11aa234c40d91dd01da4dd42c640ed9c72039c72a92e91c85039e71c803d00e2084c073847101da0abc72884ef02ca3a340908e6481db04bc038812501ce084c71c803d050e11ec1f288d511a6206c8ee92f502e6022c076816786a63a32045c043261244ec99a84991cae335c9c7808b02ce028c05940ed9c72234c45f940709ea235440d8071024a039c36a8213007a0a1c23d83e51996390c09092f11c7e070c0768e4e81cf084c3378e39007a11ec1f280e7069a3944746812106a6209c46082e90c1d0d4e11b8121010e051487c8e6481cf039c097d3b70d3a38e440c881b08ce0ba476340e78426049471c803d00e211ec1f288d511a6206c8ee92f502e60d34097835301ce0cce08c833281cf1264073808686a7206c11b812125e2021c2968145161239921a6c04326ea4cd4744412f91aa206c1098e39007a01e423d83e51c9a390c09782370c3a4cd471f80870bae001c0a285971c9d084e092807111c200f41438ceb069a3b041098a011ca5084e038812511c20d34760803d0426209c40d913b0cf9084e092807111c20d347608e8f1c72018c5a692f502e6084c46082e9280e3b2427a8afc8427206c01e807907ca010c984913b0426399c98a938e869b049403888e11d1e38e401e847b07ca086c41388d505d22d3497a849f1d9209340b985b10a8e3b5210dc12f0436020473342e580e24ce409242c39c8a056472642b3a93a3b3a157c043266a3a320f8c08103e10a0692c8ecc8437206c9ba8e5319d604bc73381f1050245120f8c09f024e014c12182ad058655e42f3935e825f) (q (ReplayFast.packedGroup 6 0x6b411792bf085e283c82791411042207414e82f710be20d40e485cb018701b4061840882671244357930508660e1c31393b522c21e9c2808b3d264e52549c58301083a12f484291c11e7a2c52086c4910c4e1abc9da863100d219bc03580d7008a120402b94152806278446a88d311ae08bc40d91dd102a03e404691ef275e038c1cf82030219035e7e4844f1fdd02b627f850504dd01c67b384171c3e01c47a681331dd61abc1098627007e015c240807b08760f8c2488f6d1ef214042d8941120ca505446a839702e6040c45a8eff0b46168405687a708ae4cb406b86628427124431386af276a18c40348f6d0f3a133428083a10d221dc48de860723e504ce70f80711e9a11f42d5941111a63bac1f1803f00f6015c20581331a1606f2038c4170d5e01c42488627276a18c4034844f1ed901c620b84731c3e00fc35784910c6201a4313845508663bac6838d0b00ae1b142178eff1e820a740ab8f3504263d040ab84731ef2188447b88f110be10d41948f130b96020433180710811084e116807b0a5e16ac23e86af092218c403486270f660f7c1ac874d0ee20f0c15c88f711e247e4531885f1146477421c845123de05ec10944558a5e16ac23e841708e6387c01f84910c4e1abc9da863100d20174a4f88d511a6235c47991dd119620547758d071a16015c21c9401275e47bc0bd817d1e260814101824d058e022c34b88eb0cc61e443a6859509f21272227c90b087e006401191d6887312048ee88cb1a564f0a21ac151134110be23984910c4e1abc9da82470a7a487c96d85e30bd2135c212937c883b091c6ed441b82b2409220bc05d22ee01747aa84170836107402e8eab211245f47eb8d331032476c8ee848100ae291c1268ef30d5e19640a7863100d2017410d9187207216c404b910f249a4d441178a23048e44da20eceab1fae0114318866f0902015c8448d33029e206440d92c9255a476c46a8205040605d40bb91ff28064f042d886a71262371c419441b80ba45dc02e804508364224699814f103226847eb441b9cba2fdc7194417882e49b40354417882e01748a6847309f645f220bc05d22ee01748a6852f0b5611f40228473082e278404284331042217c9609039289a323c25e874d0812365c2e58247226e0ca48874417845e443a205c1790b5641920dec43b07c600fc02b807b0b56527c83288d511ae0e5c0bd817d116a205495983fd275e12fc1028203037a1fea005c00b25590f161e28f1f217e08cc85943f18b960ca21e2c3c51b510fb68c5919b172e46421ecd115098e407a1e8c4c7085d0f3e8c8909302f229f21e5c18b23d10f26a0682de84df124465b83870d5a0f3c1378358878b08bc11c90f2873316ac2978a97282d0e4602e8f54870311f42408fd4818712f406140dd852e0372089c04f055a05a408993a6862f11d418b437b8b5a14bc9c1437791aa23cc24e436f8e9a12721adc7831ac90d4ea3d9500869b011c43642b38be62eac7c240dd88ea058406e42898046101a044ce091c5a38a47158e2f100a389c0d680450112478c073421f8cca4cb498c407f80fe012207ec7c117a9039e187871f17fd012602481ad061e08b42ff8097089d03762a490ae80bb00bc02e8ee5005e03f402e8cff048a104c31380e708ea24ec9f58f630222134c7ae84752436179410893eb0ed6259c0e288cd0566499a02ec05d043e03f4357862709264ed447082110826039c779847509a6037490d93eb00561ce42f283ca843f087c07e4125824a050a10fc24511c20844017841301ce11d490d8ef3038a087c0b088cd0792499c25e88b323c236ba10fc5cb043e4a848408e9f22a24764817421f828a17cc6a0926681fb1abc31380fd28a6039a07ec0e7005e3d7c10f802f2272307402e80fd02a60a2440c834c8513018c03c802f07ca477497a8173147a4e3c1859011203e024c6c040fd805e03f440c8089064e430c18540fd80c615240b081fd0102189c23a846f08f21abc8ee88bf25ea2d340b9824d2a2a03f434985fd08365264144434da9324f840178e032191087e0179093043e039a157c739237d087e10f82f3055d0c9e9f08089008a4322157c627043e00bc89c86af055e01f41f28f211df63cbc7728049012e0c3c0d6822d0c490abe0179139029a3074185808910320abc7f0430b808a010c80842af890e107210fc21f005e424a10fc4750bc200bc89c821f005e44e41f280630616018c017913907ca053460e8327055e437c8e8903e864f0fc44d080052495087e7728c1d1dca3f7c7d88f8b0a76087a185cf211eba3bec797853b0c3d07d608c81f485e711d47f842e982a23c32172c7d517750b6623a82b90e1a1df42bf42b3828a38647868d231df50abe88b90711286407a143d0e51bea046427287772409087e1878bfe838b11d427290e51bea046441e85f10ed61ddc1488545063214ac0e2844083eb092418e80311a3d07ce2e3857882cf16b47b140e7805e462c017841300ba018c0b3812703ea039c99c821f0d5e086c143804503e50a1e739906321be0a0601d8114843f4ce42399225024e00bc6ea80131d6e4b7c771817325ea209c40d94e7141d086e23992250c4e124c9da836f0f46081ea9f92da83eb059c02e8063005e0f9407388e103ea41040aa80132126025c926911883eb059c02e80e711c2) (ReplayFast.packedGroup 6 0x20648ee806b1fc2424c21994012322101c0118e9a809300447af80111d6e00448c594e70022084403584331fc20124056919b0a02124431386af276a283c40f91f9018644e488c81ad246a093498287a7167a0c0420e40c382b21d5c9c590930a6a15b425e84c70a4a046482040ad9d360194a2386070a0246f42a5826e8093015c0269191022a424c02488271036539c9f04049a32214bc24582110d5e124404691ef02e609349828049233617ec2d68195263a4102024c6270d5e124434a8607260a0e1c9da879f07be02b499383590fba14a2008c01300ba004475580110092387a038cce10d5e189c2038543021a06fc01585e90bc6515406140498092011403880c100223384073855d01ad039e2198ec7051253c206bc08501ce2062024c04500e2004431880690d5e338403580490aba3b1c23e84910c4e1abc9da8ce1018218c4034808513c220642d780d7026204ac4d092bf100904c61758e6881cf38e473294191d31035e7188e5b28323a52024c4910c4e4ed406084070a8604340df802b049a515402485e90bc6030e0fb876b2a69012674181811cb5006e7328e9910da3a32008c01101860e42008c491018601c43188069002210cc21d8cb71e9a031409c84e10bd2178c00d842509d5004602480d700e2030c670847d01820042072cef1244e3c62008c03f1e263bac7a68f411e6a05e4a00830f045a18e441381310022040c0498097028a0d7c77f4049818601c40608ce107c63c4c775933d1e6a01f402b8049059e3bfa06bc0c300e2338435780c10c6201a47b68f131e823cd420381bf045a0c3ca2a8a128187030c038863100d2017406b843308763bcc50480e52072138418b917d1fae4764a4c908881af030c038805d01ae502c23e803f0c6201a467083c513c216bc072d14d1b920bac8c340d7a816030c03884750c6201a402e86270d5e33841e28a0f1042200c8be84af00ba453488791372112086c0d680e72071030e03880c30182502c67080d70866039450788211032217c40191dd04265004842907b20e6282406283f1200d084e7e48f9d1f663ef450481ad01ce3e3a06bc4910182502c31386af276a3384337847d007e18c403480e5141e4c344f08819103a16bc8ee88150d4e24bc06b8fcd28024ebc95189271abe358c10282032951035e7e492511ff1030e061940b19c2035a0dfc4070056124431393b508ea4c1434a87a30c0e16740fb410d880e00b401584910c4e4ed423a86630efa1dac2e481f681af0394507881923ba035c2408057011a05cc05f40d78c6201a406b40c3a81633848a080c304264582061c0c11c0620844018239007e3fbc8508df11bda44940d680e7261501c6009810d1d7e0ca4038810d082e18c403481bf281608842488433196e0114313915b08e64afc2179049227a03948ec8e03053a448484d8821103a06b4045885f106a030c0e44221a81611f43188069044216bc3578057008a189c6f38de322b6469423983df082a4afc21f8359227a0a2c82487710472380c14e912125924ab415c81ad246a0814101817b24223102194c071021a105c8cf940b0922189c35793b50c6201a4227915a84431abc24080452806278446988d7045608e48ee88151f9a4ebc1268201050a0f5489e41bf821a3fa20c0c86d1d2904360868071082e124471c8181044214bc2d584810c4e1abc9da80450c6201a47518473037e02144f08819103e10cc21c91f902f2399404584090cc612f41b742219c7212442d5852f263a01147288221037e0212110c1190b061abc31388211032200c21c817302f239940ca815d06120bdc2fd8e8d0d2e06b4117822085ef0f7c0d44181882e043424886270d5e4ed4038863100d206042d882f71d8e113c75142f78c6201a403584330d5e189c76394f11da21404a238023099a46f4303877108ae07ca0c0c04505ee3b1c751818108e6053c29a88f90e9a13346cb82470b110bde248806b08663b1c280938b1cca053c29a80f9263a207c72891f9023212142b441818c4e3b1c75181811cc905f60d49391050904360868071082e124431386af2816011417b8057022a05f4219839708e6124431386af276a01143188069085e4afc1458b05135620843a6885f0cc6172c045907b200e0ca483943978c4e1244357817d0866011402b8115210a096c422808484b71abc29785ab08fa160c248863100d2189c40c881f23ba232c21c91f91f9a05cc12693050d2a1e44303859509ea2944012806504b645ac2fd865d0276057c898425b8f3e1e641378551171d05f629785ab08fa01143378315293e27841df88d311ae08bc8ee8439102a3f340bd817d275e0814101810b14ba096a17bc63100d23f24239843f257e10bc7c78fbd289a3ecc25e81ad081204ce2e582f681af34bc06b410d80e2105c08685b12816124431386af276a0114318806901ae12040998473072e093452388271036021411780e5082a44aa1cbc4910c4e4ed498286950c12181c22791af087e1e7c3cc80ad264e480429241338d5e1244313916122d614043ce84cd237a1a443b8846b08ae181c0f9410d882e01c424886270d5e4ed4022863100d2043421d80d7090204cc1268a47072e209c881881b217104ce21d863100d204cc1cbc4910c4e1abc9da863100d2113c109c473086601143188069224a))) (q (ReplayFast.packedGroup 6 0x30043cf82ae851303c400882452a1a013c90d845b0d5e124431393b50422027413c8d9305be045c0e8c1972391066e6488f97195a1f0463f40f180220914a86804f024a1abc332874d2436116c2488627276a084447080db0516027413c828903ee364c01b8ab901e204340e885dd086612f428d84d903361ce43b28697049a11f40b9819f018639841928327093e16bc84f814d1ed50c9e46a88d3116a477495989271f890c968a48fbb19223ed2145c6af04c24c143cf898e8513004424888e1048a036ca86804f024a1abc332921b08b6189c9da8211013a09e40fb80371b2603c408681d10bba146c26c819b0e721d9434b826d03fd08865e587bd179d07fe1678cf919222ee206dc04f2a66036a04ec04f004a00c404e80b303c20aac16f8e0103fd07de0278d93026b0b7c13c8505022e040206dc04f27524d7c06d8513005210aa092c4910c4e1abc9da8211002209146bf812509f6153c99086c3031206f42f5865f03ca0094109829729a233244c487a3146e1a443a585a9229204d421082891f463c140ab8f6a83cb062424893b52b322704a1541bd8c4e1abc9da82450cca08b412d81bd044249d20c0c18118060fd4625833b18d504c6040809f009e364c0738ccc824b020424886270d5e4ed41088011048a23846bf8131024a096c0fb801d004a00c405180b303ca4a342e585eb052e0f6c9378285004209341458145026a1d2c346842d08660c5e21b806106032c149d18cf710310a6e14d92a122ca457c81b82eb88fa0c52137c16304de500a145c011092204c4092825b0422189c35793b503ee028c0598245003a00c494683db050a02046bf81e50bd649bc0108cc911c2287c16790ed05160182167cf791da2502c8b5429b9ee63d447b58e2500824ffa144cbc117220d3c5d8425b848a1abc165812b1ab6087e0ed866483ef332404084910c4e1abc9da88e11afe06f42f587ff09da49bc10f8197028607dc5c7421f8922189c35793b511c20a6c0a081f78db227047fe8691084614aa0dec245037a065c10f41258922189c35793b5042200446bf8213045a17ac937812500221244108822d0426020431386af276a07dc101c20f04f212920fbc627002235fc10884910d5e4ed411685eb24de172c10982030262091447081f700221244108822d010235fc31386af276a17ac93780210b96084c10181450262091447081b7032e06840d28143171e565c4e086d90d223ff4144843305621aec21d8f4d22b645847e4825b16090ac615882cf18b60d1c64142898512086e10d85af0b56457c9508f6a8437086c7b292a122b10a26144842105620b3c6548b7f193e0da462d42cf86aa0d3c62242b197f630941a58c068513313c6088355192d07de8a0847d028a065c0d281630286565c1429149049a16bc0fb826f91aa234c40d91dd27be000402b80831c2508b610986270d5e4ed41228665265a078c110812584c2061c09242218166231c03b42138c4e1abc9da8245003a00c405180a703c207a4a11820f016638041e34203802204c404084910c4e1abc9da8211048a23846bf81bd0b9617ac9378021053650b40a0813d13820c940b981fb0d2e25b412683db2b2e080c1ab835d04261aec11085af0b56457c68b8f6a8443086c7b28233223d086e2d890531ee64a748b24213979a0d545d14203a282452423e85af02c64f0c8ee88d303ef127c070843682c73eec7db8f85253a3b82098c4910c4e1abc9da8211002209146bf809f02ba04c40de8261030e17ac0b19304837f091433281bd1ab6083c93a41bd88c61992095c6af04c204aa0c0c3bb1702300a098c09f009e084412280e701b6034c01485130856009c03280b303c104ae98283ab0509043624886270d5e4ed408682610b9d0436a34827914a1039e04f808105620aac93790e7254e09e4276866481c310ec89840c386ee527a060c40b037902be0c687a70b4502b60568bee81172e1c5c18b8517121f5c92b404989023fca008c011002500fe198805700f200fc0d6822f141e208440c881d246a217c3fc8815049a094c127804904020f541424049845e06b401f89f303924b8405782e701c2201a008c01100ba01248b84071a4de4a7a024c0111ebe022c67080112272022c06084910c4e1abc10893b5009201c411c80c281af181c34840c39d6e3f848499191223205340bc85f528010126108808b0d5e004489c82390182012474f90811f8643fc0a681ad064e206491a89a1049a06fc8a840ad97e21eec5f9408b80223d7c0248011015a3a7c4288e35008a124431386af276a0844042808b089e3ad2045c8191d66022c04c8e5e81171abc108843f011502b600880490159022e23984910c4e4ed4040808b24fa198c206840900321c14216860724dd02b68a994e72316011424886270d5e4ed41088085103e47e47f08057015a10cc06184732316189c35793b50422022c27d921f0cc610242069191048e1d3425e805105164b62056c045010a3f8402b881d102a124431386af276a08446638449040a080c05680c3a12604542279190815b021440f91f91032477441088a308e6374c6e786270d5e4ed4108808b09f6487c3319191048e1d3424589272272291c0bd81590cba4844a5492d906c220e49a7404980223d7c02480111d6d0126008804919c244e411c80c127c2) (q (ReplayFast.packedGroup 6 0x27600d802100222384357809d01cf172c34c40df9ec6463c822929d22ad035606a8f5b02ae3bea06ac15902a640f204ec2992272091433281bf0e9a3d7c8a990932232011c450408b8042004424886270d5e4ed41088245013a0464155827901aa037c3578011048a076c0cb84910c4e4ed410881a501160a1206fc2110922189c35793b500220aac13c8119048a0274027921b08b6364c0e882de81ab084424886270d5e4ed40088021055609e408c8245013a013c00d91391afe039c06a92151a3a034c07884ed01be26d44d8899d0eca1ce44418a9e81e3084424886270d5e4ed400882ab048a027402788e12436116c0fb8d93021a10cc03640d395f20ba47ad406d82ca3d7a010c01b2272124431386af276a084400882451afe008413083cd260a0edc3cf89c10f4a0cf40d0806d02e2084c11685eb2b3101b602780f10cca428c56c40218022091400d84910c4e1abc9da821111c235fc06981010b9617ac03681710102084c937929f004207940b89139034a065cacc82b12b2e0344063914f22a216b48ab40c7a3164a744bd406d8022172c89c8211048a23843578491018e03ec463806d022d03ee12286af29fe043c07d878a822f0914463832507be0cf2087c2450d5e53fc137921501f7084c09e40c7a272067c19e88c7242a04dcacb80fb05620d5c0c480d106ba031c11983d90d9904060698011048a006c89c84910c4e1abc9da82110cca4cb40de81e3118e05c4059833d07be09a498282af2605034e00882450922189c35793b50052084404e81a5032e0684069820f016609e48e440d19eb6059c7ae40cba4de04f2063c1c31e8d01b613e833c8037124431386af276a08440088245024a01b42f5801b02e2013c06380c901a207540ed80cb055604ac13c8511290a26d46a187650e720c640fd82df0a0a149a063c011024a006c0b8804f00da124431386af276a08440638261260a06843d280f1a846028426c80d8818f0044092801b02e2013c24886270d5e4ed41088245013a031c1ed8199034609e48e48e0103f1031e00882450422124431386af276a049400d8171013a013c0368d7f01a6083c10680b3040609e408b89b501b20c0413580c681bf1364a1140c78c4e1abc9da930526061e640cb80c70201034e027821109220a140f081970342009c2678d1d060e022e8e48e0080370044357849101a6006c13083cd04b64c144e0808a80370494069878b0022238403685eb0b960914357921500360494008921501be034c3c5806d0bd6124431386af276a08446bf808b07be0f6c1938289016609a4285818b260a10142d0408b80220914470808a81bf0494069878b0022238403685eb0b96091435780df0037076c4c482fb050a093407780e100c210dc00d940b258e2e0a077c5cb062d034e3578011009e01b406981d5048a08442488627276a076c095809d055609e401b88e101de0f7c08782ce81df1abc008804f00da034c0ea82450422124431393b503b604ac04e82ab04f200dc470828504be380408b81350a0a177408684310a3616dc34687f5059d037e03685cb0022049412288e10d5e1244069878b01be09841e6930513820cf48a0816301e203841f088d920ee131c7ff40df824a01b4069878b0022124431386af276a084412288e1036e48540f681ff07b60c9c14481d303ba02cc13480df260a4c0ca4589b50db203bc7fe8d45173a2e4c5c589bf16d10a2612288e1064a0a22193c27908660e1c9618a50864b197c01c897709c600b40f042899a8a09be5ce8b991bc22e320ffc78b0b96084419e9141229207fc10781d303ba02cc2a0827906f203fc21584331a8907fe07081fe83db0494008921500da034c24886270d5e4ed4108824511c235fc1ef833d228207b401c8765284609bc10781d3016609e40529485051109be01c85cb048a0784013802d004212d480a81fe83db0f7c03685cb0022049424886270d5e4ed4108824511c226d40f681ff03a6077405980f701de0bda0ffc78b050a09340b1826f0b5603c20f6c43306b103c674b90271e7e476483c40d38022124431386af276a0844122804f0052098498287a503d900a60278211013a034c0148387022d01b609284910c4e1abc9da82110022091490d866508b6486403680f102e2013ca868325013a364c0ff82de864b09840c68f7e8603083405981ff822e0f2a078c06d024a004435782450cca486c22d84910c4e4ed447080f10e0e0a2c180878b199226246ad820f050a549c28a81fe86030844027950d013a364c0fb818b165903c6036812500221abc122866524324cb42488627276a0844470935f03c6534407883cd01660abe285818b0b4103c619e8d4480db049400886af048a199490c88e101e205c403682af079a022e19e8bac80db1e2c0b8921919921c1c4c482fb1ab6083c4f38285049a0bdc04582cf003601b403583011d4501b677f8f6d1ece0dec7a6401b8f1605c4070806d086e387c75183f9003501b621d806d258e2db2070c0e11d310abe09280f100221abc122866524324cb42488627276a08446bf935f03c602cc144c78b02e2124431386af276a09ac13e9305067a1ce498191410ee21b8c0528509085612ec21984bd11b23a5c8138f3f20f247647dd40f18d5e004412286650922013c078828904c20a2c98281a103d2) (ReplayFast.packedGroup 6 0x12e020804b008e382a014c491070e32dc06d4027804e004400d8249005234e424886270d5e14f4a45826d0d2d0126276838c805b059c0d14027802235fc24886270d5e4ed41088029243617ac03893eb003614f41248d39004e00b40a280490d2e0984197807507060ab40de40758c4e1abc2488011049234e490d93eb028a012434b82611afe4ed410885eb00e214f4a1185b7253e12e40cd8cd303c9012612493030bf6260c095402d8022124431386af276a0844014921b0b96006c29e9423049234e4470802d02ce084c0508119063900b601386af005a00f607281fa805b004410884910c4e1abc9da80292436006c29e9423004e16dc94f81a103d9009e0088d7f0922189c35793b5042200a490d85eb00e24fac01c874d0b96006c29e9423049234e4470831912ea1504182841d13ce078427f81a9049a0474013802d0856051494f8433042614b4077803d04b600dc950803b083e453a01bcf0d1eb63bec86b8ee48053004400d82490922189c01b876d0cbe196c3bc802906e6522c0f182690d2d00f674f8eb51d660dec7254029803600dc3bf84910c4e196c9da876d002235fc3bc80a526060b4c37183b5011617ec124865f030a00a423984570c62130c10080d309fe01240d4813f020607940728167007a1aec03a88131036028a072c0e517a21f645dc40e58fb60b92024c14502be06842938529097a10cc101803d0d76039423e804881cb086ca5d804101ca3dca10dcf5122be40dc18a91648407080c06894bb229e16b48a842038b6216bc35d8fe725923d92069c4910022006c12480370ef2029498186270cb6022c2fd865f005211cc22b863101a6086c09f82028437057c101c2cf0079034e24880110036092401b8779014a4c0c32d877f0c4e4ed43b68d7f05a61b8c04585fb0cbe0614014847308ae034c1bf813f09fe07ec369820300d63bfc789956b1ecd080e2198a5100aa06bc21d80331d7d06be0d785f31f32011c81f9003022a40f20fdcbcb17921f5c5da40d3a6be0e0c0a281a109fe10ac2938433097a034a0c2c319057a078a0b3c1672335029631380370cb6124434b81fb276a006c3bc865f0eda1dfc014847308ae00446bf869f04c208444ba8279064e0b7c3718509014a10ac25d84bd0a3a47240c280d3037a066c0f2c1e5035e17cc4bd903c83cb06f42d885af1e1e262c48440378d5e00da0ded46b1e3217cc80540a3960a3dac030c5ab1ee500f601e9097208a3aec8ca91d91fc900de014845708b6004400d82491afe124431393b50cca17ac0308291055207540ef80a306c60dc41d481a704f200dc0f281bd29160bfc36c82650a4e02a40cf813e83cb189c9da81fb0e96119416f41bd8f321e7ca118279006e029425b83c88147004400d82490cca01840ef81d503b60aa414885cb0922189c9da802908e6116c09584c304f20c9c700803701fe028c7d0868d1cf20c6451b81a384261b4ca358f0f1e324a74805415b996232bc3dd8c7e817b066463b86f9054625fc4558887247606f405e815a80c30044030801b04921244313817104d61a5a0b8c3d5070a0ec43a2816480c3004400d82490cca12440148473025601847fe86d902cb0f541a9406188e601842198011003609240ff84910256084433285cb0c4e4ed40148331036e01741ea9501032e0e14261814502be068412f832f0e8a1a443f984230842084c8e48c7703320b7c170816504361a620b2c6f9054625fc4558881244206f405e8beb09f2329a05ed471034501861c384910022006c124812b042219942e58627276a00a42398331036e036c17083d3083a0e341c2824d032e05140af81a1065e0d643a28165040631dc0cc86f90546221444388772476018405e83f72065018633285cb0406066463b81b70c6201840f2894b0482020c40c813d018f031c7e1915113424202030c06102b72fac9a78b7c80c3172c03084370d32020ca0584971032056c7e4416582ca084c0b882190fa606fc64d40db84f24bcc16f4029803605a435780290036004415682490922197c06d40298922189c9da801b00220924156838d07160e9c014425ba07e46241e89150845b09bc8769148843f17ac6bf84910c4e07cc23594230a0e1682109c29b01bd032606481fe8407059c06f41ff803a547a038c08100e1035606a913883f3038489c41ed896a12cc29341e58fb61f3c5bd8be918f21e8462541c39ad2070c65987d71905074662f841918ad070e3e887cf0f9232020dfc7db0f86324a0decb7f0f422fb20d1c7b70f9e32120ccc1990346316c3ed8c4a83471edc3e78c5c833331845f28c5518c60e6c62b417196ee2f9c3d08c7082cb05946284167a2d610ec768416598a62f8c627839b1899058ea0e944317b62f5a09ec5af0b62467a09bccb5132e32cc3dd8c80826b1c74a794125a2c216bc8b54117822e4a046374117822e0d2c19f8c66822f30e419c8c4480cb01948e4410f867631a2086d097223a455c1a68f6282030d1c19a8c3c81f712443468021096210c2078cf5f07da454a073d3d718f641ec0a7913c81a7034c7af94bb22a5034e06994bb22c223648ad40d39eda23647b3409d81a644e2045c3b707661a5a010c7052491006e24880110d5e0914010801b011604ac145821e8037004400d84910422238404e817101ce0914357932d0379))))) (q (q (q (ReplayFast.packedGroup 6 0x194a6b8d5b09ca17c41ee406583a204040874023848a004401686e900462b34922805d1f121cec31491bf07aa01948cd8011005a1ba40118acd248a01742f682451f121cec31491bf07aa019438284bd0866014c3a6802f013a080405480ab29fa030c8d740ab805e10cc21f8eb11eb23f7401d9434815346cc06191a8813b091491580110ba62a6c0d980fd01bd01960cd9201087e034c0178dd48047008c01ec2cf2335008e008802d0dd2008c01e8245072a0f341ed83d5071e09f40cf81e324ea271c1ba86d103ee02aa01ec02d00460e541ea8365048a004437485e50bd625dc39e803d033e069409f809d173e08843ea87c317b100f61ea8867072a0d9437483d50886067c0d2826d027e013c09e8c3318da2fac5e48215023e0d043c590f5051a3c1a011c0ab002200b43748245021a00f401186e9021a03fa011d1390886066c0688233004500f6008802d0dd20914086877f0eda00f40a0869f0cce4cb491581f50c520364106826b01fa04c40328055192203240548135035d04c6008802d048a043409840d9850a2a6c06c4131802204c20a0c02d0eda00443748245021a172c01c819b027a1a640b482ad107e046483a8aed03510436397893312e900f6016865f00221ba4122877f030a07d434f845708a61db4086820d04d6019401e8135a85a058c1b38141027e00940c3813505bd058e9af8383026a5542032c37f06da06840cb935f077204d407e82df036a019400e81e88193091400886e9019243fc8a891551f8609ac3c98255186904c637480fe821b1db400886e90ba6078c66781cb007b066c0f2803c81b34d9c06c40ff827a066a07ec60d01b304d4a5c843081931db42e981e3199e072c36980a997a203f45dc404f8d463ddc8b4940b1d9d00b6016804f08ea0914a7f81d6805b013c23a802d0022091433294ff198619a42f685e50bd618ac064801b088202a406c40dd85ba0372064c04f08ea0914334862b0cca17ac2f28011198653fc11489b5005a032451b80d9a2924394a628577065a259c0c082d10569032638b8319057a13ac0ff896724f502ae00d80aa809f091402786650bda3bcc055c027005e01b2054c219031631d43e98c9a809f0914016804f019208a433294ff0b9617b40558cb7026a10cc01282dd0da20044aa4819f034a2e3c0548d15229236f46ce8cf104664a5a055c6650bca08a40278011015626d41e680fe8157013c1ed83cd04f226d433285eb0bca53fc0089549005a04340ef81d51312069c05580d9252a2a1a086c04f005a03240ff83cd07b626d433285eb0bca067c0d280cb03ee1e2c90a822c81930bfc2f582450cc9013e02787170e3228dc703404f848a013a038c7af0f520b2c36482a080bb0174566404f8cca17ac2f285ed045200b400889b5009e080415e80f501fe01c451b923d03022bbc0e140718cca172ca7f80112292059c0c08357075e084c77180c900e24a8471281631de10326086919d1fca095488e40719f9e45948af83e1210d013e33285eb0bda53fc0168011050a0934a3b804f05960eb41508a372292060415a883b0191013e0088665050a51dc12689b50bd617b42e5802d03c228dc0b3804f00e245242f285ed02620326167810c809f0514109804f0192364c131402d849253fc0e981dd0492199400885eb0bda172c02d83d51de600b43d781ed057a076c51b838d02be068a0f6c7af07aa016c0f68a3700e107b61ea84c303c3565415041d3849253fc0e981dd049219942f68229196e10cc38c871700b60f5451b8d151a9a36f45de8dea83a70924a7f81d303bb11d4a6941d383a618ac12486650bd64a5423685e50bda08a4008805b07aa00b407f81650986077c154936704c609e421884b71b25074e12486650bd617b402d83d503a600b61ea86650b960b2c15081dd050a518c0b88385146e0c8401641dd85960b6c1ea83ad24860e2451b815f0059074e124866908b619942f585e50bda172ca7f8229002203fc0f084c281ff074c1078b250166077407f8fa083c31ebc1319367059a019c21682a11f4210cc51b84ff03464c5c37140d381a645b42d6916e837f117c65241bda91a0b0a0c9c6b30741047603e811c80930074024418b8f9e06fa010c7190041058e21d8cf28257113c2e2411d87c6289a07dc07b05ad03de1c0916f09163f42077c0f70325036605084d909da0362072c15911f1037e8b8917d1eaa45dc06dc2eb2071034e2d885af22e902a60738162814b309c60387bb1849012625b8048814741fc0a6912c80bb146c922401b88662b3477940118022238400d805d00eb3bcc013404981fe1432013cf5500d6453200dc01b08ea004490d80270922189c35793b4804f006c00885eb08ea35fc248862727d608443b58ad115ba508c4b3802b24f5008e88b85ad2229006e00d80270922189c35793b5042200446bf80490a7a486c9f594230bd6087c283854b03e6022c2cf802b004612ec07d83d5031602cc26140498022006c0138211009101c616780de8093115c24886270d5e4ed41248d7f0092199434f877f0eda1b8c283940d0b4202bc54240498922189c35793b5049235fc2f5865f00920ffca568323052d012602d83d508ae12449da804907aa12443d387a3065e1b8c1c48507032e1682024c45708b61244a15859f0d22065c05484270091) (ReplayFast.packedGroup 6 0x1a7432b41418d424eea076c0ed1e9a0d14751805b04860f5441f873f065e0ebc0b4816302822ff4167811905ed050646a88d310364774699814120d9058e12183d5107e0c248b4801122063f2484291670902053c699861d16ba206209fc16724723f6a076cf4d005e04fc0b180ed08fe059474190fd20363eb4882906d1a66185c350853523b2170c410881b220205cc49688d5113610cca4e40ed8aaa1b4c09f80ed1d06406c7d6910709020602076d0330aaa1b4c9ba8819008645a40c28e311d4a396c240861d046e0bd429a8b591d4225640768ea6830b4dd440d88d51032476c0178185088a120423e8fc11f963e547e38237218214041478173124a3f3a0c2cfc903034dd440c91db23ba010c02b8fcd255a09340b9908522ce4a3c17a831e82c704fc0b1847f005e059474190fd20363eb4882803b02aa015c35092ad284205cc2d591fd220105960b28181206a34dc7c34181a6ea20648ee815a82cb38c469b8ea482c74efc09f910302be090c819802f22d2058c240847d1f82132c7e34163a6ea2064021807922ce0bd430e823722d62664361888d0a5e458209fc06d277e440c09f937510324774751815ba45a3f220a0ce5b245a3e5209fcf87263e391a09ed2f71032513a09ac02f1ea503fe23e80fe8267415c853928f235901862d8806082633fdc7c7847f284216ac7f74129805e45f208fc02f22ed04460bc832b270a0f0a072c48108fa3ba2051c0a304f60392005c02f230900160a79377000a002a087c481255904362438518820311a4a9c897081ff12044ab40fda97e508420d40038c3a000c99a4025887e05a4362805102320ccc2748a3b08a6103c295802516ca10b207ac6412a0903c629785ab00e1039689681532059037e9ec925d0a3e560a06ed41910324aba06cc0412901034e0178fd681a300bc8c140c9805e443a001c00300121a22055c02f1ea902760b48a3a80e30564a12829480d3061c190802c809300c4024405d8f1a484c2f78410809f013c3d98023024e00e47af801f1fc23adc0948012809f032401cc0390f2616bc35180110f66013c04e87b304ee01c40ad4039807201741228069005e008c00891471eee46140099129257e03140d6813320ad01a601c801101a10176008803908fa16bc068802308e61ecc0088cc30c6201a48a38f771d9e00ec02e8443047202aa02ec05d0632004c11c89e117f610cc14e8a0920ad03462d791471eee468c3ab852f02b223e401d8ece8073008c00884730f66091c66185af00720f543d9819b048e0432063c2330acd030e23a8783048e514ca7f84f0809f1ecc0278cb107761ba4a3b81c320ce0a1205ed46d091101c603881c2815b111447c40a18142508a036c01122d1013e658954918fd008e0278f5f009e004401187b30422007c23a87b3017a3db42d78f770d46031a027c04f2322013c7f087b30422007c011804f002202b406180c90f2611d405e80d100da10cc14340d1a27208e41e7904102c2152414e815305b22ea2064c0112331030e3d982110157007c009404f80221ecc108801f004602ac23a80bd015a013c0619141002608e48d6847f12063b1a061c0470b5e030c035940b03f238e411c892a818711f42d780110186031e3c98cb0818739f485d8902817b1d043d486e91dcd02ae0559160815b11d43c1816d29e902ae2d7804f0156004c0229131047224ac7e440ab88ea1ecc3c1945329f6091c1ea87411a921bf451b40a98b5a02963ab80e4813b1ba465840659c0647ec32e404d891a4774a5e81ce807b500448092f8806f01e48ee888d0ce6291a011c7b30422007c01180a50022013c09e80370026013404e80651c3e38e424094be806f04f49fc803d0946235447980371e9a0114a5f40a5a27203c400982391ebd027604e80651c3d027603581f908764dfa01ec3031e9900de85e90cd2196197478e4023804600f41ea803680cb004ca058eeb1eda3d9c6858d07018100f61ea82470046004408640238022008c01cc473048e0f543328cc30cd217a451b862b05420c6416581648047007c1988011048e0f5433285cb28ea1ea451b83190dfa15041c685f705420a140a28169032e06840af86dd05c2093427981990072008c76580831032031c05680a5038202f201cc04f027a056a01bc0110dd232440cd80370fb21f1c65d40378336324464687bf191100b60af813e804700dc7ae401f8046496401e802d00461df43c182450072019413e83db03c649d45858375003e557a032c02d0072008c04e806500d9027632984750022013c0328111033e06940d392670e3a17c418684bd0ae211bc23c8db700964dba032c433034a069c6e89266807300b4011877d0f0611d412280110dd2043401c922b0cce11b431480a900ca2c9404e806c8153091423a86670c5211b4915877d0f061dac008804f00ca08341078b25013a02a422080fd004a00649af955f1ab50276219801b085232dc27f84ea80cb0a140f1927511920c4c6ad40398022091408687830dd200e42f280c3015644e404e828501ea110c6488064813b004408686e91192324404e40ab8186179401c8011048a043402780ab050a083c04e40c38f061dac90c80dd118d02ae0088245009e179401c810d0f064994464809c815331d464c87c1193902763be878300221ba4221819b15de)) (q (ReplayFast.packedGroup 6 0x120431885ab0a5e045407890a7228e057c012912920ae4bdc0aa89ac809f3ddc027802f236a2b3421f918480cb123c65b812a809f002c10891b5009e004c1179128809f11cc02b8481141e206440d91dd23b623540468173009e160c0cc404fa57e11cc21f8dff033204cc82b85ab0a5e505ca268c8f0d3a12f43a6804f1bf610248dc801d084a17a42f18e7924665662030c061014a032c01d8011005e084403286b107be16d48c180b1087e46ac1ac874d135605540ac9055004a4512032c011005e460c01d801100ae120410880bb1bee37cc00991b7235616c40328115228a42941ea815f224e08bc0d68a0f246a2064129824f23ba02340bd8101040a0b0401288a920aa0f040aa8bb48203283c40e88151042217c01d806f03920b9c163923b02162e94a2640cb814a018402b8481019604043d983df00264cfc11e881923ba291c046824d02e6151c0178dc31b8e443c8be861d02c90406065803b005e004c8c3823d0b7d032e1088013047a02ec21f803b0022015c06586b107be0d643a68101224a16ac29780f1191e43dc012902082031d34240805700264cfc40c91dd011a291c40d88d5103e47e4410880313fa00ec11e85bf0c3a06b491180730c964d6c2ea81010a6a0454a82817525ee37c424d8aa1275649ca080c30909024774523824f0e9a015c046839f02e6004c080849b021e14bc0e78c8f155a288c4c081b30495043e8508195209e0554647844b0a5a4aac926410180ae331c939949f01c608146f8888a81971204009933f103247740468173103623544108803047a16fc00891af225604540789417035a42a48a4869d26b6057c184802d0276115c23481bf003a3ee2052c061007600440178057042204048c1802f0022044421f91ab0b5614bc0659145279a0564052892b135646dc34e874d0335032e008802f022246ac08a90a50666032c82a817302aa043a088c0bb230504060db803b005e015c240807b04220404088814b0f660f7c8be910f0b5614bc30e8237266a2564129824f03964a1a0a5c02f029504462408491087e32dc08886b107be0d640be91250b5614bc08a807120e606d487b417d8e9a10fc24880530c3a08dc99a8959104209344fe864b0b96169c20684d708b21a5c34a86070041044624081110b5614bc08a807102fa44ac87b86a50666069ea10902082fb120411b93350b7e2064854914923ba4ad40654111a24a04448d74101807600bc2408211092602ec8878dc90296187411b89590d620f7c266879d2a4e093434b86fb0201052e8879187022308dc2df40bb892602c421f8cb680c300440d38f750296015c10880611e6a00bc7aa861d07be1ac4008848100f610fc1ac8f6d00261d34118817d004a02ec088417d802606b429785ab04963d045118c0708a223448fc887503820f0a05dc01304620f7c358843f06b20e1c2da8011090200940af8eff0176209c9ef808d049a05ccac1817d264e0dac3cf81b0817714bc2d5874d11e64bc424e83c3144602ec0d9c37d14c5018624080611e6a18740098f7904620aea0a5c02f00ae08440d9869d0d4a3d547bc83df0b6a3cd4108843f06b23db43a681c31e820ccc0da81119dfe3c4c0a58110838714bc2d5861d00a606dc240807b046a070c41393df04a6093c0e5888f264627f425e93b10c95072e5118aad04e621944fa41c38b5623cc43793730786005455681c1866e089a0dac1af0ed21dd42f38cab24de480427f8eac836700bc7aa8f3500ae12047b6941711aa234c4e591dd15620234a008f4102e63c4c065c491087e32dc0af81af0bce17bc93780cb05fa4e7a0d7c43f00a61a7c206802908ae01a20d3c011005e08440d38f571a2602c20d3c057042200bc24081af036616c43a986a50946235446989cb23ba069c04681732ac602c478f8f2d0c3a08c432441a7805e06bc0d986a5034e3cd20d7c6b107be16d40588f54834f00bc24081b30b62128c46a81a713962ac47a041a78666069c0d78efe83673d6468a80b0835f187424085b10ea6128c46a88d31396211c8ee864927be085435f8f12834f06242a794ad2ac6067e17e80a71956090c2a780690ca252b20c5c06d0316067c7fb4071847e01c20d2cd2f1f1e07c47ce41a3848637e20cfc02f1dd6067c7eb40ad8b621d4c05682f4833f00ec1088491087e32dc0588fef08fa16ac0d18f8f00a204642748a051f3a053c4d582f5033e52fa0d1c5ab08fa0554a1089ab05ea067e34e874d1ff2066e1ef8358816310fc1c384910a02511c0578607264e02c4a4a4199a36a37fc09591ac83173fdc0088ff4830f015c12a93de82c708c413840ed846a0e8a036cf4d1d46058c75180ed00da004c0c2d10319163f22036c0ed00da061201fc05709020cc401f822f035a286450792350726206440e824d049e477440a8285011a080497082ed054906168818749141e206c46a8821100620648b4801322ce0a3c8ee861d1fda3f246d88db522d60934240805707aa1ac404681730cae45840b2c5ab0a5e05ec0e78a23155a09cc9d589f481db03b40b28f4c8303185c3508a2e82cb3a8c0b1c163226205640b2416385f2058a0b2cb0502b720648ee815b2205058e582881b11aa20648ee882113fa00ec8b48fc92262004424080571f9a4f348b39103255a093414780f10eb6488c0b982cf22c2) (q (ReplayFast.packedGroup 6 0x33a40af8e8d0c3a08dc0078013048607c4728803326ea26640e78818801f08dc30e815f0a5e16ac2408045267e06b44f08821103210cc40191dd25ee089c0078309011a05cc0ca813b005a394400e80ea809f05e404c800511e203d2001c2110012036c0128e1f009e38ec06480031c59013e05d804f1d8e1554a0b88d511a602640018e5710364cfc078812e8007505c46a881b000503c604f89d31cd6335c0f8404f817633ac2408ec9009e16aca0b88d30132399c0f88e8f015a39ea06dce990176009470f8ecd047e03c476340c99c6e02ee05d80c8809f394c69a8ec8804b004476740098422387c027843f0012009406d80fd0b563b2471b8d371d1503f623f8e3901fa4a2ca1040fd9ca634dc72140db959a004c71c8ec7008a11fc0198e8d010600fc40c40ad808a19aa012c43f2582009204ece8f1cf601663118292809f19bc064403fa3ba0954a2892ce80131554004809d0f1611fc3378e1f009e1a8402c8e671c76451401f80ac80b319bc0648e6300b204047178e5926d23912027c47f0cde013c084942101b616ac0c080fc8213394c0c08e44809f11fc337804f0192040602c9140813b002423f866f1c3e027435081811c8a50842d580fd8192450204ececd013a3a6206dd37510362354a0b80ad81923b2204ec4cb00b319bc21f8acd00b21a7404e8e4f1c6e39dc9ba88211d16200c22e409d887e2b342398555037a16ac728944d008612f44d584090e9a16242f48e7907be0ae491e811680b315540de847f009e393c71b8e7726ea208440192891d15013e2d58399284252fc25e8045248a3902004c04f0aaa42dc02c818103d6396429a80090b56433c8a0400980f21a8423f9207001252fa02cc6a11c2638343ad81510c9a433c70e404fa16e11fc2aa92bf1c7638848a28e670d5200fc8678ec8807f50640bc881911e2001404183c300020d0c0dc401b9d3239949e28e8c801701b4005803f00360844056809d009e00ec0a0841300b23eaa027c03b0282104c02c86a108fe19bc02b80c9228216ac08a94bf028a013c519906a813b1a8423f809d1dc21d6c76f8ab101da248c76d91f909963ba41e1814502ae28cc76c409d8d4210fc04e8f34815b00fc00d80ad1dd63dd421f8acd01a33d0479a80b180ae0d2400940ad807e006c10880ad0cde10fc064803b1fea2b347de8159160a208440d880311aa2ff47fc80131fde0f7c2d589ab1f662f4c0588878815b006c10884130cde10fc0648057007611fc0688acd258201c4810804f26ea4ab440c881f103647748fc88d5148e36646ca9125015a43da068d14502b22c14065c81923ba48b489340ada82e19e433980ac81630ce455640ad9196056403c847f0b5614bc4d58595292215a43788751094e13e41f491ea809f05540ac9018807f013c00d80b11e6a0844337801b019202b47f7803b0d4211fc2d59417284252fc46a814f10364cfc0d2803e819310fc247890b0a02511c65b801900ce48e4306840d0dae115c4b7859f031a1eac59e9327148502b689280ad00ae00ec03c86a10c2e0f5423f85ab0d12505ca10892b297e234c46b823d028a477440a8a47011a095c12c817301920bdc556810310ca01ba064c47f01920ccc82c40ad80ae00ec31883d508fe19bc3d985bf015a2ff435a822b028a234c46b91dd102a291c046824d02e60a14100943b00dd02c621f86a108260164058403f9f4e16aca1094bf1f02053c01f8f92819343a42d58115284241a401f901680b31a8430b847f007608dc99a8a4100b2208440c881b0eb21d3c4fe892d1006235438894cb0946505c29b801507d20f9c11194c9114e22941288965122e0e74302867e80c3061c03891dd159a234ca61404f803608440278f350422018489392bf01960322032c473087e0192064c4730191032e23f85ab034d018621f82110d3a1a8c89392bf159a01847d984730076015c08a80c99b3604ac8924061848e0f5489590730ef2057c13f404f887e013c03080b19dd60276311847f030e095441691dd125a234c34094170bfa511c7b64061887e0f5434e86a31ef23dd43bc92bf048e2b343fb87f3056e05c2027c43f0cde013c23992bf159a0184038809d00ca3fba04ec583026101c6645801280c3091c23983d50cde1a740098c8b045e193c69784150ef248245ca87f70fe604240b8404f809e48b47fa404f904e206c6999375214a415401fc09f0139006e055801b005e3f5c69b80c8803702ac0178211003600fc030802f103247747eb922d221d00fe0178051023213a450280d11a4e4224699881b11aa2ff46e4918722fa064c103401b805e00ec23f85ab009e034400d80fd0d3a37247eb913705c6015c0098349221d006e017803f0036036a01fc02f007e235440d8061a6ea40e201fc24707aa00bca0b8dc31b8e3f5c009869d007e443a027c051023213a4502802f01a24b04219949f11aa206c6999088801701b40c580611eee013c0058053007600bc02b8481230a01c421f90cf1216511c82b80672472055420692ad08ae5642038c481235a16ac297811500e2429c8a383330486057c82b8155289a50844d584bd0e9a19045ca400b8016013a052c1a9020601bc9d58bb909362ed2005c03b00ae1204005843f00264cfc11e881923ba02340b980a5235a242ca23896f0032019c91c8870814b) (ReplayFast.packedGroup 6 0x1ac00180171ece010421d8eeb1a16341c7b6949f01820faa00bc02f002e000c21d83f304223d9c01380111eea132c280940d015e00f42408eea807b10ec1f18eeb1a1a3c4c79a93270a6a548430e92f1267a047441383d51dfe29b40b4958c802f000c21d806b1eee000c21d801700d602aa00bc003087601ac001803d1ece0194775843b07c6015c00b8f6d0a5e527c02688d2802f015c03d847f008210ec1f184a1298e4dbc06c81e711ba235446984c5098e12fc17888b523ba07bc53693df002e0e7c0718257292e20e4160809b0816340a032c4cb08fe0f8c78980991e6a16f4413403d800600347bb8003001a10eca4e88d323ba026200ac16d1579000e00a80031d4500b6746807f1cc9000e00a8003009d006670b8e331d0a01647384003802a000c016849100223afc21f813909c203146a98ae900321094528842d0a0a181c5b2857525a206842bd402d802a38e4108801500063afc016803d01e23b4a01ec03d090210fc0788ae9013900f60788e20805b00540908e1e803b346c8f7401580ca0054001801d005e01d400891671f92456c3678057090200ec5078819103a36c46da91dd102a3f345368173017e4584336940102f60b3c84286b107be058451e80e92066037c05281532261007603280150006084400e802d01a600b42708471005e004401e80711b9644444c9823327de45142f3814680e352642708471002208fc11b80711326443483781ab23b24072038cabd02da43ca01ec48129321384238802f0022283c40c91dd14da05cc01e908b02f245fc55e92cb02da06744aa403d8902283c40c91dd14da05cc7e6824d104227f4a4c84e108e200bc07992cb0a8e1d348c3910f0d4a488a016c011092200f200ec11f1fd200448d08c190902124421f8cb7017600ec0088a0f104220648cf89fd10064774a008fcd14da426c1268173010219b48d286b107be0d643a691210c3a05f432580130b9606b49ad8309003a138c206840900324eb4900401d88ae11640a1802d0d2e007405386cb0042103a032c003002a3d34055821109223d9c008803d827210fc062801900a632dc21692170c0e2d9496882670342401200ac01522d20844001801522b63d340328fc908ea01c41238b0f0f0605b44fc857d059253fc04a816722c2049401e908480e3061423a802f002609140ad8b05028a028c1648071003e025421981f9050e0ef204ac69d08fe0a0ca1f40719fe2132c14f40659f92459c69b9102806b11fc35194be802b000c108801500ca00d4069802f012a02ac8c2802f00e249648c14071805e01c48874095805e37640559185005e1a8404a8d371b122ba427084330c8a247ca4e40958d42185c01d847109c24b2c3a6805f1481019600180151aa6025410880652341025604a8d531fd102566a98095234634dc89040959aa63d9a030c1892a2900560018015006a02ac03080d301fe04a4017821129320254846940123b2209c81d881b03564cfc86d4095807611c435080b115d210ccac2943f047e0f5404a40b1a93200bc8449401104e206c99f801280c300bc7eb80ab006a01840179183293200bc0e2908923b240e2030c02f22fe460492c90d51916443201ac135005e45ec7e9803522f234dc8854035826a00bc6e08fd322f600d4869910b05c61a740304035805e322c885401580060844058821101b6005407580c50b9604e400c843f15d22c742708471293200d41598fa523aa3fda075c0eb087e04e400c80c515d22c742708471293200d40778a0f1032476c09940ef847a08fc86340eb818a172c30b86a1262208f411f8139003210fc57480c5163a13842389499006a41848a091d92019005610880db01fe03ac7778ee90c2e10fc5748edd163a3b6406285cb027200642708471293200d476d8ee10476568448e892129c6217400a81cc81d710fc574805701d63dc479181631e6503ae09c8019018a10fc58e84e108e2526401a80eb1e8a3c0c1a88f1681d7031423884e10272006421f80352932172c57481911e2656844e7940081b73fa47b38c1901e902c6075869d016203f423880db09c204e421f80c515d20064077817e806b05b401a40ef8ef615dc077925c81b7514ca7d84610bd2036c09c843f084a32dc94a40fda3421a7407e94fd234503f621f84731fb610541eb87790bc618ac291920125b610946fd40db81b6136a01cc69d1eda00e47bc40f5941e20648ee8fcd224209548d140e9903a205440c91dd00ae03a495140eb81d602c201ac0351a322c6477a40eb81ea46840b684e1027210fc06280eb1ac903d61ad8f671fd2448403091a2819348f49c68779071102363bc808c816303fc058914501ea03f4a4c80c881fb3bb47bd8f3700ae0d249c98f2681eb469c7b48feb224600eca1340b181e210fc566913d1fd2448405891a281e3138409c843f018a10942f185e909c211cc01a934125b503be5b2845f085903ae01a8b1900323bd408240db880232da064cb1d214a46ac82a91d91fe9026679a8f77030e3baa005cf790b5e3db2001c00b0006013a046c6b31cf1003e0a7853500f2003a045c08b01dd01b60178eae809f00bc755400380da002c001400f8c4608cc187844d1aa900263c283230705000e108800901b600940018e1f1c723b3400780bb1d8d003e24085ab001e013c732400f8a5e)))) (q (q (ReplayFast.packedGroup 6 0x8dc02d412180ae0a0208fc123104d04761f191f680bb138c02e411b80be283a06cc00100b500760698c8b01b1001e0258c8b005900062468255178e08dc0038001003901660098059008d031ea0f80f2807f123401f405d80a6017202cc48d00b101260a680c6805700ac0244115822a029208bc54f033e52b2034d26f00d1045612a89608223322c02a410f81a6003402640d5815a003406f4025a4a6009412a86230449000e00180d48217000c185410980060822082c00319b10406001919881ff000c6e940fd8006337a07ac0031ab103ce001913881e3000c6c540ef80063772075c0031bbd03a60018f2e81cb000c82040e380063732070c0030d55037e001919681b7000c75c40d98006438a06bc00322e5034e001911a81a3000c8c940cf8006410a062c0030879030e001918c8183000c8c540bf8006462205ec0031d6902e60018e9e816f000c8a740b180064542057c00322ad02b600191528157000c81740a7800634fa052c003203d028e001903e8143000c81e409d8006392a04dc003208902660018d40812b000c69e40898006424a03fc003210101f6001900280f3000c838407580064252038c00320c501b6001909080d7000c84740678006397a032c0031d6d018e001919080c3000c8cd405b80063a1a02ac0032229013e0019108809b000c87f404b8006445a023c00322310106001911c807b000c7544039800645c201ac0031d6500ce0018eba805f000c66e402d8006437a013c0031ce5009600190b48047000c86e401b8006404200cc0031ebd002e7f080038006002c02740038032002c00182110036009403889f91c3e091c0af83d507e6011c26580c9011a1aec0118ecf1d7e0b3c019803480470fcc265824702be0f54064808d1c7203fc01c81192a2e00b4011869d015a3a3200dc0190016000c00d80251c3e085c0b683d507e61e0c587824705920324a8082cf06323b1c2d781368037002c001801b004b387c00882168037002c00183e3003601d40128433004e00bc7068e091456388c7108e1100fa14d412a8617288e1a845b0402f801a216c017402781fe009c0178e0d1c12388c7108e1104aa1a846e2402f801a399c74780cf1da5006e00c800b00060fcc108802f182a10cc01c804b00363a6ca2380671d9e387c75f813f0066010201cc119002633a402d81f5063a1db4050402f8006002c7678e8d1c3e0b5471c402587c601ac01e8e2307de388200dcebf1c723b1c732804d1ca10066005800300360064012807102c2152400881fd01fe00bc8a08e811c5e3a748a48aef0c46095435180bc805f387c71c8011005e3b3a016ce7f1d26016476b40279c3a003476440258032002c00180251cb2450403c807d08fa14ec0088e9d1d02188c889882f1c5e095494d40258032002c0018e1f008e0034016806b004a399c76481c71c7608cc0dd4025804a3994016847f1d8e3a3429d8026805b05347324019803600b400c8161031201844e0942b0b462334a62851306ca06a2016c00b00060fcc70980e100d5006600180190016019200cc01b0016000c1088ecd07e600640168ef3007100b600884750a86123c23b8b11288a02fc29f819715110066008809900220bcc04a83e300aa0224016848100da01fc00c84d500c638341888e1080ab08e4931402d85e60f8c60a94d11ca2015401640999c1e39ac715941f1cf902564028e0d0292382a03fce0b1c4e135472440799652384a00dc0030016006c03840759c36003476040719d9a01960068e1e809b16aca3f40418b6200d2013c079061e08cc31184028037002c70f80030016006c013801100163b3c001800b07e6038471c802fa83e3a32013c011004e01ac70d8e231c3a527c46993291c21009e017806b0996385a00dc00b1cca002c01380111c3e3b3c001936b1032002c23f801b1d7d00e60178038807b01ac706403980d6385a013ce61029e05447094017861e08d4223400b800610ec0358eeb007a005c0018211001618c4032847500ae0394020843b004e00e4250936f11a612f48ee88cd030e3ccc92d8f06804f0f7c35985b501862c44068400b805e000c21d83f3004e000c02680650006005c01e804101ca01347bb843b07e608447b68d0b1a0e01c400582cf28061a9413a83ea80e301046838d0b00ae01ec21d83e30f6601c40b9882514da4fa441391dd05e2227c45a88d307f60ff443984a1097a1bd42e6863d27921d8c31993d923ee224499e8f13095214e413d86c71dfe203443580b9016e0afc1b040718d620f7c686849107c63cd430e91f71e2615240b0942d058a54540d480df023627047008e7915ee1a5a026c04d1ee900f6001843b00d63bac01e801700060194017843b07e6009c240804108760fcc7ba80bf02e629b441391dd116a234c1fd932b097a312416740659eea00447bb403d80060034775802f007a000c0068017008210ec1f98211090201940db8f771a16341c686802709263cd40ec84a10d3a1a94167879d099a0bbc3b987670a0e1b8c4b880d680cb000c0208481007a003400b843b07e63ddc6858d0723ca004c13a83fd0d4a22cc16791dd25c622c2026c6170d4211fc21d949d11b624b438888d323ba39b402b80d903ce23749a48a6d01c60bc412c8257101100f6001800d0876527446991dd0cde026200bc0030876) (q (ReplayFast.packedGroup 6 0xdc06786b31771001601480570026000c108800502e600c40198793006a029412a862319160004a1c801b019e1a7400f403580260d1402c40318052004c246866f0006057c17b8119022a057c1eb822b006900160098029091a249c41588fd006200cc1eb88271036283c11593b3028a19bc0018005006b0424064808c800b004c014848d124e20ac47e80310066209c40d8a0f0cde027c31d8345216e52bc3d8808d0e9200ac00240338006026c85b80af00560102018c52f1b1d00a602d8003013a02f4009803102f2019c85b80b905aa507c01480268063000406d862304aa000c04e848d00f602446ab882f004e4ce405c8135283e00d4017c12d01e500ae246807b0c46044c9164029868a03ca011c9fd27710086000804c802f48b4023401190324774916804a8007000c080801104aa011a008c01101aa0194009848d148e209c40d801101be4dd40218001010617cca4c80548027000c080401180220404032848d148e209c40d8012802b04440114013a6ea010c0608013015a020c96b85f313f203ca009d37501820d6c27080f3248a060c009400980024482002c10f01d1000e00880df025e001401090cf00320054079823f0006002407380890052283c41088191006476c0608017008d00a601a803d0a6a0f942438132804300640178029025e000c0048005002a03cc11f8021018214d4410880301ce20648ed801701e202ec015402f8052000c00c801501e608fc010882110060024073881923b6030400b805a802b04bc00280090032000c00a802f219e0304044814f0a6a00ac013803d00b6011409b402f802a006402f8005025e006400a82110176002406080030042022429a814f005614d440c8823066201ec01e802f07ca121c3ce88d10c2a0432017c81f23f220648ed882300f6009c01a8105005e027401e8033029e14d435f832b07ca121c606875311a215b40bb86190c361324260831a802b00540978009000a00a400c80c1029e14d40158211017500ae01d8039026e011a00ac12f066600a4002800900324f7401a809d0176053c29a8043007a04dc02d4005800a0064079823f0006002407380871042206440191db002a01b405f80170095005600c800501e603740144005802a0064097833300be018c01481790916002400c8005018100a60018088802b002400c800301120054051809d0242028200ac019002a048c8ec8124802b00644a18062801304bc0048d8d003211c42a1849309c20054079823f0006008496580e50112025c40c91db23ba2af40a28d530022019402b945902e6255438193fb086600a2004c12f09c211c4001800900a204643628a712afe37d40b5955f241a51942f8845f08d200c40158a010a4e43bc18c87e70115002600c8003001203cc04480dd00c500860668a0f013900260018019025e002409384e108e235940b6876f14be15149f88089021603942f9808310322684031400981fa03d407191d90131000e00880df025e00242a78493026204e40c4938b09fa16943d184cb0032526485b806500760304010800301ca10cc9ba88190053450c01c40218076015c0c4805f141e208440c880300f600e400983e5090e017402340038182124c2a78189092a049c0298117016632ac2078b8f01ca000c25e8093074a4dd414c8a8c801300640979499216e004403d8009086610fc07b802101a2033c06180db01ae14bc021815500ae0f9404193b3103220748ee88bf293620540699279280e08742c585c1274900860978009087e03dc2198019293242dc008802107be1ac403080570052017c5078961198e206440e824d0206477440a8a6d089205cc10095832b1d00a60db8047007608dc30e93351042206c4018073007203fc047402181ee00a401d80c100ee03940208021009500a603480348013004406f80190012017c097802907be1ac43d990b7024e050420983590e9a019402380570216021440c91dd1042200c09783f30cde1874039812901ca018c07f80e124f2249c4988253049e05ec4628833018a041c56a40618286016a014c009025e0064a4c90b701820184085933501ca207c0aa802880ef00e41f2812b027a05540724069817a0274091825d0065018602f804b014a0974020405d835a4bdc3fc866126b5008629781550ea6107a004c01101be04bc029812729320204008814109220e1c65b800907be1ac409f835900ba115c22c8021081e17bc153878d00ee1e6434b87f50e5a3802010d4990d961ac41ef812709ae139c01082a70d2e1fd403b8261041500260a08019025e526485b8011001203cc001806100aa012c05280410a5e010c0544061803208dc043813b103e00a68fc806326f60182004c491196e049ca4c815f001206bc01485ef0bce01a20a0c141008d050e01a803d017a0274297804302aa04da0a0c61d003208dc097949900f600e40328a0f01822064a4d8062827f0f7c21f86b1036a0d62004c24307aa1a7c15485ef0012540209dc12f2932030209cc54f127104de1f284870279044e417813481ef121c07b40ed842205a41ea8113034606a40c680b2802f005c076413587c6368a099c84b00b504be00880ad025e037a098c18f0a0504be0068018825714bc03141178312084408b41298c3a08dc5204125846e012a08fc48b00fa029408f94008247) (ReplayFast.packedGroup 4 0x47c0528bf7019e188c0509259023a02aa008c007000a00a40098011003e13a400a955d01cd007e01d848d00f6007ca00853b17ee20bc02a80b70c46444a00fc06b00f200ac03f40158076123404193b3103205e48ee922d00f10046002801309ca005403c800100ea4ce400880c700fd00562728007000a00a4a008179104e206c423886f002a007caae80f2803f012495780d2802b139499c801101e601240a6936b0099004623a816f016a1e0c6d340078026000c0518007005a004405f804b0002034499c80b1283e00ba008c00500da00a401d8013002203e2003c013000e00a2002c0290026001400a8007836e001a00ac003000a028c00a80f3068a00b200ac005002a02fc014803b002605640088082800b0054002401d8236007200ac0130006526400a80ab003e27e4079941f0149007e001800d019d00560b08549259a37d487290e706ce231a002c0290026000c00280a1216e02dc00a80f3283e015200ac00301420d1400a4005800a03cc001802902b200ec041881f23f2197400f809b01de03ac85b80af02ce4e5200fc0030052004c2468159276600ec041881923ba207c8fc865d24f200fc0bd852f003e0574052401f87be00ec041881d102a208c40c848d276605cc02b800305ee040c08c806f014e02549d589a301f6))) (q (ReplayFast.packedGroup 3 0x2600891a10022002400940118026004406c8ecc8023004400d803b002600149908075019603e200dc01100064152008c011002b004c000800301490046108800d000a004c000803b00f64c8400880bb002a206403c85351f52013a00ac0f900f100460108012800f000c0724005800e00a40029401104e21bc00a80110026007c00d802501e5006e001801b2802209c40d812d0039007e0038029000a5004413881b002a004400990c501e6000c00e812d01c9001600880050052007c0094015802200140148013002a007e0388c8b00f10056003802900762fdc0604011800e0014014803b00ae004c001801100fa) (q (ReplayFast.packedGroup 2 0xf5408c81a901da05cc6ab8026801b0034002932100f2001499080f50232004c246825519162584038823301da03ca006c03b01f2206400991dd002d002699080048003037c00080d9002500060098001001a00140048617002a00ec02684e50a8611c45798a5f2596172c0a2816f0e9a020c07980231041) (ReplayFast.packedGroup 1 0x1600640008007000a0bcc060800301ca003402d800d0012019c07e8013091a001400780f302d2)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok38012 : (runProg 6 (evenMask 217) (s38012,get4 s38012 0) p38012).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H4_R1_H1_R1.H2 := by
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
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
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
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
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
  have Z512 := (m.sepC 10 (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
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
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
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
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z738 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z744 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z754 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z760 := (m.upC 14 1 [15, 30, 46] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z766 := (m.upC 14 1 [12, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z852 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z884 := (m.upC 17 0 [16, 19, 21] (by decide))
  have Z885 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z887 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z890 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z909 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z911 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z913 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z918 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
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
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z977 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1043 := (m.upC 20 0 [21, 22, 16] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1046 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1049 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1051 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1055 := (m.upC 20 0 [22, 16, 52] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1066 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1100 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1103 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1104 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1112 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1113 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1115 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1162 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1168 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1233 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1237 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1239 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1243 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1246 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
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
  have Z1319 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1326 := (m.upC 25 0 [29, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1331 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.pinC 26 0 (by decide))
  have Z1361 := (m.pinC 26 1 (by decide))
  have Z1363 := (m.upC 26 0 [27, 30] (by decide))
  have Z1369 := (m.upC 26 0 [24, 10] (by decide))
  have Z1371 := (m.upC 26 0 [30, 18] (by decide))
  have Z1372 := (m.upC 26 0 [30, 10] (by decide))
  have Z1374 := (m.upC 26 0 [18, 10] (by decide))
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
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1457 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1463 := (m.upC 28 0 [30, 12, 60] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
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
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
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
  have Z1610 := (m.upC 31 0 [30, 29, 63] (by decide))
  have Z1619 := (m.upC 31 0 [29, 27, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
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
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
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
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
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
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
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
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1878 := (m.upC 36 0 [38, 32] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1881 := (m.upC 36 0 [38, 4] (by decide))
  have Z1882 := (m.upC 36 0 [32, 44] (by decide))
  have Z1883 := (m.upC 36 0 [32, 52] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1893 := (m.upC 36 1 [37, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 32] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1897 := (m.upC 36 1 [38, 4] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1899 := (m.upC 36 1 [32, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1902 := (m.upC 36 1 [44, 4] (by decide))
  have Z1903 := (m.upC 36 1 [52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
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
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2032 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2037 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2136 := (m.upC 41 0 [45, 57, 9] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2155 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2159 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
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
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2296 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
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
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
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
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2403 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2438 := (m.upC 47 0 [46, 45, 63] (by decide))
  have Z2443 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2449 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2558 := (m.upC 49 0 [53, 57, 33] (by decide))
  have Z2559 := (m.upC 49 0 [53, 57, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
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
  have Z2594 := (m.sepC 50 (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2708 := (m.upC 52 0 [53, 60, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2714 := (m.upC 52 0 [54, 60, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2720 := (m.upC 52 0 [60, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2861 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2867 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2873 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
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
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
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
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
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
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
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
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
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
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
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
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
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
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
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
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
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
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3946 := (m.poolC true [47] [4, 32] 0 1 (by decide))
  have Z4058 := (m.poolC true [11, 19] [4] 1 0 (by decide))
  have Z4062 := (m.poolC true [11, 21] [4] 1 0 (by decide))
  have Z4066 := (m.poolC true [11, 22] [4] 1 0 (by decide))
  have Z4070 := (m.poolC true [11, 25] [4] 1 0 (by decide))
  have Z4074 := (m.poolC true [11, 28] [4] 1 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [4] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 35] [4] 1 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4086 := (m.poolC true [11, 41] [4] 1 0 (by decide))
  have Z4090 := (m.poolC true [11, 42] [4] 1 0 (by decide))
  have Z4094 := (m.poolC true [11, 47] [4] 1 0 (by decide))
  have Z4096 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 49] [4] 1 0 (by decide))
  have Z4102 := (m.poolC true [11, 50] [4] 1 0 (by decide))
  have Z4106 := (m.poolC true [11, 55] [4] 1 0 (by decide))
  have Z4110 := (m.poolC true [11, 59] [4] 1 0 (by decide))
  have Z4114 := (m.poolC true [11, 61] [4] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 62] [4] 1 0 (by decide))
  have Z4126 := (m.poolC true [13, 19] [4] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [4] 1 0 (by decide))
  have Z4131 := (m.poolC true [13, 21] [32] 0 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 28] [4] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 31] [4] 1 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4150 := (m.poolC true [13, 35] [4] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 47] [4] 1 0 (by decide))
  have Z4163 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4164 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 55] [4] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 59] [4] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 62] [4] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [14, 19] [4] 1 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [4] 1 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [4] 1 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [4] 1 0 (by decide))
  have Z4214 := (m.poolC true [14, 35] [4] 1 0 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4218 := (m.poolC true [14, 41] [4] 1 0 (by decide))
  have Z4224 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4226 := (m.poolC true [14, 47] [4] 1 0 (by decide))
  have Z4228 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4230 := (m.poolC true [14, 49] [4] 1 0 (by decide))
  have Z4234 := (m.poolC true [14, 50] [4] 1 0 (by decide))
  have Z4242 := (m.poolC true [14, 59] [4] 1 0 (by decide))
  have Z4246 := (m.poolC true [14, 61] [4] 1 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [4] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [19, 22] [4] 1 0 (by decide))
  have Z4262 := (m.poolC true [19, 25] [4] 1 0 (by decide))
  have Z4266 := (m.poolC true [19, 28] [4] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 31] [4] 1 0 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4274 := (m.poolC true [19, 35] [4] 1 0 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4278 := (m.poolC true [19, 41] [4] 1 0 (by decide))
  have Z4282 := (m.poolC true [19, 42] [4] 1 0 (by decide))
  have Z4286 := (m.poolC true [19, 47] [4] 1 0 (by decide))
  have Z4287 := (m.poolC true [19, 47] [32] 0 0 (by decide))
  have Z4288 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4290 := (m.poolC true [19, 49] [4] 1 0 (by decide))
  have Z4294 := (m.poolC true [19, 50] [4] 1 0 (by decide))
  have Z4298 := (m.poolC true [19, 55] [4] 1 0 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4302 := (m.poolC true [19, 59] [4] 1 0 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [19, 61] [4] 1 0 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [19, 62] [4] 1 0 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [4] 1 0 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [21, 28] [4] 1 0 (by decide))
  have Z4324 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4326 := (m.poolC true [21, 31] [4] 1 0 (by decide))
  have Z4327 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 41] [4] 1 0 (by decide))
  have Z4342 := (m.poolC true [21, 47] [4] 1 0 (by decide))
  have Z4343 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4344 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4346 := (m.poolC true [21, 49] [4] 1 0 (by decide))
  have Z4348 := (m.poolC true [21, 49] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [21, 55] [4] 1 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [21, 59] [4] 1 0 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [4] 1 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [21, 62] [4] 1 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4370 := (m.poolC true [22, 25] [4] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [4] 1 0 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4390 := (m.poolC true [22, 42] [4] 1 0 (by decide))
  have Z4394 := (m.poolC true [22, 47] [4] 1 0 (by decide))
  have Z4396 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [22, 50] [4] 1 0 (by decide))
  have Z4406 := (m.poolC true [22, 55] [4] 1 0 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4410 := (m.poolC true [22, 59] [4] 1 0 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [25, 28] [4] 1 0 (by decide))
  have Z4424 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [25, 31] [4] 1 0 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4430 := (m.poolC true [25, 35] [4] 1 0 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4434 := (m.poolC true [25, 41] [4] 1 0 (by decide))
  have Z4438 := (m.poolC true [25, 42] [4] 1 0 (by decide))
  have Z4442 := (m.poolC true [25, 47] [4] 1 0 (by decide))
  have Z4443 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4444 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4446 := (m.poolC true [25, 49] [4] 1 0 (by decide))
  have Z4448 := (m.poolC true [25, 49] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [25, 50] [4] 1 0 (by decide))
  have Z4454 := (m.poolC true [25, 55] [4] 1 0 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [25, 59] [4] 1 0 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4462 := (m.poolC true [25, 61] [4] 1 0 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [25, 62] [4] 1 0 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [28, 31] [4] 1 0 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4474 := (m.poolC true [28, 35] [4] 1 0 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4478 := (m.poolC true [28, 41] [4] 1 0 (by decide))
  have Z4482 := (m.poolC true [28, 42] [4] 1 0 (by decide))
  have Z4486 := (m.poolC true [28, 47] [4] 1 0 (by decide))
  have Z4488 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [28, 50] [4] 1 0 (by decide))
  have Z4498 := (m.poolC true [28, 55] [4] 1 0 (by decide))
  have Z4500 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [28, 59] [4] 1 0 (by decide))
  have Z4504 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [28, 61] [4] 1 0 (by decide))
  have Z4508 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [28, 62] [4] 1 0 (by decide))
  have Z4512 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [31, 35] [4] 1 0 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [31, 41] [4] 1 0 (by decide))
  have Z4520 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [31, 42] [4] 1 0 (by decide))
  have Z4526 := (m.poolC true [31, 47] [4] 1 0 (by decide))
  have Z4527 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4528 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [31, 49] [4] 1 0 (by decide))
  have Z4532 := (m.poolC true [31, 49] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 50] [4] 1 0 (by decide))
  have Z4536 := (m.poolC true [31, 50] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 55] [4] 1 0 (by decide))
  have Z4540 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 59] [4] 1 0 (by decide))
  have Z4544 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 61] [4] 1 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 62] [4] 1 0 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4554 := (m.poolC true [35, 41] [4] 1 0 (by decide))
  have Z4556 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4558 := (m.poolC true [35, 42] [4] 1 0 (by decide))
  have Z4560 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4562 := (m.poolC true [35, 47] [4] 1 0 (by decide))
  have Z4564 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4566 := (m.poolC true [35, 49] [4] 1 0 (by decide))
  have Z4568 := (m.poolC true [35, 49] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [35, 50] [4] 1 0 (by decide))
  have Z4572 := (m.poolC true [35, 50] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [35, 55] [4] 1 0 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [35, 59] [4] 1 0 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4582 := (m.poolC true [35, 61] [4] 1 0 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [35, 62] [4] 1 0 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4590 := (m.poolC true [41, 42] [4] 1 0 (by decide))
  have Z4594 := (m.poolC true [41, 47] [4] 1 0 (by decide))
  have Z4596 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4598 := (m.poolC true [41, 49] [4] 1 0 (by decide))
  have Z4602 := (m.poolC true [41, 50] [4] 1 0 (by decide))
  have Z4606 := (m.poolC true [41, 55] [4] 1 0 (by decide))
  have Z4610 := (m.poolC true [41, 59] [4] 1 0 (by decide))
  have Z4612 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4614 := (m.poolC true [41, 61] [4] 1 0 (by decide))
  have Z4616 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [41, 62] [4] 1 0 (by decide))
  have Z4620 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4622 := (m.poolC true [42, 47] [4] 1 0 (by decide))
  have Z4624 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4626 := (m.poolC true [42, 49] [4] 1 0 (by decide))
  have Z4630 := (m.poolC true [42, 50] [4] 1 0 (by decide))
  have Z4634 := (m.poolC true [42, 55] [4] 1 0 (by decide))
  have Z4638 := (m.poolC true [42, 59] [4] 1 0 (by decide))
  have Z4642 := (m.poolC true [42, 61] [4] 1 0 (by decide))
  have Z4644 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4646 := (m.poolC true [42, 62] [4] 1 0 (by decide))
  have Z4648 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [4] 1 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [32] 0 1 (by decide))
  have Z4654 := (m.poolC true [47, 50] [4] 1 0 (by decide))
  have Z4656 := (m.poolC true [47, 50] [32] 0 1 (by decide))
  have Z4658 := (m.poolC true [47, 55] [4] 1 0 (by decide))
  have Z4660 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4662 := (m.poolC true [47, 59] [4] 1 0 (by decide))
  have Z4664 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 61] [4] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [4] 1 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [49, 55] [4] 1 0 (by decide))
  have Z4680 := (m.poolC true [49, 55] [32] 0 1 (by decide))
  have Z4682 := (m.poolC true [49, 59] [4] 1 0 (by decide))
  have Z4684 := (m.poolC true [49, 59] [32] 0 1 (by decide))
  have Z4686 := (m.poolC true [49, 61] [4] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 61] [32] 0 1 (by decide))
  have Z4690 := (m.poolC true [49, 62] [4] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [50, 55] [4] 1 0 (by decide))
  have Z4696 := (m.poolC true [50, 55] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [50, 59] [4] 1 0 (by decide))
  have Z4700 := (m.poolC true [50, 59] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 61] [4] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 61] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [50, 62] [4] 1 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [55, 59] [4] 1 0 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [4] 1 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [4] 1 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [4] 1 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [4] 1 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [4] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 49, 61] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 49, 61] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5939 := (m.poolC false [51] [24, 58] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [58] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [24] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [58] 0 1 (by decide))
  have Z5961 := (m.poolC false [3, 9] [24] 0 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [24] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [58] 0 1 (by decide))
  have Z5965 := (m.poolC false [3, 12] [24] 0 0 (by decide))
  have Z5966 := (m.poolC false [3, 12] [24] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [24] 1 0 (by decide))
  have Z5977 := (m.poolC false [3, 20] [24] 0 0 (by decide))
  have Z5978 := (m.poolC false [3, 20] [24] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 20] [58] 0 1 (by decide))
  have Z5997 := (m.poolC false [3, 39] [24] 0 0 (by decide))
  have Z5998 := (m.poolC false [3, 39] [24] 1 0 (by decide))
  have Z5999 := (m.poolC false [3, 39] [58] 0 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [58] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 45] [24] 1 0 (by decide))
  have Z6013 := (m.poolC false [3, 51] [24] 0 0 (by decide))
  have Z6014 := (m.poolC false [3, 51] [24] 1 0 (by decide))
  have Z6015 := (m.poolC false [3, 51] [58] 0 0 (by decide))
  have Z6016 := (m.poolC false [3, 51] [58] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 53] [58] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 54] [24] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 54] [58] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 63] [58] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [24] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 20] [58] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 29] [24] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [24] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [58] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [24] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [58] 0 1 (by decide))
  have Z6081 := (m.poolC false [5, 46] [24] 0 0 (by decide))
  have Z6083 := (m.poolC false [5, 46] [58] 0 0 (by decide))
  have Z6084 := (m.poolC false [5, 46] [58] 0 1 (by decide))
  have Z6085 := (m.poolC false [5, 51] [24] 0 0 (by decide))
  have Z6086 := (m.poolC false [5, 51] [24] 1 0 (by decide))
  have Z6087 := (m.poolC false [5, 51] [58] 0 0 (by decide))
  have Z6088 := (m.poolC false [5, 51] [58] 0 1 (by decide))
  have Z6089 := (m.poolC false [5, 53] [24] 0 0 (by decide))
  have Z6091 := (m.poolC false [5, 53] [58] 0 0 (by decide))
  have Z6092 := (m.poolC false [5, 53] [58] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 63] [58] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [24] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 12] [58] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [24] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 20] [24] 1 0 (by decide))
  have Z6126 := (m.poolC false [6, 29] [24] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [24] 1 0 (by decide))
  have Z6138 := (m.poolC false [6, 39] [24] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 45] [24] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 45] [58] 0 1 (by decide))
  have Z6153 := (m.poolC false [6, 51] [24] 0 0 (by decide))
  have Z6154 := (m.poolC false [6, 51] [24] 1 0 (by decide))
  have Z6155 := (m.poolC false [6, 51] [58] 0 0 (by decide))
  have Z6156 := (m.poolC false [6, 51] [58] 0 1 (by decide))
  have Z6162 := (m.poolC false [6, 54] [24] 1 0 (by decide))
  have Z6166 := (m.poolC false [6, 63] [24] 1 0 (by decide))
  have Z6170 := (m.poolC false [9, 12] [24] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [24] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 20] [24] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 34] [24] 1 0 (by decide))
  have Z6201 := (m.poolC false [9, 39] [24] 0 0 (by decide))
  have Z6203 := (m.poolC false [9, 39] [58] 0 0 (by decide))
  have Z6204 := (m.poolC false [9, 39] [58] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 45] [24] 1 0 (by decide))
  have Z6214 := (m.poolC false [9, 46] [24] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 51] [24] 1 0 (by decide))
  have Z6219 := (m.poolC false [9, 51] [58] 0 0 (by decide))
  have Z6220 := (m.poolC false [9, 51] [58] 0 1 (by decide))
  have Z6232 := (m.poolC false [9, 63] [58] 0 1 (by decide))
  have Z6238 := (m.poolC false [12, 17] [24] 1 0 (by decide))
  have Z6242 := (m.poolC false [12, 20] [24] 1 0 (by decide))
  have Z6250 := (m.poolC false [12, 29] [24] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 33] [24] 1 0 (by decide))
  have Z6258 := (m.poolC false [12, 34] [24] 1 0 (by decide))
  have Z6264 := (m.poolC false [12, 39] [58] 0 1 (by decide))
  have Z6270 := (m.poolC false [12, 45] [24] 1 0 (by decide))
  have Z6276 := (m.poolC false [12, 46] [58] 0 1 (by decide))
  have Z6277 := (m.poolC false [12, 51] [24] 0 0 (by decide))
  have Z6278 := (m.poolC false [12, 51] [24] 1 0 (by decide))
  have Z6279 := (m.poolC false [12, 51] [58] 0 0 (by decide))
  have Z6284 := (m.poolC false [12, 53] [58] 0 1 (by decide))
  have Z6286 := (m.poolC false [12, 54] [24] 1 0 (by decide))
  have Z6292 := (m.poolC false [12, 63] [58] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 20] [24] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 29] [24] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [24] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [58] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 39] [24] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 45] [24] 1 0 (by decide))
  have Z6379 := (m.poolC false [17, 45] [58] 0 0 (by decide))
  have Z6382 := (m.poolC false [17, 46] [24] 1 0 (by decide))
  have Z6385 := (m.poolC false [17, 51] [24] 0 0 (by decide))
  have Z6386 := (m.poolC false [17, 51] [24] 1 0 (by decide))
  have Z6387 := (m.poolC false [17, 51] [58] 0 0 (by decide))
  have Z6388 := (m.poolC false [17, 51] [58] 0 1 (by decide))
  have Z6406 := (m.poolC false [20, 29] [24] 1 0 (by decide))
  have Z6408 := (m.poolC false [20, 29] [58] 0 1 (by decide))
  have Z6410 := (m.poolC false [20, 33] [24] 1 0 (by decide))
  have Z6416 := (m.poolC false [20, 34] [58] 0 1 (by decide))
  have Z6418 := (m.poolC false [20, 39] [24] 1 0 (by decide))
  have Z6426 := (m.poolC false [20, 45] [24] 1 0 (by decide))
  have Z6429 := (m.poolC false [20, 46] [24] 0 0 (by decide))
  have Z6430 := (m.poolC false [20, 46] [24] 1 0 (by decide))
  have Z6432 := (m.poolC false [20, 46] [58] 0 1 (by decide))
  have Z6433 := (m.poolC false [20, 51] [24] 0 0 (by decide))
  have Z6434 := (m.poolC false [20, 51] [24] 1 0 (by decide))
  have Z6435 := (m.poolC false [20, 51] [58] 0 0 (by decide))
  have Z6436 := (m.poolC false [20, 51] [58] 0 1 (by decide))
  have Z6448 := (m.poolC false [20, 63] [58] 0 1 (by decide))
  have Z6493 := (m.poolC false [29, 33] [24] 0 0 (by decide))
  have Z6495 := (m.poolC false [29, 33] [58] 0 0 (by decide))
  have Z6516 := (m.poolC false [29, 46] [58] 0 1 (by decide))
  have Z6517 := (m.poolC false [29, 51] [24] 0 0 (by decide))
  have Z6518 := (m.poolC false [29, 51] [24] 1 0 (by decide))
  have Z6519 := (m.poolC false [29, 51] [58] 0 0 (by decide))
  have Z6520 := (m.poolC false [29, 51] [58] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [24] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [58] 0 1 (by decide))
  have Z6553 := (m.poolC false [33, 51] [24] 0 0 (by decide))
  have Z6554 := (m.poolC false [33, 51] [24] 1 0 (by decide))
  have Z6555 := (m.poolC false [33, 51] [58] 0 0 (by decide))
  have Z6556 := (m.poolC false [33, 51] [58] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 53] [24] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 54] [58] 0 1 (by decide))
  have Z6568 := (m.poolC false [33, 63] [58] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 45] [24] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 45] [58] 0 1 (by decide))
  have Z6585 := (m.poolC false [34, 51] [24] 0 0 (by decide))
  have Z6586 := (m.poolC false [34, 51] [24] 1 0 (by decide))
  have Z6587 := (m.poolC false [34, 51] [58] 0 0 (by decide))
  have Z6588 := (m.poolC false [34, 51] [58] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 53] [58] 0 1 (by decide))
  have Z6612 := (m.poolC false [39, 46] [58] 0 1 (by decide))
  have Z6613 := (m.poolC false [39, 51] [24] 0 0 (by decide))
  have Z6614 := (m.poolC false [39, 51] [24] 1 0 (by decide))
  have Z6615 := (m.poolC false [39, 51] [58] 0 0 (by decide))
  have Z6616 := (m.poolC false [39, 51] [58] 0 1 (by decide))
  have Z6617 := (m.poolC false [39, 53] [24] 0 0 (by decide))
  have Z6618 := (m.poolC false [39, 53] [24] 1 0 (by decide))
  have Z6619 := (m.poolC false [39, 53] [58] 0 0 (by decide))
  have Z6625 := (m.poolC false [39, 63] [24] 0 0 (by decide))
  have Z6627 := (m.poolC false [39, 63] [58] 0 0 (by decide))
  have Z6654 := (m.poolC false [45, 46] [24] 1 0 (by decide))
  have Z6657 := (m.poolC false [45, 51] [24] 0 0 (by decide))
  have Z6658 := (m.poolC false [45, 51] [24] 1 0 (by decide))
  have Z6659 := (m.poolC false [45, 51] [58] 0 0 (by decide))
  have Z6660 := (m.poolC false [45, 51] [58] 0 1 (by decide))
  have Z6672 := (m.poolC false [45, 63] [58] 0 1 (by decide))
  have Z6673 := (m.poolC false [46, 51] [24] 0 0 (by decide))
  have Z6674 := (m.poolC false [46, 51] [24] 1 0 (by decide))
  have Z6675 := (m.poolC false [46, 51] [58] 0 0 (by decide))
  have Z6689 := (m.poolC false [51, 53] [24] 0 0 (by decide))
  have Z6690 := (m.poolC false [51, 53] [24] 1 0 (by decide))
  have Z6691 := (m.poolC false [51, 53] [58] 0 0 (by decide))
  have Z6693 := (m.poolC false [51, 54] [24] 0 0 (by decide))
  have Z6694 := (m.poolC false [51, 54] [24] 1 0 (by decide))
  have Z6695 := (m.poolC false [51, 54] [58] 0 0 (by decide))
  have Z6696 := (m.poolC false [51, 54] [58] 0 1 (by decide))
  have Z6697 := (m.poolC false [51, 63] [24] 0 0 (by decide))
  have Z6698 := (m.poolC false [51, 63] [24] 1 0 (by decide))
  have Z6699 := (m.poolC false [51, 63] [58] 0 0 (by decide))
  have Z6700 := (m.poolC false [51, 63] [58] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 12] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 20] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 46] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 29] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 45] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 53] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 12, 63] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 45] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 20, 46] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 20, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 45, 46] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 45, 54] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 45, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 46, 53] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 46, 63] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 20] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 53] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 20, 45] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 20, 63] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 46, 51] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 46, 53] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [6, 9, 20] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 53] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 12, 53] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 46] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 20, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 20, 39] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 20, 51] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 20, 54] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 29, 34] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 45] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 46] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 39, 46] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 45, 51] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 45, 53] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 45, 54] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 46, 51] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 46, 54] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 12, 53] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 29, 54] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 46, 53] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 46, 63] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 53, 54] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 54, 63] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 29] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [12, 17, 39] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 51] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [12, 17, 53] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [12, 17, 63] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [12, 20, 29] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 20, 33] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 20, 51] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [12, 20, 53] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 29, 33] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 29, 51] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 29, 53] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 33, 45] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 33, 63] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 34, 53] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [12, 39, 53] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 45, 51] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 45, 53] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 46, 51] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 46, 53] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 51, 53] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 51, 54] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [12, 53, 54] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 53, 63] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 46, 51] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 46, 63] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [20, 29, 34] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [20, 29, 45] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [20, 29, 54] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [20, 33, 46] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [20, 33, 54] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 34, 45] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 34, 46] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [20, 39, 45] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [20, 39, 46] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [20, 39, 63] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [20, 45, 46] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [20, 45, 51] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [20, 45, 53] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [20, 46, 51] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [20, 51, 54] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [20, 51, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [29, 46, 51] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 46, 53] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 51, 54] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 53, 54] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 46, 54] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 46, 63] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 45, 54] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 46, 53] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 46, 53] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [45, 46, 51] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [45, 51, 54] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [45, 53, 54] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [45, 54, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [46, 51, 53] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [46, 51, 63] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [46, 53, 54] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [46, 54, 63] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  intro h8 h24 h38 h52 h72 h80 h85 h88 h108 h112 h116
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u71 := (R u88 (R u80 (R u72 Z387 72) 80) 88)
  have u70 := (R u88 (R u80 (R u72 Z393 72) 80) 88)
  have u68 := (R u88 (R u80 (R u72 Z396 72) 80) 88)
  have u104 := (R u88 (R u80 (R u72 Z399 72) 80) 88)
  have u16 := (R u80 Z777 80)
  have u27 := Z1360
  have u91 := Z1361
  have u37 := Z1871
  have u101 := Z1872
  have u44 := (R u108 Z2223 108)
  have u57 := Z2912
  have u121 := Z2913
  have good : Claims4 f s38012 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3325,Z7178,(R u1 Z3 1)⟩,⟨Z989,Z4302,Z989,Z989⟩,⟨Z1752,(R Z5447 u112 112),Z1752,Z1752⟩,⟨Z2613,(R (R Z6697 u52 52) u116 116),Z2613,Z2613⟩⟩,⟨⟨(R u101 (R u65 Z238 65) 101),Z3563,(R Z7354 u104 104),(R u101 (R u65 Z238 65) 101)⟩,⟨(R u88 (R u72 Z1246 72) 88),Z4474,(R u88 (R u72 Z1246 72) 88),(R u88 (R u72 Z1246 72) 88)⟩,⟨(R u37 Z1962 37),(R Z5735 u112 112),(R u37 Z1962 37),(R u37 Z1962 37)⟩,⟨Z2829,(R (R Z6807 u68 68) u85 85),Z2829,Z2829⟩⟩,⟨⟨Z560,Z3757,(R Z7592 u85 85),Z560⟩,⟨(R u91 Z1428 91),Z4618,(R u91 Z1428 91),(R u91 Z1428 91)⟩,⟨(R u108 Z2201 108),(R Z6081 u70 70),(R u108 Z2201 108),(R u108 Z2201 108)⟩,⟨(R u121 Z2976 121),(R Z6914 u70 70),(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩,⟨⟨(R Z747 u16 16),Z4090,Z7789,(R Z747 u16 16)⟩,⟨Z1546,Z5075,Z1546,Z1546⟩,⟨(R Z2381 u112 112),(R (R Z6388 u52 52) u116 116),(R Z2381 u112 112),(R Z2381 u112 112)⟩,⟨Z3203,(R Z7039 u71 71),Z3203,Z3203⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z3378,(R (R (R Z7223 u52 52) u85 85) u116 116),(R u65 Z23 65)⟩,⟨Z1063,(R Z4342 u112 112),Z1063,Z1063⟩,⟨Z1799,(R Z5490 u112 112),Z1799,Z1799⟩,⟨(R u37 Z2714 37),(R (R Z6728 u68 68) u70 70),(R u37 Z2714 37),(R u37 Z2714 37)⟩⟩,⟨⟨(R u65 Z441 65),Z3602,(R (R Z7388 u52 52) u116 116),(R u65 Z441 65)⟩,⟨Z1328,Z4515,Z1328,Z1328⟩,⟨(R (R Z2034 u8 8) u38 38),Z5812,(R (R Z2034 u8 8) u38 38),(R (R Z2034 u8 8) u38 38)⟩,⟨Z2862,(R Z6843 u68 68),Z2862,Z2862⟩⟩,⟨⟨Z622,Z3813,(R (R (R Z7619 u52 52) u85 85) u116 116),Z622⟩,⟨Z1476,(R Z4658 u112 112),Z1476,Z1476⟩,⟨(R u108 Z2269 108),(R Z6130 u71 71),(R u108 Z2269 108),(R u108 Z2269 108)⟩,⟨(R (R Z3073 u44 44) u52 52),(R (R Z6951 u70 70) u104 104),(R (R Z3073 u44 44) u52 52),(R (R Z3073 u44 44) u52 52)⟩⟩,⟨⟨(R u80 (R u72 Z814 72) 80),Z4146,(R (R Z7837 u52 52) u116 116),(R u80 (R u72 Z814 72) 80)⟩,⟨(R u27 Z1571 27),Z5117,(R u27 Z1571 27),(R u27 Z1571 27)⟩,⟨(R Z2430 u112 112),Z6495,(R Z2430 u112 112),(R Z2430 u112 112)⟩,⟨Z3247,(R Z7067 u71 71),Z3247,Z3247⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3437,(R (R (R Z7268 u52 52) u104 104) u116 116),(R u1 Z39 1)⟩,⟨(R Z1121 u24 24),Z4390,(R Z1121 u24 24),(R Z1121 u24 24)⟩,⟨(R (R (R Z1867 u68 68) u104 104) u116 116),Z5598,(R (R (R Z1867 u68 68) u104 104) u116 116),(R (R (R Z1867 u68 68) u104 104) u116 116)⟩,⟨Z2768,(R Z6750 u68 68),Z2768,Z2768⟩⟩,⟨⟨Z481,Z3644,Z7516,Z481⟩,⟨(R u27 Z1372 27),Z4546,(R u27 Z1372 27),(R u27 Z1372 27)⟩,⟨Z2124,(R (R Z5956 u68 68) u70 70),Z2124,Z2124⟩,⟨(R u57 Z2926 57),(R Z6871 u68 68),(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨Z669,Z3841,(R (R Z7723 u52 52) u116 116),Z669⟩,⟨Z1508,Z4694,Z1508,Z1508⟩,⟨Z2299,(R Z6204 u104 104),Z2299,Z2299⟩,⟨(R u121 Z3142 121),(R (R (R Z6988 u52 52) u70 70) u116 116),(R u121 Z3142 121),(R u121 Z3142 121)⟩⟩,⟨⟨Z894,Z4194,Z894,Z894⟩,⟨(R (R Z1627 u16 16) u24 24),Z5155,(R (R Z1627 u16 16) u24 24),(R (R Z1627 u16 16) u24 24)⟩,⟨(R u121 Z2516 121),Z6580,(R u121 Z2516 121),(R u121 Z2516 121)⟩,⟨Z3271,(R Z7128 u71 71),Z3271,Z3271⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3508,Z7309,(R u1 Z100 1)⟩,⟨(R u88 Z1183 88),(R Z4442 u112 112),(R u88 Z1183 88),(R u88 Z1183 88)⟩,⟨(R u101 Z1896 101),Z5648,(R u101 Z1896 101),(R u101 Z1896 101)⟩,⟨Z2797,(R Z6773 u68 68),Z2797,Z2797⟩⟩,⟨⟨(R u27 Z515 27),Z3713,(R (R (R Z7542 u52 52) u104 104) u116 116),(R u27 Z515 27)⟩,⟨Z1394,Z4578,Z1394,Z1394⟩,⟨(R u108 Z2154 108),(R Z6006 u68 68),(R u108 Z2154 108),(R u108 Z2154 108)⟩,⟨(R u121 Z2944 121),(R (R Z6890 u70 70) u71 71),(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R u80 Z701 80),Z3881,(R (R Z7759 u52 52) u116 116),(R u80 Z701 80)⟩,⟨Z1526,Z4726,Z1526,Z1526⟩,⟨Z2342,(R (R Z6278 u52 52) u116 116),Z2342,Z2342⟩,⟨Z3182,(R (R Z7013 u70 70) u104 104),Z3182,Z3182⟩⟩,⟨⟨Z930,Z4258,Z930,Z930⟩,⟨Z1659,Z5221,Z1659,Z1659⟩,⟨(R Z2567 u52 52),Z6654,(R Z2567 u52 52),(R Z2567 u52 52)⟩,⟨Z3294,(R (R (R (R Z7148 u52 52) u71 71) u104 104) u116 116),Z3294,Z3294⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3333,Z7185,(R u1 Z7 1)⟩,⟨(R Z1013 u52 52),Z4310,(R Z1013 u52 52),(R Z1013 u52 52)⟩,⟨Z1759,Z5460,Z1759,Z1759⟩,⟨Z2639,(R (R (R Z6713 u68 68) u70 70) u71 71),Z2639,Z2639⟩⟩,⟨⟨(R Z272 u38 38),Z3570,(R (R Z7366 u52 52) u116 116),(R Z272 u38 38)⟩,⟨(R u57 (R u27 Z1258 27) 57),(R Z4486 u112 112),(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,⟨(R u37 Z1972 37),Z5747,(R u37 Z1972 37),(R u37 Z1972 37)⟩,⟨Z2841,(R (R Z6812 u68 68) u85 85),Z2841,Z2841⟩⟩,⟨⟨(R Z586 u16 16),Z3775,(R (R Z7597 u85 85) u104 104),(R Z586 u16 16)⟩,⟨Z1447,Z4626,Z1447,Z1447⟩,⟨Z2211,(R (R (R Z6086 u52 52) u70 70) u116 116),Z2211,Z2211⟩,⟨(R u121 Z2980 121),(R Z6921 u70 70),(R u121 Z2980 121),(R u121 Z2980 121)⟩⟩,⟨⟨(R u80 Z754 80),Z4102,(R Z7803 u104 104),(R u80 Z754 80)⟩,⟨Z1550,Z5085,Z1550,Z1550⟩,⟨Z2388,(R Z6416 u85 85),Z2388,Z2388⟩,⟨Z3207,(R Z7044 u71 71),Z3207,Z3207⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3385,(R (R Z7244 u52 52) u116 116),(R u65 Z27 65)⟩,⟨Z1068,Z4348,Z1068,Z1068⟩,⟨Z1812,Z5497,Z1812,Z1812⟩,⟨(R u101 Z2732 101),(R (R Z6732 u68 68) u71 71),(R u101 Z2732 101),(R u101 Z2732 101)⟩⟩,⟨⟨Z455,Z3614,(R (R Z7394 u52 52) u116 116),Z455⟩,⟨Z1344,Z4522,Z1344,Z1344⟩,⟨(R u57 Z2070 57),(R Z5821 u112 112),(R u57 Z2070 57),(R u57 Z2070 57)⟩,⟨(R (R Z2882 u24 24) u52 52),(R (R Z6848 u68 68) u104 104),(R (R Z2882 u24 24) u52 52),(R (R Z2882 u24 24) u52 52)⟩⟩,⟨⟨Z639,Z3820,(R (R (R Z7628 u52 52) u85 85) u116 116),Z639⟩,⟨(R Z1495 u85 85),(R Z4666 u112 112),(R Z1495 u85 85),(R Z1495 u85 85)⟩,⟨(R (R u108 Z2274 108) u112 112),(R (R (R Z6153 u52 52) u71 71) u116 116),(R (R u108 Z2274 108) u112 112),(R (R u108 Z2274 108) u112 112)⟩,⟨(R u108 Z3090 108),(R (R Z6960 u70 70) u85 85),(R u108 Z3090 108),(R u108 Z3090 108)⟩⟩,⟨⟨(R (R u80 Z826 80) u112 112),Z4152,Z7842,(R (R u80 Z826 80) u112 112)⟩,⟨(R u91 Z1584 91),Z5126,(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨Z2434,(R (R Z6519 u52 52) u116 116),Z2434,Z2434⟩,⟨Z3258,(R (R (R Z7091 u52 52) u71 71) u116 116),Z3258,Z3258⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3445,(R (R Z7279 u52 52) u116 116),(R u1 Z43 1)⟩,⟨Z1139,Z4406,Z1139,Z1139⟩,⟨(R u37 Z1881 37),Z5605,(R u37 Z1881 37),(R u37 Z1881 37)⟩,⟨(R Z2777 u38 38),(R Z6755 u68 68),(R Z2777 u38 38),(R Z2777 u38 38)⟩⟩,⟨⟨Z491,Z3663,(R Z7523 u104 104),Z491⟩,⟨(R u91 Z1378 91),Z4554,(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨Z2136,(R Z5962 u68 68),Z2136,Z2136⟩,⟨(R u121 Z2931 121),(R Z6875 u68 68),(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨Z677,Z3860,(R (R Z7729 u52 52) u116 116),Z677⟩,⟨Z1512,Z4702,Z1512,Z1512⟩,⟨(R u101 Z2311 101),(R (R Z6219 u52 52) u116 116),(R u101 Z2311 101),(R u101 Z2311 101)⟩,⟨(R u121 Z3150 121),(R Z6995 u70 70),(R u121 Z3150 121),(R u121 Z3150 121)⟩⟩,⟨⟨Z904,Z4216,Z904,Z904⟩,⟨(R (R Z1631 u16 16) u24 24),(R Z5174 u112 112),(R (R Z1631 u16 16) u24 24),(R (R Z1631 u16 16) u24 24)⟩,⟨Z2537,(R (R Z6588 u52 52) u116 116),Z2537,Z2537⟩,⟨Z3275,(R (R (R Z7133 u52 52) u71 71) u116 116),Z3275,Z3275⟩⟩⟩,⟨⟨⟨(R (R Z139 u68 68) u71 71),Z3514,Z7319,(R (R Z139 u68 68) u71 71)⟩,⟨(R u88 Z1232 88),Z4448,(R u88 Z1232 88),(R u88 Z1232 88)⟩,⟨(R u101 Z1901 101),Z5659,(R u101 Z1901 101),(R u101 Z1901 101)⟩,⟨Z2803,(R Z6778 u68 68),Z2803,Z2803⟩⟩,⟨⟨(R u27 Z524 27),Z3721,Z7560,(R u27 Z524 27)⟩,⟨(R u27 Z1398 27),Z4586,(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨(R u108 Z2158 108),(R (R (R Z6016 u52 52) u68 68) u116 116),(R u108 Z2158 108),(R u108 Z2158 108)⟩,⟨(R u57 Z2948 57),(R (R Z6896 u70 70) u71 71),(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R u80 Z709 80),Z3886,(R (R Z7764 u52 52) u116 116),(R u80 Z709 80)⟩,⟨Z1534,Z4906,Z1534,Z1534⟩,⟨(R Z2351 u38 38),Z6292,(R Z2351 u38 38),(R Z2351 u38 38)⟩,⟨Z3188,(R Z7024 u70 70),Z3188,Z3188⟩⟩,⟨⟨Z934,Z4272,Z934,Z934⟩,⟨(R u37 (R u1 Z1678 1) 37),Z5266,(R u37 (R u1 Z1678 1) 37),(R u37 (R u1 Z1678 1) 37)⟩,⟨Z2584,(R (R Z6660 u52 52) u116 116),Z2584,Z2584⟩,⟨Z3303,(R (R (R Z7159 u52 52) u71 71) u116 116),Z3303,Z3303⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3351,(R Z7207 u104 104),(R u1 Z15 1)⟩,⟨(R (R Z1039 u68 68) u116 116),Z4320,(R (R Z1039 u68 68) u116 116),(R (R Z1039 u68 68) u116 116)⟩,⟨Z1763,(R Z5466 u112 112),Z1763,Z1763⟩,⟨(R Z2645 u116 116),(R (R (R Z6718 u68 68) u70 70) u85 85),(R Z2645 u116 116),(R Z2645 u116 116)⟩⟩,⟨⟨(R Z324 u8 8),Z3577,(R Z7372 u104 104),(R Z324 u8 8)⟩,⟨(R u121 (R u91 Z1284 91) 121),Z4500,(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,⟨(R u101 Z1996 101),Z5751,(R u101 Z1996 101),(R u101 Z1996 101)⟩,⟨Z2853,(R (R Z6816 u68 68) u85 85),Z2853,Z2853⟩⟩,⟨⟨(R (R Z591 u16 16) u44 44),Z3784,(R Z7602 u85 85),(R (R Z591 u16 16) u44 44)⟩,⟨Z1456,Z4642,Z1456,Z1456⟩,⟨(R u108 Z2252 108),(R Z6091 u70 70),(R u108 Z2252 108),(R u108 Z2252 108)⟩,⟨(R u57 (R u27 Z3012 27) 57),(R Z6927 u70 70),(R u57 (R u27 Z3012 27) 57),(R u57 (R u27 Z3012 27) 57)⟩⟩,⟨⟨Z766,Z4116,(R (R (R Z7808 u52 52) u104 104) u116 116),Z766⟩,⟨(R u27 Z1554 27),Z5092,(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨Z2398,(R Z6430 u85 85),Z2398,Z2398⟩,⟨Z3211,(R Z7050 u71 71),Z3211,Z3211⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3401,Z7251,(R u65 Z31 65)⟩,⟨Z1102,Z4360,Z1102,Z1102⟩,⟨Z1817,Z5507,Z1817,Z1817⟩,⟨Z2753,(R (R Z6738 u68 68) u71 71),Z2753,Z2753⟩⟩,⟨⟨Z463,Z3620,(R Z7491 u85 85),Z463⟩,⟨Z1353,Z4530,Z1353,Z1353⟩,⟨(R u121 Z2093 121),(R Z5849 u112 112),(R u121 Z2093 121),(R u121 Z2093 121)⟩,⟨(R u88 Z2894 88),(R Z6855 u68 68),(R u88 Z2894 88),(R u88 Z2894 88)⟩⟩,⟨⟨Z644,Z3828,(R (R Z7693 u52 52) u116 116),Z644⟩,⟨Z1500,Z4678,Z1500,Z1500⟩,⟨(R u37 Z2281 37),(R Z6162 u71 71),(R u37 Z2281 37),(R u37 Z2281 37)⟩,⟨Z3105,(R (R Z6965 u70 70) u85 85),Z3105,Z3105⟩⟩,⟨⟨Z852,Z4174,Z7846,Z852⟩,⟨(R u91 Z1592 91),Z5138,(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨Z2449,(R (R Z6553 u52 52) u116 116),Z2449,Z2449⟩,⟨Z3263,(R (R (R Z7099 u71 71) u85 85) u104 104),Z3263,Z3263⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3451,Z7284,(R u65 Z70 65)⟩,⟨Z1161,Z4422,Z1161,Z1161⟩,⟨(R (R u37 Z1888 37) u38 38),Z5615,(R (R u37 Z1888 37) u38 38),(R (R u37 Z1888 37) u38 38)⟩,⟨Z2781,(R (R (R Z6760 u52 52) u68 68) u116 116),Z2781,Z2781⟩⟩,⟨⟨Z504,Z3670,Z7528,Z504⟩,⟨(R u91 Z1382 91),(R Z4562 u112 112),(R u91 Z1382 91),(R u91 Z1382 91)⟩,⟨(R Z2141 u44 44),(R Z5974 u68 68),(R Z2141 u44 44),(R Z2141 u44 44)⟩,⟨(R u121 Z2935 121),(R (R (R Z6880 u52 52) u68 68) u116 116),(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨Z681,Z3864,(R Z7743 u104 104),Z681⟩,⟨Z1516,Z4710,Z1516,Z1516⟩,⟨(R u101 Z2320 101),(R Z6242 u85 85),(R u101 Z2320 101),(R u101 Z2320 101)⟩,⟨Z3168,(R Z7000 u70 70),Z3168,Z3168⟩⟩,⟨⟨Z911,(R Z4228 u112 112),Z911,Z911⟩,⟨(R u80 Z1642 80),Z5187,(R u80 Z1642 80),(R u80 Z1642 80)⟩,⟨Z2551,(R (R (R Z6614 u52 52) u104 104) u116 116),Z2551,Z2551⟩,⟨Z3279,(R (R Z7137 u71 71) u104 104),Z3279,Z3279⟩⟩⟩,⟨⟨⟨(R Z163 u8 8),Z3521,(R (R Z7324 u85 85) u104 104),(R Z163 u8 8)⟩,⟨(R u88 Z1238 88),Z4458,(R u88 Z1238 88),(R u88 Z1238 88)⟩,⟨(R u101 Z1936 101),Z5708,(R u101 Z1936 101),(R u101 Z1936 101)⟩,⟨Z2807,(R Z6797 u68 68),Z2807,Z2807⟩⟩,⟨⟨(R u91 Z544 91),Z3742,(R Z7578 u85 85),(R u91 Z544 91)⟩,⟨(R u27 Z1402 27),(R Z4596 u112 112),(R u27 Z1402 27),(R u27 Z1402 27)⟩,⟨Z2163,(R Z6028 u68 68),Z2163,Z2163⟩,⟨(R u57 Z2952 57),(R (R Z6900 u70 70) u71 71),(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨(R Z722 u70 70),Z4066,(R (R (R Z7772 u52 52) u104 104) u116 116),(R Z722 u70 70)⟩,⟨Z1538,Z4956,Z1538,Z1538⟩,⟨Z2361,Z6364,Z2361,Z2361⟩,⟨Z3195,(R Z7029 u70 70),Z3195,Z3195⟩⟩,⟨⟨(R u27 Z941 27),Z4282,(R u27 Z941 27),(R u27 Z941 27)⟩,⟨(R u101 (R u65 Z1704 65) 101),(R Z5401 u112 112),(R u101 (R u65 Z1704 65) 101),(R u101 (R u65 Z1704 65) 101)⟩,⟨(R Z2588 u116 116),(R (R Z6675 u52 52) u116 116),(R Z2588 u116 116),(R Z2588 u116 116)⟩,⟨(R Z3313 u112 112),(R Z7165 u71 71),(R Z3313 u112 112),(R Z3313 u112 112)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3372,(R Z7216 u85 85),(R u65 Z19 65)⟩,⟨Z1049,Z4327,Z1049,Z1049⟩,⟨Z1787,Z5479,Z1787,Z1787⟩,⟨(R u37 Z2706 37),(R (R (R Z6723 u68 68) u70 70) u104 104),(R u37 Z2706 37),(R u37 Z2706 37)⟩⟩,⟨⟨(R u1 Z417 1),Z3591,Z7383,(R u1 Z417 1)⟩,⟨Z1307,Z4508,Z1307,Z1307⟩,⟨Z2019,Z5783,Z2019,Z2019⟩,⟨Z2857,(R (R (R Z6835 u52 52) u68 68) u116 116),Z2857,Z2857⟩⟩,⟨⟨(R u108 (R u80 Z604 80) 108),Z3791,(R (R (R (R Z7608 u52 52) u85 85) u104 104) u116 116),(R u108 (R u80 Z604 80) 108)⟩,⟨Z1467,(R Z4650 u112 112),Z1467,Z1467⟩,⟨(R u108 Z2259 108),(R Z6108 u71 71),(R u108 Z2259 108),(R u108 Z2259 108)⟩,⟨(R u121 (R u91 Z3038 91) 121),(R Z6931 u70 70),(R u121 (R u91 Z3038 91) 121),(R u121 (R u91 Z3038 91) 121)⟩⟩,⟨⟨(R u80 Z806 80),Z4131,(R (R (R Z7813 u52 52) u104 104) u116 116),(R u80 Z806 80)⟩,⟨(R u27 Z1564 27),Z5100,(R u27 Z1564 27),(R u27 Z1564 27)⟩,⟨Z2420,(R (R (R Z6435 u52 52) u85 85) u116 116),Z2420,Z2420⟩,⟨Z3239,(R (R Z7060 u71 71) u104 104),Z3239,Z3239⟩⟩⟩,⟨⟨⟨Z35,Z3432,(R (R Z7261 u52 52) u116 116),Z35⟩,⟨Z1112,Z4368,Z1112,Z1112⟩,⟨Z1825,(R Z5591 u112 112),Z1825,Z1825⟩,⟨Z2760,(R (R (R (R Z6744 u52 52) u68 68) u71 71) u116 116),Z2760,Z2760⟩⟩,⟨⟨Z475,Z3637,(R Z7498 u85 85),Z475⟩,⟨Z1358,Z4538,Z1358,Z1358⟩,⟨(R u121 Z2109 121),Z5869,(R u121 Z2109 121),(R u121 Z2109 121)⟩,⟨(R u57 Z2918 57),(R (R Z6860 u68 68) u104 104),(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨Z660,Z3835,(R (R (R Z7708 u52 52) u104 104) u116 116),Z660⟩,⟨Z1504,Z4686,Z1504,Z1504⟩,⟨(R u37 Z2290 37),(R Z6182 u85 85),(R u37 Z2290 37),(R u37 Z2290 37)⟩,⟨(R u121 Z3132 121),(R (R Z6970 u70 70) u85 85),(R u121 Z3132 121),(R u121 Z3132 121)⟩⟩,⟨⟨Z884,Z4184,(R (R Z7851 u52 52) u116 116),Z884⟩,⟨Z1603,Z5144,Z1603,Z1603⟩,⟨(R u57 Z2490 57),Z6558,(R u57 Z2490 57),(R u57 Z2490 57)⟩,⟨Z3267,(R Z7119 u71 71),Z3267,Z3267⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3467,(R (R Z7289 u52 52) u116 116),(R u1 Z90 1)⟩,⟨Z1168,Z4430,Z1168,Z1168⟩,⟨(R u101 Z1892 101),(R Z5635 u112 112),(R u101 Z1892 101),(R u101 Z1892 101)⟩,⟨Z2792,(R Z6768 u68 68),Z2792,Z2792⟩⟩,⟨⟨Z509,Z3692,Z7536,Z509⟩,⟨(R u91 Z1387 91),Z4570,(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨(R u108 Z2147 108),(R (R Z5997 u68 68) u104 104),(R u108 Z2147 108),(R u108 Z2147 108)⟩,⟨(R u121 Z2940 121),(R (R Z6884 u70 70) u71 71),(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨Z691,Z3875,Z7754,Z691⟩,⟨Z1520,Z4718,Z1520,Z1520⟩,⟨Z2332,(R Z6264 u104 104),Z2332,Z2332⟩,⟨Z3175,(R Z7008 u70 70),Z3175,Z3175⟩⟩,⟨⟨Z922,Z4246,Z922,Z922⟩,⟨(R u80 Z1648 80),Z5191,(R u80 Z1648 80),(R u80 Z1648 80)⟩,⟨Z2561,(R Z6618 u104 104),Z2561,Z2561⟩,⟨Z3283,(R Z7142 u71 71),Z3283,Z3283⟩⟩⟩,⟨⟨⟨(R u37 (R u1 Z201 1) 37),Z3538,Z7347,(R u37 (R u1 Z201 1) 37)⟩,⟨(R u88 Z1242 88),Z4466,(R u88 Z1242 88),(R u88 Z1242 88)⟩,⟨Z1958,Z5723,Z1958,Z1958⟩,⟨Z2815,(R (R (R Z6802 u52 52) u68 68) u116 116),Z2815,Z2815⟩⟩,⟨⟨(R u91 Z554 91),Z3749,(R Z7585 u85 85),(R u91 Z554 91)⟩,⟨(R u91 Z1422 91),Z4610,(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨(R Z2194 u44 44),(R Z6062 u70 70),(R Z2194 u44 44),(R Z2194 u44 44)⟩,⟨(R u57 Z2956 57),(R Z6907 u70 70),(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨Z739,Z4080,Z7784,Z739⟩,⟨Z1542,Z5003,Z1542,Z1542⟩,⟨(R Z2377 u112 112),Z6382,(R Z2377 u112 112),(R Z2377 u112 112)⟩,⟨Z3199,(R (R (R Z7033 u52 52) u70 70) u116 116),Z3199,Z3199⟩⟩,⟨⟨(R u91 Z977 91),Z4290,(R u91 Z977 91),(R u91 Z977 91)⟩,⟨Z1728,Z5433,Z1728,Z1728⟩,⟨Z2592,(R (R Z6693 u52 52) u116 116),Z2592,Z2592⟩,⟨Z3317,(R (R (R Z7169 u52 52) u71 71) u116 116),Z3317,Z3317⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3326,(R Z7180 u104 104),(R u1 Z4 1)⟩,⟨Z992,Z4304,Z992,Z992⟩,⟨Z1754,Z5452,Z1754,Z1754⟩,⟨(R Z2616 u52 52),(R (R Z6698 u52 52) u116 116),(R Z2616 u52 52),(R Z2616 u52 52)⟩⟩,⟨⟨(R (R Z269 u8 8) u38 38),Z3564,Z7356,(R (R Z269 u8 8) u38 38)⟩,⟨(R u88 (R u72 Z1247 72) 88),Z4476,(R u88 (R u72 Z1247 72) 88),(R u88 (R u72 Z1247 72) 88)⟩,⟨(R u37 Z1969 37),(R Z5736 u112 112),(R u37 Z1969 37),(R u37 Z1969 37)⟩,⟨Z2830,(R (R Z6808 u68 68) u85 85),Z2830,Z2830⟩⟩,⟨⟨Z565,Z3758,(R (R (R Z7593 u52 52) u85 85) u116 116),Z565⟩,⟨(R u91 Z1429 91),Z4620,(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨(R u108 Z2203 108),(R Z6083 u70 70),(R u108 Z2203 108),(R u108 Z2203 108)⟩,⟨(R u121 Z2977 121),(R Z6915 u70 70),(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨(R Z749 u16 16),(R Z4094 u112 112),(R (R Z7791 u52 52) u116 116),(R Z749 u16 16)⟩,⟨Z1547,Z5076,Z1547,Z1547⟩,⟨Z2382,(R Z6406 u85 85),Z2382,Z2382⟩,⟨Z3204,(R (R Z7040 u71 71) u85 85),Z3204,Z3204⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),Z3380,Z7238,(R u65 Z24 65)⟩,⟨Z1065,(R Z4343 u112 112),Z1065,Z1065⟩,⟨Z1801,(R Z5491 u112 112),Z1801,Z1801⟩,⟨(R u37 Z2716 37),(R (R Z6729 u68 68) u70 70),(R u37 Z2716 37),(R u37 Z2716 37)⟩⟩,⟨⟨(R u65 Z443 65),Z3603,Z7389,(R u65 Z443 65)⟩,⟨Z1329,Z4516,Z1329,Z1329⟩,⟨(R (R Z2035 u8 8) u38 38),Z5813,(R (R Z2035 u8 8) u38 38),(R (R Z2035 u8 8) u38 38)⟩,⟨Z2867,(R (R (R Z6844 u52 52) u68 68) u116 116),Z2867,Z2867⟩⟩,⟨⟨Z628,Z3814,(R Z7620 u85 85),Z628⟩,⟨Z1483,(R Z4660 u112 112),Z1483,Z1483⟩,⟨(R (R u108 Z2270 108) u112 112),(R (R Z6138 u71 71) u104 104),(R (R u108 Z2270 108) u112 112),(R (R u108 Z2270 108) u112 112)⟩,⟨(R Z3074 u52 52),(R Z6954 u70 70),(R Z3074 u52 52),(R Z3074 u52 52)⟩⟩,⟨⟨(R u80 Z815 80),Z4147,(R (R Z7838 u52 52) u116 116),(R u80 Z815 80)⟩,⟨(R u27 Z1572 27),(R Z5120 u112 112),(R u27 Z1572 27),(R u27 Z1572 27)⟩,⟨(R Z2431 u112 112),Z6516,(R Z2431 u112 112),(R Z2431 u112 112)⟩,⟨Z3251,(R (R Z7082 u71 71) u85 85),Z3251,Z3251⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3439,(R Z7269 u104 104),(R u1 Z40 1)⟩,⟨(R u88 Z1132 88),(R Z4394 u112 112),(R u88 Z1132 88),(R u88 Z1132 88)⟩,⟨(R u37 Z1878 37),Z5599,(R u37 Z1878 37),(R u37 Z1878 37)⟩,⟨Z2771,(R (R Z6751 u68 68) u85 85),Z2771,Z2771⟩⟩,⟨⟨Z482,Z3645,(R (R Z7518 u52 52) u116 116),Z482⟩,⟨(R u27 Z1374 27),Z4548,(R u27 Z1374 27),(R u27 Z1374 27)⟩,⟨Z2126,(R (R Z5958 u68 68) u71 71),Z2126,Z2126⟩,⟨(R u57 Z2927 57),(R Z6872 u68 68),(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨Z670,Z3854,Z7724,Z670⟩,⟨Z1509,Z4696,Z1509,Z1509⟩,⟨(R u101 Z2304 101),Z6210,(R u101 Z2304 101),(R u101 Z2304 101)⟩,⟨(R u121 Z3143 121),(R Z6989 u70 70),(R u121 Z3143 121),(R u121 Z3143 121)⟩⟩,⟨⟨Z896,Z4202,Z896,Z896⟩,⟨(R Z1628 u24 24),(R Z5158 u112 112),(R Z1628 u24 24),(R Z1628 u24 24)⟩,⟨(R u121 Z2519 121),(R (R Z6585 u52 52) u116 116),(R u121 Z2519 121),(R u121 Z2519 121)⟩,⟨Z3272,(R (R Z7129 u71 71) u104 104),Z3272,Z3272⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3509,(R Z7312 u104 104),(R u1 Z101 1)⟩,⟨(R (R Z1200 u71 71) u85 85),(R Z4443 u112 112),(R (R Z1200 u71 71) u85 85),(R (R Z1200 u71 71) u85 85)⟩,⟨(R u101 Z1897 101),Z5649,(R u101 Z1897 101),(R u101 Z1897 101)⟩,⟨Z2800,(R Z6774 u68 68),Z2800,Z2800⟩⟩,⟨⟨(R u27 Z518 27),Z3716,(R Z7543 u104 104),(R u27 Z518 27)⟩,⟨(R u27 Z1395 27),Z4580,(R u27 Z1395 27),(R u27 Z1395 27)⟩,⟨(R u108 Z2155 108),(R (R (R Z6013 u52 52) u68 68) u116 116),(R u108 Z2155 108),(R u108 Z2155 108)⟩,⟨(R u121 Z2945 121),(R (R Z6892 u70 70) u71 71),(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨Z703,Z3882,Z7761,Z703⟩,⟨Z1527,Z4728,Z1527,Z1527⟩,⟨Z2345,(R (R Z6279 u52 52) u116 116),Z2345,Z2345⟩,⟨Z3184,(R (R Z7015 u70 70) u104 104),Z3184,Z3184⟩⟩,⟨⟨Z931,Z4262,Z931,Z931⟩,⟨(R u37 (R u1 Z1666 1) 37),Z5237,(R u37 (R u1 Z1666 1) 37),(R u37 (R u1 Z1666 1) 37)⟩,⟨Z2573,(R (R Z6657 u52 52) u116 116),Z2573,Z2573⟩,⟨Z3295,(R (R Z7149 u71 71) u104 104),Z3295,Z3295⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3337,Z7187,(R u1 Z9 1)⟩,⟨(R (R Z1014 u24 24) u52 52),Z4312,(R (R Z1014 u24 24) u52 52),(R (R Z1014 u24 24) u52 52)⟩,⟨Z1760,Z5461,Z1760,Z1760⟩,⟨(R Z2641 u116 116),(R (R Z6714 u68 68) u70 70),(R Z2641 u116 116),(R Z2641 u116 116)⟩⟩,⟨⟨(R Z321 u8 8),Z3572,Z7367,(R Z321 u8 8)⟩,⟨(R u57 (R u27 Z1267 27) 57),(R Z4488 u112 112),(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,⟨(R u37 Z1973 37),Z5748,(R u37 Z1973 37),(R u37 Z1973 37)⟩,⟨Z2847,(R (R Z6813 u68 68) u85 85),Z2847,Z2847⟩⟩,⟨⟨(R (R Z588 u16 16) u44 44),Z3776,(R Z7599 u85 85),(R (R Z588 u16 16) u44 44)⟩,⟨Z1449,Z4630,Z1449,Z1449⟩,⟨Z2214,(R (R (R Z6087 u52 52) u70 70) u116 116),Z2214,Z2214⟩,⟨(R u121 Z2981 121),(R Z6922 u70 70),(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨(R u80 Z757 80),Z4106,(R (R (R Z7804 u52 52) u104 104) u116 116),(R u80 Z757 80)⟩,⟨Z1551,Z5089,Z1551,Z1551⟩,⟨Z2389,(R (R Z6418 u85 85) u104 104),Z2389,Z2389⟩,⟨Z3208,(R (R Z7045 u71 71) u104 104),Z3208,Z3208⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3386,Z7246,(R u65 Z28 65)⟩,⟨Z1095,Z4354,Z1095,Z1095⟩,⟨Z1813,Z5503,Z1813,Z1813⟩,⟨(R u101 Z2734 101),(R (R Z6734 u68 68) u71 71),(R u101 Z2734 101),(R u101 Z2734 101)⟩⟩,⟨⟨Z459,Z3615,Z7395,Z459⟩,⟨Z1347,(R Z4526 u112 112),Z1347,Z1347⟩,⟨(R u57 Z2074 57),Z5829,(R u57 Z2074 57),(R u57 Z2074 57)⟩,⟨(R (R Z2884 u24 24) u52 52),(R (R (R Z6852 u52 52) u68 68) u116 116),(R (R Z2884 u24 24) u52 52),(R (R Z2884 u24 24) u52 52)⟩⟩,⟨⟨Z640,Z3823,(R (R (R Z7629 u52 52) u85 85) u116 116),Z640⟩,⟨Z1496,(R Z4668 u112 112),Z1496,Z1496⟩,⟨(R (R u108 Z2275 108) u112 112),(R (R (R Z6154 u52 52) u71 71) u116 116),(R (R u108 Z2275 108) u112 112),(R (R u108 Z2275 108) u112 112)⟩,⟨(R u108 Z3094 108),(R (R Z6961 u70 70) u85 85),(R u108 Z3094 108),(R u108 Z3094 108)⟩⟩,⟨⟨Z830,(R Z4162 u112 112),(R (R Z7843 u52 52) u116 116),Z830⟩,⟨(R u91 Z1586 91),Z5127,(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨Z2437,(R (R Z6520 u52 52) u116 116),Z2437,Z2437⟩,⟨Z3259,(R (R Z7096 u71 71) u85 85),Z3259,Z3259⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3446,Z7280,(R u1 Z44 1)⟩,⟨(R (R Z1146 u70 70) u85 85),Z4408,(R (R Z1146 u70 70) u85 85),(R (R Z1146 u70 70) u85 85)⟩,⟨(R u37 Z1882 37),Z5606,(R u37 Z1882 37),(R u37 Z1882 37)⟩,⟨(R Z2778 u38 38),(R (R Z6756 u68 68) u104 104),(R Z2778 u38 38),(R Z2778 u38 38)⟩⟩,⟨⟨Z497,Z3665,Z7525,Z497⟩,⟨(R u91 Z1379 91),Z4556,(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨Z2137,(R Z5964 u68 68),Z2137,Z2137⟩,⟨(R u121 Z2932 121),(R Z6877 u68 68),(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨Z678,Z3861,Z7730,Z678⟩,⟨Z1513,Z4704,Z1513,Z1513⟩,⟨(R u101 Z2313 101),(R (R Z6220 u52 52) u116 116),(R u101 Z2313 101),(R u101 Z2313 101)⟩,⟨Z3155,(R Z6996 u70 70),Z3155,Z3155⟩⟩,⟨⟨Z906,Z4218,Z906,Z906⟩,⟨(R (R Z1632 u16 16) u24 24),(R Z5175 u112 112),(R (R Z1632 u16 16) u24 24),(R (R Z1632 u16 16) u24 24)⟩,⟨Z2541,Z6592,Z2541,Z2541⟩,⟨Z3276,(R Z7134 u71 71),Z3276,Z3276⟩⟩⟩,⟨⟨⟨Z149,Z3515,(R Z7321 u85 85),Z149⟩,⟨(R u88 (R u72 Z1233 72) 88),Z4450,(R u88 (R u72 Z1233 72) 88),(R u88 (R u72 Z1233 72) 88)⟩,⟨(R u101 Z1902 101),Z5661,(R u101 Z1902 101),(R u101 Z1902 101)⟩,⟨Z2804,(R (R Z6793 u68 68) u85 85),Z2804,Z2804⟩⟩,⟨⟨(R u27 Z528 27),Z3722,(R (R Z7561 u52 52) u116 116),(R u27 Z528 27)⟩,⟨(R u27 Z1399 27),Z4588,(R u27 Z1399 27),(R u27 Z1399 27)⟩,⟨(R u108 Z2159 108),(R Z6020 u68 68),(R u108 Z2159 108),(R u108 Z2159 108)⟩,⟨(R u57 Z2949 57),(R (R (R (R Z6897 u52 52) u70 70) u71 71) u116 116),(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩,⟨⟨(R u80 Z710 80),(R Z3946 u112 112),(R (R Z7765 u52 52) u116 116),(R u80 Z710 80)⟩,⟨Z1535,Z4908,Z1535,Z1535⟩,⟨(R Z2353 u38 38),(R Z6350 u85 85),(R Z2353 u38 38),(R Z2353 u38 38)⟩,⟨Z3192,(R Z7026 u70 70),Z3192,Z3192⟩⟩,⟨⟨Z935,Z4274,Z935,Z935⟩,⟨(R u101 (R u65 Z1692 65) 101),(R Z5294 u112 112),(R u101 (R u65 Z1692 65) 101),(R u101 (R u65 Z1692 65) 101)⟩,⟨Z2585,Z6672,Z2585,Z2585⟩,⟨Z3308,(R Z7160 u71 71),Z3308,Z3308⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3352,Z7209,(R u1 Z16 1)⟩,⟨Z1043,Z4322,Z1043,Z1043⟩,⟨Z1765,Z5469,Z1765,Z1765⟩,⟨Z2646,(R (R Z6720 u68 68) u70 70),Z2646,Z2646⟩⟩,⟨⟨Z406,Z3578,(R (R (R Z7373 u52 52) u104 104) u116 116),Z406⟩,⟨(R u121 (R u91 Z1293 91) 121),Z4502,(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,⟨(R u101 Z1998 101),Z5752,(R u101 Z1998 101),(R u101 Z1998 101)⟩,⟨Z2854,(R (R Z6817 u68 68) u85 85),Z2854,Z2854⟩⟩,⟨⟨(R u80 Z592 80),Z3786,(R Z7603 u85 85),(R u80 Z592 80)⟩,⟨Z1457,Z4644,Z1457,Z1457⟩,⟨(R u108 Z2253 108),(R Z6092 u70 70),(R u108 Z2253 108),(R u108 Z2253 108)⟩,⟨(R u57 (R u27 Z3014 27) 57),(R (R (R Z6928 u52 52) u70 70) u116 116),(R u57 (R u27 Z3014 27) 57),(R u57 (R u27 Z3014 27) 57)⟩⟩,⟨⟨(R Z776 u71 71),Z4118,(R Z7809 u104 104),(R Z776 u71 71)⟩,⟨(R u27 Z1558 27),Z5093,(R u27 Z1558 27),(R u27 Z1558 27)⟩,⟨Z2401,(R Z6432 u85 85),Z2401,Z2401⟩,⟨Z3219,(R Z7054 u71 71),Z3219,Z3219⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3403,(R (R Z7253 u52 52) u116 116),(R u65 Z32 65)⟩,⟨Z1103,Z4362,Z1103,Z1103⟩,⟨Z1818,(R Z5568 u112 112),Z1818,Z1818⟩,⟨Z2754,(R (R Z6739 u68 68) u71 71),Z2754,Z2754⟩⟩,⟨⟨Z466,Z3632,(R Z7492 u85 85),Z466⟩,⟨Z1355,Z4532,Z1355,Z1355⟩,⟨(R u121 Z2096 121),(R Z5850 u112 112),(R u121 Z2096 121),(R u121 Z2096 121)⟩,⟨(R u88 Z2900 88),(R (R Z6857 u68 68) u104 104),(R u88 Z2900 88),(R u88 Z2900 88)⟩⟩,⟨⟨Z647,Z3829,Z7694,Z647⟩,⟨Z1501,Z4680,Z1501,Z1501⟩,⟨(R u37 Z2284 37),(R Z6166 u71 71),(R u37 Z2284 37),(R u37 Z2284 37)⟩,⟨(R u57 Z3106 57),(R (R Z6966 u70 70) u85 85),(R u57 Z3106 57),(R u57 Z3106 57)⟩⟩,⟨⟨(R u65 Z859 65),Z4176,Z7848,(R u65 Z859 65)⟩,⟨(R u91 Z1596 91),Z5139,(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨(R (R Z2458 u16 16) u44 44),(R (R Z6554 u52 52) u116 116),(R (R Z2458 u16 16) u44 44),(R (R Z2458 u16 16) u44 44)⟩,⟨Z3264,(R (R (R (R Z7103 u52 52) u71 71) u85 85) u116 116),Z3264,Z3264⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3460,Z7286,(R u65 Z71 65)⟩,⟨Z1162,Z4424,Z1162,Z1162⟩,⟨(R u101 Z1889 101),Z5616,(R u101 Z1889 101),(R u101 Z1889 101)⟩,⟨Z2784,(R Z6761 u68 68),Z2784,Z2784⟩⟩,⟨⟨Z506,Z3689,Z7533,Z506⟩,⟨(R u91 Z1383 91),(R Z4564 u112 112),(R u91 Z1383 91),(R u91 Z1383 91)⟩,⟨(R Z2143 u44 44),(R (R Z5977 u68 68) u85 85),(R Z2143 u44 44),(R Z2143 u44 44)⟩,⟨(R u121 Z2937 121),(R Z6881 u68 68),(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨Z688,Z3866,(R (R (R Z7744 u52 52) u104 104) u116 116),Z688⟩,⟨Z1517,Z4712,Z1517,Z1517⟩,⟨(R u101 Z2322 101),Z6250,(R u101 Z2322 101),(R u101 Z2322 101)⟩,⟨Z3172,(R Z7003 u70 70),Z3172,Z3172⟩⟩,⟨⟨Z913,Z4230,Z913,Z913⟩,⟨(R u88 Z1643 88),Z5188,(R u88 Z1643 88),(R u88 Z1643 88)⟩,⟨Z2558,(R (R (R Z6615 u52 52) u104 104) u116 116),Z2558,Z2558⟩,⟨Z3280,(R Z7139 u71 71),Z3280,Z3280⟩⟩⟩,⟨⟨⟨(R Z164 u8 8),Z3524,(R (R (R Z7328 u52 52) u85 85) u116 116),(R Z164 u8 8)⟩,⟨(R u88 (R u72 Z1239 72) 88),Z4460,(R u88 (R u72 Z1239 72) 88),(R u88 (R u72 Z1239 72) 88)⟩,⟨(R u101 Z1937 101),(R Z5710 u112 112),(R u101 Z1937 101),(R u101 Z1937 101)⟩,⟨Z2810,(R (R Z6798 u68 68) u104 104),Z2810,Z2810⟩⟩,⟨⟨(R u91 Z546 91),Z3743,(R Z7579 u85 85),(R u91 Z546 91)⟩,⟨(R u27 Z1403 27),Z4598,(R u27 Z1403 27),(R u27 Z1403 27)⟩,⟨Z2168,(R Z6046 u70 70),Z2168,Z2168⟩,⟨(R u57 Z2953 57),(R Z6901 u70 70),(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨Z724,Z4070,(R Z7773 u104 104),Z724⟩,⟨Z1539,Z4980,Z1539,Z1539⟩,⟨Z2374,(R Z6370 u104 104),Z2374,Z2374⟩,⟨Z3196,(R Z7030 u70 70),Z3196,Z3196⟩⟩,⟨⟨(R u27 Z945 27),(R Z4286 u112 112),(R u27 Z945 27),(R u27 Z945 27)⟩,⟨Z1712,(R Z5402 u112 112),Z1712,Z1712⟩,⟨(R Z2589 u116 116),(R (R Z6689 u52 52) u116 116),(R Z2589 u116 116),(R Z2589 u116 116)⟩,⟨(R Z3314 u112 112),(R Z7166 u71 71),(R Z3314 u112 112),(R Z3314 u112 112)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3373,(R Z7217 u85 85),(R u65 Z20 65)⟩,⟨Z1051,Z4328,Z1051,Z1051⟩,⟨Z1788,(R Z5481 u112 112),Z1788,Z1788⟩,⟨(R u37 Z2708 37),(R (R Z6725 u68 68) u70 70),(R u37 Z2708 37),(R u37 Z2708 37)⟩⟩,⟨⟨Z429,Z3596,(R (R Z7384 u52 52) u116 116),Z429⟩,⟨Z1319,Z4510,Z1319,Z1319⟩,⟨Z2028,Z5784,Z2028,Z2028⟩,⟨Z2858,(R Z6836 u68 68),Z2858,Z2858⟩⟩,⟨⟨(R u108 (R u80 Z610 80) 108),Z3792,(R (R Z7609 u85 85) u104 104),(R u108 (R u80 Z610 80) 108)⟩,⟨Z1469,(R Z4652 u112 112),Z1469,Z1469⟩,⟨(R u108 Z2263 108),(R Z6114 u71 71),(R u108 Z2263 108),(R u108 Z2263 108)⟩,⟨(R u121 (R u91 Z3040 91) 121),(R Z6948 u70 70),(R u121 (R u91 Z3040 91) 121),(R u121 (R u91 Z3040 91) 121)⟩⟩,⟨⟨(R u80 (R u72 Z808 72) 80),Z4132,(R (R (R Z7814 u52 52) u104 104) u116 116),(R u80 (R u72 Z808 72) 80)⟩,⟨(R u27 Z1565 27),Z5102,(R u27 Z1565 27),(R u27 Z1565 27)⟩,⟨Z2424,(R (R (R Z6436 u52 52) u85 85) u116 116),Z2424,Z2424⟩,⟨Z3240,(R Z7062 u71 71),Z3240,Z3240⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3433,Z7263,(R u1 Z36 1)⟩,⟨Z1113,Z4370,Z1113,Z1113⟩,⟨Z1831,Z5592,Z1831,Z1831⟩,⟨Z2762,(R (R Z6745 u68 68) u71 71),Z2762,Z2762⟩⟩,⟨⟨Z478,Z3639,(R Z7499 u85 85),Z478⟩,⟨(R u27 Z1363 27),Z4540,(R u27 Z1363 27),(R u27 Z1363 27)⟩,⟨Z2112,Z5870,Z2112,Z2112⟩,⟨(R u57 Z2921 57),(R (R Z6862 u68 68) u104 104),(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨Z665,Z3837,(R Z7709 u104 104),Z665⟩,⟨Z1505,Z4688,Z1505,Z1505⟩,⟨(R u37 Z2291 37),Z6198,(R u37 Z2291 37),(R u37 Z2291 37)⟩,⟨(R u121 Z3136 121),(R Z6982 u70 70),(R u121 Z3136 121),(R u121 Z3136 121)⟩⟩,⟨⟨Z885,Z4186,Z885,Z885⟩,⟨Z1606,Z5145,Z1606,Z1606⟩,⟨(R u57 Z2493 57),Z6564,(R u57 Z2493 57),(R u57 Z2493 57)⟩,⟨Z3268,(R Z7122 u71 71),Z3268,Z3268⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3477,Z7290,(R u1 Z91 1)⟩,⟨(R Z1170 u24 24),Z4432,(R Z1170 u24 24),(R Z1170 u24 24)⟩,⟨(R u101 Z1893 101),(R Z5636 u112 112),(R u101 Z1893 101),(R u101 Z1893 101)⟩,⟨Z2793,(R Z6769 u68 68),Z2793,Z2793⟩⟩,⟨⟨Z510,Z3694,Z7537,Z510⟩,⟨(R u91 Z1388 91),Z4572,(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨Z2148,(R (R Z5998 u68 68) u104 104),Z2148,Z2148⟩,⟨(R u121 Z2941 121),(R (R Z6885 u70 70) u71 71),(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨(R Z694 u16 16),Z3876,(R (R Z7755 u52 52) u116 116),(R Z694 u16 16)⟩,⟨Z1521,Z4720,Z1521,Z1521⟩,⟨Z2333,Z6270,Z2333,Z2333⟩,⟨Z3178,(R (R Z7010 u70 70) u104 104),Z3178,Z3178⟩⟩,⟨⟨Z924,Z4252,Z924,Z924⟩,⟨(R u88 (R u80 Z1649 80) 88),Z5192,(R u88 (R u80 Z1649 80) 88),(R u88 (R u80 Z1649 80) 88)⟩,⟨(R Z2562 u52 52),(R Z6619 u104 104),(R Z2562 u52 52),(R Z2562 u52 52)⟩,⟨Z3284,(R Z7143 u71 71),Z3284,Z3284⟩⟩⟩,⟨⟨⟨(R u37 (R u1 Z207 1) 37),Z3539,(R (R Z7349 u52 52) u116 116),(R u37 (R u1 Z207 1) 37)⟩,⟨(R u88 (R u72 Z1243 72) 88),Z4468,(R u88 (R u72 Z1243 72) 88),(R u88 (R u72 Z1243 72) 88)⟩,⟨(R u37 Z1959 37),Z5724,(R u37 Z1959 37),(R u37 Z1959 37)⟩,⟨Z2819,(R Z6803 u68 68),Z2819,Z2819⟩⟩,⟨⟨(R u91 Z555 91),Z3750,(R Z7586 u85 85),(R u91 Z555 91)⟩,⟨(R u91 Z1423 91),Z4612,(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨(R Z2195 u44 44),(R Z6064 u70 70),(R Z2195 u44 44),(R Z2195 u44 44)⟩,⟨(R u121 Z2973 121),(R (R Z6909 u70 70) u104 104),(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩,⟨⟨Z742,Z4082,Z7785,Z742⟩,⟨Z1543,Z5010,Z1543,Z1543⟩,⟨(R Z2378 u112 112),(R (R Z6385 u52 52) u116 116),(R Z2378 u112 112),(R Z2378 u112 112)⟩,⟨Z3200,(R Z7034 u70 70),Z3200,Z3200⟩⟩,⟨⟨(R u91 Z980 91),Z4294,(R u91 Z980 91),(R u91 Z980 91)⟩,⟨(R Z1734 u38 38),(R Z5436 u112 112),(R Z1734 u38 38),(R Z1734 u38 38)⟩,⟨(R Z2593 u116 116),(R (R Z6694 u52 52) u116 116),(R Z2593 u116 116),(R Z2593 u116 116)⟩,⟨Z3319,(R Z7172 u71 71),Z3319,Z3319⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3327,Z7182,(R u1 Z5 1)⟩,⟨Z1003,Z4306,Z1003,Z1003⟩,⟨Z1755,Z5454,Z1755,Z1755⟩,⟨(R Z2618 u52 52),(R (R Z6699 u52 52) u116 116),(R Z2618 u52 52),(R Z2618 u52 52)⟩⟩,⟨⟨(R (R Z270 u8 8) u38 38),Z3568,(R (R Z7358 u52 52) u116 116),(R (R Z270 u8 8) u38 38)⟩,⟨(R u88 Z1249 88),Z4478,(R u88 Z1249 88),(R u88 Z1249 88)⟩,⟨(R u37 Z1970 37),(R Z5737 u112 112),(R u37 Z1970 37),(R u37 Z1970 37)⟩,⟨Z2837,(R (R Z6809 u68 68) u85 85),Z2837,Z2837⟩⟩,⟨⟨Z567,Z3762,(R Z7594 u85 85),Z567⟩,⟨(R u91 Z1430 91),(R Z4622 u112 112),(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨(R u108 Z2205 108),(R Z6084 u70 70),(R u108 Z2205 108),(R u108 Z2205 108)⟩,⟨(R u121 Z2978 121),(R Z6916 u70 70),(R u121 Z2978 121),(R u121 Z2978 121)⟩⟩,⟨⟨(R u80 Z751 80),(R Z4096 u112 112),(R (R Z7792 u52 52) u116 116),(R u80 Z751 80)⟩,⟨Z1548,Z5077,Z1548,Z1548⟩,⟨Z2383,(R Z6408 u85 85),Z2383,Z2383⟩,⟨Z3205,(R Z7042 u71 71),Z3205,Z3205⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3382,Z7239,(R u65 Z25 65)⟩,⟨Z1066,(R Z4344 u112 112),Z1066,Z1066⟩,⟨Z1808,(R Z5492 u112 112),Z1808,Z1808⟩,⟨(R u37 Z2720 37),(R (R Z6730 u68 68) u70 70),(R u37 Z2720 37),(R u37 Z2720 37)⟩⟩,⟨⟨(R u65 Z447 65),Z3608,(R (R Z7392 u52 52) u116 116),(R u65 Z447 65)⟩,⟨Z1330,Z4518,Z1330,Z1330⟩,⟨(R (R Z2037 u8 8) u38 38),Z5816,(R (R Z2037 u8 8) u38 38),(R (R Z2037 u8 8) u38 38)⟩,⟨Z2873,(R Z6845 u68 68),Z2873,Z2873⟩⟩,⟨⟨Z634,Z3816,(R (R (R Z7623 u52 52) u85 85) u116 116),Z634⟩,⟨Z1489,(R Z4662 u112 112),Z1489,Z1489⟩,⟨(R (R u108 Z2271 108) u112 112),(R Z6146 u71 71),(R (R u108 Z2271 108) u112 112),(R (R u108 Z2271 108) u112 112)⟩,⟨(R (R Z3076 u44 44) u52 52),(R (R (R Z6955 u52 52) u70 70) u116 116),(R (R Z3076 u44 44) u52 52),(R (R Z3076 u44 44) u52 52)⟩⟩,⟨⟨(R u80 (R u72 Z817 72) 80),Z4148,(R (R Z7839 u52 52) u116 116),(R u80 (R u72 Z817 72) 80)⟩,⟨Z1577,Z5124,Z1577,Z1577⟩,⟨(R Z2432 u112 112),(R (R Z6517 u52 52) u116 116),(R Z2432 u112 112),(R Z2432 u112 112)⟩,⟨Z3252,(R Z7084 u71 71),Z3252,Z3252⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3441,(R Z7271 u104 104),(R u1 Z41 1)⟩,⟨(R u88 Z1134 88),(R Z4396 u112 112),(R u88 Z1134 88),(R u88 Z1134 88)⟩,⟨(R u37 Z1879 37),(R Z5601 u112 112),(R u37 Z1879 37),(R u37 Z1879 37)⟩,⟨(R Z2774 u38 38),(R Z6753 u68 68),(R Z2774 u38 38),(R Z2774 u38 38)⟩⟩,⟨⟨Z484,Z3654,Z7519,Z484⟩,⟨(R u27 Z1376 27),Z4550,(R u27 Z1376 27),(R u27 Z1376 27)⟩,⟨Z2134,(R (R Z5960 u68 68) u71 71),Z2134,Z2134⟩,⟨(R u57 Z2928 57),(R Z6873 u68 68),(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨Z671,Z3858,(R (R Z7727 u52 52) u116 116),Z671⟩,⟨Z1510,Z4698,Z1510,Z1510⟩,⟨(R u101 Z2307 101),Z6214,(R u101 Z2307 101),(R u101 Z2307 101)⟩,⟨(R u121 Z3144 121),(R Z6990 u70 70),(R u121 Z3144 121),(R u121 Z3144 121)⟩⟩,⟨⟨Z898,Z4210,Z898,Z898⟩,⟨(R Z1629 u16 16),Z5161,(R Z1629 u16 16),(R Z1629 u16 16)⟩,⟨(R u121 Z2525 121),(R (R Z6586 u52 52) u116 116),(R u121 Z2525 121),(R u121 Z2525 121)⟩,⟨Z3273,(R Z7131 u71 71),Z3273,Z3273⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3510,(R (R Z7316 u52 52) u116 116),(R u65 Z129 65)⟩,⟨(R u88 Z1229 88),(R Z4444 u112 112),(R u88 Z1229 88),(R u88 Z1229 88)⟩,⟨(R u101 Z1898 101),Z5651,(R u101 Z1898 101),(R u101 Z1898 101)⟩,⟨Z2801,(R (R (R Z6775 u52 52) u68 68) u116 116),Z2801,Z2801⟩⟩,⟨⟨(R u27 Z520 27),Z3718,(R (R Z7553 u52 52) u116 116),(R u27 Z520 27)⟩,⟨(R u27 Z1396 27),Z4582,(R u27 Z1396 27),(R u27 Z1396 27)⟩,⟨(R u108 Z2156 108),(R (R (R Z6014 u52 52) u68 68) u116 116),(R u108 Z2156 108),(R u108 Z2156 108)⟩,⟨Z2946,(R (R (R Z6893 u70 70) u71 71) u104 104),Z2946,Z2946⟩⟩,⟨⟨Z704,Z3883,Z7762,Z704⟩,⟨Z1530,Z4730,Z1530,Z1530⟩,⟨Z2348,Z6284,Z2348,Z2348⟩,⟨Z3186,(R Z7022 u70 70),Z3186,Z3186⟩⟩,⟨⟨Z932,Z4266,Z932,Z932⟩,⟨(R u37 (R u1 Z1672 1) 37),Z5243,(R u37 (R u1 Z1672 1) 37),(R u37 (R u1 Z1672 1) 37)⟩,⟨Z2574,(R (R Z6658 u52 52) u116 116),Z2574,Z2574⟩,⟨Z3297,(R (R Z7151 u71 71) u104 104),Z3297,Z3297⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3339,Z7204,(R u1 Z10 1)⟩,⟨(R u88 Z1016 88),Z4316,(R u88 Z1016 88),(R u88 Z1016 88)⟩,⟨Z1761,Z5462,Z1761,Z1761⟩,⟨(R Z2642 u116 116),(R (R Z6715 u68 68) u70 70),(R Z2642 u116 116),(R Z2642 u116 116)⟩⟩,⟨⟨(R Z322 u8 8),Z3574,Z7368,(R Z322 u8 8)⟩,⟨(R u57 (R u27 Z1269 27) 57),Z4494,(R u57 (R u27 Z1269 27) 57),(R u57 (R u27 Z1269 27) 57)⟩,⟨(R u37 Z1974 37),Z5749,(R u37 Z1974 37),(R u37 Z1974 37)⟩,⟨Z2850,(R (R (R (R Z6814 u52 52) u68 68) u85 85) u116 116),Z2850,Z2850⟩⟩,⟨⟨(R Z589 u44 44),Z3780,(R Z7600 u85 85),(R Z589 u44 44)⟩,⟨Z1450,Z4634,Z1450,Z1450⟩,⟨Z2222,(R (R (R Z6088 u52 52) u70 70) u116 116),Z2222,Z2222⟩,⟨(R u121 Z2982 121),(R (R Z6924 u70 70) u104 104),(R u121 Z2982 121),(R u121 Z2982 121)⟩⟩,⟨⟨(R u80 Z760 80),Z4110,(R Z7805 u104 104),(R u80 Z760 80)⟩,⟨Z1552,Z5090,Z1552,Z1552⟩,⟨Z2392,(R Z6426 u85 85),Z2392,Z2392⟩,⟨Z3209,(R Z7047 u71 71),Z3209,Z3209⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3388,Z7248,(R u65 Z29 65)⟩,⟨Z1100,Z4356,Z1100,Z1100⟩,⟨Z1814,Z5504,Z1814,Z1814⟩,⟨(R u101 Z2738 101),(R (R (R Z6735 u68 68) u71 71) u85 85),(R u101 Z2738 101),(R u101 Z2738 101)⟩⟩,⟨⟨Z460,Z3616,Z7396,Z460⟩,⟨Z1350,(R Z4527 u112 112),Z1350,Z1350⟩,⟨(R u57 Z2076 57),(R Z5847 u112 112),(R u57 Z2076 57),(R u57 Z2076 57)⟩,⟨Z2887,(R Z6853 u68 68),Z2887,Z2887⟩⟩,⟨⟨Z642,Z3824,Z7688,Z642⟩,⟨(R Z1498 u85 85),(R Z4670 u112 112),(R Z1498 u85 85),(R Z1498 u85 85)⟩,⟨Z2276,(R (R (R Z6155 u52 52) u71 71) u116 116),Z2276,Z2276⟩,⟨(R u108 Z3097 108),(R (R Z6962 u70 70) u85 85),(R u108 Z3097 108),(R u108 Z3097 108)⟩⟩,⟨⟨(R u1 Z836 1),(R Z4163 u112 112),(R (R Z7844 u52 52) u116 116),(R u1 Z836 1)⟩,⟨(R u91 Z1590 91),Z5129,(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨Z2438,(R Z6538 u104 104),Z2438,Z2438⟩,⟨Z3260,(R (R Z7097 u71 71) u85 85),Z3260,Z3260⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3447,Z7282,(R u1 Z45 1)⟩,⟨Z1148,Z4410,Z1148,Z1148⟩,⟨(R u37 Z1883 37),Z5608,(R u37 Z1883 37),(R u37 Z1883 37)⟩,⟨(R Z2779 u38 38),(R Z6758 u68 68),(R Z2779 u38 38),(R Z2779 u38 38)⟩⟩,⟨⟨Z498,Z3666,Z7526,Z498⟩,⟨(R u91 Z1380 91),Z4558,(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨(R Z2138 u44 44),(R Z5965 u68 68),(R Z2138 u44 44),(R Z2138 u44 44)⟩,⟨(R u121 Z2933 121),(R (R (R Z6878 u52 52) u68 68) u116 116),(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨Z679,Z3862,(R (R Z7737 u52 52) u116 116),Z679⟩,⟨Z1514,Z4706,Z1514,Z1514⟩,⟨(R u101 Z2316 101),Z6232,(R u101 Z2316 101),(R u101 Z2316 101)⟩,⟨Z3158,(R (R (R Z6997 u52 52) u70 70) u116 116),Z3158,Z3158⟩⟩,⟨⟨Z908,Z4224,Z908,Z908⟩,⟨(R u88 (R u80 Z1640 80) 88),(R Z5176 u112 112),(R u88 (R u80 Z1640 80) 88),(R u88 (R u80 Z1640 80) 88)⟩,⟨Z2547,(R Z6612 u104 104),Z2547,Z2547⟩,⟨Z3277,(R Z7135 u71 71),Z3277,Z3277⟩⟩⟩,⟨⟨⟨Z161,Z3517,(R Z7322 u85 85),Z161⟩,⟨(R u88 (R u72 Z1235 72) 88),Z4454,(R u88 (R u72 Z1235 72) 88),(R u88 (R u72 Z1235 72) 88)⟩,⟨(R u101 Z1903 101),(R Z5689 u112 112),(R u101 Z1903 101),(R u101 Z1903 101)⟩,⟨Z2805,(R Z6795 u68 68),Z2805,Z2805⟩⟩,⟨⟨(R u27 Z531 27),Z3724,(R (R Z7562 u52 52) u116 116),(R u27 Z531 27)⟩,⟨(R u27 Z1400 27),Z4590,(R u27 Z1400 27),(R u27 Z1400 27)⟩,⟨Z2160,(R Z6022 u68 68),Z2160,Z2160⟩,⟨(R u57 Z2950 57),(R (R Z6898 u70 70) u71 71),(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨(R u80 Z713 80),Z4058,(R Z7770 u104 104),(R u80 Z713 80)⟩,⟨Z1536,Z4909,Z1536,Z1536⟩,⟨(R Z2354 u38 38),Z6358,(R Z2354 u38 38),(R Z2354 u38 38)⟩,⟨Z3193,(R (R (R Z7027 u52 52) u70 70) u116 116),Z3193,Z3193⟩⟩,⟨⟨Z936,Z4276,Z936,Z936⟩,⟨(R u101 (R u65 Z1698 65) 101),(R Z5296 u112 112),(R u101 (R u65 Z1698 65) 101),(R u101 (R u65 Z1698 65) 101)⟩,⟨Z2586,(R (R Z6673 u52 52) u116 116),Z2586,Z2586⟩,⟨(R Z3311 u112 112),(R Z7161 u71 71),(R Z3311 u112 112),(R Z3311 u112 112)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3353,(R (R Z7211 u52 52) u116 116),(R u1 Z17 1)⟩,⟨Z1044,Z4324,Z1044,Z1044⟩,⟨Z1773,Z5473,Z1773,Z1773⟩,⟨Z2700,(R (R Z6721 u68 68) u70 70),Z2700,Z2700⟩⟩,⟨⟨(R u1 Z408 1),Z3579,(R Z7374 u104 104),(R u1 Z408 1)⟩,⟨(R u121 (R u91 Z1295 91) 121),Z4504,(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,⟨Z2016,(R Z5770 u112 112),Z2016,Z2016⟩,⟨Z2855,(R Z6829 u68 68),Z2855,Z2855⟩⟩,⟨⟨(R u108 (R u80 Z598 80) 108),Z3787,(R (R Z7606 u85 85) u104 104),(R u108 (R u80 Z598 80) 108)⟩,⟨Z1461,Z4646,Z1461,Z1461⟩,⟨(R u108 Z2257 108),(R Z6100 u70 70),(R u108 Z2257 108),(R u108 Z2257 108)⟩,⟨(R u57 (R u27 Z3015 27) 57),(R Z6929 u70 70),(R u57 (R u27 Z3015 27) 57),(R u57 (R u27 Z3015 27) 57)⟩⟩,⟨⟨(R u80 Z804 80),Z4126,(R Z7811 u104 104),(R u80 Z804 80)⟩,⟨(R u27 Z1559 27),(R Z5095 u112 112),(R u27 Z1559 27),(R u27 Z1559 27)⟩,⟨Z2403,(R (R (R Z6433 u52 52) u85 85) u116 116),Z2403,Z2403⟩,⟨Z3233,(R Z7058 u71 71),Z3233,Z3233⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3415,Z7254,(R u65 Z33 65)⟩,⟨Z1104,Z4364,Z1104,Z1104⟩,⟨Z1819,Z5583,Z1819,Z1819⟩,⟨Z2755,(R (R (R Z6740 u68 68) u71 71) u104 104),Z2755,Z2755⟩⟩,⟨⟨Z471,Z3633,(R (R Z7493 u85 85) u104 104),Z471⟩,⟨Z1356,Z4534,Z1356,Z1356⟩,⟨(R u121 Z2102 121),(R Z5851 u112 112),(R u121 Z2102 121),(R u121 Z2102 121)⟩,⟨(R (R Z2906 u104 104) u116 116),(R (R Z6858 u68 68) u104 104),(R (R Z2906 u104 104) u116 116),(R (R Z2906 u104 104) u116 116)⟩⟩,⟨⟨Z650,Z3830,Z7696,Z650⟩,⟨Z1502,Z4682,Z1502,Z1502⟩,⟨(R u37 Z2285 37),Z6170,(R u37 Z2285 37),(R u37 Z2285 37)⟩,⟨(R u57 Z3112 57),(R (R (R (R Z6967 u52 52) u70 70) u85 85) u116 116),(R u57 Z3112 57),(R u57 Z3112 57)⟩⟩,⟨⟨(R u65 Z866 65),Z4178,(R (R Z7849 u52 52) u116 116),(R u65 Z866 65)⟩,⟨(R u91 Z1597 91),(R Z5141 u112 112),(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨(R (R Z2460 u16 16) u44 44),(R (R Z6555 u52 52) u116 116),(R (R Z2460 u16 16) u44 44),(R (R Z2460 u16 16) u44 44)⟩,⟨Z3265,(R (R Z7105 u71 71) u85 85),Z3265,Z3265⟩⟩⟩,⟨⟨⟨Z88,Z3463,(R (R Z7287 u52 52) u116 116),Z88⟩,⟨Z1164,Z4426,Z1164,Z1164⟩,⟨(R u101 Z1890 101),Z5621,(R u101 Z1890 101),(R u101 Z1890 101)⟩,⟨Z2790,(R Z6762 u68 68),Z2790,Z2790⟩⟩,⟨⟨Z507,Z3690,Z7534,Z507⟩,⟨(R u91 Z1384 91),Z4566,(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨(R u108 Z2144 108),(R (R Z5978 u68 68) u85 85),(R u108 Z2144 108),(R u108 Z2144 108)⟩,⟨(R u121 Z2938 121),(R Z6882 u68 68),(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨Z689,Z3868,(R Z7746 u104 104),Z689⟩,⟨Z1518,Z4714,Z1518,Z1518⟩,⟨Z2329,Z6254,Z2329,Z2329⟩,⟨Z3173,(R (R (R Z7005 u52 52) u70 70) u116 116),Z3173,Z3173⟩⟩,⟨⟨Z918,Z4234,Z918,Z918⟩,⟨(R u88 (R u80 Z1646 80) 88),Z5189,(R u88 (R u80 Z1646 80) 88),(R u88 (R u80 Z1646 80) 88)⟩,⟨Z2559,(R (R (R Z6616 u52 52) u104 104) u116 116),Z2559,Z2559⟩,⟨Z3281,(R Z7140 u71 71),Z3281,Z3281⟩⟩⟩,⟨⟨⟨(R Z166 u8 8),Z3525,(R Z7329 u85 85),(R Z166 u8 8)⟩,⟨(R u88 Z1240 88),Z4462,(R u88 Z1240 88),(R u88 Z1240 88)⟩,⟨(R u101 Z1939 101),Z5713,(R u101 Z1939 101),(R u101 Z1939 101)⟩,⟨Z2811,(R Z6800 u68 68),Z2811,Z2811⟩⟩,⟨⟨(R u91 Z548 91),Z3746,(R Z7582 u85 85),(R u91 Z548 91)⟩,⟨(R u27 Z1404 27),Z4602,(R u27 Z1404 27),(R u27 Z1404 27)⟩,⟨Z2170,(R (R Z6052 u70 70) u85 85),Z2170,Z2170⟩,⟨(R u57 Z2954 57),(R Z6903 u70 70),(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨Z735,Z4074,Z7782,Z735⟩,⟨Z1540,Z4988,Z1540,Z1540⟩,⟨Z2375,Z6378,Z2375,Z2375⟩,⟨Z3197,(R (R (R Z7031 u52 52) u70 70) u116 116),Z3197,Z3197⟩⟩,⟨⟨(R u27 Z954 27),(R Z4287 u112 112),(R u27 Z954 27),(R u27 Z954 27)⟩,⟨Z1726,Z5431,Z1726,Z1726⟩,⟨(R Z2590 u116 116),(R (R Z6690 u52 52) u116 116),(R Z2590 u116 116),(R Z2590 u116 116)⟩,⟨(R Z3315 u112 112),(R (R (R Z7167 u52 52) u71 71) u116 116),(R Z3315 u112 112),(R Z3315 u112 112)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3375,(R Z7218 u85 85),(R u65 Z21 65)⟩,⟨Z1055,Z4332,Z1055,Z1055⟩,⟨Z1791,Z5484,Z1791,Z1791⟩,⟨(R u37 Z2710 37),(R (R Z6726 u68 68) u70 70),(R u37 Z2710 37),(R u37 Z2710 37)⟩⟩,⟨⟨(R u65 Z434 65),Z3598,Z7385,(R u65 Z434 65)⟩,⟨Z1324,Z4512,Z1324,Z1324⟩,⟨(R Z2032 u38 38),Z5785,(R Z2032 u38 38),(R Z2032 u38 38)⟩,⟨Z2859,(R Z6837 u68 68),Z2859,Z2859⟩⟩,⟨⟨Z619,Z3810,(R (R Z7611 u85 85) u104 104),Z619⟩,⟨Z1470,(R Z4654 u112 112),Z1470,Z1470⟩,⟨(R u108 Z2264 108),(R (R Z6118 u71 71) u85 85),(R u108 Z2264 108),(R u108 Z2264 108)⟩,⟨(R u121 (R u91 Z3041 91) 121),(R Z6949 u70 70),(R u121 (R u91 Z3041 91) 121),(R u121 (R u91 Z3041 91) 121)⟩⟩,⟨⟨(R u80 Z809 80),Z4142,(R Z7817 u104 104),(R u80 Z809 80)⟩,⟨(R u27 Z1566 27),Z5115,(R u27 Z1566 27),(R u27 Z1566 27)⟩,⟨Z2427,(R Z6448 u85 85),Z2427,Z2427⟩,⟨Z3245,(R (R (R Z7064 u52 52) u71 71) u116 116),Z3245,Z3245⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3434,(R Z7266 u104 104),(R u1 Z37 1)⟩,⟨Z1114,Z4378,Z1114,Z1114⟩,⟨(R (R Z1839 u44 44) u52 52),Z5594,(R (R Z1839 u44 44) u52 52),(R (R Z1839 u44 44) u52 52)⟩,⟨Z2764,(R (R Z6747 u68 68) u71 71),Z2764,Z2764⟩⟩,⟨⟨Z479,Z3641,Z7512,Z479⟩,⟨(R u27 Z1369 27),Z4542,(R u27 Z1369 27),(R u27 Z1369 27)⟩,⟨Z2117,Z5871,Z2117,Z2117⟩,⟨(R u57 Z2923 57),(R Z6869 u68 68),(R u57 Z2923 57),(R u57 Z2923 57)⟩⟩,⟨⟨Z666,Z3839,(R (R Z7719 u52 52) u116 116),Z666⟩,⟨Z1506,Z4690,Z1506,Z1506⟩,⟨(R u37 Z2294 37),(R Z6201 u104 104),(R u37 Z2294 37),(R u37 Z2294 37)⟩,⟨(R u121 Z3137 121),(R Z6983 u70 70),(R u121 Z3137 121),(R u121 Z3137 121)⟩⟩,⟨⟨Z887,Z4188,Z887,Z887⟩,⟨Z1610,Z5153,Z1610,Z1610⟩,⟨(R u57 Z2497 57),Z6568,(R u57 Z2497 57),(R u57 Z2497 57)⟩,⟨Z3269,(R (R (R Z7124 u52 52) u71 71) u116 116),Z3269,Z3269⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3491,Z7291,(R u1 Z92 1)⟩,⟨(R Z1173 u24 24),Z4434,(R Z1173 u24 24),(R Z1173 u24 24)⟩,⟨(R u101 Z1894 101),(R Z5637 u112 112),(R u101 Z1894 101),(R u101 Z1894 101)⟩,⟨Z2794,(R Z6770 u68 68),Z2794,Z2794⟩⟩,⟨⟨Z511,Z3696,(R Z7540 u104 104),Z511⟩,⟨(R u91 Z1389 91),Z4574,(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨Z2150,(R (R Z5999 u68 68) u104 104),Z2150,Z2150⟩,⟨(R u121 Z2942 121),(R (R Z6887 u70 70) u71 71),(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R u80 Z698 80),Z3879,Z7756,(R u80 Z698 80)⟩,⟨Z1524,Z4722,Z1524,Z1524⟩,⟨Z2336,Z6276,Z2336,Z2336⟩,⟨Z3180,(R (R Z7011 u70 70) u104 104),Z3180,Z3180⟩⟩,⟨⟨Z925,Z4254,Z925,Z925⟩,⟨(R u88 Z1650 88),Z5214,(R u88 Z1650 88),(R u88 Z1650 88)⟩,⟨(R Z2563 u52 52),(R Z6625 u104 104),(R Z2563 u52 52),(R Z2563 u52 52)⟩,⟨Z3291,(R Z7144 u71 71),Z3291,Z3291⟩⟩⟩,⟨⟨⟨(R u37 (R u1 Z212 1) 37),Z3540,Z7350,(R u37 (R u1 Z212 1) 37)⟩,⟨(R u88 (R u72 Z1244 72) 88),Z4470,(R u88 (R u72 Z1244 72) 88),(R u88 (R u72 Z1244 72) 88)⟩,⟨(R u37 Z1960 37),(R Z5732 u112 112),(R u37 Z1960 37),(R u37 Z1960 37)⟩,⟨Z2824,(R Z6804 u68 68),Z2824,Z2824⟩⟩,⟨⟨(R u91 Z557 91),Z3754,(R Z7588 u85 85),(R u91 Z557 91)⟩,⟨(R u91 Z1424 91),Z4614,(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨(R u108 Z2197 108),(R (R Z6070 u70 70) u104 104),(R u108 Z2197 108),(R u108 Z2197 108)⟩,⟨(R u121 Z2974 121),(R Z6911 u70 70),(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩,⟨⟨Z744,Z4084,(R (R Z7787 u52 52) u116 116),Z744⟩,⟨Z1544,(R Z5038 u112 112),Z1544,Z1544⟩,⟨(R Z2379 u112 112),(R (R Z6386 u52 52) u116 116),(R Z2379 u112 112),(R Z2379 u112 112)⟩,⟨Z3201,(R Z7035 u70 70),Z3201,Z3201⟩⟩,⟨⟨(R u91 Z982 91),Z4298,(R u91 Z982 91),(R u91 Z982 91)⟩,⟨(R Z1735 u38 38),Z5441,(R Z1735 u38 38),(R Z1735 u38 38)⟩,⟨Z2594,(R (R Z6695 u52 52) u116 116),Z2594,Z2594⟩,⟨Z3321,Z7174,Z3321,Z3321⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3331,(R (R Z7184 u52 52) u116 116),(R u1 Z6 1)⟩,⟨(R (R Z1011 u24 24) u52 52),Z4308,(R (R Z1011 u24 24) u52 52),(R (R Z1011 u24 24) u52 52)⟩,⟨Z1758,(R Z5457 u112 112),Z1758,Z1758⟩,⟨Z2632,(R (R Z6700 u52 52) u116 116),Z2632,Z2632⟩⟩,⟨⟨(R (R Z271 u8 8) u38 38),Z3569,Z7361,(R (R Z271 u8 8) u38 38)⟩,⟨Z1254,Z4482,Z1254,Z1254⟩,⟨(R u37 Z1971 37),Z5741,(R u37 Z1971 37),(R u37 Z1971 37)⟩,⟨Z2839,(R (R (R Z6810 u68 68) u85 85) u104 104),Z2839,Z2839⟩⟩,⟨⟨Z579,Z3763,(R Z7595 u85 85),Z579⟩,⟨Z1446,(R Z4624 u112 112),Z1446,Z1446⟩,⟨Z2207,(R (R (R Z6085 u52 52) u70 70) u116 116),Z2207,Z2207⟩,⟨(R u121 Z2979 121),(R (R Z6919 u70 70) u85 85),(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨(R u80 Z753 80),Z4098,(R (R Z7793 u52 52) u116 116),(R u80 Z753 80)⟩,⟨Z1549,Z5084,Z1549,Z1549⟩,⟨Z2386,(R Z6410 u85 85),Z2386,Z2386⟩,⟨Z3206,(R Z7043 u71 71),Z3206,Z3206⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3384,Z7242,(R u65 Z26 65)⟩,⟨Z1067,Z4346,Z1067,Z1067⟩,⟨Z1811,(R Z5493 u112 112),Z1811,Z1811⟩,⟨(R u101 Z2729 101),(R (R Z6731 u68 68) u71 71),(R u101 Z2729 101),(R u101 Z2729 101)⟩⟩,⟨⟨(R u65 Z450 65),Z3613,(R (R Z7393 u52 52) u116 116),(R u65 Z450 65)⟩,⟨Z1331,Z4520,Z1331,Z1331⟩,⟨(R u57 Z2067 57),(R Z5819 u112 112),(R u57 Z2067 57),(R u57 Z2067 57)⟩,⟨(R (R Z2881 u24 24) u52 52),(R Z6847 u68 68),(R (R Z2881 u24 24) u52 52),(R (R Z2881 u24 24) u52 52)⟩⟩,⟨⟨Z637,Z3817,(R (R (R Z7627 u52 52) u85 85) u116 116),Z637⟩,⟨(R Z1494 u85 85),(R Z4664 u112 112),(R Z1494 u85 85),(R Z1494 u85 85)⟩,⟨(R (R u108 Z2272 108) u112 112),(R Z6148 u71 71),(R (R u108 Z2272 108) u112 112),(R (R u108 Z2272 108) u112 112)⟩,⟨(R (R Z3077 u44 44) u52 52),(R Z6956 u70 70),(R (R Z3077 u44 44) u52 52),(R (R Z3077 u44 44) u52 52)⟩⟩,⟨⟨(R u80 (R u72 Z820 72) 80),Z4150,Z7840,(R u80 (R u72 Z820 72) 80)⟩,⟨(R u91 Z1580 91),Z5125,(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨(R Z2433 u112 112),(R (R Z6518 u52 52) u116 116),(R Z2433 u112 112),(R Z2433 u112 112)⟩,⟨Z3257,(R Z7090 u71 71),Z3257,Z3257⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3443,Z7278,(R u1 Z42 1)⟩,⟨(R u88 Z1136 88),Z4402,(R u88 Z1136 88),(R u88 Z1136 88)⟩,⟨(R u37 Z1880 37),Z5604,(R u37 Z1880 37),(R u37 Z1880 37)⟩,⟨(R Z2776 u38 38),(R Z6754 u68 68),(R Z2776 u38 38),(R Z2776 u38 38)⟩⟩,⟨⟨Z485,Z3661,Z7520,Z485⟩,⟨(R u27 Z1377 27),Z4552,(R u27 Z1377 27),(R u27 Z1377 27)⟩,⟨Z2135,(R Z5961 u68 68),Z2135,Z2135⟩,⟨(R u57 Z2929 57),(R (R (R Z6874 u52 52) u68 68) u116 116),(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨Z676,Z3859,(R (R Z7728 u52 52) u116 116),Z676⟩,⟨Z1511,Z4700,Z1511,Z1511⟩,⟨(R u101 Z2310 101),(R (R Z6218 u52 52) u116 116),(R u101 Z2310 101),(R u101 Z2310 101)⟩,⟨(R u121 Z3149 121),(R (R Z6993 u70 70) u104 104),(R u121 Z3149 121),(R u121 Z3149 121)⟩⟩,⟨⟨Z901,Z4214,Z901,Z901⟩,⟨(R (R Z1630 u16 16) u24 24),Z5163,(R (R Z1630 u16 16) u24 24),(R (R Z1630 u16 16) u24 24)⟩,⟨(R u121 Z2529 121),(R (R Z6587 u52 52) u116 116),(R u121 Z2529 121),(R u121 Z2529 121)⟩,⟨Z3274,(R Z7132 u71 71),Z3274,Z3274⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3512,Z7317,(R u65 Z130 65)⟩,⟨(R u88 (R u72 Z1230 72) 88),Z4446,(R u88 (R u72 Z1230 72) 88),(R u88 (R u72 Z1230 72) 88)⟩,⟨(R u101 Z1899 101),(R Z5656 u112 112),(R u101 Z1899 101),(R u101 Z1899 101)⟩,⟨Z2802,(R Z6776 u68 68),Z2802,Z2802⟩⟩,⟨⟨(R u27 Z522 27),Z3719,(R (R Z7557 u52 52) u116 116),(R u27 Z522 27)⟩,⟨(R u27 Z1397 27),Z4584,(R u27 Z1397 27),(R u27 Z1397 27)⟩,⟨(R u108 Z2157 108),(R (R (R Z6015 u52 52) u68 68) u116 116),(R u108 Z2157 108),(R u108 Z2157 108)⟩,⟨(R u57 Z2947 57),(R (R Z6895 u70 70) u71 71),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z707,Z3884,(R (R Z7763 u52 52) u116 116),Z707⟩,⟨Z1533,Z4732,Z1533,Z1533⟩,⟨(R Z2350 u38 38),Z6286,(R Z2350 u38 38),(R Z2350 u38 38)⟩,⟨Z3187,(R (R (R Z7023 u52 52) u70 70) u116 116),Z3187,Z3187⟩⟩,⟨⟨Z933,Z4270,Z933,Z933⟩,⟨(R u37 (R u1 Z1677 1) 37),Z5258,(R u37 (R u1 Z1677 1) 37),(R u37 (R u1 Z1677 1) 37)⟩,⟨Z2577,(R (R Z6659 u52 52) u116 116),Z2577,Z2577⟩,⟨Z3301,(R Z7158 u71 71),Z3301,Z3301⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3341,Z7205,(R u1 Z11 1)⟩,⟨(R u88 Z1026 88),Z4318,(R u88 Z1026 88),(R u88 Z1026 88)⟩,⟨Z1762,Z5464,Z1762,Z1762⟩,⟨(R Z2644 u116 116),(R (R Z6717 u68 68) u70 70),(R Z2644 u116 116),(R Z2644 u116 116)⟩⟩,⟨⟨(R Z323 u8 8),Z3575,(R Z7371 u104 104),(R Z323 u8 8)⟩,⟨(R u57 (R u27 Z1270 27) 57),Z4498,(R u57 (R u27 Z1270 27) 57),(R u57 (R u27 Z1270 27) 57)⟩,⟨(R u101 Z1995 101),Z5750,(R u101 Z1995 101),(R u101 Z1995 101)⟩,⟨Z2852,(R (R Z6815 u68 68) u85 85),Z2852,Z2852⟩⟩,⟨⟨(R (R Z590 u16 16) u44 44),Z3783,(R (R (R Z7601 u52 52) u85 85) u116 116),(R (R Z590 u16 16) u44 44)⟩,⟨Z1455,Z4638,Z1455,Z1455⟩,⟨(R u108 Z2251 108),(R Z6089 u70 70),(R u108 Z2251 108),(R u108 Z2251 108)⟩,⟨(R u57 (R u27 Z3003 27) 57),(R Z6926 u70 70),(R u57 (R u27 Z3003 27) 57),(R u57 (R u27 Z3003 27) 57)⟩⟩,⟨⟨Z763,Z4114,(R Z7807 u104 104),Z763⟩,⟨Z1553,Z5091,Z1553,Z1553⟩,⟨Z2395,(R Z6429 u85 85),Z2395,Z2395⟩,⟨Z3210,(R (R (R Z7049 u52 52) u71 71) u116 116),Z3210,Z3210⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3390,(R Z7249 u104 104),(R u65 Z30 65)⟩,⟨Z1101,Z4358,Z1101,Z1101⟩,⟨Z1815,Z5505,Z1815,Z1815⟩,⟨(R u101 Z2740 101),(R (R Z6737 u68 68) u71 71),(R u101 Z2740 101),(R u101 Z2740 101)⟩⟩,⟨⟨Z462,Z3619,(R Z7490 u85 85),Z462⟩,⟨Z1351,(R Z4528 u112 112),Z1351,Z1351⟩,⟨(R u57 Z2083 57),(R Z5848 u112 112),(R u57 Z2083 57),(R u57 Z2083 57)⟩,⟨(R u88 Z2889 88),(R Z6854 u68 68),(R u88 Z2889 88),(R u88 Z2889 88)⟩⟩,⟨⟨Z643,Z3826,Z7691,Z643⟩,⟨(R Z1499 u85 85),(R Z4672 u112 112),(R Z1499 u85 85),(R Z1499 u85 85)⟩,⟨(R u37 Z2278 37),(R (R (R Z6156 u52 52) u71 71) u116 116),(R u37 Z2278 37),(R u37 Z2278 37)⟩,⟨(R Z3100 u116 116),(R (R (R Z6963 u70 70) u85 85) u104 104),(R Z3100 u116 116),(R Z3100 u116 116)⟩⟩,⟨⟨(R u1 Z842 1),(R Z4164 u112 112),(R (R Z7845 u52 52) u116 116),(R u1 Z842 1)⟩,⟨(R u91 Z1591 91),Z5136,(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨Z2443,(R Z6540 u104 104),Z2443,Z2443⟩,⟨Z3262,(R (R Z7098 u71 71) u85 85),Z3262,Z3262⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3449,(R (R Z7283 u52 52) u116 116),(R u65 Z69 65)⟩,⟨Z1160,Z4416,Z1160,Z1160⟩,⟨(R u37 Z1885 37),(R Z5610 u112 112),(R u37 Z1885 37),(R u37 Z1885 37)⟩,⟨Z2780,(R Z6759 u68 68),Z2780,Z2780⟩⟩,⟨⟨Z501,Z3668,(R (R Z7527 u52 52) u116 116),Z501⟩,⟨(R u91 Z1381 91),Z4560,(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨(R Z2140 u44 44),(R Z5966 u68 68),(R Z2140 u44 44),(R Z2140 u44 44)⟩,⟨(R u121 Z2934 121),(R (R (R Z6879 u52 52) u68 68) u116 116),(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨Z680,Z3863,(R Z7742 u104 104),Z680⟩,⟨Z1515,Z4708,Z1515,Z1515⟩,⟨(R u101 Z2317 101),Z6238,(R u101 Z2317 101),(R u101 Z2317 101)⟩,⟨Z3166,(R Z6998 u70 70),Z3166,Z3166⟩⟩,⟨⟨Z909,(R Z4226 u112 112),Z909,Z909⟩,⟨(R u88 Z1641 88),(R Z5177 u112 112),(R u88 Z1641 88),(R u88 Z1641 88)⟩,⟨Z2548,(R (R (R Z6613 u52 52) u104 104) u116 116),Z2548,Z2548⟩,⟨Z3278,(R Z7136 u71 71),Z3278,Z3278⟩⟩⟩,⟨⟨⟨(R Z162 u8 8),Z3519,(R Z7323 u85 85),(R Z162 u8 8)⟩,⟨(R u88 (R u72 Z1237 72) 88),Z4456,(R u88 (R u72 Z1237 72) 88),(R u88 (R u72 Z1237 72) 88)⟩,⟨(R u101 Z1904 101),(R Z5691 u112 112),(R u101 Z1904 101),(R u101 Z1904 101)⟩,⟨Z2806,(R Z6796 u68 68),Z2806,Z2806⟩⟩,⟨⟨(R u91 Z541 91),Z3733,(R (R Z7563 u52 52) u116 116),(R u91 Z541 91)⟩,⟨(R u27 Z1401 27),(R Z4594 u112 112),(R u27 Z1401 27),(R u27 Z1401 27)⟩,⟨Z2161,(R Z6024 u68 68),Z2161,Z2161⟩,⟨(R u57 Z2951 57),(R (R Z6899 u70 70) u71 71),(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨Z716,Z4062,(R Z7771 u104 104),Z716⟩,⟨Z1537,Z4910,Z1537,Z1537⟩,⟨(R Z2355 u38 38),Z6362,(R Z2355 u38 38),(R Z2355 u38 38)⟩,⟨Z3194,(R Z7028 u70 70),Z3194,Z3194⟩⟩,⟨⟨(R u27 Z938 27),Z4278,(R u27 Z938 27),(R u27 Z938 27)⟩,⟨(R u101 (R u65 Z1703 65) 101),(R Z5366 u112 112),(R u101 (R u65 Z1703 65) 101),(R u101 (R u65 Z1703 65) 101)⟩,⟨Z2587,(R (R Z6674 u52 52) u116 116),Z2587,Z2587⟩,⟨Z3312,(R (R (R Z7163 u52 52) u71 71) u116 116),Z3312,Z3312⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3359,Z7214,(R u1 Z18 1)⟩,⟨Z1046,Z4326,Z1046,Z1046⟩,⟨Z1786,(R Z5474 u112 112),Z1786,Z1786⟩,⟨(R u37 Z2703 37),(R (R Z6722 u68 68) u70 70),(R u37 Z2703 37),(R u37 Z2703 37)⟩⟩,⟨⟨(R u1 Z411 1),Z3589,(R Z7376 u104 104),(R u1 Z411 1)⟩,⟨(R u121 (R u91 Z1296 91) 121),Z4506,(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,⟨Z2017,(R Z5772 u112 112),Z2017,Z2017⟩,⟨Z2856,(R Z6833 u68 68),Z2856,Z2856⟩⟩,⟨⟨(R u80 Z603 80),Z3789,(R (R Z7607 u85 85) u104 104),(R u80 Z603 80)⟩,⟨Z1463,Z4648,Z1463,Z1463⟩,⟨(R u108 Z2258 108),(R Z6102 u71 71),(R u108 Z2258 108),(R u108 Z2258 108)⟩,⟨(R u121 (R u91 Z3029 91) 121),(R Z6930 u70 70),(R u121 (R u91 Z3029 91) 121),(R u121 (R u91 Z3029 91) 121)⟩⟩,⟨⟨(R u80 (R u72 Z805 72) 80),Z4130,(R (R (R Z7812 u52 52) u104 104) u116 116),(R u80 (R u72 Z805 72) 80)⟩,⟨(R u27 Z1560 27),Z5099,(R u27 Z1560 27),(R u27 Z1560 27)⟩,⟨Z2406,(R (R (R Z6434 u52 52) u85 85) u116 116),Z2406,Z2406⟩,⟨Z3234,(R Z7059 u71 71),Z3234,Z3234⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3417,Z7256,(R u65 Z34 65)⟩,⟨Z1105,Z4366,Z1105,Z1105⟩,⟨Z1822,Z5587,Z1822,Z1822⟩,⟨Z2757,(R (R Z6743 u68 68) u71 71),Z2757,Z2757⟩⟩,⟨⟨Z472,Z3635,(R (R (R Z7497 u52 52) u85 85) u116 116),Z472⟩,⟨Z1357,Z4536,Z1357,Z1357⟩,⟨(R u121 Z2106 121),(R Z5852 u112 112),(R u121 Z2106 121),(R u121 Z2106 121)⟩,⟨(R u57 Z2915 57),(R (R (R (R Z6859 u52 52) u68 68) u104 104) u116 116),(R u57 Z2915 57),(R u57 Z2915 57)⟩⟩,⟨⟨Z656,Z3833,(R (R Z7701 u52 52) u116 116),Z656⟩,⟨Z1503,Z4684,Z1503,Z1503⟩,⟨(R u37 Z2287 37),Z6178,(R u37 Z2287 37),(R u37 Z2287 37)⟩,⟨(R u57 Z3118 57),(R (R Z6968 u70 70) u85 85),(R u57 Z3118 57),(R u57 Z3118 57)⟩⟩,⟨⟨Z883,Z4180,(R (R Z7850 u52 52) u116 116),Z883⟩,⟨(R u91 Z1598 91),Z5142,(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨Z2488,(R (R Z6556 u52 52) u116 116),Z2488,Z2488⟩,⟨Z3266,(R Z7118 u71 71),Z3266,Z3266⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3465,(R (R Z7288 u52 52) u116 116),(R u1 Z89 1)⟩,⟨Z1167,Z4428,Z1167,Z1167⟩,⟨(R u101 Z1891 101),(R Z5634 u112 112),(R u101 Z1891 101),(R u101 Z1891 101)⟩,⟨Z2791,(R (R Z6766 u68 68) u85 85),Z2791,Z2791⟩⟩,⟨⟨Z508,Z3691,(R (R Z7535 u52 52) u116 116),Z508⟩,⟨(R u91 Z1385 91),Z4568,(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨(R u108 Z2145 108),(R (R Z5980 u68 68) u85 85),(R u108 Z2145 108),(R u108 Z2145 108)⟩,⟨(R u121 Z2939 121),(R Z6883 u68 68),(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨Z690,Z3874,(R Z7747 u104 104),Z690⟩,⟨Z1519,Z4716,Z1519,Z1519⟩,⟨Z2330,Z6258,Z2330,Z2330⟩,⟨Z3174,(R Z7006 u70 70),Z3174,Z3174⟩⟩,⟨⟨Z920,Z4242,Z920,Z920⟩,⟨(R u88 Z1647 88),Z5190,(R u88 Z1647 88),(R u88 Z1647 88)⟩,⟨Z2560,(R Z6617 u104 104),Z2560,Z2560⟩,⟨Z3282,(R (R (R Z7141 u52 52) u71 71) u116 116),Z3282,Z3282⟩⟩⟩,⟨⟨⟨(R Z167 u8 8),Z3531,Z7343,(R Z167 u8 8)⟩,⟨(R u88 (R u72 Z1241 72) 88),Z4464,(R u88 (R u72 Z1241 72) 88),(R u88 (R u72 Z1241 72) 88)⟩,⟨(R (R Z1957 u70 70) u104 104),Z5721,(R (R Z1957 u70 70) u104 104),(R (R Z1957 u70 70) u104 104)⟩,⟨Z2813,(R Z6801 u68 68),Z2813,Z2813⟩⟩,⟨⟨(R u91 Z550 91),Z3747,(R (R (R Z7584 u52 52) u85 85) u116 116),(R u91 Z550 91)⟩,⟨(R u91 Z1421 91),Z4606,(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨(R Z2193 u44 44),(R Z6058 u70 70),(R Z2193 u44 44),(R Z2193 u44 44)⟩,⟨(R u57 Z2955 57),(R Z6906 u70 70),(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨Z738,Z4078,(R (R Z7783 u52 52) u116 116),Z738⟩,⟨Z1541,Z5002,Z1541,Z1541⟩,⟨(R Z2376 u112 112),Z6379,(R Z2376 u112 112),(R Z2376 u112 112)⟩,⟨Z3198,(R (R (R Z7032 u52 52) u70 70) u116 116),Z3198,Z3198⟩⟩,⟨⟨(R u91 Z971 91),(R Z4288 u112 112),(R u91 Z971 91),(R u91 Z971 91)⟩,⟨Z1727,Z5432,Z1727,Z1727⟩,⟨(R Z2591 u116 116),(R (R Z6691 u52 52) u116 116),(R Z2591 u116 116),(R Z2591 u116 116)⟩,⟨(R Z3316 u112 112),(R (R (R Z7168 u52 52) u71 71) u116 116),(R Z3316 u112 112),(R Z3316 u112 112)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3376,(R (R Z7219 u85 85) u104 104),(R u65 Z22 65)⟩,⟨Z1057,Z4334,Z1057,Z1057⟩,⟨Z1796,Z5487,Z1796,Z1796⟩,⟨(R u37 Z2712 37),(R (R (R (R Z6727 u52 52) u68 68) u70 70) u116 116),(R u37 Z2712 37),(R u37 Z2712 37)⟩⟩,⟨⟨(R u65 Z437 65),Z3599,Z7387,(R u65 Z437 65)⟩,⟨Z1326,Z4514,Z1326,Z1326⟩,⟨(R (R Z2033 u8 8) u38 38),(R Z5800 u112 112),(R (R Z2033 u8 8) u38 38),(R (R Z2033 u8 8) u38 38)⟩,⟨Z2861,(R (R Z6840 u68 68) u104 104),Z2861,Z2861⟩⟩,⟨⟨Z621,Z3811,(R Z7618 u85 85),Z621⟩,⟨Z1472,(R Z4656 u112 112),Z1472,Z1472⟩,⟨(R u108 Z2265 108),(R Z6126 u71 71),(R u108 Z2265 108),(R u108 Z2265 108)⟩,⟨Z3052,(R Z6950 u70 70),Z3052,Z3052⟩⟩,⟨⟨(R u80 (R u72 Z811 72) 80),Z4144,(R (R Z7833 u52 52) u116 116),(R u80 (R u72 Z811 72) 80)⟩,⟨(R u27 Z1570 27),Z5116,(R u27 Z1570 27),(R u27 Z1570 27)⟩,⟨(R Z2429 u112 112),Z6493,(R Z2429 u112 112),(R Z2429 u112 112)⟩,⟨Z3246,(R Z7065 u71 71),Z3246,Z3246⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3436,(R Z7267 u104 104),(R u1 Z38 1)⟩,⟨Z1115,Z4384,Z1115,Z1115⟩,⟨(R u108 Z1846 108),Z5596,(R u108 Z1846 108),(R u108 Z1846 108)⟩,⟨Z2766,(R Z6748 u68 68),Z2766,Z2766⟩⟩,⟨⟨Z480,Z3642,Z7513,Z480⟩,⟨(R u27 Z1371 27),Z4544,(R u27 Z1371 27),(R u27 Z1371 27)⟩,⟨Z2122,(R (R Z5939 u52 52) u116 116),Z2122,Z2122⟩,⟨(R u57 Z2925 57),(R (R (R Z6870 u52 52) u68 68) u116 116),(R u57 Z2925 57),(R u57 Z2925 57)⟩⟩,⟨⟨Z668,Z3840,Z7720,Z668⟩,⟨Z1507,Z4692,Z1507,Z1507⟩,⟨(R u37 Z2296 37),(R Z6203 u104 104),(R u37 Z2296 37),(R u37 Z2296 37)⟩,⟨(R u121 Z3138 121),(R Z6986 u70 70),(R u121 Z3138 121),(R u121 Z3138 121)⟩⟩,⟨⟨Z890,Z4190,Z890,Z890⟩,⟨Z1619,Z5154,Z1619,Z1619⟩,⟨(R u57 Z2499 57),Z6578,(R u57 Z2499 57),(R u57 Z2499 57)⟩,⟨Z3270,(R Z7125 u71 71),Z3270,Z3270⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3495,Z7292,(R u1 Z99 1)⟩,⟨(R u88 Z1181 88),Z4438,(R u88 Z1181 88),(R u88 Z1181 88)⟩,⟨(R u101 Z1895 101),Z5647,(R u101 Z1895 101),(R u101 Z1895 101)⟩,⟨Z2796,(R (R Z6771 u68 68) u104 104),Z2796,Z2796⟩⟩,⟨⟨Z512,Z3708,(R Z7541 u104 104),Z512⟩,⟨(R u91 Z1393 91),Z4576,(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨Z2152,(R (R Z6000 u68 68) u104 104),Z2152,Z2152⟩,⟨(R u121 Z2943 121),(R (R (R Z6888 u70 70) u71 71) u85 85),(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R u80 Z700 80),Z3880,Z7758,(R u80 Z700 80)⟩,⟨Z1525,Z4724,Z1525,Z1525⟩,⟨Z2341,(R (R Z6277 u52 52) u116 116),Z2341,Z2341⟩,⟨Z3181,(R (R (R (R Z7012 u52 52) u70 70) u104 104) u116 116),Z3181,Z3181⟩⟩,⟨⟨Z929,Z4256,Z929,Z929⟩,⟨(R u88 (R u80 Z1652 80) 88),(R Z5215 u112 112),(R u88 (R u80 Z1652 80) 88),(R u88 (R u80 Z1652 80) 88)⟩,⟨(R Z2565 u52 52),(R Z6627 u104 104),(R Z2565 u52 52),(R Z2565 u52 52)⟩,⟨Z3292,(R (R Z7147 u71 71) u104 104),Z3292,Z3292⟩⟩⟩,⟨⟨⟨(R u37 (R u1 Z213 1) 37),Z3542,Z7353,(R u37 (R u1 Z213 1) 37)⟩,⟨(R u88 Z1245 88),Z4472,(R u88 Z1245 88),(R u88 Z1245 88)⟩,⟨(R u37 Z1961 37),(R Z5734 u112 112),(R u37 Z1961 37),(R u37 Z1961 37)⟩,⟨Z2827,(R Z6805 u68 68),Z2827,Z2827⟩⟩,⟨⟨(R u91 Z558 91),Z3756,(R (R Z7589 u85 85) u104 104),(R u91 Z558 91)⟩,⟨(R u91 Z1427 91),Z4616,(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨(R u108 Z2198 108),(R (R Z6072 u70 70) u104 104),(R u108 Z2198 108),(R u108 Z2198 108)⟩,⟨(R u121 Z2975 121),(R (R (R Z6913 u52 52) u70 70) u116 116),(R u121 Z2975 121),(R u121 Z2975 121)⟩⟩,⟨⟨(R Z746 u16 16),Z4086,Z7788,(R Z746 u16 16)⟩,⟨Z1545,(R Z5040 u112 112),Z1545,Z1545⟩,⟨Z2380,(R (R Z6387 u52 52) u116 116),Z2380,Z2380⟩,⟨Z3202,(R Z7037 u71 71),Z3202,Z3202⟩⟩,⟨⟨Z985,Z4300,Z985,Z985⟩,⟨(R Z1737 u38 38),Z5443,(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨Z2606,(R (R Z6696 u52 52) u116 116),Z2606,Z2606⟩,⟨Z3322,Z7177,Z3322,Z3322⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p38012 ok38012)
