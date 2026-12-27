import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H4_R1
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
private def s25494 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3473791) (lf 57349) (lf 57349)) (node (lf 15503515811) (lf 9372062987713613070400) (lf 15503515811) (lf 15503515811)) (node (lf 1958087) (lf 130851011411976) (lf 1958087) (lf 1958087)) (node (lf 8389566517) (lf 114361826410556) (lf 8389566517) (lf 8389566517))) (node (node (lf 1215997190170861574) (lf 105565196386356) (lf 1215997190170861574) (lf 1215997190170861574)) (node (lf 1071953480082833550) (lf 1153019920293822476) (lf 1071953480082833550) (lf 1071953480082833550)) (node (lf 12913288357932669026334) (lf 120955675049996) (lf 12913288357932669026334) (lf 12913288357932669026334)) (node (lf 9445872513900345131228) (lf 8560289170271767347292) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 10404369013426366930962) (lf 8412490002516081475612) (lf 10404369013426366930962) (lf 10404369013426366930962)) (node (lf 9076653869361316282518) (lf 1071960077420576828) (lf 9076653869361316282518) (lf 9076653869361316282518)) (node (lf 7584161895) (lf 7305604288900155785236) (lf 7584161895) (lf 7584161895)) (lf 3195149)) (node (node (lf 105014166282395) (lf 9371810772940340330536) (lf 105014166282395) (lf 105014166282395)) (node (lf 4228341791) (lf 7305550239107557474312) (lf 4228341791) (lf 4228341791)) (node (lf 62129856946257) (lf 8560280126788628873242) (lf 62129856946257) (lf 62129856946257)) (lf 3342661))) (node (node (node (lf 73733) (lf 123155772080156) (lf 73733) (lf 73733)) (node (lf 11879653513) (lf 806225706286743560) (lf 11879653513) (lf 11879653513)) (node (lf 7852433429) (lf 5682263784414951669772) (lf 7852433429) (lf 7852433429)) (node (lf 2040055) (lf 9445669823322025230406) (lf 2040055) (lf 2040055))) (node (node (lf 83418980732527781374738436) (lf 139650862661696) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 11216124826914795126824) (lf 846775146168942612) (lf 11216124826914795126824) (lf 11216124826914795126824)) (node (lf 123710025212065) (lf 6936669404126758780942) (lf 123710025212065) (lf 123710025212065)) (lf 9445881518900173848766)) (node (node (lf 51129237069837) (lf 9297996768450533867548) (lf 51129237069837) (lf 51129237069837)) (node (lf 4228358203) (lf 13959618640) (lf 4228358203) (lf 4228358203)) (node (lf 132506789404841) (lf 108861583835156) (lf 132506789404841) (lf 132506789404841)) (lf 3408153)) (node (node (lf 10625756967207516225564) (lf 9371810775139363586092) (lf 10625756967207516225564) (lf 10625756967207516225564)) (node (lf 35738222010401) (lf 8707529810309797806088) (lf 35738222010401) (lf 35738222010401)) (node (lf 111225898279995991999184944) (lf 108862389141536) (lf 111225898279995991999184944) (lf 111225898279995991999184944)) (lf 3342685))) (node (node (node (lf 10134560903) (lf 131951999451166) (lf 10134560903) (lf 10134560903)) (node (lf 4094042157) (lf 1044933528968298504) (lf 4094042157) (lf 4094042157)) (node (lf 6376087635) (lf 6936696424625011425292) (lf 6376087635) (lf 6376087635)) (node (lf 1121531563521933496) (lf 120960238452816) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 7822230220957885309060) (lf 131956831289446) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 1080969475564863656) (lf 1112516661644951578) (lf 1080969475564863656) (lf 1080969475564863656)) (node (lf 126459139874978) (lf 96766553096206) (lf 126459139874978) (lf 126459139874978)) (lf 70926889525345)) (node (node (lf 121506840682651) (lf 9371954881531346681884) (lf 121506840682651) (lf 121506840682651)) (node (lf 68723570860077) (lf 15972810803) (lf 68723570860077) (lf 68723570860077)) (node (lf 68727060930667) (lf 9445777882225291624468) (lf 68727060930667) (lf 68727060930667)) (lf 3195179)) (node (node (lf 319523) (lf 9297969756748374245422) (lf 319523) (lf 319523)) (node (lf 141300197728417) (lf 8191075019440519381000) (lf 141300197728417) (lf 141300197728417)) (node (lf 141303419314353) (lf 9445723845626832846880) (lf 141303419314353) (lf 141303419314353)) (lf 3309933))) (node (node (node (lf 92369178402948) (lf 116559775957036) (lf 92369178402948) (lf 92369178402948)) (node (lf 12684992653) (lf 1112485874379390988) (lf 12684992653) (lf 12684992653)) (node (lf 139103322218653) (lf 8117414146134136815628) (lf 139103322218653) (lf 139103322218653)) (node (lf 70926889361469) (lf 9445804936808404729936) (lf 70926889361469) (lf 70926889361469))) (node (node (lf 88520954929289) (lf 8855148809891132719132) (lf 88520954929289) (lf 88520954929289)) (node (lf 9002857885867424759956) (lf 936847140595564592) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 108203214782563847118798886) (lf 8781587005880947834894) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (lf 141304224686305)) (node (node (lf 121508719730829) (lf 9150539910550412492830) (lf 121508719730829) (lf 121508719730829)) (node (lf 106115557073053) (lf 1153052358504087662) (lf 106115557073053) (lf 106115557073053)) (node (lf 138554573168812) (lf 7674737332057157451802) (lf 138554573168812) (lf 138554573168812)) (lf 3473719)) (node (node (lf 15369412741) (lf 9371810779537410097204) (lf 15369412741) (lf 15369412741)) (node (lf 860231) (lf 8117459179931387346952) (lf 860231) (lf 860231)) (node (lf 2056439) (lf 8707800048277673082928) (lf 2056439) (lf 2056439)) (lf 3424633)))) (node (node (node (node (lf 286727) (lf 85772107743256) (lf 286727) (lf 286727)) (node (lf 8486285992611741450374) (lf 9298240000213807661152) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 1958031) (lf 8781641045777941495816) (lf 1958031) (lf 1958031)) (node (lf 16712114405) (lf 129754989428796) (lf 16712114405) (lf 16712114405))) (node (node (lf 5570256915) (lf 116560715481146) (lf 5570256915) (lf 5570256915)) (node (lf 1450033) (lf 891811142040076302) (lf 1450033) (lf 1450033)) (node (lf 53332690051153) (lf 130851279847436) (lf 53332690051153) (lf 53332690051153)) (node (lf 9335178535360133824700) (lf 9445777921807710224476) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 102265185861787) (lf 9371720694350722990108) (lf 102265185861787) (lf 102265185861787)) (node (lf 4362543145) (lf 13288529990) (lf 4362543145) (lf 4362543145)) (node (lf 7047274537) (lf 6493974571253223391252) (lf 7047274537) (lf 7047274537)) (lf 3326221)) (node (node (lf 122608365592731) (lf 8855473075661373751336) (lf 122608365592731) (lf 122608365592731)) (node (lf 12953575611) (lf 8190993954647226564616) (lf 12953575611) (lf 12953575611)) (node (lf 70926084202577) (lf 8781650062872800903194) (lf 70926084202577) (lf 70926084202577)) (lf 3293515))) (node (node (node (lf 9463472261) (lf 138548935098396) (lf 9463472261) (lf 9463472261)) (node (lf 15637749897) (lf 846775145363636232) (lf 15637749897) (lf 15637749897)) (node (lf 120960574963860) (lf 8117234002149041668108) (lf 120960574963860) (lf 120960574963860)) (node (lf 2039929) (lf 129755660517446) (lf 2039929) (lf 2039929))) (node (node (lf 83418980840616371656237060) (lf 123159664394326) (lf 83418980840616371656237060) (lf 83418980840616371656237060)) (node (lf 106114751783081) (lf 1062947928283119636) (lf 106114751783081) (lf 106114751783081)) (node (lf 123709890896033) (lf 8191048001141289992206) (lf 123709890896033) (lf 123709890896033)) (lf 70927023841393)) (node (node (lf 51129505521685) (lf 9371810766343270563868) (lf 51129505521685) (lf 51129505521685)) (node (lf 138001528627387) (lf 1044949474772582480) (lf 138001528627387) (lf 138001528627387)) (node (lf 136904835899561) (lf 114359142055956) (lf 136904835899561) (lf 136904835899561)) (lf 3293467)) (node (node (lf 106113677910169) (lf 9371909854331165917228) (lf 106113677910169) (lf 106113677910169)) (node (lf 70922862469153) (lf 7674539163777948139528) (lf 70922862469153) (lf 70922862469153)) (node (lf 132507192107185) (lf 8560226086891635212320) (lf 132507192107185) (lf 132507192107185)) (lf 3318163))) (node (node (node (lf 13355901063) (lf 94569274638376) (lf 13355901063) (lf 13355901063)) (node (lf 7315365933) (lf 1071955126732570632) (lf 7315365933) (lf 7315365933)) (node (lf 1810525) (lf 8191075021639542636556) (lf 1810525) (lf 1810525)) (node (lf 8389615707) (lf 130855843250256) (lf 8389615707) (lf 8389615707))) (node (node (lf 10268893319) (lf 138555109113976) (lf 10268893319) (lf 10268893319)) (node (lf 417827) (lf 936847139521822752) (lf 417827) (lf 417827)) (node (lf 7852630117) (lf 103363622961166) (lf 7852630117) (lf 7852630117)) (lf 70926620958785)) (node (node (lf 103914386186381) (lf 9150620974244193681436) (lf 103914386186381) (lf 103914386186381)) (node (lf 68723570810909) (lf 1112511168515915868) (lf 68723570810909) (lf 68723570810909)) (node (lf 68726792429613) (lf 87971265249306) (lf 68726792429613) (lf 68726792429613)) (lf 3211569)) (node (node (lf 11611218083) (lf 8486367060699206123566) (lf 11611218083) (lf 11611218083)) (node (lf 141300197630113) (lf 9445453616455050592264) (lf 141300197630113) (lf 141300197630113)) (node (lf 9445818464107210014896) (lf 103365904662576) (lf 9445818464107210014896) (lf 9445818464107210014896)) (lf 3285391))) (node (node (node (lf 147337511141389) (lf 136350985551916) (lf 147337511141389) (lf 147337511141389)) (node (lf 1062952877965025420) (lf 891811141905858572) (lf 1062952877965025420) (lf 1062952877965025420)) (node (lf 138553499295900) (lf 108861046964236) (lf 138553499295900) (lf 138553499295900)) (node (lf 114852675792889672658288700) (lf 130856648556636) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 101715631349897) (lf 7822176177757792567324) (lf 101715631349897) (lf 101715631349897)) (node (lf 1564857) (lf 999897535378866224) (lf 1564857) (lf 1564857)) (node (lf 131407277777063) (lf 127552879132686) (lf 131407277777063) (lf 131407277777063)) (lf 141303956250817)) (node (node (lf 8117414157133615939724) (lf 7084333443002902364200) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 139100905906333) (lf 6936606350433440595976) (lf 139100905906333) (lf 139100905906333)) (node (lf 62129856929839) (lf 114359544709146) (lf 62129856929839) (lf 62129856929839)) (lf 3195197)) (node (node (lf 1026919682362589316) (lf 8412670162993851039802) (lf 1026919682362589316) (lf 1026919682362589316)) (node (lf 7047012361) (lf 8781541966586139164680) (lf 7047012361) (lf 7047012361)) (node (lf 2056403) (lf 127555160834096) (lf 2056403) (lf 2056403)) (lf 3539321)))) (node (node (node (node (lf 1335429) (lf 86871887822876) (lf 1335429) (lf 1335429)) (node (lf 10920940896786378440712) (lf 9150621013826612281444) (lf 10920940896786378440712) (lf 10920940896786378440712)) (node (lf 16107962577) (lf 8781695088973470040072) (lf 16107962577) (lf 16107962577)) (node (lf 16980549813) (lf 8781641074365243818044) (lf 16980549813) (lf 16980549813))) (node (node (lf 10403111059) (lf 131953878499386) (lf 10403111059) (lf 10403111059)) (node (lf 35737416622121) (lf 9530433550) (lf 35737416622121) (lf 35737416622121)) (node (lf 53332689952801) (lf 8707854071681992327180) (lf 53332689952801) (lf 53332689952801)) (lf 115457138711704186634747966)) (node (node (lf 18143888236565) (lf 8412499009715336232988) (lf 18143888236565) (lf 18143888236565)) (node (lf 16711622837) (lf 990900777659367494) (lf 16711622837) (lf 16711622837)) (node (lf 8121032805) (lf 8707583860102396117012) (lf 8121032805) (lf 8121032805)) (lf 3260687)) (node (node (lf 8191210140627843104910) (lf 7822203208151649861676) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 12819325103) (lf 5682263782215928414216) (lf 12819325103) (lf 12819325103)) (node (lf 62129722695729) (lf 8117360113933724549152) (lf 62129722695729) (lf 62129722695729)) (lf 3260753))) (node (node (node (lf 1155205) (lf 95668115193886) (lf 1155205) (lf 1155205)) (node (lf 8560118009301034123400) (lf 1112497968739041288) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 1761367) (lf 6936669403027247153164) (lf 1761367) (lf 1761367)) (node (lf 13872496543863466164280) (lf 8707854103567829532742) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 99516071190661) (lf 136354475212896) (lf 99516071190661) (lf 99516071190661)) (node (lf 132503030833321) (lf 1112492472388780058) (lf 132503030833321) (lf 132503030833321)) (node (lf 1013431976714698912) (lf 7674566188674247294990) (lf 1013431976714698912) (lf 1013431976714698912)) (lf 70927023808609)) (node (node (lf 33537050976269) (lf 9150539909450900865052) (lf 33537050976269) (lf 33537050976269)) (node (lf 1126003273486450842) (lf 14899634270) (lf 1126003273486450842) (lf 1126003273486450842)) (node (lf 1117024664621465768) (lf 120956211920916) (lf 1117024664621465768) (lf 1117024664621465768)) (lf 3211553)) (node (node (lf 123705863938201) (lf 9150611975841031946284) (lf 123705863938201) (lf 123705863938201)) (node (lf 106115691421857) (lf 8559982879317617229832) (lf 106115691421857) (lf 106115691421857)) (node (lf 132507191877809) (lf 122056528871456) (lf 132507191877809) (lf 132507191877809)) (lf 3391845))) (node (node (node (lf 9740061028098481635332) (lf 123156577386536) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 59926672416781) (lf 1152996279988445192) (lf 59926672416781) (lf 59926672416781)) (node (lf 68725987057693) (lf 7674638245168773726220) (lf 68725987057693) (lf 68725987057693)) (node (lf 8255266875) (lf 8707854109065387671632) (lf 8255266875) (lf 8255266875))) (node (node (lf 10671546503) (lf 8855139800492854706200) (lf 10671546503) (lf 10671546503)) (node (lf 1466515) (lf 999887084515123232) (lf 1466515) (lf 1466515)) (node (lf 15906676963) (lf 8191246159524894654478) (lf 15906676963) (lf 15906676963)) (lf 141304359002305)) (node (node (lf 103914654638229) (lf 9298275991627431346204) (lf 103914654638229) (lf 103914654638229)) (node (lf 106115557187757) (lf 1153043562411065438) (lf 106115557187757) (lf 106115557187757)) (node (lf 13429788191944845590572) (lf 96767358402586) (lf 13429788191944845590572) (lf 13429788191944845590572)) (lf 3391797)) (node (node (lf 15369412771) (lf 8486529190285791756334) (lf 15369412771) (lf 15369412771)) (node (lf 9445602264933595480224) (lf 7305757404690416893960) (lf 9445602264933595480224) (lf 9445602264933595480224)) (node (lf 9445818463007429755056) (lf 8117459201921619902512) (lf 9445818463007429755056) (lf 9445818463007429755056)) (lf 3482023))) (node (node (node (lf 11543879812) (lf 102266258800686) (lf 11543879812) (lf 11543879812)) (node (lf 61026184060967) (lf 990890333708189708) (lf 61026184060967) (lf 61026184060967)) (node (lf 69825498701911) (lf 8781541968785162420236) (lf 69825498701911) (lf 69825498701911)) (node (lf 139105067049149) (lf 130856782774366) (lf 139105067049149) (lf 139105067049149))) (node (node (lf 828746454143238280) (lf 9150341751067296202780) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 1564851) (lf 1071953476324278320) (lf 1564851) (lf 1564851)) (node (lf 9076870068535266164902) (lf 8191345238716696985614) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 9482770506746634698944)) (node (node (lf 52229017165851) (lf 6862999535715749363752) (lf 52229017165851) (lf 52229017165851)) (node (lf 9298023808194401632412) (lf 8117197971152999383048) (lf 9298023808194401632412) (lf 9298023808194401632412)) (node (lf 13503584177088541573222) (lf 8781587012478017601562) (lf 13503584177088541573222) (lf 13503584177088541573222)) (lf 3408193)) (node (node (lf 3154452519) (lf 9150593972437638709312) (lf 3154452519) (lf 3154452519)) (node (lf 7047094281) (lf 8560226073697495678984) (lf 7047094281) (lf 7047094281)) (node (lf 9224480056518695862450) (lf 8191345257408394657840) (lf 9224480056518695862450) (lf 9224480056518695862450)) (lf 3391869)))) (node (node (node (node (lf 89070240841860) (lf 98966515908636) (lf 89070240841860) (lf 89070240841860)) (node (lf 15637749927) (lf 9372063014101892137072) (lf 15637749927) (lf 15637749927)) (node (lf 117661972979858) (lf 7674485122781442850828) (lf 117661972979858) (lf 117661972979858)) (node (lf 991351) (lf 8191291226307494019142) (lf 991351) (lf 991351))) (node (node (lf 1220629) (lf 123158187999296) (lf 1220629) (lf 1220629)) (node (lf 62126769446957) (lf 1062947927880466446) (lf 62126769446957) (lf 62126769446957)) (node (lf 70925010313249) (lf 7674512145478718750734) (lf 70925010313249) (lf 70925010313249)) (lf 141304358887615)) (node (node (lf 15944730714125) (lf 8264979100320919928860) (lf 15944730714125) (lf 15944730714125)) (node (lf 12416524441) (lf 1071965574978715718) (lf 12416524441) (lf 12416524441)) (node (lf 66528037642281) (lf 103364025614356) (lf 66528037642281) (lf 66528037642281)) (lf 3195157)) (node (node (lf 53330676293663) (lf 9297969755648862617644) (lf 53330676293663) (lf 53330676293663)) (node (lf 17114325151) (lf 7674512142180183867400) (lf 17114325151) (lf 17114325151)) (node (lf 70926084153425) (lf 103364830920736) (lf 70926084153425) (lf 70926084153425)) (lf 3178845))) (node (node (node (lf 1543626759) (lf 116558836432926) (lf 1543626759) (lf 1543626759)) (node (lf 1342130966965370924) (lf 9127223304) (lf 1342130966965370924) (lf 1342130966965370924)) (node (lf 1108003719927611542) (lf 8117261023746805940236) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 141303956185273) (lf 8781650087062056714310) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 7822122132367603810436) (lf 131956697071716) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 8855301943827497320616) (lf 16577151002) (lf 8855301943827497320616) (lf 8855301943827497320616)) (node (lf 1153045214430625952) (lf 8781370833098833657870) (lf 1153045214430625952) (lf 1153045214430625952)) (lf 70927023611969)) (node (node (lf 85837127663781805736280084) (lf 9371909845535072895004) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 68723839311931) (lf 15570231400) (lf 68723839311931) (lf 68723839311931)) (node (lf 893035) (lf 130851816718356) (lf 893035) (lf 893035)) (lf 3424553)) (node (node (lf 1008894837821505688) (lf 9372080991117006307372) (lf 1008894837821505688) (lf 1008894837821505688)) (node (lf 141300197744801) (lf 6936696422425988169736) (lf 141300197744801) (lf 141300197744801)) (node (lf 141303419347153) (lf 8191345248612301635616) (lf 141303419347153) (lf 141303419347153)) (lf 3457383))) (node (node (node (lf 83572078723204) (lf 136350717116456) (lf 83572078723204) (lf 83572078723204)) (node (lf 15906250925) (lf 1112473779751305228) (lf 15906250925) (lf 15906250925)) (node (lf 12839492374438441861148) (lf 8707655913298387664908) (lf 12839492374438441861148) (lf 12839492374438441861148)) (node (lf 139654890217658) (lf 8781650092559614853200) (lf 139654890217658) (lf 139654890217658))) (node (node (lf 31338296188949) (lf 6862900449926877265948) (lf 31338296188949) (lf 31338296188949)) (node (lf 11363716797751741530132) (lf 1112518861070893088) (lf 11363716797751741530132) (lf 11363716797751741530132)) (node (lf 16443613413) (lf 114358739402766) (lf 16443613413) (lf 16443613413)) (lf 141304358904001)) (node (node (lf 121508719763613) (lf 7895981169550786134046) (lf 121508719763613) (lf 121508719763613)) (node (lf 139100906021037) (lf 1153057309863182440) (lf 139100906021037) (lf 139100906021037)) (node (lf 139104127590573) (lf 103364428267546) (lf 139104127590573) (lf 139104127590573)) (lf 3522869)) (node (node (lf 15369412777) (lf 9372026949020989390894) (lf 15369412777) (lf 15369412777)) (node (lf 178127595274244) (lf 8560136001704948105224) (lf 178127595274244) (lf 178127595274244)) (node (lf 2056437) (lf 114361021104176) (lf 2056437) (lf 2056437)) (lf 3539315))) (node (node (node (lf 1215997190170861574) (lf 131953073193006) (lf 1215997190170861574) (lf 1215997190170861574)) (node (lf 105015240155279) (lf 1112516660705427468) (lf 105015240155279) (lf 105015240155279)) (node (lf 69825364451359) (lf 8191291194421656813580) (lf 69825364451359) (lf 69825364451359)) (node (lf 141304224522429) (lf 140753058660456) (lf 141304224522429) (lf 141304224522429))) (node (node (lf 32437673631771) (lf 6641602571436743295004) (lf 32437673631771) (lf 32437673631771)) (node (lf 1564823) (lf 990895284127760444) (lf 1564823) (lf 1564823)) (node (lf 66527500755045) (lf 8781650056275731136526) (lf 66527500755045) (lf 66527500755045)) (lf 3547567)) (node (node (lf 34636696870927) (lf 7822257249148155150376) (lf 34636696870927) (lf 34636696870927)) (node (lf 4362592315) (lf 9445363544462503018504) (lf 4362592315) (lf 4362592315)) (node (lf 1144046262788341934) (lf 129752707727386) (lf 1144046262788341934) (lf 1144046262788341934)) (lf 3195205)) (node (node (lf 11745435815) (lf 9150666030031676768320) (lf 11745435815) (lf 11745435815)) (node (lf 1827025) (lf 120955406614536) (lf 1827025) (lf 1827025)) (node (lf 8121131093) (lf 8781695110963702595632) (lf 8121131093) (lf 8121131093)) (lf 3359103))))) (node (node (node (node (node (lf 155653) (lf 3178881) (lf 155653) (lf 155653)) (node (lf 11745419399) (lf 9372081002112122585152) (lf 11745419399) (lf 11745419399)) (node (lf 1630351) (lf 140746616209416) (lf 1630351) (lf 1630351)) (node (lf 7852564533) (lf 120958896275516) (lf 7852564533) (lf 7852564533))) (node (node (lf 95668115988614) (lf 123157382692916) (lf 95668115988614) (lf 95668115988614)) (node (lf 1071961176731410574) (lf 806232303759261710) (lf 1071961176731410574) (lf 1071961176731410574)) (node (lf 140202833862815) (lf 122055186694156) (lf 140202833862815) (lf 140202833862815)) (node (lf 9445872513900345131196) (lf 8707863122861712195676) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 10404369013426501148690) (lf 8855211860285916020764) (lf 10404369013426501148690) (lf 10404369013426501148690)) (node (lf 3825639465) (lf 936857586157355078) (lf 3825639465) (lf 3825639465)) (node (lf 62129454243881) (lf 7674539170375017906196) (lf 62129454243881) (lf 62129454243881)) (lf 3244301)) (node (node (lf 122606352326811) (lf 8486529186987256873000) (lf 122606352326811) (lf 122606352326811)) (node (lf 8523341883) (lf 7674485120582419595272) (lf 8523341883) (lf 8523341883)) (node (lf 62129856946225) (lf 8707854079378573721626) (lf 62129856946225) (lf 62129856946225)) (lf 3162443))) (node (node (node (lf 1409392645) (lf 125354795368476) (lf 1409392645) (lf 1409392645)) (node (lf 15637815465) (lf 720650710592782344) (lf 15637815465) (lf 15637815465)) (node (lf 121510330785941) (lf 6936642381429482881036) (lf 121510330785941) (lf 121510330785941)) (node (lf 2089207) (lf 120959567364166) (lf 2089207) (lf 2089207))) (node (node (lf 83418980840616371656237074) (lf 123159530176596) (lf 83418980840616371656237074) (lf 83418980840616371656237074)) (node (lf 11216124835161333678124) (lf 891811142442729492) (lf 11216124835161333678124) (lf 11216124835161333678124)) (node (lf 141302345490641) (lf 7305604285601620901902) (lf 141302345490641) (lf 141302345490641)) (lf 9408965512754617893054)) (node (node (lf 51131384569883) (lf 9371783744745506291740) (lf 51131384569883) (lf 51131384569883)) (node (lf 4094124059) (lf 16577593424) (lf 4094124059) (lf 4094124059)) (node (lf 136904835915945) (lf 8560181044298291658772) (lf 136904835915945) (lf 136904835915945)) (lf 3162395)) (node (node (lf 10625756967207516225560) (lf 8265096202707324796972) (lf 10625756967207516225560) (lf 10625756967207516225560)) (node (lf 35738221944865) (lf 8781316786604770230280) (lf 35738221944865) (lf 35738221944865)) (node (lf 132507192107241) (lf 114359947362336) (lf 132507192107241) (lf 132507192107241)) (lf 3162463))) (node (node (node (lf 11208302727) (lf 136350046027806) (lf 11208302727) (lf 11208302727)) (node (lf 3288702989) (lf 1112516660436992008) (lf 3288702989) (lf 3288702989)) (node (lf 8255168603) (lf 7674566187574735667212) (lf 8255168603) (lf 8255168603)) (node (lf 1153058410315186360) (lf 122059750096976) (lf 1153058410315186360) (lf 1153058410315186360))) (node (node (lf 2080579607) (lf 136355548954736) (lf 2080579607) (lf 2080579607)) (node (lf 1466419) (lf 1071955127940530202) (lf 1466419) (lf 1466419)) (node (lf 1876069) (lf 8707655914397899292686) (lf 1876069) (lf 1876069)) (lf 70926889525313)) (node (node (lf 86322065875085) (lf 8486529180390187106332) (lf 86322065875085) (lf 86322065875085)) (node (lf 68723570860061) (lf 15973376110) (lf 68723570860061) (lf 68723570860061)) (node (lf 62129722712109) (lf 8781713109969049321492) (lf 62129722712109) (lf 62129722712109)) (lf 3309867)) (node (node (lf 811043) (lf 7084387489496965791790) (lf 811043) (lf 811043)) (node (lf 106115288670369) (lf 8560009900915381501960) (lf 106115288670369) (lf 106115288670369)) (node (lf 132506789224625) (lf 8560289137286418513952) (lf 132506789224625) (lf 132506789224625)) (lf 3342701))) (node (node (node (lf 1155085) (lf 123156845821996) (lf 1155085) (lf 1155085)) (node (lf 15906349229) (lf 846775145632071692) (lf 15906349229) (lf 15906349229)) (node (lf 138553499295956) (lf 8560136003903971360780) (lf 138553499295956) (lf 138553499295956)) (node (lf 68726792364093) (lf 122060555403356) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 88520954912905) (lf 9371657643955939688476) (lf 88520954912905) (lf 88520954912905)) (node (lf 516153) (lf 12013928496) (lf 516153) (lf 516153)) (node (lf 108203214755541699262988326) (lf 9445669792535699652622) (lf 108203214755541699262988326) (lf 108203214755541699262988326)) (lf 141304224686273)) (node (node (lf 6936696433977169445004) (lf 9371954882630858309662) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 139101174472877) (lf 5239505895649074839560) (lf 139101174472877) (lf 139101174472877)) (node (lf 138554371768492) (lf 108861986488346) (lf 138554371768492) (lf 138554371768492)) (lf 3359035)) (node (node (lf 810742502202294404) (lf 8855301948771138011194) (lf 810742502202294404) (lf 810742502202294404)) (node (lf 581641) (lf 8191246156226359771144) (lf 581641) (lf 581641)) (node (lf 2023651) (lf 8781587024572645507120) (lf 2023651) (lf 2023651)) (lf 3449251)))) (node (node (node (node (lf 286739) (lf 86871619387416) (lf 286739) (lf 286739)) (node (lf 1384489) (lf 9372026976508780085344) (lf 1384489) (lf 1384489)) (node (lf 1071978771065127054) (lf 8560289124092278980616) (lf 1071978771065127054) (lf 1071978771065127054)) (node (lf 16712114389) (lf 130854501072956) (lf 16712114389) (lf 16712114389))) (node (node (lf 10134659219) (lf 123157785346106) (lf 10134659219) (lf 10134659219)) (node (lf 26941189365801) (lf 936847138313863182) (lf 26941189365801) (lf 26941189365801)) (node (lf 70925010329693) (lf 140746884644876) (lf 70925010329693) (lf 70925010329693)) (node (lf 9445872510601273245884) (lf 8781695136252470034526) (lf 9445872510601273245884) (lf 9445872510601273245884))) (node (node (lf 102265051635858) (lf 6862972507520915324956) (lf 102265051635858) (lf 102265051635858)) (node (lf 8120639529) (lf 16577511494) (lf 8120639529) (lf 8120639529)) (node (lf 66528037642341) (lf 7674566191972782178324) (lf 66528037642341) (lf 66528037642341)) (lf 3162383)) (node (node (lf 7010483411371519295630) (lf 9150620980841263448104) (lf 7010483411371519295630) (lf 7010483411371519295630)) (node (lf 12953575599) (lf 8559928836122088685576) (lf 12953575599) (lf 12953575599)) (node (lf 70926084202545) (lf 8781695098869074690074) (lf 70926084202545) (lf 70926084202545)) (lf 3342667))) (node (node (node (lf 10000343173) (lf 139648446742556) (lf 10000343173) (lf 10000343173)) (node (lf 128105521225897) (lf 891787497708085256) (lf 128105521225897) (lf 128105521225897)) (node (lf 1098999269653364884) (lf 8191020978444014092300) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 13872528070710259515496) (lf 130855172161606) (lf 13872528070710259515496) (lf 13872528070710259515496))) (node (node (lf 99516071190675) (lf 139652339056726) (lf 99516071190675) (lf 99516071190675)) (node (lf 132503030849705) (lf 1071955127537877012) (lf 132503030849705) (lf 132503030849705)) (node (lf 141302345474209) (lf 8781343811501069385742) (lf 141302345474209) (lf 141302345474209)) (lf 70927023841377)) (node (node (lf 33537319477261) (lf 8265096193911231774748) (lf 33537319477261) (lf 33537319477261)) (node (lf 138001394393243) (lf 1062963873282097232) (lf 138001394393243) (lf 138001394393243)) (node (lf 9150666052579048063144) (lf 8117504222524730900500) (lf 9150666052579048063144) (lf 9150666052579048063144)) (lf 3326235)) (node (node (lf 123705863954585) (lf 9298167914032467279916) (lf 123705863954585) (lf 123705863954585)) (node (lf 96718788228421268288241696) (lf 84671522357256) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 141303419363561) (lf 8707800039481580060704) (lf 141303419363561) (lf 141303419363561)) (lf 3342687))) (node (node (node (lf 13356032135) (lf 95668786282536) (lf 13356032135) (lf 13356032135)) (node (lf 7315234829) (lf 1071931486091722760) (lf 7315234829) (lf 7315234829)) (node (lf 68725718605853) (lf 8560009903114404757516) (lf 68725718605853) (lf 68725718605853)) (node (lf 8389615675) (lf 140751448047696) (lf 8389615675) (lf 8389615675))) (node (node (lf 14429659287) (lf 139654620758136) (lf 14429659287) (lf 14429659287)) (node (lf 1482931) (lf 1112503467907874848) (lf 1482931) (lf 1482931)) (node (lf 13134604257418583777378) (lf 8781496933888400261134) (lf 13134604257418583777378) (lf 13134604257418583777378)) (lf 70926084087873)) (node (node (lf 121506572230797) (lf 9150666010240467468316) (lf 121506572230797) (lf 121506572230797)) (node (lf 95509714830349899919622172) (lf 1112516666074136668) (lf 95509714830349899919622172) (lf 95509714830349899919622172)) (node (lf 13429788193594314408036) (lf 8117288053041151606810) (lf 13429788193594314408036) (lf 13429788193594314408036)) (lf 3309873)) (node (node (lf 12148088995) (lf 8855301942174068244526) (lf 12148088995) (lf 12148088995)) (node (lf 7121298999747529801888) (lf 7674638242969750470664) (lf 7121298999747529801888) (lf 7121298999747529801888)) (node (lf 8892402629997261095088) (lf 8707709976285125509168) (lf 8892402629997261095088) (lf 8892402629997261095088)) (lf 3309935))) (node (node (node (lf 1206988891270258692) (lf 138550008840236) (lf 1206988891270258692) (lf 1206988891270258692)) (node (lf 1433647) (lf 891789700019830796) (lf 1433647) (lf 1433647)) (node (lf 138553297895580) (lf 8191246158425383026700) (lf 138553297895580) (lf 138553297895580)) (node (lf 141304224768237) (lf 140752253354076) (lf 141304224768237) (lf 141304224768237))) (node (node (lf 6789122479188201341064) (lf 8264898035527627112476) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 1515687) (lf 1044933531652653104) (lf 1515687) (lf 1515687)) (node (lf 9076870068535266394310) (lf 129751902421006) (lf 9076870068535266394310) (lf 9076870068535266394310)) (lf 141303956119745)) (node (node (lf 8117414155484147122316) (lf 8486285992607378423848) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 7084401006900703232156) (lf 7305541231908302716936) (lf 7084401006900703232156) (lf 7084401006900703232156)) (node (lf 69826572574767) (lf 8117504225823265783834) (lf 69826572574767) (lf 69826572574767)) (lf 3309885)) (node (node (lf 1026919682631024772) (lf 8486457139288823463994) (lf 1026919682631024772) (lf 1026919682631024772)) (node (lf 860241) (lf 9445624753240890982408) (lf 860241) (lf 860241)) (node (lf 2056371) (lf 129754184122416) (lf 2056371) (lf 2056371)) (lf 3187075)))) (node (node (node (node (lf 1204359) (lf 92369446043676) (lf 1204359) (lf 1204359)) (node (lf 89464347826477860678582280) (lf 9150666049822886068324) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (node (lf 14430150867) (lf 8781713103371979554824) (lf 14430150867) (lf 14430150867)) (node (lf 16443547861) (lf 8707908141265799938108) (lf 16443547861) (lf 16443547861))) (node (node (lf 14161207443) (lf 136351925076026) (lf 14161207443) (lf 14161207443)) (node (lf 62125695688745) (lf 16577052686) (lf 62125695688745) (lf 62125695688745)) (node (lf 70925010329633) (lf 8781641047976964751372) (lf 70925010329633) (lf 70925010329633)) (lf 115457138711704186634616894)) (node (node (lf 18143888236557) (lf 9297942725255005323292) (lf 18143888236557) (lf 18143888236557)) (node (lf 12953526441) (lf 999907980940656710) (lf 12953526441) (lf 12953526441)) (node (lf 66527500738601) (lf 7674638249566820237332) (lf 66527500738601) (lf 66527500738601)) (lf 3293455)) (node (node (lf 8191210140627843072142) (lf 8486285994806401679404) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 12819325087) (lf 5903624711100845686792) (lf 12819325087) (lf 12819325087)) (node (lf 70926084186193) (lf 8191147090228696973344) (lf 70926084186193) (lf 70926084186193)) (lf 3293521))) (node (node (node (lf 1220741) (lf 98966650126366) (lf 1220741) (lf 1220741)) (node (lf 3959808045) (lf 936823494652878856) (lf 3959808045) (lf 3959808045)) (node (lf 12618104419007622332438) (lf 7305604284502109274124) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 13872528070710259417144) (lf 8781641079862801956934) (lf 13872528070710259417144) (lf 13872528070710259417144))) (node (node (lf 117110136316053) (lf 138553498501216) (lf 117110136316053) (lf 117110136316053)) (node (lf 132504104607917) (lf 891811142845382682) (lf 132504104607917) (lf 132504104607917)) (node (lf 1153045214564941984) (lf 87970459942926) (lf 1153045214564941984) (lf 1153045214564941984)) (lf 70927023808577)) (node (node (lf 51129237020685) (lf 9298113862040845713436) (lf 51129237020685) (lf 51129237020685)) (node (lf 1548349) (lf 16577708126) (lf 1548349) (lf 1548349)) (node (lf 1117024664621449384) (lf 122055723565076) (lf 1117024664621449384) (lf 1117024664621449384)) (lf 3277089)) (node (node (lf 123708011454621) (lf 9372026947921477763116) (lf 123708011454621) (lf 123708011454621)) (node (lf 141300197744829) (lf 8707556831907562078216) (lf 141300197744829) (lf 141300197744829)) (node (lf 141303419347177) (lf 127554087092256) (lf 141303419347177) (lf 141303419347177)) (lf 3359079))) (node (node (node (lf 92919001325703) (lf 125355600674856) (lf 92919001325703) (lf 92919001325703)) (node (lf 59927477723149) (lf 806222408020246540) (lf 59927477723149) (lf 59927477723149)) (node (lf 68725718556701) (lf 96766418878476) (lf 68725718556701) (lf 68725718556701)) (node (lf 17114833147) (lf 8781641085360360095824) (lf 17114833147) (lf 17114833147))) (node (node (lf 1253401) (lf 6420178589958019465240) (lf 1253401) (lf 1253401)) (node (lf 1482805) (lf 999887086193197088) (lf 1482805) (lf 1482805)) (node (lf 134706081112293) (lf 8707754993589701623822) (lf 134706081112293) (lf 134706081112293)) (lf 141304358969585)) (node (node (lf 121506840682645) (lf 9372062967922403770396) (lf 121506840682645) (lf 121506840682645)) (node (lf 139101174472891) (lf 1153057309192093790) (lf 139101174472891) (lf 139101174472891)) (node (lf 13429788193594314358828) (lf 8117360110635189665818) (lf 13429788193594314358828) (lf 13429788193594314358828)) (lf 3424565)) (node (node (lf 12148121769) (lf 9150611976940543574062) (lf 12148121769) (lf 12148121769)) (node (lf 9445602264933327044768) (lf 103363220307976) (lf 9445602264933327044768) (lf 9445602264933327044768)) (node (lf 1007715) (lf 8191246178216592326704) (lf 1007715) (lf 1007715)) (lf 3359091))) (node (node (node (lf 11544002701) (lf 105564793733166) (lf 11544002701) (lf 11544002701)) (node (lf 61026184060943) (lf 1112510063635562508) (lf 61026184060943) (lf 61026184060943)) (node (lf 53332690001951) (lf 9445624755439914237964) (lf 53332690001951) (lf 53332690001951)) (node (lf 141304224719069) (lf 140752387571806) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 828750302635278472) (lf 9297915703657241051164) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 1466535) (lf 891816092325429308) (lf 1466535) (lf 1466535)) (node (lf 9076870067985174806694) (lf 8560280120191559106574) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 9482761497348356702400)) (node (node (lf 18144022421519) (lf 7084360464600666636328) (lf 18144022421519) (lf 18144022421519)) (node (lf 9298010295745849426076) (lf 8190984947447971807240) (lf 9298010295745849426076) (lf 9298010295745849426076)) (node (lf 13503521126143666995246) (lf 120956614574106) (lf 13503521126143666995246) (lf 13503521126143666995246)) (lf 3440961)) (node (node (lf 6912548903) (lf 9298167925027583557696) (lf 6912548903) (lf 6912548903)) (node (lf 876635) (lf 8707800026287440527368) (lf 876635) (lf 876635)) (node (lf 2007157) (lf 8781641067768174051376) (lf 2007157) (lf 2007157)) (lf 3416479)))) (node (node (node (node (lf 1089541) (lf 102265050841116) (lf 1089541) (lf 1089541)) (node (lf 128104984289447) (lf 9372081028500401651824) (lf 128104984289447) (lf 128104984289447)) (node (lf 1744981) (lf 78074720927756) (lf 1744981) (lf 1744981)) (node (lf 1040503) (lf 8560226107782356140102) (lf 1040503) (lf 1040503))) (node (node (lf 46732801155093) (lf 131954281152576) (lf 46732801155093) (lf 46732801155093)) (node (lf 62126769446953) (lf 1071955127135223822) (lf 62126769446953) (lf 62126769446953)) (node (lf 70925010214945) (lf 81373390077966) (lf 70925010214945) (lf 70925010214945)) (lf 9445881521099734106334)) (node (node (lf 33537051025429) (lf 8412553052910864777244) (lf 33537051025429) (lf 33537051025429)) (node (lf 16711622825) (lf 1153030368271532102) (lf 16711622825) (lf 16711622825)) (node (lf 7584161833) (lf 8117414150532183326740) (lf 7584161833) (lf 7584161833)) (lf 3227925)) (node (node (lf 53330676293661) (lf 9297996777246626889772) (lf 53330676293661) (lf 53330676293661)) (node (lf 9371810785588751483038) (lf 81372987424776) (lf 9371810785588751483038) (lf 9371810785588751483038)) (node (lf 70926084153393) (lf 8117414157129253093408) (lf 70926084153393) (lf 70926084153393)) (lf 3195229))) (node (node (node (lf 2617368583) (lf 117658348077086) (lf 2617368583) (lf 2617368583)) (node (lf 1342130966965354530) (lf 12013600776) (lf 1342130966965354530) (lf 1342130966965354530)) (node (lf 1108007568553853078) (lf 8191048000041778364428) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 1153058410315284712) (lf 9445732873716808532038) (lf 1153058410315284712) (lf 1153058410315284712))) (node (node (lf 7822230220957885309074) (lf 136354743648356) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 1080961229026328744) (lf 990890334647713818) (lf 1080961229026328744) (lf 1080961229026328744)) (node (lf 6913040483) (lf 9445453619753585475598) (lf 6913040483) (lf 6913040483)) (lf 70926889590897)) (node (node (lf 88521223397525) (lf 8855446047466539712540) (lf 88521223397525) (lf 88521223397525)) (node (lf 33539064504349) (lf 16577790056) (lf 33539064504349) (lf 33539064504349)) (node (lf 8255299691) (lf 140747421515796) (lf 8255299691) (lf 8255299691)) (lf 3457321)) (node (node (lf 1008911880453079196) (lf 6862999539014284247086) (lf 1008911880453079196) (lf 1008911880453079196)) (node (lf 106115557171377) (lf 7674566185375712411656) (lf 106115557171377) (lf 106115557171377)) (node (lf 141303419347121) (lf 8560280130087163756576) (lf 141303419347121) (lf 141303419347121)) (lf 3178861))) (node (node (node (lf 92368171745412) (lf 95669054717996) (lf 92368171745412) (lf 92368171745412)) (node (lf 103915728511117) (lf 806232303625043980) (lf 103915728511117) (lf 103915728511117)) (node (lf 12839492372788973043740) (lf 8781442889593360089100) (lf 12839492372788973043740) (lf 12839492372788973043740)) (node (lf 2072701) (lf 9445732879214366670928) (lf 2072701) (lf 2072701))) (node (node (lf 10330428900450345598996) (lf 7822131141761518780444) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 12416622741) (lf 1153019921635999776) (lf 12416622741) (lf 12416622741)) (node (lf 1099008067021611234) (lf 8117504219226196017166) (lf 1099008067021611234) (lf 1099008067021611234)) (lf 141304224751857)) (node (node (lf 103914386137229) (lf 8264916051025648255006) (lf 103914386137229) (lf 103914386137229)) (node (lf 106115557138605) (lf 1071986465699643500) (lf 106115557138605) (lf 106115557138605)) (node (lf 138554573168868) (lf 8117414153830718210074) (lf 138554573168868) (lf 138554573168868)) (lf 3359031)) (node (node (lf 15369314437) (lf 9298276001523035996206) (lf 15369314437) (lf 15369314437)) (node (lf 1630279) (lf 8781496930589865377800) (lf 1630279) (lf 1630279)) (node (lf 2007267) (lf 8117504237917893689392) (lf 2007267) (lf 2007267)) (lf 3252619))) (node (node (node (lf 148436083138566) (lf 136351119769646) (lf 148436083138566) (lf 148436083138566)) (node (lf 131404458762415) (lf 1062947927746248716) (lf 131404458762415) (lf 131404458762415)) (node (lf 69825364418591) (lf 8560226075896518934540) (lf 69825364418591) (lf 69825364418591)) (node (lf 139104664527069) (lf 130857722298476) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 10404224882845128286226) (lf 6862963500321660567580) (lf 10404224882845128286226) (lf 10404224882845128286226)) (node (lf 2023615) (lf 1112510066856788028) (lf 2023615) (lf 2023615)) (node (lf 7047274597) (lf 8781695092272004923406) (lf 7047274597) (lf 7047274597)) (lf 3383707)) (node (node (lf 52228882915343) (lf 9297996775047603634216) (lf 52228882915343) (lf 52228882915343)) (node (lf 4362592303) (lf 5682236760618164142088) (lf 4362592303) (lf 4362592303)) (node (lf 1974385) (lf 130852219371546) (lf 1974385) (lf 1974385)) (lf 3227973)) (node (node (lf 11342766215) (lf 9298239982621621616704) (lf 11342766215) (lf 11342766215)) (node (lf 1958097) (lf 122054918258696) (lf 1958097) (lf 1958097)) (node (lf 8121131061) (lf 108864268189756) (lf 8121131061) (lf 8121131061)) (lf 3383707))))) (node (node (node (node (node (lf 286725) (lf 3211649) (lf 286725) (lf 286725)) (node (lf 15503581351) (lf 8855446079352376918102) (lf 15503581351) (lf 15503581351)) (node (lf 1958111) (lf 8191345235418162102280) (lf 1958111) (lf 1958111)) (node (lf 7852433461) (lf 122058407919676) (lf 7852433461) (lf 7852433461))) (node (node (lf 1812111379) (lf 131953475846196) (lf 1812111379) (lf 1812111379)) (node (lf 8781505959783715618958) (lf 806241099852414990) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 1144037465621446814) (lf 127552744914956) (lf 1144037465621446814) (lf 1144037465621446814)) (node (lf 9445872513900345000124) (lf 8781650099156684619868) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 837756402579759250) (lf 9150359765465805717532) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 3825639449) (lf 13288128563) (lf 3825639449) (lf 3825639449)) (node (lf 8121032807) (lf 84672327663636) (lf 8121032807) (lf 8121032807)) (lf 3260685)) (node (node (lf 105014166282383) (lf 8855464068462118993960) (lf 105014166282383) (lf 105014166282383)) (node (lf 8523341871) (lf 78074452492296) (lf 8523341871) (lf 8523341871)) (node (lf 70926084202601) (lf 8781641055673546145818) (lf 70926084202601) (lf 70926084202601)) (lf 3195211))) (node (node (node (lf 106501) (lf 131951865233436) (lf 106501) (lf 106501)) (node (lf 12416524425) (lf 806232303356608520) (lf 12416524425) (lf 12416524425)) (node (lf 134705007206549) (lf 7674512144379207122956) (lf 134705007206549) (lf 134705007206549)) (node (lf 2023655) (lf 122059079008326) (lf 2023655) (lf 2023655))) (node (node (lf 83418980840614172431630340) (lf 131955623329876) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 11216124835161333661736) (lf 12013699092) (lf 11216124835161333661736) (lf 11216124835161333661736)) (node (lf 123710025113761) (lf 7674539167076483022862) (lf 123710025113761) (lf 123710025113761)) (lf 2105473)) (node (node (lf 18143888187405) (lf 8265006121918684200988) (lf 18143888187405) (lf 18143888187405)) (node (lf 94905178124558541550665754) (lf 999913478498795600) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 136905372803301) (lf 8781541973183208931348) (lf 136905372803301) (lf 136905372803301)) (lf 3195163)) (node (node (lf 10625756967207516209176) (lf 9298113870836938735660) (lf 10625756967207516209176) (lf 10625756967207516209176)) (node (lf 70922862567473) (lf 6936669400828223897608) (lf 70922862567473) (lf 70922862567473)) (node (lf 141303419363565) (lf 8117504229121800667168) (lf 141303419363565) (lf 141303419363565)) (lf 3211615))) (node (node (node (lf 13355786375) (lf 138549069316126) (lf 13355786375) (lf 13355786375)) (node (lf 7315267629) (lf 1062947927477813256) (lf 7315267629) (lf 7315267629)) (node (lf 6376087579) (lf 87970325725196) (lf 6376087579) (lf 6376087579)) (node (lf 2056315) (lf 127557308317776) (lf 2056315) (lf 2056315))) (node (node (lf 10268893331) (lf 138554572243056) (lf 10268893331) (lf 10268893331)) (node (lf 434227) (lf 1112492472791433248) (lf 434227) (lf 434227)) (node (lf 7315693667) (lf 8781442890692871716878) (lf 7315693667) (lf 7315693667)) (lf 70926621089889)) (node (node (lf 103914386186389) (lf 9150611967044938924060) (lf 103914386186389) (lf 103914386186389)) (node (lf 68723839311925) (lf 16577839214) (lf 68723839311925) (lf 68723839311925)) (node (lf 68726792478821) (lf 6936696432321592819738) (lf 68726792478821) (lf 68726792478821)) (lf 3326251)) (node (node (lf 1368227) (lf 9150422825756193669166) (lf 1368227) (lf 1368227)) (node (lf 141300197695665) (lf 8707583853505326350344) (lf 141300197695665) (lf 141300197695665)) (node (lf 141303419117745) (lf 8781650066171335786528) (lf 141303419117745) (lf 141303419117745)) (lf 3162479))) (node (node (node (lf 147336437276676) (lf 125355869110316) (lf 147336437276676) (lf 147336437276676)) (node (lf 15906218125) (lf 1112492471449255948) (lf 15906218125) (lf 15906218125)) (node (lf 123160135106716) (lf 8781496932788888633356) (lf 123160135106716) (lf 123160135106716)) (node (lf 114852675792889672658419804) (lf 127558113624156) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 101715631349909) (lf 6346436651858344083484) (lf 101715631349909) (lf 101715631349909)) (node (lf 93696104730989123072213014) (lf 16577331248) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (node (lf 131407277777123) (lf 120955809267726) (lf 131407277777123) (lf 131407277777123)) (lf 141304224555201)) (node (node (lf 8117288054694580748428) (lf 9372026940224896368670) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 139101174472861) (lf 5682227753418909384712) (lf 139101174472861) (lf 139101174472861)) (node (lf 1957999) (lf 8117459189826991996954) (lf 1957999) (lf 1957999)) (lf 3522875)) (node (node (lf 1026919682631073954) (lf 9150449853951027707962) (lf 1026919682631073954) (lf 1026919682631073954)) (node (lf 7047094343) (lf 8560181037701221892104) (lf 7047094343) (lf 7047094343)) (node (lf 2023635) (lf 120958090969136) (lf 2023635) (lf 2023635)) (lf 3473785)))) (node (node (node (node (lf 1106053) (lf 125354526933016) (lf 1106053) (lf 1106053)) (node (lf 57727649128457) (lf 9298276029010826690656) (lf 57727649128457) (lf 57727649128457)) (node (lf 1712209) (lf 8707863076682223829000) (lf 1712209) (lf 1712209)) (node (lf 16712114357) (lf 140750105870396) (lf 16712114357) (lf 16712114357))) (node (node (lf 10403094675) (lf 125356808634426) (lf 10403094675) (lf 10403094675)) (node (lf 35737416622125) (lf 9529876494) (lf 35737416622125) (lf 35737416622125)) (node (lf 53332690051105) (lf 8191345237617185357836) (lf 53332690051105) (lf 53332690051105)) (node (lf 2089087) (lf 9445795942803289505896) (lf 2089087) (lf 2089087))) (node (node (lf 102265185853586) (lf 7822203199355556839452) (lf 102265185853586) (lf 102265185853586)) (node (lf 12953526453) (lf 990900775847247923) (lf 12953526453) (lf 12953526453)) (node (lf 7584161893) (lf 87970862596116) (lf 7584161893) (lf 7584161893)) (lf 3211535)) (node (node (lf 8191075032088930599054) (lf 9150666016837537234984) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 12953575583) (lf 8707502788712033533960) (lf 12953575583) (lf 12953575583)) (node (lf 62129856716849) (lf 7674638256163890004000) (lf 62129856716849) (lf 62129856716849)) (lf 3178833))) (node (node (node (lf 1122437) (lf 92369580261406) (lf 1122437) (lf 1122437)) (node (lf 128104984289417) (lf 891811141637423112) (lf 128104984289417) (lf 128104984289417)) (node (lf 134154714497172) (lf 8559955859918876213260) (lf 134154714497172) (lf 134154714497172)) (node (lf 113643749955258445950943288) (lf 140750776959046) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 99516339658901) (lf 125359358771296) (lf 99516339658901) (lf 99516339658901)) (node (lf 132504104607919) (lf 806241100657721370) (lf 132504104607919) (lf 132504104607919)) (node (lf 141302345375905) (lf 6493974567954688507918) (lf 141302345375905) (lf 141302345375905)) (lf 70927023841345)) (node (node (lf 51129505521677) (lf 8412670146501176623132) (lf 51129505521677) (lf 51129505521677)) (node (lf 855787295844221082) (lf 1071971072536854608) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 1080992019110461608) (lf 8191291198819703324692) (lf 1080992019110461608) (lf 1080992019110461608)) (lf 3490077)) (node (node (lf 123708011454623) (lf 9371954890327439704108) (lf 123708011454623) (lf 123708011454623)) (node (lf 96718788228421268019740704) (lf 8117261021547782684680) (lf 96718788228421268019740704) (lf 96718788228421268019740704)) (node (lf 132507192074449) (lf 9445669802431304302624) (lf 132507192074449) (lf 132507192074449)) (lf 3490145))) (node (node (node (lf 7305658333200028598407) (lf 102265856147496) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 33538393350157) (lf 1152996279987888136) (lf 33538393350157) (lf 33538393350157)) (node (lf 68725987057749) (lf 8781370831999322030092) (lf 68725987057749) (lf 68725987057749)) (node (lf 8523833435) (lf 8191345275000580702288) (lf 8523833435) (lf 8523833435))) (node (node (lf 10671546515) (lf 139654889193596) (lf 10671546515) (lf 10671546515)) (node (lf 1532083) (lf 12013797408) (lf 1532083) (lf 1532083)) (node (lf 130307766132963) (lf 108861181181966) (lf 130307766132963) (lf 130307766132963)) (lf 116061638510497148122693696)) (node (node (lf 121508719730843) (lf 9298239962830412316700) (lf 121508719730843) (lf 121508719730843)) (node (lf 95509714830349899516968988) (lf 1071977669606621276) (lf 95509714830349899516968988) (lf 95509714830349899516968988)) (node (lf 13429734148749317144620) (lf 8560009910810986151962) (lf 13429734148749317144620) (lf 13429734148749317144620)) (lf 3326257)) (node (node (lf 15369314467) (lf 9298023799943902789678) (lf 15369314467) (lf 15369314467)) (node (lf 9445602264933595545776) (lf 96766150443016) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 9445818464107209818288) (lf 7674737344151785357360) (lf 9445818464107209818288) (lf 9445818464107209818288)) (lf 3342703))) (node (node (node (lf 94568470126724) (lf 139649520484396) (lf 94568470126724) (lf 94568470126724)) (node (lf 3288719375) (lf 936847138179645452) (lf 3288719375) (lf 3288719375)) (node (lf 1826911) (lf 8560181039900245147660) (lf 1826911) (lf 1826911)) (node (lf 139105067180253) (lf 127558247841886) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 720660063086346376) (lf 8412471988117571960860) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 1515671) (lf 1062947930162167856) (lf 1515671) (lf 1515671)) (node (lf 9076870068535266394278) (lf 130851414065166) (lf 9076870068535266394278) (lf 9076870068535266394278)) (lf 141303419248833)) (node (node (lf 1302559) (lf 9150368779262130241576) (lf 1302559) (lf 1302559)) (node (lf 9298023808194401697964) (lf 7674476113383164837896) (lf 9298023808194401697964) (lf 9298023808194401697964)) (node (lf 69826438324271) (lf 8191291202118238208026) (lf 69826438324271) (lf 69826438324271)) (lf 3350935)) (node (node (lf 1026919682631073924) (lf 9150539925943575281722) (lf 1026919682631073924) (lf 1026919682631073924)) (node (lf 663561) (lf 114358336749576) (lf 663561) (lf 663561)) (node (lf 1859763) (lf 130853695766576) (lf 1859763) (lf 1859763)) (lf 3219847)))) (node (node (node (node (lf 1335431) (lf 94568469331996) (lf 1335431) (lf 1335431)) (node (lf 11879653543) (lf 9150666050922397696102) (lf 11879653543) (lf 11879653543)) (node (lf 14295916691) (lf 9445804897225986129928) (lf 14295916691) (lf 14295916691)) (node (lf 16443547829) (lf 114362497499206) (lf 16443547829) (lf 16443547829))) (node (node (lf 14161240211) (lf 138550948364346) (lf 14161240211) (lf 14161240211)) (node (lf 62126769446959) (lf 990890333842407438) (lf 62126769446959) (lf 62126769446959)) (node (lf 70925010313297) (lf 8781650055176219508748) (lf 70925010313297) (lf 70925010313297)) (lf 115457138711701987074490430)) (node (node (lf 33537319477275) (lf 8855247889082935050268) (lf 33537319477275) (lf 33537319477275)) (node (lf 12953526425) (lf 1044943977214443590) (lf 12953526425) (lf 12953526425)) (node (lf 7047258153) (lf 96766955749396) (lf 7047258153) (lf 7047258153)) (lf 3326223)) (node (node (lf 8191210140077751713934) (lf 9150368781461153497132) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 17114325179) (lf 6936642379230459625480) (lf 17114325179) (lf 17114325179)) (node (lf 70926084186161) (lf 8707655924293503942688) (lf 70926084186161) (lf 70926084186161)) (lf 3342673))) (node (node (node (lf 1105927) (lf 102265185058846) (lf 1105927) (lf 1105927)) (node (lf 1342104577880981538) (lf 936847137911209992) (lf 1342104577880981538) (lf 1342104577880981538)) (node (lf 1108007568553951430) (lf 7674539165976971395084) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 141303956283625) (lf 8560289158177139441734) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 117110136348821) (lf 139653010145376) (lf 117110136348821) (lf 117110136348821)) (node (lf 132504104607913) (lf 10335182874) (lf 132504104607913) (lf 132504104607913)) (node (lf 9445746397716005126304) (lf 8117288046444081840142) (lf 9445746397716005126304) (lf 9445746397716005126304)) (lf 70927023743073)) (node (node (lf 51131384569877) (lf 9371900838335818137628) (lf 51131384569877) (lf 51131384569877)) (node (lf 35738222026805) (lf 15570108467) (lf 35738222026805) (lf 35738222026805)) (node (lf 7449976939) (lf 127553281785876) (lf 7449976939) (lf 7449976939)) (lf 3326241)) (node (node (lf 123708011454617) (lf 9298276000423524368428) (lf 123708011454617) (lf 123708011454617)) (node (lf 106115691323553) (lf 8781343808202534502408) (lf 106115691323553) (lf 106115691323553)) (node (lf 132507057856721) (lf 129753110380576) (lf 132507057856721) (lf 132507057856721)) (lf 3408231))) (node (node (node (lf 92919001325701) (lf 126455112319016) (lf 92919001325701) (lf 92919001325701)) (node (lf 12685025453) (lf 806225706555179020) (lf 12685025453) (lf 12685025453)) (node (lf 12839492374438441861204) (lf 8117360102938608271372) (lf 12839492374438441861204) (lf 12839492374438441861204)) (node (lf 16980598971) (lf 9445723872015111913552) (lf 16980598971) (lf 16980598971))) (node (node (lf 18143619768341) (lf 7822203197156533583896) (lf 18143619768341) (lf 18143619768341)) (node (lf 11363716799950966136882) (lf 1044933530578911264) (lf 11363716799950966136882) (lf 11363716799950966136882)) (node (lf 15906709733) (lf 8781541969884674048014) (lf 15906709733) (lf 15906709733)) (lf 141304358969537)) (node (node (lf 103914654638221) (lf 9372080982320913285148) (lf 103914654638221) (lf 103914654638221)) (node (lf 103916399665325) (lf 1062977067421630568) (lf 103916399665325) (lf 103916399665325)) (node (lf 132507057823917) (lf 8191147086930162090010) (lf 132507057823917) (lf 132507057823917)) (lf 3473717)) (node (node (lf 11611218053) (lf 9150620984139798331438) (lf 11611218053) (lf 11611218053)) (node (lf 9445602263833815416992) (lf 8117414143935113560072) (lf 9445602263833815416992) (lf 9445602263833815416992)) (node (lf 111830139851395718072385586) (lf 8560181059691454447664) (lf 111830139851395718072385586) (lf 111830139851395718072385586)) (lf 3391859))) (node (node (node (lf 94568470126724) (lf 116559910174766) (lf 94568470126724) (lf 94568470126724)) (node (lf 7449468943) (lf 1112511163147206668) (lf 7449468943) (lf 7449468943)) (node (lf 69825498701855) (lf 114358605185036) (lf 69825498701855) (lf 69825498701855)) (node (lf 141304224653533) (lf 129757942218856) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 828750302635262088) (lf 9371702679952213475356) (lf 828750302635262088) (lf 828750302635262088)) (node (lf 1466519) (lf 12617932860) (lf 1466519) (lf 1466519)) (node (lf 1908841) (lf 8781641049076476379150) (lf 1908841) (lf 1908841)) (lf 3252619)) (node (node (lf 34636831121423) (lf 9297969753449839362088) (lf 34636831121423) (lf 34636831121423)) (node (lf 9298023808193998979228) (lf 8559919828922833928200) (lf 9298023808193998979228) (lf 9298023808193998979228)) (node (lf 13503584177088541573166) (lf 122056126218266) (lf 13503584177088541573166) (lf 13503584177088541573166)) (lf 3547567)) (node (node (lf 6912598055) (lf 9371954901322555981888) (lf 6912598055) (lf 6912598055)) (node (lf 22146793562) (lf 8781587002582412951560) (lf 22146793562) (lf 22146793562)) (node (lf 8389599349) (lf 8560289146082511536176) (lf 8389599349) (lf 8389599349)) (lf 3441021)))) (node (node (node (node (lf 872488965) (lf 105563585773596) (lf 872488965) (lf 872488965)) (node (lf 128104447402121) (lf 806221308240166920) (lf 128104447402121) (lf 128104447402121)) (node (lf 5704933397) (lf 8190993956846249820172) (lf 5704933397) (lf 5704933397)) (node (lf 974951) (lf 8707800060372300988486) (lf 974951) (lf 974951))) (node (node (lf 46732801187861) (lf 136352327729216) (lf 46732801187861) (lf 46732801187861)) (node (lf 11215908654132681343016) (lf 1153019920428040206) (lf 11215908654132681343016) (lf 11215908654132681343016)) (node (lf 12987084341976450695200) (lf 8191020979543525720078) (lf 12987084341976450695200) (lf 12987084341976450695200)) (lf 9445881521099734106302)) (node (node (lf 51129237069845) (lf 8855274910680699322396) (lf 51129237069845) (lf 51129237069845)) (node (lf 16711622809) (lf 13959299123) (lf 16711622809) (lf 16711622809)) (node (lf 8121032745) (lf 8707709960891962720276) (lf 8121032745) (lf 8121032745)) (lf 3277077)) (node (node (lf 10625612834976808796184) (lf 9150449846254446313516) (lf 10625612834976808796184) (lf 10625612834976808796184)) (node (lf 1581121) (lf 8117233999950018412552) (lf 1581121) (lf 1581121)) (node (lf 62129454063665) (lf 8560136014899087638560) (lf 62129454063665) (lf 62129454063665)) (lf 3244381))) (node (node (node (lf 4764852231) (lf 123155906297886) (lf 4764852231) (lf 4764852231)) (node (lf 1342130966965370914) (lf 9127780360) (lf 1342130966965370914) (lf 1342130966965370914)) (node (lf 6376104027) (lf 8559982881516640485388) (lf 6376104027) (lf 6376104027)) (node (lf 9445854497302812360888) (lf 8781695123058330501190) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 7822230218758660702340) (lf 138553766936676) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 1080969475564880044) (lf 1112510064575086618) (lf 1080969475564880044) (lf 1080969475564880044)) (node (lf 15504023779) (lf 7305703364793423233038) (lf 15504023779) (lf 15504023779)) (lf 70926889590881)) (node (node (lf 88521223397517) (lf 9150593952646429409308) (lf 88521223397517) (lf 88521223397517)) (node (lf 68723570860085) (lf 15839158380) (lf 68723570860085) (lf 68723570860085)) (node (lf 909419) (lf 8560280123490093989908) (lf 909419) (lf 909419)) (lf 3522857)) (node (node (lf 1008911880453062808) (lf 7084360467899201519662) (lf 1008911880453062808) (lf 1008911880453062808)) (node (lf 106115557105825) (lf 87970057289736) (lf 106115557105825) (lf 106115557105825)) (node (lf 132507057660081) (lf 8707854082677108604960) (lf 132507057660081) (lf 132507057660081)) (lf 3195245))) (node (node (node (lf 756688309476966532) (lf 102266124582956) (lf 756688309476966532) (lf 756688309476966532)) (node (lf 130304812916909) (lf 1112477078286237708) (lf 130304812916909) (lf 130304812916909)) (node (lf 12839492374438441811996) (lf 7305757406889440149516) (lf 12839492374438441811996) (lf 12839492374438441811996)) (node (lf 70926889492573) (lf 8707908152260916215888) (lf 70926889492573) (lf 70926889492573))) (node (node (lf 88520954929301) (lf 7895918118056491204636) (lf 88520954929301) (lf 88520954929301)) (node (lf 12685058197) (lf 846775148047990832) (lf 12685058197) (lf 12685058197)) (node (lf 1892455) (lf 8191291195521168441358) (lf 1892455) (lf 1892455)) (lf 141304224751841)) (node (node (lf 121506572181645) (lf 9371720695450234617886) (lf 121506572181645) (lf 121506572181645)) (node (lf 106115557138589) (lf 1112519965682810988) (lf 106115557138589) (lf 106115557138589)) (node (lf 1135039063399366828) (lf 8560136011600552755226) (lf 1135039063399366828) (lf 1135039063399366828)) (lf 3408183)) (node (node (lf 12148121733) (lf 8855301945472603127860) (lf 12148121733) (lf 12148121733)) (node (lf 126458200121478) (lf 7674737322161552801800) (lf 126458200121478) (lf 126458200121478)) (node (lf 2007251) (lf 8191291214212866113584) (lf 2007251) (lf 2007251)) (lf 3375481))) (node (node (node (lf 148437156880390) (lf 138550143057966) (lf 148437156880390) (lf 148437156880390)) (node (lf 855780697969049742) (lf 1112518859728715788) (lf 855780697969049742) (lf 855780697969049742)) (node (lf 12913288357932669026390) (lf 8781587004781436207116) (lf 12913288357932669026390) (lf 12913288357932669026390)) (node (lf 139104664395965) (lf 140753327095916) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 10404368998033204142098) (lf 7822194192156302082076) (lf 10404368998033204142098) (lf 10404368998033204142098)) (node (lf 1368215) (lf 1044938479656304700) (lf 1368215) (lf 1368215)) (node (lf 57731273498665) (lf 9445804900524521013262) (lf 57731273498665) (lf 57731273498665)) (lf 3227913)) (node (node (lf 88521357615255) (lf 9150449844055423057960) (lf 88521357615255) (lf 88521357615255)) (node (lf 4362592287) (lf 5903597689503081414664) (lf 4362592287) (lf 4362592287)) (node (lf 62129856946281) (lf 140747824168986) (lf 62129856946281) (lf 62129856946281)) (lf 3260741)) (node (node (lf 15503532199) (lf 9372026958916594040896) (lf 15503532199) (lf 15503532199)) (node (lf 1712271) (lf 127552476479496) (lf 1712271) (lf 1712271)) (node (lf 8389566565) (lf 8117459208518689669180) (lf 8389566565) (lf 8389566565)) (lf 3408255))))) (node (node (node (node (node (lf 155655) (lf 3309953) (lf 155655) (lf 155655)) (node (lf 15503515783) (lf 9150666047623862812768) (lf 15503515783) (lf 15503515783)) (node (lf 1826959) (lf 8707854069482969071624) (lf 1826959) (lf 1826959)) (node (lf 16980582645) (lf 127555966140476) (lf 16980582645) (lf 16980582645))) (node (node (lf 1812127763) (lf 105565599039546) (lf 1812127763) (lf 1812127763)) (node (lf 1071961176664227982) (lf 846775145766289422) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 1843297) (lf 129751768203276) (lf 1843297) (lf 1843297)) (node (lf 9445872513899808129212) (lf 9445732885811436437596) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 86871888846994) (lf 9297933718055750565916) (lf 86871888846994) (lf 86871888846994)) (node (lf 8120639541) (lf 13289021510) (lf 8120639541) (lf 8120639541)) (node (lf 66527500754985) (lf 8117261028144852451348) (lf 66527500754985) (lf 66527500754985)) (lf 3293453)) (node (node (lf 122608365609119) (lf 9150611973642008690728) (lf 122608365609119) (lf 122608365609119)) (node (lf 8523341855) (lf 8117206978352254140424) (lf 8523341855) (lf 8523341855)) (node (lf 62129856913457) (lf 8707863086577828479002) (lf 62129856913457) (lf 62129856913457)) (lf 3260747))) (node (node (node (lf 172037) (lf 136349911810076) (lf 172037) (lf 172037)) (node (lf 15637881001) (lf 806241099449761800) (lf 15637881001) (lf 15637881001)) (node (lf 134155184283858) (lf 81373255860236) (lf 134155184283858) (lf 134155184283858)) (node (lf 2023639) (lf 127556637229126) (lf 2023639) (lf 2023639))) (node (node (lf 83418980840616371454885892) (lf 138552693194836) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 106114751783085) (lf 990890334245060628) (lf 106114751783085) (lf 106114751783085)) (node (lf 141302345474257) (lf 84671925010446) (lf 141302345474257) (lf 141302345474257)) (lf 70927023841401)) (node (node (lf 33537319477269) (lf 8855301932278463594524) (lf 33537319477269) (lf 33537319477269)) (node (lf 105016045559963) (lf 1112511167710609488) (lf 105016045559963) (lf 105016045559963)) (node (lf 132506789388457) (lf 9445624759837960749076) (lf 132506789388457) (lf 132506789388457)) (lf 3277083)) (node (node (lf 123705863954589) (lf 8265105209906579554348) (lf 123705863954589) (lf 123705863954589)) (node (lf 70922862567457) (lf 7305604282303086018568) (lf 70922862567457) (lf 70922862567457)) (node (lf 132507192107217) (lf 8191291205416773091360) (lf 132507192107217) (lf 132507192107217)) (lf 3277151))) (node (node (node (lf 10134610055) (lf 139648580960286) (lf 10134610055) (lf 10134610055)) (node (lf 4094009357) (lf 1071931485487259656) (lf 4094009357) (lf 4094009357)) (node (lf 8255135771) (lf 8117288045344570212364) (lf 8255135771) (lf 8255135771)) (node (lf 8523849851) (lf 129756331606096) (lf 8523849851) (lf 8523849851))) (node (node (lf 10671562903) (lf 139654083887216) (lf 10671562903) (lf 10671562903)) (node (lf 483379) (lf 891811143248035872) (lf 483379) (lf 483379)) (node (lf 7315726437) (lf 7305757407988951777294) (lf 7315726437) (lf 7315726437)) (lf 70926621089857)) (node (node (lf 121506572230805) (lf 9298185919634883772444) (lf 121506572230805) (lf 121506572230805)) (node (lf 35738221912093) (lf 17181335680) (lf 35738221912093) (lf 35738221912093)) (node (lf 68727060930661) (lf 7674566195271317061658) (lf 68727060930661) (lf 68727060930661)) (lf 3178801)) (node (node (lf 1859747) (lf 9297996778346138517550) (lf 1859747) (lf 1859747)) (node (lf 141300197695649) (lf 8781370829800298774536) (lf 141300197695649) (lf 141300197695649)) (node (lf 9445818464107210014928) (lf 9445732852826087604256) (lf 9445818464107210014928) (lf 9445818464107210014928)) (lf 3211631))) (node (node (node (lf 147337511018500) (lf 131952938975276) (lf 147337511018500) (lf 147337511018500)) (node (lf 130304812884109) (lf 891789696731340812) (lf 130304812884109) (lf 130304812884109)) (node (lf 1135030266232471708) (lf 7674737324360576057356) (lf 1135030266232471708) (lf 1135030266232471708)) (node (lf 114852675792889672658419772) (lf 129757136912476) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 101715094446217) (lf 6862945485923151052828) (lf 101715094446217) (lf 101715094446217)) (node (lf 1515699) (lf 990890336124108848) (lf 1515699) (lf 1515699)) (node (lf 128108608643271) (lf 122055320911886) (lf 128108608643271) (lf 128108608643271)) (lf 141303956250849)) (node (node (lf 8117414157133615939732) (lf 6641611585233067819048) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 139100905971869) (lf 5903588682303826657288) (lf 139100905971869) (lf 139100905971869)) (node (lf 69826572574827) (lf 9445624763136495632410) (lf 69826572574827) (lf 69826572574827)) (lf 3178813)) (node (node (lf 1026915284316078212) (lf 9371810782835944980538) (lf 1026915284316078212) (lf 1026915284316078212)) (node (lf 5436399625) (lf 8707754990291166740488) (lf 5436399625) (lf 5436399625)) (node (lf 2023603) (lf 122057602613296) (lf 2023603) (lf 2023603)) (lf 3506553)))) (node (node (node (node (lf 1204357) (lf 139648178307096) (lf 1204357) (lf 1204357)) (node (lf 10920940896786848227366) (lf 8855473108646722584676) (lf 10920940896786848227366) (lf 10920940896786848227366)) (node (lf 184725470445649) (lf 8781650052977196253192) (lf 184725470445649) (lf 184725470445649)) (node (lf 16980549845) (lf 8707854098070271393852) (lf 16980549845) (lf 16980549845))) (node (node (lf 14161191059) (lf 126456320278586) (lf 14161191059) (lf 14161191059)) (node (lf 62125695688749) (lf 12013649934) (lf 62125695688749) (lf 62125695688749)) (node (lf 70925010329681) (lf 8560280119092047478796) (lf 70925010329681) (lf 70925010329681)) (lf 70927023726687)) (node (node (lf 1286173) (lf 8264925057125391384604) (lf 1286173) (lf 1286173)) (node (lf 12416622745) (lf 990900781685899334) (lf 12416622745) (lf 12416622745)) (node (lf 62129454227497) (lf 8560009907512451268628) (lf 62129454227497) (lf 62129454227497)) (lf 3244303)) (node (node (lf 8191210140627843104918) (lf 7084333445201925619756) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 17114341567) (lf 8781289765007005958152) (lf 17114341567) (lf 17114341567)) (node (lf 70926084186217) (lf 96767761055776) (lf 70926084186217) (lf 70926084186217)) (lf 3211601))) (node (node (node (lf 10000375941) (lf 94568603549726) (lf 10000375941) (lf 10000375941)) (node (lf 128105521160329) (lf 891787500996575240) (lf 128105521160329) (lf 128105521160329)) (node (lf 134155184283796) (lf 5903651734897633214476) (lf 134155184283796) (lf 134155184283796)) (node (lf 13872528070710259515448) (lf 8191345269503022563398) (lf 13872528070710259515448) (lf 13872528070710259515448))) (node (node (lf 117108525703317) (lf 131956428636256) (lf 117108525703317) (lf 117108525703317)) (node (lf 106114751766697) (lf 846775146571595802) (lf 106114751766697) (lf 106114751766697)) (node (lf 1153045214564942032) (lf 6936696425724523053070) (lf 1153045214564942032) (lf 1153045214564942032)) (lf 70927023808625)) (node (node (lf 51131384602653) (lf 8855392004271011168284) (lf 51131384602653) (lf 51131384602653)) (node (lf 1126004373065261234) (lf 14765416540) (lf 1126004373065261234) (lf 1126004373065261234)) (node (lf 1117020816129425576) (lf 8781587009179482718228) (lf 1117020816129425576) (lf 1117020816129425576)) (lf 3178785)) (node (node (lf 106113677893785) (lf 8486529189186280128556) (lf 106113677893785) (lf 106113677893785)) (node (lf 106115691421873) (lf 8191047997842755108872) (lf 106115691421873) (lf 106115691421873)) (node (lf 132507192074417) (lf 120957017227296) (lf 132507192074417) (lf 132507192074417)) (lf 3514795))) (node (node (node (lf 1122313) (lf 105564391079976) (lf 1122313) (lf 1122313)) (node (lf 59927477755949) (lf 1153019920025387016) (lf 59927477755949) (lf 59927477755949)) (node (lf 53332555767837) (lf 7305703363693911605260) (lf 53332555767837) (lf 53332555767837)) (node (lf 8523833403) (lf 8560280156475442823248) (lf 8523833403) (lf 8523833403))) (node (node (lf 14429642899) (lf 8264843990133075312664) (lf 14429642899) (lf 14429642899)) (node (lf 1466531) (lf 1112510064977739808) (lf 1466531) (lf 1466531)) (node (lf 15638241507) (lf 8117459183229922230286) (lf 15638241507) (lf 15638241507)) (lf 116061638510494949099438144)) (node (node (lf 88521223348365) (lf 9372026939125384740892) (lf 88521223348365) (lf 88521223348365)) (node (lf 106115557187765) (lf 1153042462899437660) (lf 106115557187765) (lf 106115557187765)) (node (lf 13429788193594314407980) (lf 7674638252865355120666) (lf 13429788193594314407980) (lf 13429788193594314407980)) (lf 3375413)) (node (node (lf 12148121763) (lf 8265096203806836424750) (lf 12148121763) (lf 12148121763)) (node (lf 9445602264933595545760) (lf 8781442887394336833544) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 9445818464106941382832) (lf 108863462883376) (lf 9445818464106941382832) (lf 9445818464106941382832)) (lf 3457393))) (node (node (node (lf 10470137988) (lf 98967723868206) (lf 10470137988) (lf 10470137988)) (node (lf 7449485359) (lf 12013633548) (lf 7449485359) (lf 7449485359)) (node (lf 69825498701915) (lf 8707754992490189996044) (lf 69825498701915) (lf 69825498701915)) (node (lf 139105067180221) (lf 129757271130206) (lf 139105067180221) (lf 139105067180221))) (node (node (lf 828750302635278484) (lf 8486258964412544385052) (lf 828750302635278484) (lf 828750302635278484)) (node (lf 2023609) (lf 1071955129416925232) (lf 2023609) (lf 2023609)) (node (lf 9076843046387410583718) (lf 140747018862606) (lf 9076843046387410583718) (lf 9076843046387410583718)) (lf 9482770506747171700928)) (node (node (lf 18144022454287) (lf 9297942731852075089960) (lf 18144022454287) (lf 18144022454287)) (node (lf 9298023808194401697948) (lf 76974940848136) (lf 9298023808194401697948) (lf 9298023808194401697948)) (node (lf 69826438291503) (lf 8560226083593100328986) (lf 69826438291503) (lf 69826438291503)) (lf 3375425)) (node (node (lf 1368103) (lf 8855446067257749012544) (lf 1368103) (lf 1368103)) (node (lf 860169) (lf 8191291192222633558024) (lf 860169) (lf 860169)) (node (lf 1728691) (lf 140749300564016) (lf 1728691) (lf 1728691)) (lf 3375485)))) (node (node (node (node (lf 1335443) (lf 95667980976156) (lf 1335443) (lf 1335443)) (node (lf 11342766217) (lf 9298276037806919712880) (lf 11342766217) (lf 11342766217)) (node (lf 14430134419) (lf 7305550241306580729868) (lf 14430134419) (lf 14430134419)) (node (lf 16443416757) (lf 8117504250012521594950) (lf 16443416757) (lf 16443416757))) (node (node (lf 7748434236364146507923) (lf 139650460008506) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 35737416605737) (lf 1044933529370951694) (lf 35737416605737) (lf 35737416605737)) (node (lf 53332555735073) (lf 7305577264003856629774) (lf 53332555735073) (lf 53332555735073)) (lf 141304358887647)) (node (node (lf 51129505521691) (lf 7822257242551085383708) (lf 51129505521691) (lf 51129505521691)) (node (lf 16711688377) (lf 1062958375723958342) (lf 16711688377) (lf 16711688377)) (node (lf 8121098345) (lf 8781442893991406600212) (lf 8121098345) (lf 8121098345)) (lf 3178773)) (node (node (lf 1318945) (lf 6862999537914772619308) (lf 1318945) (lf 1318945)) (node (lf 17114325167) (lf 7305577260705321746440) (lf 17114325167) (lf 17114325167)) (node (lf 62129722499121) (lf 8781442900588476366880) (lf 62129722499121) (lf 62129722499121)) (lf 3424599))) (node (node (node (lf 1006706695) (lf 105563719991326) (lf 1006706695) (lf 1006706695)) (node (lf 1342130966160048162) (lf 936823497270362120) (lf 1342130966160048162) (lf 1342130966160048162)) (node (lf 1108007568553951382) (lf 84671790792716) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 136905641238713) (lf 8707863110767084290118) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 6641530511650192507012) (lf 126459138850916) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 864788446912544936) (lf 12013748250) (lf 864788446912544936) (lf 864788446912544936)) (node (lf 1153045214564843680) (lf 8191075022739054264334) (lf 1153045214564843680) (lf 1153045214564843680)) (lf 70927023743041)) (node (node (lf 51131384569869) (lf 8265105201110486532124) (lf 51131384569869) (lf 51131384569869)) (node (lf 35738222026781) (lf 15570722920) (lf 35738222026781) (lf 35738222026781)) (node (lf 8255283307) (lf 129752305074196) (lf 8255283307) (lf 8255283307)) (lf 3375401)) (node (node (lf 864779649745649816) (lf 9372062976718496792620) (lf 864779649745649816) (lf 864779649745649816)) (node (lf 141300197744817) (lf 9445426594857286320136) (lf 141300197744817) (lf 141300197744817)) (node (lf 132507057856689) (lf 130852622024736) (lf 132507057856689) (lf 132507057856689)) (lf 3424615))) (node (node (node (lf 756688309476966532) (lf 131952670539816) (lf 756688309476966532) (lf 756688309476966532)) (node (lf 11879686285) (lf 806229005090111500) (lf 11879686285) (lf 11879686285)) (node (lf 12839366271999406669852) (lf 8191147079233580695564) (lf 12839366271999406669852) (lf 12839366271999406669852)) (node (lf 17114816699) (lf 8560289163674697580624) (lf 17114816699) (lf 17114816699))) (node (node (lf 18143619751945) (lf 6346391615862070296604) (lf 18143619751945) (lf 18143619751945)) (node (lf 93091568025198314593337364) (lf 1062947929088426016) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 16443580645) (lf 9445624756539425865742) (lf 16443580645) (lf 16443580645)) (lf 141304358904033)) (node (node (lf 121506840682637) (lf 7822176178857304195102) (lf 121506840682637) (lf 121506840682637)) (node (lf 139100906021045) (lf 1071984266676387944) (lf 139100906021045) (lf 139100906021045)) (node (lf 139104396091565) (lf 8781442897289941483546) (lf 139104396091565) (lf 139104396091565)) (lf 3506485)) (node (node (lf 15369347241) (lf 9298194936729743179822) (lf 15369347241) (lf 15369347241)) (node (lf 827477) (lf 8191201120230085984264) (lf 827477) (lf 827477)) (node (lf 2023669) (lf 8781541988576371720240) (lf 2023669) (lf 2023669)) (lf 3473779))) (node (node (node (lf 1171471) (lf 123156980039726) (lf 1171471) (lf 1171471)) (node (lf 131403519221927) (lf 1044933529236733964) (lf 131403519221927) (lf 131403519221927)) (node (lf 69825364451415) (lf 8117504218126684389388) (lf 69825364451415) (lf 69825364451415)) (node (lf 141304224653501) (lf 130857453863016) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 1269787) (lf 6420241642551826022428) (lf 1269787) (lf 1269787)) (node (lf 1564839) (lf 16577429564) (lf 1564839) (lf 1564839)) (node (lf 62129454243941) (lf 8560289127390813863950) (lf 62129454243941) (lf 62129454243941)) (lf 3318163)) (node (node (lf 52229017165839) (lf 7084387486198430908456) (lf 52229017165839) (lf 52229017165839)) (node (lf 1564735) (lf 8781280757807751200776) (lf 1564735) (lf 1564735)) (node (lf 13503584177088541540398) (lf 127553684439066) (lf 13503584177088541540398) (lf 13503584177088541540398)) (lf 3178821)) (node (node (lf 11342766243) (lf 9371981922920320254016) (lf 11342766243) (lf 11342766243)) (node (lf 1712327) (lf 9445669789237164769288) (lf 1712327) (lf 1712327)) (node (lf 8121131109) (lf 8781650074967428808752) (lf 8121131109) (lf 8121131109)) (lf 3539325)))) (node (node (node (node (lf 1409359877) (lf 116558702215196) (lf 1409359877) (lf 1409359877)) (node (lf 12416589993) (lf 806222407751811080) (lf 12416589993) (lf 12416589993)) (node (lf 6241820693) (lf 8781289767206029213708) (lf 6241820693) (lf 6241820693)) (node (lf 974935) (lf 8781587036667273412678) (lf 974935) (lf 974935))) (node (node (lf 83417800140907063963435012) (lf 138551351017536) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 91882494649641645491191848) (lf 806229005626982420) (lf 91882494649641645491191848) (lf 91882494649641645491191848)) (node (lf 12987084341976316379168) (lf 8781316789903305113614) (lf 12987084341976316379168) (lf 12987084341976316379168)) (lf 9445881521099733975230)) (node (node (lf 33537051025421) (lf 9150422815860589019164) (lf 33537051025421) (lf 33537051025421)) (node (lf 1531963) (lf 13960110160) (lf 1531963) (lf 1531963)) (node (lf 132506789404901) (lf 7674737328758622568468) (lf 132506789404901) (lf 132506789404901)) (lf 3326229)) (node (node (lf 10625756950164884652056) (lf 9298023798844391161900) (lf 10625756950164884652056) (lf 10625756950164884652056)) (node (lf 70922862583857) (lf 8559955857719852957704) (lf 70922862583857) (lf 70922862583857)) (node (lf 70926083956785) (lf 8781496943784004911136) (lf 70926083956785) (lf 70926083956785)) (lf 3277149))) (node (node (node (lf 9597689991) (lf 125354929586206) (lf 9597689991) (lf 9597689991)) (node (lf 1417261) (lf 990890333439754248) (lf 1417261) (lf 1417261)) (node (lf 6241869851) (lf 6493974566855176880140) (lf 6241869851) (lf 6241869851)) (node (lf 1153058410315284664) (lf 9445804931310846591046) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 7822230220957683957892) (lf 139653278580836) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 1080969475564880040) (lf 1112511164086730778) (lf 1080969475564880040) (lf 1080969475564880040)) (node (lf 15504007331) (lf 7674638246268285353998) (lf 15504007331) (lf 15504007331)) (lf 70926889590849)) (node (node (lf 103914654638235) (lf 9298167905236374257692) (lf 103914654638235) (lf 103914654638235)) (node (lf 33539064438813) (lf 16577822828) (lf 33539064438813) (lf 33539064438813)) (node (lf 1941613) (lf 8707854076080038838292) (lf 1941613) (lf 1941613)) (lf 3162411)) (node (node (lf 1335331) (lf 9150395804158429397038) (lf 1335331) (lf 1335331)) (node (lf 141300197728433) (lf 8117288043145546956808) (lf 141300197728433) (lf 141300197728433)) (node (lf 141303419314385) (lf 8781641058972081029152) (lf 141303419314385) (lf 141303419314385)) (lf 3244397))) (node (node (node (lf 92369178402950) (lf 105564659515436) (lf 92369178402950) (lf 92369178402950)) (node (lf 130304007577741) (lf 806241099718197260) (lf 130304007577741) (lf 130304007577741)) (node (lf 139103322218709) (lf 103363488743436) (lf 139103322218709) (lf 139103322218709)) (node (lf 70926889492541) (lf 8781695128555888640080) (lf 70926889492541) (lf 70926889492541))) (node (node (lf 84122774184073) (lf 8264852999531353325596) (lf 84122774184073) (lf 84122774184073)) (node (lf 16443154581) (lf 891811144321777712) (lf 16443154581) (lf 16443154581)) (node (lf 61029942616135) (lf 8560226076996030562318) (lf 61029942616135) (lf 61029942616135)) (lf 141304224751809)) (node (node (lf 121508719730837) (lf 8855301933377975222302) (lf 121508719730837) (lf 121508719730837)) (node (lf 139101174472885) (lf 1153051258992459884) (lf 139101174472885) (lf 139101174472885)) (node (lf 131957302001836) (lf 8781496940485470027802) (lf 131957302001836) (lf 131957302001836)) (lf 3424567)) (node (node (lf 15369412781) (lf 9150449850652492824628) (lf 15369412781) (lf 15369412781)) (node (lf 663623) (lf 108860778528776) (lf 663623) (lf 663623)) (node (lf 2007219) (lf 8560226095687728234544) (lf 2007219) (lf 2007219)) (lf 3408249))) (node (node (node (lf 148437157003279) (lf 139649654702126) (lf 148437157003279) (lf 148437157003279)) (node (lf 1071961176731410598) (lf 1071955127001006092) (lf 1071961176731410598) (lf 1071961176731410598)) (node (lf 12913153249393756520478) (lf 9445669791436188024844) (lf 12913153249393756520478) (lf 12913153249393756520478)) (node (lf 139104127525053) (lf 140753461313646) (lf 139104127525053) (lf 139104127525053))) (node (node (lf 10404369013426501156891) (lf 8264916049926136627228) (lf 10404369013426501156891) (lf 10404369013426501156891)) (node (lf 2023591) (lf 1112516663926652988) (lf 2023591) (lf 2023591)) (node (lf 66528037642343) (lf 6936669407425293664276) (lf 66528037642343) (lf 66528037642343)) (lf 3178765)) (node (node (lf 88521357615247) (lf 9298023796645367906344) (lf 88521357615247) (lf 88521357615247)) (node (lf 8523358271) (lf 6936615357632695353352) (lf 8523358271) (lf 8523358271)) (node (lf 70926084202605) (lf 8191345245313766752282) (lf 70926084202605) (lf 70926084202605)) (lf 3293509)) (node (node (lf 11745419427) (lf 9298276011418640646208) (lf 11745419427) (lf 11745419427)) (node (lf 1827015) (lf 129751499767816) (lf 1827015) (lf 1827015)) (node (lf 8389566549) (lf 8781541995173441486908) (lf 8389566549) (lf 8389566549)) (lf 3441023))))))
set_option maxRecDepth 524288 in
private def p25494 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x190231ec6210c7918ee310863a8d43188c350409785a2025a170c2cb05c113be31284ee89e7189427944eb8c4a13aa10dc627043510d631384348877189c21d44ed8bce13b225fc529097d1f2620d84648f4f1f243d34f0b82320214785806a81cb0c0407282db016d1f2e3d487ca9f331a3c2ba4f8f81c63e3a7cbc3c31f2701047c94f95876a09ec15f4f9380860c027c7cf8f01713e4629a85749f1f004c02b4f7182ae25ea6a3c78f0e020192030c22d00bf017c006806083db198c22c41e5844e0c02008c1ed00220792117c22f0601346e68d812b1ee1346e621811f1a8d1ca637b87288e4b1fb4392479b9a361e6a6cdc5330a6212f42794d458c6a1bca620cd45188230c408b8c609a8b3514089812d1ab535166cd81211a891c063f687009f1b2be457d83009f170ea4706479f8f3e1f243be4f899f1232340918c3a9f13047c09b8d7e9f0305fc7a34f6b8cc6153a7b1cec90545352e1c68f810325311e18a8f6b01d530e61d18f62985f30bc0958115025e30e2617cc47026e048c6174c47988e047c6a54f878cc2399a7c2c8a111321ac444e4f83893211627c0c2ed07953dfe0028236833b1ccc0ce4f7d87460a8a7bdc00f002e079a3a6c76d0e993de6080800b04751f563ea85d49eef00540f34f75802a078a7b9c6ed12053dc608a8c349edf115c7b6cf4d0f1d1ef63de87ed0f1d1c663f687189ed70be41e54ee1818e3b823edce8f00d51c6e3ed871a8f2f1f8c3cb432f859a0cba391c7230fd61cba7b4c03f0052016a7b3c7950e6b1db439a4f65874606827b1c26910bd3d860a984649ebf055c7a94f5d805a03a411280609eb71954197497b805201ba3b4c7ed0ed125d64bd833512e93d6624584589eaf038c02c4f5584d2219a7a9c03100dd3b7611f8edc98df093c1268c6e8e131db43844f51823e01a2399c7c90e653d3e3a482a29e9b1fb43cd47b78f6e1f8c3ff44398c4e10e27a5cebd08b13d2609784589e8f02340834f4582ae01ba7a1c01d00cd3d063a5879289db0bcc2f684ec9e7f0b4c0f447278f921c9a79ecf3700cd3cee3318253026e153c7478068878f0ee41e383009e730b4416780189e6f3a3c2a74f359cc6125c6d84ecd803a08347664f338cb6153a3a5c7a90e953cc61ef8e2c9e5f08bc073805c9ddb008c09280648f83008c0358e8f0a9910de3d487c0819f033c21b469f8c460e5477643598c461a7a1aac3590caa1a0a196c2cd06aa0b841968033039e3cb604680189e57191c30d86a90ad61a42794c2cb015a0c3c1704f23859a3c8a0cac2ed05d20652793c4a108d11e2e3c583f49e4b1c243b687949e470e4c19647f9871e0f3231fc6210c7d1bf63ed86fc8fa31f443fc4f218e1a3c7e3f687bc9d5f18847574f1d849637aa78dc31d1d5d3c661c786d907a50c9616380f906493c5e16383249e2b0bb4174818a8edf1dbc3fdc7fb0ff13c4e310831b0c793c46222817b01f93c3e17c83d28ef31fb43bc4f0d8cfe11a2785c0fd1e133a5437f4f078e121db43c04f058f461fac3c647538fc61d4a3b1c7fb0ec53bae6ef83df1ba907e61c581f8899b13342f842a98c420c6c77541f983f20aa413e4f038c4214a431e4f018c423baa77ac619060e3bd277fc1f9050d3bf626b81e88eb304d461c46f98df21d6216bc2c505ad3bee31186530d353be6165835f061a184417047d18ff61f7239dc7d10e751f863f187e08fcb1cec3e887e49def15540f44ef58c620b540c8c7510fbd06360c682f903213bce0cf8ef18e02346e3f6873099ff33fc0908d1a9ddf184434247b98fa21ee23e9c6210c1a0c4431e46fb8df61f4c2ea47218e421d463f987509ddb195c34f475b8df61d6c17247738ee61ce63f187388f671fec3d94eeb8c0e18f23e7c7d10f9d3b4e2f58300945b09dc1804a1987be28b2141c24b0a72153a140c28105ee0a0a50bc15303791c763e4871c8d170b3419785e106011a1e34585d90d0d0cc61668655066112fe31086091da50f56166832c81eb189410084bf09d903b607a82ed01d90f461ea82e907a127e64fc8a170d5a2862774c61309b50c6618c82309dcf03cc0788ee5829e3b8e017806e830f03cc0c383009dc30c540d480f2878b0f141db83009dbf099476ec03100e13b6e3df877b8fb61dea76cc31304623b5e17b83cc9dab00bc0ae806e8c870c5c321442f8c420c6c32144298852177421744f18bb217a421341fd83fa13c2769c31b0c813b4610284bd09d93b3e304863a9d9b019c765c2a11d931c043f687489d8f1644762473f8fd61cfa762c4c70a993b0e12b80709d8304dc331806908b23afe3828ebd8f921e7a3a1c03d00f51bde37b87429d77038c05b46f58dea1dea748ce91046d1d063f687409d7300f475bc27300f93ad603e8e919d221d02759c3f909653ac629e826f046d3abe303863e9d5b00540088eab845a016a37ac6f50e06019a754c0150022016a753c5830a993a9629c854c9d470e2c1434ea18442016a74fc03d00f93a76114805a9d3700940334e998dfe1c2e3f5870a9d2f03841804e958fd61c8a749c7251d231fb43864e8f8f821ea438347ad889a17fc334450f8f5e1eb20edc62503fa0c020e6c1cd03b6006227bc315035e03ba115c22b142a143c4c5422b89ee13f44c6421b819610da0eac22b04360c020e4c1c903aa0062315c6190c55) (q (ReplayFast.packedGroup 6 0x1f143fe421386f60a440f88212810300f4040451b8bf6414228bc7630fdd140628085170a36262a86dc033016d4366042811b21af40347498f10a1ab435486b851b0a1a261a86bd0d5131a145450950d58a2e14742888984a1a714d43b050d18b2e103a867c0371f9b3f3437f50cd84a2160c2a750cb8fd603f2864c133214e431e75f8456a18b0e8c14e50c3887a1e127ebc24504da0a8c3a487470e821c2c7eb905ca183044c1288068a17f00948464f4b9e960fd285ec029209542ee3478480a173058485bc25b00e542d6007806e9e6f3cdc03542bd877a0af2859c141020d42c6331845a9fa310fc7e850af8e561e82856c3230f161d1411c50ab9e4a103a7e4cfc9020d42a629c823aa14f008c0998064a14b0484822c02500c915162a283d88e2f035c088808501421c5c385904484270c24109469b8d421a6c17485d90c7d1dce2fb862a875b0f7c1f18bec83ff006479c81ff0601084e10987730759428e1c28690a14309bc11c509f8c8e1a4284ec6ad06fe0eaa84dc5d70bca10b2329c3671e51036e04d80da86b3194c1ac4f59887a3d62835c17b088a41ac03d50998cb6158284bc7610f76153a761c0311d851d5639d8754a09b41347a3509582821192849c02f02ba01d2848c1431e8d423e00e908d825a0192845c43f20c542261fa8ebd08a9421e09d81831e8d14ae310852aa10b3be40085009844609641604f3f8cea4022052cf3f0149420e74c87b8a1031c543ca507f9e3e153283ece8f00cd41ee21f8784a0f3008c03350778e161d1a83ac17700fd41ce136870b0e7e3adc838c00920b941be18780eea0db130c79f40798dee1c4c03c4fbf848a3efa835c7150f1541a611282170392022c18050679fca0402763c2451d8d4156392874120aa03f2832c539048a153421b8782a0c714e43b050618502243282fc27300fd417629c8245046d416e13690598a7208da80cc10b2032041a82bc22903d141560058236a0a7052c0375051860e18b2827c2751d3d195e0429034872b195c1ca869ca09b0e4c085504b84be01c238fc71f0f15412675e83f4a08f1c3478f8ea6a08b05bc7954ea78a6a3a9a117c21d045d3b1e29c8ec6a08711143b05041861e0b8281fc71f0f4140f6016803f1d413f7e2468fdea077051c81cc08d021540de0e880188bab3c5c3b285d4a06b05c422280fc9f9710fc0b78fcb01f940ce0738f92a06300540f4502f833e40b63998710a05700b402c502980960c02813c16f00f5409604280a0a04705dc03d502187260cba80fc03d02de044c80ec07b1d32019280dc67b084a11aa80cc3930ed9405e18780f2a02b099403950139e0e3e82808c2732019030630680c08f5f05ec3d7500fa00e3a7a7e9c02d1fa540360bd807e8397072c00c500b816e185c05c5009895611a2803c70d0e02019a802c08502323c42801c1e303ce13641705001848614f47a18fff8e121e2a7fec53d0ec13fee28888f08f631e143d244e7838e139c26040c1862218fa05dc0c1001e02ea265c7b50f62132a7fcc17b00f53fde37f870b1fd13fd620f80a09fe73a6474f4ff18cea156a3ebc7070dfe1bdc38587d69fdf002403e4fed9fd21c3438080689fcf3f9c2ad4feb8dfe01aa269c3950cae1a8a266c4d309993fa61368e9e8f7309d440342e58f720b927f3c65b08b53f9639383f49fc7130c2af4fe18b46157a7efc43d08ad3a5e0748e968f031e047eec70900c93f6e0e282869fb316dc26a855e9faf002403c4fd58062095c0364fd38452015a76dc0271db53f46042811d01f93f3e06680d100313f36385807a9f971c9c388807a9f930604085832f0eda17a42ec842d08d53a4674880808a8b151422d4fc7808a00627e2c65d0b2a153a7e1c26d1f821c3403e4fc18a721e127dfc26d1d6a1fc27decfb5046d3eee3cc84569f733e4c02b4edb8a9a3b6c7d04fb78502205a7dac7450f153ece01b8eb69deb071c77a4fb182763d1a7d7c4dd0a593eb611682be9f5710f43c54fa9838a00627d3c133004601aa7d2c54f1f470fcc22c44e9827613a27d0c41f07b1039601980e49f3f011402d4f9d8ebe1ffa7cdc43d0ec13e5e21f87609f0300b411080569eb70ed47cb4f2f803a0192795c03700f53c2e1288f429deb133c272c4e50981201e01b807c89d3023405c420989d208223f9c067000201f23f8c53904da08e23f6c17b1e221fae003807a8fc714d413985748fb31c2c03e47d780fa002411b4187818e061a3d7c0231e1518ce2fd8ef48c5f00ac79744e38c3a138a270c61d09c1186630c862e8c631864319462d8c3218b230fc6190c6110ce30f84328d27186c34946958c361a52348c61b0d210b5616282d485b30b1416c477582763e023b6c2cd1eb51d963ba87648e7b1dd439e475f8fc61d7a3a2c76d0e891cae3b6872a8e3f1db438f47158eda1c523c2c7ed0f091cb63d7872c8fab1fcc3ea47c58fe61fc23d8c7f30f611ea63d488068ed71ea43b547618fd61d823d1c7eb0f891e263f587a28bab1f642ea47878fae17521fac78707e91e163c283f48f071e241fa47618f060fd2172c76105c91d7e3af82e48ebb1d741724f1b827a01ba781c6211e35105e1c28f2a819f105c067431b86363c0a767c6211d9d190e31086429da3189476841fd8c4a07f234dc6230d351a8e31186a28d3b188c34e46418c42) (ReplayFast.packedGroup 6 0x36fa8a4c025023e0c8c8a4806aa41710fc21e8bae9b8f097433f855c97932f1c2c48bc89b77122424a8dc69a1f36ec0998d0ea41309748bd5207980216246014d6f9cbe35bc29e9042a40b39141f78bec9ffb10f47fe52038b6e443a900c43f087a35b28ffc44502e203fa8fec3d708b947ee16882cd0215033606680c721b53a1e248849b1d0d47e61128056a3ef02340a2803305ba02fa8fac03f1ead47ce248840ea3e33c9489040e58302012c07251efa1560192295c6250a5547b633f81591e4d47ae34788c6a3d3130c32d855ca3570b7400842398d5608e2896c25322593f2e08b8fca8d3f3bec34f5177848245da3d7c4450f5d23e608c88f88fc7160c3f14191860e06428a3c43f228d43b601390ec8e2f007c38b4f5184a63d428cec5b720113e8612c8fd88fe309143f84633804e3e82162c2c50c65463e1c691aaa26f0c1c8ce5129805a44da3a7c37f0e9d0e0e1c1918e89fb13f489451e78dba3c0a329c6110ca5033e31380ce8637182418d51e5858e0b2429e823aa3c719fc2b151e18d1e477e46588a10d7e23328eec3bd05813a760168e9ca3b701142ed51498e0e14f48a451d98b6e08b402f82bb058210443b8838b21f21b942b051d7818e064a8eac14108d1474e1d482a2a3a30e2c14251b98cfe46e28e7c5830ae5473613a807ea39708a402f456d8ada12028e4c6ff0f1212028e3c56b09013c1621e84890ad215b48978f050901471620d84e8a387098c2af51c182da3ec2274c02b01c613a28cbc02d232d1dc603085c3045a1dc420851bf8942119289dc0332275404e0129013214d46f624a840ea377051c7a351b9829a11aa09fc13f064e060408251b784ce01c27c0c43d21913d5e0158f569d43038c7c045db805a3a82279c63f0bb61824279852ca36b0c7431f4f8f80563e3a838c78d0e161e3c3a0826d20e244d28d9c0ab003146c601b9022a35f10f422c46fb888219a637d87ef0cd1195e0888656a04b044481251ad805e01d221ac5c30821104e20984349e2309cc78851ab835243e20c8d19d0322146a833c3230a7a419a8d4c08d0209012e0258fa88d3f1a8434f838f06e1469e3258668a34b17f432585470ccd468e08c811d192131066178c40a083185c0599040a3430c2c3164631861614643185185870646128cfc7f50fc218628cec5fb05a9466e36f83171d5d466605680ee82c702b40b151978442079a3b8c1b505810e5e1cb86a08e9f1ab437cc6470d250eae8678f2e8473191c1bf874f0ea21be43fd87710fee1a4c1d5848d0cd1040639f8e95047208d41f9800b020146563e287dea32719e4234519185fa0a1a8c7c64f0d2546360bb8d74a317090c1238dc8a3130fac6f4518787de37a28c2c64f08ea1a4a320c60d0c811d7e01c803b0ebd460e1c683ce86230c441704641862219028c0d1811a9204846d75181822604b46b947398e72083a8bfc39107a945f68be8cb302e2339a8bec17b02de36c28bdc67f0ac145e60ac8f0c9fdb090c7f647f9823a30da36ac3170daa1fe23d5c7150f553c460bd8f111d2602028bbc43f0646451c39490a0a2eb01fc83b82a28d9b0e9433086cca2e704b40345171805244fa8b7c2a106120a8a8b6c16122b545ae0a58074a2d3093409b80688cfb19f42f8516782863b8a8b0cfb304e645828b2c26d22c744d48b0d0770541456e018915aa2bf125c207515d80620984038515b84c201d28a5c3a52295428629e90a0a2ab455403e51598a7a3e5a8abcf6d08b105ce01c817300f53dde0068f76a2ab1c4c3e58574a2a71ae42ba51518a3a2152275c4bd09d5453e0148070a29b09cc7658068a29719841a551498dee08ea8a3c323024604028a2c14b12f5450e0b781a10e5e1c2c03f5141812205f4083513f82aa01b289ec12f1ec944ee16e81e2a27305441e08374a26f085c0e281e2a26b09b403e513384420b0226cc4d909a217c2898d0ab214d44be244840ea25b198c29a8f36a2570c3c05980f0a25307cc893c4bb09c544962c0840ea24719fc254815908d144861218066a23f1ffc3494fe189aa09947f0511d8a72092419183f50f061c9c37b8101001642a288dc26700e5446621f811701f907b6097848d087a07b288bc2450b2e14e420791158f7a1532889c25100cd1f2608787c8a2231dfc21b854aa21f13542ae510d825a3f7622c8fdd0f41442e7848064a05319dc2ae40db860a036a024c049205144260a58464a20f1fb437f50e387ee438a882c5c30a65440e107861f8fca187a880c32f0215063e1c6818f05da0f3a87fd0fb1c8d43f60899044a1f70fb45ff50f9862a0f3a87bc2f905d203ca818c00d206140860859021020d43d600b81e8a1e740c402b50f184e60a82877c17b1e5543b60988064a1d7207c1eb8822a0a3228c1eb88ac9c27055c03944838bf218621ccc48307321a824cdc16100e92666442889b066a22424cbc24b048e384a47cc08500464144080434985960d244cb8999068623e24cbc349067a0cec4834349859a0b2c4cd8997069223ea86fc2cd0596437a874ce2907be391a6a2c6731a89439e0ac8370a1cb0f8c1f68e14a1c738a4064c3e317fd031606480c5003143861f583ed1481214e42985191171437e0ac83c10cf20dba3f6ce950e161fb286ec5a50ac1427e01681e8a0a31c9c382806a8ffb191c84f866906f7))) (q (ReplayFast.packedGroup 6 0xafc14382fb1b36030477e863ea5db197c46252eb8afe14d497352e981c60182973c65f02623cda972c57f20714b8623284690c1e1a0c2f4842ca35709548d540e580663ec404680e4a56b197c08f8f36a4cb0ef495a5221a442499497083eb25aa4b8e8ed92dca5c34b5496fd1db244f489c96ece4507c2385296dc02d0442016c02292c4a5b3420c7a15221a442499496c507d804a41f2762d07d1d894b5e96b81bca5b34b549024a2d9f2a28b296bc0c703754b562e284aca443499491052d384ea4afa968c5391d894b3e1f58ce8a59b390420f8d28a59714d42c0854ea59314d42c0854ca58f09d43ebc7d700cd499611185c1079249940168fad226612b47cf826b047e4b04962ccd925870f7c6665265849649941e482230b820afc13592c1804a4afe03392bd8e0e1bfc37b870b1fdd49969328b849fdf3fbc82c4a1781c6285a95ac255058144b609b912ca4cb499495e824b25694af61f6926519b14ad695a92bb8802439295ac02500ce1bfc1f6870b0f723922080c323023e04047f552658b8212b62568410a47f02149324f838496019a2a2c0250266107c76d85451f4d186e096861a8c3b044c0b8923e8a8b0fcc3828ebd0e061dec2a2461b8cba3e0a2b8c61b0c3a15c2950c14d08d149061f08e76a35f2e8c20f8c089cbb0b7472e427184e237641ef92a084e346bc1389240a35f09c42018e1507c24ae472240a5801606fc05250af8e96132a14fc48d235d09c695a84f5053e0fb41ef8409215e165c95c840304e14ae601f8e9ca56f0c8c08052b587d60f7c2018e26a5670b4c00852b187d639d2957c5350afa3b12925c141021142c620f843d21610d4e1c483530ed9474e0a9846681430f5c0504d8582823612893c1330cba3cda885d24b0e0d1ed6089910b0f6940d60e38018817b0b2c05e4f918b2a474a29dc53b08861d823dac113206919263e8869084e3009488987010f1e1c1c3e584370dfe09445178a2b17d2103c29a90d31d4e153c32484c9098a101c5f1846f08823e442b887d504e21ed48934ecb9d96444a956c15908cd4aae1868300a483100c92052a78802490294ec031227d0a7e953929d053e4aac6b4929fa53e3c6a953d2ab00624a746ec8409253a0a7c955913f1c024ab47a292af087e048c95352af9ca614d4127832321421bdc3c18445080e3932956d29d1c8d4aae94e8c74a553023c21352a7a23a3802952c32321414a7614f929d24614a862018dcea53b00c41f683df080e102478d8f45215e4a8401f8f57080638947118e2b1ac63484244926b0f324a72857c40321d13f4694e90af1fa14a8e29a8572a543100c5ef529f801e05fc09e8106a53b10fc20f811d08ad44fe130913ea507093c21f9282a537189c3118484a533074c05d422f845e3a5c02f52978f0a1f1a94ac17f21654a4e820865308c547e682082e10c22119a074c02d01d247e2948c43f22394a3e1c5827ea51b14d47cd5277822a49dc391c72324894a2e06b8d28a513005c86d52878a6a1e12942c6ed07a14a0e3318f68a503226c463927f871e1a82799c14b00ea3ccc235527d9f821e3a919c539049248ca93dc171088a120293cc11524ef0c8c8ff52759b5e198c6cc4f33847e3cca260c1c7098149ce32d92718a7209142a744cb8746132a937c26f1fbd497e018925ea4db12245e050398a6a153a7d2c24f0cc604bc7d244cb84de090415144bb828640e216dc4bb09961382073c0e705b549ae21f90d2a4d31cfc82e526784de21e2932c44520cd498e1a28190a4c30b2c16781e8a4bf098492b525d892e37c292dc4df0b21496629e8572a4af056c036525585960b3c2ef85ed09b607a2045c02b01be022c05c52538b3e474a928c225042e0c02927c4250be149360a2810a85b70b6c86d4f7d849e3df2922c1712489492e3e58590a49310fc091911ca48f167473a4f3589223cd27efc2411fbd164629e8590a45f00b4112922ea48b04547b24ff5822e008406b80851fe9490e1278f6aa467197c2a74ea5848a3a9214fc40324660a7c920d0e5075a2f7284bc1a50f3611727b4c5350b06425a048c0c70122041a14fc29f1ed248cc63a523f8752124c0d0523d8f3207b291dcf9b1f7710f42468129083e3eea91cc43f22be0866869878c83cb08640f252378122043291ac3df18d148ce1ef83ed08062f7c14f92311ed308a47b4523187be100c634522f85b6078a916c241022a0c8c850872923fd11fe0b8844508fd48ae2228fe50cad419678f87489fbf0e8c08a8323054604043a34eeb87460c8c4e14da9825236a272ec08d028a436a6d4c41f1fbd35be0a581089ac30b74077459184de15ca14fc403080e1024914922517e23da44bd820b053e0f846e68e1d1c3216442639065088a10f46b0814b1c2d0a7e5f8802900e208fc7758da91cba395c72f853904de160c6b78747053e0e8c8ae8e009adf3e6c6b7814b1c9d48a61f5922787be389a70dc38d07952fc65f883e107de2f725f8ce1b07c62fc2912cc7b07c2319a88ad11523e5488e902922187da0fac5fe521f87d6321290ec12b0341486e24c9219874e068290bc03f242b00b479c503783c240da909c2cb059e07aa45bc8b7117213fc45d520f804a048490792119d7e01aa907c43f024211626c2c17f0211357e6af811f026e36126afcd5f02423842906cd9f026e) (q (ReplayFast.packedGroup 6 0x2fa69dc2471a750d9e12e822309aa480c1b38010a6ab088c12c84d524060044299867b06214d4e74792c8a6a30fac605524d8dfe42fa195c08d0656493282cc12f20b1396e9a88e429cab39542468e5aa6a3123472044eba07a1f220fec1fd09d603d40f3534f805e495a7f2c4451fca47fa8fcc30f23f14d2e1ef83e326954b760b88657088a4b729a6c31f02194d2e81e8beca693126c2c4840ea68f05c424053458cc638322a5c65d0a954d0e005823ca683096c0a48072a67f09ac7de420f8616083a82cc66308b90a7e7fe8799053d3e76002905887430e847ce533d9dd2096492a533b863e361299cc44502e2044c03286ff0e021e24821878f0902159c8f952598f96496299bc1191ad14cd63dd854c82cb0db41b5867f02c94cce24d840e8197032c21d5331896e282a92bc25b24ad490612492408e531ca407d532f98d24cb61f08c8494b3296452b8300a65700b477452dd8e4a1e94240522587e61202636d22507be0fac6365227a5ba0fac9134e0f98c604546254d1d8232356a683cd1d0266383a5aecb5b16ba0c0267fccff023e04dc6834ad995ae2b64180513b84ba16ec89d52a18cfe4a8233ec679254119c6338867c9d0f125c743532989323932769c5e11da542ae8558066a64f107c690532587be2c1a991c423011e02e2990c825103a1adc41540ff81f603fc00583f304754c7e20f8e66843f087c10a8300864f0604193924a8fd705bc3f59118a63b0e448734dc782b20ef412e867f06ea371c0ec91dca20b16dc2ad91e722094c6e67c840119a14c6604a842c83ff07fc1018300a62f0ae4988c2eb26210d5e0088f7b06ad4c561fb8e289c1f04c47074d1d9a3a04dc69f4f57808a3d5a989c11f17554c461748286a61f1ee4738530d811a04ec085530b85fe0a1a984c22d0b6e09748ee51bf82a646fa983c2590abd4846012813724224c163308f58a60340ec8dd839326014c0e0b88ca4a603371c3b6855aa5ff097481452f787120afa279c4112526129c1fd84f31b35499629e9264a5e7198422e52e384464b8a973c16f22314b8e26a91aaa5bf179421352db8b6e482285dc44502f642ea819c02b00b640cc02f52c7863a03ba95acee905760b041c583c521f14aae060863f0c1207a213dc27704f502f616880bca54f05147a352938c4a18842985265804a4b1a89dc3bf05813ba616582cf03c509ee13d83008ebb02542f8432185964aaa06cc03305ba46ac89d8017038e3ba405f40d581aa0364190875ca4830c8c854800b01f548862618f76a40b0efc15c512d8d4e06427c2c0c701d51a363468f850d661ae44584be587d60f7c1f68be4a24f449c71083e317ed449e1ef910387da2faa7f5c137023e35aa69dcffd026e3faa00ac01507fa34ec00a910308064b72881c0151a760fac2019226a1cb197c97250878616440a69dc01507fa34ea7cacbf907c6388a77ec401050534ee00a92b90f93100c141458f87be38aa2a2ce4307be3892252ce49075b0fb46004283875a43945ef42099c860fb45fd401584120fec2528283244239fc00a857d1cf100569108283094a163c73f824b004a00548968e0d04aa08842ed805f1eee038c26185451a75163e73c83ef1805005625282832442005473544a584120fec10485c308221294141824b2442163c3e48efd18053c1e7d38f070c651f267398e7f1e8610f429a8ffe8b1f08242e1841109520a0c9108e6a850708241fd8283049600543e4865d240a3e542bf858f248230048ed8e3c9f2b092c14180150f92197490280251f2a08848ed805f01c6421c26383e10a8a3482843ce771a6a14d48934f958cba00946008f950a6a449c79b81211736421c5d5520587de39dc7a18e8f25c9005610484a9002a15ec20847c98f922fe48ed8b9d9cca0f8471147c987de399200ac209049612a41fb8bfd005a08842ed8f5d00be038c00a84c30f922e742a647c9804a1efc3e1877b0e120f643e4806a802b00540f48f7704aa4a4c8fc4bfda40a2ff41f08bde97fb2ff4902c3ef07c6389a83ed07d0aa53e5660092f317f52f5e29a907d0a992e7629a8b83a48238aa141c20907f608242e18411095214fc910822324ca1a1c252824b004a3bf41418b9d17050a0e9808f430cbe2314382857f1d7a39a41418e70973b3004012857f225a4bcc5eb4b83981214d429f8687181230145ea857f0d1e197c97392b51e6e286c5ce8bad021e0e647a3477d8cba4b92141c1371eb10826141877d240a4a9c2ed8f5d1d5a010410442838efa48841ef8283145b1004716428387da0fac14192df17f90a0e125802507da4bdc0338707086e164c1ef877d0b5e088c95f828304d6197c97f83bd04aa0ae2104c5af045a3e545918b1f06023e4c51682088efb1df45c18e48a40b4b8c9024b838efa4c0c29a824b004a4b1c96d8b82a6071df412592d919b11df61f583df07da1df46008e2b25f239da3bec3ed0496009496992f68e3b1df438e80a8a603382c70192f31c094bfe5e992f91bf54bf61fa8ebd08b54bee2228fe520094be6111802d1f3d0f7602283dca5ef4b6c5c252f583020e6a979c65d0a6a122c21e8f9b21121eec1eb854a9487290c52083008a9714d42bf854aa5e312a423452ef8c4615e264ccca5023232621abc35702153bf62e182231d5a00b48ed8e9d08223d7402f8043036a) (ReplayFast.packedGroup 6 0x6c29281e884730a34044836907522b5c11c8a8286d30a340448b5f153a08e6838840e832310340448289051a0a6417982f104fa0b2c437885b04d20ccc43c916f054606442b282cd10e20de415086a50b5608e4106851b06d221dc36b86e70dc221fc43d887d0c8e1a4489b87530ffd146e51283e5005a3f1c56343698d4a159404482cd10e20a8c1bc833310b60b2c43782f105ea066c24b82c5102e064c1b4869710fa21fc30087fc84730a3414c808915aa2d5453b8a970a721f5c83880050002103c0cc8e908323172c2e684f50d4a064443d86db0da61b9c43e887f10ee180411c82d486c309bc55942c585460664418428d8a36022414482f105ce0f4c16287010f1e0a342ab8acd059a0b2c1b0867f156d146e2ab86770a360b34165866706da0e745a1828d058a1c1c3a580890f0a09bc151466784c6155a28dc557051a146c2d2878504c6219a28dc51b051a2b3451f878501120a2417882e707a60b3416585570cfe0dbc08780690e021e3c8f98667080a2d42333c785147e01a4380878f051a4ccc566451b959a0a3416287010f1e0d86207915f09362d3a146c0890b3e16341468b6108020f7c58d428d8af62a9c044858d16862b3455d8a95092e022429f8557105e167c2ce86770a3615ec1b0826305190d8633b857b06c2158228dc333059a0b2c1b788291036206441086010c961bac33388270fea1f8428d4a959576022451f8401161e3fb42048a94957728fc566810f025a044c8fd8aba858b28fc2ab878501120a24034810f04c60b1255bc26306d92a9e2ab885f84c645ea417c08905120bcc178827f08024c9214ed0770539155e044828905e20b9c1e58acd05e6217c57a83a3154e20bc201827d0f6a21cc2ab889b0b1a1004559c26d153520be0448acd074620bc90b8432905f0a2417982f104fa20bc5444aa781122b3457a83a30512217c17882e707960bcc16782cb154e00b490b827d0f6a21cc2ac855703d2226c114859d04da2a5a553c3db08652a8e01b913490bf2bd40448acd0f0a0a2417882e707960e8c42f47858f0a28fe14c8a6e8f0b090c0444299853220cc3c283df158d1e1676f808905120a643c2883305e20b9c44083cb07be0a2417982f104fa0b3458b8a8915e6165c13690711dd6457c5599361161d221e2cb8b3c910300a42f685df059e0b2c13081eb03c608a426d4785805200fc79c42c585e20b9c16682cb06d60dcc33b83d285333b7c0448289081a0bcc178827104fa0b12146c299051a217c14a8866851b0a3c146889a8533216c439829910f10b1604482891dbe103413882f105ce0b141e583ed144a28a450f83a3105d0b1601882cb059e09840f181eb05e60b9c04482890462135427a85290a4e0ccc16582c50b2e1e12162c8c3058a2212417c26d10e51ed616682cb1102221c19e889e8f2341dc7be416587e6116a044cae326ca2b340b28089151d194612b80310ca1022604491ff0f21150674c9044811302242a0811300d21e440b786ff0e1601ec01a92148f2315040b7808902260eac51d4541956e150404491fb021e28ec16682d10f6a0eaa2a0d32507eb00b47e340bd84ae11fa044ca6f07ea0b3c16880bd0a8200d404445418e160b3416887b500f502f605e8ab687eb0fd453780bd0f3215049b4879107da28fa3c8cab7028605243c2879107da28823c8c49707da107c82c8a288f0b0fb4522454187ea29bc05e80291f8e2adc8fd8143029215043c8878507be2c5a3c8c3df15451e163cc849707be107c82c8af28a830f7c58743f594de02f49b08ab6817b20bc53782f105ea03dc0c5816f167a02f408880850f0a125c21f91190e4e3a543c883f50f3215048af483380523f1a3c2c111013205bc07b83ed147e20440b3825b08fd02f659e816f0bd6177c16782cd05960b4405e8029106a20cc00c803500f61c34385878d0f0a2a9c92b868926562be22a0c54108b102f605e8aa726da288205ec16f005e2cbc51f8497022e10fc9b7872f0f32067c22b80d3083602f2597cb2f26db05bc795870b0f1a1c343c2cf4d092e045c21f915f08b215043c2532b867a2112417c2f105ea03dc0c58a6f217220bc0b782cd10691e5e3c6912482cb2b349b28ae30f2e4cac5378a8f022605bc0b2847f047e097403486ff0e163a5403d800701f620be1918af482cb044c0b783ab26da0bc417a80f703160b341658811106a0c8c514825d02be0594417839d077e08cc527849b22854db6547802526d94dbe3858e950fd54db608980650dfe1c2c74a87eb165d4dae0b682cd05a2043452b5369a3f62ada995d365159a1e5c99582f105ea0b341688ab7021a05b40c9840514de3bb437f870b151e01fc13a8b42a6bf091c932532b954a0f9c9af9324a3ff08fc23f4a1984b211fa3cbc79715c51ed60b6810c8f2f42f41f3465184463ba223fc221265510ce1f68a1887cf0fb451d408980620062043c44502e2124400e93390f6a044c04480871e5e1bfc38287011d2a1e2482187330f1e47fc23f84810ca206848f983790d6e1a441f387ff0f2e10ca9b2d36515c54d9e017904aa6cb40f49b1ca3b07ce100c5834fc7859e0b447e35361829647ea9afc2cf05a200ac7e3535d829a47ea9adc601234d4d664458883066a22628a4c26700e9451e012824700d6452437f800b1d2a451a9abc0b9061e)))) (q (q (ReplayFast.packedGroup 6 0x21ee119887a916f23c428489488d17076c0ef82b321a9076e110901703b20ad427f830f05960ed40ed88b689ff0c3c165868b056a251c1da81db09fd251e34589398442405a42cc0ad09ed1d6642c87591842048c614475982361d6242cc13119fd1a2e28a851110b1025e17085dd012d143628684fb0a2a14444c5450d8a1a141428489868a1b260c28e8a1089ff13ec2868511142913e64a3891b06822402100c2010d1508ae27c822b142613fc50848e3861e0b2c0248ff28d17081c7f943d587120c3c16588e307aa0cbc2f0868b1f263b823f2c45308a2228a2b7c20f0bea1f9216dc56f05b51a2e1878389065e1764170868b1fe51f963f2862a8c5b0c2c316493784063fca471d08b1e51237e46f8a5d14e604bc53248df91be2bec0958ace91bf04b409b8ac487ab42c41c48f4707a9237646e88df126e11ec4a048df88ea11cc49c48dd91be237423888e2a1630c3c1c482e1211717641975077a0e22084226881ea0e320a4453844f1165415e3318135083e24ca826c8ff120e113447e468b838a1a2a803cbd303f70fb470041f783f607dc7f9c0b123653f2e32787fb04de428a7e3c43d091226127e2c177087a125c386878f0f4a01fc8e3915e9eb319747ac4fa98a7a41aa7d3c71523613e9674c9022941f00948039022931341c4868475782ee417a34ac7570dfe14fc34a4757892e04840348757214e09446cc8bd31a324ba46e44695a1163822316c56b0d5e0e1431687d10d29261620f90c88fb700943ed92ae90034d4c0344503a2fa35248c68ca689ff140c4c344f989fe20044c284f9131120062898507141d13fe28c84ff0a16260a3e7c7cf10010e461ea839125ed26a60ad89a89f471cac3d04f8782263e1a7cbc491004a4ce23cbd0d30f2d3e1e3f686ff21f93e061c683cc9ef3401474990ee9353099c8d647538ea6048488349a78a2e3c5a4aec50b0ee5256e4ad8e090cba380a4adc65f1f0d25664ac89a712b611ec4d6495993522564238895c935311cc23a89a885fb0bac17e80f29e6b3b0c6e44f2fa04642048f94c61808a01725f8c24718c12f965f28bf09e33065c79a4dbb892e36ea182c31706091816046904c8137181404d4ef38b764bfa778c25924052b2600d8ac896570f4c5954eeb8e8e0a8275dc08d209a109a6e5cef1208934f62c092a29a1f3e5c37f908d0002000c7e54c618496090c6e54c4b800244d2618c0451d3930b676f837a95631e3c558878c9847053c7ea4b6184ca157a5a8c53521992d3e1398ff2833b06743884b2f8b7e12b258dc53921112c3e20f8133218e3e9a57cc3d710c12bce0718151036d2b6e2be84df25452b5e66683e119d1286e71489ff87c239d2009c00f0026016a4fcd1df13fe27e450d8ad693ff1abc35b86a913fd286e36386b314352b5e35786a713f5286e35f8a1a9363379420f8d148f0300943c083d8935f26bc28289b0853b09b414e913495ab0e8c8ba4abb824a3bcc7764ab7826a42c2559c25104da4afa4cdc26713352ac6392870b0fd52a9e3a582a2952b009421f87610dfe1d4a541c5350b06490a51fc58322e92896076880a910f125c2cb915f0f1e3d3478f8fa48c3709448b987070e0a10dc75e8fc507e6186a3abc1211e5d1d562c6840e8e5b05248ad42d780d21c1c38284371d7a3e8c2a8413985ae04e43968756860b1ba4292863c85b31afc93142d585aa1d54108409b860a026c16c44278852023407385ef084e00b47c9888701be3ea41804887885202342788e5d220117be2eb92de884f17bc2ef842691070484558487f929e252c358893a90fb00cc16e81ea90df3184611811d1861215642a8e6b0912392a42ac48b091e3902427ce731c861254731482f8496499240cc8191a1e312a40cc819191e049469e4819825204b461647fd805a43ca3ebc67521b91e160a7897a8ea7048403247458c1618fa14ac857109e0a54425472b8e561d147bc4751803600541e940fd8e4a03f2373c5df0bde0b2c1688427017d1b860028eb08db700ac75d428d859a0b4414646d784b2088c26a80108d2f0bcc17382310d2e29da369c67f25591b2616782cb006607a234bc2cf059600c413281e287a70f4c1f3469184864992333c1552235155e1218aea87a700b41e9451b828247ea1e9cb3d07a60fac59b43d3859e0b2c26a905686f740f413843799116220c19e88b286d304f44bd42c589fe146442a42bd850e0ada14cc25d05790a360c1810c84730fc453b408989123e0200dc01b242e4d8c00dca8f011209b400d419b94a605bc9b5401b851a0a64044801b048a06461218a7a80370224146888705320224144828d05e60bc413e885b04d20ccc165886f10f2006c0c886a5033621dc37386e110f621f42fa8307226e1d443ef861883370b1419980890512216c1668871059621bc17384970922066c43983631e3221f443f935b06f60e0a0cdc2c50e8e1c2c3a487010532066c0cc806900fe294a0c8c01b058a1d24380808905120bcc178827d05ce0f4c439819104710b163a3870b0e921c0414c8a5b0fe62a0a0c8c29901120ea40cd80691501006e044828905320bcc178827d10f20a3442d826905ea0a8c150820b032208e400d9253092e0b145a7935d0315006e0448289081a0a342e8829905e60bc413e82cf0596296c56b8a8315b614e436487d710f6) (q (ReplayFast.packedGroup 6 0x6d41e886e5039e076c087897b21ed073e08781fa81eb043c0ed838d07aa41040e7864f235203d4327810f1dc5193e0e7906e8c3f00247de45e389222622238c4891311073e08781db071a0f540e782a78212043c8fc8f53041d086e08787e520e1073e1ea862304fe076c1c683b90bc60304071810f2352410410d8407090a073c23882a70bba3bbc2f483ff08711776087889520e203e46b942a788a20a9c1a1889308f71af473542a788a238346ad86bd01f2224a0e7c0ab01620ffc0268019039e0a9a10dc10f2352086c77286188437085410d85dd0bd21a1423d888b114620f445980f908a60d0c6ad447b88e211d444b88cd01f20d0c6ac44719072210c423844f0d6239aa10ac47b042a211c238883a8c333e2470245e3821e18622ebce0d1c0a123c70044739906047c6ba421588e611d445541db861e00341e583210bae0b841ea81a9035e46a40da83cd0c4641040ed8af70bae0b8455c929b023e048c2f1861f1dc6085230fc6271daa119c33a8a7d14c209a412789588bc729d476a8b4884ff00341c5827d081209fa080c2470201080e1c582030641025e18780ab012d176642a884e8a030d0447f44ff8d62255227bc5010d761a9c4a742df821e3f52159cc3d18c6048c64742ad838a079a10ac215055a220c57d42ad826e047c55e421585fe0bec5398a5902462992107c759041e33fc0998d1c841f1d6443741fb88d6310207ac4651881003607a828907aa410400682b3055a0ad410a8f2903f60b7c80b83c90182083a16fc2b5055a0acc14485db1eee0c14107c2df09ee13fc298820f10c20cfc444453190d20cfc44944ff90e20cfc42d44f790920cfc42644ef83e2421a16fc813103e205c413820f83e2083c18585f90c3d09de08f81371b0107ee10a800d061e0b8407a81fb01c6381c2e1900683f70c3c10a82e101620f540068f291faa0ad407a827705be16dc2d78e0103f63e7c1ef8dfa85bf38041e285db008a489a13bc2b30b8616f42e28c63231e265c8d487d7102907ee7048e0103f60fb413b41fb880607ec16f43c587da2f6216fd34b17a10a9e43b888b0466218a13bcbdb16fe20bc5b44215801a185416f82b505660c3c7bb85db01e1077647e8917068224ca025cd1b1c01003610a86150c1a03d482082df078a14c427b8fd5001a06d4327400d842a175c306861505be0b2c1878531078a410407a8819076a087c006801301e10036165904101ea08542eb86110c1a185416f83c50a6220641da8321043e0f2420884f71faa176400685db00960774153855d04ee13fc27742778bc6005468341dd838a0aec0ee80188097104434e827705760774025400d85960f5410a85d70c2a0b7c30684f7208203d41e28531103206a408283b50642087c1e48411001a010c7bb82590dd9206627b8fd50c9f206487544ef9a82383474690571d110f1682080f507aa0c3c29884f723f23f540da80eb207a088400983c5020e1f5c8754215861e13bc17083c901823ca40da81a9076a02ac05880f507aa41043278f6104b214c417091a91faa214c0e2821503ce40dc10182ba90a7188c1908ed316b22d2c5608a790d0a048427f464f8c9e13bc1e4830f05c2030429883d51e5206a48d481b50822038c1da80ab016203d4376c6ed0097012c31146ed8d0e14c4025832116b22d2c5608aff024613fa025c04b17c9193e2778f29036a1866820846489df0c3c27780f28a63088c299853103be21ea23dc8b5115211ec41e45e396ea0fb463d44ef861e0b8427783d520763ca407a90411faa214c3eb8619061e0b842778f292082214c37682210c9e0c3c11082e1015602c426d85e3206a0aec10192b490a70c3c42b822110a614c443dc2050575215e31f919b0dd6119a429c22125260b2c0ef90330a660edc31f46ed861e13bc37680f28faf1f5c7078c3c8faf1f5c6ae812b1a991f5e08f81131b391bb612c903d04420aec2ed838b040643e43eb82868c9f3aa48cb44ef89de193a345c4d50a65193e1ea8f2921f20c3c1708fd511e224e417b82fb0162410495a861983be43aa2b7c6190682247c485856f11cd186647288f7120a15be0f8856e8a0325344a886af12a913fe43f84ff0d821aa44a044ff92a21b1449f44bd864612f2277c30f09de088407944ef81ea13bc9498b3a89df0c3c16583b705c240cc80b44bd848e23ea07ac4f50c8203d21e2c38d128d0b167358c8b048e4132115c48511ba38120edc6272536237459940f58456076c07a82c484f7141428e88ee81eb13d407a84bd04f61894103832109de0ed402290f6858b14148a8427b861e185417080ab206d03d61ea827b058a0acc11581db09fe41041658f770a0202c405681e71faa071431188bf01ea06d437690f90bb643da07ac8ad111a1ac427a864f078a23b4488892d0616141c2fc861912861f7407a87fb0aca428a1e2c2b3078a383419f8864878b0f241e286e308ce237a311c623071e0c82280c30f01e20c3c17085d7058a0acc8cb81c506420ed407742c584f6076c15d84ff03be214c115427b8456076c156820504f6146428388c084f70b1442b422b83b61a2c156820504f608aa102c38b0c4a0814190427b8d160ab40ed84f5061e0b2c280862504f63b42280c501142a14244c6468b87aa224c345887b10d1251e085818a91e30e341da91a91881) (ReplayFast.packedGroup 6 0x86c0e741d1838a24da0e7c1cf0686356c07c8831105a0a4c42041cf909a2244149887082c70c3c006805305ee0f2c0e281af036a410423382ff07aa37241a18ff30406081c2bc821b112e2244438856b1be5025e187800d00a60bdc1e581af036a410423383d5012e058c44a83d5112601541ea884d061e003402982f7079606d41ea888b07aa0034187805305ee0f341e581970352114c41a85ff0d4a142c3ee87df0fce1ecc3e2850f093e127423a8de5061e003402982f7079a1a940f783d5112e1b6444885190b2e0a4c2c6866510e2174c10284e1111d058e04b830f001a014c17b83cb00aa0f3435281a901ea114c2ff83430c9602b43fa87ef0fc21d8c0e58163001a0c3c02982f7079606a442141cb87020c920b1c50b09060b8c78b80f9105903d6187800d00a60bdc1e581a9108a01541ea800d061e014c17b83cb035206bc0da904108ce03d48d485dc81eb0f54006830f00a60bdc1e581a9035e06d41534097a082229c187800d00a60bdc1e581af036a410423388a300aa0c3c006805305ee0f3435283cb035e06a41ea904108a2025c4b089ed070203e41a1864b1e2e356c3b291a90fee0b842f980ac812f0154228830f001a014c17b83cd0d4a0f2c0d483d5208217d404b830b01ea144c2838163233e02b20b1d041061e27a44f5861504020b8207ac6a508a217d48d087df0f8a2224056c343234d025e4ab8979070203e41a1864b134e469a02ac30f001a014c17b83cb035e410440f830f001a014c17b83cb035e06d482080ad0cb6119c04b8055079a1a940d4819707aa192407a86d91042209c226862b0fbe1f9c3e2850f093e206c412864b0cca165c6f240f59042209c32d864903f502b604b8055001a014c1ea830f05ee0f2c0d483cd035e06d482088290da22084162827e812f0c3c006805305ee0f341e582ff0c1a1ba417081c501c6238c256828280ab13d43208055061e003402982f7079606bc41c405589ea0c3c006805305ee0f2c0d7861503a20b843208ff3040e09ea029c1db09ea19040ed81cf012e003405684f50632015402981ca815b076c0e780ad02c603d4413851d1025076e18781dd0c220a2c0ed81cf015a058c07a9041058b207c2fc882685171b7c31f4083807e020a0edc00d03ba0b1414581cf015a058c07a81db071a188c1ea882103f7193c0fd881a858b06d437283d0851703d40e780ad02c6209a13fc81b0c9e209c0fdc1fb1055077607a81cf015a07740b181df208243aa0eec1cf015a058c07a827f0c4600341ea828b09860b14322830503ba06d437683d10aba1a941a083770a922fc462c43779212240c2b584170a8e1f3c2d041dda082077432284670a020d042268c55097a354a1a0c9210466241a182c3d504fe03d40e780ad02c60034311828b058a090418241fb8d6207ea182c0f5039e02b40b18814858b130c8208dc9058a0c1448388fd121223ec47b89050c961a9c7068fcb0fde1eb48d28652860b37241bb855d06820c121bbcdc9048a38221a0c5b306810c16706882910561a9c41342c59b92130c187860d102a0914704855d0dd218fa145c1cf015a058c07a827f0c4600341ea828b1b920b1430683b903b20c141bb88f711ca0a4c48143b9923624441198900858b3724820882303b20b141bbc2451c1213541a0c24318c50b1648388fd121223ec47b890511ca17fc3538fcb0fba4682145c1cf015a058c07a81db0c460f54820830f09f2077430a82e1051606d41dc91d30a0203041a083c709fe0b12145c3d503b2410407a81cf015a058c0ee800d07a20a2c37486eb0a024104233830f0c2a0b840e880f31fe600fc0228411105211349628c811c463fb46f2428b801a0f4482083d501ea073c056816303ba076c1c6837704fe188c324828a8683247c4a8834112090a2e35286450c620a2c4a888f309de241a145c6a50ade0a2c46b890911ca11d414986539ee623fa145c3410516239a322c90b12260d0447b46318c6219144858341122519262fc85ff12a119163188645123e0d044a846458c5613bc3ee88e711ea0e0e3fd83828c63241c48489050df21f443154163835e058a056c859015918b618581f1042113be14584ee815b02b431681b51daa47e2316c0ad1daa41ba285c30b090502b607a81db071a0ddc13f862307aa410405686110ca6405434386890d4a1b9436f86e30c8a1a4c318862d0a16236c4868935126224bc474918503e20c2c14985190e721ffa318c941121e24ac49e893b11d617e42b586490c611a4e018865303a601b2318c5192341142e0568653202a1a1c37186df0dca076c07a838d04fe188c285462d91b2248c48f891d08ea1a4c3ff87e112ba18c448d81d911cd142e329803100da077c0e988270bf2205c415864f104a204c411850b0c5902b607a8623001a02b41e881af2082207c1e881af036a20a40608821078f113473586bd0d56254a056c1cf0596076c17d83c7015a3b8c40c45019232140449f427b84f622da41cc8390a2a3fea41cc9450a3a23b240cc30f0596076c17d83c701dd02b605681668fcb38241208c588faf21a42888864839f0c3c0e781af23311d6624684891b191bb60da92848c9f20844088475105507ee31587d10705073e1ea81db071a042207ac1db071a0f54187810f01ea06d40e791a901dd073e820800d01ea))) (q (q (ReplayFast.packedGroup 6 0x7ec101c53f04e107ee1f68a49144e287c13982051dd50746024857b15c607ec58f83d30a7e1734352820303a209c41e98a9b043629fc0118ab2843720cc99241d183a2100c99241d187a614fc161821b0f861c2411b83df151220cc83c81d0846f14d43dd87a30ae21f0c3a6870b04e61f8c75b807f054645bc1bf90d308f21d7c326911e84370f4c96482178986081a10ac5350ae21c2c13987e31d6e01fc151916f0c8e0dfc86984790ebe447a103c02d24c1081683983d284070f9c58f41fb963e2b8c024857b059e0b2c00d83d30a7e172c0fd8203021e054c0ab8aab14aa200426183ed213e2882101c01b00920f4c29f85cd0af62b8c2e581fb21be080c10383e684070f4c29f8aab154214d4101854f0a9a196c261834901ea09a2101c01b0a362a7c1e987c30e123d447af8a5483f72a941e9801b05e60bc417382f5040608140fd810f02a204ec5808f8d14c62abc34a80691e4a1d52103c2cb05a21b6a102cee50035080e00d8203040a0f4c5a68a7f0a723cea101c3d30036080c1028a7103f6043c40084c30d9108160a781fa84070f4c29a92430f763cec0fd83d30036053c09d926b14ad07ee01986e683bb15340ecc4c301e907461388a52839f00f40e5c27322c506a616682cb12ea0b341658339068a25c2024c1a91dbe012476181a881573a94790913480930b9c1798049015608c40d480f380624952024c04901e616c457140f3809206a42bd81dd01e601240d480bd15c103ce595801b1ee202f494e8ae715ba14e433180f2809306a441980ab0af6072c03b83fb039e14fc1e98b030092076401e9162839f00a413681d122c600d479c41cb835202ac0e583fb185a2a2a0e5c409039d06a62048a8f0af60fec0fd81a914de09b40e58203160600f47f491630e1a0764380874116563e74889420387ea06a20e5c26d07a614e4559800500023ad411b41a987f602ac10181fb07f61024055857b03520f4c0e58b2900923b320d4c1fb07f61024055857b03522ca40248ecd146906a6055840903f6081452081a9152d08162bd80ab081207ec1f88a1f03de07da101ca6d04722872100cb2907de28d20fdc3fb015607ec53783fb0ea22c7a0fdcae107d62baa0fbcea50f761f0c38587091896444a0f7c2f305e20b9c17a84c7148507862638a9683bb14fc2d481db87a62b820ecc2cf0596082c0168ef703c507461059254839f20cc54483e5152d072e1e98a350b4e291207ac03124c102ae2d680ab01e906a600e8ab281eb10042198b1e8157168c2d68b2b0b5616bc05592b9080203d40d4804904da0f7c54441a9835229b454581c5804a2aca0d4c3df14d24b0454440f595be0f7c57040ab8bd6177c440868305ce0bc41e68ae315ea02ac5a340f38a9e1eec7cd876115d210fc1468aac81570e943da404984da2a2a006c00d0092073c006835d06be11a405581f701c607840ec8615001a0b2c07981a90086016a079c00d03ee0ec405583bd01e60c3c0f081d905962b947c9805a81e7003407981cf03ee0f041ad917106ba0d7c0fd80f504863202059cd930eb23642056c0250dea0f62013c0270c66107c38e40ab815a44ac006835b015a02cc30b80ab061e0b2c05880ef03530ec474b85e5085502c601681c4815b076c18780ef001a0d741af81b501ea00341de80b1015a02ac0d4929d048a31520d4c00d06b606a2058c0ad015602c4006906f036a0d741af929d01ea3242056c00d06be0d741ad81cb03ba02b40da80b103a2076c875812d026634241288d1083bb21ac40a845310c107460da80ab001a0efc75984b8839702b40da800d06b60d740d481cb0402208a0e5c00d06be0d6c0d481cb0a9207420e5c0ad036a00341ae81cb21d506a657c8864815b03cc006835b06ba0d3c1af8333015a07bc3eb886910ca21ac43186bd03520772056c00d06ba0d7c07a80ac835346543b940ad81e602ac058800d06ba0d7c82890eb03a202b40d482018496072e05580b1001a36f409282dd1a7d02b61ae834f066602b42a4810900c60b7410040ad9176223441f86bd0bea192c0e585170159080669f91a31b0503ce3068621001a0c3c16586410c7e0f041d980ef01e60c8410e9032839f003418781ce83df413410081ef135508062298451134507ee435886901ea11ec43141f7801a0c3c6b041ef889e26920eec86b10ba21a42fa91a683b70b7400641d1914e0f5c45e40ab861e003405581cf836a3582055c00d06ba0d7c233912b001a0d6c01680ab038b085c15640ab801a0d741af834f0596188c0e281a907623a5c1e0924b253602aa0e2c00d06ba0d7c233830f016603ba0b1c02d1eee016a058c00d06be0d6c2b140ab8c42189c10a8abf16a602c405540f5843641da078c41f1a0902c605880f101f2208435e882881e3225435e888a816320f435e88448157209c44980f91085025e24b8e8080ab36e464681131afd014e61387f91901012618782dd01e100361878053001a07dc10b80f0801b0c3c006805307aa41041658055012e184477c80b101560bdc1e580e3035206bc0e283cd0dc61b7c36881b505fe006402480f502c6121421c91bf0bd21a241fc868b17c9058e8d48ee308e6381207ac46d0196085204bc055061e003402982f7079606bc0d481b5079a0f548208467012e183436a86e905c246a407a816303a2) (ReplayFast.packedGroup 6 0x17ac2d8869d0b7a012411f82f305ea0b34165818b16be29ec23f81d1148a0ad41238e09039e0db41b58ad90d0211840af80eb03362aa20c5c0f30b8a16f42f585df03b21a040ec80f30b7a170c024823f08fe074415582b501e607ec9ae8049047e16f42e281cf059a0b2c1b5815f0315066e06b868d101d062e17a82e701d63b0c17880f30b6201241258a7f143a296c52a80d707fa294c0c5819b04ea234a0eccec301e616f42e18049047e0b3416581d1056a0db412581ee83a317b42ef82cb09b600420e7c3bd03b103ce024823f08fe03cc2db86511656073c51a8a1d002a006a0e7c3ed039d03ce07981d103b907be1248a6283bb07741f68b2883a307440eecb2b009208fc23f8ec3049628720e8c3f11656012476181cf849629b2079c049047e11fc29f83d303a20772024c0f300920f4c0f7903d03ba08040fb81cf0b8616f41f48b548403100c0f741fb8bd6177c2de85c50d0507de02483d301e62c0c2de8b1683b317ac2ef82cd05960db41b581590d01012607980490b8613ac0f740498a7e03cc0f7903d009207dc2e390e101e607bc81e81d883ef0ff40f7c0f303de11fc07982b1039e07bc2e1802d2679073e0e78b1e83df03cc10d81cf03ee2a2c0f78a6d146a00740fd804905e60bc4143827510b507ee12c92d3165507de07985bd0b86073c0fb8b5507de07720fbc0f30b862cdc2ef80f30b8616f42f684db05ce171431e804909da131c28682b1135d07be76180f283bb28d42de8a4483b303cc2e2820083a30fbc59441cf81e63b0c07981a987a603d600d801514dd03ce0e883fd0092073c0798aef150a06a451380f503b24b6452f40f581e62a140d48a27006e012457780f515da14d42bd81fb00fa41fc38641a9809207ec02480f315de03d40e782f305e20a140e8857b03522bac2df8def15da14d40ee87bb042e15320eec5350f463e641fc8ae883532bbc576853509ea13b41fb8adf040a2b6c4b5851520fe1f1a07ac0f300920bcc178828503a2177c17385b50b7213b40f78aea81e70bcc1788049050a07442ef82e705ea03d40d484f506c203cc0fb81dd16b907de079804903a2073c07a81a907ee0d8427a82f305e20a142ef82e703ee077458b41f789ea177c17384df12d6264c59e85b90aaa18f44e8851313a903ce0e780f5035203cc29f84f503c317b42ef84db040d03ce07a81a909ea0bcc1788049050a07442ef82e701e6078454c85b903df18f40fd827e83c303d40d481cf05e60bc4024828503c208340fd884a83c303cc07a81a909ea0bcc1788049050a07442ef82e71492291413981dd8b7218f413f40f381ea06a427a80490af603cc0ee81e1149207bc50e85350a9a1eec3e1870b0e123adc000806683c3083401b81cb14fe0d8476641dd9536287c0f08a531e863a3c75340f381ea06a427a853f039e03ca07aca8f009213b428f81cf040e074402484ed0b6a147c0e781dd1492291441780f51439077602481d109da16fc2da81cf0af607740fb8a7f1e861bfc38581fb100d07de276851f01e906a60e781d1009215ec17982f105ce0bd40d482390b7e16e45ab8a9714862d541398fb3006e1c3438987011e3e1d2c1518f4314ee03d401884c31dd2154c7df826106722bf20eec27303ee077415142398352073c0e880490af6177c173828b15362a5c50f85b5153214d411c8a53003a019c38384370a9a130c31f852e84730bcc178828503f6457454c8a9d0bd6177c17882e7079a1a0c11c8a86851701241b081a905e60bc4024828503a20a345248a410b6a2914145882f22ba2872146c1a9039e01240e8857b051a16d40fb82a3168607767d9870d0e261c0478f87cb1e860a9c29a87e3055a077454042ad8d5a4b92153cb5f14f60e940188e0904c23ba2146c04916ae172493286968517291452785eb0bbe0bc41738a29079a1a0c11c421b80922d0a0fbc0370fb21d1a0f8c5df05ce18fa0d4c1d1009e073c024802d040e3ba42aa81f724aa0bcc17882850bd6177c17382cd059616fc29283cd0d0606a40f88969137a270c4e489cd0606180414541f1859a0b2c0f88309051a27044e389db13ae0cd42fd821a851b0c2416682cb051a27544e289bf03e60ce430082d4851b0b3416586bf05b2383419c89ba83e3259c4b682d912dd06a60f8829103522c041398a8683e30bc42f5869d059a0b2c0f88a0113c2280c4f389f713020c2c2fa828b867a086e0f982d483e3086c44f81f1059a0b2c14589df13ca0c0c300833d05a90a2e2fa862d0d4e1cf43f491a084370b34165897312ee25f44bf833d225907de0e78207005a3ba42aa84c304c201242bd81f715362a645eb8a5283ef01242bd81f714fe29ec29e9073266907de024857b03ee49945ad420595de137c56f41fb86c22bbc13a8a84839f074402481fb05e6086c1fb820b05e20a142bd85df040a16e478981cf04f60d8413fc27f09f614144ca855513a509fe4c989d50aaa14444e842058af601240e8820b04360fdc0e7820504f70f8456f420584f6081495783e10f862a243a690f084f70f8458c41cf95d62d5c54b81cf162909a60188261242508e61d2865f1399086e0e883f7009208a417982f1050a0bd4168804d04360d840e4885a84372b7c1f18a26840b2a640e78b1683f7148427641d1963e074410580490af60f4c29f85cb0452)) (q (ReplayFast.packedGroup 6 0x3722188c60706210f1e2c09238878316dc9aa43b9a526366a1d9c11f228d0e3612992ea870304bc90d437f82f63522061c3ed17c1026e061809a86ef1964266437585d63b5a1b6c17720390dae1278e0c86bf090c1af43618e4a1d04920435f9fee3a6a1aec41f0e2d0d6e558915e869f00941268fcd00cd0d260a1806c868b3c6472d42ed85da3c3a1a1c78d06831c2c8e642d185a2408219ac03d02ee01ec8168f64864b02ec95480b68633135464242d185a2025426c417d82fa48da189c5991bdd0c4636f81dc861b00b426a830d07ee488a186c02d09aa2ff20e5c43d1f8500062c18251039609cc0008eca86173e94776429b873a15ec14d8294861348bc00b80e683c70894016805f1d520c3c0f1430584963dfc7c143039bd633ac81e8bfe85ef1ec424042af86260abc1e642f586361572155c1f30a120842029c053042a0aaa06ec0dd00190bce78a8e1a84b7096c8a742f1887a125c7e290c30ad2159c03f87ab09010b9e24c92f285170214788428585160a12171c67705ba098c89c42e184c61572167c26323c50b2e5038a090d7e27ba158c4ab0b821bca10ac2cb023208545d542ad8956464a10ac2cf266e085409281191a920ab4098810f05c2356433f91ed1b8e0ef4984825d05620dd487385bb09a619046be8d7523c235ea170c0151af1085608c82e305c20b3c13882e71af21a94011911307be1c1c37f84370e961f2c1288597156a329c6b184011af608545a842e7804635e488983df0e0e10dc3e58d7d194e358c200822f1af62d4435587e2845f08bc88942e3823204c46ac810f055a008c17082630486019c380878f0cfe11a4243917b0af6103a170c1191aa102b620d80ac85b347c420742cf823204cc1678d7285ab1f1c7cc42cf8232008c16782d507ee358c1fe8ca707f6444c5a78d7a85ab0b3c09281191a9200546a842cf824a04646a48131021e35e4978867f1ab10b362da84108597046416582cd07fa329a166c3ed266d0b2e1f681191ad204640988d590232008c0928d49055a00dc8918d79002a354488986ff0e163adc1fd8d7a858b005470442c3a2263a6475b42b58a723cf2158c5a90ac10ab608c81331ae50aae69881211a090a9e33b85b30ab90a3617682e903250a2e145899f0d4e2672145c6b30d5a26d2142c9b913421afc4db427f861a0c4c0f4427b84c621f2134c61105c108c63478f990aee0fcc26e847d08620f7210bc41f08ae1e743bd8fe30c6508367a6909908b1081e10382171c020fb45e9903d19920f7c6fd84011c1608c41068e088463085c70083ed17a640f466483df1bf610044178e0a842f085c1fe8cc91d86317c932882f047e08c4704423984a23a9c3dd87c30e161c2475b8001222508c611c823117a508e61f78fd91c0d08c68ec91db1c0e0f846fd420d87da2f4c1068e07045a16dc1188ef123361a2a118d0bd18be08c411bc23f24c908c62db822d058108be380878f21a108760718fd28437051c8dd86050325085e1fd8e0a841b08341f28dfa841b0fb48ed8bd2840f3b0c62f4205a1de05ec222808501fb03f43864201811e00cc0af82dd084602fa0fdc587041a45820fbd10b224107c613985970f761f0c21b82370f461d343c987e305461ae489240c5818a03ba013c4c303c6034c169802683df14e41248f6a83d7090c370912083c3204c412829b1039077618b863c81b7182c8da409b81361c8406d41db8c1a0c420eccefb0ac107462c491bc839f08b47cf41a982c23c320cdc19b00860104117419b80b2016c10e8e96817b066c57180bd00360b2c1fb86d717f902f605e8b3c815b130c056419b817a07420c5c53d0f1502f600d8a3b017a0f8c1fb8b0681e714d43c540bd963e02f407940f5806e41aa079c0f515c502f67618ae280372b8c05e81a901e62b8c50c8b2b017a006c81e8a8b105e29b2079cae30036159481e804905e60bc42f391db0442073c6cd828708220afc37581f0803703cc1e98b1f07f2006a079c01b07f2062c571801514de02f605e8ae28037006c079819a83a30f4c58f419b95c628647618b2b03522b8c00a8a6c81e70fec5a1401b803603cc0cd8b2507ee2c4a0cdc0f3160e006c079819b07ee29b44198b02833703cc00d819b165a100458141cf95c6286411081e08337066c57182f5207a0bc40c982cd05a204341fd8a9b1f0e2b0a0cdc0f315920fdc56340f3959a2cc40cd80f315c5066e571903d151e00f48ff8a0e832310f42448fdc8317006c58f40f39d8629ba075d10700cd0126075818b03222bb40798aeb009208fc125824914be372401882690a4e3ba20c8c0eb01e6062c575853f0b6a076a0c5c049031614fc76f83d3032216d41218a6c832303cc07580490aae29da0c5c0490322018c0c541918322066c024823f059e0b2c0e88527039e07aa0e8c049047e0b3c16581e3039f00c41228a7a833703ac024823f05e60b9c11881d08323012411f802d1dd208a407980eb009208fc2ab914f14ed03ce02480f30486064429f83d301d62b841fb827a832303cc07580490322092c576419181e6018c024818b84a20642079c4f501e6066c0758049047e0bcc17382450316297a0cdc0eb009208fc17982e714f6062e0e8914f046103ce0798edf07ee0f8453440f38a7e0f4c76f8a6c81d73b0c07985c305ce177c2e2863d05e2) (ReplayFast.packedGroup 6 0x3f1c691472187da2f4238ec5a30de713542ad46ed99de35f42238e728a0f141c37686f32652369a37ac37f260632c2363c28f1bdd0386070800d22523a5a353ca070d4e282235fc3eb1cf11aee35f86bb0d861b1c46446bb913a1aec44f428f90c60a3c43b45078a0e39546d646f38926122c6d246ed893636ec2478db88dd71bac24584951bb91bae6f8848f1bb502ce059849124b91ade44c88af0d6e22d2374c6c50d6a232a28cc8af1162146442845d79c02372470685d70b3e1ba450386a78d4e282a159c2b30d671acc36386b711951b8e3718e008d67230c35988c68d7f231446186bf11350cf64f189dd067a27ea360c0251fb908d67008dc9046a0a92165c2cb0d82283436389f28d831b0c36086bb13e11ba67008dc90bae167c50441b983723e040de46e7848e3142372cdef04823832159c89b113a1abc4504277856609dc70346e38dc631dc09a8c248dc704dc0988d2a8c9f3fac3278c768c7f31dc31f8c78878b0fac1e246e1927a1abc4a046db811a00cc75d80be8db340dc134855c8a0f3a1c283411b9a26046c6a746d58482111a368c12f026a2e4a1a4c02f06911b2624b926c869719841c083a702da4d341a546bd82ee04ac32846ab826a4c1234ec6ff0e162a8a34bc03706d91a5681e8dce8d1b045c0b7848d0d1a4912349c49719c91a36398872f0e4a1c2c865468984da450a341c02b1e5912fe89d84bf0ddd1a0614691828ce309b403f466582ee2aea22ec41f08ba404a233c02908cd197e136817722e9166637b8e950b311966319879f08ad194e21e89848b3b048488390a48627167418945dd8bba359c3d78d268bbb167c2ee4649891210f47b7912e89ff4adc6b544e9864613a2073c15301c600b404691410c0a039c27f44e98482048c8a592b70ecd11ae0a08fc88827104c23544e58b46050421384e520310b3e1678427828219242ad418189d204ec7d88181084d18f669692791a0508166a48bbb1b4e081468543738c7a3e841b9445da3d21172328c4932431190622286408c9f048c61a464d841a1cc2081c26d020635a2325c26722f50dfe0bb837e8c9319ec336875d2031191e10a811f1a0502b62ad80ad08c5191678492788c830c8c47c442189aa098c312801710f9107620e84210fa90dce1ef83731bb112661d48499034118fe2458c7e8c7b0f6c9134631a07a2f92315c17722790dce3158edf06be0dca2e4c5c9226918ae1ef840919b10d36169834c8c4f123493b437387be31d20b2cebf02c90ca633885f106020ca41b940d984aa0362312c2dd02a2436a311c58d0a7a090c13780690e0e1bfc380874b0f961bdc3b0878f054245bc15185910aea42843aa82ab0d720e0e23783830e6d185e2d985048c2b3a648904611825a04ac708427b82a209ec16e80e3251118360608f030ff918061e8889a85c319fc17045ff840247dc195924e85931a9425b42c785920b1a2f6c2630bd916962d28ff08bf7003c87a45f996ee40f460f45f5980240f467645f397b640f466545ed8b4a40a207ec0fd0e8517ae7e781928a173e6c28541eb8e021d040f545e7892e04b48f741658cc6059479d45e59e3e3d343319243026a0592219c4331cd9177e2c993328bbb123c85545d3826e4c122e6cf45001e42e47e444e5802e13922e4c71304da2a9a2e3c14b1ea5171698c90188b6304f47ea444ba4e2112c47b45af887a12248ab912e8b5b350c85e8ba28b53055c80a45a787ba2dfa1f3c3e712f5168624b85108b3305bc191811501fd15de07192991f1d15be29788988ad3101c6f3456384c2453a00cc0310286023425d80e70c0a0c7c7c990a9037e00622abc4cb1c0915568578792814b001405245538e4a1d0407f4547892249da297c5151bde0e9c6e445278e820f92292d2c7077107be0f7915e8a43144428fc497131114763318f48858f0b1c11d451b9d7209cc3c8451784de4172173c12f05cd14561d18f8a8a2704bc08b8ba48a230f7c6d0450fa2a60a8a286c2552409142e3c6912e83df1ef40f745079b763702282c263221d024e04984d889c313847dc40b1844240f412c85b709aa467415d80b11d451406395878a89ff49447dc444784da040a11acf41081d040e191844502f6403438687250e8208d40814179848214f413983e50dee1cfc3a087130f061d1c3e3905f1d6e403422382a322de15d40bc875f074a447a22bc41f08ad13e68bb843f00163ef211ac00b046913be39490a889db1894977420582360812273c2451b69138606f800c89bf14f413792971f31136e1f68bd2899b37947618c80818f05740519092815300841ec40a3811a00bc25d81070c0a064c14680c701a2402c19680b6800702a400180a2897b42043ab44b99a8e4d2219dc891104a0cec442449f86ea474224ec5231e251216011821500d5120e10a8d1686db04b41b642f182ee0bc223fcdb51cde05dc675447b9ffa1e3223ad31f1a6d0bbe17782fb079911ce9a58c6687eb0fd41ef83ed17c50fd61fa8e1888cf05248a44453849a31a2228c273004a403a227c53d1529113622683e307be2fca226cbe707da387221cc3df1b9d10ce6d984911c8910ae1918d4e882f093c6da43f587c62fba1f8c26f04ea32fa1f3d15d02cd0f0696d83c087cb090495242ad82b20ab21eed03d17a50e36011838c87ab133c27343cb840e))))) (q (q (q (ReplayFast.packedGroup 6 0x19b402e804d01c21354082808f05de17c42af83d5047e0a42082c00d00ba037405a80e109aa013477d82b3018204143b340e18cfe00cc33d866d009a3bec0708311011e0bbc76c84d921aa37a2070c63b056502d691184d5001a037433f805d009a03846f78e0d0dca04341ef84ed016a0bbc1ea82cf0dd905f6433885b0b1a09b467e40b58cfe38346f784d5050202d4113826907aa046c1098998823719fc198876d05f6109a070c00d01ba19fc02e804d1df6038477c83532336078423081ad0626492c08d90070676167c2c5864718f9046e6e4811b067616242418c5a81c30384911800d01ba19fc02e804d05023bec15981db020a05ae05a82271d5d0416026800d1df601741598621047e135406e867f1b920a441ea82cf0662266410786b708c23abc0ca81b681c3488c26a800d01ba19fc0268efb06b23be41a9876703c2118480383130a620cec357886d067e225a06ec05d001a488c26a828f04c603740268281035e013477d80e1047e13d4026865b0c0e1a1432a930d02d6466c082416b861a0fc463e8e530526483c6b84105809a0a0477d853f020a1bac38e41058c0e167c05a88b9118e21e40e9849d110a230430181f505b50376006828f04c608fc91184d500ba013414081af1df603740f086b30566121c0d981ad036a3be41a983130dc60414105816b0b3e0cec11a416b9b920cec2c4827c81bb0a0477d86070d0a19548cd862102d605f497a81e5016a0372147d22300ba0134140828f00190d663b382b2851f13540268efb095e17643b388af03c21b1a0d7cdef035e043663f8e610d22338a06ec10d1b9102fe14788ae811f054c991808f0846037405f405d80ba1354983430d9c02193c1868c7d186a31e460c8b6d0a7a03d2186c02500ca1bfc385830d048e13fa186d2011fba122c1498bef0f72337202ec2590abe0c3412c804d06b2488c1da822100ba4c2c15d42d18cfe19b4198876d02820bec1684373848e3252119c87910ce08cc448405d876a0f0c02e435984b244cc9114313904e2094357882a855f252c358894e85371b8436286b512a50a5677d80e08527394c2458e5885230a4c1ef82908527313c65e92651bad0a466288de324ca32fa0d7c1af0426499a13ecc5b1be648446fb422b98e6335c9328e3e83af075c70f400d8de60032109c58d035f0fb460a40b5852a02d414d8292816b226c1488878801b00342d4804d081602d4006856124460114016873d00ae06bc0da8468816b02d40268561047e02be35f80ae816b02d435d41f984fa252a074cf7501d1075e63e835f19c10176110805c81c312bc0f0400d801a03820e4c5850b36378a0d3c59f062616246fc40e1809a102a057ce6119c6499463f400d815e0134070927f0c86488c022856104b203a42ec84af079a175c17c8389001a074c1bc400d805a015c006837881c3156c0268561244602d402782590502065c0eb85d9095e0b2c43b889910a2146410940b59d9e156a057c2630ac101760708fb8809b102420284010a7e0dcc3ac81a70e5e168c26a855b0cf619b477a8fa10abe02d42f882e100ba3fc41e884e51fc208fc1ba8359015e14cc11481f9055e13b42bc82f90a4601340f081c90366117c04790eb0e6217720f0c1e10dd2230c35888c683c322d445886af115d069e202872f0b46017436581a70dbe3bf4114868a834f1cbc2d181a7045208aa0d3c3730e5e3f8420081e109aa168c8e18453034d0d661c783588a671cbc2d1822b84561a2a295c43f0d1913de2c3925a89a34d742ff44c1827a173221dc61124190e6e26884c0860b14e418242b187920ac213ec62909ed08ae02e919b0d9507867d0872e816b0bfc13e405d8e5e3bf402e84d50b4608a4299872f09aa168c2ad85a50c190176202805c815f114c34e405d8e5e135477e82290b4614cc39c872f0c6a18e42d184d51dfa08a42f6852b1dea14fc1b984010eb21dcc17c843b0d9619ac2f8805d012a0e6c20c9019015e02d43fe405d86e610043978fe10ec6135439c85ed08a61a741b984010e5e168c7f08efd04521d8c26a87390bda14fc3ac852b0c721dcc34c82f908761b2c36e81e10662114c77a86350cd617c402e80e30735078662081e102d20634115439b83b610a42fd841880bb3a6c37f870b08021cbc114802d00ba1d7c01a826b073605b403d92c48ee73e4c74e469d8d3a31723b2c1db03d11d7e74d86ff0e16017401a807d258906c60d8805e8e731cbc26a85a31dfa08a4299872f1dfa1354365860d8452183234ecc6b182e1ce462744ed98e6335c5f58def0d3a3a6a13ec2fb04fa13b20f0cc2f02d2078441080b31b99177662e8e01198e372470280250bb9069e0618773034e1d9238ec4af0d6d1b2e38e872e85270a4c43941a78ebe0fd49088c66821b076c2fd899902d6042c08681a726b2083e36586b5114105ae107816b26411dce3908e008ecf0304757822700211d968818e20836f06dc8f381ba8ec71cbc2d190088ebf0fd489383ed16d62f4412392108187030c70b475d805a1f4c7809031063a015a3acc3d316051d4681880e8844b08947c990688e7b075c2ad405b805a016c0f18f928e73111c6194731823e04c468041058e6217ec08247318bf6436a229c4531b92090c62e433d874a0cf2229c453048e313a397c401244d0416082820e8e57) (q (ReplayFast.packedGroup 6 0x3a609780e9070106162478bdb16ee30245c783a7025e097c21e81770c9a068208fc25d07da047c85e8c88823f2ddc60489a91746030609480c081ff313485e81c8810f123c023804d010e061407f8025023e077c0e884b90372103a0efc0251b2e103c8f781b98f1e04ac3808dc903723a6a08fc02500ee123c026903d023e4d2c0e884b9241204ac2018720823f009408f920923de04ac1f685f283a3100c28840ff830a01342c48ded0b1203fa0e4c3ed179106160438047030a0724347848f0d4a0134207878f0e023a6c11f81d926610726012848f009a36dc20791ef0f1e04ac3808e9b047e45ec1e541b9847e45ea0c2c6a5009a16240c2805d07be375c1f68c31179d064625b92a0830b16240438047009a36dc9048ced079605fe35e812b1b9504863809044810f011c35284b5010e123c086c589115d021e0868086823f0fb45e3410d809a37b407fd03d01f30134252409b891e22ba043c0470d4a12d4247804d010e026c21d90450e0a1ccc75e80f901fe33d435e8e1081ff174c1e540f99b7e174c6cf40e98f364c1204dc04d013637cc0868d97025a0514410409b84ba00947348db7012b04b484c8190810f021c6ab8cc51f0e365a043c48f0d4a12d40c680872302013c82286ff0bea1fb46bd409399f61fb46c54087907a0dfc65c8cab010e2e3a023c6a5009a065c0748095008e024c5938e59030a37742c580f902824a7c0bf87751b0a450463c8d2d072a217c70283a50262249c1ba8389079a0c8418b8315055e07e404d845f127503e60908d6d009a39646ee802510be3814126811f00d61c1c37b83e4812703a404a83df08063892041c11f048e0c8c080806b04d61c1c37f80830dee3a540b680fe808f025472180e9008e0254049929f1905024e026809501f202540c28de6808f025407480931c9a35b4900804702433b7c63c40479c9a011c702804d07663962023ce4d0cce31e4012804d1cb2199c63c8121008e3774121853d1ffe01aa023cb27164a011a049c09501d2013404981b9039207440dc81df1c0a09bc2748d7483bf3b7c64a41d19dbe32320e4c04d01d2025404981b91dbe06bc62b41b99c0a018c30c81b9049a0f7c03487010f1e39c40e884031c5d06e603186191c0a06e401282470a7a01ac1f686ff0ec207246f8903d180907261d9920b207a35520dcc0631d0a362424a866106e6483a049c0950cce024c64141afa07a0fb45b94093812a013404980f9804a167c12191210e0e1c043a587cb0f1e39c429e826f0a1e1d5204ec12123dd024e049853d012a06146f88a951aa902560d781c901f206e42c5809d0d1e03a4352804d252a1dd46c28095072a077c33f91b9085a184c305855f06a227e20d7c0f90372162c04e868f0d4a01340d781df0cce30d422281c683bf38041d281b6839b3bec19e81df0ab506de144826f036e0e5c0e641c9837202740f08e01074a06bc07c858b0d1e03a4352804d03924a7c31f84af027107860d781b9013a03e43338c7703a710f40e341cd93fa0dd4144826f251e27620e4c1b3038f162c26f41af81f206e42c581ae837302740c28dd8836748042228d6a830b03a40c2840301d106167d08630813b03a4352804d013a06143e441af8a7a09bc0f582d4813b027407c41ad83b226ca0c2c6a1072e061404140f9815e024c026848f0b3e03e476f8c8881f3009416c4093809a03e47244047853209e412e83bd0582087c023855f0ac20734337809281f303a40268ded009a0fac7d0840307be38f2074c1ad01d21a94592800c81d306b407c81b3035e03a42c5868f07e21a9402686671c020e940db8397093e27f20dbc9d924fe272a0d9c1ad035e06cc074416b849a05aa0d9c6a503662a2c00641b3801a1a4453640e98d4a03a20d7c1ad0d4a0134596800c835b1a940d3c53f07a600320bec04d19d905ae7b18e9a8273282c93f89ee823707ac3c7410d9be6194c68b40f98d4a0a24074c0bd001903861f68c0e818310f410b40bf87da2dba05ad0cf1e8502be0268e48813b16248f5408f8a7a142a02ec1a7039202d46ef400d9dbe017404e800d017e19fc3728def011e00b402680af045204341ef822b18c23c0c34540af80ba027400680bf0cfe1b9402680ae817f027402e804d011e02fc3728def005a043405783df04523e7c11540bf809a0a041318def0bb212bc05f409d811e00b402e804d001a3bec060809d01c6046c336867f0cf6054c99180e10be213640e3855f0aee117c50b827f0371038617782b2813b023c016804d013a08a47cf840a813b05ac006811b011e030402e804d1df603a477c83530892065c02681e108be11840d6831301c2230c44288911172229419d88410bee0c1c07c809d027105ae006811b00ba013414084d50ab20b4407082328237003404780c1009a0a5204dc8d111c224bc04d891481d301340068efb011e0acc060c0e9023608a475780c10ea1046e154875c81d300b426a855906363c043e980e8820b318491340e1834e072472f8cdf18f61a446ef40dd804a34ea05ac58b1cbd023e02e800d009a0a0406e867f016a023c6f78e0d0dca04341ef817d09da156405783d5023640ec376408f81ba02d4019800d0cf619fc336805d009a0a0477d80e12446041404782ef0be20f54205410582d60aca070c0dd016a00cc006867b0cfe) (ReplayFast.packedGroup 6 0x320c074c0250971038664a8d8921fa0f7c3828e390e6648740b7840319f1036e9048054818305bc8e640558096011c352804d0a0e12d402a90bd04be076404380c11c9a2fbc07083491a5a04a420f80d701b6052470283a70cc2425a06dc6a512760a6c49580db119d038685e8bef240235b407093671a59038608b8457207e3fd2060d0bd021a038202ac0470d4a12d4283804b00aa021c04e8e4d18f204b485f87070e0a1dac3998ebd01823814173841f1a5a0234123834a818304b40268e5904ba0304696814525c624ec2c28e56818304b485f8ebf08b9027602580470d4a141c25a804d021a39c2043c047009636c202ac0470d4a12d4283804b009a021c02a8e050c3205a41d3893b124a49fc14d8941062e0f3c1c5890f0ad639c202ac04d008e012c04386a5096a141c02a8e591c9a31e4900812d004a030493f80e90b0a027472b8367128103a6352804d24fe097449d83650aba1a9c304836703b90306096804d1cb2097406081f50b0a395c07486c31fb903a61b38924818304b404e89ef0d5a3f7204ec6a90ace3d2a02ace710b1201546468c3b06b606bc60e4055804a12e40968054810f1a942838c491b8a369c6dc8d49004a162404e404b808e1a9404381e1018203a402580af07a203e40a5901481f31a942978e010926013407c823f02421a3c09c8d4f085604540b8927b0aa61e92090cde324ee35c207cc4930d4a01340ec909301f21a3c4fe858b1a9e4b7468940f98926378c6b88d2f0e46195a057c6a50391012e07480c103c2124c04380470d4a0134057868f0096017470083d10a5e048409c80f918a104e6352858b13fa134c0e640f9847e1a9429783d10592013407c41218d4a01340ec89a113fa162c373405d85924a82025c047010e078406080e9015e1a3c24986a5009a017413183d10a5e012c6288c350b1605c409c818513f9012e043804703c2030407480af00ba098c02586a50a5e08fc3478493009a009403586ff0f1249ec6a7858b036d0176057868f09261a9402681d922f60f44297804b13fa27d4494805d08c2443a07cc9f51df602b2074cec303c2021c02380c1241238041d3849301d24d2c09080f902fe100c239417f847e40f4012812b00d61c14399921d034a05b48dd84031a3e035c5ee40f98182011c04381e1009a482470080f90d4a1a3c24984b7009a076445a412184b248240268e0101f21a3c1d384930d4a0b2402681d91c02077c4fa818f12c605c41238c3481d3013404381e10182011c9048e0101f21a3c1d386a50242161412c8e01009a07640d680e902ee091c60c41218592096402692091c0203e434783a709261a940ec89f5036605fc0908c1882ff124c095817f1282337c0a383c083671bd40c6896281f30e9c2498c7d025605fc670903d17ea41143828733243a06940b6817101ae35c48dd8d2e818307842498087008e1a9402684b5018238041d380f901fe0f440f2812f0cc206cc98289f30f423bec39a89f50d1e083467084031c3e0f8c6168bf4841b05dc32841e59ca6162c6ed41b3874e124c352843d0cc227cc77d89f50d1e079463e40f99d8603e2090c1770d02258a07cc1e1010e03047008e4101f204bc330829e81f3124c0268e5318fa10f409786610d81030602386a5096a07842498087009a03e40d9868f024226a413381d91416162c6ed80c11a25048604381e1008e1a9425a80f9009a06cc3478493024204e41d48ddb04263142090c6a5096a06cc34784930b16376c6288025025a048411f81f980d63ff437f412198a210f4096804d0ca6344c09087a508fa1204218816d02e2353c0a2869f11b906ce249804d1ca6378c21e81b318fa04b44c290bf1a5e1c14399861d093235c40b692a6836710f402689a904ce34bc094821681f3011c35284b503c2124c043804d04ba06cc0fa868f1ca607e463e90bd01f107e621e868f09260094096893b03f2338481e8bf5211e26147ee87051a5e1ab43998145034205c46b841f9887a3e1c4c28d71028a34ba0fac6a50272282c1ce8efb072e0b2c17a82b8836709740f08493010e07d485e89a901f21a3c88d810f029206cc0fc8d2b25ba35aa0fcc217041a340c3d2934683eb0784043804d03ea07e42c2820f269631d410984031c2d084e7fe924c841f124c29e820f18ee306421e817705ed083e012820f19b6337c09685050cb60a7a107c17704ea01fc38687011dda423469592e31c9d07e602681f50926394c63e843d004a04b40fc8ce1207a2fd484789851fba1c1469786c30e6606840b68171254e35c20fcc177239241120fac4930d1e1aa47298c7d087a0796012910c83c3011c0438da283bf07644d641a9896e06a407f409b8f261e343e587890461021e02380870b3e026a0e4c4b7035106e681b90da810f011c043809b8d4a12dc04d41858732257a074c9650d0227f2043c0e9010e123c023804d0b12061462d86a5009a192c1e88d97096e1a942b74185809a061485e86a507da481a0c2c04d0b12322208fc14b1fa903a602386a5096a03a404d40ff87a214bc4f740e9808e021c026858901d203fc20183df1bad03fe2c4807707da3b0c2fc40e98b12123c07f8df318b633146cb817707da2f3c08f80e91b91047e4d484671a2e3f446ab40ff8b121a9407f8589091e047c1f68185217a324c60f8c6502ee))) (q (q (ReplayFast.packedGroup 6 0x38aa049c083000201340d38093024304842c6808f043b1a4467241219a723f1c734409383020094171809307d608d2041cdd9052604840008e4b095619d48ea80251ad23cfc0ac80831c01048614d812105360a4c000821d1c950a7e11f8216843b390410e8d29053e093470086770a090a7e21e829e843b00fc10e429f883e04cc012806b1e0e1c142618ebd1fcd0a6e14982958806489a149c0011bb2336402682918d22392211ac58d04ee01948f786ff09121c2c6c0901119e5024e0128d5f00ca1bfc04983eb1d15024e1f5809283db1c54040408b828e022a0d0c1271b9105ce246843d03da05cc869879882e705dc21e81ed025e1e643d0870b0f121d8439a902302e601fc2408537034200ec85183850741000611a800104ce000411a8439051f30c48c4427f880237b213ecd8f179a035c68a426987be30c46e7426787da2f3211ac0011bb108ae2008df2841b092c03590630dfd02763a587cb0e160272102c14b221211a433985c48207053408141cd84a241e20e4c1c30cd106be046903509a103d614991ba8003000487f800104e233ac0d7822901ea000401683df1f3e38a20d7c139035e03d400081c9248e077c207878d0e1636d40bb867083933dc40f08401190e06e63488e7a836712440e44091839a0782000c0f5012200040c8417196fa05c45bd419187da036e1388b84800302440d7800101ea165c09c80db02ae456c0188075047e06cc70691270322121c4c4419188020fb42cb8a4d14a230540bc81f1259606445db41b3835e000409c80f50b2e024406d815722b608c4141840107da165c2529007147a28e40bc8baa81b709c42e381b88123000407a859704e206bc09c8f710366024465d849122da036a048c1b301ea00040d780290b2e04e4138916d040a47cc1ef87930f1a1d2c1068ccd032610040488539208632842658caa812345b47b8814b018e024407782e9051a18e418a8d6f09a61db4377420d8b2e47cc3c78f1f1d8e33a2102cf71196506ce09c81af04e203d400085971ee245140dc400181ea09c400081390366306c012822f092232ca0d9c0f5000204e40e281b31311000600080f504e208141f68b84840b000407a827107d60f7c6668c3119d1000607a81af040a0ab464583df07d639e451680011cfd081607a82450b2e3d52081c29b237503d6723822b020609c413381af027203d48b68ed500623804829824f031a1bd41028235051e46c4405870d01ae1c9431e40f58272040c133827104d2063437a8841041a09442a18b6d01ea30d2106c20d04f909a61228139035e040c133827104d20a441468295029a0a6c7c2817704fe0614404812518e90a6e30291d71cb90a5613882691c02352c61c42938066051c30285ea852309a40bb91bb030a2892147ce01188e0e8c41b427f973202d4612427d986a02d45d44269838a310a133c139035e040c11582710352451437a8d69041b1114106419384523182045cf470c0a022c0c941039c9609c466c81af027206a40ab803122da01d4700823f0462040a11ac447175108c60ab84ab221247543399019011a4c62055c0ab0f76002493442279ee231d20e4c4bd0ea906be0d790ff039206bc0f083eb186239d20e4ce47035f08c413882270272072467283ed035e26220e4c3df046630c466781c9131108ce1f58e648463089c09c8597087a49f48974227844e3902115c27119b1089e1388cd9027210f429c824504da3ef400481ca80ab01547d9421f8222435a107c0550ead08367e0826d03eb1c3403f41f380aa3ae20dbc1b721a507961ef8e3083c30f7c71441df892236d20eec489092236f20ecc01d0d2d07362008e7a8393122471141b986fe063442041b78fc611e482f41b3892231120d7c48917f106b672092491ad106a60e28c74831f063c63b41918cb647520c7c1c519b506169458bec82ff2c745908cd9013a392209cce43027205fa04bc097131105fe1f58e6c812f025c6e1413984120486618854480030004105827304a208e4261852d09ba34f43e387cd0e021c543f940ff8a3e3a12057c4011bed027612885830a6a09cc11c80011d6e1f8c75c905f22de15cc0f984fd00720e1c1724087a0be015638a80f280971a9402680470096015402e80871cb2369c6ee858b075202740578e0507a203fc0a589271daa049c69640ff809a39646b68e0504de0c8c090409d9b4e141c25a8e4d01fe27bc4d482671a5a04a449d814906ca48042ae84c30cb1021e02e8055008e1a94043849b013a04e42c481a88273021c02a86a5008e017404e804b093601346fb859f035104864f1917f1395017602a804b008e013402e8e591b4e31e46ee858b021b0ea4070c26f048607ac7a7405d80aa011c3528087093603842c4805d01b712dc07f405d81b6017404e40e181b6012c02a8087013a011c352804d1bee167c1d4860100bb011c02e40db8096015404380470d4a013406d858901c20f44297889a81f304ac07440e190be027206dc49b1bee32546c4859f004a044c8f740559d86012c72180550096011c352804d01b6021c0c88e051ce20384087812b024e30ac0469301237605b470283a709360f7c9a48c6b0f2a1cd40d180d307da2dcc02281b881c3012c043804d01f239c206dc04b008e01346d8849b01b638141d380e101f204ac08a8c3a81f3) (ReplayFast.packedGroup 6 0x1bfc150916f0eaa1ae437b876105560e0c850406780724b3c02c403980b2011c2bd8071186213d4136824307be009402780670e0e1bfc3a5870b05420a8c8b7807f00fa0df401d803904221cdc5848b050eb501c6036810500b101b602c83df009a01b420082b919a501b602c804d004a100455981e080b3005c02c806d008e0094140824319c20fc40388c31258901c60bf85cb095619d48ea8ca5020238040ac826305c6326447b406d80b2005c0368c31008e05fc2e581b900e20ab47004071808e172c0bf8675095647540128691020235c2036c059002e3dc434881d680b3100466c835f1c29005e00b8059008e3b7c20492b90b95016600b8edf00b230c402c80470802172a02cc0170052024c023857b00b201341b491b705021e14038823f00da048412683df161a2c446b281791bf901b603683df198e3354651808f192d01b61368429046a107c43a40598126069c96280470af6005c94e9227012601641ef90e91d3a34846fd8035083e1794386913480b300a40a7806d047e038c02c80350af6017c1059164802f005c2018093034e005c2018093246a005c2018093008e15ec1ef801704e2101c0c791f50b6634841ef841f2262022424a8e3a831f005c04991f5080e0fac1ef872b1c6905ae897843d0431005e00b8c81031e005c0b5418f804a024c1ef8017009a10046678ab31c6105ae10e8e68802f024c00b921f017730c491a4017817630c402380bb02d616cc026809307be005c027818f192e33540998622831f01341ef80470af6063c099841f2262192424a82cb1c75063e3488d2482d702ec6188093057207820b2c251013a019a05dc09301760134967810587d61a4473b40bb81264b3c04983eb004a059200bc10502a2038c01580470092189416e801701760c942f7860f0c2621f42fd822507620dbc1c98af282cb2acc73a4105831e32040c78ce501260f7c0c7816501c600ac023857b030205ac02682430209063e0b2804d0126011c0d4818f18360f7c071802b0af6064c0c08d6314ce29ac62e817918e1063e0238165035216cc071802b012615ec1ef8193031e38b20d4c093243e011c2bd809302ca01348c580e300560604967810587d60b3c0828277041645320c7c49507be009422990aa82cb038c015809307be063c0b2816b8326388a0b2c18f01c600ac0c9809307be011c2bd8dfb03c20f7c0d49235026e198c8b4816b02c906a66378e0904a231720c7c093046606b402380930af606a4958921f026e3cec1f9818e835b09145f887e483530fac703418f8cc6063c22d87a10e1245a490f418fa43e05ae1eb907c812705ac014818f009a0da48db8785012638020c7ce4702d64a747008369035905ae0b5818f23ea1a9420384af0bb210a496688a2831f31d40c7804702d61a940bf81b9009a0a0426a857b04863a6c76481a8837301341f8826d19c106a615183a51c02098c13d8429259a26420c7c18f1c8e011c2bd816b04a2009432e82b482ff174402685ce813b1c1c04e86fe82d7011c0b5817f037209c20bfcc750486011c0b581a902fe06e62d98e4a82ff3a6c37f870b0e0e1f2c3a5817f1c8d06a62d58e4a82d70a5463a872f1c921a4466c4083874a05aa023c1b90352020c1ff8046837306e46e783df1bb206e60d4804d0106011c0dc84070b3e0f7c140887904da09bc66a41b98352020c023840719b206a476f8083008e01340dc8c6718fa31b475c858b0452135438987cb1f5e16420dccedf080e1a4414841a9859237ac0d48083059206e47b886a5253a1a1c0418593253a4bb46e442c98352020c2cf81b91ee21a9494e868712b623120dcc1b91bd606e4629837b035233041ef8dcf105e09fa0dcc2c90352321c1bd8ceb07be38a420081b8859306a41649235186206a490f82c986f606a41648c3105710b260d483eb06f60b22157d1110c6506a66ec8e47010616540d48f71055e10a496688a4855f3b940d4ce4703520dec66c424d87be333a041c08307fe09341578f7101063b94214843907be10142c7858d114a4c9c71142cb991601342038cef1bde1a4473f42af855e0b2c1ff8082859f0fac73b42cb849a0f7c634824d0596020c02684070b1e1a4496242cb855e093404182930106093414d8083049a101c1ff82b88593071467442b987be071466642af81060934154c3ff08710a6e1ff923485270f7c1ff8e28849b093476f824d253a09347b88e411c020da46b492491c8d0a4602681d6849b376463a8083080e336414884050105063e728818f1bb5020e0008edf010508d669c8d051a3214f413784f8834f0f7c711412187be38ca049ce491c8234a46b4808f810a45da041c08318a6020c000804d011e320c0908c89184e024c08781590282317c91f8c368243054c049cf3f1915023e0418c8301060004049804d190232242c6808e812731d4041c08325720a54041c0010126020c6f78f3f021e379c255867523aa411437f8cc10fda3542041c083012600040268121000214fc1e9804d001a12ac33a8f3f23aa043c0a98159208a1bfc74a81a70d22332412680ac834f34e467690051af5024e0418093034e379c6f2843d091210e44c28d150056038c0c941a781264624041409380020134049812199ce1a4473840938106000402680930242038c01583df032610848c58ccd24ca)) (q (ReplayFast.packedGroup 6 0x10f433185390492418c84487bb07ae1542047c40500bb048c02e800d04ce0fb40a98bbd011e02e406e8c1317b6292c5238c0f02ce2e3a06ec0dd22be1e340b885a7030e38120b8c173030e033460640dd8b02037205cc3ad011e02f41f6800d00ba048c5de80b9079610340c4841f02e243fa0c4c0cd174102e684884bb03120cbc8488143011a00bc2f084f1017105ce0668b8c82e3125c0c7408f87da099c006805d02462ef424b81530a7e097c1a481cd02d2023c2d691af181e10f4324857b042d023e04783eb171606e45cf8fbb26a105a620683ff0505054e1ef83dd03a2054c2018be9019a2f9a0a9c1d107be097c1a4840708062fa45cb8be31ffa3eea091c3ed17f200341f683df0242048c2008bd082472ef45b7812f092e103402690bf0e0a3af45ff824b0cc647f416b4121855a0f2c1f6829116dd03760fe8b8c80bb00341f6805d175a2f541918bbf02a6103406e8b8702de0414604804d180e092411a8009000e13ba082c53d04ea473438687250e824d0c07d40dd87be100c5f0405d87da00340a9840d00ba013406e90fb07962eac24b809281bb2ee46a49291178901761f68bab07da003407583ed04ce003402e80dd02a60f2c082840d094a097c21f849707d6419c8ac853d000e1e343cc907b22be1164386857b0cb6409c2ae84d5171504165be8bc71772352421f82750a7a3ed409140dd87be0f7408284030a2216845f38093174d01761f6800d02a6099c0b4805d02e203745ea8bbf175a2dc46028645208903760a980dd081a0134905812103ad037603b821d02e62e945d78b6501ba2ed20b9c17316d22dcc2fc83230a7a3f920b9d0bf0dfe3a540b98bdb24f2303a0b9cf9702e50176006816907da054c203805d17aa2efc5d68b8702de0c8c168881080bb101410e80bf217e1bfc3858e9500b908765b38bc717720ecc6a441fd8b020bc46064171831a05c4408412187be1b242008bd102422daa0ebc4010899054e0a98bd5177e04545d64153843a144c5dc40eb881a12945d5840d177a43fc1e38bf880bb2ef45fc8bab0fd62e12006c26707da01740a9800d01d63b5426040eb8556050479f840d0097488c15c8c02801b0174133827b02a6017413383ed081a00345d28e05058a11140268bdb0a7a1e2c38a804b16fe09d4806404b881a01341e282790b6e012a006c15300ba099c1f680bd16de009400a931303fa00345d98c0d171a091c075400d83fa0fac989840d009a075c2db800c83fb0fac00a840d03fa100c22641fda62610340268fa103af30445d882b51815054e1338ec304ce030c02e826707da103405e90ff081a054c1ff83c117c9054e206804d0942054c7b0901b1e4e108c336825900660ffc7d081d703fa0e6c2f841d787be28c202ec3cb0592017413383ed03ae16c416a8c05175a301c22282df22390b569058bff0cc6308c9248b91175e107c2448b1a83af0b240eb8183827a060c85a810683af01741f681d717f10b46791881a8597103400a90fe858b0b145b442c984ce017415542b196e2005460342ad881a1f22155c40d21fe030e00a80be80bb3b7c206826707da0fac15580c316ea16dc02e8b7907924672061c3cb081a0fb41ef82ab0186013415683ed05560ac2061c025009a100c06183f517a234ec5f442ab87da0f2c20382aa857316dc02e42b1881a013415884a4856b111419182470a7a1402158c0251a762fea156cc0926be2e1a155c0bf081a0134148cc0126be2e1213fd0450e0a3af43c091e908b509e62db867509560f2479f82b11a8a1bc40a9855b08c614a421682bf0bd209e4351427b82ae3f5213bc4452159024e29c8092824714f421f812306464d0c833424d96d620bc5c041ff8a7a07fa11ac11502de409c1b0870c801b003433a8ef0844f20bc734422589a61a7c33b837083bf077c73741dd83ba3a0a08bcc87026234da049c117087e0924049421d825e048c6a44219881a15ec2c9800082e745645d74167825e059c0b941878e16061a108c3df17bd07fe13a8f9883df10340edc04d17fd075e5ff84db24922eaa0e6c6d1177204a45ca41b98e162f0c605818782ee061c7cd41ada62207fa0d4c82f170905c65fd837f02e1061e782807e817302e49ab82fd030d063e8928f6d20b105fe761923482cf19742c985ae829f49246bd404b881a012c706412184a63b02049c0930a39041612f904b00e600bc0b340cd8b0207ba049c3231f45023e2db82230d16076c36b408986ce095477884d504460d5a038c14505ba1b6a036c2dd06124a9c3029129019a0c02033c583150609cc3e1874d1ef9016635285ab0001011e2c1851a807302740e64017808e100c01c80170871011e01c8047002e09a2023c0471dbe005c02c8c52808f00e41ef8017008e172c2b2806707d600e2033c27f1ba9016602c801700ce0fac023817f0af601b402682ad05c6378c6ed8d1307e2404c85384fb24b21c1a036c025008e15ec6f0853904963b12033c0171bd1016602c80172311016600b8ddf197e3724023857b048e499474d8de30e0e013421b92d11bc100e66ec80178072005c02c806718623dc491a4067802e016401c8f71243d016601c8227002d00e601c92b9052900e601280470af6013c02c806d0072019c61883df19aa03840f581f7048614f4890826f0e921e3c3e385750e0e) (ReplayFast.packedGroup 6 0x67a04dc24b0095025e95e8304810f012c41784050b1d012e006840d01d605c40c780170432021c04b80ab015e0f6c20084030502029429c82450166012c8f991150f1e3c7c93885fd0136430c67a409b848a14e43c78741058e3c7c93887930f961d2c1378fc10a2e132c2b8809b087a110c22081c88167142c65a40a5996e4c6c678804b078e4494443824504de32a43c78e050f2e3c7c13081490895025e04380eb031e0864206800d002e05c4014809722da02ac05783db0802064c20180d3014a4c6c65c8ccb092247cc1d185470f2a32ac39a80c7034a049c64f40a5801a00a40c980d30806112411485350352029424891f30f1e1e4c78f87410e961f2c2b8824504de132c88b8fc124e2479404d84c9098a110c37d40a58a6a45b47028557049e49bc3a48ca91e3e1c643a080c70a9a3ccc28b8c9d0986106c05240af810e0034206837b258502ae0c78087081a00341bd8cc0810f0034206818f002e03ac10c80af010e02ac06685e3019a02cc20080fe819b14442008dbf08e23712055c0ab1e322622059c3df0a4238ba055c00d081a005c055816b1b5d02ae006840d002e36c2043c0af01d6063c10c8171010e02ac2f18189015745b4206800d002e14442008d9f1b8a091436a826d131205a46a484870f7649cc077408782e245b405780eb010e06cc0b9408782e245b405780eb031e0864206800d002e02cc05590d1090e41cc3dd92710cb603bc1bf8d49088a021a059c24515a62b4470281f1131205e49388487032102be075818f04321034006801702e2061c1ef80db0166103c3c78f4d019a02bc091840104562bc45a081671b52372492f8d16824703ac0c78219081a003400b80db0166103c3c683df02463742066c40d001a005c059840f0f1a1c2c0cc8df106b63554066872d1c09036e0c383df01d6063c10c800d02e200a404b916d1b92036c057849102ee3cbc8f980090f1e1e5478f87410e6a06dc0c980d3034605140cf41b781d6063c10c8097081a375c02c92331bdd02be0578dd281b7063c0c380eb0432036c6f341a9880632ca0ccc1772399064632d8190830f00340c78186832303bc6a4418f9d8605c20bfc0350bb5051619b8347215101b60a2806c82e3003405d8097801a10341bd83eb19d205c4075921f07d63b0c04b8491131237a20b8d21f1d8605fa04bcec3081a003400b837b02e20fac6fa8cf7012e33dc6fa8189a2da05ce702824f02e505c6206800d002e0fac6e140eb82e210341388189031e03ac1ff83df0a3e3332075c0eb07fe069a0c7c171055106260b8840d001a005c1ff8510830f10340c3417f881a003400b817e830f005c6c7417f87d636ca0b9c597030d03ae20280eb02e20a6c1ff8173081a09c40bf83df0b2e45b42888dff048a33540c3c26d1efa05a43a3417f9bda05ce1ff82a90a221034138916d258a0f7c2c082731bf63df4839874681df052c2344057844200b402b80ef04aa088481e82eb05d20eec15e417187fe05fa0b4c70b0e7e3fba075c3ff01d5056617c919082a7005c6da412387be374c29c8f9a821305340844121801a476c0bf40eb87be03aa08fc4911c490416140926681d700347b88c6881bb42f463440db82ee0d0c8f940bf888a2eaa055c7930f1a1f2c38581b6812b09b40558ea480bb0ce49384053806e01f400e8614801b00342068efc801b0fb40068c008097125c2488cf0801b012c02e85c70096017402980bf001901760b4809507da159402e40bf8b1a0fb45d58a39147a45b40bc8bd2813b09144c84053812a1034006828903210036006804b04ce4d04029804b04ce003485c83ed0aca0254075404b817e0254206804b051209c42c683ed01b6009406e82510a6a444c11787070dfe1d2c3e5870b0ae22e14139809d20be0a8c0cc8a2281bb0254206804b051209c41f686911719012e1ef83ed012a1034133804b17ce13ac12640db80a60fb45b78691012a103414480da812b02541f68210812b3b7c206804d07da300404a80be8183090429e8276812b012c1f684030d222e12047c04d1c55012e029800d04ce0fb41ff809516de012c20184010181012e5de840d009a012c252808f077e0534061409587da099c006805307fe0254200805c812b097405f840d004a2ef4911820917f216dc04a40c384ba089433b85bb097e3bca029c00d253a014a02ec40d21fe12941048bf90a6a16042854053801a099c02982ab081a02249114053801a099c1f68053017e0b2c0ac840d23da3cfc025405384ce0fb420680530186076a029c26707da014c15880bf002a2ecc2278c1280a7003413383ed081a097402992e32445014e5fc8b6f17562e6c9118053087e107c2db827e801b0174133800d023e10341418401024102e6191816f0aa61c348138009000e1ca411d400d84ce3b0c05c82ad001a0fb41e58b6f081a4c4c5d581db208a094c38386ff177a16645c240b987da003415680b88183103487f81a9180102e605c8bb9174a2da45bf8bdb21fa05bc1a086fe817302e45b28b6716ee2d8c08a832302de041205cd313208a1bfc38580b9081a12945c280c1175502e65be935f178d023e5b78bfb1f2e2eaa02ec3ed17f200341f6805d0812023c36480dd03de136c20683df017210041fa8a2b145e059a05cc0b917110376364840d009a2ee45e28bc10173)))) (q (q (ReplayFast.packedGroup 6 0xb84629827307f200b46348c8318be00f429e8177048248b47488c37037e03d43b2406f87ee02c40558c53190e31a413985350b0600f402381f322aa317c06083f9190641ac237868f186e322c0a68679082601ba060c47701770fe464140b9894e19f2055c56500ba476c997405da3b6088401685c31d56472c021805c8103045405c406f8b7e129c502405d87720c74279400f801e36bc007805d013601bc67280311e3645741fc8de51c0635cc7318273018101be761805d9902003e007805d07ee024202ecc4500ba32cc0378bbd00eb0f8c6d0406f81220fe476a897b228a043c6a48d8f1b4234341458db080bb3b0c62240419d56017c02180410a49003e05580811ee2055c02e84a91dca0fe40378e130822003c23292f10b7e16d4307835525c2042c1b1819480bb16a47b890ff0166055c05d80371d86025c7d985830e1a3c7c018916d00ea063c11f8fbf00ba172205dc1571ee202ec0c88ec3019a160c018916d00ea063c11f907302f21eec08d90e5046203aa040c0ab00e212a460d82cd015601c404083f703472dbc043c3e318d102062548b2f07ee0fe4208857b0b86314c1398c83010e31a464585351f321f1c3e692870e2a11140408c3702da08a400990b2832b06ec0de92d7032a3b9a0cfd1d5212a19ec216841508d5003600692cc830b00340c24193801a0fc20c8c00d1465063e0068e00831300346b44187801a2c8a0bec00d159505ce0068bf282e300346d5416b801a391a0b4c00d1bc5059e0068dda82c30034694415f801a39220a9c00d17e905160068ddc824700347254121801a2c7208fc00d1641046e0068ba8822700347224105801a386207fc00d1c2d03e60068e1481df00346e640eb801a2fda074c00d177503860068bec819b00345e540bb801a28da059c00d19b102ae05980ab07ee2e72059c0ab0166311405d8db3019a036e1fb8da0819b0fa45de40bb9daa45146a4897b02c20fe47618d8f196609cc6868db121b23662059cf5f015602c61fb932e815f0fdc63440ab801a39040068da31ebe01c2052cec31b1d026e0068e40812f00346ec4091801a368a038c00d18e9012e7618de4808b003463a8f711b4500360228403001a01c2022c40d014a00360228403009610340068045207a005c0488511012e163401285e7034d012e02284030156012c04880970b1a046c8f9409787be003434a80448097011420180af0b1a024405583df0096026c07083a907463cc404b8dfa815f0034022903d0ad102ae206800d0156011204bc6750c2d011600680af0136025c618809107be026c022840d0096013465e858d01c204141d485b319ad025e04b80af8136003497c80b0812310340068091185a48c404840aba07a005c0e84091808a02440578693016602ac6608ce519ce11ec3aa4091808a012c00680af016602ac0488029133633046648ce70b1a15548f940b387fe02c61ef8045199902be022800d081a02ac00b8cb28157012c022800d217a306a052c04502fa012a04dc40d052a01149674097881a003400b80451965024660d80458096003404883df008a10340268c311c550246022840d009601341674045812e1a440068091008a09a204bc04b1dbe003405d8091812210341f5809b0366025c913409b87d637a4022c04b04b23f6409080250122103402283eb244e08cc2f382f1012f0ffc73640458242012c12c800d05120244016840d07d6489c59d80452056025c04d8e7901d203e408983cb035e35da04dc2890b7645ec9af83ca812f034c0cb83ff0135024604883eb012d0246206800d002e476c025800d081a005c02680b1244d023e26192b280e30f7c206808f00970034206804b06f633ac03880a50d220242052c04b001a10341bd8ceb014a036c057807101de02ac8b6800d081a0a241bd80b308020a0492f80ea815701c406680ab00963824206800d00e20a2400b80ef01fe125c0ee40ff80e20e8c006802d0096103c3ca873501fe064c06981a5034604bc0bb8e8281ff012c03883df03ca18ac71b40eb881a00340388289002e012c0ef84b108ea10a40488273139d02ae03880ab019b1634048c04b012102ae038804b1c120e8c006840d06f60a2400b80ef015603ac0ef81150d1102ae077804b1c12012c0668127015639ba077c04b052503ae84980c7047e197c6c340db80964ac2066c04b1a6d02ae05580708167012c0f040ab892247cc0bb8f671ec90296025800d081a01c4144815280e3012c6f5800d0096013c181800d081a02cc1f580a5044200b402583d321d22cfc73a8045032610040698e7b26be499429e8e09047e02ac69b91ab05ba18bc06f84d7099e44a40668e671a1e01c46bc40cd85ba08040af83288157012c20690e91dda0494382873307fe065c006840d06f6012c0ef847f033d0296055800d005a0292059cec3015f012c64340ab8096003420680171b290296025800d081a0fac87481cf1ce9021e6da8c871ee2399a025c00d081a0dec025808718624b0a043c00d081a0dec967804b809607140434097801a14446188db2810f0034043828f012e021a04dc40d1a6a39b42198664812f476c00640878872012c043809b07be00542888e9b0e021e3c2ef8707001a088491487050e661bdc2068545023e3cc40bb8a0f012e170401a826b2056143406983cb0256) (q (ReplayFast.packedGroup 6 0x54c1398035167a2cfc73e858b0106382401682291862066c0098e29027e08540904035858600d474e4153802e00e45978131017a2b946f58def0a6a0e341e5802d0452066c009813f1aa24bec0a6c3f91bcd00e6098803902a60f840a68dce82a7005c0a983f707c238a201cce751bd22ce459a803882a7131c11c41318d2204c400b8de907c20fdc6e741318366005a090c5411d71009e110802680b710f4099829f161d009e00a802700b601140d58e7507c2476c714405b808a06d2013c187002a05ac04c8027005a096414480bd03c6176c02d8ea91eb6400c15b867f2639009e0168259013604cc02f81631d52009a04fc045013e02f40898ded0242011400a8e7b02ae057a090c045002a39ec0af83f907ee01845c1411f87ee2e0a089c0451801027e02282890142027a06ac13111b9028602283f706be38aa04fc01702a5002e05984eb001609c201fc58315064194265400b80163b7c038400b8406101c04b817d012200940b5815f0272064c050803f0016044c2c381eb04de090c0fb87490a120a82005c02d004a048408f84d5045214f412191210e0e1bfc38186f70a76410c38d90a11d62062400581bf0386070434181e903ce05841698263024a029c04f818f083a0352050c09702be0384050811307d2100c07c40a181c2024401284d50486448480087070e06111437b871b03124284758831f001640ec0b080ed030a0494050880c832704e4109809a82fb025c0af801701c2101c09c817d004a090c89090010e0e111437b8189267642820bec15f080e04e400b80e1012e026c21e9000828b398c8d88dae810314fc4ad93451cd5000629f8091027201c404d81770a7245b40c78249010206248b58257012e00041368ad481cb0514072416797f62eac2ce8bf8824736d45ff8e6f03b2399a04acd5904da090486240939f4e3eaa022c4010089013638a8faa808b0fec2028093009a05ac0228071002a005c14140458272024c07c803d009a05ac090811f008a308c04b8017000203841f78113034602540914093880a024407c803d009a05ac02280770272024c0388025203e283c1b6818904a6026c081818e812701340b5804502ce024c04b4167812204e40b381930135059e09c80772126031c11f817d0311024e048804d02d6011476a934f22ce026c1a28207012606220a2c13b2281044621e819320c648f46e440458236011206ec3f701b904167128f871ac50256122817d1f7e3f0c2e48095088611041d2839f099213142ea40ff87ee3892022c3fb2576011207ecbfb06162ef2022c3fb008903be042811102de03f2022c04501c1016669b80151a1901161fd8161008a100402c809706be03e202cc045080205ac07c8015007a02441858405027101161fd8401039a01c4022816b02c2100402c801701210166202805901de03fc0c9810480b300a401e8059000209142e48145074609840c74145807a09147f481c9012a1c3410584c30e82079c0df905a80b305140b38539247501160b0922700e245b40c7804501f2049c20280970272016419a849302450736761807081c7038c8e540018af61654000417d8a7209b40be4079864601e20e4c24522c9071629c824b1e79042e1d1810a834b1d0c719410b84da042a0c9c26d02ee10f403f8fc10e1901e613680790fe105f6222861f20d503ae075807e80230d340084171831e090404040d98442036202ec3fb00b900660be8ac902e2139c0d2819315061eec39f8018834b35249248193a4be063a0bac5650502064c43a40a386920fe4051403b8b0614d413983a3049e011c7be91750e921d1c0bb81751e3e1c2c3d1854f21ca3a9c75b81a50fc6131401d86f90f6e138a0dcc19300fd06c61fb8c4e80af09d446a404385022352019c2890036088412c85bd00660aec16081b102b20ebc0218056835b0aec160838b035900ce0198221037106f611185b709aa1b5c77883671eee3dec36c8ef9262d06ee8178f2a83730b0415d838b26220a1c17f84e1225106c61c59311036101068ed8221005a01020dbd07b0e1a409a020c5c3008106d603b82590b7a08848ee913305760f0c1da81b11d42010e021828683672cbc2da84d504523d743458eaf0ab506c61108259005a3f6c80141af82aa42da0d5c22123b600b45978eab1d5a170c7ae804325560ee20d4c15520c1069e13985350b061f8c2a7916f054642743b7874e834b14d48e740a38286028a0d1c04d00b10656027827c820f149c38640cb8b7212b2030c3f70b864ba43b88b2f261208b40308013085210440d89293036a06ac88280cb1f5a041c2ac8419072e0e441bb419182da46ec1bf4179895210420abc4a90b7a10420a6c3f7002d046e1fd804c822b0e8c140810b8666065c0b7883105e621ca075d0550e1902c676180b101660fdc6608ce9199a03ac1f48b8481d745b4664914507f2329c9168ce681830e8c0b78115019902c68b68ec301ea3b7c1fb80b11bd2389c0608e06816302c413983e11bf603ac71440f5822645b40c78ec3012e09cc2c380eb02d640540a58fdf031103ae2c3824f1efa419495740cd833a417a060c0471ce902c61f08dce80df01bc64040ab8b86088c01691db1d5a3aac8e584110086128c1dc92ab0c6e46d2037c00f00e20fdc0d18c1b07ee065c05580b100de13542da82290d16) (ReplayFast.packedGroup 6 0x194019808280cb039c0c04053801201941f08d3500a636ca032c565007201dc0cb882f0066286a02cc02500b2019480f83e11aed019602c800900ca34140298d4880cb01641fc807700ca140c6d8844500b5019601c8565002a06d450d405987f209d4012856500720a240048d631a4204140808da1079605440da80d880a7159401c92e9002a06d44ff4039808a00e40af8691012d00e6022803900a637b402c8d5107f2379c7c3817b088a363c7ab8dcf00b709d40f6818a80b301140298ded15ca006c01c935f24ca0f2c11f806c80a71a44050403d87ee38aa01cc045001234e43488d14806b01146db40279bce0fe404b401d808a34e2006c01d004e00343488bcc801b00740138bfb00722fe4012800d177a00245cd8167011a10f40298bff01c2159403b80350079014e0128a3d147205940798bcd0e12005485f8bbc8073019401c870d0e023a6c02c84d500a5016611f91e3007b4d7c5e9403981c200245cd8039007a0fdc5ef405381c20fdc5fe403980f63fe40b691bb1755007601380090072007469980591a6100760138691004e0074029803900b23792029c6911bcd007601c8027003a014c02d83ef26be39b40448e0480b7398c2278d7480a700e401b802700a601647d48d7280a7007401c802700b2014a01ac13f0069016629e804d0f7100d612e85bd23ba3bfc01a405387de4d7c73280891c05007601c802700a6016c00e8535002a460402c401d803a399c3a98d7880b70f8c14480bd00b6005409d8b3f01ca38a202dc027007220bc0914059a08a0eac37f81771f3636ba029c82f1cdd00e601c813907c603fa01cc0270d22014c0b6817b02ee01640c891bb0312354400a803880b300240b08d151a1a055c02c4053804e002403180b50756014c0b08d1500b63464129812b022e055c686405b80120fbc4178d3525b634da029c0271e561c3405a807700a60f2c02d807501223e1c081818880eb02d411f807522f616f42da918680eb0f8c417931480b71de411f805b095201d478e8015086a023a03ac4a90da6106c8f184c30151016e04b801502d645ec2db922280a74d7c013403981aa35e2013c009022600dc022815f1a7239c401c80271c16014c05a83ab069e094c6f68e7b02ae04ac6db405382da05ec8dd8d7a804f044c02280391ce200dc0298d7b1f0e41ac6db815f004e14e46f681571cf5014e08980450072002469c815f00ee46ec0b680b5004e092c6f68e7b02ae040a01cce7116862d140048d3902be007401b80771cd200e43a98db71af6023409d80531c1604fc19586a3004e37b400a83bd1cf6030c2de825d006a39fc8ee8159056607542174053803a1d4c6bd8db7001234e409b91c10755009e1368052801b423402d86fe801300341fb80088007107c319906d0005003603e800d004e01d203ec027001a01f45de407f847e08a49108e9c80fb0024022800d004e02646d08db700fa363c1f080411b6501f6121845080cb20bc5ff405b8f121c2c02d40399cd20db4738400d801a00e46e78039001a3bb437f870b008a00f41858065209e37da032c3f9001100e601c807d007a0f8c18583e1007a019203eceed0dfe1c2c02280091c560fe40cc8e2480cb00241fc8009004e03f402e8e6c807300e477686ff0e16413c0328039001a3bb437f870b00120fe46e987b904ea2f8c0bf807c80cb00e477686ff0e16066201cceed0e0a3af437f870b008a00e40bb8da9034900e60228121001100361368eed0dfe1c2c74f80450d2238aa004c02701223bb437f870b008a057c092809900ee002404d8429001a05d43dc827524ca038403e823f000e088401c4009804e024477686ff0e161c1c37b804502be4d7c13a853d031e01f403f800902da05bc11e8189063e042202dc48d087a05dc7cd856d20e9009e032805b0132009c08c8141012d04663488118828300541e0816a804f016c08c80270136420c8534131905e05aa08cc05b01ef01140af406580b6009c027922280b7009c01b802300ca016c02280f7023239a41618de48233016c417805b008a03dc0138ded07f2011401b81cb1ce103de02d804500ca4b5407b8133214e1c1475e81191cfe3d64090c3f91ce10466417805a81ef0114113405b80ca009c027805b07ee3e52067d281118e0e7477d869b0d75027e1fb8e2280b70fe401390a70dfe1c2c02d83fb261d016e01390a70dfe1c2c21e805b07f6027c053c5bd0822121c4c2405b80b62a8c6f5405b82361ee402d409f8f7239ea047c3ef1ce9019601384a900ca023c1fd809f02da3cac3868701014e033c6bc40a78952029c9508099033d029e013808f009e438a04fc08f07f201942548027006e027c0538d79019e1bfc3858eb701ab055c6a840cfa1da45e46ac40a7895202648ea90952166183c98c409f9af639ec73892a10282492c8598e0b09a6033c06a408f8952023c8ea865b004605e42bd81c4811f01141fc8065004e00dc011808f058635440bc85c307ee35dc1f48d6280cb008c08c80650dfe009c38580f70f720fec01383f9011f39c47bc8d7a810720bc714405b954637b201ac5bd0531009e0138035002a2ffc01a802701c216f41fc8bfb082205e4243805b17f100d601a8027179900e682287030e36008c20f9013011e029a01ac691013d009e04f8023004e005c0988039165e))) (q (q (ReplayFast.packedGroup 6 0x1dc009c0b1001d004698a80071d8601dc064915d1c1200447af91451bd636d46bc826d07f60452008c0031ccd00362c587110f4e1c4c3e5868f092605dc9128f98800f000c004807700de0fec64440038006005c0198ec3001a001c92f804300ae004c6a88bab1ab20fbc7d9812f0746019c6bb870d0e2635e42da84d50ed21d2c132910f012a196c120820b0021004e02b800300663b0c0218013179a00dc00c40138006015c139853d0025015e0198017000e497c022800d1d86000c6f68d7b1c1614ac09040438066001c92f8045001a3b0c00180770502010c6f68d7b0216382a021c033002e3b0c003925f1dbe25ec087914f047e0fdc00680030a7a09d4020843f02de03aa020cd511ab2358c0238d78800f00340018197006611241f384490852011400680331d86000c0cb807701da015c0038d051aa22eac07880d704e6010a003c057000600cc761816f00b2001c01b92e700822f3202cc0030032015e022800d000634e4600835d1af50036019872d1d86459c0068077008a0a0400184490852015c136887508ea107c69c803f1a31015e00180171bd604440a6400d80ee011401980171d860a043968003032e112413280a3229e10a4076800d1bda26c45e6819500ad00362248429006609948a78077008a3b0c140826d001a2f4c5cd8241083e2642006c26d0006065c0198265229e03b4224842900ee01147618281006e003468c824100b234e40fd8d3480b300cc1328003002e135402c85b5221d016613683a304820a744c7820b2109000e00b803300b2000c02d8db51b6616d426a8b6080b700cc001805b00c235e4034c0311e350186001806100b600cc772844908ea34dc214856500ee10fc08e808504ea419c70481af0351018600b83fb0066000c76f8e7a8007000c030803322ba00cc772801d008a382c09a84490852107c40f813d029d0186019915d00060184036806900aa0164019801708922f4c703914f165e08fc0408f6880d301b40308033002e000c21f843d00d23ecc38687131e3e1d2c3e58edd034d01a6034836903062fea036c06115061eec29a8033002e000c0188f1b1f364924034c3f91ae9018601980031d8645741e580311e3649246a840038066029401a80591b6600cc2c18003177a3ecc02a870d087e3c7c6a48a830e5a3662001c031089225ec11491cb22ba043c75480d31b3249d492492711a921efc8b3871b0ef6000c686405987c20164022803300d23b940308e2b1a4214d42be84c7055e3b6c331823f1bf60554039406981b6005a030c3f7002d01661f0805b00b1017e77280a480b73b7c0194059a62a005a019c0090066311402c8c8302ee10f40228c89002e016c0574033802e0fe4019404da08e3eca019c009006601146448c870a6a005c6418f9b0f76017c642804d16de2cbc645854b00fe1df2026c009010e0024641805f190a00cc0228c89190e10f400b806116de015462992d50099019634780ce80c3002402f8c311909017e0048033008a322464385351f361ddc1f784c707c22dbc3198c691eae309a026cc8b0d1e15fc2e180ce8067005c1fd8009002e02ec004803318a6013421e805f04c601846428319054e071c64540618012005c1fb83e118d1013600b800900c2322c065804c80c3013421e805f00121a3c24580610b16317c33086cd100a200c7a6870b0f123ecc85d8b6f186e1aac22a91c5184d0186019800918a5013602f80330012018462287570a7a0132030c43d002e002461f817700b606c202fc009191100ce0048033008a3222019c017001214f402c8c83087a017c5b78fa1190a024c62292d519161614019405f80120164641843d14de159400b844901ba017c0308c4502ee016a02fc009002e4cb406e405987f2005e00b8053801201c2019c53d252e07fa00bcec3002d006e21e85350065006629e81b6802f006c8b38097003603dc00c801702d6062404889a90a7a05c200bc097003603dc00b816b031203844d48fb3020e063a00cc019031e497c00d40198a7e025c00d80f700a6019c00c805e80373b7c00d818f00b2025c0b580f700ce024202fc0f700be1eec3858fb302e6019c074405f81ee2a0c0b5405980b205ac00b805f006e038202fc0f70036063c04b8eb70e1a1d041f28189027a405202cc01b031e025c029c01701ee2a0c3dd870b1f660382019d049156d006e00d80910066199c0b5401b81ee025c139804500ee0584094801b031202140b792e700833a4c82f403380ee011404b828101ee09cc224826102c210a420f809c803705247db401382de41ec0fa400d81ae107c46a40098036002404b869100250026004800d00660ffc7d08bfc807301a47478b508067004c098801b80120fe40064013801200341fc80f68013004c01c80f707f601dc0048033002600e407b83fb1cf6092c29c8e9b0e0e1bfc21b801b1cd2017408f401b81ee0fec7cd8e710036131c0558e76803715342a8857b0cba10442518e7e801300e400980f707f6002469c92e91eae2e0a009c5650072014c02c801303560102009c03900a608b403b80590b864a4c009805f0aca0a2400d802b01be08dc0d6405980b200e402980250012058407c92e90122407c417935f031205ac044818e80b3476c01c40538072476c913856500720a2400d800900ee01640298d211616) (ReplayFast.packedGroup 6 0x3d7c02a4041847e010c02680531c26105c8b68040809b090c021c23f00ae019c709824b00a500de006802f006e16d40bc8054806f00dc01ec00d00a900de01d8009005e12a408d83f700a23b7c029801b2246067c01b803d09ee1f1c380918b090900f6026805f0486190403040379dbe014c02d84530086190401e400d80a20034018c029002f018c017400d801a004e1fd802e801b1124017804700263b7c029804b00120034008810d0039004e00d801300a645140258071003d004e2248047005e006c009800909ea013c09290450e0e1bfc3a587a9006e00c4025801f004e004429a853b04a2005c3b087c10bfa110426287870e76006400e83a91f22124c34782a50c5a1b3a00cc02f094e0062009c01300a60494004804b003e00ec12887da8027004c0254047805e01748ed8000801b129c2dc800c800f001c023406f804e128c00e4015802a0152034c02900c70f8c034403f887a14d40128fab251a4bf4384877700d615241ec4039848607e2014c03907fa0382010c027080e006e1fc802e802711240318012801f01cc01f872d003600e403680210052003c29a807501ae107c0374075a4be0142034c3f700b100fe014800f007e0112014c05500d200a4039cec3001100a68ae8045001e2a0c3dd915900d9003e031800f00063b0c8b68009008a160c7a9814b24de01b200dd14f047e14d403a80070052006c03980510c663b6c3bf8583086e15443318f3480e7453c11f825b00a214d476d85830011006e00d802980ea001c4bd815b02863b0c022806d2506002200dc02f07f201cc03a8007005201540288027227e006c0224073898600bc1fb8029032e01cc0004075805e25ec031844902ba052c00783f900e101ce11491cb1d3a3aa4062830f206101c629a8051004e48ac036406f887e1c7c812400180022b5a036c001194d019e0008cc280c30004665405f800232aa02dc001194501660008ccc80af00046564055800232ca029c001183501460008c9a809b000467c404b800233b2023c00119e901160008cc8808700046634041800232ba01ec00119a100ee0008ce8807300045c2403780022a4201ac001152500ce0008a8e80630004546400b88120004005402f800202ca013c00119cd005e12880388023001c008857b002e104200fc00119d5003633a800c803b000467740178002162c2538cee80230ff4004400d8ac208fc056400980023302003c00307fa00042b2800a80073394000c003008600040258043000600040308007008a39a40048e03001a2fe401b8fb30e1e1bf492f915b0e5a34c40878d73003e035c0b7871700a203341eb8297009900360018001001201647014009800201840038045000639a404d8047013d000602180070006002403b800d001e005c8b684f50022000401d818e80030044144807700060024006800f008645b400b8001000e14fc00e914507ee472c02083f901a60304702401d80860034008807700060024007916d04e6001c2c18001004e3ecc389874b1efa0072013c0110086003400b84f5000601dc004916d001e001c01d8bd2803b0fe47024011800201bc013400d808a057c0908001800e011400680431dca11b403b801d018e00bc6bd81910002004401b916d00f2382a017c00d00860074849823f1dca11b403b80c703220004008800700060024007805722da00cc6ac401d801a010c7728001002211b40038045000639a46d781450b0609cc389874b24be3df47014011808600340048003099a0004236804500ee3b94761805f018e37b48d88d510e2a111400e4001801a000c0048001099a010c0ae8ec312f62f32000c00d08da001c0018009008600bc0088055032e0002008c00d0086001c02280031dca00444bd83f702ba056c7118e691b5e011c7014011808600342368007008a000c03b8bf91802019c06380bf041d003602180530062003425380110172081200ec0f3000d00460188053001a129c0218011002e00662df8410802300c40228d7b007a11140298043003a011407780351ee20f8c600400d80863b0c001800900ee0044007801100a6010c00c916d001900660bb806d00a6010c00e8def092600644bd8bcd04fa06ec8b681a08033001c00e80110a6a48ac029804302963542008c06d006a01b4029804322da0f44022852f1bda05dc029804322da001c00885951fad00460bb806d00a6010c00e846d008a01dc70681270032016c4bd8c14801b05dc0038011001a0daa037cec30085004628a801080db010c7af805280cf0114001800900ee003c600405380a601860228003001201dc0078e6880a7010c761805280b705dc06b819d2361014e02280031cd2010c00e8007000637942c1875704e61c4c029874b1ae63df43968e0280b3158c021405787460042018c057008611b40038003001200c40004057832e0156001800900ee003c07b4053810a087a021c0450006002403b806f191100760018d310012309c00e8ec31ebe45b400380171a1a345468c84f5007500ce22280548033052c0c688368023001c1398a3e801b1d5c139800c800f001c0b58053008a000c00480770062099480a810f01ee026c00780f522da424c8b581bd031e05840c4808502de01dc0228281064603ec39387110022042c0b4401180ee06e2003c0071dbe004200bc0030012)) (q (ReplayFast.packedGroup 4 0xbb405b801d0cb60cb4142400f8a6a003482186ff2182038c02a400580063b540064001801a00040298ee51d86007c0048055001e012c92f804522ce01b43138405004d000600080050062476c1f08058800b007c000803b005e004c03486a50a72092c01785c3006a00cc00692e9086a08b402a806f206604b421e83b7041a0afc002933e802700ec224800d005e005c01492e91d6610d2000c01300aa00340188f5701c60002009c025025a004c03580230e0e10dc004801f1d8e00ea011c009005e04b4012806b0dfe007c30d8539003a16fc7cd806f0821003600d800c8027092c1218066801b004c0068003004e008c028802f087a00dc02980a7005900de76f802c8047009c0118051005b012c00f841f001e014c099803e8047009c0288edf00a6008c099804b0072002200ac3f7005d0036006802d005e16f40bc803c801b00b40068ec300a6005400f402d8012003401b80410086007c0098055009a013c025802f02f215ec2548b2f004a006c29a80570cb640e479b87bb021e4b84232909b004e410c0178179009201b401683270335015e01784a9004a006c8ea92f1021e01ac37f90d3004e1114036404f803600a40258027005e12a401285830a6a3cf432d91d51e161bfc82183e307ee016a026c02f07ee0002021c053001a) (ReplayFast.packedGroup 3 0x2002c1fe8001805e0fec025802108da000476f8053004a01340178031001a16d40018007000a1044974822d096644ec69d8044800b000c003802100023b7c029802f009a0014597821300a900160048003000e00840e9801c80070084236804d005e00c400085b508920174008801900ca0072000c02f07f60004001801f000a014c0188047001200340158025006a00cc025801500b20f8401d801b004e003c036903b028e1814269819b001a051c302808d207646ec00485830a6a006c128802b0116086c14691d700323cf4212874501a2))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok25494 : (runProg 6 (evenMask 217) (s25494,get4 s25494 0) p25494).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H4_R1.H2 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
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
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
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
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z732 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z733 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z738 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z754 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z760 := (m.upC 14 1 [15, 30, 46] (by decide))
  have Z766 := (m.upC 14 1 [12, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z802 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z910 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z911 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z913 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z914 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z918 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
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
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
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
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1066 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1097 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1103 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1104 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1109 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1110 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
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
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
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
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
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
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1295 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1331 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1360 := (m.pinC 26 0 (by decide))
  have Z1361 := (m.pinC 26 1 (by decide))
  have Z1363 := (m.upC 26 0 [27, 30] (by decide))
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
  have Z1393 := (m.lowC 26 1 [27, 24, 30, 18, 10, 58] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1477 := (m.upC 28 1 [29, 30, 60] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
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
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1615 := (m.upC 31 0 [30, 23, 63] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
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
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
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
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2162 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2296 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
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
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2403 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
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
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2558 := (m.upC 49 0 [53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2578 := (m.upC 49 1 [51, 53, 57] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2582 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2585 := (m.upC 49 1 [53, 57, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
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
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2708 := (m.upC 52 0 [53, 60, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2714 := (m.upC 52 0 [54, 60, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2831 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2861 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2864 := (m.upC 55 0 [54, 51, 63] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2867 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2868 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2873 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2874 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2876 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2877 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2879 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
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
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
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
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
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
  have Z3281 := (m.upC 63 0 [59, 55, 47] (by decide))
  have Z3282 := (m.upC 63 0 [59, 55, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3288 := (m.lowC 63 0 [62, 61, 55, 47, 31] (by decide))
  have Z3289 := (m.lowC 63 0 [62, 59, 55, 47, 31] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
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
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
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
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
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
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3887 := (m.bitC 63 0 (by decide))
  have Z3888 := (m.bitC 63 1 (by decide))
  have Z3891 := (m.bitC 63 4 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 49] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 49] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 49] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 49] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 28, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 28, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 62] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 42, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 47, 49] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 49, 55] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 49, 59] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 49, 61] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 49, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 50, 55] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 49] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 49, 61] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 50] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 50] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 49, 50] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 49, 59] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 50, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 50, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [24] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [24] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [24] 1 0 (by decide))
  have Z5969 := (m.poolC false [3, 15] [24] 0 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [24] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 23] [24] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 29] [24] 1 0 (by decide))
  have Z5993 := (m.poolC false [3, 34] [24] 0 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [24] 1 0 (by decide))
  have Z5995 := (m.poolC false [3, 34] [58] 0 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [58] 0 1 (by decide))
  have Z5997 := (m.poolC false [3, 39] [24] 0 0 (by decide))
  have Z5998 := (m.poolC false [3, 39] [24] 1 0 (by decide))
  have Z5999 := (m.poolC false [3, 39] [58] 0 0 (by decide))
  have Z6001 := (m.poolC false [3, 43] [24] 0 0 (by decide))
  have Z6002 := (m.poolC false [3, 43] [24] 1 0 (by decide))
  have Z6003 := (m.poolC false [3, 43] [58] 0 0 (by decide))
  have Z6006 := (m.poolC false [3, 45] [24] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 51] [24] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 51] [58] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 53] [24] 1 0 (by decide))
  have Z6021 := (m.poolC false [3, 54] [24] 0 0 (by decide))
  have Z6022 := (m.poolC false [3, 54] [24] 1 0 (by decide))
  have Z6023 := (m.poolC false [3, 54] [58] 0 0 (by decide))
  have Z6025 := (m.poolC false [3, 63] [24] 0 0 (by decide))
  have Z6026 := (m.poolC false [3, 63] [24] 1 0 (by decide))
  have Z6027 := (m.poolC false [3, 63] [58] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [24] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [24] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 12] [24] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 12] [58] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 15] [24] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [58] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [24] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [58] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 29] [24] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 29] [58] 0 1 (by decide))
  have Z6065 := (m.poolC false [5, 34] [24] 0 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [24] 1 0 (by decide))
  have Z6067 := (m.poolC false [5, 34] [58] 0 0 (by decide))
  have Z6070 := (m.poolC false [5, 39] [24] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 43] [24] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 45] [24] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 45] [58] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 46] [58] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 51] [24] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 51] [58] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 53] [24] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 53] [58] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 54] [24] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 63] [24] 1 0 (by decide))
  have Z6110 := (m.poolC false [6, 15] [24] 1 0 (by decide))
  have Z6122 := (m.poolC false [6, 23] [24] 1 0 (by decide))
  have Z6126 := (m.poolC false [6, 29] [24] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [24] 1 0 (by decide))
  have Z6138 := (m.poolC false [6, 39] [24] 1 0 (by decide))
  have Z6141 := (m.poolC false [6, 43] [24] 0 0 (by decide))
  have Z6142 := (m.poolC false [6, 43] [24] 1 0 (by decide))
  have Z6143 := (m.poolC false [6, 43] [58] 0 0 (by decide))
  have Z6144 := (m.poolC false [6, 43] [58] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 45] [24] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 51] [24] 1 0 (by decide))
  have Z6158 := (m.poolC false [6, 53] [24] 1 0 (by decide))
  have Z6162 := (m.poolC false [6, 54] [24] 1 0 (by decide))
  have Z6166 := (m.poolC false [6, 63] [24] 1 0 (by decide))
  have Z6170 := (m.poolC false [9, 12] [24] 1 0 (by decide))
  have Z6190 := (m.poolC false [9, 29] [24] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 34] [24] 1 0 (by decide))
  have Z6206 := (m.poolC false [9, 43] [24] 1 0 (by decide))
  have Z6210 := (m.poolC false [9, 45] [24] 1 0 (by decide))
  have Z6222 := (m.poolC false [9, 53] [24] 1 0 (by decide))
  have Z6226 := (m.poolC false [9, 54] [24] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [24] 1 0 (by decide))
  have Z6250 := (m.poolC false [12, 29] [24] 1 0 (by decide))
  have Z6252 := (m.poolC false [12, 29] [58] 0 1 (by decide))
  have Z6258 := (m.poolC false [12, 34] [24] 1 0 (by decide))
  have Z6265 := (m.poolC false [12, 43] [24] 0 0 (by decide))
  have Z6266 := (m.poolC false [12, 43] [24] 1 0 (by decide))
  have Z6268 := (m.poolC false [12, 43] [58] 0 1 (by decide))
  have Z6270 := (m.poolC false [12, 45] [24] 1 0 (by decide))
  have Z6272 := (m.poolC false [12, 45] [58] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 46] [58] 0 1 (by decide))
  have Z6280 := (m.poolC false [12, 51] [58] 0 1 (by decide))
  have Z6286 := (m.poolC false [12, 54] [24] 1 0 (by decide))
  have Z6308 := (m.poolC false [15, 29] [58] 0 1 (by decide))
  have Z6314 := (m.poolC false [15, 34] [24] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 39] [24] 1 0 (by decide))
  have Z6320 := (m.poolC false [15, 39] [58] 0 1 (by decide))
  have Z6322 := (m.poolC false [15, 43] [24] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 45] [58] 0 1 (by decide))
  have Z6329 := (m.poolC false [15, 46] [24] 0 0 (by decide))
  have Z6331 := (m.poolC false [15, 46] [58] 0 0 (by decide))
  have Z6334 := (m.poolC false [15, 51] [24] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 53] [24] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 53] [58] 0 1 (by decide))
  have Z6346 := (m.poolC false [15, 63] [24] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 29] [24] 1 0 (by decide))
  have Z6458 := (m.poolC false [23, 34] [24] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 39] [24] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 43] [24] 1 0 (by decide))
  have Z6468 := (m.poolC false [23, 43] [58] 0 1 (by decide))
  have Z6470 := (m.poolC false [23, 45] [24] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 46] [24] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 51] [24] 1 0 (by decide))
  have Z6482 := (m.poolC false [23, 53] [24] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 54] [24] 1 0 (by decide))
  have Z6487 := (m.poolC false [23, 54] [58] 0 0 (by decide))
  have Z6498 := (m.poolC false [29, 34] [24] 1 0 (by decide))
  have Z6506 := (m.poolC false [29, 43] [24] 1 0 (by decide))
  have Z6508 := (m.poolC false [29, 43] [58] 0 1 (by decide))
  have Z6510 := (m.poolC false [29, 45] [24] 1 0 (by decide))
  have Z6512 := (m.poolC false [29, 45] [58] 0 1 (by decide))
  have Z6518 := (m.poolC false [29, 51] [24] 1 0 (by decide))
  have Z6520 := (m.poolC false [29, 51] [58] 0 1 (by decide))
  have Z6526 := (m.poolC false [29, 54] [24] 1 0 (by decide))
  have Z6570 := (m.poolC false [34, 39] [24] 1 0 (by decide))
  have Z6573 := (m.poolC false [34, 43] [24] 0 0 (by decide))
  have Z6574 := (m.poolC false [34, 43] [24] 1 0 (by decide))
  have Z6575 := (m.poolC false [34, 43] [58] 0 0 (by decide))
  have Z6576 := (m.poolC false [34, 43] [58] 0 1 (by decide))
  have Z6577 := (m.poolC false [34, 45] [24] 0 0 (by decide))
  have Z6578 := (m.poolC false [34, 45] [24] 1 0 (by decide))
  have Z6579 := (m.poolC false [34, 45] [58] 0 0 (by decide))
  have Z6582 := (m.poolC false [34, 46] [24] 1 0 (by decide))
  have Z6586 := (m.poolC false [34, 51] [24] 1 0 (by decide))
  have Z6590 := (m.poolC false [34, 53] [24] 1 0 (by decide))
  have Z6594 := (m.poolC false [34, 54] [24] 1 0 (by decide))
  have Z6598 := (m.poolC false [34, 63] [24] 1 0 (by decide))
  have Z6601 := (m.poolC false [39, 43] [24] 0 0 (by decide))
  have Z6602 := (m.poolC false [39, 43] [24] 1 0 (by decide))
  have Z6603 := (m.poolC false [39, 43] [58] 0 0 (by decide))
  have Z6604 := (m.poolC false [39, 43] [58] 0 1 (by decide))
  have Z6610 := (m.poolC false [39, 46] [24] 1 0 (by decide))
  have Z6612 := (m.poolC false [39, 46] [58] 0 1 (by decide))
  have Z6614 := (m.poolC false [39, 51] [24] 1 0 (by decide))
  have Z6618 := (m.poolC false [39, 53] [24] 1 0 (by decide))
  have Z6622 := (m.poolC false [39, 54] [24] 1 0 (by decide))
  have Z6630 := (m.poolC false [43, 45] [24] 1 0 (by decide))
  have Z6634 := (m.poolC false [43, 46] [24] 1 0 (by decide))
  have Z6636 := (m.poolC false [43, 46] [58] 0 1 (by decide))
  have Z6637 := (m.poolC false [43, 51] [24] 0 0 (by decide))
  have Z6638 := (m.poolC false [43, 51] [24] 1 0 (by decide))
  have Z6639 := (m.poolC false [43, 51] [58] 0 0 (by decide))
  have Z6640 := (m.poolC false [43, 51] [58] 0 1 (by decide))
  have Z6642 := (m.poolC false [43, 53] [24] 1 0 (by decide))
  have Z6644 := (m.poolC false [43, 53] [58] 0 1 (by decide))
  have Z6645 := (m.poolC false [43, 54] [24] 0 0 (by decide))
  have Z6646 := (m.poolC false [43, 54] [24] 1 0 (by decide))
  have Z6648 := (m.poolC false [43, 54] [58] 0 1 (by decide))
  have Z6650 := (m.poolC false [43, 63] [24] 1 0 (by decide))
  have Z6656 := (m.poolC false [45, 46] [58] 0 1 (by decide))
  have Z6660 := (m.poolC false [45, 51] [58] 0 1 (by decide))
  have Z6666 := (m.poolC false [45, 54] [24] 1 0 (by decide))
  have Z6670 := (m.poolC false [45, 63] [24] 1 0 (by decide))
  have Z6686 := (m.poolC false [46, 63] [24] 1 0 (by decide))
  have Z6688 := (m.poolC false [46, 63] [58] 0 1 (by decide))
  have Z6690 := (m.poolC false [51, 53] [24] 1 0 (by decide))
  have Z6694 := (m.poolC false [51, 54] [24] 1 0 (by decide))
  have Z6700 := (m.poolC false [51, 63] [58] 0 1 (by decide))
  have Z6702 := (m.poolC false [53, 54] [24] 1 0 (by decide))
  have Z6704 := (m.poolC false [53, 54] [58] 0 1 (by decide))
  have Z6706 := (m.poolC false [53, 63] [24] 1 0 (by decide))
  have Z6710 := (m.poolC false [54, 63] [24] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 43] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 45] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 46] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 29] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 45] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 53] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 12, 63] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 45] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 46] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 45] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 45, 46] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 45, 54] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 46, 53] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 43] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 45, 54] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [6, 9, 43] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [6, 9, 54] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 12, 29] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 12, 43] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 12, 46] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 12, 54] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 29, 34] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 29, 43] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 46] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 39, 46] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 45] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 43, 46] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 43, 53] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 43, 54] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 45, 51] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 45, 54] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 46, 51] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 46, 54] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 53, 54] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 23, 54] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [12, 29, 43] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 29, 51] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [12, 29, 54] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [12, 34, 43] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 34, 45] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 34, 63] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 39, 54] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 43, 45] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [12, 43, 53] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [12, 43, 54] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [12, 43, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 45, 51] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 45, 53] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 45, 54] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 46, 53] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 46, 54] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 51, 54] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 29, 43] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 29, 54] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 43, 45] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 43, 53] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 45, 53] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 45, 54] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 46, 54] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 45, 54] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 46, 54] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 54] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [29, 43, 46] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 43, 53] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 43, 54] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [29, 45, 54] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 45, 54] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 46, 53] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 54, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 45, 54] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 45, 46] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [43, 45, 53] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [43, 45, 54] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 45, 63] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [43, 46, 53] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 46, 54] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [43, 46, 63] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [43, 53, 54] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [43, 53, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [43, 54, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [45, 46, 51] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [45, 46, 53] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [45, 46, 54] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  intro h8 h21 h34 h36 h38 h44 h72 h82 h85 h103 h108
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u21 := posOk (f:=f) (i:=21) ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mpr h21)
  have u34 := posOk (f:=f) (i:=34) ((cell (p:=z) (x:=33) (s:=0) (by decide) (by decide)).mpr h34)
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := posOk (f:=f) (i:=82) ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mpr h82)
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u18 := (R u82 Z883 82)
  have u27 := Z1360
  have u91 := Z1361
  have u98 := (R u34 Z1712 34)
  have u100 := (R u36 Z1818 36)
  have u37 := Z1871
  have u101 := Z1872
  have u102 := (R u103 (R u101 Z1889 101) 103)
  have u97 := (R u103 (R u101 Z1894 101) 103)
  have u109 := (R u103 (R u101 Z1895 101) 103)
  have u117 := (R u103 (R u101 Z1896 101) 103)
  have u69 := (R u103 (R u101 Z1897 101) 103)
  have u39 := (R u103 Z1958 103)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := (R u37 (R u21 (R u1 Z213 1) 21) 37)
  have u33 := (R u37 (R u34 (R u1 Z1666 1) 34) 37)
  have good : Claims4 f s25494 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3884,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u91 Z977 91),Z5751,(R u91 Z977 91),(R u91 Z977 91)⟩,⟨(R u103 (R u101 Z1996 101) 103),(R (R Z6867 u44 44) u108 108),(R u103 (R u101 Z1996 101) 103),(R u103 (R u101 Z1996 101) 103)⟩,⟨(R u57 Z2953 57),(R (R Z7705 u44 44) u108 108),(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨(R (R Z326 u5 5) u39 39),(R (R Z4827 u8 8) u72 72),(R (R Z326 u5 5) u39 39),(R (R Z326 u5 5) u39 39)⟩,⟨(R Z1197 u85 85),Z6098,(R Z1197 u85 85),(R Z1197 u85 85)⟩,⟨(R Z2406 u39 39),(R (R Z7016 u44 44) u108 108),(R Z2406 u39 39),(R Z2406 u39 39)⟩,⟨Z3205,Z7833,Z3205,Z3205⟩⟩,⟨⟨(R Z643 u5 5),Z5096,(R Z643 u5 5),(R Z643 u5 5)⟩,⟨(R u91 Z1393 91),Z6526,(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨(R u36 Z2653 36),Z7179,(R u36 Z2653 36),(R u36 Z2653 36)⟩,Z3373⟩,⟨⟨Z753,Z5372,Z753,Z753⟩,⟨(R u27 Z1565 27),Z6739,(R u27 Z1565 27),(R u27 Z1565 27)⟩,⟨Z2862,Z7384,Z2862,Z2862⟩,Z3641⟩⟩,⟨⟨⟨(R u34 (R u1 Z39 1) 34),(R (R Z4761 u8 8) u72 72),(R u34 (R u1 Z39 1) 34),(R u34 (R u1 Z39 1) 34)⟩,⟨(R u82 Z1027 82),Z5962,(R u82 Z1027 82),(R u82 Z1027 82)⟩,⟨(R u34 Z2137 34),Z6901,(R u34 Z2137 34),(R u34 Z2137 34)⟩,⟨(R u121 (R u91 Z3029 91) 121),Z7775,(R u121 (R u91 Z3029 91) 121),(R u121 (R u91 Z3029 91) 121)⟩⟩,⟨⟨Z481,(R (R Z4858 u8 8) u72 72),Z481,Z481⟩,⟨(R Z1224 u8 8),Z6190,(R Z1224 u8 8),(R Z1224 u8 8)⟩,⟨Z2465,Z7057,Z2465,Z2465⟩,Z3262⟩,⟨⟨Z680,Z5136,Z680,Z680⟩,⟨(R u21 Z1449 21),(R (R Z6603 u44 44) u108 108),(R u21 Z1449 21),(R u21 Z1449 21)⟩,⟨Z2680,(R (R Z7258 u44 44) u108 108),Z2680,Z2680⟩,Z3433⟩,⟨⟨(R Z801 u8 8),Z5463,(R Z801 u8 8),(R Z801 u8 8)⟩,⟨Z1618,Z6761,Z1618,Z1618⟩,⟨Z2881,(R (R Z7454 u44 44) u108 108),Z2881,Z2881⟩,Z3749⟩⟩,⟨⟨⟨(R u65 Z116 65),(R (R Z4780 u8 8) u72 72),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u21 Z1097 21),Z6014,(R u21 Z1097 21),(R u21 Z1097 21)⟩,⟨(R u37 Z2287 37),Z6935,(R u37 Z2287 37),(R u37 Z2287 37)⟩,⟨(R Z3102 u108 108),(R (R Z7797 u44 44) u108 108),(R Z3102 u108 108),(R Z3102 u108 108)⟩⟩,⟨⟨Z511,(R (R Z4894 u8 8) u72 72),Z511,Z511⟩,⟨(R Z1253 u72 72),Z6280,(R Z1253 u72 72),(R Z1253 u72 72)⟩,⟨(R (R Z2537 u97 97) u117 117),(R (R Z7111 u44 44) u108 108),(R (R Z2537 u97 97) u117 117),(R (R Z2537 u97 97) u117 117)⟩,Z3278⟩,⟨⟨Z701,Z5177,Z701,Z701⟩,⟨Z1509,(R (R Z6645 u44 44) u108 108),Z1509,Z1509⟩,⟨Z2755,Z7289,Z2755,Z2755⟩,Z3519⟩,⟨⟨(R u21 (R u1 Z842 1) 21),Z5519,(R u21 (R u1 Z842 1) 21),(R u21 (R u1 Z842 1) 21)⟩,⟨Z1648,Z6788,Z1648,Z1648⟩,⟨Z2903,Z7478,Z2903,Z2903⟩,Z3816⟩⟩,⟨⟨⟨(R (R Z193 u72 72) u100 100),(R (R Z4804 u8 8) u72 72),(R (R Z193 u72 72) u100 100),(R (R Z193 u72 72) u100 100)⟩,⟨(R u82 Z1138 82),Z6056,(R u82 Z1138 82),(R u82 Z1138 82)⟩,⟨Z2371,Z6986,Z2371,Z2371⟩,⟨Z3174,Z7817,Z3174,Z3174⟩⟩,⟨⟨Z596,Z5069,Z596,Z596⟩,⟨Z1356,Z6462,Z1356,Z1356⟩,⟨Z2616,Z7150,Z2616,Z2616⟩,Z3304⟩,⟨⟨Z717,Z5282,Z717,Z717⟩,⟨Z1540,Z6710,Z1540,Z1540⟩,⟨(R (R Z2803 u102 102) u117 117),Z7362,(R (R Z2803 u102 102) u117 117),(R (R Z2803 u102 102) u117 117)⟩,Z3577⟩,⟨⟨(R u82 Z929 82),Z5607,(R u82 Z929 82),(R u82 Z929 82)⟩,⟨(R u36 (R u34 Z1821 34) 36),Z6850,(R u36 (R u34 Z1821 34) 36),(R u36 (R u34 Z1821 34) 36)⟩,⟨(R u121 Z2935 121),Z7664,(R u121 Z2935 121),(R u121 Z2935 121)⟩,Z3860⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),(R (R Z4733 u8 8) u72 72),(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z985,Z5848,Z985,Z985⟩,⟨(R u103 (R u101 Z2000 101) 103),Z6872,(R u103 (R u101 Z2000 101) 103),(R u103 (R u101 Z2000 101) 103)⟩,⟨(R u121 Z2974 121),(R (R Z7715 u44 44) u108 108),(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩,⟨⟨(R u1 Z424 1),(R (R Z4840 u8 8) u72 72),(R u1 Z424 1),(R u1 Z424 1)⟩,⟨Z1201,Z6134,Z1201,Z1201⟩,⟨Z2437,(R (R Z7020 u44 44) u108 108),Z2437,Z2437⟩,⟨Z3209,Z7839,Z3209,Z3209⟩⟩,⟨⟨(R (R Z668 u69 69) u109 109),Z5101,(R (R Z668 u69 69) u109 109),(R (R Z668 u69 69) u109 109)⟩,⟨(R u27 Z1399 27),(R (R Z6575 u44 44) u108 108),(R u27 Z1399 27),(R u27 Z1399 27)⟩,⟨(R u36 Z2657 36),Z7190,(R u36 Z2657 36),(R u36 Z2657 36)⟩,Z3380⟩,⟨⟨Z766,Z5408,Z766,Z766⟩,⟨(R u91 Z1580 91),Z6743,(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨Z2867,Z7390,Z2867,Z2867⟩,Z3668⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z4766 u8 8) u72 72),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u82 Z1031 82),Z5986,(R u82 Z1031 82),(R u82 Z1031 82)⟩,⟨(R (R Z2165 u98 98) u108 108),Z6911,(R (R Z2165 u98 98) u108 108),(R (R Z2165 u98 98) u108 108)⟩,⟨Z3052,(R (R Z7779 u44 44) u108 108),Z3052,Z3052⟩⟩,⟨⟨Z485,(R (R Z4876 u8 8) u72 72),Z485,Z485⟩,⟨Z1232,Z6222,Z1232,Z1232⟩,⟨Z2476,Z7063,Z2476,Z2476⟩,Z3266⟩,⟨⟨Z684,Z5147,Z684,Z684⟩,⟨Z1477,Z6614,Z1477,Z1477⟩,⟨Z2688,(R (R Z7265 u44 44) u108 108),Z2688,Z2688⟩,Z3447⟩,⟨⟨Z809,Z5487,Z809,Z809⟩,⟨Z1626,Z6771,Z1626,Z1626⟩,⟨Z2889,Z7464,Z2889,Z2889⟩,Z3756⟩⟩,⟨⟨⟨(R u65 Z129 65),(R (R Z4784 u8 8) u72 72),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u21 Z1104 21),Z6022,(R u21 Z1104 21),(R u21 Z1104 21)⟩,⟨Z2329,Z6941,Z2329,Z2329⟩,⟨(R u57 Z3111 57),(R (R Z7801 u44 44) u108 108),(R u57 Z3111 57),(R u57 Z3111 57)⟩⟩,⟨⟨(R u91 Z546 91),(R (R Z4901 u8 8) u72 72),(R u91 Z546 91),(R u91 Z546 91)⟩,⟨(R u57 (R u27 Z1269 27) 57),Z6318,(R u57 (R u27 Z1269 27) 57),(R u57 (R u27 Z1269 27) 57)⟩,⟨(R u34 Z2558 34),(R (R Z7121 u44 44) u108 108),(R u34 Z2558 34),(R u34 Z2558 34)⟩,Z3283⟩,⟨⟨Z705,Z5184,Z705,Z705⟩,⟨Z1519,Z6656,Z1519,Z1519⟩,⟨Z2771,(R (R Z7300 u44 44) u108 108),Z2771,Z2771⟩,Z3546⟩,⟨⟨(R u82 Z910 82),Z5537,(R u82 Z910 82),(R u82 Z910 82)⟩,⟨Z1652,Z6792,Z1652,Z1652⟩,⟨Z2907,(R (R Z7636 u44 44) u108 108),Z2907,Z2907⟩,Z3823⟩⟩,⟨⟨⟨(R (R (R Z271 u5 5) u8 8) u38 38),(R (R Z4810 u8 8) u72 72),(R (R (R Z271 u5 5) u8 8) u38 38),(R (R (R Z271 u5 5) u8 8) u38 38)⟩,⟨(R Z1145 u85 85),Z6066,(R Z1145 u85 85),(R Z1145 u85 85)⟩,⟨(R (R Z2379 u102 102) u109 109),(R (R Z7002 u44 44) u108 108),(R (R Z2379 u102 102) u109 109),(R (R Z2379 u102 102) u109 109)⟩,⟨Z3181,(R (R Z7821 u44 44) u108 108),Z3181,Z3181⟩⟩,⟨⟨Z608,Z5079,Z608,Z608⟩,⟨(R u91 Z1379 91),Z6474,(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨Z2627,(R (R Z7154 u44 44) u108 108),Z2627,Z2627⟩,Z3308⟩,⟨⟨Z721,Z5329,Z721,Z721⟩,⟨Z1546,Z6720,Z1546,Z1546⟩,⟨Z2810,(R (R Z7370 u44 44) u108 108),Z2810,Z2810⟩,Z3599⟩,⟨⟨(R u82 Z933 82),Z5674,(R u82 Z933 82),(R u82 Z933 82)⟩,⟨(R u36 Z1828 36),Z6854,(R u36 Z1828 36),(R u36 Z1828 36)⟩,⟨(R u121 Z2940 121),(R (R Z7669 u44 44) u108 108),(R u121 Z2940 121),(R u121 Z2940 121)⟩,Z3864⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z4751 u8 8) u72 72),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R Z1013 u18 18),Z5854,(R Z1013 u18 18),(R Z1013 u18 18)⟩,⟨(R (R (R Z2063 u72 72) u100 100) u102 102),Z6879,(R (R (R Z2063 u72 72) u100 100) u102 102),(R (R (R Z2063 u72 72) u100 100) u102 102)⟩,⟨(R u121 Z2979 121),Z7721,(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨(R u65 Z443 65),(R (R Z4845 u8 8) u72 72),(R u65 Z443 65),(R u65 Z443 65)⟩,⟨Z1206,(R (R Z6143 u44 44) u108 108),Z1206,Z1206⟩,⟨Z2444,Z7024,Z2444,Z2444⟩,Z3233⟩,⟨⟨Z672,Z5109,Z672,Z672⟩,⟨(R u91 Z1424 91),Z6579,(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨(R u36 Z2661 36),Z7199,(R u36 Z2661 36),(R u36 Z2661 36)⟩,Z3386⟩,⟨⟨Z774,Z5422,Z774,Z774⟩,⟨(R u91 Z1590 91),Z6748,(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨Z2872,Z7428,Z2872,Z2872⟩,Z3692⟩⟩,⟨⟨⟨(R u82 (R u65 Z67 65) 82),(R (R Z4770 u8 8) u72 72),(R u82 (R u65 Z67 65) 82),(R u82 (R u65 Z67 65) 82)⟩,⟨Z1040,Z5996,Z1040,Z1040⟩,⟨Z2170,Z6921,Z2170,Z2170⟩,⟨(R Z3076 u44 44),Z7784,(R Z3076 u44 44),(R Z3076 u44 44)⟩⟩,⟨⟨Z499,(R (R Z4886 u8 8) u72 72),Z499,Z499⟩,⟨Z1240,Z6252,Z1240,Z1240⟩,⟨(R Z2483 u108 108),Z7074,(R Z2483 u108 108),(R Z2483 u108 108)⟩,Z3270⟩,⟨⟨Z688,Z5162,Z688,Z688⟩,⟨(R Z1498 u85 85),(R (R Z6634 u44 44) u108 108),(R Z1498 u85 85),(R Z1498 u85 85)⟩,⟨(R Z2698 u100 100),(R (R Z7272 u44 44) u108 108),(R Z2698 u100 100),(R Z2698 u100 100)⟩,Z3470⟩,⟨⟨Z816,Z5496,Z816,Z816⟩,⟨Z1635,Z6775,Z1635,Z1635⟩,⟨Z2895,(R (R Z7469 u44 44) u108 108),Z2895,Z2895⟩,Z3776⟩⟩,⟨⟨⟨(R Z162 u8 8),(R (R Z4792 u8 8) u72 72),(R Z162 u8 8),(R Z162 u8 8)⟩,⟨Z1111,Z6027,Z1111,Z1111⟩,⟨Z2345,Z6974,Z2345,Z2345⟩,⟨(R u57 Z3123 57),Z7805,(R u57 Z3123 57),(R u57 Z3123 57)⟩⟩,⟨⟨(R u91 Z555 91),Z4917,(R u91 Z555 91),(R u91 Z555 91)⟩,⟨(R u121 (R u91 Z1296 91) 121),Z6329,(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,⟨(R u82 Z2574 82),Z7140,(R u82 Z2574 82),(R u82 Z2574 82)⟩,Z3294⟩,⟨⟨Z709,Z5190,Z709,Z709⟩,⟨Z1528,Z6686,Z1528,Z1528⟩,⟨(R Z2778 u38 38),(R (R Z7336 u44 44) u108 108),(R Z2778 u38 38),(R Z2778 u38 38)⟩,Z3564⟩,⟨⟨(R u82 Z918 82),Z5572,(R u82 Z918 82),(R u82 Z918 82)⟩,⟨Z1656,Z6830,Z1656,Z1656⟩,⟨Z2911,Z7654,Z2911,Z2911⟩,Z3830⟩⟩,⟨⟨⟨(R (R (R Z296 u69 69) u72 72) u102 102),(R (R Z4814 u8 8) u72 72),(R (R (R Z296 u69 69) u72 72) u102 102),(R (R (R Z296 u69 69) u72 72) u102 102)⟩,⟨Z1155,Z6078,Z1155,Z1155⟩,⟨Z2388,Z7007,Z2388,Z2388⟩,⟨Z3194,(R (R Z7825 u44 44) u108 108),Z3194,Z3194⟩⟩,⟨⟨(R Z615 u108 108),Z5085,(R Z615 u108 108),(R Z615 u108 108)⟩,⟨(R u91 Z1383 91),Z6487,(R u91 Z1383 91),(R u91 Z1383 91)⟩,⟨Z2645,Z7158,Z2645,Z2645⟩,Z3314⟩,⟨⟨Z728,Z5340,Z728,Z728⟩,⟨Z1550,Z6725,Z1550,Z1550⟩,⟨(R Z2827 u39 39),Z7375,(R Z2827 u39 39),(R Z2827 u39 39)⟩,Z3615⟩,⟨⟨(R u27 Z941 27),Z5735,(R u27 Z941 27),(R u27 Z941 27)⟩,⟨(R u36 Z1837 36),Z6859,(R u36 Z1837 36),(R u36 Z1837 36)⟩,⟨(R u121 Z2945 121),Z7673,(R u121 Z2945 121),(R u121 Z2945 121)⟩,Z3874⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u69 69) u97 97),(R (R Z4755 u8 8) u72 72),(R (R (R u65 Z34 65) u69 69) u97 97),(R (R (R u65 Z34 65) u69 69) u97 97)⟩,⟨(R u82 Z1019 82),Z5870,(R u82 Z1019 82),(R u82 Z1019 82)⟩,⟨(R (R Z2112 u97 97) u109 109),Z6893,(R (R Z2112 u97 97) u109 109),(R (R Z2112 u97 97) u109 109)⟩,⟨(R u57 (R u27 Z3003 27) 57),Z7771,(R u57 (R u27 Z3003 27) 57),(R u57 (R u27 Z3003 27) 57)⟩⟩,⟨⟨Z459,(R (R Z4852 u8 8) u72 72),Z459,Z459⟩,⟨Z1216,Z6158,Z1216,Z1216⟩,⟨Z2451,Z7045,Z2451,Z2451⟩,Z3246⟩,⟨⟨Z676,Z5131,Z676,Z676⟩,⟨(R u91 Z1428 91),Z6594,(R u91 Z1428 91),(R u91 Z1428 91)⟩,⟨Z2665,(R (R Z7241 u44 44) u108 108),Z2665,Z2665⟩,Z3413⟩,⟨⟨Z787,Z5441,Z787,Z787⟩,⟨(R u91 Z1598 91),Z6756,(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨Z2876,(R (R Z7437 u44 44) u108 108),Z2876,Z2876⟩,Z3742⟩⟩,⟨⟨⟨(R u1 Z99 1),(R (R Z4775 u8 8) u72 72),(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R u21 (R Z1066 u5 5) 21),(R (R Z6001 u44 44) u108 108),(R u21 (R Z1066 u5 5) 21),(R u21 (R Z1066 u5 5) 21)⟩,⟨(R Z2220 u108 108),Z6926,(R Z2220 u108 108),(R Z2220 u108 108)⟩,⟨Z3096,Z7789,Z3096,Z3096⟩⟩,⟨⟨Z507,(R (R Z4890 u8 8) u72 72),Z507,Z507⟩,⟨Z1249,(R (R Z6268 u44 44) u108 108),Z1249,Z1249⟩,⟨(R Z2487 u108 108),Z7080,(R Z2487 u108 108),(R Z2487 u108 108)⟩,Z3274⟩,⟨⟨Z694,Z5171,Z694,Z694⟩,⟨Z1504,(R (R Z6639 u44 44) u108 108),Z1504,Z1504⟩,⟨(R u37 (R u21 Z2710 21) 37),(R (R Z7276 u44 44) u108 108),(R u37 (R u21 Z2710 21) 37),(R u37 (R u21 Z2710 21) 37)⟩,Z3510⟩,⟨⟨(R Z825 u72 72),Z5508,(R Z825 u72 72),(R Z825 u72 72)⟩,⟨Z1642,Z6782,Z1642,Z1642⟩,⟨Z2899,Z7474,Z2899,Z2899⟩,Z3789⟩⟩,⟨⟨⟨(R (R Z189 u72 72) u100 100),(R (R Z4796 u8 8) u72 72),(R (R Z189 u72 72) u100 100),(R (R Z189 u72 72) u100 100)⟩,⟨(R u82 Z1134 82),Z6040,(R u82 Z1134 82),(R u82 Z1134 82)⟩,⟨(R Z2353 u38 38),Z6979,(R Z2353 u38 38),(R Z2353 u38 38)⟩,⟨(R (R Z3155 u109 109) u117 117),Z7810,(R (R Z3155 u109 109) u117 117),(R (R Z3155 u109 109) u117 117)⟩⟩,⟨⟨Z577,Z5061,Z577,Z577⟩,⟨(R Z1331 u18 18),Z6340,(R Z1331 u18 18),(R Z1331 u18 18)⟩,⟨(R u82 Z2585 82),(R (R Z7145 u44 44) u108 108),(R u82 Z2585 82),(R u82 Z2585 82)⟩,Z3299⟩,⟨⟨Z713,Z5214,Z713,Z713⟩,⟨Z1535,Z6700,Z1535,Z1535⟩,⟨Z2797,(R (R Z7346 u44 44) u108 108),Z2797,Z2797⟩,Z3570⟩,⟨⟨(R u82 Z924 82),Z5583,(R u82 Z924 82),(R u82 Z924 82)⟩,⟨(R (R u34 (R Z1737 u33 33) 34) u38 38),Z6835,(R (R u34 (R Z1737 u33 33) 34) u38 38),(R (R u34 (R Z1737 u33 33) 34) u38 38)⟩,⟨(R u121 Z2931 121),(R (R Z7660 u44 44) u108 108),(R u121 Z2931 121),(R u121 Z2931 121)⟩,Z3841⟩⟩,⟨⟨⟨(R (R Z321 u5 5) u8 8),(R (R Z4822 u8 8) u72 72),(R (R Z321 u5 5) u8 8),(R (R Z321 u5 5) u8 8)⟩,⟨Z1182,Z6088,Z1182,Z1182⟩,⟨Z2398,Z7011,Z2398,Z2398⟩,⟨Z3200,(R (R Z7829 u44 44) u108 108),Z3200,Z3200⟩⟩,⟨⟨Z621,Z5089,Z621,Z621⟩,⟨(R u91 Z1388 91),Z6510,(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨Z2649,Z7165,Z2649,Z2649⟩,Z3339⟩,⟨⟨Z738,Z5354,Z738,Z738⟩,⟨(R u27 Z1554 27),Z6730,(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨(R Z2854 u117 117),(R (R Z7380 u44 44) u108 108),(R Z2854 u117 117),(R Z2854 u117 117)⟩,Z3633⟩,⟨⟨(R u91 Z967 91),Z5747,(R u91 Z967 91),(R u91 Z967 91)⟩,⟨(R u103 (R u101 Z1986 101) 103),(R (R Z6863 u44 44) u108 108),(R u103 (R u101 Z1986 101) 103),(R u103 (R u101 Z1986 101) 103)⟩,⟨(R u57 Z2949 57),Z7683,(R u57 Z2949 57),(R u57 Z2949 57)⟩,Z3880⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3887,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u91 Z979 91),Z5752,(R u91 Z979 91),(R u91 Z979 91)⟩,⟨(R u103 (R u101 Z1997 101) 103),(R (R Z6868 u44 44) u108 108),(R u103 (R u101 Z1997 101) 103),(R u103 (R u101 Z1997 101) 103)⟩,⟨(R u57 Z2955 57),(R (R Z7712 u44 44) u108 108),(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨(R (R Z347 u69 69) u72 72),(R (R Z4831 u8 8) u72 72),(R (R Z347 u69 69) u72 72),(R (R Z347 u69 69) u72 72)⟩,⟨(R Z1198 u85 85),Z6110,(R Z1198 u85 85),(R Z1198 u85 85)⟩,⟨Z2418,(R (R Z7017 u44 44) u108 108),Z2418,Z2418⟩,⟨Z3206,Z7834,Z3206,Z3206⟩⟩,⟨⟨(R Z644 u5 5),Z5098,(R Z644 u5 5),(R Z644 u5 5)⟩,⟨(R u27 Z1396 27),Z6570,(R u27 Z1396 27),(R u27 Z1396 27)⟩,⟨Z2654,Z7180,Z2654,Z2654⟩,Z3375⟩,⟨⟨Z754,Z5403,Z754,Z754⟩,⟨(R u27 Z1566 27),Z6740,(R u27 Z1566 27),(R u27 Z1566 27)⟩,⟨Z2863,Z7385,Z2863,Z2863⟩,Z3661⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R Z4762 u8 8) u72 72),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u82 Z1028 82),Z5969,(R u82 Z1028 82),(R u82 Z1028 82)⟩,⟨Z2150,Z6906,Z2150,Z2150⟩,⟨(R u121 (R u91 Z3038 91) 121),(R (R Z7776 u44 44) u108 108),(R u121 (R u91 Z3038 91) 121),(R u121 (R u91 Z3038 91) 121)⟩⟩,⟨⟨Z482,(R (R Z4869 u8 8) u72 72),Z482,Z482⟩,⟨(R Z1225 u8 8),Z6198,(R Z1225 u8 8),(R Z1225 u8 8)⟩,⟨Z2469,Z7059,Z2469,Z2469⟩,Z3263⟩,⟨⟨Z681,Z5137,Z681,Z681⟩,⟨(R u21 Z1455 21),(R (R Z6604 u44 44) u108 108),(R u21 Z1455 21),(R u21 Z1455 21)⟩,⟨Z2682,Z7261,Z2682,Z2682⟩,Z3441⟩,⟨⟨(R Z802 u8 8),Z5474,(R Z802 u8 8),(R Z802 u8 8)⟩,⟨Z1620,Z6762,Z1620,Z1620⟩,⟨Z2886,(R (R Z7461 u44 44) u108 108),Z2886,Z2886⟩,Z3750⟩⟩,⟨⟨⟨(R u65 Z117 65),(R (R Z4781 u8 8) u72 72),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u21 Z1098 21),Z6016,(R u21 Z1098 21),(R u21 Z1098 21)⟩,⟨(R u37 Z2290 37),Z6938,(R u37 Z2290 37),(R u37 Z2290 37)⟩,⟨(R Z3103 u108 108),(R (R Z7798 u44 44) u108 108),(R Z3103 u108 108),(R Z3103 u108 108)⟩⟩,⟨⟨(R u27 Z518 27),(R (R Z4898 u8 8) u72 72),(R u27 Z518 27),(R u27 Z518 27)⟩,⟨Z1254,Z6286,Z1254,Z1254⟩,⟨Z2541,Z7115,Z2541,Z2541⟩,Z3279⟩,⟨⟨Z702,Z5178,Z702,Z702⟩,⟨Z1510,(R (R Z6646 u44 44) u108 108),Z1510,Z1510⟩,⟨Z2757,Z7290,Z2757,Z2757⟩,Z3524⟩,⟨⟨(R u21 (R u1 Z849 1) 21),Z5521,(R u21 (R u1 Z849 1) 21),(R u21 (R u1 Z849 1) 21)⟩,⟨Z1649,Z6789,Z1649,Z1649⟩,⟨Z2904,Z7479,Z2904,Z2904⟩,Z3817⟩⟩,⟨⟨⟨Z247,(R (R Z4806 u8 8) u72 72),Z247,Z247⟩,⟨(R u82 Z1139 82),Z6058,(R u82 Z1139 82),(R u82 Z1139 82)⟩,⟨(R (R Z2376 u102 102) u109 109),Z6988,(R (R Z2376 u102 102) u109 109),(R (R Z2376 u102 102) u109 109)⟩,⟨Z3178,(R (R Z7818 u44 44) u108 108),Z3178,Z3178⟩⟩,⟨⟨Z602,Z5072,Z602,Z602⟩,⟨(R u27 Z1363 27),(R (R Z6466 u44 44) u108 108),(R u27 Z1363 27),(R u27 Z1363 27)⟩,⟨Z2618,Z7151,Z2618,Z2618⟩,Z3305⟩,⟨⟨Z718,Z5297,Z718,Z718⟩,⟨Z1541,Z6713,Z1541,Z1541⟩,⟨(R (R Z2804 u102 102) u117 117),(R (R Z7363 u44 44) u108 108),(R (R Z2804 u102 102) u117 117),(R (R Z2804 u102 102) u117 117)⟩,Z3589⟩,⟨⟨(R u82 Z930 82),Z5659,(R u82 Z930 82),(R u82 Z930 82)⟩,⟨(R u36 (R u34 Z1822 34) 36),Z6851,(R u36 (R u34 Z1822 34) 36),(R u36 (R u34 Z1822 34) 36)⟩,⟨(R u121 Z2936 121),Z7665,(R u121 Z2936 121),(R u121 Z2936 121)⟩,Z3861⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R (R Z4734 u8 8) u72 72),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z989,Z5849,Z989,Z989⟩,⟨(R u103 Z2009 103),Z6874,(R u103 Z2009 103),(R u103 Z2009 103)⟩,⟨(R u121 Z2975 121),(R (R Z7716 u44 44) u108 108),(R u121 Z2975 121),(R u121 Z2975 121)⟩⟩,⟨⟨(R u65 Z434 65),(R (R Z4842 u8 8) u72 72),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1202,Z6138,Z1202,Z1202⟩,⟨Z2438,(R (R Z7021 u44 44) u108 108),Z2438,Z2438⟩,⟨Z3210,Z7844,Z3210,Z3210⟩⟩,⟨⟨(R (R Z669 u69 69) u109 109),Z5103,(R (R Z669 u69 69) u109 109),(R (R Z669 u69 69) u109 109)⟩,⟨(R u27 Z1403 27),(R (R Z6576 u44 44) u108 108),(R u27 Z1403 27),(R u27 Z1403 27)⟩,⟨Z2658,Z7194,Z2658,Z2658⟩,Z3382⟩,⟨⟨Z771,Z5409,Z771,Z771⟩,⟨(R u91 Z1584 91),Z6744,(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨Z2868,Z7393,Z2868,Z2868⟩,Z3670⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z4767 u8 8) u72 72),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1033,Z5993,Z1033,Z1033⟩,⟨(R Z2166 u108 108),Z6912,(R Z2166 u108 108),(R Z2166 u108 108)⟩,⟨(R Z3073 u44 44),(R (R Z7780 u44 44) u108 108),(R Z3073 u44 44),(R Z3073 u44 44)⟩⟩,⟨⟨Z488,(R (R Z4882 u8 8) u72 72),Z488,Z488⟩,⟨Z1234,Z6226,Z1234,Z1234⟩,⟨Z2477,Z7066,Z2477,Z2477⟩,Z3267⟩,⟨⟨Z685,Z5158,Z685,Z685⟩,⟨Z1483,Z6618,Z1483,Z1483⟩,⟨Z2695,Z7266,Z2695,Z2695⟩,Z3449⟩,⟨⟨Z810,Z5492,Z810,Z810⟩,⟨Z1629,(R (R Z6772 u44 44) u108 108),Z1629,Z1629⟩,⟨Z2890,Z7465,Z2890,Z2890⟩,Z3757⟩⟩,⟨⟨⟨(R u65 Z130 65),(R (R Z4785 u8 8) u72 72),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u21 Z1105 21),Z6023,(R u21 Z1105 21),(R u21 Z1105 21)⟩,⟨Z2339,Z6942,Z2339,Z2339⟩,⟨(R u57 Z3112 57),(R (R Z7802 u44 44) u108 108),(R u57 Z3112 57),(R u57 Z3112 57)⟩⟩,⟨⟨(R u91 Z548 91),(R (R Z4902 u8 8) u72 72),(R u91 Z548 91),(R u91 Z548 91)⟩,⟨(R u121 (R u91 Z1284 91) 121),Z6320,(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,⟨(R Z2563 u18 18),Z7126,(R Z2563 u18 18),(R Z2563 u18 18)⟩,Z3284⟩,⟨⟨Z706,Z5187,Z706,Z706⟩,⟨Z1524,Z6660,Z1524,Z1524⟩,⟨(R Z2774 u38 38),Z7301,(R Z2774 u38 38),(R Z2774 u38 38)⟩,Z3550⟩,⟨⟨(R u82 Z911 82),Z5538,(R u82 Z911 82),(R u82 Z911 82)⟩,⟨Z1653,Z6821,Z1653,Z1653⟩,⟨Z2908,Z7640,Z2908,Z2908⟩,Z3824⟩⟩,⟨⟨⟨(R (R Z272 u5 5) u38 38),(R (R Z4811 u8 8) u72 72),(R (R Z272 u5 5) u38 38),(R (R Z272 u5 5) u38 38)⟩,⟨Z1148,Z6067,Z1148,Z1148⟩,⟨(R (R Z2380 u102 102) u109 109),Z7004,(R (R Z2380 u102 102) u109 109),(R (R Z2380 u102 102) u109 109)⟩,⟨Z3186,(R (R Z7822 u44 44) u108 108),Z3186,Z3186⟩⟩,⟨⟨Z612,Z5081,Z612,Z612⟩,⟨(R u91 Z1380 91),Z6478,(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨Z2641,(R (R Z7155 u44 44) u108 108),Z2641,Z2641⟩,Z3309⟩,⟨⟨Z722,Z5335,Z722,Z722⟩,⟨Z1547,Z6722,Z1547,Z1547⟩,⟨Z2815,Z7371,Z2815,Z2815⟩,Z3603⟩,⟨⟨(R u82 Z934 82),Z5675,(R u82 Z934 82),(R u82 Z934 82)⟩,⟨(R u36 (R u34 Z1830 34) 36),Z6855,(R u36 (R u34 Z1830 34) 36),(R u36 (R u34 Z1830 34) 36)⟩,⟨(R u121 Z2941 121),(R (R Z7670 u44 44) u108 108),(R u121 Z2941 121),(R u121 Z2941 121)⟩,Z3866⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z4752 u8 8) u72 72),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1014,Z5857,Z1014,Z1014⟩,⟨(R u121 Z2093 121),Z6881,(R u121 Z2093 121),(R u121 Z2093 121)⟩,⟨(R u121 Z2980 121),Z7727,(R u121 Z2980 121),(R u121 Z2980 121)⟩⟩,⟨⟨(R u65 Z447 65),(R (R Z4846 u8 8) u72 72),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1208,(R (R Z6144 u44 44) u108 108),Z1208,Z1208⟩,⟨Z2445,Z7025,Z2445,Z2445⟩,Z3234⟩,⟨⟨Z673,Z5113,Z673,Z673⟩,⟨(R u91 Z1425 91),Z6582,(R u91 Z1425 91),(R u91 Z1425 91)⟩,⟨Z2662,Z7230,Z2662,Z2662⟩,Z3388⟩,⟨⟨Z775,Z5426,Z775,Z775⟩,⟨(R u91 Z1591 91),Z6749,(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨Z2873,Z7429,Z2873,Z2873⟩,Z3694⟩⟩,⟨⟨⟨(R u82 (R u65 Z69 65) 82),(R (R Z4771 u8 8) u72 72),(R u82 (R u65 Z69 65) 82),(R u82 (R u65 Z69 65) 82)⟩,⟨(R u21 Z1044 21),Z5997,(R u21 Z1044 21),(R u21 Z1044 21)⟩,⟨(R Z2194 u44 44),Z6923,(R Z2194 u44 44),(R Z2194 u44 44)⟩,⟨(R Z3077 u44 44),Z7785,(R Z3077 u44 44),(R Z3077 u44 44)⟩⟩,⟨⟨Z501,(R (R Z4887 u8 8) u72 72),Z501,Z501⟩,⟨Z1242,Z6258,Z1242,Z1242⟩,⟨(R Z2484 u108 108),(R (R Z7075 u44 44) u108 108),(R Z2484 u108 108),(R Z2484 u108 108)⟩,Z3271⟩,⟨⟨Z689,Z5163,Z689,Z689⟩,⟨Z1500,(R (R Z6636 u44 44) u108 108),Z1500,Z1500⟩,⟨(R Z2699 u100 100),(R (R Z7273 u44 44) u108 108),(R Z2699 u100 100),(R Z2699 u100 100)⟩,Z3472⟩,⟨⟨Z819,Z5505,Z819,Z819⟩,⟨Z1636,Z6776,Z1636,Z1636⟩,⟨Z2896,(R (R Z7470 u44 44) u108 108),Z2896,Z2896⟩,Z3784⟩⟩,⟨⟨⟨Z175,(R (R Z4793 u8 8) u72 72),Z175,Z175⟩,⟨Z1115,Z6030,Z1115,Z1115⟩,⟨Z2348,(R (R Z6975 u44 44) u108 108),Z2348,Z2348⟩,⟨(R u121 Z3132 121),Z7806,(R u121 Z3132 121),(R u121 Z3132 121)⟩⟩,⟨⟨Z565,Z4923,Z565,Z565⟩,⟨Z1307,Z6331,Z1307,Z1307⟩,⟨Z2578,Z7142,Z2578,Z2578⟩,Z3295⟩,⟨⟨Z710,Z5191,Z710,Z710⟩,⟨Z1530,Z6688,Z1530,Z1530⟩,⟨(R Z2779 u38 38),Z7337,(R Z2779 u38 38),(R Z2779 u38 38)⟩,Z3566⟩,⟨⟨(R u82 Z920 82),Z5574,(R u82 Z920 82),(R u82 Z920 82)⟩,⟨Z1657,(R (R Z6832 u44 44) u108 108),Z1657,Z1657⟩,⟨(R u57 Z2923 57),Z7655,(R u57 Z2923 57),(R u57 Z2923 57)⟩,Z3833⟩⟩,⟨⟨⟨(R (R (R Z297 u69 69) u72 72) u102 102),(R (R Z4815 u8 8) u72 72),(R (R (R Z297 u69 69) u72 72) u102 102),(R (R (R Z297 u69 69) u72 72) u102 102)⟩,⟨Z1158,Z6080,Z1158,Z1158⟩,⟨Z2389,Z7008,Z2389,Z2389⟩,⟨Z3196,(R (R Z7826 u44 44) u108 108),Z3196,Z3196⟩⟩,⟨⟨(R Z616 u108 108),Z5086,(R Z616 u108 108),(R Z616 u108 108)⟩,⟨(R u91 Z1384 91),Z6498,(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨Z2646,Z7159,Z2646,Z2646⟩,Z3316⟩,⟨⟨Z729,Z5341,Z729,Z729⟩,⟨Z1551,Z6726,Z1551,Z1551⟩,⟨(R Z2829 u39 39),(R (R Z7377 u44 44) u108 108),(R Z2829 u39 39),(R Z2829 u39 39)⟩,Z3616⟩,⟨⟨(R u27 Z945 27),Z5736,(R u27 Z945 27),(R u27 Z945 27)⟩,⟨(R u37 Z1885 37),Z6860,(R u37 Z1885 37),(R u37 Z1885 37)⟩,⟨Z2946,Z7676,Z2946,Z2946⟩,Z3875⟩⟩⟩,⟨⟨⟨⟨Z35,(R (R Z4756 u8 8) u72 72),Z35,Z35⟩,⟨Z1022,Z5871,Z1022,Z1022⟩,⟨Z2117,(R (R Z6894 u44 44) u108 108),Z2117,Z2117⟩,⟨(R u57 (R u27 Z3012 27) 57),Z7772,(R u57 (R u27 Z3012 27) 57),(R u57 (R u27 Z3012 27) 57)⟩⟩,⟨⟨Z475,(R (R Z4855 u8 8) u72 72),Z475,Z475⟩,⟨Z1219,Z6162,Z1219,Z1219⟩,⟨Z2455,(R (R Z7046 u44 44) u108 108),Z2455,Z2455⟩,Z3258⟩,⟨⟨Z677,Z5132,Z677,Z677⟩,⟨(R u91 Z1429 91),Z6598,(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨(R u36 Z2666 36),Z7242,(R u36 Z2666 36),(R u36 Z2666 36)⟩,Z3415⟩,⟨⟨Z793,Z5452,Z793,Z793⟩,⟨Z1603,(R (R Z6757 u44 44) u108 108),Z1603,Z1603⟩,⟨Z2877,Z7438,Z2877,Z2877⟩,Z3743⟩⟩,⟨⟨⟨(R u1 Z100 1),(R (R Z4776 u8 8) u72 72),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R u21 (R Z1067 u5 5) 21),(R (R Z6002 u44 44) u108 108),(R u21 (R Z1067 u5 5) 21),(R u21 (R Z1067 u5 5) 21)⟩,⟨(R Z2221 u108 108),Z6927,(R Z2221 u108 108),(R Z2221 u108 108)⟩,⟨(R Z3099 u108 108),Z7790,(R Z3099 u108 108),(R Z3099 u108 108)⟩⟩,⟨⟨Z508,(R (R Z4891 u8 8) u72 72),Z508,Z508⟩,⟨(R Z1250 u72 72),Z6270,(R Z1250 u72 72),(R Z1250 u72 72)⟩,⟨(R u57 Z2490 57),Z7081,(R u57 Z2490 57),(R u57 Z2490 57)⟩,Z3275⟩,⟨⟨Z698,Z5174,Z698,Z698⟩,⟨Z1506,(R (R Z6640 u44 44) u108 108),Z1506,Z1506⟩,⟨(R u37 Z2714 37),(R (R Z7277 u44 44) u108 108),(R u37 Z2714 37),(R u37 Z2714 37)⟩,Z3512⟩,⟨⟨(R Z827 u72 72),Z5509,(R Z827 u72 72),(R Z827 u72 72)⟩,⟨Z1643,Z6785,Z1643,Z1643⟩,⟨Z2900,Z7475,Z2900,Z2900⟩,Z3810⟩⟩,⟨⟨⟨(R (R Z190 u72 72) u100 100),(R (R Z4799 u8 8) u72 72),(R (R Z190 u72 72) u100 100),(R (R Z190 u72 72) u100 100)⟩,⟨Z1135,Z6042,Z1135,Z1135⟩,⟨(R Z2354 u38 38),Z6980,(R Z2354 u38 38),(R Z2354 u38 38)⟩,⟨Z3158,Z7811,Z3158,Z3158⟩⟩,⟨⟨(R Z588 u44 44),Z5064,(R Z588 u44 44),(R Z588 u44 44)⟩,⟨(R u82 Z1347 82),Z6346,(R u82 Z1347 82),(R u82 Z1347 82)⟩,⟨(R Z2588 u98 98),Z7146,(R Z2588 u98 98),(R Z2588 u98 98)⟩,Z3301⟩,⟨⟨Z714,Z5215,Z714,Z714⟩,⟨Z1537,Z6702,Z1537,Z1537⟩,⟨(R (R Z2800 u102 102) u117 117),Z7347,(R (R Z2800 u102 102) u117 117),(R (R Z2800 u102 102) u117 117)⟩,Z3572⟩,⟨⟨(R u82 Z925 82),Z5584,(R u82 Z925 82),(R u82 Z925 82)⟩,⟨Z1765,Z6837,Z1765,Z1765⟩,⟨(R u121 Z2932 121),Z7661,(R u121 Z2932 121),(R u121 Z2932 121)⟩,Z3854⟩⟩,⟨⟨⟨(R (R (R Z322 u5 5) u8 8) u39 39),(R (R Z4823 u8 8) u72 72),(R (R (R Z322 u5 5) u8 8) u39 39),(R (R (R Z322 u5 5) u8 8) u39 39)⟩,⟨Z1183,Z6090,Z1183,Z1183⟩,⟨Z2401,Z7012,Z2401,Z2401⟩,⟨Z3201,(R (R Z7830 u44 44) u108 108),Z3201,Z3201⟩⟩,⟨⟨(R Z639 u5 5),Z5090,(R Z639 u5 5),(R Z639 u5 5)⟩,⟨(R u91 Z1389 91),Z6512,(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨(R u36 Z2650 36),Z7168,(R u36 Z2650 36),(R u36 Z2650 36)⟩,Z3341⟩,⟨⟨Z739,Z5361,Z739,Z739⟩,⟨(R u27 Z1558 27),Z6732,(R u27 Z1558 27),(R u27 Z1558 27)⟩,⟨Z2859,(R (R Z7381 u44 44) u108 108),Z2859,Z2859⟩,Z3635⟩,⟨⟨(R u91 Z970 91),Z5748,(R u91 Z970 91),(R u91 Z970 91)⟩,⟨(R u103 (R u101 Z1987 101) 103),(R (R Z6864 u44 44) u108 108),(R u103 (R u101 Z1987 101) 103),(R u103 (R u101 Z1987 101) 103)⟩,⟨(R u57 Z2950 57),(R (R Z7698 u44 44) u108 108),(R u57 Z2950 57),(R u57 Z2950 57)⟩,Z3881⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3888,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u91 Z980 91),Z5819,(R u91 Z980 91),(R u91 Z980 91)⟩,⟨(R u103 (R u101 Z1998 101) 103),Z6869,(R u103 (R u101 Z1998 101) 103),(R u103 (R u101 Z1998 101) 103)⟩,⟨(R u57 Z2956 57),(R (R Z7713 u44 44) u108 108),(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨(R u1 Z411 1),(R (R Z4834 u8 8) u72 72),(R u1 Z411 1),(R u1 Z411 1)⟩,⟨Z1199,Z6122,Z1199,Z1199⟩,⟨(R Z2431 u109 109),(R (R Z7018 u44 44) u108 108),(R Z2431 u109 109),(R Z2431 u109 109)⟩,⟨Z3207,Z7835,Z3207,Z3207⟩⟩,⟨⟨(R Z665 u69 69),Z5099,(R Z665 u69 69),(R Z665 u69 69)⟩,⟨(R u27 Z1397 27),(R (R Z6573 u44 44) u108 108),(R u27 Z1397 27),(R u27 Z1397 27)⟩,⟨(R u36 Z2655 36),(R (R Z7181 u44 44) u108 108),(R u36 Z2655 36),(R u36 Z2655 36)⟩,Z3376⟩,⟨⟨Z758,Z5404,Z758,Z758⟩,⟨(R u27 Z1571 27),(R (R Z6741 u44 44) u108 108),(R u27 Z1571 27),(R u27 Z1571 27)⟩,⟨Z2864,Z7386,Z2864,Z2864⟩,Z3663⟩⟩,⟨⟨⟨(R u34 (R u1 Z42 1) 34),(R (R Z4764 u8 8) u72 72),(R u34 (R u1 Z42 1) 34),(R u34 (R u1 Z42 1) 34)⟩,⟨(R u82 Z1029 82),Z5970,(R u82 Z1029 82),(R u82 Z1029 82)⟩,⟨Z2162,Z6909,Z2162,Z2162⟩,⟨(R u121 (R u91 Z3040 91) 121),(R (R Z7777 u44 44) u108 108),(R u121 (R u91 Z3040 91) 121),(R u121 (R u91 Z3040 91) 121)⟩⟩,⟨⟨Z483,(R (R Z4872 u8 8) u72 72),Z483,Z483⟩,⟨(R Z1227 u8 8),(R (R Z6206 u44 44) u108 108),(R Z1227 u8 8),(R Z1227 u8 8)⟩,⟨Z2470,Z7060,Z2470,Z2470⟩,Z3264⟩,⟨⟨Z682,Z5141,Z682,Z682⟩,⟨Z1470,Z6610,Z1470,Z1470⟩,⟨Z2684,Z7263,Z2684,Z2684⟩,Z3443⟩,⟨⟨(R Z803 u8 8),Z5479,(R Z803 u8 8),(R Z803 u8 8)⟩,⟨Z1621,Z6768,Z1621,Z1621⟩,⟨Z2887,Z7462,Z2887,Z2887⟩,Z3752⟩⟩,⟨⟨⟨(R u65 Z118 65),(R (R Z4782 u8 8) u72 72),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u21 Z1099 21),Z6018,(R u21 Z1099 21),(R u21 Z1099 21)⟩,⟨(R u37 Z2291 37),(R (R Z6939 u44 44) u108 108),(R u37 Z2291 37),(R u37 Z2291 37)⟩,⟨Z3105,(R (R Z7799 u44 44) u108 108),Z3105,Z3105⟩⟩,⟨⟨(R u91 Z541 91),(R (R Z4899 u8 8) u72 72),(R u91 Z541 91),(R u91 Z541 91)⟩,⟨(R u57 (R u27 Z1258 27) 57),Z6308,(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,⟨(R u34 Z2547 34),Z7116,(R u34 Z2547 34),(R u34 Z2547 34)⟩,Z3281⟩,⟨⟨Z703,Z5180,Z703,Z703⟩,⟨Z1513,(R (R Z6648 u44 44) u108 108),Z1513,Z1513⟩,⟨Z2758,Z7296,Z2758,Z2758⟩,Z3525⟩,⟨⟨(R u82 (R u65 Z859 65) 82),Z5529,(R u82 (R u65 Z859 65) 82),(R u82 (R u65 Z859 65) 82)⟩,⟨Z1650,Z6790,Z1650,Z1650⟩,⟨Z2905,Z7481,Z2905,Z2905⟩,Z3818⟩⟩,⟨⟨⟨(R (R (R Z269 u5 5) u8 8) u38 38),(R (R Z4807 u8 8) u72 72),(R (R (R Z269 u5 5) u8 8) u38 38),(R (R (R Z269 u5 5) u8 8) u38 38)⟩,⟨(R u82 Z1140 82),Z6060,(R u82 Z1140 82),(R u82 Z1140 82)⟩,⟨(R (R Z2377 u102 102) u109 109),Z6990,(R (R Z2377 u102 102) u109 109),(R (R Z2377 u102 102) u109 109)⟩,⟨Z3179,(R (R Z7819 u44 44) u108 108),Z3179,Z3179⟩⟩,⟨⟨Z603,Z5073,Z603,Z603⟩,⟨(R u27 Z1377 27),(R (R Z6468 u44 44) u108 108),(R u27 Z1377 27),(R u27 Z1377 27)⟩,⟨Z2621,(R (R Z7152 u44 44) u108 108),Z2621,Z2621⟩,Z3306⟩,⟨⟨Z719,Z5309,Z719,Z719⟩,⟨Z1542,Z6715,Z1542,Z1542⟩,⟨Z2806,Z7364,Z2806,Z2806⟩,Z3596⟩,⟨⟨(R u82 Z931 82),Z5660,(R u82 Z931 82),(R u82 Z931 82)⟩,⟨(R u36 Z1824 36),Z6852,(R u36 Z1824 36),(R u36 Z1824 36)⟩,⟨(R u121 Z2937 121),(R (R Z7667 u44 44) u108 108),(R u121 Z2937 121),(R u121 Z2937 121)⟩,Z3862⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R Z4745 u8 8) u72 72),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1008,Z5850,Z1008,Z1008⟩,⟨Z2011,Z6875,Z2011,Z2011⟩,⟨(R u121 Z2976 121),(R (R Z7717 u44 44) u108 108),(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩,⟨⟨(R u65 Z437 65),(R (R Z4843 u8 8) u72 72),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1203,(R (R Z6141 u44 44) u108 108),Z1203,Z1203⟩,⟨Z2439,Z7022,Z2439,Z2439⟩,⟨Z3211,Z7850,Z3211,Z3211⟩⟩,⟨⟨(R (R Z670 u69 69) u109 109),Z5106,(R (R Z670 u69 69) u109 109),(R (R Z670 u69 69) u109 109)⟩,⟨(R u91 Z1421 91),Z6577,(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨(R u36 Z2659 36),(R (R Z7195 u44 44) u108 108),(R u36 Z2659 36),(R u36 Z2659 36)⟩,Z3384⟩,⟨⟨Z772,Z5412,Z772,Z772⟩,⟨(R u91 Z1585 91),Z6745,(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨Z2869,Z7426,Z2869,Z2869⟩,Z3689⟩⟩,⟨⟨⟨(R u82 (R u65 Z64 65) 82),(R (R Z4768 u8 8) u72 72),(R u82 (R u65 Z64 65) 82),(R u82 (R u65 Z64 65) 82)⟩,⟨Z1034,Z5994,Z1034,Z1034⟩,⟨(R (R Z2167 u98 98) u108 108),Z6913,(R (R Z2167 u98 98) u108 108),(R (R Z2167 u98 98) u108 108)⟩,⟨Z3074,(R (R Z7781 u44 44) u108 108),Z3074,Z3074⟩⟩,⟨⟨Z497,(R (R Z4883 u8 8) u72 72),Z497,Z497⟩,⟨Z1236,Z6246,Z1236,Z1236⟩,⟨Z2481,Z7070,Z2481,Z2481⟩,Z3268⟩,⟨⟨Z686,Z5159,Z686,Z686⟩,⟨(R Z1494 u85 85),Z6622,(R Z1494 u85 85),(R Z1494 u85 85)⟩,⟨(R Z2696 u100 100),Z7267,(R Z2696 u100 100),(R Z2696 u100 100)⟩,Z3456⟩,⟨⟨Z813,Z5493,Z813,Z813⟩,⟨Z1631,Z6773,Z1631,Z1631⟩,⟨Z2891,Z7467,Z2891,Z2891⟩,Z3762⟩⟩,⟨⟨⟨Z139,(R (R Z4787 u8 8) u72 72),Z139,Z139⟩,⟨Z1109,Z6025,Z1109,Z1109⟩,⟨Z2341,Z6944,Z2341,Z2341⟩,⟨(R u57 Z3117 57),Z7803,(R u57 Z3117 57),(R u57 Z3117 57)⟩⟩,⟨⟨(R u91 Z550 91),(R (R Z4903 u8 8) u72 72),(R u91 Z550 91),(R u91 Z550 91)⟩,⟨(R u121 (R u91 Z1293 91) 121),(R (R Z6322 u44 44) u108 108),(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,⟨Z2568,(R (R Z7138 u44 44) u108 108),Z2568,Z2568⟩,Z3288⟩,⟨⟨Z707,Z5188,Z707,Z707⟩,⟨Z1526,Z6666,Z1526,Z1526⟩,⟨(R Z2776 u38 38),Z7303,(R Z2776 u38 38),(R Z2776 u38 38)⟩,Z3551⟩,⟨⟨(R u82 Z913 82),Z5540,(R u82 Z913 82),(R u82 Z913 82)⟩,⟨Z1654,(R (R Z6822 u44 44) u108 108),Z1654,Z1654⟩,⟨Z2909,Z7652,Z2909,Z2909⟩,Z3825⟩⟩,⟨⟨⟨(R (R Z294 u69 69) u72 72),(R (R Z4812 u8 8) u72 72),(R (R Z294 u69 69) u72 72),(R (R Z294 u69 69) u72 72)⟩,⟨(R u21 Z1151 21),Z6070,(R u21 Z1151 21),(R u21 Z1151 21)⟩,⟨Z2382,Z7005,Z2382,Z2382⟩,⟨Z3192,(R (R Z7823 u44 44) u108 108),Z3192,Z3192⟩⟩,⟨⟨(R Z613 u108 108),Z5082,(R Z613 u108 108),(R Z613 u108 108)⟩,⟨(R u91 Z1381 91),Z6482,(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨Z2642,(R (R Z7156 u44 44) u108 108),Z2642,Z2642⟩,Z3310⟩,⟨⟨Z724,Z5337,Z724,Z724⟩,⟨Z1548,Z6723,Z1548,Z1548⟩,⟨Z2821,Z7372,Z2821,Z2821⟩,Z3613⟩,⟨⟨(R u82 Z935 82),Z5677,(R u82 Z935 82),(R u82 Z935 82)⟩,⟨(R u36 (R u34 Z1831 34) 36),(R (R Z6856 u44 44) u108 108),(R u36 (R u34 Z1831 34) 36),(R u36 (R u34 Z1831 34) 36)⟩,⟨(R u121 Z2943 121),(R (R Z7671 u44 44) u108 108),(R u121 Z2943 121),(R u121 Z2943 121)⟩,Z3868⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R Z4753 u8 8) u72 72),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u82 Z1016 82),Z5863,(R u82 Z1016 82),(R u82 Z1016 82)⟩,⟨(R u121 Z2100 121),Z6883,(R u121 Z2100 121),(R u121 Z2100 121)⟩,⟨(R u121 Z2981 121),(R (R Z7769 u44 44) u108 108),(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨(R u65 Z450 65),(R (R Z4847 u8 8) u72 72),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1210,Z6146,Z1210,Z1210⟩,⟨Z2449,Z7029,Z2449,Z2449⟩,Z3236⟩,⟨⟨Z674,Z5123,Z674,Z674⟩,⟨(R u91 Z1426 91),Z6586,(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨(R u36 Z2663 36),(R (R Z7231 u44 44) u108 108),(R u36 Z2663 36),(R u36 Z2663 36)⟩,Z3390⟩,⟨⟨Z776,Z5428,Z776,Z776⟩,⟨(R u91 Z1592 91),Z6753,(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨Z2874,Z7431,Z2874,Z2874⟩,Z3696⟩⟩,⟨⟨⟨Z88,(R (R Z4772 u8 8) u72 72),Z88,Z88⟩,⟨(R u21 (R Z1063 u5 5) 21),Z5998,(R u21 (R Z1063 u5 5) 21),(R u21 (R Z1063 u5 5) 21)⟩,⟨(R Z2217 u108 108),Z6924,(R Z2217 u108 108),(R Z2217 u108 108)⟩,⟨Z3089,Z7787,Z3089,Z3089⟩⟩,⟨⟨Z504,(R (R Z4888 u8 8) u72 72),Z504,Z504⟩,⟨Z1245,(R (R Z6265 u44 44) u108 108),Z1245,Z1245⟩,⟨Z2485,Z7076,Z2485,Z2485⟩,Z3272⟩,⟨⟨Z690,Z5164,Z690,Z690⟩,⟨Z1501,(R (R Z6637 u44 44) u108 108),Z1501,Z1501⟩,⟨(R u37 Z2703 37),(R (R Z7274 u44 44) u108 108),(R u37 Z2703 37),(R u37 Z2703 37)⟩,Z3475⟩,⟨⟨Z822,Z5506,Z822,Z822⟩,⟨Z1640,Z6777,Z1640,Z1640⟩,⟨Z2897,(R (R Z7471 u44 44) u108 108),Z2897,Z2897⟩,Z3786⟩⟩,⟨⟨⟨Z181,(R (R Z4794 u8 8) u72 72),Z181,Z181⟩,⟨(R u82 Z1132 82),Z6034,(R u82 Z1132 82),(R u82 Z1132 82)⟩,⟨(R Z2350 u38 38),Z6976,(R Z2350 u38 38),(R Z2350 u38 38)⟩,⟨(R u121 Z3138 121),Z7807,(R u121 Z3138 121),(R u121 Z3138 121)⟩⟩,⟨⟨Z566,Z4970,Z566,Z566⟩,⟨(R Z1329 u18 18),Z6334,(R Z1329 u18 18),(R Z1329 u18 18)⟩,⟨(R u82 Z2580 82),Z7143,(R u82 Z2580 82),(R u82 Z2580 82)⟩,Z3297⟩,⟨⟨Z711,Z5192,Z711,Z711⟩,⟨Z1531,Z6690,Z1531,Z1531⟩,⟨Z2792,Z7338,Z2792,Z2792⟩,Z3568⟩,⟨⟨(R u82 Z921 82),Z5578,(R u82 Z921 82),(R u82 Z921 82)⟩,⟨Z1658,Z6833,Z1658,Z1658⟩,⟨(R u57 Z2929 57),Z7656,(R u57 Z2929 57),(R u57 Z2929 57)⟩,Z3835⟩⟩,⟨⟨⟨(R (R Z298 u69 69) u102 102),(R (R Z4817 u8 8) u72 72),(R (R Z298 u69 69) u102 102),(R (R Z298 u69 69) u102 102)⟩,⟨(R u21 Z1164 21),Z6084,(R u21 Z1164 21),(R u21 Z1164 21)⟩,⟨Z2392,(R (R Z7009 u44 44) u108 108),Z2392,Z2392⟩,⟨Z3198,(R (R Z7827 u44 44) u108 108),Z3198,Z3198⟩⟩,⟨⟨(R Z617 u108 108),Z5087,(R Z617 u108 108),(R Z617 u108 108)⟩,⟨(R u91 Z1385 91),(R (R Z6506 u44 44) u108 108),(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨Z2647,Z7161,Z2647,Z2647⟩,Z3322⟩,⟨⟨Z732,Z5350,Z732,Z732⟩,⟨Z1552,Z6727,Z1552,Z1552⟩,⟨(R Z2830 u39 39),(R (R Z7378 u44 44) u108 108),(R Z2830 u39 39),(R Z2830 u39 39)⟩,Z3620⟩,⟨⟨(R u27 Z954 27),Z5737,(R u27 Z954 27),(R u27 Z954 27)⟩,⟨(R (R (R u37 (R (R Z1888 u5 5) u33 33) 37) u38 38) u39 39),Z6861,(R (R (R u37 (R (R Z1888 u5 5) u33 33) 37) u38 38) u39 39),(R (R (R u37 (R (R Z1888 u5 5) u33 33) 37) u38 38) u39 39)⟩,⟨(R u57 Z2947 57),Z7678,(R u57 Z2947 57),(R u57 Z2947 57)⟩,Z3876⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),(R (R Z4757 u8 8) u72 72),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1025,Z5954,Z1025,Z1025⟩,⟨(R u34 Z2126 34),Z6896,(R u34 Z2126 34),(R u34 Z2126 34)⟩,⟨(R u57 (R u27 Z3014 27) 57),Z7773,(R u57 (R u27 Z3014 27) 57),(R u57 (R u27 Z3014 27) 57)⟩⟩,⟨⟨Z478,(R (R Z4856 u8 8) u72 72),Z478,Z478⟩,⟨(R Z1222 u8 8),Z6166,(R Z1222 u8 8),(R Z1222 u8 8)⟩,⟨(R Z2458 u44 44),Z7048,(R Z2458 u44 44),(R Z2458 u44 44)⟩,Z3259⟩,⟨⟨Z678,Z5134,Z678,Z678⟩,⟨(R u91 Z1430 91),(R (R Z6601 u44 44) u108 108),(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨(R u36 Z2667 36),Z7245,(R u36 Z2667 36),(R u36 Z2667 36)⟩,Z3417⟩,⟨⟨(R Z798 u8 8),Z5461,(R Z798 u8 8),(R Z798 u8 8)⟩,⟨Z1606,Z6758,Z1606,Z1606⟩,⟨Z2878,Z7440,Z2878,Z2878⟩,Z3745⟩⟩,⟨⟨⟨(R u1 Z101 1),(R (R Z4777 u8 8) u72 72),(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R u21 (R Z1068 u5 5) 21),(R (R Z6003 u44 44) u108 108),(R u21 (R Z1068 u5 5) 21),(R u21 (R Z1068 u5 5) 21)⟩,⟨(R u37 Z2278 37),Z6928,(R u37 Z2278 37),(R u37 Z2278 37)⟩,⟨Z3100,Z7792,Z3100,Z3100⟩⟩,⟨⟨Z509,(R (R Z4892 u8 8) u72 72),Z509,Z509⟩,⟨(R Z1251 u72 72),Z6272,(R Z1251 u72 72),(R Z1251 u72 72)⟩,⟨(R u121 Z2516 121),Z7109,(R u121 Z2516 121),(R u121 Z2516 121)⟩,Z3276⟩,⟨⟨Z699,Z5175,Z699,Z699⟩,⟨Z1507,(R (R Z6642 u44 44) u108 108),Z1507,Z1507⟩,⟨(R u37 (R u21 Z2716 21) 37),Z7279,(R u37 (R u21 Z2716 21) 37),(R u37 (R u21 Z2716 21) 37)⟩,Z3515⟩,⟨⟨(R Z829 u72 72),Z5510,(R Z829 u72 72),(R Z829 u72 72)⟩,⟨Z1646,(R (R Z6786 u44 44) u108 108),Z1646,Z1646⟩,⟨Z2901,Z7476,Z2901,Z2901⟩,Z3811⟩⟩,⟨⟨⟨(R Z191 u100 100),(R (R Z4801 u8 8) u72 72),(R Z191 u100 100),(R Z191 u100 100)⟩,⟨Z1136,Z6044,Z1136,Z1136⟩,⟨(R Z2355 u38 38),Z6983,(R Z2355 u38 38),(R Z2355 u38 38)⟩,⟨Z3172,Z7812,Z3172,Z3172⟩⟩,⟨⟨Z592,Z5065,Z592,Z592⟩,⟨(R u82 Z1350 82),Z6450,(R u82 Z1350 82),(R u82 Z1350 82)⟩,⟨Z2594,Z7147,Z2594,Z2594⟩,Z3302⟩,⟨⟨Z715,Z5221,Z715,Z715⟩,⟨Z1538,Z6704,Z1538,Z1538⟩,⟨(R Z2801 u117 117),Z7349,(R Z2801 u117 117),(R Z2801 u117 117)⟩,Z3574⟩,⟨⟨(R u82 Z926 82),Z5604,(R u82 Z926 82),(R u82 Z926 82)⟩,⟨(R (R Z1815 u97 97) u100 100),Z6848,(R (R Z1815 u97 97) u100 100),(R (R Z1815 u97 97) u100 100)⟩,⟨(R u121 Z2933 121),Z7662,(R u121 Z2933 121),(R u121 Z2933 121)⟩,Z3858⟩⟩,⟨⟨⟨(R (R (R Z323 u5 5) u8 8) u39 39),(R (R Z4824 u8 8) u72 72),(R (R (R Z323 u5 5) u8 8) u39 39),(R (R (R Z323 u5 5) u8 8) u39 39)⟩,⟨(R Z1195 u85 85),Z6092,(R Z1195 u85 85),(R Z1195 u85 85)⟩,⟨(R Z2403 u39 39),Z7014,(R Z2403 u39 39),(R Z2403 u39 39)⟩,⟨Z3203,(R (R Z7831 u44 44) u108 108),Z3203,Z3203⟩⟩,⟨⟨(R Z640 u5 5),Z5093,(R Z640 u5 5),(R Z640 u5 5)⟩,⟨(R u91 Z1390 91),Z6518,(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨Z2651,Z7172,Z2651,Z2651⟩,Z3353⟩,⟨⟨Z751,Z5370,Z751,Z751⟩,⟨(R u27 Z1559 27),Z6733,(R u27 Z1559 27),(R u27 Z1559 27)⟩,⟨Z2860,(R (R Z7382 u44 44) u108 108),Z2860,Z2860⟩,Z3637⟩,⟨⟨(R u91 Z971 91),Z5749,(R u91 Z971 91),(R u91 Z971 91)⟩,⟨(R u103 (R u101 Z1988 101) 103),(R (R Z6865 u44 44) u108 108),(R u103 (R u101 Z1988 101) 103),(R u103 (R u101 Z1988 101) 103)⟩,⟨(R u57 Z2951 57),Z7699,(R u57 Z2951 57),(R u57 Z2951 57)⟩,Z3882⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3891,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u91 Z982 91),Z5847,(R u91 Z982 91),(R u91 Z982 91)⟩,⟨(R u103 (R u101 Z1999 101) 103),Z6871,(R u103 (R u101 Z1999 101) 103),(R u103 (R u101 Z1999 101) 103)⟩,⟨(R u121 Z2973 121),(R (R Z7714 u44 44) u108 108),(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩,⟨⟨(R u1 Z417 1),(R (R Z4838 u8 8) u72 72),(R u1 Z417 1),(R u1 Z417 1)⟩,⟨(R Z1200 u85 85),Z6126,(R Z1200 u85 85),(R Z1200 u85 85)⟩,⟨Z2435,(R (R Z7019 u44 44) u108 108),Z2435,Z2435⟩,⟨Z3208,Z7836,Z3208,Z3208⟩⟩,⟨⟨(R (R Z666 u69 69) u109 109),Z5100,(R (R Z666 u69 69) u109 109),(R (R Z666 u69 69) u109 109)⟩,⟨(R u27 Z1398 27),(R (R Z6574 u44 44) u108 108),(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨Z2656,Z7182,Z2656,Z2656⟩,Z3378⟩,⟨⟨Z760,Z5405,Z760,Z760⟩,⟨(R u27 Z1572 27),Z6742,(R u27 Z1572 27),(R u27 Z1572 27)⟩,⟨Z2866,Z7389,Z2866,Z2866⟩,Z3666⟩⟩,⟨⟨⟨(R u34 (R u1 Z44 1) 34),(R (R Z4765 u8 8) u72 72),(R u34 (R u1 Z44 1) 34),(R u34 (R u1 Z44 1) 34)⟩,⟨(R u82 Z1030 82),Z5982,(R u82 Z1030 82),(R u82 Z1030 82)⟩,⟨(R (R Z2164 u98 98) u108 108),(R (R Z6910 u44 44) u108 108),(R (R Z2164 u98 98) u108 108),(R (R Z2164 u98 98) u108 108)⟩,⟨(R u121 (R u91 Z3041 91) 121),(R (R Z7778 u44 44) u108 108),(R u121 (R u91 Z3041 91) 121),(R u121 (R u91 Z3041 91) 121)⟩⟩,⟨⟨Z484,(R (R Z4874 u8 8) u72 72),Z484,Z484⟩,⟨Z1229,Z6210,Z1229,Z1229⟩,⟨Z2475,(R (R Z7061 u44 44) u108 108),Z2475,Z2475⟩,Z3265⟩,⟨⟨Z683,Z5144,Z683,Z683⟩,⟨Z1476,Z6612,Z1476,Z1476⟩,⟨Z2686,Z7264,Z2686,Z2686⟩,Z3446⟩,⟨⟨Z807,Z5481,Z807,Z807⟩,⟨Z1622,Z6770,Z1622,Z1622⟩,⟨Z2888,Z7463,Z2888,Z2888⟩,Z3754⟩⟩,⟨⟨⟨(R u65 Z125 65),(R (R Z4783 u8 8) u72 72),(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R u21 Z1103 21),Z6021,(R u21 Z1103 21),(R u21 Z1103 21)⟩,⟨(R u37 Z2296 37),Z6940,(R u37 Z2296 37),(R u37 Z2296 37)⟩,⟨(R u57 Z3106 57),(R (R Z7800 u44 44) u108 108),(R u57 Z3106 57),(R u57 Z3106 57)⟩⟩,⟨⟨(R u91 Z544 91),(R (R Z4900 u8 8) u72 72),(R u91 Z544 91),(R u91 Z544 91)⟩,⟨(R u57 (R u27 Z1267 27) 57),Z6314,(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,⟨(R u34 Z2553 34),Z7119,(R u34 Z2553 34),(R u34 Z2553 34)⟩,Z3282⟩,⟨⟨Z704,Z5181,Z704,Z704⟩,⟨Z1514,(R (R Z6650 u44 44) u108 108),Z1514,Z1514⟩,⟨Z2764,Z7299,Z2764,Z2764⟩,Z3545⟩,⟨⟨(R u82 (R u65 Z866 65) 82),Z5530,(R u82 (R u65 Z866 65) 82),(R u82 (R u65 Z866 65) 82)⟩,⟨Z1651,Z6791,Z1651,Z1651⟩,⟨Z2906,Z7482,Z2906,Z2906⟩,Z3820⟩⟩,⟨⟨⟨(R (R (R Z270 u5 5) u8 8) u38 38),(R (R Z4809 u8 8) u72 72),(R (R (R Z270 u5 5) u8 8) u38 38),(R (R (R Z270 u5 5) u8 8) u38 38)⟩,⟨Z1141,Z6065,Z1141,Z1141⟩,⟨(R Z2378 u109 109),Z7001,(R Z2378 u109 109),(R Z2378 u109 109)⟩,⟨Z3180,(R (R Z7820 u44 44) u108 108),Z3180,Z3180⟩⟩,⟨⟨Z605,Z5076,Z605,Z605⟩,⟨(R u91 Z1378 91),Z6470,(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨Z2623,(R (R Z7153 u44 44) u108 108),Z2623,Z2623⟩,Z3307⟩,⟨⟨Z720,Z5327,Z720,Z720⟩,⟨Z1545,Z6716,Z1545,Z1545⟩,⟨Z2808,Z7369,Z2808,Z2808⟩,Z3598⟩,⟨⟨(R u82 Z932 82),Z5662,(R u82 Z932 82),(R u82 Z932 82)⟩,⟨(R u36 Z1825 36),Z6853,(R u36 Z1825 36),(R u36 Z1825 36)⟩,⟨(R u121 Z2938 121),(R (R Z7668 u44 44) u108 108),(R u121 Z2938 121),(R u121 Z2938 121)⟩,Z3863⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z4750 u8 8) u72 72),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R Z1011 u18 18),Z5853,(R Z1011 u18 18),(R Z1011 u18 18)⟩,⟨(R (R (R Z2035 u8 8) u38 38) u39 39),Z6876,(R (R (R Z2035 u8 8) u38 38) u39 39),(R (R (R Z2035 u8 8) u38 38) u39 39)⟩,⟨(R u121 Z2978 121),Z7720,(R u121 Z2978 121),(R u121 Z2978 121)⟩⟩,⟨⟨(R u65 Z441 65),(R (R Z4844 u8 8) u72 72),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1205,(R (R Z6142 u44 44) u108 108),Z1205,Z1205⟩,⟨Z2443,Z7023,Z2443,Z2443⟩,Z3219⟩,⟨⟨Z671,Z5108,Z671,Z671⟩,⟨(R u91 Z1423 91),Z6578,(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨Z2660,Z7198,Z2660,Z2660⟩,Z3385⟩,⟨⟨Z773,Z5420,Z773,Z773⟩,⟨(R u91 Z1586 91),Z6746,(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨Z2870,(R (R Z7427 u44 44) u108 108),Z2870,Z2870⟩,Z3690⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z4769 u8 8) u72 72),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1035,Z5995,Z1035,Z1035⟩,⟨(R (R Z2169 u98 98) u108 108),Z6917,(R (R Z2169 u98 98) u108 108),(R (R Z2169 u98 98) u108 108)⟩,⟨(R Z3075 u44 44),Z7782,(R Z3075 u44 44),(R Z3075 u44 44)⟩⟩,⟨⟨Z498,(R (R Z4885 u8 8) u72 72),Z498,Z498⟩,⟨Z1238,Z6250,Z1238,Z1238⟩,⟨(R Z2482 u108 108),Z7071,(R Z2482 u108 108),(R Z2482 u108 108)⟩,Z3269⟩,⟨⟨Z687,Z5161,Z687,Z687⟩,⟨(R Z1495 u85 85),(R (R Z6630 u44 44) u108 108),(R Z1495 u85 85),(R Z1495 u85 85)⟩,⟨(R Z2697 u100 100),Z7270,(R Z2697 u100 100),(R Z2697 u100 100)⟩,Z3469⟩,⟨⟨Z815,Z5494,Z815,Z815⟩,⟨Z1634,Z6774,Z1634,Z1634⟩,⟨Z2892,(R (R Z7468 u44 44) u108 108),Z2892,Z2892⟩,Z3763⟩⟩,⟨⟨⟨Z141,(R (R Z4788 u8 8) u72 72),Z141,Z141⟩,⟨Z1110,Z6026,Z1110,Z1110⟩,⟨Z2342,Z6973,Z2342,Z2342⟩,⟨(R u57 Z3118 57),Z7804,(R u57 Z3118 57),(R u57 Z3118 57)⟩⟩,⟨⟨(R u91 Z554 91),Z4914,(R u91 Z554 91),(R u91 Z554 91)⟩,⟨(R u121 (R u91 Z1295 91) 121),Z6328,(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,⟨(R u82 Z2571 82),Z7139,(R u82 Z2571 82),(R u82 Z2571 82)⟩,Z3289⟩,⟨⟨Z708,Z5189,Z708,Z708⟩,⟨Z1527,Z6670,Z1527,Z1527⟩,⟨(R Z2777 u38 38),Z7335,(R Z2777 u38 38),(R Z2777 u38 38)⟩,Z3563⟩,⟨⟨(R u82 Z914 82),Z5552,(R u82 Z914 82),(R u82 Z914 82)⟩,⟨Z1655,Z6827,Z1655,Z1655⟩,⟨Z2910,(R (R Z7653 u44 44) u108 108),Z2910,Z2910⟩,Z3829⟩⟩,⟨⟨⟨(R (R (R Z295 u69 69) u72 72) u102 102),(R (R Z4813 u8 8) u72 72),(R (R (R Z295 u69 69) u72 72) u102 102),(R (R (R Z295 u69 69) u72 72) u102 102)⟩,⟨(R u21 Z1152 21),(R (R Z6074 u44 44) u108 108),(R u21 Z1152 21),(R u21 Z1152 21)⟩,⟨Z2385,Z7006,Z2385,Z2385⟩,⟨Z3193,(R (R Z7824 u44 44) u108 108),Z3193,Z3193⟩⟩,⟨⟨(R Z614 u108 108),Z5083,(R Z614 u108 108),(R Z614 u108 108)⟩,⟨(R u91 Z1382 91),Z6486,(R u91 Z1382 91),(R u91 Z1382 91)⟩,⟨Z2644,(R (R Z7157 u44 44) u108 108),Z2644,Z2644⟩,Z3312⟩,⟨⟨Z726,Z5338,Z726,Z726⟩,⟨Z1549,(R (R Z6724 u44 44) u108 108),Z1549,Z1549⟩,⟨Z2824,Z7373,Z2824,Z2824⟩,Z3614⟩,⟨⟨Z936,Z5734,Z936,Z936⟩,⟨(R u36 (R u34 Z1834 34) 36),Z6858,(R u36 (R u34 Z1834 34) 36),(R u36 (R u34 Z1834 34) 36)⟩,⟨(R u121 Z2944 121),(R (R Z7672 u44 44) u108 108),(R u121 Z2944 121),(R u121 Z2944 121)⟩,Z3873⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R (R Z4754 u8 8) u72 72),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u82 Z1018 82),Z5869,(R u82 Z1018 82),(R u82 Z1018 82)⟩,⟨(R u121 Z2106 121),Z6892,(R u121 Z2106 121),(R u121 Z2106 121)⟩,⟨(R u121 Z2982 121),Z7770,(R u121 Z2982 121),(R u121 Z2982 121)⟩⟩,⟨⟨Z455,(R (R Z4848 u8 8) u72 72),Z455,Z455⟩,⟨Z1212,Z6154,Z1212,Z1212⟩,⟨Z2450,Z7044,Z2450,Z2450⟩,Z3245⟩,⟨⟨Z675,Z5129,Z675,Z675⟩,⟨(R u91 Z1427 91),Z6590,(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨(R u36 Z2664 36),Z7236,(R u36 Z2664 36),(R u36 Z2664 36)⟩,Z3412⟩,⟨⟨Z777,Z5431,Z777,Z777⟩,⟨(R u91 Z1597 91),Z6755,(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨Z2875,Z7432,Z2875,Z2875⟩,Z3719⟩⟩,⟨⟨⟨(R u1 Z89 1),(R (R Z4773 u8 8) u72 72),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u21 (R Z1065 u5 5) 21),Z5999,(R u21 (R Z1065 u5 5) 21),(R u21 (R Z1065 u5 5) 21)⟩,⟨(R Z2219 u108 108),(R (R Z6925 u44 44) u108 108),(R Z2219 u108 108),(R Z2219 u108 108)⟩,⟨Z3093,Z7788,Z3093,Z3093⟩⟩,⟨⟨Z506,(R (R Z4889 u8 8) u72 72),Z506,Z506⟩,⟨(R Z1248 u72 72),(R (R Z6266 u44 44) u108 108),(R Z1248 u72 72),(R Z1248 u72 72)⟩,⟨(R Z2486 u108 108),Z7077,(R Z2486 u108 108),(R Z2486 u108 108)⟩,Z3273⟩,⟨⟨Z691,Z5165,Z691,Z691⟩,⟨Z1503,(R (R Z6638 u44 44) u108 108),Z1503,Z1503⟩,⟨(R u37 Z2708 37),(R (R Z7275 u44 44) u108 108),(R u37 Z2708 37),(R u37 Z2708 37)⟩,Z3508⟩,⟨⟨(R Z824 u72 72),Z5507,(R Z824 u72 72),(R Z824 u72 72)⟩,⟨Z1641,Z6778,Z1641,Z1641⟩,⟨Z2898,(R (R Z7472 u44 44) u108 108),Z2898,Z2898⟩,Z3787⟩⟩,⟨⟨⟨(R Z188 u72 72),(R (R Z4795 u8 8) u72 72),(R Z188 u72 72),(R Z188 u72 72)⟩,⟨(R u82 Z1133 82),Z6038,(R u82 Z1133 82),(R u82 Z1133 82)⟩,⟨(R Z2351 u38 38),Z6977,(R Z2351 u38 38),(R Z2351 u38 38)⟩,⟨(R u121 Z3144 121),Z7808,(R u121 Z3144 121),(R u121 Z3144 121)⟩⟩,⟨⟨Z576,Z5058,Z576,Z576⟩,⟨Z1330,Z6338,Z1330,Z1330⟩,⟨(R u82 Z2582 82),Z7144,(R u82 Z2582 82),(R u82 Z2582 82)⟩,Z3298⟩,⟨⟨Z712,Z5199,Z712,Z712⟩,⟨Z1533,Z6694,Z1533,Z1533⟩,⟨Z2794,Z7341,Z2794,Z2794⟩,Z3569⟩,⟨⟨(R u82 Z922 82),Z5579,(R u82 Z922 82),(R u82 Z922 82)⟩,⟨(R u36 (R u34 Z1726 34) 36),Z6834,(R u36 (R u34 Z1726 34) 36),(R u36 (R u34 Z1726 34) 36)⟩,⟨(R u121 Z2930 121),Z7658,(R u121 Z2930 121),(R u121 Z2930 121)⟩,Z3839⟩⟩,⟨⟨⟨Z300,(R (R Z4819 u8 8) u72 72),Z300,Z300⟩,⟨Z1181,Z6086,Z1181,Z1181⟩,⟨Z2394,Z7010,Z2394,Z2394⟩,⟨Z3199,(R (R Z7828 u44 44) u108 108),Z3199,Z3199⟩⟩,⟨⟨Z618,Z5088,Z618,Z618⟩,⟨(R u91 Z1387 91),(R (R Z6508 u44 44) u108 108),(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨Z2648,Z7163,Z2648,Z2648⟩,Z3326⟩,⟨⟨Z733,Z5352,Z733,Z733⟩,⟨Z1553,Z6729,Z1553,Z1553⟩,⟨(R Z2831 u39 39),(R (R Z7379 u44 44) u108 108),(R Z2831 u39 39),(R Z2831 u39 39)⟩,Z3632⟩,⟨⟨(R u91 Z964 91),Z5746,(R u91 Z964 91),(R u91 Z964 91)⟩,⟨(R u103 (R u101 Z1985 101) 103),Z6862,(R u103 (R u101 Z1985 101) 103),(R u103 (R u101 Z1985 101) 103)⟩,⟨(R u57 Z2948 57),Z7680,(R u57 Z2948 57),(R u57 Z2948 57)⟩,Z3879⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),(R (R Z4759 u8 8) u72 72),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u82 Z1026 82),Z5958,(R u82 Z1026 82),(R u82 Z1026 82)⟩,⟨(R u34 Z2135 34),Z6899,(R u34 Z2135 34),(R u34 Z2135 34)⟩,⟨(R u57 (R u27 Z3015 27) 57),Z7774,(R u57 (R u27 Z3015 27) 57),(R u57 (R u27 Z3015 27) 57)⟩⟩,⟨⟨Z480,(R (R Z4857 u8 8) u72 72),Z480,Z480⟩,⟨Z1223,Z6170,Z1223,Z1223⟩,⟨(R Z2461 u44 44),Z7051,(R Z2461 u44 44),(R Z2461 u44 44)⟩,Z3260⟩,⟨⟨Z679,Z5135,Z679,Z679⟩,⟨Z1447,(R (R Z6602 u44 44) u108 108),Z1447,Z1447⟩,⟨Z2674,Z7257,Z2674,Z2674⟩,Z3420⟩,⟨⟨(R Z799 u8 8),Z5462,(R Z799 u8 8),(R Z799 u8 8)⟩,⟨Z1615,Z6760,Z1615,Z1615⟩,⟨Z2879,Z7442,Z2879,Z2879⟩,Z3746⟩⟩,⟨⟨⟨(R u65 Z115 65),(R (R Z4778 u8 8) u72 72),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1095,Z6006,Z1095,Z1095⟩,⟨(R u37 Z2285 37),Z6934,(R u37 Z2285 37),(R u37 Z2285 37)⟩,⟨(R Z3101 u108 108),Z7796,(R Z3101 u108 108),(R Z3101 u108 108)⟩⟩,⟨⟨Z510,(R (R Z4893 u8 8) u72 72),Z510,Z510⟩,⟨(R Z1252 u72 72),Z6276,(R Z1252 u72 72),(R Z1252 u72 72)⟩,⟨(R u121 Z2529 121),Z7110,(R u121 Z2529 121),(R u121 Z2529 121)⟩,Z3277⟩,⟨⟨Z700,Z5176,Z700,Z700⟩,⟨Z1508,(R (R Z6644 u44 44) u108 108),Z1508,Z1508⟩,⟨Z2753,Z7280,Z2753,Z2753⟩,Z3517⟩,⟨⟨Z830,Z5518,Z830,Z830⟩,⟨Z1647,Z6787,Z1647,Z1647⟩,⟨Z2902,Z7477,Z2902,Z2902⟩,Z3813⟩⟩,⟨⟨⟨(R (R Z192 u72 72) u100 100),(R (R Z4802 u8 8) u72 72),(R (R Z192 u72 72) u100 100),(R (R Z192 u72 72) u100 100)⟩,⟨Z1137,Z6054,Z1137,Z1137⟩,⟨Z2367,(R (R Z6985 u44 44) u108 108),Z2367,Z2367⟩,⟨Z3173,Z7813,Z3173,Z3173⟩⟩,⟨⟨Z593,Z5066,Z593,Z593⟩,⟨(R u82 Z1353 82),Z6458,(R u82 Z1353 82),(R u82 Z1353 82)⟩,⟨Z2600,Z7148,Z2600,Z2600⟩,Z3303⟩,⟨⟨Z716,Z5264,Z716,Z716⟩,⟨Z1539,Z6706,Z1539,Z1539⟩,⟨(R (R Z2802 u102 102) u117 117),Z7351,(R (R Z2802 u102 102) u117 117),(R (R Z2802 u102 102) u117 117)⟩,Z3575⟩,⟨⟨(R u82 Z927 82),Z5605,(R u82 Z927 82),(R u82 Z927 82)⟩,⟨(R u36 (R u34 Z1819 34) 36),(R (R Z6849 u44 44) u108 108),(R u36 (R u34 Z1819 34) 36),(R u36 (R u34 Z1819 34) 36)⟩,⟨(R u121 Z2934 121),Z7663,(R u121 Z2934 121),(R u121 Z2934 121)⟩,Z3859⟩⟩,⟨⟨⟨(R (R (R Z324 u5 5) u8 8) u39 39),(R (R Z4825 u8 8) u72 72),(R (R (R Z324 u5 5) u8 8) u39 39),(R (R (R Z324 u5 5) u8 8) u39 39)⟩,⟨(R Z1196 u85 85),Z6094,(R Z1196 u85 85),(R Z1196 u85 85)⟩,⟨(R Z2404 u39 39),Z7015,(R Z2404 u39 39),(R Z2404 u39 39)⟩,⟨Z3204,(R (R Z7832 u44 44) u108 108),Z3204,Z3204⟩⟩,⟨⟨(R Z642 u5 5),Z5095,(R Z642 u5 5),(R Z642 u5 5)⟩,⟨(R u91 Z1391 91),Z6520,(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨Z2652,Z7177,Z2652,Z2652⟩,Z3372⟩,⟨⟨Z752,Z5371,Z752,Z752⟩,⟨(R u27 Z1560 27),Z6737,(R u27 Z1560 27),(R u27 Z1560 27)⟩,⟨Z2861,Z7383,Z2861,Z2861⟩,Z3639⟩,⟨⟨(R u91 Z973 91),Z5750,(R u91 Z973 91),(R u91 Z973 91)⟩,⟨(R u103 (R u101 Z1995 101) 103),(R (R Z6866 u44 44) u108 108),(R u103 (R u101 Z1995 101) 103),(R u103 (R u101 Z1995 101) 103)⟩,⟨(R u57 Z2952 57),Z7703,(R u57 Z2952 57),(R u57 Z2952 57)⟩,Z3883⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p25494 ok25494)
