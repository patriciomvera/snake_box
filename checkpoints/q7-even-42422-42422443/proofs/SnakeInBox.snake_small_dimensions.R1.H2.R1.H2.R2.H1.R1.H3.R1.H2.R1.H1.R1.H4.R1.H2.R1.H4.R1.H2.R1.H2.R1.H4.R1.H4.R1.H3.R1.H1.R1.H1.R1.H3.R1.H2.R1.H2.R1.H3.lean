import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H3_R1_H2_R1_H2_R1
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
private def s22216 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 1026927927625547800) (lf 57349) (lf 57349)) (node (lf 15503581351) (lf 1466380) (lf 15503581351) (lf 15503581351)) (node (lf 8043744303020015894674) (lf 1044919782925008922) (lf 8043744303020015894674) (lf 8043744303020015894674)) (lf 991351)) (node (node (lf 1206980094170578948) (lf 1135014321366990912) (lf 1206980094170578948) (lf 1206980094170578948)) (node (lf 1515699) (lf 14765416540) (lf 1515699) (lf 1515699)) (node (lf 9298167940976811344076) (lf 1044957166320730160) (lf 9298167940976811344076) (lf 9298167940976811344076)) (lf 70927023841401)) (node (node (lf 84122774184073) (lf 900818891184865332) (lf 84122774184073) (lf 84122774184073)) (node (lf 4228243487) (lf 84666422083596) (lf 4228243487) (lf 4228243487)) (node (lf 9076870068535266394278) (lf 1044957166320730192) (lf 9076870068535266394278) (lf 9076870068535266394278)) (lf 3326235)) (node (node (lf 122606352326811) (lf 8265105201110486532124) (lf 122606352326811) (lf 122606352326811)) (node (lf 8486466157489704943750) (lf 990869989521588238) (lf 8486466157489704943750) (lf 8486466157489704943750)) (lf 1076488969238724782) (lf 3490145))) (node (node (node (lf 4630683653) (lf 1144021518205829148) (lf 4630683653) (lf 4630683653)) (node (lf 15637881001) (lf 891811142442729492) (lf 15637881001) (lf 15637881001)) (node (lf 1098995421161226388) (lf 10335649818) (lf 1098995421161226388) (lf 1098995421161226388)) (lf 141303956185273)) (node (node (lf 5570256915) (lf 1135024766928781398) (lf 5570256915) (lf 5570256915)) (node (lf 3825639465) (lf 135805256171624) (lf 3825639465) (lf 3825639465)) (node (lf 140202699579551) (lf 7248412732) (lf 140202699579551) (lf 140202699579551)) (lf 8657838145)) (node (node (lf 85232590957988797898440714) (lf 1135030261064368224) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (node (lf 70922862567457) (lf 122052099309580) (lf 70922862567457) (lf 70922862567457)) (node (lf 7047258153) (lf 15972810860) (lf 7047258153) (lf 7047258153)) (lf 3506485)) (node (node (lf 35736342749209) (lf 7379481342685233922078) (lf 35736342749209) (lf 35736342749209)) (node (lf 127556839325892) (lf 7231817312605183361044) (lf 127556839325892) (lf 127556839325892)) (lf 8657936433) (lf 3506547))) (node (node (node (lf 10134610055) (lf 1035935127954047016) (lf 10134610055) (lf 10134610055)) (node (lf 12819226767) (lf 1112511164489383968) (lf 12819226767) (lf 12819226767)) (node (lf 6241869851) (lf 1153009474127659040) (lf 6241869851) (lf 6241869851)) (lf 2072701)) (node (node (lf 99516071190675) (lf 864774701003046936) (lf 99516071190675) (lf 99516071190675)) (node (lf 16711622825) (lf 1071931485487235080) (lf 16711622825) (lf 16711622825)) (node (lf 12987084341976316379168) (lf 1153029265336959044) (lf 12987084341976316379168) (lf 12987084341976316379168)) (lf 1157563659344150720)) (node (node (lf 33537051025421) (lf 6420223628153316507676) (lf 33537051025421) (lf 33537051025421)) (node (lf 565315) (lf 120952453726220) (lf 565315) (lf 565315)) (lf 128108474212521) (lf 3473729)) (node (node (lf 123705863954577) (lf 7379562416274619760686) (lf 123705863954577) (lf 123705863954577)) (node (lf 1794255) (lf 882786895388966932) (lf 1794255) (lf 1794255)) (lf 2007267) (lf 3359103))) (node (node (node (lf 92919001391241) (lf 878307492936286266) (lf 92919001391241) (lf 92919001391241)) (node (lf 1532083) (lf 12013371452) (lf 1532083) (lf 1532083)) (node (lf 68725718556701) (lf 13288128560) (lf 68725718556701) (lf 68725718556701)) (lf 2089087)) (node (node (lf 10671562903) (lf 864777999537930270) (lf 10671562903) (lf 10671562903)) (node (lf 68723570860085) (lf 78070694395916) (lf 68723570860085) (lf 68723570860085)) (node (lf 15369789637) (lf 127556637229126) (lf 15369789637) (lf 15369789637)) (lf 3326221)) (node (node (lf 121506572230805) (lf 9371729701549977747484) (lf 121506572230805) (lf 121506572230805)) (node (lf 8412670170696942895236) (lf 130849266565132) (lf 8412670170696942895236) (lf 8412670170696942895236)) (lf 2056427) (lf 3244369)) (node (node (lf 1306097771362959395) (lf 9150611991234194735176) (lf 1306097771362959395) (lf 1306097771362959395)) (node (lf 7449862223) (lf 120956211920916) (lf 7449862223) (lf 7449862223)) (lf 8389566565) (lf 116561319952468)))) (node (node (node (node (lf 1106053) (lf 878294296783290396) (lf 1106053) (lf 1106053)) (node (lf 26940786663433) (lf 135804584968204) (lf 26940786663433) (lf 26940786663433)) (node (lf 51132995510293) (lf 990876586591354906) (lf 51132995510293) (lf 51132995510293)) (lf 2040055)) (node (node (lf 9961593105864873598986) (lf 1008916280780783688) (lf 9961593105864873598986) (lf 9961593105864873598986)) (node (lf 2023609) (lf 884787) (lf 2023609) (lf 2023609)) (node (lf 9298154428528259072156) (lf 1071984262045827120) (lf 9298154428528259072156) (lf 9298154428528259072156)) (lf 8658083961)) (node (node (lf 101715094446217) (lf 1035930178541109306) (lf 101715094446217) (lf 101715094446217)) (node (lf 12953575599) (lf 999883785980035084) (lf 12953575599) (lf 12953575599)) (node (lf 1908841) (lf 1153049056546455632) (lf 1908841) (lf 1908841)) (lf 3457315)) (node (node (lf 122606352326799) (lf 9298167905236374257692) (lf 122606352326799) (lf 122606352326799)) (node (lf 40136939708425) (lf 108861181181966) (lf 40136939708425) (lf 40136939708425)) (lf 7449976937) (lf 3539301))) (node (node (node (lf 1220741) (lf 963877533244899358) (lf 1220741) (lf 1220741)) (node (lf 1532079) (lf 98416223682580) (lf 1532079) (lf 1532079)) (node (lf 12618104422856248672278) (lf 882793492458635296) (lf 12618104422856248672278) (lf 12618104422856248672278)) (lf 1153058410315186360)) (node (node (lf 14161240211) (lf 1117015865977405536) (lf 14161240211) (lf 14161240211)) (node (lf 4362543129) (lf 74772159496200) (lf 4362543129) (lf 4362543129)) (node (lf 9371954918371161129118) (lf 14898937916) (lf 9371954918371161129118) (lf 9371954918371161129118)) (lf 141304358969569)) (node (node (lf 837756402579759250) (lf 1144052853481914492) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 96718788228421268288176160) (lf 107756703416332) (lf 96718788228421268288176160) (lf 96718788228421268288176160)) (node (lf 8121032777) (lf 1044957166589247582) (lf 8121032777) (lf 8121032777)) (lf 3522871)) (node (node (lf 53328528777241) (lf 7822257249148155150376) (lf 53328528777241) (lf 53328528777241)) (node (lf 127556839325832) (lf 693635713723482132) (lf 127556839325832) (lf 127556839325832)) (lf 7047094321) (lf 3424633))) (node (node (node (lf 13356032135) (lf 900827139535339566) (lf 13356032135) (lf 13356032135)) (node (lf 131404458745999) (lf 1466416) (lf 131404458745999) (lf 131404458745999)) (node (lf 14967087323) (lf 8560280130087163756576) (lf 14967087323) (lf 14967087323)) (lf 68726792364093)) (node (node (lf 99516071190661) (lf 783712106733486108) (lf 99516071190661) (lf 99516071190661)) (node (lf 67624059232283) (lf 107761266884616) (lf 67624059232283) (lf 67624059232283)) (node (lf 141302345474209) (lf 140750642741316) (lf 141302345474209) (lf 141302345474209)) (lf 3547567)) (node (node (lf 33537319477269) (lf 8264898035527627112476) (lf 33537319477269) (lf 33537319477269)) (node (lf 1728707) (lf 140746078945292) (lf 1728707) (lf 1728707)) (lf 1049465172316979368) (lf 3195205)) (node (node (lf 123705863938201) (lf 8412616113201252728878) (lf 123705863938201) (lf 123705863938201)) (node (lf 1925339) (lf 1071938082557100052) (lf 1925339) (lf 1925339)) (lf 2023635) (lf 3473791))) (node (node (node (lf 6198790635083801870468) (lf 1008913531397734458) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 11363716799950966136882) (lf 107764152893508) (lf 11363716799950966136882) (lf 11363716799950966136882)) (node (lf 12839492374438441811996) (lf 655408) (lf 12839492374438441811996) (lf 12839492374438441811996)) (lf 141304358985967)) (node (node (lf 14429642899) (lf 1026907586123563038) (lf 14429642899) (lf 14429642899)) (node (lf 68723839311901) (lf 78072573444108) (lf 68723839311901) (lf 68723839311901)) (node (lf 16443547845) (lf 999907976175927366) (lf 16443547845) (lf 16443547845)) (lf 3260687)) (node (node (lf 120956816408724) (lf 9297996768450533867548) (lf 120956816408724) (lf 120956816408724)) (node (lf 98531217821735768226848834) (lf 693632411162066958) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (lf 8389501029) (lf 3490133)) (node (node (lf 15369412777) (lf 806222407751811080) (lf 15369412777) (lf 15369412777)) (node (lf 16040714439) (lf 8560280123490093989908) (lf 16040714439) (lf 16040714439)) (lf 7852564533) (lf 126456924602470)))) (node (node (node (node (lf 1597575) (lf 878307490923020316) (lf 1597575) (lf 1597575)) (node (lf 10920940896786848227366) (lf 98415820636174) (lf 10920940896786848227366) (lf 10920940896786848227366)) (node (lf 117112149942421) (lf 891797395863027738) (lf 117112149942421) (lf 117112149942421)) (lf 2039929)) (node (node (lf 927837191354318991) (lf 1135017070347386952) (lf 927837191354318991) (lf 927837191354318991)) (node (lf 1564839) (lf 1112511168515915868) (lf 1564839) (lf 1564839)) (node (lf 69825498701911) (lf 1044942872669356092) (lf 69825498701911) (lf 69825498701911)) (lf 8658067577)) (node (node (lf 828750302635278484) (lf 1035937875122503752) (lf 828750302635278484) (lf 828750302635278484)) (node (lf 12819325087) (lf 87964957016076) (lf 12819325087) (lf 12819325087)) (node (lf 8121032807) (lf 122060555403356) (lf 8121032807) (lf 8121032807)) (lf 3457321)) (node (node (lf 122608365592719) (lf 9298185919634883772444) (lf 122608365592719) (lf 122608365592719)) (node (lf 57729796874309) (lf 78072573984782) (lf 57729796874309) (lf 57729796874309)) (lf 7449944145) (lf 3457383))) (node (node (node (lf 1006706695) (lf 1144021518340046878) (lf 1006706695) (lf 1006706695)) (node (lf 26941189316623) (lf 891811142845382682) (lf 26941189316623) (lf 26941189316623)) (node (lf 1108007568553951430) (lf 1071944679626768416) (lf 1108007568553951430) (lf 1108007568553951430)) (lf 8523833403)) (node (node (lf 29139004497941) (lf 1117018065000661092) (lf 29139004497941) (lf 29139004497941)) (node (lf 8120639513) (lf 8191047997842755108872) (lf 8120639513) (lf 8120639513)) (node (lf 53332690051153) (lf 127550597431356) (lf 53332690051153) (lf 53332690051153)) (lf 141304224751809)) (node (node (lf 981886983952621714) (lf 7379409283991684235292) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 141300197695649) (lf 127550328635404) (lf 141300197695649) (lf 141300197695649)) (lf 136904835916005) (lf 3522875)) (node (node (lf 10625756967207516225564) (lf 8265042157312772997160) (lf 10625756967207516225564) (lf 10625756967207516225564)) (node (lf 647179) (lf 8560009907512451268628) (lf 647179) (lf 647179)) (lf 13577380159482652917808) (lf 3539321))) (node (node (node (lf 9740205143286557491204) (lf 878307492533633076) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 4362477615) (lf 16576774192) (lf 4362477615) (lf 4362477615)) (node (lf 16846151899) (lf 127550328635440) (lf 16846151899) (lf 16846151899)) (lf 141304224768221)) (node (node (lf 6641530511650192507012) (lf 1008892088102420508) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 12819325083) (lf 9127460872) (lf 12819325083) (lf 12819325083)) (node (lf 1053968771944571074) (lf 1071964470836559940) (lf 1053968771944571074) (lf 1053968771944571074)) (lf 3227913)) (node (node (lf 51131384602653) (lf 9371702679952213475356) (lf 51131384602653) (lf 51131384602653)) (node (lf 11953868501719538221060) (lf 884748) (lf 11953868501719538221060) (lf 11953868501719538221060)) (lf 1925227) (lf 3162439)) (node (node (lf 106113677861009) (lf 8486457139288823463994) (lf 106113677861009) (lf 106113677861009)) (node (lf 1695823) (lf 882786898073387028) (lf 1695823) (lf 1695823)) (lf 1859763) (lf 107212853870620))) (node (node (node (lf 7379454317793767399558) (lf 1144021520219095098) (lf 7379454317793767399558) (lf 7379454317793767399558)) (node (lf 16443187381) (lf 108863664521286) (lf 16443187381) (lf 16443187381)) (node (lf 139103053766813) (lf 14764703792) (lf 139103053766813) (lf 139103053766813)) (lf 141304358887615)) (node (node (lf 7895918115861830975622) (lf 783718703803252776) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 11658900734477227950108) (lf 81367887151116) (lf 11658900734477227950108) (lf 11658900734477227950108)) (node (lf 131407277777123) (lf 14898937936) (lf 131407277777123) (lf 131407277777123)) (lf 3375385)) (node (node (lf 52229017165851) (lf 8412616103305648078876) (lf 52229017165851) (lf 52229017165851)) (node (lf 98531217821735768159698950) (lf 882783596853985294) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (lf 8523735143) (lf 3490135)) (node (node (lf 125356406538372) (lf 999897532694511624) (lf 125356406538372) (lf 125356406538372)) (node (lf 16040714383) (lf 720660608143589402) (lf 16040714383) (lf 16040714383)) (lf 16712114389) (lf 878287699444989976)))) (node (node (node (node (lf 1409359877) (lf 1008913529384468508) (lf 1409359877) (lf 1409359877)) (node (lf 11342766217) (lf 98415821029390) (lf 11342766217) (lf 11342766217)) (node (lf 134704470204565) (lf 84669643751450) (lf 134704470204565) (lf 134704470204565)) (lf 13872496543863466164280)) (node (node (lf 10738606222) (lf 1135023667417153620) (lf 10738606222) (lf 10738606222)) (node (lf 2023591) (lf 122053039210547) (lf 2023591) (lf 2023591)) (node (lf 69825364418591) (lf 108858899480636) (lf 69825364418591) (lf 69825364418591)) (lf 8658067521)) (node (node (lf 1269787) (lf 1008923973939626070) (lf 1269787) (lf 1269787)) (node (lf 17114325151) (lf 4026925068) (lf 17114325151) (lf 17114325151)) (node (lf 66527500754985) (lf 14899052638) (lf 66527500754985) (lf 66527500754985)) (lf 3309873)) (node (node (lf 8191210140627843072142) (lf 9372062967922403770396) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 128106595147973) (lf 990869990595592206) (lf 128106595147973) (lf 128106595147973)) (lf 8657936489) (lf 3457393))) (node (node (node (lf 9597689991) (lf 900827139132686376) (lf 9597689991) (lf 9597689991)) (node (lf 11142328850567662002190) (lf 1044933530176258074) (lf 11142328850567662002190) (lf 11142328850567662002190)) (node (lf 9076798001593970114710) (lf 10738073632) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 16980598971)) (node (node (lf 83417800140907063963435012) (lf 1135043458626453624) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 12953526441) (lf 74772159791112) (lf 12953526441) (lf 12953526441)) (node (lf 53332689952801) (lf 13153992772) (lf 53332689952801) (lf 53332689952801)) (lf 1157564759124410560)) (node (node (lf 51129505521691) (lf 8412426952121298173980) (lf 51129505521691) (lf 51129505521691)) (node (lf 140750441922720) (lf 1044942872669356044) (lf 140750441922720) (lf 140750441922720)) (lf 136904835915945) (lf 3350935)) (node (node (lf 88521357598865) (lf 8265096200508301541416) (lf 88521357598865) (lf 88521357598865)) (node (lf 1679555) (lf 990873288056373268) (lf 1679555) (lf 1679555)) (lf 811091) (lf 3391869))) (node (node (node (lf 84122371432583) (lf 1035935128759353396) (lf 84122371432583) (lf 84122371432583)) (node (lf 483379) (lf 120958292295740) (lf 483379) (lf 483379)) (node (lf 1810525) (lf 990899676335603760) (lf 1810525) (lf 1810525)) (lf 1153060609606975708)) (node (node (lf 2080579607) (lf 1134992877669023772) (lf 2080579607) (lf 2080579607)) (node (lf 35738222026805) (lf 9127690248) (lf 35738222026805) (lf 35738222026805)) (node (lf 64328745918533) (lf 108858899562566) (lf 64328745918533) (lf 64328745918533)) (lf 3195149)) (node (node (lf 51131384569869) (lf 8412499009715336232988) (lf 51131384569869) (lf 51131384569869)) (node (lf 125908377182341) (lf 1044956066809085964) (lf 125908377182341) (lf 125908377182341)) (lf 16040943843) (lf 3162443)) (node (node (lf 8264866511433774596240) (lf 8265096213702441074752) (lf 8264866511433774596240) (lf 8264866511433774596240)) (node (lf 5436465167) (lf 990873288056635412) (lf 5436465167) (lf 5436465167)) (lf 8389599349) (lf 107214464483380))) (node (node (node (lf 221195) (lf 1008913531800387648) (lf 221195) (lf 221195)) (node (lf 466983) (lf 2023504) (lf 466983) (lf 466983)) (node (lf 139103322218653) (lf 15972810800) (lf 139103322218653) (lf 139103322218653)) (lf 9445881521099734106302)) (node (node (lf 10330428900450345598996) (lf 1134999474738790440) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 4362592287) (lf 1044916484389896204) (lf 4362592287) (lf 4362592287)) (node (lf 131407143526599) (lf 17180917840) (lf 131407143526599) (lf 131407143526599)) (lf 3490073)) (node (node (lf 52228882882575) (lf 8265096193911231774748) (lf 52228882882575) (lf 52228882882575)) (node (lf 8486466157489772093634) (lf 990869989521489934) (lf 8486466157489772093634) (lf 8486466157489772093634)) (lf 140203773485231) (lf 3342685)) (node (node (lf 6912598055) (lf 98416625664012) (lf 6912598055) (lf 6912598055)) (node (lf 14430150867) (lf 84667764441114) (lf 14430150867) (lf 14430150867)) (lf 16980549813) (lf 878307490654584856))))) (node (node (node (node (node (lf 155653) (lf 1116999920173121560) (lf 155653) (lf 155653)) (node (lf 15503515783) (lf 2023436) (lf 15503515783) (lf 15503515783)) (node (lf 1744981) (lf 84669643489306) (lf 1744981) (lf 1744981)) (lf 1040503)) (node (node (lf 1171471) (lf 1144021520621748288) (lf 1171471) (lf 1171471)) (node (lf 1564857) (lf 16577691740) (lf 1564857) (lf 1564857)) (node (lf 8265136760400524181660) (lf 122053039210544) (lf 8265136760400524181660) (lf 8265136760400524181660)) (lf 8658083965)) (node (node (lf 88520954929289) (lf 900822189719748666) (lf 88520954929289) (lf 88520954929289)) (node (lf 8523341871) (lf 882790193923571724) (lf 8523341871) (lf 8523341871)) (node (lf 9076843046387410583718) (lf 122053039210576) (lf 9076843046387410583718) (lf 9076843046387410583718)) (lf 3490077)) (node (node (lf 88521357582479) (lf 9371909845535072895004) (lf 88521357582479) (lf 88521357582479)) (node (lf 1646665) (lf 107761669537806) (lf 1646665) (lf 1646665)) (lf 1144045712696787118) (lf 3514795))) (node (node (node (lf 10000343173) (lf 878294296917508126) (lf 10000343173) (lf 10000343173)) (node (lf 15637749897) (lf 98416223453204) (lf 15637749897) (lf 15637749897)) (node (lf 9003002017000365523092) (lf 140747824168986) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 9445854497302812360888)) (node (node (lf 10134659219) (lf 1144031966183538774) (lf 10134659219) (lf 10134659219)) (node (lf 3825639449) (lf 1112519965414375528) (lf 3825639449) (lf 3825639449)) (node (lf 9371954918371161194702) (lf 130849266335804) (lf 9371954918371161194702) (lf 9371954918371161194702)) (lf 141304359002361)) (node (node (lf 87421711769747) (lf 1144037460319125600) (lf 87421711769747) (lf 87421711769747)) (node (lf 70922862469153) (lf 127550328537100) (lf 70922862469153) (lf 70922862469153)) (node (lf 66527500738633) (lf 17180917868) (lf 66527500738633) (lf 66527500738633)) (lf 3522869)) (node (node (lf 53328528793625) (lf 9150539910550412492830) (lf 53328528793625) (lf 53328528793625)) (node (lf 110514207752328) (lf 7305604288900155785236) (lf 110514207752328) (lf 110514207752328)) (lf 7315529777) (lf 3252619))) (node (node (node (lf 11208351879) (lf 1116999921246863400) (lf 11208351879) (lf 11208351879)) (node (lf 16040583343) (lf 98417028988960) (lf 16040583343) (lf 16040583343)) (node (lf 6376087635) (lf 120957017227296) (lf 6376087635) (lf 6376087635)) (lf 70926889492573)) (node (node (lf 117108257235091) (lf 1008889889079164952) (lf 117108257235091) (lf 117108257235091)) (node (lf 16711622809) (lf 882780298319200264) (lf 16711622809) (lf 16711622809)) (node (lf 141302345490653) (lf 122058944790596) (lf 141302345490653) (lf 141302345490653)) (lf 3162371)) (node (node (lf 51129237069837) (lf 6862945485923151052828) (lf 51129237069837) (lf 51129237069837)) (node (lf 581699) (lf 127550328799244) (lf 581699) (lf 581699)) (lf 136904835670185) (lf 3522881)) (node (node (lf 123708011454623) (lf 7822320302841473335342) (lf 123708011454623) (lf 123708011454623)) (node (lf 1925327) (lf 9932603412) (lf 1925327) (lf 1925327)) (lf 2007251) (lf 3383707))) (node (node (node (lf 110511187435657) (lf 900827140340645946) (lf 110511187435657) (lf 110511187435657)) (node (lf 1466515) (lf 135805658841148) (lf 1466515) (lf 1466515)) (node (lf 12839366271999406669852) (lf 990900775847247920) (lf 12839366271999406669852) (lf 12839366271999406669852)) (lf 115457138711704186634747966)) (node (node (lf 10268893319) (lf 954849992085504030) (lf 10268893319) (lf 10268893319)) (node (lf 68723570860061) (lf 9529573388) (lf 68723570860061) (lf 68723570860061)) (node (lf 134705812644037) (lf 13288439878) (lf 134705812644037) (lf 134705812644037)) (lf 3162383)) (node (node (lf 121506840682645) (lf 8264979100320919928860) (lf 121506840682645) (lf 121506840682645)) (node (lf 8412670172895966150788) (lf 666610813397794830) (lf 8412670172895966150788) (lf 8412670172895966150788)) (lf 7315742821) (lf 3342673)) (node (node (lf 1482921) (lf 9150620998433449492552) (lf 1482921) (lf 1482921)) (node (lf 6375989263) (lf 127553281785876) (lf 6375989263) (lf 6375989263)) (lf 8389566549) (lf 117660831580246)))) (node (node (node (node (lf 1204357) (lf 878297595318222876) (lf 1204357) (lf 1204357)) (node (lf 31339370061833) (lf 12013371404) (lf 31339370061833) (lf 31339370061833)) (node (lf 64327135043605) (lf 107762474844186) (lf 64327135043605) (lf 64327135043605)) (lf 2089207)) (node (node (lf 96217938927759) (lf 1026930679290298440) (lf 96217938927759) (lf 96217938927759)) (node (lf 1564851) (lf 1466476) (lf 1564851) (lf 1564851)) (node (lf 9298167940976408625308) (lf 130849266565168) (lf 9298167940976408625308) (lf 9298167940976408625308)) (lf 70927023808609)) (node (node (lf 101715631349897) (lf 1116994971833925690) (lf 101715631349897) (lf 101715631349897)) (node (lf 12953575583) (lf 1044919782924828684) (lf 12953575583) (lf 12953575583)) (node (lf 7047274597) (lf 130849266565200) (lf 7047274597) (lf 7047274597)) (lf 3375401)) (node (node (lf 122608365609119) (lf 9371954881531346681884) (lf 122608365609119) (lf 122608365609119)) (node (lf 57729796874311) (lf 891790798793261070) (lf 57729796874311) (lf 57729796874311)) (lf 8657952877) (lf 3359079))) (node (node (node (lf 13221666949) (lf 1008913529518686238) (lf 13221666949) (lf 13221666949)) (node (lf 1925307) (lf 135799619026964) (lf 1925307) (lf 1925307)) (node (lf 12618104419007622332438) (lf 87966299324448) (lf 12618104419007622332438) (lf 12618104419007622332438)) (lf 2056315)) (node (node (lf 7748434236364146507923) (lf 1135030264486920288) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 8120705081) (lf 639585917098639368) (lf 8120705081) (lf 8120705081)) (node (lf 9371954918370892693662) (lf 884796) (lf 9371954918370892693662) (lf 9371954918370892693662)) (lf 141304358969537)) (node (node (lf 981871590655615122) (lf 6420178592157042720796) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 96718788228421268019740704) (lf 108856349261836) (lf 96718788228421268019740704) (lf 96718788228421268019740704)) (node (lf 8121032745) (lf 1071984262045859944) (lf 8121032745) (lf 8121032745)) (lf 3359035)) (node (node (lf 53330676293661) (lf 7379562412976084877352) (lf 53330676293661) (lf 53330676293661)) (node (lf 127556839309448) (lf 720657308266528788) (lf 127556839309448) (lf 127556839309448)) (lf 8657707057) (lf 3449251))) (node (node (node (lf 7305658333200028598407) (lf 1026927929101942830) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 1071961176664227982) (lf 2023472) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 14832853203) (lf 990879886200242208) (lf 14832853203) (lf 14832853203)) (lf 114852675792889672658419804)) (node (node (lf 117108257235077) (lf 837755302262030364) (lf 117108257235077) (lf 117108257235077)) (node (lf 11585104751533025091634) (lf 8191237149027105013768) (lf 11585104751533025091634) (lf 11585104751533025091634)) (node (lf 123709958095008) (lf 990899677409542212) (lf 123709958095008) (lf 123709958095008)) (lf 3383707)) (node (node (lf 51129505521685) (lf 8412471988117571960860) (lf 51129505521685) (lf 51129505521685)) (node (lf 1859779) (lf 14764703756) (lf 1859779) (lf 1859779)) (lf 9150634525732254580904) (lf 3227973)) (node (node (lf 106113677893777) (lf 9150485876150976970798) (lf 106113677893777) (lf 106113677893777)) (node (lf 1053962173398220994) (lf 107762072190996) (lf 1053962173398220994) (lf 1053962173398220994)) (lf 2056403) (lf 3506559))) (node (node (node (lf 7379382255801213173892) (lf 1035935129162006586) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 93091568025198314593337364) (lf 13289021510) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 123709890978005) (lf 122052099571760) (lf 123709890978005) (lf 123709890978005)) (lf 141304358985951)) (node (node (lf 10671546503) (lf 1116979578671136798) (lf 10671546503) (lf 10671546503)) (node (lf 68723570810909) (lf 693635708220506124) (lf 68723570810909) (lf 68723570810909)) (node (lf 1099005867797004484) (lf 1071965570348187718) (lf 1099005867797004484) (lf 1099005867797004484)) (lf 3326223)) (node (node (lf 120957017759892) (lf 9371783744745506291740) (lf 120957017759892) (lf 120957017759892)) (node (lf 98530627489893313900199942) (lf 693632413309550606) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (lf 1639378441399517284) (lf 3359063)) (node (node (lf 1876149) (lf 806225706286743560) (lf 1876149) (lf 1876149)) (node (lf 13893165199) (lf 990873289130475540) (lf 13893165199) (lf 13893165199)) (lf 7852433461) (lf 136352529252472)))) (node (node (node (node (lf 1597587) (lf 900827138327379996) (lf 1597587) (lf 1597587)) (node (lf 10920940892388331929608) (lf 98415820800014) (lf 10920940892388331929608) (lf 10920940892388331929608)) (node (lf 134705007206597) (lf 10335420442) (lf 134705007206597) (lf 134705007206597)) (lf 13872528070710259515496)) (node (node (lf 927837191354310790) (lf 1144024269602144328) (lf 927837191354310790) (lf 927837191354310790)) (node (lf 1564823) (lf 120954265895004) (lf 1564823) (lf 1564823)) (node (lf 53332690001951) (lf 1153029265336860732) (lf 53332690001951) (lf 53332690001951)) (lf 70926889590881)) (node (node (lf 828746454143238280) (lf 1117002668415320136) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 17114325179) (lf 87966299193356) (lf 17114325179) (lf 17114325179)) (node (lf 7047274569) (lf 14764834908) (lf 7047274569) (lf 7047274569)) (lf 3359023)) (node (node (lf 8191075032088930599054) (lf 9371972895929856196636) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 44535120437257) (lf 122055320911886) (lf 44535120437257) (lf 44535120437257)) (lf 8657952849) (lf 3309933))) (node (node (node (lf 4764803079) (lf 878300894658461736) (lf 4764803079) (lf 4764803079)) (node (lf 34637904994319) (lf 98416626106394) (lf 34637904994319) (lf 34637904994319)) (node (lf 1108007568553951382) (lf 882793492458733600) (lf 1108007568553951382) (lf 1108007568553951382)) (lf 17114833147)) (node (node (lf 46731190542357) (lf 1135032463510175844) (lf 46731190542357) (lf 46731190542357)) (node (lf 12953526453) (lf 8559982879317617229832) (lf 12953526453) (lf 12953526453)) (node (lf 70925010329693) (lf 891820483728162884) (lf 70925010329693) (lf 70925010329693)) (lf 141304224555201)) (node (node (lf 1286173) (lf 7822131141761518780444) (lf 1286173) (lf 1286173)) (node (lf 106115624272032) (lf 13153894412) (lf 106115624272032) (lf 106115624272032)) (lf 128108608659657) (lf 3178813)) (node (node (lf 10625756967207516209176) (lf 8412616109902717845544) (lf 10625756967207516209176) (lf 10625756967207516209176)) (node (lf 876635) (lf 882786895388868628) (lf 876635) (lf 876635)) (lf 1007733) (lf 3187075))) (node (node (node (lf 9740205152082650513412) (lf 900827139937992756) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 4362477609) (lf 130849266098224) (lf 4362477609) (lf 4362477609)) (node (lf 14967070875) (lf 7248248880) (lf 14967070875) (lf 14967070875)) (lf 141304224719069)) (node (node (lf 7822122132367603810436) (lf 1026906486611935260) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 16845889723) (lf 74774039101448) (lf 16845889723) (lf 16845889723)) (node (lf 1876069) (lf 13288210502) (lf 1876069) (lf 1876069)) (lf 3293449)) (node (node (lf 33537050976269) (lf 7822203199355556839452) (lf 33537050976269) (lf 33537050976269)) (node (lf 11953940559313576148996) (lf 15972810764) (lf 11953940559313576148996) (lf 11953940559313576148996)) (lf 7449976939) (lf 3211591)) (node (node (lf 123705863905425) (lf 9150539925943575281722) (lf 123705863905425) (lf 123705863905425)) (node (lf 5436465223) (lf 891794095449096212) (lf 5436465223) (lf 5436465223)) (lf 1728691) (lf 107212988088350))) (node (node (node (lf 7379454317793767399556) (lf 900827140743299136) (lf 7379454317793767399556) (lf 7379454317793767399556)) (node (lf 16443154581) (lf 655411) (lf 16443154581) (lf 16443154581)) (node (lf 123709890928845) (lf 14898937904) (lf 123709890928845) (lf 123709890928845)) (lf 141304358756543)) (node (node (lf 1253401) (lf 837761899331797032) (lf 1253401) (lf 1253401)) (node (lf 1564735) (lf 882786895388639244) (lf 1564735) (lf 1564735)) (node (lf 131407277777095) (lf 15570108496) (lf 131407277777095) (lf 131407277777095)) (lf 3408153)) (node (node (lf 52229017165839) (lf 8486403079600620503068) (lf 52229017165839) (lf 52229017165839)) (node (lf 127008023060679) (lf 891790796242944014) (lf 127008023060679) (lf 127008023060679)) (lf 7449927727) (lf 3178845)) (node (node (lf 1368103) (lf 98415418376200) (lf 1368103) (lf 1368103)) (node (lf 6510223433) (lf 87971265249306) (lf 6510223433) (lf 6510223433)) (lf 16712114357) (lf 878294296514854936)))) (node (node (node (node (lf 4630585349) (lf 1026927927893983260) (lf 4630585349) (lf 4630585349)) (node (lf 15637749927) (lf 806229005626982420) (lf 15637749927) (lf 15637749927)) (node (lf 1098999269653364932) (lf 1153006175592775706) (lf 1098999269653364932) (lf 1098999269653364932)) (lf 13872528070710259417144)) (node (node (lf 87970662170760) (lf 1144030866671910996) (lf 87970662170760) (lf 87970662170760)) (node (lf 2023575) (lf 122057804054622) (lf 2023575) (lf 2023575)) (node (lf 140202833862871) (lf 1071965570347876412) (lf 140202833862871) (lf 140202833862871)) (lf 8658034785)) (node (node (lf 32437673631771) (lf 1144031962760986710) (lf 32437673631771) (lf 32437673631771)) (node (lf 1581121) (lf 108856349163532) (lf 1581121) (lf 1581121)) (node (lf 57731273269289) (lf 130856782774366) (lf 57731273269289) (lf 57731273269289)) (lf 3391797)) (node (node (lf 8191210140077751713934) (lf 9372080982320913285148) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 110514274869385) (lf 1044913186124136462) (lf 110514274869385) (lf 110514274869385)) (lf 7315726417) (lf 3482023))) (node (node (node (lf 10134560903) (lf 963877533915988008) (lf 10134560903) (lf 10134560903)) (node (lf 91277957943850287122137102) (lf 98416626335770) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 1794139) (lf 1044923081460154400) (lf 1794139) (lf 1794139)) (lf 17114816699)) (node (node (lf 83418980840616371656237074) (lf 1144050657881211000) (lf 83418980840616371656237074) (lf 83418980840616371656237074)) (node (lf 12953526425) (lf 9127198728) (lf 12953526425) (lf 12953526425)) (node (lf 70925010313297) (lf 1044942872669454404) (lf 70925010313297) (lf 70925010313297)) (lf 9482770506747171569856)) (node (node (lf 15944730714125) (lf 9150296715071022415900) (lf 15944730714125) (lf 15944730714125)) (node (lf 1153027620231119008) (lf 108857020432396) (lf 1153027620231119008) (lf 1153027620231119008)) (lf 128108608430249) (lf 3375425)) (node (node (lf 106113677910169) (lf 8486529186987256873000) (lf 106113677910169) (lf 106113677910169)) (node (lf 1794253) (lf 1044916484390125588) (lf 1794253) (lf 1794253)) (lf 111830139851395718072385586) (lf 3416479))) (node (node (node (lf 92919001325703) (lf 1116999922052169780) (lf 92919001325703) (lf 92919001325703)) (node (lf 417827) (lf 135804450734140) (lf 417827) (lf 417827)) (node (lf 68725987057749) (lf 999906875724562480) (lf 68725987057749) (lf 68725987057749)) (lf 140754468946140)) (node (node (lf 5838675991) (lf 1144000076923781148) (lf 5838675991) (lf 5838675991)) (node (lf 35738222026781) (lf 990866692060708872) (lf 35738222026781) (lf 35738222026781)) (node (lf 13134604257418583777378) (lf 1071965570347958342) (lf 13134604257418583777378) (lf 13134604257418583777378)) (lf 3244301)) (node (node (lf 85837127663781805736280084) (lf 8486285986010308657180) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 8412670172896167502018) (lf 120953527566348) (lf 8412670172896167502018) (lf 8412670172896167502018)) (lf 16846282987) (lf 3342667)) (node (node (lf 8265006124671624773784) (lf 8412679177889687191624) (lf 8265006124671624773784) (lf 8265006124671624773784)) (node (lf 6375989319) (lf 1044916484390387732) (lf 6375989319) (lf 6375989319)) (lf 8121131109) (lf 107214867136570))) (node (node (node (lf 1206980094170578948) (lf 1026927930309902400) (lf 1206980094170578948) (lf 1206980094170578948)) (node (lf 516135) (lf 127555362160720) (lf 516135) (lf 516135)) (node (lf 139103053717709) (lf 17180917808) (lf 139103053717709) (lf 139103053717709)) (lf 9445881521099733975230)) (node (node (lf 10330428896601853558792) (lf 837765197866680366) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 8523358271) (lf 81371108376588) (lf 8523358271) (lf 8523358271)) (node (lf 131407143526567) (lf 120953527566416) (lf 131407143526567) (lf 131407143526567)) (lf 3522841)) (node (node (lf 88521357615255) (lf 8412670146501176623132) (lf 88521357615255) (lf 88521357615255)) (node (lf 7896134315035445444742) (lf 1044913185855242254) (lf 7896134315035445444742) (lf 7896134315035445444742)) (lf 140203773452463) (lf 3318163)) (node (node (lf 11745435815) (lf 135800021008396) (lf 11745435815) (lf 11745435815)) (node (lf 14698586323) (lf 10335158298) (lf 14698586323) (lf 14698586323)) (lf 16443547861) (lf 900827138058944536))))) (node (node (node (node (node (lf 155655) (lf 1135014318682636312) (lf 155655) (lf 155655)) (node (lf 1035923583082487942) (lf 135804450734092) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 51132995625029) (lf 882790193923850266) (lf 51132995625029) (lf 51132995625029)) (lf 974951)) (node (node (lf 9961593097067773902854) (lf 954873085252239432) (lf 9961593097067773902854) (lf 9961593097067773902854)) (node (lf 1515687) (lf 16577708126) (lf 1515687) (lf 1515687)) (node (lf 9298167940976811344028) (lf 1071978764487606320) (lf 9298167940976811344028) (lf 9298167940976811344028)) (lf 70927023841377)) (node (node (lf 88520954912905) (lf 954865385248292922) (lf 88520954912905) (lf 88520954912905)) (node (lf 8523341855) (lf 84667764260876) (lf 8523341855) (lf 8523341855)) (node (lf 9076870068535266164902) (lf 127550597431376) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 3211553)) (node (node (lf 122606352326807) (lf 8412724189696705167388) (lf 122606352326807) (lf 122606352326807)) (node (lf 44535120453701) (lf 8560172033800502018062) (lf 44535120453701) (lf 44535120453701)) (lf 1144045712428351662) (lf 3391845))) (node (node (node (lf 1122437) (lf 878307491057238046) (lf 1122437) (lf 1122437)) (node (lf 128105521160329) (lf 12013699092) (lf 128105521160329) (lf 128105521160329)) (node (lf 1098999269653250196) (lf 8191345245313766752282) (lf 1098999269653250196) (lf 1098999269653250196)) (lf 1153058410315284664)) (node (node (lf 10403094675) (lf 1026943873429831776) (lf 10403094675) (lf 10403094675)) (node (lf 8120639541) (lf 130853897093228) (lf 8120639541) (lf 8120639541)) (node (lf 8265145767599913156766) (lf 140746078945340) (lf 8265145767599913156766) (lf 8265145767599913156766)) (lf 141304359002337)) (node (node (lf 102815008792731) (lf 1135032460087623780) (lf 102815008792731) (lf 102815008792731)) (node (lf 96718788228421268288241712) (lf 7248150540) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (node (lf 66527500738601) (lf 1044956067077619804) (lf 66527500738601) (lf 66527500738601)) (lf 3359031)) (node (node (lf 53330676293663) (lf 7379481348182792060968) (lf 53330676293663) (lf 53330676293663)) (node (lf 1044945627757707400) (lf 693635711844433940) (lf 1044945627757707400) (lf 1044945627757707400)) (lf 8657903697) (lf 3375481))) (node (node (node (lf 13355835527) (lf 1135014319756378152) (lf 13355835527) (lf 13355835527)) (node (lf 16040452239) (lf 12013142064) (lf 16040452239) (lf 16040452239)) (node (lf 8255168603) (lf 122056528871456) (lf 8255168603) (lf 8255168603)) (lf 70926889492541)) (node (node (lf 99516339658901) (lf 711654512695427100) (lf 99516339658901) (lf 99516339658901)) (node (lf 9150449853405299277976) (lf 7305793433487435923464) (lf 9150449853405299277976) (lf 9150449853405299277976)) (node (lf 123710025212065) (lf 127556503011396) (lf 123710025212065) (lf 123710025212065)) (lf 3252619)) (node (node (lf 51131384569883) (lf 7379454319987958022172) (lf 51131384569883) (lf 51131384569883)) (node (lf 1614019) (lf 7248412684) (lf 1614019) (lf 1614019)) (lf 1117020816129425608) (lf 3547567)) (node (node (lf 88521223381137) (lf 7896107279136445759534) (lf 88521223381137) (lf 88521223381137)) (node (lf 1794243) (lf 990873288056471572) (lf 1794243) (lf 1794243)) (lf 2007219) (lf 3408255))) (node (node (node (lf 110512261177481) (lf 954870335869190202) (lf 110512261177481) (lf 110512261177481)) (node (lf 1482805) (lf 13154803780) (lf 1482805) (lf 1482805)) (node (lf 12839492374438441861148) (lf 1044943972181000240) (lf 12839492374438441861148) (lf 12839492374438441861148)) (lf 115457138711704186634616894)) (node (node (lf 14429659287) (lf 963857191340261406) (lf 14429659287) (lf 14429659287)) (node (lf 35738221977629) (lf 990869989521211404) (lf 35738221977629) (lf 35738221977629)) (node (lf 16443580645) (lf 130855172161606) (lf 16443580645) (lf 16443580645)) (lf 3211535)) (node (node (lf 87971467575444) (lf 8412553052910864777244) (lf 87971467575444) (lf 87971467575444)) (node (lf 1630279) (lf 8117234003248553295886) (lf 1630279) (lf 1630279)) (lf 8389501035) (lf 3375445)) (node (node (lf 1384581) (lf 9150621013826612281444) (lf 1384581) (lf 1384581)) (node (lf 7449731087) (lf 9932996628) (lf 7449731087) (lf 7449731087)) (lf 8389566517) (lf 123158389719136)))) (node (node (node (node (lf 1597573) (lf 878300893853155356) (lf 1597573) (lf 1597573)) (node (lf 57727649128457) (lf 98415820537870) (lf 57727649128457) (lf 57727649128457)) (node (lf 12544308438262509879316) (lf 8560172040397571784730) (lf 12544308438262509879316) (lf 12544308438262509879316)) (lf 2023655)) (node (node (lf 927828394321764486) (lf 1035937878545055816) (lf 927828394321764486) (lf 927828394321764486)) (node (lf 1466535) (lf 2023532) (lf 1466535) (lf 1466535)) (node (lf 1826911) (lf 13153894460) (lf 1826911) (lf 1826911)) (lf 8658083937)) (node (node (lf 6789122479188201341064) (lf 1135009370343440442) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 17114341567) (lf 84669643309068) (lf 17114341567) (lf 17114341567)) (node (lf 66527500755045) (lf 140746079174736) (lf 66527500755045) (lf 66527500755045)) (lf 3408169)) (node (node (lf 122606218076303) (lf 8486529180390187106332) (lf 122606218076303) (lf 122606218076303)) (node (lf 44535120453641) (lf 9530114062) (lf 44535120453641) (lf 44535120453641)) (lf 7449976913) (lf 3408231))) (node (node (node (lf 1613957) (lf 1116999920575774750) (lf 1613957) (lf 1613957)) (node (lf 15704998062) (lf 98416625942554) (lf 15704998062) (lf 15704998062)) (node (lf 122609976631495) (lf 10737811488) (lf 122609976631495) (lf 122609976631495)) (lf 8523849851)) (node (node (lf 1220629) (lf 1144037463741677664) (lf 1220629) (lf 1220629)) (node (lf 3825541145) (lf 639585921125171208) (lf 3825541145) (lf 3825541145)) (node (lf 9371950412022486253726) (lf 17180917820) (lf 9371950412022486253726) (lf 9371950412022486253726)) (lf 141304358772929)) (node (node (lf 981886983952629915) (lf 6641539521041959993372) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 96718788228420168508112928) (lf 491532) (lf 96718788228420168508112928) (lf 96718788228420168508112928)) (lf 7047028777) (lf 3391803)) (node (node (lf 53330676293657) (lf 7822320299542938452008) (lf 53330676293657) (lf 53330676293657)) (node (lf 647235) (lf 87970862596116) (lf 647235) (lf 647235)) (lf 13577380159482921549904) (lf 3473785))) (node (node (node (lf 1122313) (lf 1135014320159031342) (lf 1122313) (lf 1122313)) (node (lf 35737416622121) (lf 7248175152) (lf 35737416622121) (lf 35737416622121)) (node (lf 16846135515) (lf 107756703416368) (lf 16846135515) (lf 16846135515)) (lf 114852675792889672658419772)) (node (node (lf 117110136316053) (lf 900805697045331996) (lf 117110136316053) (lf 117110136316053)) (node (lf 94905178124558541550665754) (lf 891787498379329544) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 6913040483) (lf 8560289157077627813956) (lf 6913040483) (lf 6913040483)) (lf 3178761)) (node (node (lf 33537319477261) (lf 8486258964412544385052) (lf 33537319477261) (lf 33537319477261)) (node (lf 1613893) (lf 14898937868) (lf 1613893) (lf 1613893)) (lf 1117020816129196200) (lf 3260741)) (node (node (lf 123705863938193) (lf 9371846805035894243374) (lf 123705863938193) (lf 123705863938193)) (node (lf 14832738501) (lf 8117450179329202356244) (lf 14832738501) (lf 14832738501)) (lf 2056371) (lf 3539327))) (node (node (node (lf 7379454313395251101828) (lf 1116999922454822970) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 11363716797751741530132) (lf 16577511494) (lf 11363716797751741530132) (lf 11363716797751741530132)) (node (lf 139103053766869) (lf 127550328799280) (lf 139103053766869) (lf 139103053766869)) (lf 141304358985919)) (node (node (lf 14429708439) (lf 1134993977180651550) (lf 14429708439) (lf 14429708439)) (node (lf 11658630518499585720348) (lf 720657306387382284) (lf 11658630518499585720348) (lf 11658630518499585720348)) (node (lf 1892455) (lf 1153030364848816198) (lf 1892455) (lf 1892455)) (lf 3227925)) (node (node (lf 1302559) (lf 7822320292945868685340) (lf 1302559) (lf 1302559)) (node (lf 98531217785703672605851654) (lf 720654008926339086) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (lf 1957999) (lf 3408215)) (node (node (lf 1876101) (lf 806229004821676040) (lf 1876101) (lf 1876101)) (node (lf 16040845519) (lf 1044916484659019796) (lf 16040845519) (lf 16040845519)) (lf 16980582645) (lf 138551552508028)))) (node (node (node (node (lf 106662426886276) (lf 954870333855924252) (lf 106662426886276) (lf 106662426886276)) (node (lf 89464347826477860678582280) (lf 12013649934) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (node (lf 121510330671253) (lf 990876586591518746) (lf 121510330671253) (lf 121510330671253)) (lf 113643749955258445950943288)) (node (node (lf 88520417992841) (lf 1008922877850550356) (lf 88520417992841) (lf 88520417992841)) (node (lf 2023615) (lf 135804450865244) (lf 2023615) (lf 2023615)) (node (lf 69825498701855) (lf 108857020432444) (lf 69825498701855) (lf 69825498701855)) (lf 70926889590849)) (node (node (lf 828750302635278472) (lf 1008922874427998292) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 12819226783) (lf 990879885126008844) (lf 12819226783) (lf 12819226783)) (node (lf 7047274537) (lf 140752253354076) (lf 7047274537) (lf 7047274537)) (lf 3457327)) (node (node (lf 8191210140627843104918) (lf 9150620974244193681436) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 57729259970569) (lf 127552879132686) (lf 57729259970569) (lf 57729259970569)) (lf 8657952817) (lf 3285391))) (node (node (node (lf 4764852231) (lf 878304193193394216) (lf 4764852231) (lf 4764852231)) (node (lf 61026184060943) (lf 12013748250) (lf 61026184060943) (lf 61026184060943)) (node (lf 1108003719927611542) (lf 990879885126238240) (lf 1108003719927611542) (lf 1108003719927611542)) (lf 16980599019)) (node (node (lf 46732801155093) (lf 1117019164512288870) (lf 46732801155093) (lf 46732801155093)) (node (lf 12416622745) (lf 720650712538939400) (lf 12416622745) (lf 12416622745)) (node (lf 53332690051105) (lf 108864805060676) (lf 53332690051105) (lf 53332690051105)) (lf 141303956119745)) (node (node (lf 18143888236557) (lf 7895918118056491204636) (lf 18143888236557) (lf 18143888236557)) (node (lf 140750441922744) (lf 990899676335603724) (lf 140750441922744) (lf 140750441922744)) (lf 128108608659625) (lf 3277117)) (node (node (lf 88521357631633) (lf 8486403086197690269736) (lf 88521357631633) (lf 88521357631633)) (node (lf 12175328519692063621130) (lf 81369229557780) (lf 12175328519692063621130) (lf 12175328519692063621130)) (lf 958547) (lf 3219847))) (node (node (node (lf 9740205152083657170950) (lf 954870335466537012) (lf 9740205152083657170950) (lf 9740205152083657170950)) (node (lf 1369129474381430824) (lf 135805658841136) (lf 1369129474381430824) (lf 1369129474381430824)) (node (lf 14698569883) (lf 891820483057057840) (lf 14698569883) (lf 14698569883)) (lf 1153060609606975708)) (node (node (lf 7822230218758660702340) (lf 1035913685866692636) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 16845856923) (lf 1152996279988125704) (lf 16845856923) (lf 16845856923)) (node (lf 59930162520133) (lf 999907975236288582) (lf 59930162520133) (lf 59930162520133)) (lf 3326217)) (node (node (lf 51129237020685) (lf 7895990175650529263644) (lf 51129237020685) (lf 51129237020685)) (node (lf 11953940565910645915652) (lf 17180917772) (lf 11953940565910645915652) (lf 11953940565910645915652)) (lf 7315742819) (lf 3227975)) (node (node (lf 123708011454617) (lf 8412616123096857378880) (lf 123708011454617) (lf 123708011454617)) (node (lf 6376005711) (lf 108861583835156) (lf 6376005711) (lf 6376005711)) (lf 9224480056518695862450) (lf 107213659177000))) (node (node (node (lf 106507) (lf 954870336271843392) (lf 106507) (lf 106507)) (node (lf 1098979476296319124) (lf 1466448) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 139103322218709) (lf 15570108464) (lf 139103322218709) (lf 139103322218709)) (lf 140204578824415)) (node (node (lf 18143619751945) (lf 864783497096069160) (lf 18143619751945) (lf 18143619751945)) (node (lf 4362592315) (lf 81369229328396) (lf 4362592315) (lf 4362592315)) (node (lf 131407277777063) (lf 884816) (lf 131407277777063) (lf 131407277777063)) (lf 3424537)) (node (node (lf 52228882915343) (lf 9150485866255372320796) (lf 52228882915343) (lf 52228882915343)) (node (lf 127007083520135) (lf 78070694674446) (lf 127007083520135) (lf 127007083520135)) (lf 8523735087) (lf 3195229)) (node (node (lf 3154452519) (lf 98415820259340) (lf 3154452519) (lf 3154452519)) (node (lf 1513262256791076936) (lf 8117288053041151606810) (lf 1513262256791076936) (lf 1513262256791076936)) (lf 16980549861) (lf 878300893584719896)))) (node (node (node (node (lf 1409392645) (lf 1116999920441557020) (lf 1409392645) (lf 1409392645)) (node (lf 128104447402121) (lf 98416223289364) (lf 128104447402121) (lf 128104447402121)) (node (lf 990909030104334484) (lf 120956614574106) (lf 990909030104334484) (lf 990909030104334484)) (lf 141303956283625)) (node (node (lf 10738606216) (lf 1008923977362178134) (lf 10738606216) (lf 10738606216)) (node (lf 9076653869361316282518) (lf 1112519964743286878) (lf 9076653869361316282518) (lf 9076653869361316282518)) (node (lf 123710025162911) (lf 655420) (lf 123710025162911) (lf 123710025162911)) (lf 8658034753)) (node (node (lf 85232590831888008332066826) (lf 1026943870007279712) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 35738221944865) (lf 393228) (lf 35738221944865) (lf 35738221944865)) (node (lf 8121032805) (lf 140752387571806) (lf 8121032805) (lf 8121032805)) (lf 3424565)) (node (node (lf 1318945) (lf 7379454321087469649950) (lf 1318945) (lf 1318945)) (node (lf 128106595147913) (lf 1071934784022609934) (lf 128106595147913) (lf 128106595147913)) (lf 7315726385) (lf 3359091))) (node (node (node (lf 11208302727) (lf 1008913530189774888) (lf 11208302727) (lf 11208302727)) (node (lf 11745419407) (lf 98417028759584) (lf 11745419407) (lf 11745419407)) (node (lf 6376104027) (lf 87968178634784) (lf 6376104027) (lf 6376104027)) (lf 16846119099)) (node (node (lf 83418980840616371454885892) (lf 1144052856904466556) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 16711688377) (lf 990866690986606600) (lf 16711688377) (lf 16711688377)) (node (lf 53332555735073) (lf 107759387934788) (lf 53332555735073) (lf 53332555735073)) (lf 1157564759124213952)) (node (node (lf 33537051025429) (lf 9297870667660967264284) (lf 33537051025429) (lf 33537051025429)) (node (lf 140750441873568) (lf 13288128524) (lf 140750441873568) (lf 140750441873568)) (lf 136904835899593) (lf 3408193)) (node (node (lf 123705863954585) (lf 9150611973642008690728) (lf 123705863954585) (lf 123705863954585)) (node (lf 1925325) (lf 81371108605972) (lf 1925325) (lf 1925325)) (lf 2023669) (lf 3441021))) (node (node (node (lf 110511187370119) (lf 1135014320561684532) (lf 110511187370119) (lf 110511187370119)) (node (lf 417811) (lf 122057803939900) (lf 417811) (lf 417811)) (node (lf 53332555767837) (lf 1044942872669356080) (lf 53332555767837) (lf 53332555767837)) (lf 139105000128732)) (node (node (lf 5838725143) (lf 756691608480841758) (lf 5838725143) (lf 5838725143)) (node (lf 68723839311931) (lf 78068546912268) (lf 68723839311931) (lf 68723839311931)) (node (lf 128108474425541) (lf 1153030364848586822) (lf 128108474425541) (lf 128108474425541)) (lf 3260685)) (node (node (lf 88521223397525) (lf 9150368772665060474908) (lf 88521223397525) (lf 88521223397525)) (node (lf 7822338331541218279556) (lf 1044957166320730124) (lf 7822338331541218279556) (lf 7822338331541218279556)) (lf 1958123) (lf 3178833)) (node (node (lf 8265006124671624773776) (lf 9150548940839411433544) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 7449731143) (lf 81371108868116) (lf 7449731143) (lf 7449731143)) (lf 8121131093) (lf 107215269789760))) (node (node (node (lf 147335430619140) (lf 1035935129564659776) (lf 147335430619140) (lf 147335430619140)) (node (lf 319511) (lf 12013371472) (lf 319511) (lf 319511)) (node (lf 139103053717661) (lf 120953527566384) (lf 139103053717661) (lf 139103053717661)) (lf 9408965512754617893054)) (node (node (lf 10330428900450345598984) (lf 864786795630952494) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 4228341791) (lf 720660604922314764) (lf 4228341791) (lf 4228341791)) (node (lf 131407143297191) (lf 1071977664975962192) (lf 131407143297191) (lf 131407143297191)) (lf 3162395)) (node (node (lf 88521357615247) (lf 9150539909450900865052) (lf 88521357615247) (lf 88521357615247)) (node (lf 8486430125394151096454) (lf 78072573722638) (lf 8486430125394151096454) (lf 8486430125394151096454)) (lf 1144045712696983758) (lf 3375457)) (node (node (lf 15503532199) (lf 16576380940) (lf 15503532199) (lf 15503532199)) (node (lf 14698602707) (lf 990876586591256602) (lf 14698602707) (lf 14698602707)) (lf 16443547829) (lf 954870333587488792))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 878288799225069596) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 1384489) (lf 122057803939852) (lf 1384489) (lf 1384489)) (node (lf 64327672045637) (lf 10335256602) (lf 64327672045637) (lf 64327672045637)) (lf 974935)) (node (node (lf 9961593105863866925062) (lf 963880284506996808) (lf 9961593105863866925062) (lf 9961593105863866925062)) (node (lf 1515671) (lf 15570722920) (lf 1515671) (lf 1515671)) (node (lf 9298167940976811278492) (lf 127550597431344) (lf 9298167940976811278492) (lf 9298167940976811278492)) (lf 70927023841345)) (node (node (lf 101715631349909) (lf 1008908580776837178) (lf 101715631349909) (lf 101715631349909)) (node (lf 12953575611) (lf 990876586591076364) (lf 12953575611) (lf 12953575611)) (node (lf 9076870067985174806694) (lf 1071984262045827152) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3277089)) (node (node (lf 105014166282383) (lf 9150593952646429409308) (lf 105014166282383) (lf 105014166282383)) (node (lf 57729259987013) (lf 891790796914212878) (lf 57729259987013) (lf 57729259987013)) (lf 9372022478413690945710) (lf 3457381))) (node (node (node (lf 13221568645) (lf 900827138461597726) (lf 13221568645) (lf 13221568645)) (node (lf 1044936279962468488) (lf 1044933529773604884) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 1761367) (lf 1044919783193903130) (lf 1761367) (lf 1761367)) (lf 1121531563521933496)) (node (node (lf 10403111059) (lf 1035951072684589152) (lf 10403111059) (lf 10403111059)) (node (lf 4362543145) (lf 74770012012552) (lf 4362543145) (lf 4362543145)) (node (lf 9371954918371161194654) (lf 14764703804) (lf 9371954918371161194654) (lf 9371954918371161194654)) (lf 141304359002305)) (node (node (lf 102815008776339) (lf 1135043455203901560) (lf 102815008776339) (lf 102815008776339)) (node (lf 96718788228421268288241696) (lf 130849266073612) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 57731139051561) (lf 1071977664976093276) (lf 57731139051561) (lf 57731139051561)) (lf 3473719)) (node (node (lf 35736342732825) (lf 7084360464600666636328) (lf 35736342732825) (lf 35736342732825)) (node (lf 1044945627757707400) (lf 8117261028144852451348) (lf 1044945627757707400) (lf 1044945627757707400)) (lf 8657903665) (lf 3408249))) (node (node (node (lf 13355901063) (lf 878300895061114926) (lf 13355901063) (lf 13355901063)) (node (lf 131403384938639) (lf 417840) (lf 131403384938639) (lf 131403384938639)) (node (lf 6376087579) (lf 10738303008) (lf 6376087579) (lf 6376087579)) (lf 70926889361469)) (node (node (lf 117108525703317) (lf 756690508969213980) (lf 117108525703317) (lf 117108525703317)) (node (lf 1531963) (lf 882780299124572168) (lf 1531963) (lf 1531963)) (node (lf 141302345490593) (lf 13154222148) (lf 141302345490593) (lf 141302345490593)) (lf 3514795)) (node (node (lf 18143888187405) (lf 7822176177757792567324) (lf 18143888187405) (lf 18143888187405)) (node (lf 1630403) (lf 130849266335756) (lf 1630403) (lf 1630403)) (lf 1117020816129425576) (lf 3178821)) (node (node (lf 106113677893785) (lf 8265042160611307880494) (lf 106113677893785) (lf 106113677893785)) (node (lf 1925315) (lf 81371108704276) (lf 1925315) (lf 1925315)) (lf 2056439) (lf 3441023))) (node (node (node (lf 110512261243017) (lf 963877535123947578) (lf 110512261243017) (lf 110512261243017)) (node (lf 11363464596172608782356) (lf 16577495108) (lf 11363464596172608782356) (lf 11363464596172608782356)) (node (lf 12839492372788973043740) (lf 108858899480624) (lf 12839492372788973043740) (lf 12839492372788973043740)) (lf 115457138711701987074490430)) (node (node (lf 10671546515) (lf 1008893187614048286) (lf 10671546515) (lf 10671546515)) (node (lf 68723839311925) (lf 1044913185854963724) (lf 68723839311925) (lf 68723839311925)) (node (lf 15638241477) (lf 140750776959046) (lf 15638241477) (lf 15638241477)) (lf 3244303)) (node (node (lf 120957017759898) (lf 9150422815860589019164) (lf 120957017759898) (lf 120957017759898)) (node (lf 56630687899719) (lf 666610817424326670) (lf 56630687899719) (lf 56630687899719)) (lf 68726792478821) (lf 3391829)) (node (node (lf 1876137) (lf 98415417589768) (lf 1876137) (lf 1876137)) (node (lf 14966972615) (lf 140747421515796) (lf 14966972615) (lf 14966972615)) (lf 7852564565) (lf 125357412974692)))) (node (node (node (node (lf 1204359) (lf 878304192388087836) (lf 1204359) (lf 1204359)) (node (lf 57728185999369) (lf 135799215882254) (lf 57728185999369) (lf 57728185999369)) (node (lf 121510330785989) (lf 891797393983979546) (lf 121510330785989) (lf 121510330785989)) (lf 2023639)) (node (node (lf 927837190414786694) (lf 1117002671837872200) (lf 927837190414786694) (lf 927837190414786694)) (node (lf 1466519) (lf 15973376110) (lf 1466519) (lf 1466519)) (node (lf 53332690034775) (lf 990899676335603772) (lf 53332690034775) (lf 53332690034775)) (lf 8658083905)) (node (node (lf 720660063086346376) (lf 1144016569598197818) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 12819325103) (lf 87964151709708) (lf 12819325103) (lf 12819325103)) (node (lf 57731273498665) (lf 1153052355081388112) (lf 57731273498665) (lf 57731273498665)) (lf 3424553)) (node (node (lf 122606218043535) (lf 9150611967044938924060) (lf 122606218043535) (lf 122606218043535)) (node (lf 57729259986953) (lf 1044913185855504398) (lf 57729259986953) (lf 57729259986953)) (lf 7449976881) (lf 3424615))) (node (node (node (lf 1105927) (lf 1135014319085289502) (lf 1105927) (lf 1105927)) (node (lf 1433647) (lf 135800021286938) (lf 1433647) (lf 1433647)) (node (lf 122609976533143) (lf 990879885126139936) (lf 122609976533143) (lf 122609976533143)) (lf 8389615675)) (node (node (lf 46730922074131) (lf 1035953271707844708) (lf 46730922074131) (lf 46730922074131)) (node (lf 8120639529) (lf 693629114774667272) (lf 8120639529) (lf 8120639529)) (node (lf 1843297) (lf 120953527566396) (lf 1843297) (lf 1843297)) (lf 141304224751841)) (node (node (lf 981886983818403986) (lf 6862900449926877265948) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 141300197744801) (lf 120952453562380) (lf 141300197744801) (lf 141300197744801)) (lf 66527500509225) (lf 3440955)) (node (node (lf 10625612834976808796184) (lf 7896107275837910876200) (lf 10625612834976808796184) (lf 10625612834976808796184)) (node (lf 876623) (lf 8117288049742616723476) (lf 876623) (lf 876623)) (lf 13577380159482921549872) (lf 3506553))) (node (node (node (lf 40134926082057) (lf 878304193998700596) (lf 40134926082057) (lf 40134926082057)) (node (lf 3288719401) (lf 7986839600) (lf 3288719401) (lf 3288719401)) (node (lf 14832853147) (lf 491568) (lf 14832853147) (lf 14832853147)) (lf 114852675792889672658288700)) (node (node (lf 117110136348821) (lf 954848892573876252) (lf 117110136348821) (lf 117110136348821)) (node (lf 11585104751532957909018) (lf 108860778528776) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 15504023779) (lf 1044942872938086468) (lf 15504023779) (lf 15504023779)) (lf 3211529)) (node (node (lf 51129505521677) (lf 9150341751067296202780) (lf 51129505521677) (lf 51129505521677)) (node (lf 55531042054213) (lf 15570108428) (lf 55531042054213) (lf 55531042054213)) (lf 1117020815994978472) (lf 3342661)) (node (node (lf 123708011454621) (lf 8412670162993851039802) (lf 123708011454621) (lf 123708011454621)) (node (lf 14765629636) (lf 8560172037099036901396) (lf 14765629636) (lf 14765629636)) (lf 1859795) (lf 107212585435160))) (node (node (node (lf 7379454317793297612932) (lf 1135014320964337722) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 12416622741) (lf 999907980940656710) (lf 12416622741) (lf 12416622741)) (node (lf 121510733455517) (lf 130849266335792) (lf 121510733455517) (lf 121510733455517)) (lf 141304358887647)) (node (node (lf 14429642887) (lf 1144001176435408926) (lf 14429642887) (lf 14429642887)) (node (lf 11658900736126696767516) (lf 81367081844748) (lf 11658900736126696767516) (lf 11658900736126696767516)) (node (lf 108203214782563847118798886) (lf 14764703824) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (lf 3277077)) (node (node (lf 18144022454287) (lf 8265042150715703230492) (lf 18144022454287) (lf 18144022454287)) (node (lf 98531217821732469624815622) (lf 720654011073822734) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (lf 7449960551) (lf 3473751)) (node (node (lf 15369412741) (lf 12013600776) (lf 15369412741) (lf 15369412741)) (node (lf 14966972559) (lf 720660606801412122) (lf 14966972559) (lf 14966972559)) (lf 16712114405) (lf 139651064135806)))) (node (node (node (node (lf 872488965) (lf 963877533110681628) (lf 872488965) (lf 872488965)) (node (lf 10920940896786848227336) (lf 1044933529370951694) (lf 10920940896786848227336) (lf 10920940896786848227336)) (node (lf 134705007206549) (lf 1044919782925271066) (lf 134705007206549) (lf 134705007206549)) (lf 13872528070710259515448)) (node (node (lf 9731948680) (lf 1117009268907638868) (lf 9731948680) (lf 9731948680)) (node (lf 1368215) (lf 1044957171353976926) (lf 1368215) (lf 1368215)) (node (lf 52232909938719) (lf 13288128572) (lf 52232909938719) (lf 52232909938719)) (lf 8658067553)) (node (node (lf 828750302635262088) (lf 1135023663994601556) (lf 828750302635262088) (lf 828750302635262088)) (node (lf 17114325167) (lf 1044923081459761164) (lf 17114325167) (lf 17114325167)) (node (lf 66527500755017) (lf 127558247841886) (lf 66527500755017) (lf 66527500755017)) (lf 3178801)) (node (node (lf 8191210140627843104910) (lf 9298275991627431346204) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 57729796874249) (lf 9530343438) (lf 57729796874249) (lf 57729796874249)) (lf 7449747505) (lf 3441009))) (node (node (node (lf 4765048839) (lf 878307491728326696) (lf 4765048839) (lf 4765048839)) (node (lf 11142328850567662002214) (lf 1112510064575086618) (lf 11142328850567662002214) (lf 11142328850567662002214)) (node (lf 1108007568553853078) (lf 87968178470944) (lf 1108007568553853078) (lf 1108007568553853078)) (lf 16980599003)) (node (node (lf 46732801187861) (lf 1135033563021803622) (lf 46732801187861) (lf 46732801187861)) (node (lf 16711622837) (lf 882780298319101960) (lf 16711622837) (lf 16711622837)) (node (lf 70925010329681) (lf 891820485607211076) (lf 70925010329681) (lf 70925010329681)) (lf 1157564759124410592)) (node (node (lf 33537319477275) (lf 8264852999531353325596) (lf 33537319477275) (lf 33537319477275)) (node (lf 1153027620231119008) (lf 999906875724562444) (lf 1153027620231119008) (lf 1153027620231119008)) (lf 136904835915977) (lf 3309885)) (node (node (lf 106113677910173) (lf 9150485872852442087464) (lf 106113677910173) (lf 106113677910173)) (node (lf 1695949) (lf 9932505108) (lf 1695949) (lf 1695949)) (lf 1007715) (lf 3375485))) (node (node (node (lf 9740205152083657170948) (lf 1008913530995081268) (lf 9740205152083657170948) (lf 9740205152083657170948)) (node (lf 434227) (lf 107764152565820) (lf 434227) (lf 434227)) (node (lf 16846119067) (lf 13153894448) (lf 16846119067) (lf 16846119067)) (lf 140754468946164)) (node (node (lf 7822230220957683957892) (lf 1116978479159509020) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 1126004372998078618) (lf 127552476479496) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 59930430971973) (lf 1044943972181082182) (lf 59930430971973) (lf 59930430971973)) (lf 3178765)) (node (node (lf 51131384569877) (lf 8264925057125391384604) (lf 51131384569877) (lf 51131384569877)) (node (lf 125908377215173) (lf 999920069864292364) (lf 125908377215173) (lf 125908377215173)) (lf 8255283307) (lf 3342663)) (node (node (lf 123708011454609) (lf 9150485886046581620800) (lf 123708011454609) (lf 123708011454609)) (node (lf 7449747535) (lf 9932767252) (lf 7449747535) (lf 7449747535)) (lf 2007157) (lf 107214061830190))) (node (node (node (lf 122891) (lf 963877535526600768) (lf 122891) (lf 122891)) (node (lf 516153) (lf 974928) (lf 516153) (lf 516153)) (node (lf 123709890928797) (lf 884784) (lf 123709890928797) (lf 123709890928797)) (lf 140203773386943)) (node (node (lf 84626873552489231146975240) (lf 900812294115098664) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (node (lf 4362592303) (lf 990873288056143884) (lf 4362592303) (lf 4362592303)) (node (lf 128108608413863) (lf 15972810832) (lf 128108608413863) (lf 128108608413863)) (lf 3473689)) (node (node (lf 52231030431771) (lf 9298059818845317169180) (lf 52231030431771) (lf 52231030431771)) (node (lf 127008023044231) (lf 9529851918) (lf 127008023044231) (lf 127008023044231)) (lf 69826438291503) (lf 3277149)) (node (node (lf 6912548903) (lf 98416222961676) (lf 6912548903) (lf 6912548903)) (node (lf 5839167571) (lf 882790193923751962) (lf 5839167571) (lf 5839167571)) (lf 16980549845) (lf 878304192119652376)))) (node (node (node (node (lf 4630618117) (lf 1135014318951071772) (lf 4630618117) (lf 4630618117)) (node (lf 12416524425) (lf 882803943187972116) (lf 12416524425) (lf 12416524425)) (node (lf 1098999269653364884) (lf 127553684439066) (lf 1098999269653364884) (lf 1098999269653364884)) (lf 136905641238713)) (node (node (lf 1812111379) (lf 1026938375871692886) (lf 1812111379) (lf 1812111379)) (node (lf 4362543157) (lf 127555362193512) (lf 4362543157) (lf 4362543157)) (node (lf 140202833862815) (lf 122052099571772) (lf 140202833862815) (lf 140202833862815)) (lf 70926620958785)) (node (node (lf 85232590957989897477251082) (lf 1117015862554853472) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 70922862567473) (lf 120952453464076) (lf 70922862567473) (lf 70922862567473)) (node (lf 7047258185) (lf 15570141288) (lf 7047258185) (lf 7047258185)) (lf 3473717)) (node (node (lf 35736342749213) (lf 7822176178857304195102) (lf 35736342749213) (lf 35736342749213)) (node (lf 128106595131529) (lf 693635710502256660) (lf 128106595131529) (lf 128106595131529)) (lf 8657936465) (lf 3391859))) (node (node (node (lf 13355786375) (lf 1026927928699289640) (lf 13355786375) (lf 13355786375)) (node (lf 16040452263) (lf 16577200160) (lf 16040452263) (lf 16040452263)) (node (lf 6241869907) (lf 1071944679627030560) (lf 6241869907) (lf 6241869907)) (lf 9372081034554964132026)) (node (node (lf 83418980840616371656237060) (lf 711652313672171544) (lf 83418980840616371656237060) (lf 83418980840616371656237060)) (node (lf 12416524441) (lf 74774038839304) (lf 12416524441) (lf 12416524441)) (node (lf 12987084341976450695200) (lf 1071964470836330564) (lf 12987084341976450695200) (lf 12987084341976450695200)) (lf 1157564758855778496)) (node (node (lf 51129237069845) (lf 9371657643955939688476) (lf 51129237069845) (lf 51129237069845)) (node (lf 1597507) (lf 655372) (lf 1597507) (lf 1597507)) (lf 136904835899561) (lf 3440961)) (node (node (lf 106113677910161) (lf 9150620980841263448104) (lf 106113677910161) (lf 106113677910161)) (node (lf 1695939) (lf 1071938082557001748) (lf 1695939) (lf 1695939)) (lf 2056437) (lf 3539325))) (node (node (node (lf 92919001325701) (lf 1144021519816441908) (lf 92919001325701) (lf 92919001325701)) (node (lf 1482931) (lf 127555362160700) (lf 1482931) (lf 1482931)) (node (lf 68725987057693) (lf 107759387836464) (lf 68725987057693) (lf 68725987057693)) (lf 140754468896988)) (node (node (lf 10268893331) (lf 783713206245113886) (lf 10268893331) (lf 10268893331)) (node (lf 33539064504349) (lf 882783596853706764) (lf 33539064504349) (lf 33539064504349)) (node (lf 15638241507) (lf 122059079008326) (lf 15638241507) (lf 15638241507)) (lf 3293453)) (node (node (lf 121506840682651) (lf 9297942725255005323292) (lf 121506840682651) (lf 121506840682651)) (node (lf 8412634141899923931268) (lf 122053039210508) (lf 8412634141899923931268) (lf 8412634141899923931268)) (lf 1925347) (lf 3211601)) (node (node (lf 8265006124671490523280) (lf 8486529204579442917448) (lf 8265006124671490523280) (lf 8265006124671490523280)) (node (lf 5302181903) (lf 1153002877057892372) (lf 5302181903) (lf 5302181903)) (lf 8121131061) (lf 109964250185800))) (node (node (node (lf 147336437276682) (lf 1116999922857476160) (lf 147336437276682) (lf 147336437276682)) (node (lf 93696104730989123072213014) (lf 140749501890640) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (node (lf 139103053652125) (lf 1071977664975962160) (lf 139103053652125) (lf 139103053652125)) (lf 2105473)) (node (node (lf 88520954929301) (lf 1135002773273673774) (lf 88520954929301) (lf 88520954929301)) (node (lf 8523341883) (lf 84665616777228) (lf 8523341883) (lf 8523341883)) (node (lf 9076870068535266394310) (lf 1153042459476590672) (lf 9076870068535266394310) (lf 9076870068535266394310)) (lf 3195163)) (node (node (lf 105014166282395) (lf 9371900838335818137628) (lf 105014166282395) (lf 105014166282395)) (node (lf 8486466154191170060422) (lf 1071934784022118414) (lf 8486466154191170060422) (lf 8486466154191170060422)) (lf 1144045712696983726) (lf 3440993)) (node (node (lf 11745419399) (lf 107764152565772) (lf 11745419399) (lf 11745419399)) (node (lf 14430134419) (lf 999883785980215322) (lf 14430134419) (lf 14430134419)) (lf 16443416757) (lf 1008913529116033048))))))
set_option maxRecDepth 524288 in
private def p22216 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1b3c649c7b50db1323e64786431925387e2248481090e0d1420a83cb02ca063425485791c3d395e1168d4984c23522612c22f1c1d2c266128b57028a2c22612c14102b2309272ac17d1c29394e120829c9ca300e401180689c9f19c41248582982b0c2c60a8198960f38a416bc26106220b5a57ecafd029a04dc0a88b0697eb09146a34afd97ea05640a28afc97eb2c540a08bf49c9b0c541888e0e9c1b098416b4c15850e0cca21ac60f086915862b085d48f570c7c177478f8f561e3a57ac133182a2d040a28157160a383457a4c15826605040a981591829392e0998b450282054c60c8e1517b92f7e0998b490282054c5ef479f8f3e16ea60acc151c1a2f6260dc2451c352f7e5ef8e151835392609b8b049c8b0f6c6784271803e135c362405784e2175202ac3cd1c89000602b800100a9391e14983329713337c1f18b889c8b0d1472284809aef03846bb4e458826103c72046ed8f461bb23bfc7a90efd390e1a580149c4709147114e41879638fe2ad85590ba938f60c48dfc83630c740d84e3b85660cca6d5c4491c2e36ac2544dfd898e37f233bc677095138e640381bf1021360e1e68d829c6f0d2c2ea4e3588923872719c2bb066538c625984649c5f0f241164e2d8f2a1cd2715c7390dc138a61228e0e9c4f19a42c147078f2a1c1a712c7b50ee9388e2ae85829c2309147084e21848a024270fc093002238762ae83ca9c3702440498e198072027270bc4490cde130c2544e15814a196a709c039012a0232708c2ef058e383e2ae822c9c1b0294229812a9c17005c03e4e098c1e182c2564e078c1e182c2514e0589e61602701c21f00dd37be0c48dee8c3f187c2ea4e0184ca07c26ffc01700a537f633784a89bf7009c0374df9807e0e6c1be4df789e615f26fac32f06620a726f9c2630029311668884bd188937c6279839906f937be12280929bdb091404747198ef61c626e3c1890949339e00f8dc69993332467c838519cd352e1a38d4b06fa0dfc1f3801507fe10ca6f5c02b079a10541ae407b80ea00740a3807a857f01b403582bf0221060e0c18187053937a60fb8d2e8f271dec3c944ab805a0d82253c4ab0782129a6f3c0e90865364e30583131b2519ee305867a9bcb18b430186830aea198a6f1c25f018a0ad413a4de1850e0a0c0cd475b8eb60ed26efc01f1bbb01f46edc3f51bb31b8439c87629b670c3419a44258c121092368c7a30da118a630486288f8336cc3e04d5b8c12356a6ebc2c31ab50b3612c811b0599375612c82cc9ba71cec6e8c7c30f81373e2238175023937366e2807c8e931ed43a44dcb80de025a6e4c11d0dfa1b5a6e3cdc700f510962a184249b8f0d446e2c6e10e721d3a3a1c7430e8a1efa38ec7ab0e39370e05a826a8e571f0c3954dc182862e8262ecc6d18ca0e1462e4dbf83fa140a6dec19704d5363630482c11b19188e304853f0c45342e2d585a10b2a342a6d1c601054a368a6ddc0cd090536e630085dd1a9e18643b5cdb30ed5355e108827f1aae1c2a391c157160d1b26364872284d7095c13547678f761d9a6dbcdad01f536d612f82b30bf209d26d9c7c30f491bd637a80f89b530abc3008da88e231e6c38846f9893e1be26d8c0b708ba046c5d34daf8e7e1ea63d587a89b5b1b1c3d74dab8c66195a6d4c2150c32369e388879b0f59369612f82b304e9368e30c8269032f1c6c3d3419383260a4c0cb4da18f6a1c125cfcb9f02862f126cfc5f90cb1367636487429b370c3419d4791899e13aa3b7c76f0f361e426ccc6090bde365414286228f3b18242f982b70c451b2e365879d0b75365e37786f09b2b133c281473d8e7a1c6e3dd871a9b2718ec33d47258d961c9413f4d918e7e1c3e3d5870e8f171f0c3c54d8f81f209fc6ab86f08deb1bd43d5873e9b1b17b431147998f361e622e6c5cd05391bde156821501fa1c443cd86f69b1718cc2ea46f981e20a72363c6c70df13626130860b0c76175262ccc5f0c863162165c2590595361e3c587c30e151bbe3e1876a8cf318cc33c465f8f2a1bba32dc44f025516fe32f85bf0cb5269e15582a5134d361630780e507f210ca19ec5f70cb9045e195827f1aae1cea087c117050e043a19cc33d05060ce26c1c163082a120a6c0c1811aff02940954d7d8bf613aa6bdc6ad061a19ea6bcc2bf044d35de15d81bb02291d2e3d1874a86fb0d1c1be4d758c1210961608628883b10742e184249ae716fc2e5841a8477180c181866704761f2438ac79b0e2935c616086269adf03342104d6d858618a26b5c201099e14026b4c08d011e01b403580ed062a0afc6a54d678682135c00d83528d8b01f436d86c50e960d4a6b2c2b3066d358e36e87778f2a1dda6b0c10501a1357e11a8d589abb114c1e5407d80ea01f26adc5ed0c49356603b80868ea31ecc3a84d578f861c926aac035010d3536111806c86330c643198d4c9aa71b5c371c7b30dc53546081829c8dfb1ecc37e46ff8dfe1ed437247818f061e026a7c3f708513536305849f0d4a19ea6a5c60d03fa0a726a4c3130c760b5a6a3c3f10125351615d81c70221350e17c81a50655350615d81d1022934fe305857b1a7b08042834d3b8ae607e411b49bf8a1614844df4d3983fa140269bc50b099a136a69ac0e5086534ce02383809a630a7c16c83249a5f13342774d2d83ca0052309c6010c25) (ReplayFast.packedGroup 6 0x29f40344d5f8062357a6f3c3c90af91d563aa878c9bcb05746bf4dd78b9610d26e7c587094e13b421383709b9310442ea4dc782aa00740404dbf8766119269ac15d1a6913a627084e90ba936ae22987b29b4710241aa4da18cde1af26ccc027007e0e6c0364d958882027c0904d87802e02026bdc3cd005610541b14d718aba35be1f48e049adb111c5a44d6b80620212083c0ff020e0a726b4c3e906f5137e26f8d6789e213426abc3f1012135560188d589a9f0fac0228dec9a7b1d0c3274d3987d601140494d35814a034a699c29d1a6313d41024d2f844601ba0f0c1e104fd00160ba87a3000a0212687c4f306f9343602287449a170fac022808c9a1300fc1a38af499ff00e46b44ce780ea339a362c01f0d892d2600e8b4884e30d0413847c38bbe368a3ddc3f11c9d1ee62ad8e268f670fb46fe467787da19da3d1c0791b9d1e863028de88f3f17fc6b7479b8c0a34ba277c60509dd0d461a0835086ab0d041aa435386820d4a167c259059d10a630384288f0f181c6a746178c02185a30dc6010c35185630086148c33180430c442b8c0e10aa332c6030cc9199e30186668cc7180c331437186860dc2090c0790241047e03c811e86d30d0c1b4436d86860db208ec0790239022603b808884cf095c133426984ae09a2136c25704d9021603b808486d70d0c1b5478585ea34c203fc07500fd020603a80808f07057472a477b87e2388a3a2c3e91be11ce61f68e168e631d1439846fb8e8a1bea380c7390e011bae39c86ea8ee31e0c3b847698f061da2381c7830e0507863cd81e08eb31e6c3c347558f761e7a39bc7bb0f711cb63dd87848e4f1eec39647138f861c4a384c77b0e6d1b0e3d18754876b1ecc1da40078f66001a2ddc7a10b750ed63ac83b484ff1c9c13f41e18e120782003c6c3000d33ee1ef80771aa933b6013835e99bb18246eb4cd986063792664c60d1b7d33061ff8de68cf3182c33c46238582188a255c345095532962988d98994718346ca4ca18c1635ea4d3c2af134d327e3048d6c993318246b84c958c1a35aa620c3951acd0e061a3838086f30d1c1bc4c3d868e34ca33ec60b0cf910061a484008c4f1824313435d868a0d72055c26301551896304862484eb097c13a45038c1a140a60dc60d1a79141e306850689ff183427f4bf18c1a34e2280c60d0a011416306850486ff0d1c1bf437b868e0dea268c34b09a10d6e1a2835a86c70d141b14361868a0d821afc34506bd2fbe3078d348863183c21844398c1e10e2219c60f086510de3078436960f0d14583404387e2010a5efc3451bd52d2603a813b013e37240404b458e921b3a583c02d079a104c27483628e0b11343824af5804a005256ac3b70782120a271c4dd09c61752569c34507520d7a3dac3ef089213146e34087806a01dc1a186cf0dca1d4c0288053010a021c1b580db060207d43da4a7f80ee1b3c3728051010a03cc0b681d894fb00ec01e829c8f6b37fc02882ad1aad1e566c382108dab1ce436a407382be196a038c071001201ca370c64908c90f460198dfe86df0dbc3ca8ca107a232541ee8ca30b4232941ed86e1193d1e561e985a319310886110829c8087010c123808e8eeb17d432e4705889617521b7c36f0e0a3914669870587a60f542d18ce886df1c1466c836f0eea0f441e983dd1c4630f23bac3d307ba30f41e886751c42063458347359c7e15f2112c22505391ca6394814d1c911ca6589814117e10ec613f87450e510dbe1d8836f0eea06243828cd907a60f743da8af5187a29f453f8e29058e0bbc39a87950dba01fc6204a7f87a60c7c67c477587a21c1466c83d307ba1dd461e4a7d8c8e192468647b599f6168467f4775983606343abce291a92388a382c3d117de1b863378e228db30ae419945a78abe08b22bcc1b31b421dd21d6c54f0a9a133c283436f87a20ec42248705031202542628e090952129466e8cd907a60f7461e8a7f14fa2d147258d0d15a601fc2d380170dc21b6468287390f6a1d3c3ab86cf0af20f4c5698033084e0eb41b78cbc94ff33641e983dd187a0f4422484a5095238241d885a10b3a2d2453f8ad517be342400b807f0dc21b6439c87b50e9e1d5c3678cc10af30d141e68055079636ac2bc85f70bea024c004836299830f4c56a8033084e0eb4660836f87120d4c1b7805309a613b41038cc899bb0f4422487051c7a2fba664c3a30a9130f66858d0e8e0b33b41e98cdd187a1c140a68c41968a16845a4470599da0f4c66e8c3d17de0f441d88cc9095e31042d08705168931061e883b116921c1603f86d90f6a1c1472d4c3d987a16846204cc999ba2fbc67683d307a20ec46648c3d168a343418e807f0dbe1b643bd87b50e6e1c1472d86971c21396e0d88e1f82da306a664ccdd17de33b41e983b10b422d24620807f063a1b7c370877b0e721cdc3a78cc91c222d2422483d1075a19042b48e1f09023304201801f06a933261d883d3169201fc36f877b0e6e0f3466485691c2133261e98b491982007c1d8807f0dc21ce43a783ad19920d4a66ecbef07a23372676cbef07a2336466ec55d1cb5336666e8cd90b5633b266ec5a10b46337272dc66f1c2e022c2c14bef97de0f741e98cf697df2fbc66c83d719d52fbe2c785a319b504e65f78b11160204e45974bef97de04d40a78c0897df30d40a18bee9cb3)) (q (ReplayFast.packedGroup 6 0x1bfa530c25f1432298454d8a29125b05d409e892c9723383c5108b8f89e2189a5c5cb8b071633ec5c84a6f889e11245378c27180616a460c4a6f94de2e3c04f8bdb17c604f437f8b7d0b522e425f1cc530b5232725edcc830b52340a5c7cbbd0b522f72496c93d125a0b844974a6f97da34a46588b75173528c62278449146229bc5c785a316f631746408c51177605d409e8930971f32745c78bdb1a022dd604f8a87827a1bfa537cc010b46305a518c44f14de28c42cd859d16e929be2cd859d17f128c62248a310f46166c2ce8bb49463166c64e47a3813e04f437f859b0b3a31aa37fc0890dfe1e8a510c57b0d6d002e0ed83c90782194c353857d0c1a002c27c84f30e0a2a1c545859d14911c5e67d8a2114de39bc518435b943233ec538400b83b60cc4197846d07920f04353857d0b0608fc38b81d90ca630441ad860d089e112421d83bb012e33a4382829d14fa13c4267800b01e20d8c0518ef11de6166c68b8b95183e2d245f14ef3972e34645f28b4918413bc667a8cb91d0709c4679435b8c1a113c1dd838319d21c1427884cf13ba0d6c7788c1319ea32746698cb902823a0a778c391071632d2674ca8b14ea2cce2d18a4893bb0e0c6518cf319c20d6c1c28cc48e2f076c358846d0ca60f241e086a70afa160c11f860d07761c5c1c189dd16662d3c27885350e0a0d6c53a8a6b070a2992599c38307761424651835b167e0e4459949dd93ba14246518b3d8a5214b428f89bc95c329f4037471783b61ac4236831b0ca60f241e086a70afa160c1178c11047e0cbc19883bb0e2e27765a7860d09e2280438249db8446025a38bc60d0a12140c65185d1053a002c1b189db14fa0e8403781e30e2d276e28483a7044e26de4db85210a5627824dbc9b70a3a26ca38bc1f1040e2cf458e82550e2e1b8c67d85a915c126be28483a7044e27744ed8525135d002e005800901e13046306844b089210cc147870509f210c25c5cce9182202245c54ab387c635540448ab29ddf183c227844901da066c704828b062a169c3824ec1889a113c1228ec103b63b3c7144eed8aa60f5c1da448b806a0db2242c4850776122a775c0eb01c201aa758c01f1d61365601a836a817b365405e82e108cd385e2208e168e031c043bc4ee980660daa773c1431dcb007c0404c998a863262771c5db0c253b861c2838915a13286319849b194136466c8832a8c6f03640d180fc8c6b18d431b83ca9dbf0c0c3314edd8a1a1e6a76dcc2d012a2aea76cc39d007e343a76bc38507e93b561a283cd07953b4e1a083930d893b462ef86189d9f0c1c706408f808a0fac0474ecd8c5a198a765c5e305520b9c6e14ec98bba03e46d68616864f0be41934ec78b7a17242104ec5824a0b5a4dacec5136e26d428689b29d8b3b14292851913bd3b164f1850f13c119ee319867a9c6310f47184ea780ee05d42238ea701091b3e36d8c930e961b3c1a94ec388920fb41e54ec19c12383a3cac75509dd1d4e27785b908511b3e01986cf0ea60144029836d055a1e5274dce9b1afd1c36108870d09b53afe0af844f09053af61178cfa9d7734dc386c72d0e193ae61e484829d6f18546d783249c43130c7104dc5803237126e4c4191b913ad67598dd91d5d3ace00b8eb1829e0202710c3ed1c4136060ae8d809bfb18242a347639bfa1d72375c6eb0ec53abe25e83f49d5b0f4c7574e558066005c72a4e7187a6005c7388eac8d871b0c3b04ead80661b3c3a98eac9d5f00cc04086d70db61d443688ead86da14541e84eab803a01f2701c1091c053aa63718ea49d4f1bac3ad46d58daa014a0c7c18f01193a9601a83df01093a8e337857c99ff0fac01f837d19fe0dea750c2a50c293a7e24384830bee18d42ea4e9d889e066474dc311025d39260108e489d331cdc326441f87f2107a74bc66f09593a561cd8bde9c37064470d422581da10da10ec21d04490f861f083b49d270ad413a4e53848e092414e423d847a394a748c19105393a3e0b080a5025d04760b88447023939560a38e551b891da601683bb08ae115427483628b7710343b485ba8f2b07dc3ca87a08edb0fdc214840d0ece1db2746c04905393a2e1f1817301093a0e1c38e829d1300d41ef816f026a3a1e0428d5301013a1601880509d07007c26b8e819cea02026e2c0f500a135762ae8d5c9a1f0fa46874da39b8a368a73fc65f0db9399e2f98e66969305d45a44e7d9ce633ea713c0251c4d02261f18175011139ee06885ff01a539e631c82d69c2706241f78e129cef02541f880430306384a73acdc506a539ce3728e71992601f2737c09f02761e8a736c523129d39ae22b82d5025d39a61f18d549ccf0adc3124e659c1639646ff4e6382fa024a730c4550ba9397e72c807c9cbb00cc00b86d70db61d44368874b06da0f441a98351099a07dc27785e70f1b1e3439684da9cb705f46f24e4b9c96020272ace590101393e0aa840919cd392e36d86d100a1388e0138e229c9310241a8467d862618ec33e4e45811a010414e4d5f87f210ca1f2c3e51abd048622081209aa3042c6a84e3d9c560202713c22300d1388e1cd803f00d5379e3d9866f1bcd388633784a29c2f027c09f811c9c1318f416b4e0581ce03ac00a4dfd8dc602120f0c4d503c1159e2b384669be313cc1bc4d5d87da35726f5cd8506f52d165a283529bd3) (q (ReplayFast.packedGroup 6 0x914117800b089e112421d828d01963b6436686d30af6022436689f503da28422bdca5713fe15ec50f46d38d9a281c52e81ed828207b2366c9f9145a286c2bdc15303d9022604486e51926280427ac01f00f9032e4f889e913da27ac5a489e680030a04147825f04c6002c0658a3b02260004146c10513dd00061038449051e113c14582611c1e09140cd822f051a0a0413180c3001603cc1e2804d1af234b404b802f009613cc2a283830002044c36986cd02c61c6437181dd063609545228a0d01ff0f646ac40cb85020a3c12f800b03ca07c401481128187002c225844f08920f141e0860905861d5c2bd8163020a03fc3138bef13b6121406580c3019a005427a8a13009637c464c8a358a7a07c2509c3c9048a1eec7078261053913d61e483c109ea08fc2c049db8c120f241e086b10d461dec2c1857d047e090c4da84f303362dc44ed81dc882f284c1c5c38b082e2b1a4dac23f04860a7226ec4dd1acd15ee3ab800b0586189c225844917de18241e483c1136a14f4298858106f209141e483c10a6215f43518581045e182422584e70af610840998484936b09d41e48d670e0a098c1478a3b02251d5e00582c30896113422784490782194c2f8861d0be617bc242813302c61d5c583843b146a26d408180ab147529be11f82431aa128ee54d805b03c926d608982931c1a383c1178a3b150e26d251dcef3147629bc5e58c0b17062d246614a6f80fe1b6c3a586d7003e28cc60f8d17000a2e52005c00b02662acc5378ac50782113c3ab84490b4628ea562cab3089e0f0400581630eae112421d8ef295672d445438a6e95370f1457a4a878b462cfa537c3c1089e002c0b18757089210ec51a4a3b971a01fc36b8c1319e2001637e86e307c6001251acb77163a31cc5db8b4917f51aee6a48ecf0d7528ce26b839106a527de15880b51d9126d65748afb16be2a6c5864911803e3a022bdc44f08920f2426f84e70e0a28d42bd81ed83da007c00e8a1e91ef03a400a4717922223dc28c89128af727dc5038a9b13e907b604086d70dc61bf438b8a1483cb00940f841db9b4a09d415b86c080173b0400540eb87920f04306860b0b0d002e227800b1c12076c0f2800b089e11241e280eb03da03ac00581db889e11241e2822703b507b618881db9c0a066a075c1ed03b6002c224844f1c9a066c14d828f01d60f247048e0f0af613443828653090a17c42a3892c83b7002c224844f1c9a066c14d828f01d60f241e0857d03b6194c38284f1125b347c67985a318e9076e1e483c10afa11242278de1090a1adc2f88b8f0e0903ae224844f001637841e283c103b612143298e091dde089c0cd828f053603ac0738705125a00540f289b50a1228ca3becdd10ef928ce1d48027074126d628483c9078226d431381df0d4e15f426786fe936b009404b4227862a383a0edc00b0a12076c11389b494270e441c38ab293b7008c04b49b588da112422786c10d7a189c33882870335089e0ed800b089e11241e2832f033603ac0738015005a112c113492d89f230f220bc395071e32ca1c5c39107160e5c5624227805210820edc46d0016113c22483c1082617ec2f88e090d8206fc198832f0336383c51080ed052e142461e83a103b6089c0128eea83b701c44da40a397da32c46138d29125a2e6a005c00b090a028c2f881db089e113476786b7082e15ec70749b785c6046c60346ff967a26da20bc3c907821604117800b090a028c2fd85ff0be2104c20b85c50b7a100c0ed844f065e0cc40ec84490dfe284c53789db166228cc2ce8b18946728cc56f859d1616027c5434a33947628ca537c00b014612142fd85f103b2276c00580a3090a105c5374b3780ca07c2537c3c9078216041178a6e94270f241e08581045e0e0c2a28097166229ba37fc1db089e0f24198832f0016028c2de8485082e104c2fd85f10b8a0f042c0823f053a08bc201844914261bfc00f8adf00fa0e0c36b8545144e1b8c59b8b8b18b91bfe5d98bf7013e1bfa59bc1db06620cbc00580a30b7a121420b84130bf617fc2e281d9012e2cc61e483c10b0208fc14e822f078a29f4012801503e203a40328c3d14612c6657c8adf179d2bbe2ef8ea08f2f1ea43cb4ae78e561eda509caff15ba2bbc04f8a12950f2be45858b3115ce2a1c5ae4adf803e37341a84ab3981e2cec5e98cd516922e1a54bca6b071629d253dc3c907822986306860b0af926d65f189b494bf00c40294a39828201fa513c04706f9028e0ed8b9117b6002c242833103b2112c1e483bb07821adc2c0860b047e028c268870504c6097c3d18a2713b7276c2a34a2784be108401681f106be01941134a1794be28e450b8a9716ea289a3d1c02901a1028e0ed8bdb06620cbc35b860b090a113c2268ecf089611240f681eb03ce1e8c14e84e914c2028c0684a61890a112c2104a3b813e28ec5948adf150e2cda51dceab0dae1b8c2ce8b8515663332519c59d18191b161a086c48dff2ecc09d86fe94272c845778a8716311e8e1e483c10b0208bc13180d11476284c2a68a490b461e8c5114a1386ae10823d1cc9d14f6284c3d18a329477298451d4b71878a0a3c0258df28dff316c37f8b7097c72f8c5fc838f15a12fe66698be387160e5c5674bdb87920f04355857c972318340ed8331089e1134767800b172233a43824a9b813e) (ReplayFast.packedGroup 6 0x2ec260fc3a100d930661ea8447888e0ed260bccf3072a2b4208fc44702e2047a608c26304c204ba605c5850029301e04089c505d9300610f806897f30fbc0494183830639125fbc60f01da0a725f8c60d1bf92fb61c3835297c7038408848cd82ba23325edc3e31d4d281e1298a06979f005c7564b9585623b225c8c3ed1bcd1dce1ef8772832f0a940cb49f58d2227d2000c4c900010e3e1c78e70943f0d0472749ed8a16287a4eac2a513d9122e1ef848a8abf0bfc4ea44dd8abe13725c7c2a51da106060c08daa8f43143c3d044d18abe13422acc5f91bc5137e2ac84de9717183c66046238bde188a5c2c309049501c61118070970717f42754b758046041469a4b71899e14d45f84b5d898a120a5a7c01f1b46371a5a4c4e709552cf61a08ce69677058470a4b31873633b212bc25904ae056432482f0817339fc05c4b198d5e3372044c03301112c2e1e9838d0da52bf6161862494ff00c453f4af581820052574c3d509620fd252ec3d514b92b4e0188e8a958b10f42324585869238da106c395041a1614620446b868a103c2358e4095670d0c21e83db07692a6e0158ad2952f114c6c04a87887a119a537c02707360d7252ec4b907e91dce1c48d948e9f0f6475746d587c602122c2c6d50e9d0f8621e83e08aff16141e1857e832f27b40cb8aee8e2f12c477687730e2d295e0528128948b0d1c51dc0490029193e317864e8c9b178431785690c9904e657e81389463124c2bd4a218bfe03347494a1f83f215cc3cd4a1b8bb6149450bc2af0c29284e15880ca94230abc295861a939b0bfc4e6419b81da066a506c0db01f1281e153852b0bbe1a7475b49ff8be232624fac5d90a5618524f8c5e504d527be3a1864c93db177c13449eb8d620af46ad49e9818a059227dc5df09f5279e316866493bb35d40f849db9ba2198a4ebcdd3064d27563188664939b18c424a8664938f17cc4e349cb854e364410849c9856e09d24e3c2b70c4d271671686dc938717fc0678da493831c3c10849b3868e0d2411f49b18fca00524d7c6a31ab526b615e86ab1b6526ae21384a2934b080412549a1829e01fa4cecd49094d038e1f180e292270d1c71a4903804a380a0d9c0f3036524062f98de2919b02946f284550cb61f0e73d841b01a505ee053817b025506c60a881b08ef30114687476d9ac601fa3abc02706c10ec612c82fd07611d5618286668e83054425a8717887a1b821a8c01b07260d4238ac39f19d91b9e26684d70aae1d543cd46d380660db2366c0e5057d1aee0a7861988ca38f43bc45d1815210022bdc0dd0f0d13ee1528616808f011c74644718cee141a236c39300620f6436b86db0dc61b446ac808500a6022406c830103ea0ab46c7444d8282001221dc2111b4e186220bcddb010109b667a826d198d0d6609a8ee4851b0fa46f8426d87262b6211fc0e50869089e1c983f4841f00240f841ed832e09b20edc02903e1044e1ef8d9481d70f641fa40e382ea35aa065c5dd0c2d030e01683628147338c663838519e9002e0058cd3072632d2005c389071a32e2000c3c90002028c329800b09be0a32005c0a30ca611c406580010186002c226844f07920f0411380e303a20cc419786a71d9e29ec2be85830e0a13ec26784f914de041c6bc83a504ea1bfc48988cd1202240c12b82df0f85038e113800b0146194c089847108da032c00080c301e6112c226844f08920f040ce867f0ada11640ee8359012e091471480eb0d9a024c7068d490e0a13ec26784f9001200bc071828305e635e421c83a503e2076c13a80ad047e07b44d78417049a083c76d4417936626744d689b101ba179c249876c847f2d3c56b80171cbe0142113c00b0146194c089847108da000420b823e8227113c2248e09044e383c1228112847f08fc0ee44178776028c329846d01960004005844f089210ec1e483c1065e1a9c53d857d0ef6160c38284fb09f229bc083841713b908fe225844f07820d6404b8245012603ac1dd87050d9a080c27c823e86b30414081805901562a6a11fcbe313b9083e0fa820f041a0cac11b87150e8107b64eb89d50a4a26aa0edc9c1138626844e689c9134a272c4e389c5054e149424a80dd1b71044e070819a8147002c061844f089a1aec36083c1037638a4197844903da361423780cb0002112c707822f047e28840898a7b14de37d40838c3d08420e8c2fd85451af21bfc51880a2822703342ff81da8197030c005857b08da032c15d86c0819715ec2e88359018611b420a841301960004005844d089e0f24089829b0e0a134451086bb1c1d17462bd841508da032c061800b0d820cc42e881128d9b113c1e483c11c1e35242c345d1878a037e07180df002915ee000844b089a0eec016836314f613a2146ca7b0e09032e005844b089e0eec0828103004e02ac065835d00ba2a6a0f6c0c3001612140e386c08197113c225800b020a040c055802702160004061846d0d6e0f14305867114fa0052000c0c30016113c22483bb078a098c12f82611c1e08bc1228001019607b4013801500b2017402d803f06ba33b42368a2109ce285c54b871683db098c12f800101960a0414781130015032e0b184150056035a000c2611c1e0914117800b01e6000453a8a1507b200c46ac86e70da22994044c39300360142000c5c504c2174400084eb1c1e)))) (q (q (ReplayFast.packedGroup 6 0x1e0c60c8bfa835f00dc634811f0b1a31e454b8d02823f00dc6348da3003e01f436d874b146631d408f819587260e1455d8c6102fb3b646ca411f806e30b401b8c691b46007c03e804399261d7c52e8c730b1a364463c4037806e33d46d181db008600dc1a6823d07e206bc53c8a7515a2382c13886db19e61d2c08f8bd71a6205f40228381031233c45c58219182606546b64189808a0fc40c48249048e1c020becad11c161b6c3a581af1a622f5c36886d70ea22b7c3628a7314ee15b400f8075069a0d0466983a307a200cc1048051076602cc1778cf107b6111c77483b51826125c0be815f12610bbe70586db0e9634c42dd85a119f1047e56881af04e233cc36284d314ea29e41f8819d069a00a408f8347008a0e046358045049210bc3808e530436354208fc0ad1c161b6c3688adf0d8a135426c86d704e2007c03a834119a60f44019820b041201441b7811e848f091c232423d806e314a0edc03719ea010c01b8a7514f2042c62941af870619da050c4ed0a95010e01b8cf500860e0c0508acd18b6305a050c03719ea314c01c80430706368c00f8037187233d403e86dd0e0e29d453c80250b3a33cc111806f01e602845eb8d2919e232740a6831d023a06bc609816d167615e467740a19b46007c01b8c3900fa03cc1f886dd0e0e051c64e831d1c3e06ba021c037008633dc2c78cf48087368c01b8c3919ea1b14269827119e6007c03e86dd0eee1b6c36885a10ac615a467c840d15a202740218cf10142053c0c7c4b51589028601b8da3003e30e467a807d0db61b441388cf30d8a134c56f85a119f2158c2b4840d15a202740218cf109aa136436b86fd0dbe1c245398a7719de063c5eb8c9d029a0c7405082ef18260b1c61e418f847a3712021c04307e229d461c8a79031e076c66984f30492359a206c03719f2368c67a8adf0d8a135426c827119e6007c03e86df0e121b5c5398a7700ea0d0476c8cd318ba33c455983db076a111422186cb0eca10340a38c9d063a38420edcdab0066076a30fc189172100de01b834d0c3e168c3bc47b98072025468547798706028c1368a8b0ef1187e6d980371b46187c2cb85a31a41187e2d185ab07e215b42848075069a0d045458a8d1a46042c56c89ab1a320f5470586d7192639743af8ce315d201142798d1307022e2c10c87b90aa2187a4d5c56d0a1206242dd81811722344c61084f31dce338c1e98e5c8ef302540128cfe821700e404a810b1ced00de2d18037070636cc6a78779198100de6d98da3003e01f456f86db0e960d4c2f384d300fa324c3af85970dae1d442848c47151a348452e8d190b5600dc6b183d3199900de2248d2107e22a3426985ab1a46358c33784c307a626ac01b4db38b461d9a0cac2450329353e1a680a297db0f4c6ef47678b52347a26bc01f09ae2fb2379c09d1a9d047e3a886d31dd20fdc06d80f90de21bcc3c586ef0ece13bc3c3811f08191b9e0b184848767136401983890ea20ebc1d98ee907ee1b9a1e8c38907a102be0578050888f0f6c2234d078b1e16746834d7584be03526a6c44f0261349e3e086628efb19943be84be977b287c5de4d0f85660a72685c0251a99340e1228e0f1a921dea33bcacd008a343c60b4675898a112433b446589e6137c2628449085e10b425486750baa1394232470187de0624049446388c61c0470b4c358b2e349a5d7cdf503bd118e2208409027e118a3a0c435095919e6307860b094d187e12285808b77062439c4465853a086c30f8546811319240a2846480a700cc00d80531dd20db404480db1ae90f861f78dee85931a9c33c421982fa01ca0c1c1050305061e51082750bf212120c1c039012a042c0128d0300d20d1c1f58baf1a16086461a81870305042e012810b180104de1848334823f154c1f0411d82e236ca050c137023a047c16480a10b7515e625a874102a215e26d9c137035d34c66988bd681eb03d45eb4dab806637145eb46e786821d441da86e706d90f762a983dd076908f61f8823c9b47312459f423d805e37b20edc3f100a6081c0ed826f04790f5e1eb8c789b2b163463c4d918b3e317463d438186f60e0427983aa9b0310246214d758f0e1dbc3d04d6784360a7431085469ac70fc45458ce31a3e348c022824909e619bc1c0857d085e10b410d8e3f0c3a151a3dccd19183230821b5c7b90ba902be0578006806f0dac1b480370f1b13343c684ee9aa309bc0ed407980f23062698ce4919dd049e08481269a530094111803900de240c0808e531a8e34c47484d1786160cca38bc43d0e2d340e0358e270741339e053801499bb369c30a4cd584be07c2666ceaf1a2533062cb8d20996700e45fa421f843e086414e47a38b462c72093c26f0f45039e07381269963166c2c68c889933165c2d48d2a990312e46224c4998922c72124c191049234e25d7c3eb175d2b361a68acc98d72e2c00a4acd80163b845664c5d8cde1dea110c2490322351a10dc21b0441316e3bc8c538b1e33da628c44f025908f614e823d1c35111e03c844687973a7c1e54c498b462d42620cb8b1a110c461c8838519c106560b68d38824f0c440938194987b113c7474c35807200946f941ef83de00520c7c041031d0e961a383a50fbd2ebe306860f008a0e025d5cbaf02b205545d54baf986a054c5d74c27820a39425d8cc4902aa) (q (ReplayFast.packedGroup 6 0x2d042d18b1e9903168c64e4afb95ee2bec635c64918bb236448b845d1241114e007820302560f0422985810cf9316e3d287af0dde1e042bd88e7118a117425f4af5855e36e252cc0c90182291421c85cb07fa35fc7674a2f81922bd2045c1fb01162962042c6db0da21b5c37180170109044e3618112835f28bc0d74c4b9566063e2b2818e987b007c7398e8a8adf15bc3694c37803639d47054c2788ea107260cc5db0a3a1852605c5750d120c0c30a87c10ccd2fe60fd824a97d30ef475c4bdf857a0eca5eac5df15de3a643d343a7868e0d141d34225893a08924dec515137926ee29585110a3a26ea489c539199124462b68c1a8e87076c66245b18aea198c2d8840d8f321f22106c01b04190d6659e8911192610341ac46eb9d4a1bac3a743598ebe1d3a09ac3e71225001609a80050dae0d6220bc155082d122e1ec802101022cf44888417081b1b5c3a886e309161032326c69905ba0c943a1864c95cf2b9c6ea432d8a3a3b8a08bc605054e07dc08b4329865a09dc1944bcf83ae0cca5e2c5df1b7a2bba0d7c03f0736009c711806d1b0a2dc40d74a33829e051c5e241278552049a1c8ca3307212f1e2d18d069763168c64c4ba78b4632c25acc1b71a2d2cce0ce8c808ceb0e5c5e740a5814a3a6a0c5c18b0ce9025604a8c2693eb0abc4fa4a3d805e28f2043c3df010d11ce1f68dce88d711cc2354b17808e352a57cc5f903e11056334857c8057113c01584151676360c0de8d348ec70f640188763044d2a962498ca8953f08bc6b843dd86860f720c6c245031a1582245c6d70db61d443a5848b0a160d4a075c38501d52a3e1cd803f0446139c6fd8b310eae0edc6f54a81807e342a0c4c0170311289e5138d5e94e302d45e54a59862a092a2e9cc5718e210245db4433851e174c21940af857204da042c0851d09006600c80ae948700dc04b4a2f87ce22fe01f837d16e201b23c9c10f117d1c0e2638da08ad7050c6c3456180722fe220fc07f0dbe1b743c987771b7e15aa193c5f1083d056e135815b0e061c8210fc2bd0bde1ad4312412783420c9a080c41d014a049c2b08a2f1ae6009453e8a43019a040410f81f1002a17ec2c24a43883a02942b08a2f1ae639ec60545618b7a1582517c5d30b8a106a516c143145d12de5978af1027e2c02259c4b31a2a12c467c44b3896612dc6774a299a3a33c425d8d1094333274505cc4f0b4632aa4f9c9f317622c5a4f9c9f316b2051c5f449f38296053c57c43ff8c620b2a074c3ff01d202aa36ac0310da923d62f8862491e323d412888f08f6b01141f5837c86b70f646aa423580463582017c235006e2ccc5348345005e00b46f9402f966608d401b8a690f6a27cc5218a01005e0114538838d1caa2a045144235942a0d6c1178a4904c208d47078a8e86b729245998a0b148628641ec85970b522a9454f835b0dca324c03f814d14590d6e50c835b1aaa3b644f9409187e2351c70c8090945b09840a78147026a296450e8c3d14592e7e18e87dc97173aa436b4a8187a600ac12f8263002e3ad454080d501ae03cc0998e4a950310545404417803a105a3dac0390f692dae140828f02292b5e2278c1094670e4c519439195920e4456b4053808a0fac1a38c6b00a511a60a8846896bb0e644fc4a8d951a33c2567c04507d60d140298b8b005a0052566c5fd0ba92b1653a85d493f3139c4fc4a8d896a33ba519c397198928c65ef8d7b09ce0ea20c3c2b5030d27ee0c6809293f300b41e6835e935739545eb4931855e0842234c64908d11ed61a280271be51e0e0728436862327ec4fc829c83070c440c1470182763022367c6cf02aa1c023bccb9f028205645d345cd9b022eb22e3c5c70b991dbe2048d128ecb1d940a6815918951d9661b814f195d1d3e1e98ed68e03054c65746cf978e05645f545a782860012042c2ad0062355404281f50b4d1b2e224816316b919de3238e308b9305c45b545bb87921222075c01f00fa1b6c3a5835319261d7c36b87510dc62b7c20680ea8b4f03641808d8e89ab0564655440d881a13522bcc1011bd115862e4841a89b31b8c6aa44d58916044c7528cfb03f21e6c3b78a30892f399c31285ef03e111961868582888f098c6ba44458c1a18242a64443967605b4752443b8e9e3764758440d99f615cc24543b39ab618942f88488872b097c687418980fa324c3af86d70dc60f640c48d6b034603aa1c3c7510dad0e063578e6686df038408642ef870a2f52124c2af0875091e678838519bd08f6770834d00162b3a10cc2910a0d076e0ed8219070e2b3a10ccad703b70e541c48ce0835f00fc1bf4195895e03aa0c4ce0b1cb23a120c1ccf3070e334a08fc6090c161afa03dccef08122f5a029c04506f5010e11685a70ac100de01b8c77006e31a46d1811f176e010c029838307260e4455d87b918e9014e6d18037023e2edc0218c69003e01d41a68341143e31c403d8abb0b363b4c03e8adf0b1a31d436b86db18f21d4436883f100a631cc1ea86cf0ac6318460c804507022fec5c5821880a731e45258a49091a1ed40c48c6107a6014a03dc0371b46047c5db804314962924634810b1b29010e634801f185a01ec36d874b146631d40ca8c69185a010c03d411f806e31a46d1801f00ea0d341a0811f03062aec1c98ed300fa1b5c649875f035e31cc5748c710ac6) (ReplayFast.packedGroup 6 0x1f2617981eb128a178415a87c91332078c4a881f5055e285c12787ad0e22085402681148f9315a42ba8cd90f8e1f243d487990b5e093c77188d7129e018404e494592d2266c4af8991132e18c42ba86630f8e1ea4771440d8ad210342d747c18d161f024a1c53d138d24f62ee85e3132d24de0e389e8918f18c4463492f855e032a494c9c10f8d231e4c5895712f2261c4a485dd0aea349c2958a16847724ec4cc895d129e27342ba81f5049e1f1c11d870f0106084c026809a865b24bc4b58967092a19943e387a9065a28444b281e9128508ae46488db1232231c469851d0455248e3498685133116ee3e387a90c25146e4c4893d092a266a28bc5170a3514be46988d70a4a231a293c52f0a4e39b2297c98f0a5e252a062c3110616048415a85bb079204b40e380c5022112d625a84b11855247e227848092332344462849511b51f0630987c10abd23be4c089708e67261c4c28525129116ee125812104591146188830b0496048409988ef08a1147e28f873288a311440ea83390d66092c0908a21026604e42dd822c88a304cc188830b0496048451084511232295c2de8138923709cc06080c904be28bc72183c5078e26cc4df49199306114609983110616092c0908451030e23be717812c88a704cc2298c5c91cb32740ab81451749238e5b28153170118f66278bb902a62c7a31ac141163d170e6278159028a2bfa228c1210a0a092c188830b03a20cbc31e8e670266295c51085c3094e26cc32c845111c623944738d9f0b9618d41f3843491cf04cc4868c5d02363072472c45f11ca0b8c48586931a29239622f8cad18121a4c08d890a88a3399c483891f12460f0c25484511b3e2484171893687870f0c1164659876e0eec25445c38266295c33c839517de170c2e5865911ca241c48a88e71242046c23082e3181123964718495121e26dc49448e391c623ac477845d0d1634521cac919072a23bc24888e48cf32c24654463d826628842decbe904590e56249849512350c4612585050242288415a8333072a07540dd81c70b7a09d452b822d0cf22fa4188424b8242288415a8309066607540dd81c706120e542de827514ae18244de85050cf20c445f48ad503d6078c2a38a610c7a35ec4a280370495043615a8a2f002a0094086496f861207fc1ca493f856a030449f44b3896628a2340c681131519e63078679126a2a123bcc1d111ad061e0998187096d1c8e15a818703aa0442188c3110e4628b452d472382b2050451b431185320a545028311028a27f2380c3b9078a120a25bc723096e1de40aa8700896f1c8c25b424983ea09222ddc3bd0b751ca63948c9c92db12642bd43918722305a48cc923123212644734945981a32440a08b388c8f191c6478caa8c8f191c3228cca8a5b25b44bb845b12dd0dde1bb89be8a27144c4a288130a2a11544b945138a5a144c4048455129926564ca852b0a2225324cac94f0a2a265228bc9df0a2e14bc4a649df928a14644b949bb80ba26ea4dfc4010c7e1752282c60b061a0e521bac0c11c8628bc1a38502809701741ba804b1aae14124dec3090c1a08041ca4975899e11541ba85028a3725d44a7851b132926ee0ea81148a3f142c28f851d13c526760318d408d9f134c28e86ce93070ad4088416582d635340b2472393061c8c575814515ed1c8e09e87229307054c3bc4981928a14944ba493f84ea170c05543ab820a0eaa49bc68119591cce39985130a522792399c9e10a22277a287c9950a1e253a373c96312ce1a2c4b546cf90861484458463d937626fc4de89e489a3118422f889488ab080c517445388c2117c48a42ed8bc215a42bb878c84570abc6054121856a0c1c199830703aa06ec0e386cf01920304139812105da24dc1158455126a114c504839488a732a451081d503761b9c0e381d108a63b3c31c8b5709a2326462e44d1931219245af42ed860e19e41768a4507291156090830708aa280c1ca4455824228840ea81bb0d9e1b9c0e381d108a63b3c31c8b4b08aa2c346358b0088ab05145964453853209cc12f8d7f078a18f422a8a2f0baa07ac10184d0824328840ea81bb0d9e1b9c06080c9038e2d0449f8981148a0bb4090815902822c246bf83c508a628ba176ca9705da375c76741218d9e28840ea81bb0dce24fc0908d1085db2a5c4ce4121944207540dd81c70d9e04145a0893f13020a64163831b04ca097c1768c070e66000c00f80170dfa2b2c0908ab10ed235fa4c0c307072a19e4542493f968228840ea81bb0d9e1b9c13981c7060e123449b822b126a056449f8a83072924fe49a814102b224fc229c27304be07ac229493f945e0f1449f44538532080c229863d127f35fc60e44539d9e35fc2688e6084570c1c12f860b1a9218ec1ca8585045208ac2298a2e926f1b3c0e381bb060e183c52c8394926b24d449b89810932262a49bc4950926260a49ac937126a124449f4b4183aa06ec3678a210dce329c5a08a2103aa06ec36786e704e6071c0e88afb18ba116c22f88ce968328840ea81bb0d9e1b9c13981c703a2234448a846118ba2bee31c865c8dcf2cec37386391d9d271622e8ca68d9f071c0e881d5058e288418d8265030e36d457d8a19138a1b3c0ac81531772168c5ec49c585da271403f4afb94322bec5a08b5b02ae32be62e88d11933116c4674b4198d6))) (q (ReplayFast.packedGroup 6 0x67423085e30cfe24bc3d287a70f5e1e2c39b8781098231c415a804305220cd433f833303a207cc090852b0b46093c2cb864b11f616dc4de84ef1211017e02c82b500860a44199804b066a19fc0dd81d100be11842f182e30c5e016c3de87b70f521cac08680c3056a010c148833303760744475410d85fa0b32061c92f019609dc6ea811b11b9017e15a804305220ccc0e881d512420ad40218291066606ec0e888ed0096016412c82b500860a4419981d105fa23e409082b500860a4419981d10376071c0ea8a21090a017c52b88e680bf048415a804305220ccc0e881bb038e07545108485033a0cd40f982750bae17f40c3845d0cfe04a4096800f0782023449289270a4a286c300805f055e1e94392817911c62b9205ccbfd14ae18f202cc2b500860a4419981d11442245c15a804305220ccc0e381d5144212140e8891500960ad40218291066a19fc19981c703760484510845f00b2268c4e982fd02360b8c3178dd518121cc452b87bf04ea175c02d40598096117c15a804305220cd433f83330376048451085d900b20abc05c85250a32030c02d87bd018b1ea430b40c394420ad443289cf13a217f422a82748173074433f845f0bb2285c3d38737120a016e171864e80b3267c4d482fd02360b8c3178ae70c9d012e15a804305220ccc0e381d11442233c15a804305220ccc0e381d51442016c320848500b2012c19a867f03a20674090893d11a2235c22d86130f4e1ebc39b87810982232c317864b0b4631c202fc61300bb1dfc25f405b80b2012c0218121056a0a4419981d103760cd40e381d51442236435388d1021a0ff202cc04b056a010c14883350666071c0e881f30532048451085f3135a1ac413a89c700b2246c4b7805b1286236446488db11a60bb446a405b83d6152202cc2990406246a025c509138e012c15a804305220ccc0e381d10a5d012e15a804305220ccc0e385fd04ea041428489c70a2626541d384548087010c28489c70086031449b893f08a20c4414a85050242288402c805b01860ee41dd83bd00be012c0f7805c80972884090850506220a5422880c5127e24dc021805900b6030c1dc83bb077a017c284830b049602e4115804b11dd02e615a8a2108a2031449b8043049602e202fc50904be0e0c29385170bfa07bc65184cf06ed016e2848d7900be016c03381e9022a08ec291881d002908ee40d8014822b204c00a405d91de14bc03181148097017408a804a845708ac287898e845708ac4a5850d129908ae28c8525131904560e8809c8187010c062893708a2092c51082b5018602e62fe80b904e9030e22880c5126e010c37f89950a120c44185824b0a0a288415a80c3022a09d439185c10a02140c1f483730b060f24256811103aa0cbc2598732822b0164021850906220a54282812114420ad408a89bb1235045635b83ab06710166510824b08a2031449b80430bf236d405c8059019214246bc805b00ce0dd428f40599442092c1888451018a24dc02185f91b6a11c405c86ff00b20c2c282899d0456235a05cc0c90a1214140f489951946133c2808791068e0fa42c18375077a25d41ae40598086031449b84511442100402c85dd12f614ac0f4894680b307ac4c74043818a24dc228831106160bcc14a824b0a0a048451082b504be010c2fc8471017201642d98401022a19fc6fa8273065a043428d893b1332263c24a81e90475146e5108273021a0ad42ee893312fe1254296427392f217744c34115856a010c2fc80b900b2031449b845114420ce40e8810d919e177446b40b98d62189202cc04308e20ad40628937127e1144188830b05e60a5412585050242097c139851b0cfe37d405c8561126a045402c89b30219158615a852d822a2884031805900c214b404c8561012234e404983ad15aa311468045bb8aea3b7a296c963118e262a28dc04308e209cc062893708a20c44185850502420ce40e880b991a2246405c88ca88e307541e1c6b3067109ce22880c5126e261c139867f0ef20ce2139c45106220c2c06289370a0a048412589671276266424a81e304e6074411d404394420484282831106161144062893703d616ec238804312ca24e44c9897b131e261424a893d0f81010e23885bb018a24dc2288311061614140908a210802010c37383c312461a044c344018bb6179c4be43fd91962464139c8d701731f0446d4043824214141258311018a16ec49f8273008602e21e1c3c3133502e60628937144216ec242845106220ad4079826502220cbc05c43c38a3626243e089968173308c5aa8be71a2a027c00e80b91b8d09ce0628937144212142288311056a04546a0832f195e3452021ca21052a246c01f827314420a5412f83c3045a010c1e4840087870c2c11f878307fa0f0c25444718b760ad40f580c5126e24fc228831106160a5428281211442097c2f9827503c618946fa89c7022a1f242388783126a14b2238c30b052a129c48d823f00ba173c1fe84710a9114b62428d1112360174255852d048e330a3e4c347007e04322ddc1eb018a24dc228831106160bcc1258505024228840ea83390cfe1ad44a285bb12a624ac4b0895d12b2179c0f18941142e1e946e889e71d9a123424c856d0ae225544ad8bef0f06173c1b9854f0a0116ee51082f303d625143e4899312f6263c66c893d0b75) (q (ReplayFast.packedGroup 6 0xacc19a47438a4a0d143498747001a004c06882bb0e851d1e1e283b9068a0d243a385bf090617dc210474d857a0cd23a3c525068a19643a2c2bd0d261d0e23283348e670f141dc873303ae07543a185cb89120c042e547438e660d1402f881f0cbe20343f88c590602168440a80b517a11cce1e283b9068a121c02f881f0d2e2062367c00d0bea2be2232c3c7077e0c2423246938d26167c2c58cbe8d2732f42c98cd08b4b13946c44599903e20743498818829714941a2814b0b32167c65d414b8296333a2adc6cf0ab5052e2d28cbc80bf052c02f4059868a00340088347183e01620f7c011077e075c0f74731868a0d1c1d14217809a0e8a109c21704f2084a391c8810a4a0d241a38625194a1a5c341887d10f2220c1b386ff10ed1c7e439853d0c4918d631a889086470d9c65a42038bee080a190c31f189a0c8c619431f863e0c846144097812e1fac34487ee826f0f1c09b83350e0b0c1c11646ff893610c237dc8b50a3a22ba37bc69d0a491b9e30586d58c66161217ec29f05f91a1622d88188d03223c29588388cb3196445486911155197e40f86911039196634b869b117118f631e868f0d3a22ea31fc68f0d3222f231ec8830d1221fa31ac04f1009189630088810d2221fa300c69d0d3222e22e7c69d1151172e3f586910fd915962b28ab28b83053c62545bd806a30f22dac5110a2a210a2d9c1fd0a0d15fe3f485710fdd15de42882e110c1158623b80c70839156e41f852b116114be3ec82d90fb514b61c28ade86b30e1400f83591dc9149e15784ce8a4b31ec67c85a31a450e961a383450741016602c83a48a47220442e82d910dd147e2ee8612813f04f4010809e8a370d140068349002604143e140f781b2068407b43ab81b60ac46db861682af2ccc54640cf8902033c243414b875637045e6414982ae052c0a6815102922bda03dc07b1971146614d81988a2f0e641464513854e34f4238450f8c6617b4351865689b71e9c39b87ad0eb219fc2b4851d0c9616dc26d442b816a10aa235c2ab183236bc2354505861213f2280c253042209ec19544fd83a238ca271c31b04a623c20abcbab02962bb40ab8b148297138c519814b165d138e5d58b10899f337410b44b38076339a253c0db0ded09a62ec86930c2d092e134824b1a6d11c634c825306490cf623e833c824b049473c446f838e38ca235c2f706491156295819688a70aac1958daf18311146158868b01b6283437886fb0dde1ec421485b50c2d10ae15189f0882b02dc05987f4882702cc5f043b181b20ec2200cb8f1b5a03e2100c57d0402160a0a5c14b02a22bc21fece430a050fde0e9806e82770fdc09d8c128797103c38283ca86f3183c306837887ef054c50543d18b462a2a1e0c705081e38fc76a43ab8276055460e43a7850e0a0c0cc415b816e11740ad4395860e0c24707438b860e0c24116437d854a2f121bbc3c706960d241df84e50a6610542ea40bd8bf209d204fc09f0882102472487470e9a1bf432f877701790dd60fa824f12610dce0fc85770f3506be01381ae86ab00246b743378cde32a2086c62f02190cbe00d832e841b00c4106432f968a297a024c04909fa0df202ac3f100a9037e06f8110865b0e7c4fc405588ee11bc23e80548347104c235412988b6068c342812886230c1c3598336860b17744b6876b0c2d0c0615e86b511e90bf62f282e704d10bce2f88afc81fb036c07e42ed839a05aa166c499060a25b44f387710f9509de353833484e717cc4e440ef81de23da131c6b10669092e3ac871e81f7036c07d423581b60fdc05a842b1b2e03ea115c4770835080e23a841a83ff10f4258861883e7354c36a416f82de231207fc03101fd07be0e1808c8377005c03e8e5907a1061e0128cd482f3097c1318234827f00b466a40ff8dc603fa004c74500120e6414683bd0ab60d741af83f909c504b618080d90e49048600f8dcd06a9032631f858481830c2419d40b9861a1aac19d405f96062cd409f8af280b31d0c0ed838a809700dc04c4047806e317a021c1e3056a010c1488333038e06ec0e881d5066a0484510825f009601642fc8db50d4e03240608a57008e313c02f80b9072a04b44d98a3a81732ffc0a08b2080bf313c52b86590d96170c31a80b8808f0a4419981bb038e0cd435886a70cfe07440ea819d0532017c0618015008e04b40bc84a70cb210d436585cb0cb905e652b85bd0cf104b624687830729030e3eb824f0fa9017e0ff801513661f843f587d50fc60e5462d892e80b3012c15a804305220ccc0e381bb03a207540908a21090a01642f989ad04ea295c02f80c302f2114c0964179853207fc48d412d825a0b8c604811b11be093c46e412d91e6093c47d40c3856a010c1488333038e0754510848503a20a640908c4f05c6246c4b782030afe114c48788fb0aea31fa02fc2b500860a4419981210376071c0ea8a21090a012c0e8890d00be3174061405f856a010c148833300b217cc13a81d100be23e2061c0b9023623b202fc0c101920ad402182910666074414c87ed002a093c4b788fe80b30ad402182910666071c0ea8a21090a0744090805900be243415a804305220ccc0e881211216012c15a804305220ccc0e88121018623ca094c62d092a0c143be40c3856a010c148833303a207540908907056a010c14883350666) (ReplayFast.packedGroup 6 0x4c00681d501a60f140e1812b095e12dc1614307843e07bc1e28349077e0d1c1d9829305160c341858307019222b44388831095217cc21c885f11460b845524401868a0d242f8842287671d3410f43678d2e22b2179c1cd0fb9087e10f86910a490ba60fc87d685870b0c0e781d70fa10b0e0068011002620640e589b0843f149405b887f058619620f7c52503de087a161c1d70fd503261e383c5052a0c1c064424b868a0d243cf423f868e060a10fc6890d0622e20f7c05f0a4a00340f7823f037a092c73382e9043e22cc1a782c311210ba63418524858710940f8424b8d06226211fc6830d1a22aa0f7c0b70a4a1a0c44040b78a4a02dc330863e816f0c6c29280b70c4907264d988a0838f362443740b7816e22f4292834b06920d1c0e386230bde32944228d89116e172c153825303ee21bc3028515063e2bf412c82f51142201406d87250e16085431a853d0749071e05b805f0a4a22cc2e581bd1132179c1a78891074a10942848537108a22dc153825303ee1334108870d04961c2a0dec345001a0d2400982f30be223d40de82b7012d06f61a2834908ee07ba09dc347047902de34c8524815f105442a80b10ff9017e2928345015e04cc0e481bd0b160ba409d8601198e017c45e8643179a10740e3405f8a4a04ec02f8345015e0ba42c5868710ba0b9405b880501622f0205bc1c902760034161823f092d017e0578133039204ec17486010b16017c2928345110221446638643179a02c405b87f905e621d209ec40106cd04ee2df81c90bda0ba430480af02660f141dc834500260ecc14085850c7204bc314813b165204f4581462997822e840a08af28bd3100443c42e98b1607240578133001a004c17441bd8b1607240578133001a004c0de82e981ae0bcc06841bd80be0ba40de8881039202bc0998525068a180432342e9839202bc09983c5077217b431986e70caa0a041d941bd839202bc09983c507720d142f482f309120ba40578133001a162c00981c90bd20bcc06b834510ba06f444c45e98bd202bc09981c90b16003400980d10c020d14174c2e9198d18061e283b9068a0d2424485f108410ba605782e9068a323a2f4c0af0266162c006801301a20d14402885d01620b945e045cb8d321a84455458b9cce072229cc63d0a49072602f85250c4a046e02f85250236072412f85f90dce18f2190c1d30fb90726057813300be149400680130392035c2fb832108ea1a741a288790d16299453386d511050c860578133001a004c06b83018bee0b7e1a283490835072602f86f710a216fc292805f015e0b7c0e488830d1621e423a8875016e0d145e542df868a29a42d08a48839318cc3058133078a0ee41a280130b0a17dc43a8483016e0c645e0812b05be352443041c7913602dc42f411b815e04cc02f8525068a0034009887f0b1616fc23a88970236216c06b81bd85ca02dc5e0411b8a4a02bc02f887f0b1611d444b8345037a21b416d811b038e200c0598bc0838f17e4749411b82660034009811b01a506f62fc86390cad046e2c58133078a0d14009812f10da0b6c602811b105a06f419040af8602149434e81c90602071c05785250a7211e42c5c6a1115114e60e4805f0a1f189429244c586960d145c141c98602071c0578525039211e428784018d421a3c45641c9860202bc292869903910c8e35085ce8603100402f830110f622042928345068e189434b86830ad221e44418cb7063e21dc2628e6706451316006879d13b910060e380af00be149423c88790d1a1a6c441850f10fd0c060e380af00be149418084790bea195c43c863306cf1a34441430180be14944408345198e191464641c78602017c0e385bf11010c8e292800d06461c7c439854303e10c8e006872306ce07c429c887c86030d14292864706010c7e1a483470dfd0c062df83010c021492180c0af0b7e072211fc2c1068a0d241a38629047e109429c88a111220c8c45b424b8f16162c3d041ef8be2106a0e4c52506960d140068349002207240f586230bde217442284eb0a7a18fc6c4886f05b22bf431a806f158507261a2800d002622cc733885d03e20b040f788ab11ea22640e4880501aa29c20e4c425112217a414f8525068a0d241a381c9193e14e411f831f116e228412583670b4231520f7c6a10a49052e1a28cc6815f052c05741c78a4a0d14323414b80be2044292814b0d3a20720a5c05f102214940a586a11031052e02f881102962c643f88475102a004c00680d3068a399c538880c829714941e283b9068a00341a48013103e122434a881d05e6399c2f8809781a2108202fc525078a0ee419c814b039e025c186805f038e13145ef867b0cbd071e02f83390296073c057c525068a16fc323881e80bf0ce40a581c3039e004c1e2812b012e0c3400681d50a4a0d1419a82b301a21ccc02f84c50cf5025e19c814b039e0ee40eb81ef03aa14941e28345038e16fc5ef86930a4a0f1c0068011077e160c0578069012d071e19c814b039e004c1e281c3025600340ea8525068a071c323881f117a12dc34480d3060222e20e3c1cf0772075c1e285ca8297052c29283450e89052e19c87430396071c0db819d0296142429286590b7e058c23e8db50e8e22a442b87ff1056100444a47478d361faa200c0d9054a02d420047438a4a0d1434984650e86))))) (q (q (q (ReplayFast.packedGroup 6 0x29841a58347183615fc54e406980d2126a02fc40300b20d2c1a2800d0022004c3ea811b059203143f787e90afe017c33f86b30d6226c43f585dd0a22184c3d2878b1ba202343f385f503aa150427541d580b2004c00680110d6626c4164857f0fbe0fcc67b408d818a1fa402c82c90fde00441df83731dba1f5c13d830917f2199c034808c80bf0164292805f0d121fac6c685430a7e075208dc7d5080601641e38345001a00441df8013042a10942be82350a6a14ec0ea87df02361acc4d883f31971085623282b904ee0162109c20918da2f1c682420997622e9c64341cf85160cca061c3890ac101a624684910a1e1f8a02cc0590185019e3c585710f41016602c89c700d2019c10987ec818701a410a406d868a0d242ff841a80d3019c3ea87ed037a19fc02c806707660acc1e283b9001a004406183091c7607ac23b87e7045232ac2f087db05c618bc3e882c313862d6423781cf0fc21f4c03487cf0902116c1568adb0c962a4c10483b10f7d0166033806d0fd615dc3f687d900b214240de867f0b2a030c11487db0c5e32045ea45958aee019c06187d90fda0b8411487da8b1721f442c82e708e115de036821580ce1f5410a87ec8ac30e1455c45238bbe07b202cc06700b1140e2da88410a5622d224fc2690a45087e10f85b51081126e24a87d2884b0f1c0068011077e004c1a3820107fa15f21d9c7d504a61f72036c06700b2019c00681f1002214f403683b280cf1fb4212806683fb33240fe442583ce11da11dc00d0022004c2b4823a84f30d2c1a4825f159909a6212857680cf079c3f681bd00ce0d2c1a3826904f208d469f86b885fb182430586b884f31f743f387e90bc234dc3c486c905fa078c3ec426980ce07ec1a28269170a00dc62f8cd10b2e32f2134c0670fda07ec1a583470fce09a424d850284d317842b681bd078e003400883bf002615f43f486ab0d5a142c69b87eb13621e3439682790f4e09a224dc223076511de2b487e683fb1bec28585111161067e31880f19a4e2bba035c4990cf1019e1df83c700ce160c06287ed0fde1f5c3f48cd90f8e1e3c0cf406780ce0c3405b867301e21aa43f6806b0fb903c6305806705160d2c1a4830d016e19b42ea86710fda03c43eb40678fda06f403386ad0d56004400680130fae26c43f584770bb206f433f83c706960efc1a3856d0b0207f428185090a7614d430987df0fce1eb41f985690f3216b223bc5d9037a19fc06287e90a22184c3d2878b033f27b40f387e6818b0d2c1a385b280cf1fb40de83c7001a00441df80130fba1f5c12880c500ce01ac11a86a90b021fa44d8857318de12e4642406b8fae094417b81bd0cfe0f1c1a583bf068e1fac2ec82ab00d616040fe85030a1214ec29a86150f2e11da035c2ab0bb206f433f867d0fb60b7432683250fce1cfc5b887a90fd2144430a4067868a1f741288a49037a182c1a5800d06920044246866f0cd6175407886a9093e126c3f587d30fc6019c1d982ab033e037403587df0fa215842948db90fc103163eb87dd04a229243f681bd0c160d2c1a480c50cde19ac2ea80f1098e30b2078c7dd04a206f41e283b9001a004400986c1136208d42f887e909021f842b9845b18fd03163eb87dd04a20bdc0de83bf078e031436082350b0219f43ed82dd189d03160de867f0d521fac2ec82ab0656031439f40678c160d140088013068e0e841d1858b043a019c24f849b01e1162e1a283470d82150c1d040ed878a0d241df8347086210d407684a883db0a940f684fa8a1f0d241a380ed087113361588616892f17942ec885a8917003400880130fba26c40d687ce859718bc17a82dd059502de05b81bd110107be0de81ef117911de28481bd0cfe0d2c1a387e70a8a15a4283856d0b5d08563f589f50a561e946e88477042a01341d94477837a19fc1a5834704f607d40fb84770fae1fa43f78c1b0ada3b32109c21307670d141a383a30fbe002c1d942138a121f540068011009a01b429e85370fce1fa42f085691d76084a23bc34b068e07d40fb87d71a7e1fa21bec1bd0cfe223c431885305c20df2236c493114508561578214884b0b9c16e884e882b0a9c20a873f082610944368215842a369c4fa4413854e104a212c2a704f607dc23882dd10d510563d4870f13ea08540fb88b488270bd416e8470881b14240de867f06960d1c60d85310ada222c2068662876708f456443ad85ea0b74192421f8a56087a181c3030b610e461c2848a81930c34064413d895e04f21bac52b06e90d9e186827684c70adc13142a38546370a190c34d07210436171810c80930fa402442c9861a0b220dec6410379021e00b8086860f006c23642a1888a0eb211ac34b068e244a10fc34b068e14242da85031169070e01b809a837b06f40e1833883ab1f9c3ef834f0fc102e60de82bd038607bc29280b906cd06f605b8525043e143c05b81d510a2179429281bd10e60e94212853d0a1214dc41b887b10fa0a840fb8569099a1c342ca878c837b02dc0f78883063e21dc0de887500be0d3c43d86230bde1c8c41b8afd05421fe4027823485e705d45f941d59cce143a0e1c0b70a4a070c0ea821f8d2e21e20eac0b703860bcc0e180b7043e06f443a83c50772204424484610642204443a800d00261fe406984128387087c1e283b9060e06f40e78489039e) (ReplayFast.packedGroup 6 0x17741018884827b0c6c33f86110c8227d417e86b90f62367420988630c7609e442982e708a903c61a283490bf608aa034c81d05ca216a02ec50906960d1c2e285f503fa085202cc0690a4a017402c87dd01e21a743f581378bda1b9c14089ae81e301a4292805d0fba1a3c3f7406980d201641e3834b06920efc33f86a503b204dc276857d033e0aac078825f0bf204f43f7857f05f629542ea862b0cc61f1c3d4815b03d904f6078805d027903c603480590d4a1fbc0cf813709da076403480590d4a19fc17d816703ba18c43ec857f0a2203c20b3c19f026e19fc0b387d9039e1f1c3d4851115dd073e0ec82fb033e04dc276806900b21a9433f857f0fb614443318aef0b6e1e943c584ef04520ba20b3c1d9033e19fc3ec82d902ce1e120cfc06900b21abc3f5413780d2016435781370fd504e612f85f90ba904de09b87e90272067c0ec806900b21a9433f87ef0fb21f5417d8aef140e1eb4297871104520dd43eb419f8272067c03480590d4a0f1c1df80c50b060764114852f189d067e0ec806900b21a9433f805d076603140ee87ef0fb215b417a819e827b078c1d9413980d2016435281d90c1a17e41a5834904be175431c81cf0c5619fc1a381390f4a37443f785bb0cc624443eb413980b218342fc834b0692097c2ea865103b20aac33f83450c2a17746b987e0826f01a402c86a50a1202343f4406980ba1f740068011002626c409b806900b204f423e87e106960d2429286530ca2077c3ec829f02720b643ed8261024a36242ea87d30fde183c30487e3060a1faa09cc05900d219443298138827b01a402c83c507721f4424185f7027a149432881df0fb20b9409cc1391956320452441df80b201a4328865300ba0d2c1a4825f0baa0a2405e82630916099c23e81df147d099e3808163147d098e1e283b90ab236ea0f6c1eb0fcd01ae64e806b0651032e16c8785193a01ae655873b0b1a276a034c05d0fba2864035813d0196067403481dd00b21f6c31c812515f61dd43e985ed0fce0be422987ea83bb1f6c11482510fad01a616c81dd00b21974319813d00b201ac16c80cb033a0034008801313621fbc03487d90abe15640f181eb0f8e1f343e787d50fce1c3c6ce82a90a4214020e7c2fb05ea21c20b3c73d13a9052619188790d3621fa065c0cb027b04dc3f24119827a17a2065c0cb029201641a583490232098431c83190ba9046608c805d149200bc51e8b9f1939046602e8525023e01ac0a487e502d602b40b3811900b20f1c1a583490dce1754315822d00ba0d2c1a381cf1106218417f82cf0e4e1f14331856d0ae2306c43e41cf8fb60bd4167872f0e4e1c743e281cf0fb20a7c16c8266839f017402c855903c6122c3f783b3185e12d433240cb8292017402c8611039e14940658a3d0dce1afa0e7c6110d36073a065c05900d6017424582770ab21f943ee867f00b20aac0d287e10fb2032c3e985dd0f4e049438d87db05b209ac056816a829301642f681490fd61f94292805d0d3e1f720a4c06b0292077602c85f90fb1052602c816b0bda1fac056867f0bae07b2035c05d00b20034009806b03be077433f82630bae17dc2f685f91cf605243f88815103a203405a81ec84c7077402e806b0916077c51e8059078a0efc37387e50fa21fbc13180691c0e2902131c34b0692108c2ea41dd8fca04dc29241d980ba1f720e7c05d0b9e21e20adc5db0a1a185209bc05d0d421f72035c05d00b20f140068011002601ac08c8c111cd61f743e889b1035604dc3ec829f05ca04e42eb85f702b61f8209cc013001a00444d88059078a0d2c1a483bf0dce17543f78e0700d232a209bc013001a00444d88059078a0d2c1a483bf144217e43f086e70baa11743f78e0700d22a42035c06b00ba016400680110026077473c87db0fba1f444d882db060227143f0406b82721f4202fc00d0026205406984b680bb017c02c800d0022004c3f081cf033a01745108db505660d9c3e780ad0fde01ac13183350fd61acc4d8806908a203b43f1406b80b2017415983670fde36d402f87e11442073c16487d1078a0d241df834705260c2c052874103b21f4c21c847500d61f8a02ec05900be1f842fb800d0022004c16f8475136201742328283026d0176009800d0022016402f87e10bee073c16f8475136211643ec819d0cfe1a9c3f7806900ba09ea232c05900be1f842fb8525066a0a0415e86e70fd61a2c3f741cf80b2017c3f085f705921f441a583490672108c23285d50502073a232c289052a0cca211c3c5002618e4328812f02710ec634686891151080e1a2834904050c6630487ea84ef031c2fb82768593016402f834506921f842fb847d083509ee02c852509f61ac43f54277868a0d2423e8422842b0d2c1a485030ab6183404685f51b15046e344869b115902361a58347084a13fa02fc059069600341a4801100260234292811b0c1618cc186805f1362075434d85d50bda1faa02fc05902360c643e98ca10fc60374186808d0cf61234319860b00be081c1a5834903aa17542fa85ed0ab62bd43f541d585020cd208dc08d0a4a01643f7868913d61faa046c05f040e01641a5800d0692004400986a70d661ac43f789b10fd614ac15785dd00d2302c3e087d70fb6098431c808d0d9e1752046c7ef0026003400889b100d20f1c1e283bf1c0e)) (q (ReplayFast.packedGroup 6 0x176430a87a50e56313c12888470452032a070c1bd0cfe0aac2ec861501c2079c41940e18f6236743d2871306960d1c1298413109e08a442381f505ee08dc69d856d09fe162a065c2cb109d03160f5885c811720541a7881a80d701bc11e4067847e0172030c5f50dcd0176033887300c2222402c83c7077e1a84292805d11261afc17d806b04a6094441c8849046a067c11481e30afa218c429808b0c62077414f88270cc606944eb406b80c2222403388730d42149402e86bd0d7e17b444982fb023e0d2c00683490022004c52485d50c5618e432888630196214c13980ad018a222c070806b03ba0b6c41c8115054e14844e58901065609f437a87fa81c300340088013035606b408a89010ff503160b38c4e80bb03140338061111221cc350852500ba1b04448834b068a0d2407081e70bde13ac41c8d890a1214c41538863111a0eb40fb89c10e7d0386445805d112215a463b80c580ba03140338061111221cc35085250d82224408f834b0692094c1288839109208d40f38317111a222c2b4850b006e2fe433485d50c3a347a062c06710e6224452482531072079c445856915150176062806710e6018444486a10a4a1a8c44782ab001a004400986e70bea17e402e888b10a62bbc3d88d9d01c2218c114884904a211ac6a182e5104e049408a40e185b2065a062c0611112019c43986a10a4a1a8c447825f04c22924429886304a60b6441c8127032d019e030888900ce031418686a703aa0382062c06711260184444868d0a4a1ac444783c7077e043409688490b0615d41278839024e03140f1888d10a607e457787a50f16374427785b70b7504b6033806111121a3429286b1111e067c09e819f00ce0184444868d0a4a1ac402c800d002204b2086c06711260184444868d0a4a1ac402c800d002204340cf815b025b1a0401b8505025a01bc198809a833f0d2c1a3856d0ae2306c446415b8d1a1494358888f027b049c15c812d8612223c02c850506661fec0df82b10c36209c3d284951ba21d52086c06711260184444868d0a4a1ac41df8603078e21242c1857518de294c01b8c8b16fe2e9c0868207018a1514269832f04462b02086c88f00b20d1c41c82a103ea0abc1428291066613f41ba81bf0ff61c2c096882681c31a9c37385250bda1a6c447406780ce22440de86ab111e1764186867f00b2003400884fd0ff613343d2872b01c2039619982b9033d038602c83c5001a004400981bf0396209c08a812b021a352443140c1809a0272046c4fd00b1019e03083c5077e03b4251888700ce2234449888909220f1c1df857d0ae2346a033c893111203b44438491078a0efc251889100ce0234298888b0ad23462033c8910d6e06f2030c0670182223c03088930d12149409e82ab05620a9443987fb10a61acc12580431122221407280e1110e0b34413413d911e224c3448525024e016409e887303ae1acc15c88910bb218543d28dd119b221241848332827b223c44986890a4a049c18d86b902b61e943d8878b0e56367409e81d903ba218c31c8893078e003400883bf00260b9408a847904521dd42c18849111603141b9888c83bb0b640ecc1e310a504f617d8689064a0944424822907fe218a093c34b068e14242888cc91119018603380c1111e04f4356887300b20f1c1a583bf068e049c03081d9199235e444681fb0a22160442482510ae632220ecc0670182223c09e86a511221ab4439867f03ce223c2ec82ab0a1218543d6879903b1049e060888f00ce04f4356887305561a9444885d90cfe1fec0ee888503be142430a87ad0f32049c0ecc88b0ad20762093c0c1111e019c09e86a5112217643568873055619fc28486150f6236743d387370f4a1cac257834b069217ec6c488630c5e0b7432782f51baa049c23181eb06f9077e44885d906960d141a38cc9111a144430a87ad0eb2077c6be888a83bf0d1c1a58cc9111a15a469b41dd8ff621cc448867f111e284c3d687a70f321c6c765885303d2222c2b481d90a3a347a0ecc34b068e14242a28d3f018a21242b682510b5d04f602c85250d3a21cc0eb82b91b35030606088930d5206f409b88908183019c16080c111221abc6ad40c1877e0f1c03382350cc215f4446857103ce222c2b48d2080cf20e4033888f018222440de867f0d6a1aa44398893054e094c17d813d011a22342b8851503ee24a4766413d907203044488067111e06f435a88730d52224c31682fb0c3a04f4429850904a619fc25783c7077e0d1c0f5888b0a9215a42068583109215d41818b6117da33aa09ec2a7037a19fc1a283490bca0b9c23885130e7e116438e841b04d6102444240c180ce223c02c83c70d5e149409b88930d1e21cc0eb82bd01820c441164067907201640068611027a153c44581d91122019c292869d0d1221cc44981d7061a35940f840678cfe1a9450d8893011a1e94033888c83b3222c29581bd0ad20764356887304a6321a0ecc893011a109444685711a5504f609e80590a4a06f434e8689112221cc44985f503ae0c343738281067504f609e8873039f01640eb804a833f01bc04e413d8cfe20e4157852b06960d241298a49027a22442fa86a511260bec0ad87b11b3a0c940cf85d50ca2059e0b381eb10a5067e1e383bf0c1a29842228aa30ae222320b3c5f505b22bec431415b8c2a) (q (ReplayFast.packedGroup 6 0x16400680130a4a030405e80d3039a0ce431e40c18a4a01a41c08097056618f2035c013021a003410180d31b6a17e41a483470d5e21fc0358877086a0a1c13a406b8ff2036c408867f00b221d42ee80b3172a0eac0ce80c080d301a423c8059011604340068013060203541764069811604341a2800d00260d1c096806901a201ac31c8c27102a203440887f10bd604e414f82a3016a1c843638731009a03dc07d8807044a205a035c069033e003400980d100d6149432884b680d701ac1a2808b002600340688c27015e04b404b8bb5068a309c05783c7077e18f42c983a50a6e15f45df406b868a004c00680d1184e02bc034819f00d6035c29280af0b422f7206bc65111ca2f62035c345002600340688c27015e01a40cf85ab0b4614943288ba9195605145f54069811601641a2800d002601a4524806b01a2309c06b80af07a2288a06bc013001a034440a880d0fe20f4405a8a2280d7018c0e98b6a80d304b404b81370a7204dc0cf812d012e022c02c83c7001a0efc009867f00d62984212857d0b0a142429d85d70bee194c06b873100c601a425b811e80d704dc0458345001a004c1a3806b05320a442c285f70bea194c06b83a3033e022c01b805900ca19fc0d684b7134a065a035c34701160d141d1834b068e141c09b81b900260034045805900c603442fa8585024e0a5430780650cfe04dc0d5812d012e1dd401b81a100d6059c64e8a630b1a32aa0dcc1ad011506ae0cf809701160f1c1a583bf068e098409b81ab0b06383414a82910b0a141c2fa81ad80b20d141a383a1074601942a341ab861e38320d0c0590382194c26185190b09067e0098059078a04ac0e0813a832f156c406881d1012202c5778da706e904de30485ed0b0904b602c81d70785025e02c8a4300b2025c319833d0266182c030808b001a004c1a3806300ca00dc06a812d0dce280453a8a6b142a0e44512412d8c1618cc030800d0259025e09b860b0c6601840458059068a00341a380970bea2cdc1d14151815e2f0c0a88be080d30134006801301ae313c03489a7032e02bc5db4197899e20220b3c139101a0b6c427413985ca0b64407406980d221fa04bc6a50c1618cc030808b078a0ee41a2800d0692004c32e8483021a025a09bc08b00b20494032860b0c6601840068657025b17d40f841258e62022a086c05902070d141a380630745022e045805d068e08f4021800d0022040c03782c10bda088c31341038276010c02e8059078a0d241df8347163206e408184a9086a0432045c043026e019e09d8059001a0044096808b038a019c037408b80ba0d1c0c1812d001a00446978043011604ec096810504e5022e09d8059025a010c02e83c5077e004c1a3808b020a06e40e989b30c0204ac2528247096e04e2045c05d068e060c0068011025a01bc021801301a21804200805d068e14fc04580af0249056e41e883b0926208a0a4c88104a6211209ec5a318c104ee02580588273205c40c8493100d04b609d805c824b0bbc5eb411f9012094c40840c585160322058c5dd04a6149a035c87f10ea21dc4418825134e0c12021c04300d6045405881e7024901ae058834b018a17d41a281e709d6010c02c83c7001a00441df8347006e01ac15085830a0a372a035c05900ba00340088347052213f403540c5818a010c02c83c70d721adc0eb811f07161b6208fc0590086031435c86b70272047c0eb800d00220d1c2a6812d00de0a843bd809a82730a141488bce825b01641e3834b077e0d1c2828e330b06086208fc043018a02c402e811f03ce016435c86b703ae0f1c006801100de14143828e32824f0d1476340c381863182062c0430a4a046c02c80c50c79049602c800d0022012c1fb8a428243007c73e411f868e076a058c0b100b9046e1d8811b117504560a486bf0a49043612380e581ca22b4236883081cb039441584911051039624a84991139019e111806681c322f44508499105d010e02e804301630d1c0c1823d0446153a051c345068e028a030c34b069204e2021c04319d20182021c05d008602c4070862506960d2408688b9110214a415280e515de0b6417287a50f6221bc40f87130dde367431d8d8904523b142fd884d105e226412882f70656068440281150af6072208ac48d02e619f42b68238821b0384132805900220efc07282e705d609a4408863b04523b140e68093013103961a38c9d070a325a070c05901971ab4062c1d7067102c6021805d0cb2149436080c511560fcc186826500b2003400984fd100a032c40f80d101622f5a065c05909fa0034008810c818b196429286c1061a010c02e8059001a004406288a90a522bbc3d3871b09fa1ffc06582eb05860392065c4d3068e3274215838502422caa062c05d07e6196429286c1061a010c02c800d0022327417582e109fa0314086880e818b0ee464e86590a4a1b0402e834b068a0d241a3863b1b123b3c2fd891f19de1924051404380ba03140de867f01960c343568043092e215c42d83f30a52184c3d78781037a19fc02c800d002213f43fa80e1101a04360e580e481c3117c0d484c0808703140de80cb0c1609e433485fd00ba0d2c1a2800d00220d1c0f484eb05420a5c021806a8197032c0f58850819707ac42d81eb00ba14a4062834b0692038406585a504d1032e0de867f0556) (ReplayFast.packedGroup 6 0x151c69f804310f622cc458883f109609342ec81f500be36a2021c04d0ad2018c010854709da010c030805b016e1b04257838300da33d404b8035013700dc5cb409787a61d3c361836c80db0d1c671405f868e010c1a28216809b0d1c1a5806100b602dc35c80630042151c69f8509108a22e40a4884d0bb60922010c34b004217ec1a480971b120d1421080ad00c61424030805b016e19fc1a38067021a0e8c2a0853d0a66013436080f1063e026c03680af108620ec02f87f280db018402d80b70cfe01b443f40af84a6105204dc05b00c2220442288a1116e0524402881f03ee069c253409780c6018402d80b70d7214f4033402183d60082049c1cd09950086030805b016e0bf403180670a8214cc29e86c10d72043418f82c5004208a41898261078e00441df80130b02081437c867c8043004c0308067021a003406a808b193a022c030806700c2016c05b80630a7a1b0425786b907060bf42698cab01261d7c3a48353004228741bb858d1791024e030805b016e0d1c2c683f50e9e0f5419b8c9a8117016c030849e80db176443b83ab0ff1018e0308345068e0e84033405f8bb20eaa02dc06100c606f40e7806d0d6e0c3402d8059078a0ee41a2800d0026017c0588487083a13f4068406d839e016c0308059078a0ee41a283490be20af4062841b090e072c1994063839e016c030800d00c622e42f882bd00d627fc313805f146901ae030806680c7018402d81cf1156184402186590a4a1adc02f885d054a177c308805906960d141a48347074204341d18509100a01340328aef108a1eb43d787110d8e18dc417806311420eac05684210bf6151c69f83751099018e1a48347094210c202fc3c50772270c243806c80b7016406080cb012e017c28480c1061a182c03083c50cb2018c035809301a6026c12f82b30116226444b88950ffa20542ec861303521e9c3d787370f02016c25f8865091a18ec33e8e0d066605ec4da408b8182017c04b8061078a0ee424086590a4a01ac186808b0126034c04d8be10a12102c057881f103a147c26d881b0bfa3692057c6590166200c28f88050f4e1cdc401852506960d242f184db1002016c2fe8d890fed026e04980c1061a01ac0458061078a0ee4240809b016a310c5f08151015e205205ac30d01160f141dc848100b2004c0df812b1a9203645f080af815e1fc405a880c813701841e283b90902329a049c0c1061a01ac0458061078a0ee42408059039605aa046cd1318e2168c677408b80b2003400980bd01d901ae060830d0119018e04b804300b200441df806b03a2018c6bb8093013501ae04b8061078a0ee4240804300be030418680d701ee03b471d816b00c20f141dc8481011601ac05c88ab100a06a440f406b97c202bc40f88150fe208ec4068541016a01ac5dc40f7878a01641e3801301ed035e1e280c100b20f1c00980d701ef072c0df812b1cad036644c881505c6219206bc09700860e0c060830d01da01841e283b90902039456f8b50812f26b4060405f80be03041868061078a0ee4006801100260d1c4d683391c660ccc33f86ad01da0a1415982b909020ff410f816b13e6205440e87f1012e2032069c0b91132207c22e88aa81731344342881480bf01640e583c5002606fc095800d03a2034c03083b903ae12040ce80c1063602e425b805f0b320b0c71c881f0fe2207449e845b0a4a036450980d709b6131440d40b980b2072c1e28013037e04ac6a4800d03a2034c0eb86ab04e602e41e2801302560ee42408899103e21bc455882f1b622172076c00d002638ec06a40e58ede2f92060c1cf00c2019c02c81030181035e40e87f1102a27dc40640c180c207bc1e283b90902030435b40c9850e391a060c06103de0d140068013068e032406a80c101ae18741d040d780c20af4062833281830c6c02c83c50026072c0df812b096e017c1618e3901821fc2064c059001a004c13980d303960af40068013088e03542f980c9066503064108129103d02f60e580d2812f02d4291408b8026003406a85cd175a02bc40a406990f2094c41e4061812e01a405e806102321492030c08b068a0d1c1d0808b012e01a405e811500b201843988065001a17b407b8cd5026e194450c803702660f1c1e2833f077e14dc076857d0946030407d8b50818301a41e28097077e03b4251834701ae03040728cde81f72d3459f8b5315c62d2c03b871681af01a41e28097077e02f408a80ed0946018401b80d702660f1c00f80810dae0304371822d01ca08bc67d8b9281ef0d2c1a2853d09d5035e1308639026d03060308059036a012a05ec061016301640e5804a80d72024127880a80c304ec034808b068a00341a4801300d61c042fb810d0162182421080d100c2194473340b180d601a438081250bee100c04b83470162046c29286510b0a29b4501852d14f102c61a2834902f21082035c069012e01ac02c83c500263044097812b0c7206fc09b811480d7022c04b8069033a0164521806b0a3612da035c05900c6019402687f110120ab440c8821060203b440a88170922036c07e8d970f0d01a604583c5068a00340098347021a01a42fc82030702078c05e867f0182034c13a828903d601842ad86390ca204bc1d1804d00d6017c25b881d01622022060c059039a012a05ec06901160e04101810d012e)))) (q (q (ReplayFast.packedGroup 6 0x54c6464091812200ac624859b01d502460098c490122034c5d9810b82a6313a009cc49016a0d6400940f98c8a1eaa069c5a3005502d601585a318ae0246069802a8027004c015cc770b2e00aa01ecebd0b0500ae690803d0182312404880b5195605040a6805f0056308205acc4917ca054c6554091807a312465581591a2500f663b8c4901222a2c060807f0dae1b8c67d85a9045e03e468f84e7073e088c26f80c30eae02d4107803d0076372413785c705a6383a07cc76709ce0e7c11180c3041e09cc2a7409198ee02445ce80390182030c5d8409181820244196876681232a2c0608c49195603e404880c300722e5a07cccab0eca0564093409198922a2c01283d300fe1b7c36e8c930e321c1c3af85a91a4a2a845cd80390216017c75784bd070603e4048412797322a54085412582b231c2060ccc70182026c28480eb189103060608cc5018216a462b40c19892030407585a918ed047e0ac8c4e8183047c0608cce812306740d8831d02da024412a411f8b52011a08dc3cd005a0152058c0a50161039e01c8025196600540738e288233115c72d408988820222057c0af086d045e26384a4822b0e7c3dc41138b220822086c4c9079a057c2278ebf090e103c32884dd0ba901a6371875100d23a92081c14f00ea1b5c36e8ab30eee063a008c017071a00d403a83431c16004436b8c930c0a001c043404d829e1924234804d083d02c6058819881f70d0c07d40fd891e0ed207dc3b50ea215ba07cc20704a606cc03740f7936a29f469940f1815201ca077c1590ced03b6258843d003a05546e386190aca1b5a050c0a106e102ce01a86e30ea235640598ea4809b134c02640e18ebe324c70540d98962377202ac3f100aa03641d440df85aa02fa06ccb0709be139c1e08362808f011c5be40d781b603e4378878b0dde1d4a06ac5a90b362afa069c0370b462dda068caab006e2ada067c03716ed032e2c685a318f103161f789fa818700942738223073e030a048c22f0121030e3ab806f144207c2060c037173502fe6128cfa817b1814303836881770fb453d8e0681730e7c38a87570a920edc208841909e20daa05bc64903fd02d630686090a9502ce0b6822f08e5003600684b28163003470240af801a03ba051c00d1c39025e0068d5c81270034761408b801a34b200ac00d002901b60068027073e139c111806b00e21d5c10780cd056a037a035c39f1a1501560068b07079a0fc41af835d09c201540d183ca80d3124c77440678962105a032c44b081e174202fc05f1859018e2248e2080c3054c6c3405f8b46311a02ec1590dc1016e0ae8a56800f096c12e800680b305d41f181431d0d013620187568087304c5eb8b8d19e239bc59f4003817e000c05d401196160e1c705400d801a0d1465c8011001a0d140094021829a01fa009c5a318ad00460a5800d80b20184006801100ca019a008c0610e62019a006c05b00c202dc00986bd0022003403180430c3a0ee417e83c5068e00dc54585850cd600842408ce31a2634645cb8cf509621baa010c34b00c2016c05b8063008618741a480130d7a362400683b9078a0d1420d8421019e022c6554013868e003467184af002200dc67a86eb172d0046006806300c2016c05b80430c3a0d2c1a480130d7a36240108011108a20d416e8caa804301740268013001a016c43c84931a31004602e804d002601ac1c18011001a016c010806915be124c5af4021854e017406e804d0696018402d80b700c6010c30e834900261af46c4806b0a6e003417e867f14921614315805f04b2024c16e8021075a17844f7402185f20084030805b016e19fc452806d115d024e17c806100b602dc33f88b7115601b60d2811680bf0be406e806100b602dc33f886910d606942498a99022d0176031806100b602dc0218349068e0134218834b0c3a004c35e8d89004221dc450883b113e219c12982f9054e1932026c05b00c202dc00986bd02da018c021861d05fa0f141a483bf068e12943358435051e1612009c06100b602dc02186a9002205b400680630c3a0f141a28349077e013421384ad1a32126444d841b09920172008c011002601362578347001a338c051803719ea2e5c089874e802700442018061078a0ee4240805b016e1af400680630086187417e8349068e344c54585850cd610c4450845b113900460b6800d00c6018402d80b70086187433f83c506960d241df8013084e0374544801100d61af425285371b123464098815b0926308443c8069114e05c40bb81168023004422c842702da0034030805b016e010c02c83c5077e1aa42568d1909320384230809310410046213840302da0034030805b016e010c02c83c5077e004402686a9095a073402ec037188e34640b98b96809b003403083b9078a120468940118806003403083b9078a1224689400d801a01840868066801b01640308349068e018c02d80b70086003421a861d05fa0a3c2c284310cd61af4263804a801b0184031805b016e010c30e8509002222044228149100a2284153860701b600341088711009a291c13f404d86960d2417d82f5038e22f2006c05b00c20524422804300c607dc45b8537001900462b4802100b621ec41f8253001a0e0c3628b1c801b0034008834700ba01bc061404380c61424010806100b602dc1a583470d72) (q (ReplayFast.packedGroup 6 0x119c2038405171a048401a8ea50462124c1b886050f2900ae27a86d7170e2f4c2d3802b181d036e59f8cef01b2033404a8037068201d427a86d71c56036c070c43d15662e243ad40db8ac608f436240d9808232e204ac5a3012a010c04fced918a502760aa8b4f0812159a04ac0430082033404a8b3f013e01f436b86e315a22e3462983e3153e355204ac041006e32e2020c09d012a010406bc00319c503463ae86e3188e2b645698b96818331046b4409d813a010404a8597073200b4273836101a6348204ec0410ece02562d1804199ea0104021406982b21db402e40438b3a33ca020c095019a01041cc84e70956034c021858f168d010e56880d11c161b5c371839918a60a343078433001235bc1178e691719010659f8095013a2b440208e0b0dae1bf42c78a7514f22c1c2738d7b19ee046c0214041812a02745688e0b0dba1ddc36b86df0e12334c03a84e7005a03341ed8cf914f229d4677843d15660f742a88cf7193a19240ac805d150e01042018b8d09560e0c03440418f760fc471480d7193a0b1c007864905e20104700409d812a033404e8c3909ce036451884cb018224742b48cef087a2cfc56880170d75036608780db0996030406c40db93f20e0c59f8ad11356334a06cc8c3017303d45684095967e163c06680d919ee0e7c27382230a9e04fc5f8802703ca399c1398095048602e206cc39f151e27e406c806d01ce026206cc58f19fa03644d08c3e81b31b743bb86d700ea30fc66d85c119f9010e67c8a790086043467b40d78ef609145fa8e290cd2398c16b40d5804e00fc1cd8e231d2a1b346b440d3873213cc1f48a270a2d03461cc8ace819b31cc68c85a319e1028e00080a281970e7454040c383e6382a04fc017003e2b1a045c8f109c6027a020c21b0082022a060c48d02ad02d61ab81ae813f093c47e409584e60adc0828ae0812305040a98ba2811f2c6c08f8c62804300842e48b6e810f00941998e33180100560748014810b2fdc0cd84a1040102061cb8c7480e331ec25d8c7080d713e42be4067808a023c731809c80c3382c73286d7049e03fa02ac3d9002e0e4c06c4051860e15aa026ccf1171a001460940399db231d2019cb6916f22d8c04f8c4e805700940828b7502ba23340bf81008047008c2bc402182e60bca00eca791589004604281ba8007004400e800306ca28c401540119892013401085a30066142400880390196008201cc021003a00ac2d1800306ca29245bb8a4b023500ce0198c490042168c0858c49009a00842d1867518e900ce624804d0042168c1c78bba805700842d1802b18e10086624804d004200740018365007228c4019802b18f900ce01c802b003a000c1b285a900a2139c6bd8c35005600e400e83651892000c02685a9006601465188d24807331dc01c8cc0806700cc705403980a22a2c015801d00060d940168c7d16fa294401c4051951600ac026801d000631241b28767195601440308033803a139c545802b18920134019838d005a000c1b286db0da237fc1038bf1011a00e45cb4051805a2fac5b38a2b007100ae624804d00aa312426a8051009a330401540519892013402880558b46047c0154051809a312402880218042382a028c067015a15b462480550a121354026838d07a6312475a80170066361c01586d70db603843a886d115d23ba43698dff00a207dc10580d680ab019c5458365009a0e341e98c491d6a017c00e800300d6050c5cb876714a20154601406b809a312433a8d1e80cf01341c683d318923ad402f8be51b8e019c20b86d709761d4436984ed172e348c30f8d18809b000c026800315b1015672d811907761da41fd84e9153501362d18aba80730f3402a401d989200747058c49003a03042d1801700660e3403a83d306861b5c36d8c930ea21b443af8ee90da637fc028858d0b360fd415681f701b60844385878b0dde13bc2dc855501fa10a2010cc49002e00cc1c6807507a60d0c36b86db19261b8c3a880070da233ec05e86d31bfe093c28a8086803b0084624801d01d6000c06a402b9892005c019838d00ea0f4c33a8d870dae1b6c64987510da21d7c77486d31bfe014457481f7055a036c108870b0f161bbc21485b9087e03ec277402180062b2200ec003003a168c068401d800600dc55640138042324c3af86dd0eee12f475783830099000e62480d3024e004c1968003024a313a001c013024e139c38a83bd04460cb400180d3005631240f28265189e01fc36f86d70e121b8c67d822f045a0b1c178864918e1004e00181270a12034c62480eb18ad000e093822301a6000c05a8013073e139c3ab8223018600e41078099019a01c2009c09516ed000e06980031892042c0944003802600ac62483d301a6049c196839f0446139c38a8757076e0eec0818035000604a400e80810dae1d440488c71189200741e980351d0e05b403a80ed0b3e31cc08b8c7a8007040c0418013024e0e7c27387570806088c624809900fe04a403580710db6083c07986ed04ca000a081c013024e034c081811516ed040e093801309ce1c541dd83b7073e1d5c111832d01a600ac624805f00fe167c63d858d011a2ddc63c854f020600e4310832718e637ec5f18e968253034c5db412781a600ac059c59b18e902861e480b28123109c19380a0802702440098c491796) (ReplayFast.packedGroup 6 0xdc1c9834d009e2cf40998021008d00960198c4f002e290c26480370036292401286530ca201041f6873900c619bc0c080bb02da0144033800316362dcc0488031007101561f6842d09e61cd2028c739030a132405d866f03160fb43658163077a08040838bae804b1124264848509020ef40128040808f011c2c68b7e806700cc00b8b1d18e20e4c01b8c2d08762dda019cb1d18e200cc00b839300a2313a019cb1d006601c400b8c7100aa0f6406740558726287c113875f176e324c54b856b17f501460ac80551dc900ce014800d002e290c01b839300a200cc63e8bbd164900ce2c68393069a31e42e9818106a200cc0b4802080a3005c0ce834d015a2a5c0348c7d164a011c5278a4d00a2300a034c58d07ce31e4337855d0b3637dc63a4067885a01762ea8e3f00d500861ec801b07261d2c3a48761032a008200bc01718ad010e2c68c66802f005c021805c809b166c5bd404398ee0034026804280bb005c63b8003174e2d7463040598732034c5a44017802e31c2026c3cd0269003e307800e802f005c55d40458b26001200bc00d18ae005c02286f300810116020804507c2013202acdd900a9013602082450082343404083eb00ce01343af805595d201a2027cb270b1a2c92026c5c3189e324c7128d8716422bfc59284b10111005e524801700820fa458e804d16fa283c2cf8c7b0b362dec27980090afa19bc002404d80620f641f48a49185a3ad47598383072e1b5c1bc86e31ab208bc1aa8c74802f013c020804d163a2ddc00b803100d231dc2cd8c7509e62fec0a180390b3e05b45c88c7a809b123402a804d002e123401880590086300a027c041009e0174034c043190501760c0805798f6167c63b405580862df2027c48d008631da026c48d164a010e2cf80048083365463b40298cfe001200ec02918ee00a400e8040805301042d58028808331a467a85a1005100ee16380f88057000c633859b18c900a60158c7700560074014403987b23a1a015c02900de168c0144015802a0dea014cc69167e33e467a8c5319ea00140158e13193a06046698c13171a0504014402b9db2010a014c66f098e0f7c005807f02da1b5c05087b2804b1ce404981b708fe1c0a011c00319c9002e5c5807e800b00140008c76800b00040668005001631a462b800d16ba02ca007c60d06fd00360018c6080172c740078c68800b00040668037000a012c634800300162c3c56e8b1b097205cc3b18aa7007e166c591839d1a15002e2cd8c7509ea324c3af800b001a2db4555839314b9003627a86d70dc630b45698aba8017000c0658c60800b002c0008c7b019a003458e83d5006e0d0462784f50dae0074011815f000a2aac5b48ed30ac601e2002c00517f5008e52184f51926007c264803715762ddc010c39314fd00762cd800318c205f463a400d800231a2005c001019a002c006400f989e31c421e84b100d10036066800118d22c7462784f50dba324c3bb875f001a2ba4638400d87260fcc55e843d00b9002e634859b0b1a002c01c8c788017000c627808f1636318c00f80b6800301040008cc70b4601040008cb8800b113436b8a388003001404d80cd00820004002800b07aa09b456c801b16a200c403e8e650dae093c26c400b800201bc002c5a3000333d403a80cd0002002c01b81c3003a064c0108341001e00340028aa9003600c45698bdb0dca1ba464e85630e921c1c18e88e906a604740f3804f11b90076066802b0002002c0e1801d006e0e9c0e18c39193a305418e802301720dbc4604023889e00a40b080b0803b30e40b98b3b01721e4a007cb0501862aba006cab501862c4a005c0cd0056000403a8037009a00dc025800b004a058464e801d044630e40b9831d001e00341d38b5903320c54045400f84462374470824f0192351446f8e270452003c0b2401d993a012c00e803f187205cc18e8d09024623842ce8213072a021a005c00b00862b5c227822300aa0e9c0118be31c4e003c01d8e9c80470e9c05281990536008a02ac223089e35fc32d8c51001e029c7138111057608a4045401d8b3a0072026cb3f009a30e200ecc3b168616f466b400b8326008439488c4800333e401b8b8d019a00ac00e80010082290c59f83e30992007c03e86d719261b8c568858f01c639a4117800b14fe057c609400b801635c467b401d80020c8402a400199f2025401580cd167e00dc04f8b8d193a007c03e86d70dc611346698a7918a6304c0008ea509be037c272816d01e20072000c223030e00946698c5318263a9426f800103e2057c06f817b017e05b4168807301ee02a402b4095812a2cfc679803f04e216241c180c119ed02560c180559d062cfa015c0410056331c0158d13006e00ac02080cd012a015404e826d01a22ba204ec095005601be06b809d0ecd015604a802b00de00dc0668b9715b201545a8409d9db23302037c0cd012a00ac02080d7007e009425885a91a3e088c1ce8a8100de04140e981d1083a03944ec8253137102560158cf480eb00dc5c6402b8b462cfc67780d9012a03340158cd3006e2e3401a8c3d187100ae02080d9019a13d404a8341006e01d436b8e2b01c2036c21e84f50dba1ddc04e802b0aaa155c2a983af087a03a40348c9c81d313d436d874b09ae10f436e87770dae1d4437186df0e1232740ac864904ae))) (q (ReplayFast.packedGroup 5 0x11400e802f001a005400184f5028e1b7c2de812100161c24066822f02da1ce4707852500762862022c0131db200bc496859d001900162d08004808715740154041960e01942ea403f8052364a01cc099119d0006000807a806f00046094033800229e2017c00119e9009e0008cb8804b00045eb4023800233da010c00114e5005e0008a76802b0004669401380022b42007c001171900360008c68800730e4000c01700060074000804b0196003a001c0030ece0032007c00301ad00360018c768003000c0008cc68007168c001800d02fa005a001c5a3016500060008017003a000c0738017003a00bc0008015073600fc0248d69001e10b4217800304420082001c00300262e5a00ac0d70007005c00a8001003a039c00b801d00060054000803f0736003c6b48049005e0884216842f00430a744818d09031a02aa00ac5a3002e000c0008ed9009a004e00080170026005476c8767002631da00ac0d70027168c00b801d01061e8c04c8003002a0f6400b8001003a035463880170b46004a001c0030279005600b801d00bd000600a80030002339200ac0030042000600b801d00020f34013839b007e3a545378b31016a0cb404c83eb002a014a010c597008500060108001004500862c680d7000300cc0108025006e00046454037808a008601980251a2600cc0128c47006600946908037029e12f40198025007200840898017073600fc1f3837b085e37e4017800f09ee087414e8dfb056a139c0f24039802e0e6c01f83e706f610bc013802f001e02647118d99117e0afc0848ced0eae2c5c1dd80c7014a23442cb849d16fa05bc6014037806600945a84033803a005a012c5a307ae163400b85a3164e31fc61880138026313a010c191048234e200bc0250042168c00b40158f6a005464a80c4804b035c0128ad8801313cc004802b0009009601080170ece008400b8025198e2d440008e0b0dae1b8c1ad83e507320f9c1bc822f15160d546904025804200946638d0d172d00960108cc1002d0086010802480570fb475140218b462b64010802b0b462d44018839300c100ae01085a3013500062d58000804b2aec010c0570cfe001400b802108060e4c56f8b1c804300cc02087390892130c1f68e070cde018c00b80370042000c1c98025005610b452480390ca6194402e4039890a1adc35e82bd16b1009622484c307da381c33780630e722924012865300aa2c6c5b9818900bd009624286b70d7a18845ac40218cfe001400b8a43006e00cc524802508060084031844909920fb47038739031600e423d80a280730fe40c0866f07da1c0c35b83310be238fc042402186a2) (q (ReplayFast.packedGroup 4 0x8c2c7802e800300bc00680171b460034001801d0026382c36b86e3000216841f685250cde001a000c4df1b46000c00e80131c161b743bb86d70dc633a40198001005a0334014805901c6149400a80af006e037c50c804101de0232001c00d1b46000c00280130062382c36b86e31d1603341f685a10a4a19bc00b80078a4a33a4019855d0002002401e8014800b020c04c800d000201b400b4001804e00bc6d1801f000a004400e800d002601f410686d7125a1b8c279855d000200dc071800680030014279801d00260fa40008a97019a030c734816d045e002c02d40119b46007c001800d00fa1b5c3718011002f167449640118aba001476c84f300262b4c003c0cd00560062002c001015a009c00b8021002a0f7c002819d1b46007427a823d0022004a002c027002a000400180051b46007c744803709ea1b5c04b86e308860f3a002c003002a00d401380cd187a368a000c027005e00940028001125a083400640058002368c002800d000e005427985a10086149200cc5a10a49001e00d807d0db61b4436b87510dc600c403b83df02423a943b982330462037400d8341000e1d441c481bb186e2b7c05e801904160782002c0050019002e01f85868003004c01380251b46002c00e8003003a020c0a38001083a05ac01c400b9b46) (ReplayFast.packedGroup 1 0xc006802f0b421494002877b0001001633780288003003c01780010046163c0064003801a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok22216 : (runProg 6 (evenMask 217) (s22216,get4 s22216 0) p22216).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H3_R1_H2_R1_H2_R1.H3 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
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
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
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
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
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
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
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
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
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
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z733 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z740 := (m.upC 14 0 [12, 30, 46] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z754 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z760 := (m.upC 14 1 [15, 30, 46] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z770 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z852 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1006 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1009 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1012 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1156 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1188 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1189 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1258 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1269 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1270 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1331 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1360 := (m.pinC 26 0 (by decide))
  have Z1361 := (m.pinC 26 1 (by decide))
  have Z1363 := (m.upC 26 0 [27, 30] (by decide))
  have Z1364 := (m.upC 26 0 [27, 18] (by decide))
  have Z1371 := (m.upC 26 0 [30, 18] (by decide))
  have Z1374 := (m.upC 26 0 [18, 10] (by decide))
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
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1457 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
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
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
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
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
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
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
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
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1878 := (m.upC 36 0 [38, 32] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1881 := (m.upC 36 0 [38, 4] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1894 := (m.upC 36 1 [38, 32] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1899 := (m.upC 36 1 [32, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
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
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2162 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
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
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2438 := (m.upC 47 0 [46, 45, 63] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2443 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2449 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2558 := (m.upC 49 0 [53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2581 := (m.upC 49 1 [51, 57, 33] (by decide))
  have Z2582 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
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
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2708 := (m.upC 52 0 [53, 60, 36] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2861 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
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
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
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
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3281 := (m.upC 63 0 [59, 55, 47] (by decide))
  have Z3282 := (m.upC 63 0 [59, 55, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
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
  have Z3322 := (m.conC 2 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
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
  have Z3390 := (m.bitC 6 5 (by decide))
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
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3483 := (m.bitC 16 3 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z4000 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4024 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 49] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 50] [32] 0 1 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 49] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 49] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4264 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4268 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4284 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [19, 49] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [19, 50] [32] 0 1 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4372 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [22, 49] [32] 0 1 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4424 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [25, 50] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [28, 50] [32] 0 1 (by decide))
  have Z4504 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [31, 49] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [31, 50] [32] 0 1 (by decide))
  have Z4544 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 49] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 50] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [42, 49] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [47, 49] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [47, 50] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [49, 50] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [49, 59] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [49, 61] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [50, 59] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 61] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 49] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 50] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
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
  have Z4814 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 28, 50] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 62] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 50] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 42, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 47, 49] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 49, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 49] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 49] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 50] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 49, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 49] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [24] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [24] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [24] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 12] [24] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 43] [24] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 46] [24] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 53] [24] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [24] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [24] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 12] [24] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 12] [58] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 29] [58] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [24] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 43] [24] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 43] [58] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 45] [58] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 46] [24] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 46] [58] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 53] [24] 1 0 (by decide))
  have Z6122 := (m.poolC false [6, 23] [24] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 23] [58] 0 1 (by decide))
  have Z6126 := (m.poolC false [6, 29] [24] 1 0 (by decide))
  have Z6138 := (m.poolC false [6, 39] [24] 1 0 (by decide))
  have Z6142 := (m.poolC false [6, 43] [24] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 51] [24] 1 0 (by decide))
  have Z6158 := (m.poolC false [6, 53] [24] 1 0 (by decide))
  have Z6170 := (m.poolC false [9, 12] [24] 1 0 (by decide))
  have Z6190 := (m.poolC false [9, 29] [24] 1 0 (by decide))
  have Z6194 := (m.poolC false [9, 33] [24] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 34] [24] 1 0 (by decide))
  have Z6202 := (m.poolC false [9, 39] [24] 1 0 (by decide))
  have Z6206 := (m.poolC false [9, 43] [24] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 51] [24] 1 0 (by decide))
  have Z6222 := (m.poolC false [9, 53] [24] 1 0 (by decide))
  have Z6224 := (m.poolC false [9, 53] [58] 0 1 (by decide))
  have Z6250 := (m.poolC false [12, 29] [24] 1 0 (by decide))
  have Z6252 := (m.poolC false [12, 29] [58] 0 1 (by decide))
  have Z6258 := (m.poolC false [12, 34] [24] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 39] [24] 1 0 (by decide))
  have Z6266 := (m.poolC false [12, 43] [24] 1 0 (by decide))
  have Z6272 := (m.poolC false [12, 45] [58] 0 1 (by decide))
  have Z6278 := (m.poolC false [12, 51] [24] 1 0 (by decide))
  have Z6282 := (m.poolC false [12, 53] [24] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 39] [24] 1 0 (by decide))
  have Z6324 := (m.poolC false [15, 43] [58] 0 1 (by decide))
  have Z6332 := (m.poolC false [15, 46] [58] 0 1 (by decide))
  have Z6338 := (m.poolC false [15, 53] [24] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 39] [24] 1 0 (by decide))
  have Z6465 := (m.poolC false [23, 43] [24] 0 0 (by decide))
  have Z6466 := (m.poolC false [23, 43] [24] 1 0 (by decide))
  have Z6468 := (m.poolC false [23, 43] [58] 0 1 (by decide))
  have Z6481 := (m.poolC false [23, 53] [24] 0 0 (by decide))
  have Z6483 := (m.poolC false [23, 53] [58] 0 0 (by decide))
  have Z6484 := (m.poolC false [23, 53] [58] 0 1 (by decide))
  have Z6485 := (m.poolC false [23, 54] [24] 0 0 (by decide))
  have Z6488 := (m.poolC false [23, 54] [58] 0 1 (by decide))
  have Z6494 := (m.poolC false [29, 33] [24] 1 0 (by decide))
  have Z6510 := (m.poolC false [29, 45] [24] 1 0 (by decide))
  have Z6512 := (m.poolC false [29, 45] [58] 0 1 (by decide))
  have Z6514 := (m.poolC false [29, 46] [24] 1 0 (by decide))
  have Z6518 := (m.poolC false [29, 51] [24] 1 0 (by decide))
  have Z6522 := (m.poolC false [29, 53] [24] 1 0 (by decide))
  have Z6528 := (m.poolC false [29, 54] [58] 0 1 (by decide))
  have Z6542 := (m.poolC false [33, 43] [24] 1 0 (by decide))
  have Z6544 := (m.poolC false [33, 43] [58] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 53] [24] 1 0 (by decide))
  have Z6574 := (m.poolC false [34, 43] [24] 1 0 (by decide))
  have Z6576 := (m.poolC false [34, 43] [58] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 46] [24] 1 0 (by decide))
  have Z6590 := (m.poolC false [34, 53] [24] 1 0 (by decide))
  have Z6601 := (m.poolC false [39, 43] [24] 0 0 (by decide))
  have Z6602 := (m.poolC false [39, 43] [24] 1 0 (by decide))
  have Z6603 := (m.poolC false [39, 43] [58] 0 0 (by decide))
  have Z6604 := (m.poolC false [39, 43] [58] 0 1 (by decide))
  have Z6614 := (m.poolC false [39, 51] [24] 1 0 (by decide))
  have Z6618 := (m.poolC false [39, 53] [24] 1 0 (by decide))
  have Z6626 := (m.poolC false [39, 63] [24] 1 0 (by decide))
  have Z6630 := (m.poolC false [43, 45] [24] 1 0 (by decide))
  have Z6632 := (m.poolC false [43, 45] [58] 0 1 (by decide))
  have Z6636 := (m.poolC false [43, 46] [58] 0 1 (by decide))
  have Z6638 := (m.poolC false [43, 51] [24] 1 0 (by decide))
  have Z6641 := (m.poolC false [43, 53] [24] 0 0 (by decide))
  have Z6642 := (m.poolC false [43, 53] [24] 1 0 (by decide))
  have Z6644 := (m.poolC false [43, 53] [58] 0 1 (by decide))
  have Z6646 := (m.poolC false [43, 54] [24] 1 0 (by decide))
  have Z6656 := (m.poolC false [45, 46] [58] 0 1 (by decide))
  have Z6663 := (m.poolC false [45, 53] [58] 0 0 (by decide))
  have Z6664 := (m.poolC false [45, 53] [58] 0 1 (by decide))
  have Z6674 := (m.poolC false [46, 51] [24] 1 0 (by decide))
  have Z6677 := (m.poolC false [46, 53] [24] 0 0 (by decide))
  have Z6678 := (m.poolC false [46, 53] [24] 1 0 (by decide))
  have Z6684 := (m.poolC false [46, 54] [58] 0 1 (by decide))
  have Z6690 := (m.poolC false [51, 53] [24] 1 0 (by decide))
  have Z6692 := (m.poolC false [51, 53] [58] 0 1 (by decide))
  have Z6696 := (m.poolC false [51, 54] [58] 0 1 (by decide))
  have Z6702 := (m.poolC false [53, 54] [24] 1 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 43] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 53] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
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
  have Z7027 := (m.poolC false [5, 46, 51] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 46, 53] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 53] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 43, 46] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 43, 53] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 45, 53] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 12, 53] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 29, 54] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 33] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 51] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 53] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 29, 33] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [12, 29, 43] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 33, 43] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 34, 53] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [12, 39, 53] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 43, 45] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [12, 43, 53] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [12, 43, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 51, 53] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 43, 45] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 43, 53] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 45, 53] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 45, 54] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 46, 53] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 46, 54] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 54] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [29, 39, 46] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 39, 54] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [29, 43, 46] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 43, 53] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 46, 53] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 45, 54] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 46, 53] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 45, 46] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [43, 45, 53] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 45, 63] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [43, 46, 53] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 46, 54] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [43, 46, 63] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [43, 53, 54] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [43, 53, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [45, 53, 54] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [46, 51, 53] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  intro h8 h38 h44 h56 h82 h85 h86 h104 h108
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u82 := posOk (f:=f) (i:=82) ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mpr h82)
  have u85 := posOk (f:=f) (i:=85) ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mpr h85)
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u81 := (R u85 (R u82 (R u65 Z862 65) 82) 85)
  have u18 := (R u82 Z883 82)
  have u21 := (R u85 Z1042 85)
  have u22 := (R u86 Z1095 86)
  have u88 := (R u86 (R u85 (R u82 Z1122 82) 85) 86)
  have u94 := (R u86 (R u85 (R u82 Z1126 82) 85) 86)
  have u70 := (R u86 (R u85 (R u82 Z1127 82) 85) 86)
  have u118 := (R u86 (R u85 (R u82 Z1128 82) 85) 86)
  have u27 := Z1360
  have u91 := Z1361
  have u37 := Z1871
  have u101 := Z1872
  have u120 := (R u56 Z2859 56)
  have u57 := Z2912
  have u121 := Z2913
  have u69 := (R u101 (R u85 (R u65 Z239 65) 85) 101)
  have good : Claims4 f s22216 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4100,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u91 Z980 91),(R (R (R Z6074 u44 44) u70 70) u108 108),(R u91 Z980 91),(R u91 Z980 91)⟩,⟨Z2112,(R Z7339 u88 88),Z2112,Z2112⟩,(R u57 (R u27 Z3003 27) 57)⟩,⟨⟨(R (R Z272 u22 22) u38 38),Z4548,(R (R Z272 u22 22) u38 38),(R (R Z272 u22 22) u38 38)⟩,⟨(R u91 Z1378 91),(R (R Z6630 u44 44) u108 108),(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨Z2376,(R Z7678 u88 88),Z2376,Z2376⟩,Z3265⟩,⟨⟨Z593,(R Z4828 u8 8),Z593,Z593⟩,⟨(R u27 Z1570 27),(R (R Z6921 u70 70) u94 94),(R u27 Z1570 27),(R u27 Z1570 27)⟩,⟨Z2642,(R Z7808 u104 104),Z2642,Z2642⟩,Z3449⟩,⟨⟨Z754,Z5165,Z754,Z754⟩,⟨Z1817,(R Z7122 u94 94),Z1817,Z1817⟩,(R Z2855 u120 120),Z3762⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4188,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u82 Z1030 82),Z6198,(R u82 Z1030 82),(R u82 Z1030 82)⟩,⟨(R Z2167 u108 108),(R (R (R Z7380 u44 44) u108 108) u118 118),(R Z2167 u108 108),(R Z2167 u108 108)⟩,Z3096⟩,⟨⟨(R u1 Z424 1),Z4644,(R u1 Z424 1),(R u1 Z424 1)⟩,⟨(R u27 Z1396 27),(R Z6692 u118 118),(R u27 Z1396 27),(R u27 Z1396 27)⟩,⟨Z2427,(R (R (R Z7709 u94 94) u104 104) u118 118),Z2427,Z2427⟩,(R u56 Z3284 56)⟩,⟨⟨Z643,(R Z4887 u8 8),Z643,Z643⟩,⟨Z1622,(R (R Z6977 u70 70) u88 88),Z1622,Z1622⟩,⟨(R u56 Z2660 56),(R (R (R Z7830 u44 44) u108 108) u118 118),(R u56 Z2660 56),(R u56 Z2660 56)⟩,Z3569⟩,⟨⟨Z783,Z5225,Z783,Z783⟩,⟨(R (R Z1865 u104 104) u108 108),Z7178,(R (R Z1865 u104 104) u108 108),(R (R Z1865 u104 104) u108 108)⟩,(R u56 Z2874 56),Z3840⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4296,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R u85 Z1188 85),Z6332,(R u85 Z1188 85),(R u85 Z1188 85)⟩,⟨(R u37 Z2285 37),(R Z7467 u104 104),(R u37 Z2285 37),(R u37 Z2285 37)⟩,Z3158⟩,⟨⟨Z488,(R Z4740 u8 8),Z488,Z488⟩,⟨(R u91 Z1429 91),(R Z6827 u88 88),(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨(R Z2461 u44 44),(R Z7747 u104 104),(R Z2461 u44 44),(R Z2461 u44 44)⟩,(R Z3316 u120 120)⟩,⟨⟨Z679,Z5074,Z679,Z679⟩,⟨(R u37 (R u1 Z1666 1) 37),(R (R Z7010 u70 70) u104 104),(R u37 (R u1 Z1666 1) 37),(R u37 (R u1 Z1666 1) 37)⟩,Z2689,Z3617⟩,⟨⟨Z812,Z5532,Z812,Z812⟩,⟨(R u101 Z1895 101),(R Z7238 u94 94),(R u101 Z1895 101),(R u101 Z1895 101)⟩,(R u121 Z2932 121),Z3880⟩⟩,⟨⟨⟨Z184,Z4472,Z184,Z184⟩,⟨(R u121 (R u91 Z1293 91) 121),(R (R Z6522 u94 94) u118 118),(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,⟨Z2348,(R (R (R Z7653 u44 44) u88 88) u108 108),Z2348,Z2348⟩,Z3211⟩,⟨⟨(R u91 Z544 91),(R Z4773 u8 8),(R u91 Z544 91),(R u91 Z544 91)⟩,⟨Z1507,(R (R Z6893 u70 70) u104 104),Z1507,Z1507⟩,⟨(R u82 Z2577 82),(R (R Z7778 u44 44) u108 108),(R u82 Z2577 82),(R u82 Z2577 82)⟩,Z3380⟩,⟨⟨Z704,Z5114,Z704,Z704⟩,⟨Z1762,(R (R Z7034 u70 70) u118 118),Z1762,Z1762⟩,(R u101 (R u85 Z2746 85) 101),Z3691⟩,⟨⟨(R (R Z852 u18 18) u21 21),Z5776,(R (R Z852 u18 18) u21 21),(R (R Z852 u18 18) u21 21)⟩,⟨(R u37 Z1972 37),(R (R Z7272 u44 44) u108 108),(R u37 Z1972 37),(R u37 Z1972 37)⟩,(R u57 Z2951 57),(R Z4016 u8 8)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4128,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z995,(R Z6084 u70 70),Z995,Z995⟩,⟨Z2135,(R Z7347 u94 94),Z2135,Z2135⟩,(R u121 (R u91 Z3029 91) 121)⟩,⟨⟨(R Z324 u8 8),Z4564,(R Z324 u8 8),(R Z324 u8 8)⟩,⟨(R u91 Z1382 91),(R (R (R Z6641 u44 44) u108 108) u118 118),(R u91 Z1382 91),(R u91 Z1382 91)⟩,⟨Z2380,(R Z7683 u88 88),Z2380,Z2380⟩,(R u56 Z3269 56)⟩,⟨⟨Z605,(R Z4844 u8 8),Z605,Z605⟩,⟨(R u91 Z1584 91),(R Z6927 u70 70),(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨Z2647,(R Z7814 u104 104),Z2647,Z2647⟩,Z3483⟩,⟨⟨Z759,Z5176,Z759,Z759⟩,⟨Z1822,(R (R Z7138 u44 44) u108 108),Z1822,Z1822⟩,(R u56 Z2860 56),Z3783⟩⟩,⟨⟨⟨(R u82 (R u65 Z69 65) 82),Z4224,(R u82 (R u65 Z69 65) 82),(R u82 (R u65 Z69 65) 82)⟩,⟨(R u86 (R u85 Z1070 85) 86),(R Z6222 u118 118),(R u86 (R u85 Z1070 85) 86),(R u86 (R u85 Z1070 85) 86)⟩,⟨(R Z2193 u44 44),(R Z7424 u88 88),(R Z2193 u44 44),(R Z2193 u44 44)⟩,(R Z3103 u108 108)⟩,⟨⟨(R u65 Z450 65),Z4664,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R u27 Z1400 27),(R (R Z6723 u70 70) u104 104),(R u27 Z1400 27),(R u27 Z1400 27)⟩,⟨Z2432,(R (R (R Z7713 u44 44) u94 94) u108 108),Z2432,Z2432⟩,Z3296⟩,⟨⟨(R Z665 u69 69),(R Z4903 u8 8),(R Z665 u69 69),(R Z665 u69 69)⟩,⟨Z1630,(R (R Z6982 u70 70) u94 94),Z1630,Z1630⟩,⟨(R u56 Z2664 56),(R Z7843 u118 118),(R u56 Z2664 56),(R u56 Z2664 56)⟩,Z3579⟩,⟨⟨Z790,Z5354,Z790,Z790⟩,⟨(R (R Z1869 u104 104) u108 108),(R Z7185 u118 118),(R (R Z1869 u104 104) u108 108),(R (R Z1869 u104 104) u108 108)⟩,(R u56 Z2878 56),Z3860⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4384,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1194,(R (R (R Z6466 u44 44) u88 88) u108 108),Z1194,Z1194⟩,⟨(R u101 Z2304 101),Z7475,(R u101 Z2304 101),(R u101 Z2304 101)⟩,Z3178⟩,⟨⟨Z499,(R Z4754 u8 8),Z499,Z499⟩,⟨Z1457,(R (R Z6841 u44 44) u108 108),Z1457,Z1457⟩,⟨Z2477,(R (R Z7753 u44 44) u108 108),Z2477,Z2477⟩,Z3339⟩,⟨⟨Z683,Z5081,Z683,Z683⟩,⟨(R u101 (R u65 Z1703 65) 101),(R (R Z7015 u70 70) u104 104),(R u101 (R u65 Z1703 65) 101),(R u101 (R u65 Z1703 65) 101)⟩,(R Z2696 u120 120),Z3633⟩,⟨⟨Z816,Z5545,Z816,Z816⟩,⟨(R u101 Z1901 101),(R Z7246 u94 94),(R u101 Z1901 101),(R u101 Z1901 101)⟩,(R u121 Z2937 121),Z3884⟩⟩,⟨⟨⟨Z188,Z4488,Z188,Z188⟩,⟨(R Z1329 u18 18),(R Z6558 u118 118),(R Z1329 u18 18),(R Z1329 u18 18)⟩,⟨(R Z2355 u38 38),(R (R (R (R Z7660 u44 44) u88 88) u104 104) u108 108),(R Z2355 u38 38),(R Z2355 u38 38)⟩,Z3239⟩,⟨⟨(R u91 Z554 91),(R Z4778 u8 8),(R u91 Z554 91),(R u91 Z554 91)⟩,⟨Z1516,(R (R Z6898 u70 70) u118 118),Z1516,Z1516⟩,⟨(R u82 Z2587 82),(R Z7788 u118 118),(R u82 Z2587 82),(R u82 Z2587 82)⟩,Z3386⟩,⟨⟨(R (R Z722 u70 70) u94 94),Z5136,(R (R Z722 u70 70) u94 94),(R (R Z722 u70 70) u94 94)⟩,⟨Z1786,(R Z7056 u88 88),Z1786,Z1786⟩,(R u56 Z2764 56),Z3713⟩,⟨⟨(R u82 Z924 82),Z5958,(R u82 Z924 82),(R u82 Z924 82)⟩,⟨(R u101 Z1996 101),Z7279,(R u101 Z1996 101),(R u101 Z1996 101)⟩,(R u57 Z2955 57),(R Z4032 u8 8)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4148,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R Z1011 u18 18),(R Z6126 u94 94),(R Z1011 u18 18),(R Z1011 u18 18)⟩,⟨Z2152,(R Z7367 u118 118),Z2152,Z2152⟩,Z3052⟩,⟨⟨(R Z350 u69 69),Z4584,(R Z350 u69 69),(R Z350 u69 69)⟩,⟨(R u91 Z1387 91),Z6656,(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨Z2388,(R Z7693 u94 94),Z2388,Z2388⟩,(R u56 Z3275 56)⟩,⟨⟨(R Z614 u108 108),(R Z4863 u8 8),(R Z614 u108 108),(R Z614 u108 108)⟩,⟨(R u91 Z1591 91),(R (R Z6935 u70 70) u94 94),(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨(R u56 Z2652 56),(R (R Z7818 u44 44) u108 108),(R u56 Z2652 56),(R u56 Z2652 56)⟩,Z3512⟩,⟨⟨Z770,Z5181,Z770,Z770⟩,⟨Z1830,(R (R Z7149 u104 104) u118 118),Z1830,Z1830⟩,(R u56 Z2865 56),Z3789⟩⟩,⟨⟨⟨(R u1 Z89 1),Z4252,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1154,Z6258,Z1154,Z1154⟩,⟨(R Z2217 u108 108),(R Z7432 u88 88),(R Z2217 u108 108),(R Z2217 u108 108)⟩,(R u57 Z3118 57)⟩,⟨⟨Z471,Z4684,Z471,Z471⟩,⟨(R u27 Z1404 27),Z6774,(R u27 Z1404 27),(R u27 Z1404 27)⟩,⟨Z2437,(R (R Z7727 u94 94) u118 118),Z2437,Z2437⟩,Z3303⟩,⟨⟨(R Z670 u69 69),Z5063,(R Z670 u69 69),(R Z670 u69 69)⟩,⟨Z1651,(R (R Z6988 u70 70) u94 94),Z1651,Z1651⟩,Z2675,Z3596⟩,⟨⟨(R Z801 u8 8),Z5375,(R Z801 u8 8),(R Z801 u8 8)⟩,⟨(R u37 Z1881 37),Z7198,(R u37 Z1881 37),(R u37 Z1881 37)⟩,(R u56 Z2884 56),Z3864⟩⟩,⟨⟨⟨(R Z163 u8 8),Z4428,(R Z163 u8 8),(R Z163 u8 8)⟩,⟨(R u56 Z1210 56),(R (R Z6484 u88 88) u118 118),(R u56 Z1210 56),(R u56 Z1210 56)⟩,⟨(R u101 Z2316 101),(R (R Z7639 u88 88) u94 94),(R u101 Z2316 101),(R u101 Z2316 101)⟩,Z3187⟩,⟨⟨Z506,(R Z4761 u8 8),Z506,Z506⟩,⟨(R u85 Z1487 85),(R (R (R Z6856 u44 44) u104 104) u108 108),(R u85 Z1487 85),(R u85 Z1487 85)⟩,⟨(R Z2537 u81 81),(R Z7766 u118 118),(R Z2537 u81 81),(R Z2537 u81 81)⟩,Z3353⟩,⟨⟨Z687,Z5087,Z687,Z687⟩,⟨(R Z1734 u38 38),(R (R (R (R Z7019 u44 44) u70 70) u108 108) u118 118),(R Z1734 u38 38),(R Z1734 u38 38)⟩,Z2700,Z3642⟩,⟨⟨Z820,Z5675,Z820,Z820⟩,⟨Z1958,(R Z7254 u118 118),Z1958,Z1958⟩,(R u121 Z2943 121),(R Z3980 u8 8)⟩⟩,⟨⟨⟨Z192,Z4512,Z192,Z192⟩,⟨(R u82 Z1348 82),(R Z6590 u118 118),(R u82 Z1348 82),(R u82 Z1348 82)⟩,⟨Z2365,(R (R (R Z7667 u44 44) u88 88) u108 108),Z2365,Z2365⟩,Z3246⟩,⟨⟨Z560,(R Z4785 u8 8),Z560,Z560⟩,⟨(R Z1525 u22 22),(R (R Z6906 u70 70) u94 94),(R Z1525 u22 22),(R Z1525 u22 22)⟩,⟨Z2621,(R (R (R Z7798 u44 44) u104 104) u108 108),Z2621,Z2621⟩,Z3432⟩,⟨⟨Z728,Z5151,Z728,Z728⟩,⟨Z1791,(R Z7108 u88 88),Z1791,Z1791⟩,(R u56 Z2811 56),Z3722⟩,⟨⟨(R u82 (R Z933 u81 81) 82),Z6010,(R u82 (R Z933 u81 81) 82),(R u82 (R Z933 u81 81) 82)⟩,⟨(R u101 Z2000 101),(R Z7299 u104 104),(R u101 Z2000 101),(R u101 Z2000 101)⟩,(R u121 Z2975 121),Z4052⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z4164,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u82 Z1018 82),(R Z6158 u118 118),(R u82 Z1018 82),(R u82 Z1018 82)⟩,⟨Z2163,(R (R Z7374 u104 104) u118 118),Z2163,Z2163⟩,(R Z3076 u44 44)⟩,⟨⟨(R (R (R Z403 u70 70) u88 88) u104 104),Z4616,(R (R (R Z403 u70 70) u88 88) u104 104),(R (R (R Z403 u70 70) u88 88) u104 104)⟩,⟨(R u91 Z1391 91),(R Z6677 u118 118),(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨Z2401,(R (R Z7702 u94 94) u118 118),Z2401,Z2401⟩,(R u56 Z3279 56)⟩,⟨⟨Z618,(R Z4876 u8 8),Z618,Z618⟩,⟨(R u91 Z1598 91),(R (R (R Z6971 u70 70) u88 88) u94 94),(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨Z2656,(R (R (R Z7824 u44 44) u108 108) u118 118),Z2656,Z2656⟩,Z3550⟩,⟨⟨Z775,Z5191,Z775,Z775⟩,⟨Z1847,(R Z7160 u118 118),Z1847,Z1847⟩,(R u56 Z2870 56),Z3829⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4276,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R Z1172 u21 21),Z6278,(R Z1172 u21 21),(R Z1172 u21 21)⟩,⟨Z2222,(R (R (R Z7461 u44 44) u104 104) u108 108),Z2222,Z2222⟩,(R u121 Z3138 121)⟩,⟨⟨Z480,Z4724,Z480,Z480⟩,⟨(R u91 Z1425 91),(R (R Z6821 u88 88) u104 104),(R u91 Z1425 91),(R u91 Z1425 91)⟩,⟨Z2444,(R (R (R Z7741 u44 44) u104 104) u108 108),Z2444,Z2444⟩,(R Z3312 u120 120)⟩,⟨⟨Z675,Z5067,Z675,Z675⟩,⟨(R (R Z1656 u88 88) u94 94),(R Z6997 u70 70),(R (R Z1656 u88 88) u94 94),(R (R Z1656 u88 88) u94 94)⟩,Z2682,Z3613⟩,⟨⟨Z808,Z5383,Z808,Z808⟩,⟨(R u101 Z1890 101),(R Z7232 u88 88),(R u101 Z1890 101),(R u101 Z1890 101)⟩,(R u57 Z2926 57),Z3874⟩⟩,⟨⟨⟨Z172,Z4452,Z172,Z172⟩,⟨(R u57 (R u27 Z1267 27) 57),(R Z6510 u94 94),(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,⟨Z2329,(R Z7646 u88 88),Z2329,Z2329⟩,(R Z3207 u94 94)⟩,⟨⟨(R u27 Z518 27),(R Z4766 u8 8),(R u27 Z518 27),(R u27 Z518 27)⟩,⟨Z1501,(R (R (R Z6866 u44 44) u108 108) u118 118),Z1501,Z1501⟩,⟨Z2558,(R (R Z7773 u104 104) u118 118),Z2558,Z2558⟩,Z3373⟩,⟨⟨Z691,Z5109,Z691,Z691⟩,⟨Z1758,(R Z7023 u70 70),Z1758,Z1758⟩,(R u101 Z2738 101),Z3661⟩,⟨⟨Z825,Z5718,Z825,Z825⟩,⟨(R u37 Z1962 37),(R Z7266 u104 104),(R u37 Z1962 37),(R u37 Z1962 37)⟩,(R u57 Z2947 57),(R Z4000 u8 8)⟩⟩,⟨⟨⟨(R u37 (R u1 Z212 1) 37),Z4528,(R u37 (R u1 Z212 1) 37),(R u37 (R u1 Z212 1) 37)⟩,⟨(R u27 Z1364 27),(R (R (R Z6604 u44 44) u104 104) u108 108),(R u27 Z1364 27),(R u27 Z1364 27)⟩,⟨Z2371,(R (R (R Z7671 u44 44) u88 88) u108 108),Z2371,Z2371⟩,Z3259⟩,⟨⟨(R Z588 u44 44),(R Z4797 u8 8),(R Z588 u44 44),(R Z588 u44 44)⟩,⟨(R u27 Z1559 27),(R Z6913 u70 70),(R u27 Z1559 27),(R u27 Z1559 27)⟩,⟨Z2632,(R (R (R Z7802 u44 44) u104 104) u108 108),Z2632,Z2632⟩,Z3437⟩,⟨⟨Z742,Z5158,Z742,Z742⟩,⟨Z1812,(R Z7112 u88 88),Z1812,Z1812⟩,Z2847,Z3749⟩,⟨⟨(R u27 Z954 27),(R Z6038 u70 70),(R u27 Z954 27),(R u27 Z954 27)⟩,⟨(R u121 Z2093 121),(R (R Z7335 u88 88) u104 104),(R u121 Z2093 121),(R u121 Z2093 121)⟩,(R u121 Z2979 121),Z4080⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4112,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u91 Z982 91),(R (R (R Z6076 u44 44) u70 70) u108 108),(R u91 Z982 91),(R u91 Z982 91)⟩,⟨Z2117,(R (R Z7340 u88 88) u118 118),Z2117,Z2117⟩,(R u57 (R u27 Z3012 27) 57)⟩,⟨⟨Z300,Z4552,Z300,Z300⟩,⟨(R u91 Z1379 91),(R (R Z6632 u44 44) u108 108),(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨Z2377,(R (R Z7679 u88 88) u118 118),Z2377,Z2377⟩,(R u56 Z3266 56)⟩,⟨⟨Z596,(R Z4839 u8 8),Z596,Z596⟩,⟨(R u27 Z1571 27),(R Z6922 u70 70),(R u27 Z1571 27),(R u27 Z1571 27)⟩,⟨Z2644,(R (R Z7809 u104 104) u118 118),Z2644,Z2644⟩,Z3456⟩,⟨⟨Z755,Z5171,Z755,Z755⟩,⟨Z1818,(R (R Z7130 u44 44) u108 108),Z1818,Z1818⟩,(R Z2856 u120 120),Z3763⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4192,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u82 Z1031 82),(R Z6202 u104 104),(R u82 Z1031 82),(R u82 Z1031 82)⟩,⟨Z2168,(R (R Z7382 u44 44) u108 108),Z2168,Z2168⟩,Z3100⟩,⟨⟨(R u65 Z434 65),Z4648,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u27 Z1397 27),Z6696,(R u27 Z1397 27),(R u27 Z1397 27)⟩,⟨Z2429,(R (R Z7710 u94 94) u104 104),Z2429,Z2429⟩,Z3291⟩,⟨⟨Z645,(R Z4888 u8 8),Z645,Z645⟩,⟨Z1626,(R (R Z6978 u70 70) u88 88),Z1626,Z1626⟩,⟨Z2661,(R (R (R Z7831 u44 44) u108 108) u118 118),Z2661,Z2661⟩,Z3570⟩,⟨⟨Z784,Z5282,Z784,Z784⟩,⟨(R (R Z1866 u104 104) u108 108),Z7179,(R (R Z1866 u104 104) u108 108),(R (R Z1866 u104 104) u108 108)⟩,(R u56 Z2875 56),Z3854⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4304,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u85 Z1189 85),(R Z6338 u118 118),(R u85 Z1189 85),(R u85 Z1189 85)⟩,⟨(R u37 Z2287 37),(R (R Z7468 u44 44) u108 108),(R u37 Z2287 37),(R u37 Z2287 37)⟩,Z3172⟩,⟨⟨Z489,(R Z4744 u8 8),Z489,Z489⟩,⟨(R u91 Z1430 91),(R Z6829 u94 94),(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨Z2464,(R (R Z7749 u44 44) u108 108),Z2464,Z2464⟩,Z3317⟩,⟨⟨Z680,Z5076,Z680,Z680⟩,⟨(R u37 (R u1 Z1672 1) 37),(R (R Z7012 u70 70) u104 104),(R u37 (R u1 Z1672 1) 37),(R u37 (R u1 Z1672 1) 37)⟩,Z2693,Z3619⟩,⟨⟨Z813,Z5542,Z813,Z813⟩,⟨(R u101 Z1896 101),(R (R (R Z7241 u44 44) u94 94) u108 108),(R u101 Z1896 101),(R u101 Z1896 101)⟩,(R u121 Z2933 121),Z3881⟩⟩,⟨⟨⟨Z185,Z4476,Z185,Z185⟩,⟨(R u121 (R u91 Z1296 91) 121),(R Z6528 u94 94),(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,⟨(R Z2351 u38 38),(R Z7654 u88 88),(R Z2351 u38 38),(R Z2351 u38 38)⟩,Z3233⟩,⟨⟨(R u91 Z546 91),(R Z4775 u8 8),(R u91 Z546 91),(R u91 Z546 91)⟩,⟨Z1510,(R (R (R Z6894 u44 44) u70 70) u108 108),Z1510,Z1510⟩,⟨Z2581,(R (R (R Z7779 u44 44) u108 108) u118 118),Z2581,Z2581⟩,Z3382⟩,⟨⟨Z710,Z5131,Z710,Z710⟩,⟨Z1763,(R Z7041 u88 88),Z1763,Z1763⟩,(R u56 Z2754 56),Z3696⟩,⟨⟨(R u86 (R u82 Z920 82) 86),Z5780,(R u86 (R u82 Z920 82) 86),(R u86 (R u82 Z920 82) 86)⟩,⟨(R u37 Z1973 37),(R (R Z7274 u44 44) u108 108),(R u37 Z1973 37),(R u37 Z1973 37)⟩,(R u57 Z2952 57),(R Z4020 u8 8)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4136,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1006,(R (R Z6090 u70 70) u118 118),Z1006,Z1006⟩,⟨Z2137,(R (R Z7355 u44 44) u108 108),Z2137,Z2137⟩,(R u121 (R u91 Z3038 91) 121)⟩,⟨⟨Z334,Z4568,Z334,Z334⟩,⟨(R u91 Z1383 91),(R (R (R Z6642 u44 44) u108 108) u118 118),(R u91 Z1383 91),(R u91 Z1383 91)⟩,⟨Z2381,(R (R Z7685 u88 88) u118 118),Z2381,Z2381⟩,Z3270⟩,⟨⟨Z608,(R Z4846 u8 8),Z608,Z608⟩,⟨(R u91 Z1585 91),(R Z6928 u70 70),(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨(R u56 Z2648 56),(R (R Z7815 u104 104) u118 118),(R u56 Z2648 56),(R u56 Z2648 56)⟩,Z3508⟩,⟨⟨Z760,Z5177,Z760,Z760⟩,⟨Z1824,(R Z7142 u118 118),Z1824,Z1824⟩,(R u56 Z2861 56),Z3784⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4228,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u86 (R u85 Z1077 85) 86),(R Z6224 u118 118),(R u86 (R u85 Z1077 85) 86),(R u86 (R u85 Z1077 85) 86)⟩,⟨(R Z2194 u44 44),(R (R Z7426 u88 88) u104 104),(R Z2194 u44 44),(R Z2194 u44 44)⟩,Z3105⟩,⟨⟨Z455,Z4668,Z455,Z455⟩,⟨(R u27 Z1401 27),(R Z6736 u88 88),(R u27 Z1401 27),(R u27 Z1401 27)⟩,⟨Z2433,(R (R (R (R Z7715 u44 44) u94 94) u108 108) u118 118),Z2433,Z2433⟩,Z3297⟩,⟨⟨(R Z666 u69 69),Z5059,(R Z666 u69 69),(R Z666 u69 69)⟩,⟨Z1631,(R (R Z6983 u70 70) u94 94),Z1631,Z1631⟩,⟨(R u56 Z2665 56),(R Z7849 u118 118),(R u56 Z2665 56),(R u56 Z2665 56)⟩,Z3589⟩,⟨⟨Z793,Z5363,Z793,Z793⟩,⟨(R (R Z1870 u104 104) u108 108),(R Z7191 u94 94),(R (R Z1870 u104 104) u108 108),(R (R Z1870 u104 104) u108 108)⟩,(R u56 Z2879 56),Z3861⟩⟩,⟨⟨⟨Z139,Z4400,Z139,Z139⟩,⟨(R Z1199 u88 88),(R (R (R Z6468 u44 44) u88 88) u108 108),(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨(R u101 Z2307 101),(R Z7476 u118 118),(R u101 Z2307 101),(R u101 Z2307 101)⟩,Z3179⟩,⟨⟨Z500,(R Z4756 u8 8),Z500,Z500⟩,⟨(R Z1469 u21 21),Z6843,(R Z1469 u21 21),(R Z1469 u21 21)⟩,⟨(R (R Z2483 u104 104) u108 108),(R Z7756 u118 118),(R (R Z2483 u104 104) u108 108),(R (R Z2483 u104 104) u108 108)⟩,Z3341⟩,⟨⟨Z684,Z5082,Z684,Z684⟩,⟨(R u101 (R u65 Z1704 65) 101),(R (R (R Z7016 u44 44) u70 70) u108 108),(R u101 (R u65 Z1704 65) 101),(R u101 (R u65 Z1704 65) 101)⟩,Z2697,Z3635⟩,⟨⟨Z817,Z5548,Z817,Z817⟩,⟨(R u101 (R Z1904 u69 69) 101),(R (R Z7250 u44 44) u108 108),(R u101 (R Z1904 u69 69) 101),(R u101 (R Z1904 u69 69) 101)⟩,(R u121 Z2940 121),Z3885⟩⟩,⟨⟨⟨Z189,Z4496,Z189,Z189⟩,⟨Z1330,(R (R Z6574 u44 44) u108 108),Z1330,Z1330⟩,⟨Z2356,(R (R Z7662 u88 88) u104 104),Z2356,Z2356⟩,Z3240⟩,⟨⟨(R u91 Z555 91),(R Z4781 u8 8),(R u91 Z555 91),(R u91 Z555 91)⟩,⟨Z1519,(R Z6901 u70 70),Z1519,Z1519⟩,⟨(R Z2588 u118 118),(R Z7794 u118 118),(R Z2588 u118 118),(R Z2588 u118 118)⟩,Z3390⟩,⟨⟨(R (R Z723 u70 70) u94 94),Z5137,(R (R Z723 u70 70) u94 94),(R (R Z723 u70 70) u94 94)⟩,⟨Z1787,(R Z7060 u104 104),Z1787,Z1787⟩,(R (R Z2778 u22 22) u38 38),Z3716⟩,⟨⟨(R u86 (R u82 Z927 82) 86),Z5962,(R u86 (R u82 Z927 82) 86),(R u86 (R u82 Z927 82) 86)⟩,⟨(R u101 Z1997 101),(R Z7280 u118 118),(R u101 Z1997 101),(R u101 Z1997 101)⟩,(R u57 Z2956 57),(R Z4040 u8 8)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4152,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R Z1012 u18 18),(R Z6138 u104 104),(R Z1012 u18 18),(R Z1012 u18 18)⟩,⟨Z2160,(R (R (R Z7370 u44 44) u104 104) u108 108),Z2160,Z2160⟩,(R Z3073 u44 44)⟩,⟨⟨(R Z352 u69 69),Z4588,(R Z352 u69 69),(R Z352 u69 69)⟩,⟨(R u91 Z1388 91),(R Z6663 u118 118),(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨Z2389,(R Z7696 u94 94),Z2389,Z2389⟩,Z3276⟩,⟨⟨(R Z615 u108 108),(R Z4865 u8 8),(R Z615 u108 108),(R Z615 u108 108)⟩,⟨(R u91 Z1592 91),(R (R Z6938 u70 70) u104 104),(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨(R u56 Z2653 56),(R (R (R Z7820 u44 44) u108 108) u118 118),(R u56 Z2653 56),(R u56 Z2653 56)⟩,Z3536⟩,⟨⟨Z772,Z5182,Z772,Z772⟩,⟨Z1831,(R (R Z7153 u44 44) u108 108),Z1831,Z1831⟩,(R u56 Z2867 56),Z3816⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4264,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1156,(R Z6262 u104 104),Z1156,Z1156⟩,⟨(R Z2219 u108 108),(R Z7434 u94 94),(R Z2219 u108 108),(R Z2219 u108 108)⟩,(R u121 Z3132 121)⟩,⟨⟨Z472,Z4688,Z472,Z472⟩,⟨(R u91 Z1421 91),Z6775,(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨Z2438,(R Z7733 u104 104),Z2438,Z2438⟩,Z3306⟩,⟨⟨Z671,Z5064,Z671,Z671⟩,⟨(R (R Z1653 u88 88) u94 94),(R (R (R Z6994 u44 44) u70 70) u108 108),(R (R Z1653 u88 88) u94 94),(R (R Z1653 u88 88) u94 94)⟩,Z2676,Z3598⟩,⟨⟨(R Z803 u8 8),Z5376,(R Z803 u8 8),(R Z803 u8 8)⟩,⟨(R u37 Z1885 37),(R Z7228 u88 88),(R u37 Z1885 37),(R u37 Z1885 37)⟩,(R u57 Z2915 57),Z3866⟩⟩,⟨⟨⟨(R Z164 u8 8),Z4432,(R Z164 u8 8),(R Z164 u8 8)⟩,⟨(R u56 Z1219 56),(R Z6485 u88 88),(R u56 Z1219 56),(R u56 Z1219 56)⟩,⟨(R u101 Z2317 101),(R (R (R Z7640 u88 88) u94 94) u118 118),(R u101 Z2317 101),(R u101 Z2317 101)⟩,Z3196⟩,⟨⟨Z507,(R Z4762 u8 8),Z507,Z507⟩,⟨(R u85 Z1488 85),(R (R Z6860 u104 104) u118 118),(R u85 Z1488 85),(R u85 Z1488 85)⟩,⟨Z2541,(R (R (R Z7769 u44 44) u104 104) u108 108),Z2541,Z2541⟩,Z3357⟩,⟨⟨Z688,Z5106,Z688,Z688⟩,⟨(R Z1735 u38 38),(R (R (R Z7020 u44 44) u70 70) u108 108),(R Z1735 u38 38),(R Z1735 u38 38)⟩,(R u37 Z2703 37),Z3644⟩,⟨⟨Z821,Z5677,Z821,Z821⟩,⟨(R u37 Z1959 37),(R Z7257 u104 104),(R u37 Z1959 37),(R u37 Z1959 37)⟩,(R u121 Z2944 121),(R Z3984 u8 8)⟩⟩,⟨⟨⟨Z193,Z4516,Z193,Z193⟩,⟨(R u82 Z1353 82),(R (R (R Z6601 u44 44) u104 104) u108 108),(R u82 Z1353 82),(R u82 Z1353 82)⟩,⟨Z2366,(R (R (R Z7668 u44 44) u88 88) u108 108),Z2366,Z2366⟩,Z3247⟩,⟨⟨Z565,(R Z4787 u8 8),Z565,Z565⟩,⟨Z1553,(R Z6907 u70 70),Z1553,Z1553⟩,⟨Z2626,(R (R (R Z7799 u44 44) u104 104) u108 108),Z2626,Z2626⟩,Z3433⟩,⟨⟨Z733,Z5152,Z733,Z733⟩,⟨Z1799,(R Z7109 u88 88),Z1799,Z1799⟩,(R u56 Z2813 56),Z3742⟩,⟨⟨Z936,(R Z6018 u118 118),Z936,Z936⟩,⟨(R u56 Z2028 56),(R (R Z7300 u44 44) u108 108),(R u56 Z2028 56),(R u56 Z2028 56)⟩,(R u121 Z2976 121),Z4060⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z4168,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u82 Z1019 82),Z6170,(R u82 Z1019 82),(R u82 Z1019 82)⟩,⟨(R Z2164 u108 108),(R Z7376 u104 104),(R Z2164 u108 108),(R Z2164 u108 108)⟩,(R Z3077 u44 44)⟩,⟨⟨(R (R Z404 u88 88) u104 104),Z4620,(R (R Z404 u88 88) u104 104),(R (R Z404 u88 88) u104 104)⟩,⟨(R u91 Z1392 91),(R Z6678 u118 118),(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨Z2414,(R Z7703 u94 94),Z2414,Z2414⟩,(R u56 Z3281 56)⟩,⟨⟨Z621,(R Z4882 u8 8),Z621,Z621⟩,⟨Z1606,(R (R Z6973 u70 70) u88 88),Z1606,Z1606⟩,⟨Z2657,(R (R Z7825 u44 44) u108 108),Z2657,Z2657⟩,Z3564⟩,⟨⟨Z776,Z5192,Z776,Z776⟩,⟨Z1848,(R Z7167 u118 118),Z1848,Z1848⟩,(R u56 Z2871 56),Z3830⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4284,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1173,(R Z6282 u118 118),Z1173,Z1173⟩,⟨Z2276,(R Z7464 u104 104),Z2276,Z2276⟩,(R u121 Z3144 121)⟩,⟨⟨Z482,Z4728,Z482,Z482⟩,⟨(R u91 Z1426 91),(R (R (R Z6822 u44 44) u88 88) u108 108),(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨Z2449,(R Z7744 u104 104),Z2449,Z2449⟩,Z3313⟩,⟨⟨Z676,Z5070,Z676,Z676⟩,⟨(R Z1657 u88 88),(R (R Z7001 u70 70) u104 104),(R Z1657 u88 88),(R Z1657 u88 88)⟩,Z2683,Z3614⟩,⟨⟨Z809,Z5403,Z809,Z809⟩,⟨(R u101 Z1891 101),(R Z7234 u88 88),(R u101 Z1891 101),(R u101 Z1891 101)⟩,(R u57 Z2929 57),Z3875⟩⟩,⟨⟨⟨Z175,Z4460,Z175,Z175⟩,⟨(R u57 (R u27 Z1269 27) 57),(R Z6512 u94 94),(R u57 (R u27 Z1269 27) 57),(R u57 (R u27 Z1269 27) 57)⟩,⟨Z2341,(R Z7647 u88 88),Z2341,Z2341⟩,(R (R Z3208 u94 94) u118 118)⟩,⟨⟨(R u27 Z522 27),(R Z4767 u8 8),(R u27 Z522 27),(R u27 Z522 27)⟩,⟨Z1503,(R Z6871 u118 118),Z1503,Z1503⟩,⟨(R Z2563 u18 18),(R Z7774 u104 104),(R Z2563 u18 18),(R Z2563 u18 18)⟩,Z3375⟩,⟨⟨Z694,Z5110,Z694,Z694⟩,⟨Z1759,(R (R Z7024 u70 70) u118 118),Z1759,Z1759⟩,(R u101 Z2740 101),Z3670⟩,⟨⟨Z826,Z5762,Z826,Z826⟩,⟨(R u37 Z1969 37),(R Z7268 u104 104),(R u37 Z1969 37),(R u37 Z1969 37)⟩,(R u57 Z2948 57),(R Z4004 u8 8)⟩⟩,⟨⟨⟨(R (R Z269 u8 8) u38 38),Z4532,(R (R Z269 u8 8) u38 38),(R (R Z269 u8 8) u38 38)⟩,⟨(R u27 Z1371 27),(R Z6614 u104 104),(R u27 Z1371 27),(R u27 Z1371 27)⟩,⟨Z2372,(R (R (R Z7672 u44 44) u88 88) u108 108),Z2372,Z2372⟩,Z3260⟩,⟨⟨(R Z589 u44 44),(R Z4814 u8 8),(R Z589 u44 44),(R Z589 u44 44)⟩,⟨(R u27 Z1560 27),(R (R Z6914 u70 70) u118 118),(R u27 Z1560 27),(R u27 Z1560 27)⟩,⟨Z2633,(R (R Z7805 u104 104) u118 118),Z2633,Z2633⟩,Z3439⟩,⟨⟨Z751,Z5159,Z751,Z751⟩,⟨Z1813,(R Z7114 u88 88),Z1813,Z1813⟩,Z2850,Z3756⟩,⟨⟨(R u91 Z967 91),(R Z6040 u70 70),(R u91 Z967 91),(R u91 Z967 91)⟩,⟨(R u121 Z2096 121),(R (R (R Z7336 u44 44) u88 88) u108 108),(R u121 Z2096 121),(R u121 Z2096 121)⟩,(R u121 Z2980 121),Z4084⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z4116,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R Z985 u81 81),(R Z6080 u70 70),(R Z985 u81 81),(R Z985 u81 81)⟩,⟨Z2122,(R Z7343 u94 94),Z2122,Z2122⟩,(R u57 (R u27 Z3014 27) 57)⟩,⟨⟨(R Z322 u8 8),Z4556,(R Z322 u8 8),(R Z322 u8 8)⟩,⟨(R u91 Z1380 91),(R (R Z6636 u44 44) u108 108),(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨Z2378,(R Z7680 u88 88),Z2378,Z2378⟩,Z3267⟩,⟨⟨Z602,(R Z4840 u8 8),Z602,Z602⟩,⟨(R u27 Z1572 27),(R (R Z6924 u70 70) u104 104),(R u27 Z1572 27),(R u27 Z1572 27)⟩,⟨Z2645,(R (R Z7812 u104 104) u118 118),Z2645,Z2645⟩,Z3470⟩,⟨⟨Z757,Z5172,Z757,Z757⟩,⟨Z1819,Z7133,Z1819,Z1819⟩,(R Z2857 u120 120),Z3776⟩⟩,⟨⟨⟨(R u82 (R u65 Z64 65) 82),Z4212,(R u82 (R u65 Z64 65) 82),(R u82 (R u65 Z64 65) 82)⟩,⟨Z1035,(R (R Z6206 u44 44) u108 108),Z1035,Z1035⟩,⟨(R Z2169 u108 108),Z7383,(R Z2169 u108 108),(R Z2169 u108 108)⟩,(R Z3101 u108 108)⟩,⟨⟨(R u65 Z437 65),Z4652,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R u27 Z1398 27),(R Z6702 u118 118),(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨Z2430,(R (R Z7711 u94 94) u104 104),Z2430,Z2430⟩,Z3293⟩,⟨⟨Z647,(R Z4892 u8 8),Z647,Z647⟩,⟨Z1628,(R (R (R Z6979 u70 70) u88 88) u118 118),Z1628,Z1628⟩,⟨Z2662,(R Z7837 u118 118),Z2662,Z2662⟩,Z3572⟩,⟨⟨Z787,Z5330,Z787,Z787⟩,⟨(R Z1867 u104 104),(R Z7180 u104 104),(R Z1867 u104 104),(R Z1867 u104 104)⟩,(R u56 Z2876 56),Z3858⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4308,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u85 Z1190 85),(R (R Z6462 u88 88) u104 104),(R u85 Z1190 85),(R u85 Z1190 85)⟩,⟨(R u37 Z2290 37),(R (R Z7469 u44 44) u108 108),(R u37 Z2290 37),(R u37 Z2290 37)⟩,Z3173⟩,⟨⟨Z497,(R Z4751 u8 8),Z497,Z497⟩,⟨Z1446,Z6839,Z1446,Z1446⟩,⟨Z2465,(R (R Z7750 u44 44) u108 108),Z2465,Z2465⟩,Z3322⟩,⟨⟨Z681,Z5078,Z681,Z681⟩,⟨(R u101 (R u65 Z1692 65) 101),(R (R (R Z7013 u70 70) u104 104) u118 118),(R u101 (R u65 Z1692 65) 101),(R u101 (R u65 Z1692 65) 101)⟩,(R Z2694 u120 120),Z3620⟩,⟨⟨Z814,Z5543,Z814,Z814⟩,⟨(R u101 Z1898 101),(R Z7242 u94 94),(R u101 Z1898 101),(R u101 Z1898 101)⟩,(R u121 Z2934 121),Z3882⟩⟩,⟨⟨⟨Z186,Z4480,Z186,Z186⟩,⟨Z1307,(R (R Z6542 u44 44) u108 108),Z1307,Z1307⟩,⟨(R Z2353 u38 38),(R Z7656 u88 88),(R Z2353 u38 38),(R Z2353 u38 38)⟩,Z3234⟩,⟨⟨(R u91 Z548 91),(R Z4776 u8 8),(R u91 Z548 91),(R u91 Z548 91)⟩,⟨Z1512,(R Z6895 u70 70),Z1512,Z1512⟩,⟨(R u82 Z2582 82),(R (R Z7780 u44 44) u108 108),(R u82 Z2582 82),(R u82 Z2582 82)⟩,Z3384⟩,⟨⟨(R (R Z718 u70 70) u94 94),Z5132,(R (R Z718 u70 70) u94 94),(R (R Z718 u70 70) u94 94)⟩,⟨Z1765,Z7047,Z1765,Z1765⟩,(R u56 Z2755 56),Z3707⟩,⟨⟨(R u86 (R u82 Z921 82) 86),Z5854,(R u86 (R u82 Z921 82) 86),(R u86 (R u82 Z921 82) 86)⟩,⟨(R u37 Z1974 37),(R (R (R Z7275 u44 44) u108 108) u118 118),(R u37 Z1974 37),(R u37 Z1974 37)⟩,(R u57 Z2953 57),(R Z4024 u8 8)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4140,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1008,(R Z6122 u88 88),Z1008,Z1008⟩,⟨(R Z2140 u44 44),Z7358,(R Z2140 u44 44),(R Z2140 u44 44)⟩,(R u121 (R u91 Z3040 91) 121)⟩,⟨⟨(R Z348 u69 69),Z4572,(R Z348 u69 69),(R Z348 u69 69)⟩,⟨(R u91 Z1384 91),(R (R (R Z6644 u44 44) u108 108) u118 118),(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨Z2382,(R (R (R Z7690 u44 44) u94 94) u108 108),Z2382,Z2382⟩,(R u56 Z3272 56)⟩,⟨⟨Z612,(R Z4847 u8 8),Z612,Z612⟩,⟨(R u91 Z1586 91),(R (R Z6929 u70 70) u118 118),(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨Z2649,(R (R Z7816 u104 104) u118 118),Z2649,Z2649⟩,Z3509⟩,⟨⟨Z765,Z5178,Z765,Z765⟩,⟨Z1825,(R (R (R Z7145 u44 44) u104 104) u108 108),Z1825,Z1825⟩,(R u56 Z2862 56),Z3786⟩⟩,⟨⟨⟨(R u82 (R u65 Z71 65) 82),Z4244,(R u82 (R u65 Z71 65) 82),(R u82 (R u65 Z71 65) 82)⟩,⟨(R u85 (R (R Z1094 u69 69) u81 81) 85),(R Z6250 u94 94),(R u85 (R (R Z1094 u69 69) u81 81) 85),(R u85 (R (R Z1094 u69 69) u81 81) 85)⟩,⟨Z2207,(R (R (R Z7427 u44 44) u88 88) u108 108),Z2207,Z2207⟩,(R u57 Z3106 57)⟩,⟨⟨Z459,Z4672,Z459,Z459⟩,⟨(R u27 Z1402 27),(R Z6745 u118 118),(R u27 Z1402 27),(R u27 Z1402 27)⟩,⟨Z2434,(R (R (R Z7717 u44 44) u94 94) u108 108),Z2434,Z2434⟩,Z3300⟩,⟨⟨(R Z668 u69 69),Z5060,(R Z668 u69 69),(R Z668 u69 69)⟩,⟨Z1632,(R (R (R (R Z6985 u44 44) u70 70) u94 94) u108 108),Z1632,Z1632⟩,(R u56 Z2666 56),Z3591⟩,⟨⟨Z796,Z5373,Z796,Z796⟩,⟨(R u37 Z1878 37),(R (R Z7195 u44 44) u108 108),(R u37 Z1878 37),(R u37 Z1878 37)⟩,(R u56 Z2880 56),Z3862⟩⟩,⟨⟨⟨Z141,Z4416,Z141,Z141⟩,⟨Z1206,(R (R Z6481 u88 88) u118 118),Z1206,Z1206⟩,⟨(R u101 Z2310 101),(R (R Z7633 u88 88) u94 94),(R u101 Z2310 101),(R u101 Z2310 101)⟩,Z3180⟩,⟨⟨Z501,(R Z4758 u8 8),Z501,Z501⟩,⟨Z1470,(R Z6848 u104 104),Z1470,Z1470⟩,⟨(R u57 Z2490 57),Z7759,(R u57 Z2490 57),(R u57 Z2490 57)⟩,Z3351⟩,⟨⟨Z685,Z5083,Z685,Z685⟩,⟨Z1712,(R (R (R Z7017 u44 44) u70 70) u108 108),Z1712,Z1712⟩,(R Z2698 u120 120),Z3637⟩,⟨⟨Z818,Z5550,Z818,Z818⟩,⟨(R u101 Z1936 101),Z7251,(R u101 Z1936 101),(R u101 Z1936 101)⟩,(R u121 Z2941 121),Z3886⟩⟩,⟨⟨⟨Z190,Z4504,Z190,Z190⟩,⟨(R Z1331 u18 18),(R (R Z6576 u44 44) u108 108),(R Z1331 u18 18),(R Z1331 u18 18)⟩,⟨Z2361,(R (R Z7663 u88 88) u104 104),Z2361,Z2361⟩,Z3241⟩,⟨⟨(R u91 Z557 91),(R Z4782 u8 8),(R u91 Z557 91),(R u91 Z557 91)⟩,⟨(R Z1521 u22 22),(R Z6902 u70 70),(R Z1521 u22 22),(R Z1521 u22 22)⟩,⟨Z2594,(R Z7795 u118 118),Z2594,Z2594⟩,Z3415⟩,⟨⟨Z724,Z5148,Z724,Z724⟩,⟨Z1788,(R Z7070 u88 88),Z1788,Z1788⟩,Z2806,Z3718⟩,⟨⟨(R u86 (R u82 Z928 82) 86),Z5966,(R u86 (R u82 Z928 82) 86),(R u86 (R u82 Z928 82) 86)⟩,⟨(R u101 Z1998 101),(R Z7287 u118 118),(R u101 Z1998 101),(R u101 Z1998 101)⟩,(R u121 Z2973 121),(R Z4044 u8 8)⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u69 69) u81 81),Z4156,(R (R (R u65 Z34 65) u69 69) u81 81),(R (R (R u65 Z34 65) u69 69) u81 81)⟩,⟨Z1014,(R (R Z6142 u44 44) u108 108),Z1014,Z1014⟩,⟨Z2161,(R Z7371 u104 104),Z2161,Z2161⟩,Z3074⟩,⟨⟨Z384,Z4596,Z384,Z384⟩,⟨(R u91 Z1389 91),(R Z6664 u118 118),(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨Z2392,(R (R Z7697 u94 94) u104 104),Z2392,Z2392⟩,Z3277⟩,⟨⟨(R Z616 u108 108),(R Z4869 u8 8),(R Z616 u108 108),(R Z616 u108 108)⟩,⟨(R u91 Z1596 91),(R Z6940 u70 70),(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨(R u56 Z2654 56),(R (R Z7822 u44 44) u108 108),(R u56 Z2654 56),(R u56 Z2654 56)⟩,Z3540⟩,⟨⟨Z773,Z5184,Z773,Z773⟩,⟨Z1834,(R (R Z7154 u44 44) u108 108),Z1834,Z1834⟩,(R u56 Z2868 56),Z3823⟩⟩,⟨⟨⟨(R u1 Z101 1),Z4268,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z1158,(R (R Z6266 u44 44) u108 108),Z1158,Z1158⟩,⟨(R Z2220 u108 108),(R Z7438 u94 94),(R Z2220 u108 108),(R Z2220 u108 108)⟩,(R u121 Z3136 121)⟩,⟨⟨Z475,Z4700,Z475,Z475⟩,⟨(R u91 Z1423 91),(R Z6785 u104 104),(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨Z2439,(R (R Z7734 u44 44) u108 108),Z2439,Z2439⟩,Z3309⟩,⟨⟨Z673,Z5065,Z673,Z673⟩,⟨(R (R Z1654 u88 88) u94 94),(R Z6995 u70 70),(R (R Z1654 u88 88) u94 94),(R (R Z1654 u88 88) u94 94)⟩,Z2677,Z3602⟩,⟨⟨Z805,Z5377,Z805,Z805⟩,⟨(R (R u37 Z1888 37) u38 38),(R (R Z7230 u88 88) u104 104),(R (R u37 Z1888 37) u38 38),(R (R u37 Z1888 37) u38 38)⟩,(R u57 Z2917 57),Z3868⟩⟩,⟨⟨⟨(R Z166 u8 8),Z4436,(R Z166 u8 8),(R Z166 u8 8)⟩,⟨(R (R Z1222 u8 8) u22 22),(R Z6488 u88 88),(R (R Z1222 u8 8) u22 22),(R (R Z1222 u8 8) u22 22)⟩,⟨(R u101 Z2320 101),(R Z7643 u88 88),(R u101 Z2320 101),(R u101 Z2320 101)⟩,(R Z3205 u118 118)⟩,⟨⟨Z509,(R Z4763 u8 8),Z509,Z509⟩,⟨(R u85 Z1493 85),(R Z6862 u104 104),(R u85 Z1493 85),(R u85 Z1493 85)⟩,⟨Z2547,(R Z7771 u104 104),Z2547,Z2547⟩,Z3359⟩,⟨⟨Z689,Z5107,Z689,Z689⟩,⟨(R Z1737 u38 38),(R (R (R Z7021 u44 44) u70 70) u108 108),(R Z1737 u38 38),(R Z1737 u38 38)⟩,(R u37 Z2706 37),Z3645⟩,⟨⟨Z822,Z5711,Z822,Z822⟩,⟨(R u37 Z1960 37),(R (R Z7258 u44 44) u108 108),(R u37 Z1960 37),(R u37 Z1960 37)⟩,(R u121 Z2945 121),(R Z3988 u8 8)⟩⟩,⟨⟨⟨(R u37 (R u1 Z201 1) 37),Z4520,(R u37 (R u1 Z201 1) 37),(R u37 (R u1 Z201 1) 37)⟩,⟨(R Z1356 u94 94),(R (R (R Z6602 u44 44) u104 104) u108 108),(R Z1356 u94 94),(R Z1356 u94 94)⟩,⟨Z2367,(R (R (R Z7669 u44 44) u88 88) u108 108),Z2367,Z2367⟩,Z3251⟩,⟨⟨Z576,(R Z4788 u8 8),Z576,Z576⟩,⟨(R u27 Z1554 27),(R (R Z6909 u70 70) u104 104),(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨Z2627,(R (R (R (R Z7800 u44 44) u104 104) u108 108) u118 118),Z2627,Z2627⟩,Z3434⟩,⟨⟨Z739,Z5154,Z739,Z739⟩,⟨Z1801,(R (R Z7110 u88 88) u104 104),Z1801,Z1801⟩,(R u56 Z2815 56),Z3743⟩,⟨⟨(R u27 Z941 27),(R Z6030 u70 70),(R u27 Z941 27),(R u27 Z941 27)⟩,⟨(R (R Z2033 u8 8) u38 38),Z7301,(R (R Z2033 u8 8) u38 38),(R (R Z2033 u8 8) u38 38)⟩,(R u121 Z2977 121),Z4072⟩⟩⟩,⟨⟨⟨⟨(R u1 Z40 1),Z4180,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1025,(R Z6190 u94 94),Z1025,Z1025⟩,⟨(R Z2165 u108 108),(R (R Z7377 u44 44) u108 108),(R Z2165 u108 108),(R Z2165 u108 108)⟩,Z3089⟩,⟨⟨(R (R (R Z405 u70 70) u88 88) u104 104),Z4624,(R (R (R Z405 u70 70) u88 88) u104 104),(R (R (R Z405 u70 70) u88 88) u104 104)⟩,⟨(R u91 Z1393 91),Z6684,(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨Z2415,(R (R (R (R Z7705 u44 44) u94 94) u104 104) u108 108),Z2415,Z2415⟩,(R u56 Z3282 56)⟩,⟨⟨Z640,(R Z4883 u8 8),Z640,Z640⟩,⟨Z1620,(R (R (R (R Z6975 u44 44) u70 70) u88 88) u108 108),Z1620,Z1620⟩,⟨(R u56 Z2658 56),(R (R Z7826 u44 44) u108 108),(R u56 Z2658 56),(R u56 Z2658 56)⟩,Z3566⟩,⟨⟨Z777,Z5198,Z777,Z777⟩,⟨Z1854,(R Z7170 u118 118),Z1854,Z1854⟩,(R u56 Z2872 56),Z3833⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4288,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u85 Z1186 85),(R Z6318 u104 104),(R u85 Z1186 85),(R u85 Z1186 85)⟩,⟨(R u37 Z2278 37),(R (R Z7465 u104 104) u118 118),(R u37 Z2278 37),(R u37 Z2278 37)⟩,(R u121 Z3150 121)⟩,⟨⟨Z484,Z4732,Z484,Z484⟩,⟨(R u91 Z1427 91),(R Z6823 u88 88),(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨Z2450,(R (R Z7745 u104 104) u118 118),Z2450,Z2450⟩,(R Z3314 u120 120)⟩,⟨⟨Z677,Z5071,Z677,Z677⟩,⟨(R (R Z1658 u88 88) u94 94),(R (R (R Z7002 u44 44) u70 70) u108 108),(R (R Z1658 u88 88) u94 94),(R (R Z1658 u88 88) u94 94)⟩,Z2687,Z3615⟩,⟨⟨Z810,Z5405,Z810,Z810⟩,⟨(R u101 Z1892 101),(R (R Z7235 u88 88) u118 118),(R u101 Z1892 101),(R u101 Z1892 101)⟩,(R u121 Z2930 121),Z3876⟩⟩,⟨⟨⟨Z176,Z4464,Z176,Z176⟩,⟨(R u57 (R u27 Z1270 27) 57),(R Z6514 u94 94),(R u57 (R u27 Z1270 27) 57),(R u57 (R u27 Z1270 27) 57)⟩,⟨Z2342,(R Z7648 u88 88),Z2342,Z2342⟩,(R (R Z3209 u94 94) u118 118)⟩,⟨⟨(R u27 Z531 27),(R Z4768 u8 8),(R u27 Z531 27),(R u27 Z531 27)⟩,⟨Z1504,(R (R Z6889 u70 70) u88 88),Z1504,Z1504⟩,⟨Z2570,(R Z7775 u104 104),Z2570,Z2570⟩,Z3376⟩,⟨⟨Z698,Z5112,Z698,Z698⟩,⟨Z1760,(R Z7027 u70 70),Z1760,Z1760⟩,(R u101 (R u85 Z2742 85) 101),Z3689⟩,⟨⟨Z827,Z5765,Z827,Z827⟩,⟨(R u37 Z1970 37),(R (R Z7269 u104 104) u118 118),(R u37 Z1970 37),(R u37 Z1970 37)⟩,(R u57 Z2949 57),(R Z4008 u8 8)⟩⟩,⟨⟨⟨(R (R (R Z270 u8 8) u22 22) u38 38),Z4536,(R (R (R Z270 u8 8) u22 22) u38 38),(R (R (R Z270 u8 8) u22 22) u38 38)⟩,⟨(R u27 Z1374 27),(R (R Z6618 u104 104) u118 118),(R u27 Z1374 27),(R u27 Z1374 27)⟩,⟨Z2374,(R (R Z7675 u88 88) u118 118),Z2374,Z2374⟩,Z3263⟩,⟨⟨(R Z590 u44 44),(R Z4815 u8 8),(R Z590 u44 44),(R Z590 u44 44)⟩,⟨(R u27 Z1565 27),(R Z6917 u70 70),(R u27 Z1565 27),(R u27 Z1565 27)⟩,⟨Z2639,(R Z7806 u104 104),Z2639,Z2639⟩,Z3441⟩,⟨⟨Z752,Z5162,Z752,Z752⟩,⟨Z1814,(R (R Z7115 u88 88) u118 118),Z1814,Z1814⟩,(R Z2853 u120 120),Z3758⟩,⟨⟨(R u91 Z971 91),(R (R Z6060 u70 70) u94 94),(R u91 Z971 91),(R u91 Z971 91)⟩,⟨(R u121 Z2102 121),(R Z7337 u88 88),(R u121 Z2102 121),(R u121 Z2102 121)⟩,(R u121 Z2981 121),Z4088⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z4124,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z989,(R Z6082 u70 70),Z989,Z989⟩,⟨Z2134,(R (R (R Z7346 u44 44) u94 94) u108 108),Z2134,Z2134⟩,(R u57 (R u27 Z3015 27) 57)⟩,⟨⟨(R Z323 u8 8),Z4560,(R Z323 u8 8),(R Z323 u8 8)⟩,⟨(R u91 Z1381 91),(R (R Z6638 u44 44) u108 108),(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨Z2379,(R (R Z7682 u88 88) u118 118),Z2379,Z2379⟩,Z3268⟩,⟨⟨Z603,(R Z4842 u8 8),Z603,Z603⟩,⟨(R u91 Z1580 91),(R Z6926 u70 70),(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨Z2646,(R Z7813 u104 104),Z2646,Z2646⟩,Z3472⟩,⟨⟨Z758,Z5175,Z758,Z758⟩,⟨Z1821,(R Z7137 u104 104),Z1821,Z1821⟩,Z2858,Z3780⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4216,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R Z1040 u88 88),Z6218,(R Z1040 u88 88),(R Z1040 u88 88)⟩,⟨Z2170,(R Z7392 u118 118),Z2170,Z2170⟩,(R Z3102 u108 108)⟩,⟨⟨(R u65 Z443 65),Z4656,(R u65 Z443 65),(R u65 Z443 65)⟩,⟨(R u27 Z1399 27),(R (R Z6719 u70 70) u88 88),(R u27 Z1399 27),(R u27 Z1399 27)⟩,⟨Z2431,(R (R (R Z7712 u44 44) u94 94) u108 108),Z2431,Z2431⟩,Z3294⟩,⟨⟨Z656,(R Z4901 u8 8),Z656,Z656⟩,⟨Z1629,(R (R Z6980 u70 70) u88 88),Z1629,Z1629⟩,⟨Z2663,(R Z7840 u118 118),Z2663,Z2663⟩,Z3577⟩,⟨⟨Z789,Z5341,Z789,Z789⟩,⟨(R Z1868 u108 108),Z7182,(R Z1868 u108 108),(R Z1868 u108 108)⟩,(R u56 Z2877 56),Z3859⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4372,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1193,(R (R (R Z6465 u44 44) u88 88) u108 108),Z1193,Z1193⟩,⟨(R u37 Z2291 37),(R (R (R Z7471 u44 44) u108 108) u118 118),(R u37 Z2291 37),(R u37 Z2291 37)⟩,Z3174⟩,⟨⟨Z498,(R Z4752 u8 8),Z498,Z498⟩,⟨Z1447,(R Z6840 u104 104),Z1447,Z1447⟩,⟨Z2471,(R (R (R Z7751 u44 44) u108 108) u118 118),Z2471,Z2471⟩,Z3337⟩,⟨⟨Z682,Z5079,Z682,Z682⟩,⟨(R u101 (R u65 Z1698 65) 101),(R (R Z7014 u70 70) u104 104),(R u101 (R u65 Z1698 65) 101),(R u101 (R u65 Z1698 65) 101)⟩,(R Z2695 u120 120),Z3632⟩,⟨⟨Z815,Z5544,Z815,Z815⟩,⟨(R u101 Z1899 101),(R (R Z7245 u94 94) u118 118),(R u101 Z1899 101),(R u101 Z1899 101)⟩,(R u121 Z2935 121),Z3883⟩⟩,⟨⟨⟨Z187,Z4484,Z187,Z187⟩,⟨(R Z1328 u18 18),(R (R Z6544 u44 44) u108 108),(R Z1328 u18 18),(R Z1328 u18 18)⟩,⟨(R Z2354 u38 38),(R (R Z7657 u88 88) u118 118),(R Z2354 u38 38),(R Z2354 u38 38)⟩,Z3236⟩,⟨⟨(R u91 Z550 91),(R Z4777 u8 8),(R u91 Z550 91),(R u91 Z550 91)⟩,⟨Z1513,(R Z6897 u70 70),Z1513,Z1513⟩,⟨(R u82 Z2583 82),(R (R Z7781 u44 44) u108 108),(R u82 Z2583 82),(R u82 Z2583 82)⟩,Z3385⟩,⟨⟨(R (R Z721 u70 70) u94 94),Z5135,(R (R Z721 u70 70) u94 94),(R (R Z721 u70 70) u94 94)⟩,⟨Z1773,(R Z7050 u118 118),Z1773,Z1773⟩,Z2758,Z3708⟩,⟨⟨(R u86 (R u82 Z922 82) 86),(R Z5954 u70 70),(R u86 (R u82 Z922 82) 86),(R u86 (R u82 Z922 82) 86)⟩,⟨(R u101 Z1995 101),(R (R Z7277 u44 44) u108 108),(R u101 Z1995 101),(R u101 Z1995 101)⟩,(R u57 Z2954 57),(R Z4028 u8 8)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4144,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1009,(R Z6124 u88 88),Z1009,Z1009⟩,⟨Z2148,(R Z7362 u104 104),Z2148,Z2148⟩,(R u121 (R u91 Z3041 91) 121)⟩,⟨⟨(R Z349 u69 69),Z4580,(R Z349 u69 69),(R Z349 u69 69)⟩,⟨(R u91 Z1385 91),(R (R Z6646 u44 44) u108 108),(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨Z2383,(R Z7691 u94 94),Z2383,Z2383⟩,(R u56 Z3273 56)⟩,⟨⟨(R Z613 u108 108),(R Z4848 u8 8),(R Z613 u108 108),(R Z613 u108 108)⟩,⟨(R u91 Z1590 91),(R (R Z6934 u70 70) u88 88),(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨Z2651,(R Z7817 u104 104),Z2651,Z2651⟩,Z3510⟩,⟨⟨Z768,Z5180,Z768,Z768⟩,⟨Z1828,(R Z7148 u104 104),Z1828,Z1828⟩,(R u56 Z2863 56),Z3787⟩⟩,⟨⟨⟨Z88,Z4248,Z88,Z88⟩,⟨Z1148,(R Z6252 u94 94),Z1148,Z1148⟩,⟨Z2214,(R Z7428 u88 88),Z2214,Z2214⟩,(R u57 Z3112 57)⟩,⟨⟨Z463,Z4676,Z463,Z463⟩,⟨(R u27 Z1403 27),(R Z6771 u104 104),(R u27 Z1403 27),(R u27 Z1403 27)⟩,⟨Z2435,(R (R Z7720 u94 94) u118 118),Z2435,Z2435⟩,Z3302⟩,⟨⟨(R Z669 u69 69),Z5061,(R Z669 u69 69),(R Z669 u69 69)⟩,⟨Z1642,(R (R Z6986 u70 70) u94 94),Z1642,Z1642⟩,Z2667,Z3593⟩,⟨⟨(R Z798 u8 8),Z5374,(R Z798 u8 8),(R Z798 u8 8)⟩,⟨(R u37 Z1880 37),Z7196,(R u37 Z1880 37),(R u37 Z1880 37)⟩,(R u56 Z2881 56),Z3863⟩⟩,⟨⟨⟨Z161,Z4424,Z161,Z161⟩,⟨(R u56 Z1208 56),(R (R Z6483 u88 88) u118 118),(R u56 Z1208 56),(R u56 Z1208 56)⟩,⟨(R u101 Z2311 101),(R (R (R (R Z7636 u44 44) u88 88) u94 94) u108 108),(R u101 Z2311 101),(R u101 Z2311 101)⟩,Z3181⟩,⟨⟨Z504,(R Z4759 u8 8),Z504,Z504⟩,⟨(R Z1473 u21 21),(R (R Z6849 u44 44) u108 108),(R Z1473 u21 21),(R Z1473 u21 21)⟩,⟨(R u121 Z2516 121),(R Z7763 u118 118),(R u121 Z2516 121),(R u121 Z2516 121)⟩,Z3352⟩,⟨⟨Z686,Z5085,Z686,Z686⟩,⟨Z1726,(R (R (R Z7018 u44 44) u70 70) u108 108),Z1726,Z1726⟩,(R Z2699 u120 120),Z3641⟩,⟨⟨Z819,Z5674,Z819,Z819⟩,⟨(R (R (R Z1957 u70 70) u104 104) u118 118),Z7253,(R (R (R Z1957 u70 70) u104 104) u118 118),(R (R (R Z1957 u70 70) u104 104) u118 118)⟩,(R u121 Z2942 121),(R Z3976 u8 8)⟩⟩,⟨⟨⟨Z191,Z4508,Z191,Z191⟩,⟨(R u82 Z1347 82),Z6582,(R u82 Z1347 82),(R u82 Z1347 82)⟩,⟨Z2362,(R (R Z7665 u88 88) u104 104),Z2362,Z2362⟩,Z3245⟩,⟨⟨(R u91 Z558 91),(R Z4783 u8 8),(R u91 Z558 91),(R u91 Z558 91)⟩,⟨(R Z1524 u22 22),(R (R Z6905 u70 70) u88 88),(R Z1524 u22 22),(R Z1524 u22 22)⟩,⟨Z2616,(R (R (R Z7797 u44 44) u104 104) u108 108),Z2616,Z2616⟩,Z3417⟩,⟨⟨Z726,Z5150,Z726,Z726⟩,⟨Z1789,(R Z7074 u104 104),Z1789,Z1789⟩,(R u56 Z2807 56),Z3721⟩,⟨⟨(R u82 Z929 82),(R (R Z6002 u44 44) u108 108),(R u82 Z929 82),(R u82 Z929 82)⟩,⟨(R u101 Z1999 101),(R Z7296 u94 94),(R u101 Z1999 101),(R u101 Z1999 101)⟩,(R u121 Z2974 121),(R Z4048 u8 8)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z4160,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R Z1015 u18 18),Z6154,(R Z1015 u18 18),(R Z1015 u18 18)⟩,⟨Z2162,(R Z7373 u104 104),Z2162,Z2162⟩,(R Z3075 u44 44)⟩,⟨⟨(R (R (R Z402 u70 70) u88 88) u104 104),Z4612,(R (R (R Z402 u70 70) u88 88) u104 104),(R (R (R Z402 u70 70) u88 88) u104 104)⟩,⟨(R u91 Z1390 91),Z6674,(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨Z2395,(R (R (R Z7698 u44 44) u94 94) u108 108),Z2395,Z2395⟩,(R u56 Z3278 56)⟩,⟨⟨(R Z617 u108 108),(R Z4874 u8 8),(R Z617 u108 108),(R Z617 u108 108)⟩,⟨(R u91 Z1597 91),(R Z6942 u70 70),(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨Z2655,(R (R Z7823 u44 44) u108 108),Z2655,Z2655⟩,Z3545⟩,⟨⟨Z774,Z5190,Z774,Z774⟩,⟨Z1837,(R (R (R Z7155 u44 44) u108 108) u118 118),Z1837,Z1837⟩,(R u56 Z2869 56),Z3828⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4272,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R Z1170 u21 21),Z6272,(R Z1170 u21 21),(R Z1170 u21 21)⟩,⟨(R Z2221 u108 108),(R (R Z7441 u94 94) u118 118),(R Z2221 u108 108),(R Z2221 u108 108)⟩,(R u121 Z3137 121)⟩,⟨⟨Z478,Z4704,Z478,Z478⟩,⟨(R u91 Z1424 91),(R Z6819 u88 88),(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨Z2443,(R Z7738 u118 118),Z2443,Z2443⟩,(R Z3311 u120 120)⟩,⟨⟨Z674,Z5066,Z674,Z674⟩,⟨(R Z1655 u94 94),(R Z6996 u70 70),(R Z1655 u94 94),(R Z1655 u94 94)⟩,Z2681,Z3603⟩,⟨⟨Z806,Z5379,Z806,Z806⟩,⟨(R u101 Z1889 101),(R (R (R Z7231 u44 44) u88 88) u108 108),(R u101 Z1889 101),(R u101 Z1889 101)⟩,(R u57 Z2923 57),Z3873⟩⟩,⟨⟨⟨(R Z167 u8 8),Z4444,(R Z167 u8 8),(R Z167 u8 8)⟩,⟨(R u57 (R u27 Z1258 27) 57),(R Z6494 u94 94),(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,⟨(R u101 Z2322 101),(R (R (R Z7645 u44 44) u88 88) u108 108),(R u101 Z2322 101),(R u101 Z2322 101)⟩,(R (R Z3206 u94 94) u118 118)⟩,⟨⟨Z510,(R Z4765 u8 8),Z510,Z510⟩,⟨(R Z1496 u94 94),(R (R Z6865 u44 44) u108 108),(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨Z2553,(R Z7772 u104 104),Z2553,Z2553⟩,Z3372⟩,⟨⟨Z690,Z5108,Z690,Z690⟩,⟨Z1752,(R Z7022 u70 70),Z1752,Z1752⟩,(R u37 Z2708 37),Z3651⟩,⟨⟨Z823,Z5714,Z823,Z823⟩,⟨(R u37 Z1961 37),(R (R (R Z7265 u44 44) u104 104) u108 108),(R u37 Z1961 37),(R u37 Z1961 37)⟩,Z2946,(R Z3996 u8 8)⟩⟩,⟨⟨⟨(R u37 (R u1 Z207 1) 37),Z4524,(R u37 (R u1 Z207 1) 37),(R u37 (R u1 Z207 1) 37)⟩,⟨(R u27 Z1363 27),(R (R (R Z6603 u44 44) u104 104) u108 108),(R u27 Z1363 27),(R u27 Z1363 27)⟩,⟨Z2368,(R (R (R (R Z7670 u44 44) u88 88) u108 108) u118 118),Z2368,Z2368⟩,Z3257⟩,⟨⟨Z586,(R Z4789 u8 8),Z586,Z586⟩,⟨(R u27 Z1558 27),(R Z6911 u70 70),(R u27 Z1558 27),(R u27 Z1558 27)⟩,⟨Z2630,(R (R (R Z7801 u44 44) u104 104) u108 108),Z2630,Z2630⟩,Z3436⟩,⟨⟨Z740,Z5155,Z740,Z740⟩,⟨Z1811,(R (R (R Z7111 u44 44) u88 88) u108 108),Z1811,Z1811⟩,Z2824,Z3746⟩,⟨⟨(R u27 Z945 27),(R Z6034 u70 70),(R u27 Z945 27),(R u27 Z945 27)⟩,⟨(R u57 Z2067 57),(R Z7333 u88 88),(R u57 Z2067 57),(R u57 Z2067 57)⟩,(R u121 Z2978 121),Z4076⟩⟩⟩,⟨⟨⟨⟨(R u1 Z42 1),Z4184,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u82 Z1029 82),Z6194,(R u82 Z1029 82),(R u82 Z1029 82)⟩,⟨(R Z2166 u108 108),(R (R Z7379 u44 44) u108 108),(R Z2166 u108 108),(R Z2166 u108 108)⟩,Z3093⟩,⟨⟨(R u1 Z411 1),Z4628,(R u1 Z411 1),(R u1 Z411 1)⟩,⟨(R u27 Z1395 27),(R Z6690 u118 118),(R u27 Z1395 27),(R u27 Z1395 27)⟩,⟨Z2418,(R (R Z7707 u94 94) u104 104),Z2418,Z2418⟩,Z3283⟩,⟨⟨Z642,(R Z4886 u8 8),Z642,Z642⟩,⟨Z1621,(R (R Z6976 u70 70) u88 88),Z1621,Z1621⟩,⟨(R u56 Z2659 56),(R (R (R Z7827 u44 44) u108 108) u118 118),(R u56 Z2659 56),(R u56 Z2659 56)⟩,Z3568⟩,⟨⟨Z780,Z5199,Z780,Z780⟩,⟨Z1860,(R Z7177 u94 94),Z1860,Z1860⟩,(R u56 Z2873 56),Z3835⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4292,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u85 Z1187 85),(R (R Z6324 u44 44) u108 108),(R u85 Z1187 85),(R u85 Z1187 85)⟩,⟨(R u37 Z2281 37),(R Z7466 u104 104),(R u37 Z2281 37),(R u37 Z2281 37)⟩,Z3155⟩,⟨⟨Z485,(R Z4734 u8 8),Z485,Z485⟩,⟨(R u91 Z1428 91),(R (R Z6826 u88 88) u118 118),(R u91 Z1428 91),(R u91 Z1428 91)⟩,⟨(R Z2458 u44 44),(R Z7746 u104 104),(R Z2458 u44 44),(R Z2458 u44 44)⟩,(R Z3315 u120 120)⟩,⟨⟨Z678,Z5072,Z678,Z678⟩,⟨Z1659,(R (R (R (R Z7009 u44 44) u70 70) u104 104) u108 108),Z1659,Z1659⟩,Z2688,Z3616⟩,⟨⟨Z811,Z5409,Z811,Z811⟩,⟨(R u101 Z1894 101),(R Z7236 u88 88),(R u101 Z1894 101),(R u101 Z1894 101)⟩,(R u121 Z2931 121),Z3879⟩⟩,⟨⟨⟨Z181,Z4468,Z181,Z181⟩,⟨(R u121 (R u91 Z1284 91) 121),(R Z6518 u94 94),(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,⟨Z2345,(R (R Z7649 u88 88) u118 118),Z2345,Z2345⟩,(R (R Z3210 u94 94) u118 118)⟩,⟨⟨(R u91 Z541 91),(R Z4770 u8 8),(R u91 Z541 91),(R u91 Z541 91)⟩,⟨Z1506,(R Z6891 u70 70),Z1506,Z1506⟩,⟨(R u82 Z2571 82),(R (R Z7777 u44 44) u108 108),(R u82 Z2571 82),(R u82 Z2571 82)⟩,Z3378⟩,⟨⟨Z701,Z5113,Z701,Z701⟩,⟨Z1761,(R (R Z7028 u70 70) u118 118),Z1761,Z1761⟩,(R u101 (R u85 Z2745 85) 101),Z3690⟩,⟨⟨Z829,Z5774,Z829,Z829⟩,⟨(R u37 Z1971 37),(R Z7271 u104 104),(R u37 Z1971 37),(R u37 Z1971 37)⟩,(R u57 Z2950 57),(R Z4012 u8 8)⟩⟩,⟨⟨⟨(R (R (R Z271 u8 8) u22 22) u38 38),Z4544,(R (R (R Z271 u8 8) u22 22) u38 38),(R (R (R Z271 u8 8) u22 22) u38 38)⟩,⟨(R u27 Z1377 27),(R Z6626 u104 104),(R u27 Z1377 27),(R u27 Z1377 27)⟩,⟨Z2375,(R Z7676 u88 88),Z2375,Z2375⟩,Z3264⟩,⟨⟨Z592,(R Z4824 u8 8),Z592,Z592⟩,⟨(R u27 Z1566 27),(R (R Z6920 u70 70) u88 88),(R u27 Z1566 27),(R u27 Z1566 27)⟩,⟨Z2641,(R Z7807 u104 104),Z2641,Z2641⟩,Z3443⟩,⟨⟨Z753,Z5164,Z753,Z753⟩,⟨Z1815,(R Z7116 u88 88),Z1815,Z1815⟩,(R Z2854 u120 120),Z3760⟩,⟨⟨(R u91 Z979 91),(R Z6062 u70 70),(R u91 Z979 91),(R u91 Z979 91)⟩,⟨(R u121 Z2106 121),(R Z7338 u88 88),(R u121 Z2106 121),(R u121 Z2106 121)⟩,(R u121 Z2982 121),Z4096⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p22216 ok22216)
