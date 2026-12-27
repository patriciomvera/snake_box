import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R1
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
private def s40681 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 141304224555201) (lf 6936714443421567451156) (lf 57349)) (node (lf 1368103) (lf 900827139535339566) (lf 1368103) (lf 1368103)) (node (lf 98531217821735768226848834) (lf 7896161321232462676012) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 9003074085041039229124) (lf 7231754255613330292744) (lf 9003074085041039229124) (lf 9003074085041039229124))) (node (node (lf 110512261111943) (lf 3522857) (lf 84668301492250) (lf 110512261111943)) (node (lf 130303739076749) (lf 1035953271707844708) (lf 130303739076749) (lf 130303739076749)) (node (lf 16040845519) (lf 9298113886230101524552) (lf 16040845519) (lf 16040845519)) (node (lf 1941613) (lf 999873890375893000) (lf 1941613) (lf 1941613))) (node (node (lf 7822230218758660702340) (lf 3277149) (lf 14898937944) (lf 7822230218758660702340)) (node (lf 4362543157) (lf 1116988373152940060) (lf 4362543157) (lf 4362543157)) (node (lf 66526426882121) (lf 1112510063367127048) (lf 66526426882121) (lf 66526426882121)) (node (lf 1728691) (lf 120955675049996) (lf 1728691) (lf 1728691))) (node (node (lf 17044242358287) (lf 878307490654584856) (lf 1153042459476590680) (lf 17044242358287)) (node (lf 139101174472877) (lf 9298275992726942973982) (lf 139101174472877) (lf 139101174472877)) (node (lf 105785658228184424664121374) (lf 13154803780) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 70926889492541) (lf 8191048001141289992206) (lf 70926889492541) (lf 70926889492541)))) (node (node (node (lf 1597575) (lf 3178761) (lf 846758099712180244) (lf 1597575)) (node (lf 57727112241161) (lf 1116999922052169780) (lf 57727112241161) (lf 57727112241161)) (node (lf 128106595131529) (lf 9150620983040286703660) (lf 128106595131529) (lf 128106595131529)) (node (lf 1108013067185963174) (lf 666607516339306504) (lf 1108013067185963174) (lf 1108013067185963174))) (node (node (lf 81000834017453136196747268) (lf 3506487) (lf 103365099356196) (lf 81000834017453136196747268)) (node (lf 1466419) (lf 9150485864056349065240) (lf 1466419) (lf 1466419)) (node (lf 14698602707) (lf 9372062992111659581512) (lf 14698602707) (lf 14698602707)) (node (lf 16980484301) (lf 5682236762817187397644) (lf 16980484301) (lf 16980484301))) (node (node (lf 14429642887) (lf 3408231) (lf 140753058660456) (lf 14429642887)) (node (lf 12416524441) (lf 1026930672914726940) (lf 12416524441) (lf 12416524441)) (node (lf 103972048137830297584074776) (lf 1112511163147206668) (lf 103972048137830297584074776) (lf 103972048137830297584074776)) (node (lf 16712114357) (lf 8560172032700990390284) (lf 16712114357) (lf 16712114357))) (node (node (lf 87421577519247) (lf 107215269134364) (lf 87421577519247) (lf 87421577519247)) (node (lf 4228243487) (lf 9150449844055423057960) (lf 4228243487) (lf 4228243487)) (node (lf 70925010313305) (lf 15570722920) (lf 70925010313305) (lf 70925010313305)) (node (lf 141304224522429) (lf 127552879132686) (lf 141304224522429) (lf 141304224522429)))) (node (node (node (lf 9463472261) (lf 3490065) (lf 1062930883168370708) (lf 9463472261)) (node (lf 828755251310133384) (lf 1008913531800387648) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 1925327) (lf 8265096207105371308084) (lf 1925327) (lf 1925327)) (node (lf 13282196222757367775272) (lf 90169080578056) (lf 13282196222757367775272) (lf 13282196222757367775272))) (node (node (lf 18253725704) (lf 3547567) (lf 999889283538534436) (lf 18253725704)) (node (lf 101716973625493) (lf 954849988058529820) (lf 101716973625493) (lf 101716973625493)) (node (lf 102762974708232082422267924) (lf 9298276022413756923988) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 17114718439) (lf 666609715362562060) (lf 17114718439) (lf 17114718439))) (node (node (lf 12416393365) (lf 3359091) (lf 107758045675588) (lf 12416393365)) (node (lf 16845856923) (lf 1135030259721961500) (lf 16845856923) (lf 16845856923)) (node (lf 1810525) (lf 1112510063769780238) (lf 1810525) (lf 1810525)) (node (lf 2039929) (lf 8191345237617185357836) (lf 2039929) (lf 2039929))) (node (node (lf 6644080675) (lf 954870333990141982) (lf 6644080675) (lf 6644080675)) (node (lf 11806492703664705601592) (lf 8412724196293774934056) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 7181492323) (lf 1112519962461585468) (lf 7181492323) (lf 7181492323)) (node (lf 9445881521099734106302) (lf 990869989521670158) (lf 9445881521099734106302) (lf 9445881521099734106302)))) (node (node (node (lf 9597689991) (lf 3244315) (lf 10335338522) (lf 9597689991)) (node (lf 128655344124066) (lf 1026937276360065108) (lf 128655344124066) (lf 128655344124066)) (node (lf 14832738501) (lf 9298185936127558189114) (lf 14832738501) (lf 14832738501)) (node (lf 15638012073) (lf 140746616209416) (lf 15638012073) (lf 15638012073))) (node (node (lf 46732801155093) (lf 3260747) (lf 13153910852) (lf 46732801155093)) (node (lf 1515699) (lf 1035920280117379100) (lf 1515699) (lf 1515699)) (node (lf 52232641470535) (lf 9298276031209849946212) (lf 52232641470535) (lf 52232641470535)) (node (lf 811091) (lf 8707556834106585333772) (lf 811091) (lf 811091))) (node (node (lf 981886983952621714) (lf 3416479) (lf 9445795923012080205892) (lf 981886983952621714)) (node (lf 35738221912093) (lf 7895981169550786134046) (lf 35738221912093) (lf 35738221912093)) (node (lf 139103322218701) (lf 1112496870435356698) (lf 139103322218701) (lf 139103322218701)) (node (lf 8523833403) (lf 81373390077966) (lf 8523833403) (lf 8523833403))) (node (node (lf 88255274414894044227608580) (lf 1035935127954047016) (lf 88255274414894044227608580) (lf 88255274414894044227608580)) (node (lf 1613893) (lf 8264952087519248678956) (lf 1613893) (lf 1613893)) (node (lf 59930162274341) (lf 127555362160728) (lf 59930162274341) (lf 59930162274341)) (node (lf 14167680482238152835136) (lf 8707863079980758712334) (lf 14167680482238152835136) (lf 14167680482238152835136))))) (node (node (node (node (lf 90119) (lf 17248821441) (lf 8707601874500905631764) (lf 90119)) (node (lf 11342766243) (lf 1026927929101942830) (lf 11342766243) (lf 11342766243)) (node (lf 48933166964805) (lf 9298113870836938735660) (lf 48933166964805) (lf 48933166964805)) (node (lf 9003074083391570215076) (lf 8559919828922833928200) (lf 9003074083391570215076) (lf 9003074083391570215076))) (node (node (lf 756688309476966532) (lf 3457327) (lf 999883785980543002) (lf 756688309476966532)) (node (lf 1360121175480778766) (lf 1117019164512288870) (lf 1360121175480778766) (lf 1360121175480778766)) (node (lf 1695945) (lf 8486466154184659615816) (lf 1695945) (lf 1695945)) (node (lf 13429788191944845590604) (lf 8191345235418162102280) (lf 13429788191944845590604) (lf 13429788191944845590604))) (node (node (lf 2080579607) (lf 3211615) (lf 17180917848) (lf 2080579607)) (node (lf 4362543145) (lf 963869282075574300) (lf 4362543145) (lf 4362543145)) (node (lf 66526963769429) (lf 806229005090111500) (lf 66526963769429) (lf 66526963769429)) (node (lf 8121131109) (lf 130851279847436) (lf 8121131109) (lf 8121131109))) (node (node (lf 52231030431771) (lf 1008913529116033048) (lf 8707863122861712195676) (lf 52231030431771)) (node (lf 1135012671898730676) (lf 8412490009113151242280) (lf 1135012671898730676) (lf 1135012671898730676)) (node (lf 140202833862815) (lf 2023494) (lf 140202833862815) (lf 140202833862815)) (node (lf 114852675792889672658288700) (lf 7231862345302922264590) (lf 114852675792889672658288700) (lf 114852675792889672658288700)))) (node (node (node (lf 873787397950718084) (lf 3326217) (lf 8117450179329202356244) (lf 873787397950718084)) (node (lf 10920940896786378440740) (lf 900827140340645946) (lf 10920940896786378440740) (lf 10920940896786378440740)) (node (lf 745549) (lf 9372080991117006307372) (lf 745549) (lf 745549)) (node (lf 66527500755045) (lf 8559955857719852957704) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 13691617421) (lf 3440955) (lf 120957285662756) (lf 13691617421)) (node (lf 417811) (lf 9150539907251877609496) (lf 417811) (lf 417811)) (node (lf 1744981) (lf 8486466160781729382484) (lf 1744981) (lf 1744981)) (node (lf 1957999) (lf 7231763265011608305676) (lf 1957999) (lf 1957999))) (node (node (lf 48929945329673) (lf 3178861) (lf 882808885755805756) (lf 48929945329673)) (node (lf 67624059232283) (lf 1144024264971190300) (lf 67624059232283) (lf 67624059232283)) (node (lf 6241869851) (lf 1071955127001006092) (lf 6241869851) (lf 6241869851)) (node (lf 16443547861) (lf 76971720097804) (lf 16443547861) (lf 16443547861))) (node (node (lf 8191210140077751713934) (lf 123158389325852) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 12953575599) (lf 9150485872852442087464) (lf 12953575599) (lf 12953575599)) (node (lf 1585337444088922200) (lf 15972810803) (lf 1585337444088922200) (lf 1585337444088922200)) (node (lf 139104127525053) (lf 7231970431693979353102) (lf 139104127525053) (lf 139104127525053)))) (node (node (node (lf 10000375941) (lf 3227925) (lf 8781641052375011262484) (lf 10000375941)) (node (lf 1044936279962468488) (lf 1135014321366990912) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 1053962173398220994) (lf 9298185932829023305780) (lf 1053962173398220994) (lf 1053962173398220994)) (node (lf 128108608659625) (lf 8191093033839028895752) (lf 128108608659625) (lf 128108608659625))) (node (node (lf 1812111379) (lf 3260741) (lf 1062939679261392932) (lf 1812111379)) (node (lf 134702322458773) (lf 1116979577059786780) (lf 134702322458773) (lf 134702322458773)) (node (lf 134705007206597) (lf 9150593984532266614870) (lf 134705007206597) (lf 134705007206597)) (node (lf 9372022478413690945710) (lf 8559955859918876213260) (lf 9372022478413690945710) (lf 9372022478413690945710))) (node (node (lf 1269787) (lf 3252619) (lf 1153029265336877124) (lf 1269787)) (node (lf 35738222026797) (lf 1135032458745249820) (lf 35738222026797) (lf 35738222026797)) (node (lf 53332555767837) (lf 12013699092) (lf 53332555767837) (lf 53332555767837)) (node (lf 113643749955258445950812216) (lf 9445723834631716569100) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 15235063971) (lf 1116999920575774750) (lf 15235063971) (lf 15235063971)) (node (lf 12953575613) (lf 9371954888128416448552) (lf 12953575613) (lf 12953575613)) (node (lf 15504007331) (lf 1112516664463523908) (lf 15504007331) (lf 15504007331)) (node (lf 2105473) (lf 1152999578522927118) (lf 2105473) (lf 2105473)))) (node (node (node (lf 11208351879) (lf 3391773) (lf 127553684439066) (lf 11208351879)) (node (lf 59926403915789) (lf 1144030866671910996) (lf 59926403915789) (lf 59926403915789)) (node (lf 14832738445) (lf 9371846814931498893376) (lf 14832738445) (lf 14832738445)) (node (lf 7449976939) (lf 8560136001704948105224) (lf 7449976939) (lf 7449976939))) (node (node (lf 83418980840614172431630340) (lf 3391829) (lf 127556503011396) (lf 83418980840614172431630340)) (node (lf 2023609) (lf 810742494416699420) (lf 2023609) (lf 2023609)) (node (lf 103367511432038939215052822) (lf 2023475) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 2007267) (lf 7231862344203410636812) (lf 2007267) (lf 2007267))) (node (node (lf 33537051025421) (lf 3359103) (lf 129749620555846) (lf 33537051025421)) (node (lf 68723570810909) (lf 7822320294045380313118) (lf 68723570810909) (lf 68723570810909)) (node (lf 1135030266232520908) (lf 1112511164086730778) (lf 1135030266232520908) (lf 1135030266232520908)) (node (lf 16980598971) (lf 8117234003248553295886) (lf 16980598971) (lf 16980598971))) (node (node (lf 125905692598437) (lf 878300894926897196) (lf 125905692598437) (lf 125905692598437)) (node (lf 97926681079912863791333380) (lf 8412553061706957799468) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 130307497681093) (lf 140754065293400) (lf 130307497681093) (lf 130307497681093)) (node (lf 141304359002337) (lf 84672327663636) (lf 141304359002337) (lf 141304359002337))))) (node (node (node (node (lf 548883) (lf 3227907) (lf 9932832788) (lf 548883)) (node (lf 11745419427) (lf 878304193998700596) (lf 11745419427) (lf 11745419427)) (node (lf 48933166964745) (lf 9371909854331165917228) (lf 48933166964745) (lf 48933166964745)) (node (lf 61029942616135) (lf 5460875831733246869512) (lf 61029942616135) (lf 61029942616135))) (node (node (lf 900812294652502150) (lf 3424565) (lf 8191345245313766752282) (lf 900812294652502150)) (node (lf 11745419407) (lf 1144050657881211000) (lf 11745419407) (lf 11745419407)) (node (lf 1843401) (lf 9150593976835685220424) (lf 1843401) (lf 1843401)) (node (lf 110016824868412175078228012) (lf 8707863076682223829000) (lf 110016824868412175078228012) (lf 110016824868412175078228012))) (node (node (lf 10268893331) (lf 3342687) (lf 130856648556636) (lf 10268893331)) (node (lf 8120639513) (lf 1008908577555300380) (lf 8120639513) (lf 8120639513)) (node (lf 66526426865689) (lf 9396215820) (lf 66526426865689) (lf 66526426865689)) (node (lf 8389566549) (lf 846753701665669132) (lf 8389566549) (lf 8389566549))) (node (node (lf 10671579279) (lf 1135014318682636312) (lf 9445804943405474496604) (lf 10671579279)) (node (lf 1564735) (lf 9150368779262130241576) (lf 1564735) (lf 1564735)) (node (lf 9371954918371161194654) (lf 2023512) (lf 9371954918371161194654) (lf 9371954918371161194654)) (node (lf 141304224768189) (lf 8560027918612425900046) (lf 141304224768189) (lf 141304224768189)))) (node (node (node (lf 2483101701) (lf 3260685) (lf 9445615752638705991700) (lf 2483101701)) (node (lf 10920940896786378424328) (lf 1026927929907249210) (lf 10920940896786378424328) (lf 10920940896786378424328)) (node (lf 876635) (lf 9150539919346505515054) (lf 876635) (lf 876635)) (node (lf 66527500754985) (lf 6936669400828223897608) (lf 66527500754985) (lf 66527500754985))) (node (node (lf 81605370723245044522893318) (lf 3277117) (lf 130852890460196) (lf 81605370723245044522893318)) (node (lf 1466515) (lf 9150548914451132366872) (lf 1466515) (lf 1466515)) (node (lf 51133264076869) (lf 8412724220483030745172) (lf 51133264076869) (lf 51133264076869)) (node (lf 13503584176538450182222) (lf 8190993956846249820172) (lf 13503584176538450182222) (lf 13503584176538450182222))) (node (node (lf 10330573028832560988180) (lf 3309933) (lf 8781532987974186729532) (lf 10330573028832560988180)) (node (lf 11585104751532957909018) (lf 1117009263874179100) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 16846135515) (lf 693632411363393550) (lf 16846135515) (lf 16846135515)) (node (lf 991351) (lf 1062926485121712140) (lf 991351) (lf 991351))) (node (node (lf 15101075609) (lf 138551552344092) (lf 15101075609) (lf 15101075609)) (node (lf 12819325087) (lf 8412670153098246389800) (lf 12819325087) (lf 12819325087)) (node (lf 15101321437) (lf 17181335680) (lf 15101321437) (lf 15101321437)) (node (lf 9445872513899808129212) (lf 882783598196326414) (lf 9445872513899808129212) (lf 9445872513899808129212)))) (node (node (node (lf 13221666949) (lf 3375385) (lf 8781695095570539806740) (lf 13221666949)) (node (lf 15772016813) (lf 1008916280780783688) (lf 15772016813) (lf 15772016813)) (node (lf 5167947789) (lf 8265096210403906191418) (lf 5167947789) (lf 5167947789)) (node (lf 136904835915945) (lf 107761266884616) (lf 136904835915945) (lf 136904835915945))) (node (node (lf 10403094675) (lf 3211591) (lf 12617039932) (lf 10403094675)) (node (lf 9002839869819446395028) (lf 783718697226534940) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 1098999269653364932) (lf 9298276023513268551766) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 1941737) (lf 84671790792716) (lf 1941737) (lf 1941737))) (node (node (lf 85232590957989897477251082) (lf 3449251) (lf 1071964470836396100) (lf 85232590957989897477251082)) (node (lf 33539064504349) (lf 1144040757645852700) (lf 33539064504349) (lf 33539064504349)) (node (lf 105180088500219139439820828) (lf 1112496870032703508) (lf 105180088500219139439820828) (lf 105180088500219139439820828)) (node (lf 9445854497302812360888) (lf 9445732841830971326476) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 29139809902627) (lf 878297596123529256) (lf 29139809902627) (lf 29139809902627)) (node (lf 17248559289) (lf 9150620980841263448104) (lf 17248559289) (lf 17248559289)) (node (lf 57731139264581) (lf 135804584968262) (lf 57731139264581) (lf 57731139264581)) (node (lf 70927023808609) (lf 1062927584633487374) (lf 70927023808609) (lf 70927023808609)))) (node (node (node (lf 2751537159) (lf 3490079) (lf 7231970438291049119770) (lf 2751537159)) (node (lf 12684992677) (lf 1117010368419266646) (lf 12684992677) (lf 12684992677)) (node (lf 7449731143) (lf 9298167925027583557696) (lf 7449731143) (lf 7449731143)) (node (lf 15906726115) (lf 8560172030501967134728) (lf 15906726115) (lf 15906726115))) (node (node (lf 117108257235091) (lf 3473751) (lf 720966) (lf 117108257235091)) (node (lf 1564839) (lf 954857684640038940) (lf 1564839) (lf 1564839)) (node (lf 135254830145686) (lf 1112470480947937288) (lf 135254830145686) (lf 135254830145686)) (node (lf 2023651) (lf 8560027917512914272268) (lf 2023651) (lf 2023651))) (node (node (lf 51129237020685) (lf 3539327) (lf 1062977062656868422) (lf 51129237020685)) (node (lf 106115557187765) (lf 9150485867354883948574) (lf 106115557187765) (lf 106115557187765)) (node (lf 69825498701915) (lf 16577232932) (lf 69825498701915) (lf 69825498701915)) (node (lf 16846250171) (lf 8781316789903305113614) (lf 16846250171) (lf 16846250171))) (node (node (lf 125905692565637) (lf 1008913530458210348) (lf 125905692565637) (lf 125905692565637)) (node (lf 125908377215173) (lf 7822320301741961707564) (lf 125908377215173) (lf 125908377215173)) (node (lf 130307766132901) (lf 1153049059969204328) (lf 130307766132901) (lf 130307766132901)) (node (lf 17249067233) (lf 693635712381304852) (lf 17249067233) (lf 17249067233))))) (node (node (node (node (lf 1335429) (lf 3326211) (lf 129752305074196) (lf 1335429)) (node (lf 15503515783) (lf 963877534721294388) (lf 15503515783) (lf 15503515783)) (node (lf 57729259970569) (lf 9371954890327439704108) (lf 57729259970569) (lf 57729259970569)) (node (lf 108203214782563847118569510) (lf 5682263782215928414216) (lf 108203214782563847118569510) (lf 108203214782563847118569510))) (node (node (lf 221195) (lf 3359031) (lf 8560289133987883630618) (lf 221195)) (node (lf 16040452239) (lf 7895981166252251250712) (lf 16040452239) (lf 16040452239)) (node (lf 102157552558725185994768402) (lf 9371972920119112007752) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 139104127639781) (lf 8781713103371979554824) (lf 139104127639781) (lf 139104127639781))) (node (node (lf 10671546515) (lf 3539297) (lf 130856782774366) (lf 10671546515)) (node (lf 16711622837) (lf 1144016568389681180) (lf 16711622837) (lf 16711622837)) (node (lf 66526426767385) (lf 135799081844748) (lf 66526426767385) (lf 66526426767385)) (node (lf 7852433461) (lf 882782497476739084) (lf 7852433461) (lf 7852433461))) (node (node (lf 14966579351) (lf 107213926793244) (lf 9445804944504986124382) (lf 14966579351)) (node (lf 8523358271) (lf 7896044225443127574568) (lf 8523358271) (lf 8523358271)) (node (lf 1843297) (lf 14898937907) (lf 1843297) (lf 1843297)) (node (lf 141304224719069) (lf 9530032142) (lf 141304224719069) (lf 141304224719069)))) (node (node (node (lf 4630618117) (lf 3326223) (lf 1071938082557181972) (lf 4630618117)) (node (lf 101716168319113) (lf 1144021520219095098) (lf 101716168319113) (lf 101716168319113)) (node (lf 1794253) (lf 7822320306140008218676) (lf 1794253) (lf 1794253)) (node (lf 57731139051561) (lf 8191047997842755108872) (lf 57731139051561) (lf 57731139051561))) (node (node (lf 113261375897743) (lf 3408193) (lf 8117450188125295378468) (lf 113261375897743)) (node (lf 93091568025198314593337364) (lf 9150620972045170425880) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 64327403610133) (lf 9371954912317672259668) (lf 64327403610133) (lf 64327403610133)) (node (lf 110621361574202983892762670) (lf 6051198665889813790732) (lf 110621361574202983892762670) (lf 110621361574202983892762670))) (node (node (lf 10268893333) (lf 3244399) (lf 1071960072789737532) (lf 10268893333)) (node (lf 12685107355) (lf 1144031961552699420) (lf 12685107355) (lf 12685107355)) (node (lf 14967070875) (lf 9529876494) (lf 14967070875) (lf 14967070875)) (node (lf 2040055) (lf 999876089399148556) (lf 2040055) (lf 2040055))) (node (node (lf 123158188507288) (lf 878300893987373086) (lf 123158188507288) (lf 123158188507288)) (node (lf 17114325151) (lf 8412679160297501147176) (lf 17114325151) (lf 17114325151)) (node (lf 1843421) (lf 135802303070268) (lf 1843421) (lf 1843421)) (node (lf 70927023726687) (lf 8707745986390446866446) (lf 70927023726687) (lf 70927023726687)))) (node (node (node (lf 4764803079) (lf 3490073) (lf 738675007189975066) (lf 4764803079)) (node (lf 102266259734690) (lf 1135017070347386952) (lf 102266259734690) (lf 102266259734690)) (node (lf 1679557) (lf 9298113878533520130106) (lf 1679557) (lf 1679557)) (node (lf 136904835899593) (lf 122054918258696) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 7748434236364146507923) (lf 3342663) (lf 127555966140476) (lf 7748434236364146507923)) (node (lf 466967) (lf 954855485616750620) (lf 466967) (lf 466967)) (node (lf 9003002017000365523092) (lf 9298276029010826690656) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 1007733) (lf 693631314334793740) (lf 1007733) (lf 1007733))) (node (node (lf 102265185853586) (lf 3187075) (lf 8707854102468317904964) (lf 102265185853586)) (node (lf 68723570860061) (lf 7822176178857304195102) (lf 68723570860061) (lf 68723570860061)) (node (lf 105181121531399715324264476) (lf 12013748250) (lf 105181121531399715324264476) (lf 105181121531399715324264476)) (node (lf 2056315) (lf 8781713105571002810380) (lf 2056315) (lf 2056315))) (node (node (lf 55528894308389) (lf 954870334661230632) (lf 55528894308389) (lf 55528894308389)) (node (lf 680003) (lf 9372080988917983051816) (lf 680003) (lf 680003)) (node (lf 59930430971973) (lf 120952453791795) (lf 59930430971973) (lf 59930430971973)) (node (lf 70926889590849) (lf 8560280120191559106574) (lf 70926889590849) (lf 70926889590849)))) (node (node (node (lf 40134926082057) (lf 3375401) (lf 8560136011600552755226) (lf 40134926082057)) (node (lf 15906349229) (lf 1035951072684589152) (lf 15906349229) (lf 15906349229)) (node (lf 7449731087) (lf 8265096218100487585864) (lf 7449731087) (lf 7449731087)) (node (lf 16846282987) (lf 1044909887320539144) (lf 16846282987) (lf 16846282987))) (node (node (lf 117110136283269) (lf 3277145) (lf 15838576710) (lf 117110136283269)) (node (lf 2023591) (lf 1135001672419213340) (lf 2023591) (lf 2023591)) (node (lf 48934106603545) (lf 16577003528) (lf 48934106603545) (lf 48934106603545)) (node (lf 2056403) (lf 103363488743436) (lf 2056403) (lf 2056403))) (node (node (lf 10478164998020038606868) (lf 878294296514854936) (lf 999920069864292440) (lf 10478164998020038606868)) (node (lf 139100906021045) (lf 9150539910550412492830) (lf 139100906021045) (lf 139100906021045)) (node (lf 69825498701855) (lf 12617932860) (lf 69825498701855) (lf 69825498701855)) (node (lf 70926889607277) (lf 7231817309306648477710) (lf 70926889607277) (lf 70926889607277))) (node (node (lf 8412490009117514285188) (lf 1135014320024813612) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 8412634141899923931268) (lf 8486403088396713525292) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 134706081079493) (lf 5460866824533992112136) (lf 134706081079493) (lf 134706081079493)) (node (lf 141304224751841) (lf 8707556838504631844884) (lf 141304224751841) (lf 141304224751841)))))) (node (node (node (node (node (lf 90117) (lf 17249018081) (lf 7231862348601457147924) (lf 90117)) (node (lf 3154452519) (lf 954870335063883822) (lf 3154452519) (lf 3154452519)) (node (lf 98530627489893313900199942) (lf 8265096202707324796972) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 9003074085041039229092) (lf 630578719320277000) (lf 9003074085041039229092) (lf 9003074085041039229092))) (node (node (lf 92919001325701) (lf 3457325) (lf 999883785980395546) (lf 92919001325701)) (node (lf 130304812884109) (lf 1117018065000661092) (lf 130304812884109) (lf 130304812884109)) (node (lf 14966972559) (lf 9371900862525073948744) (lf 14966972559) (lf 14966972559)) (node (lf 59930565189677) (lf 1044909887320686600) (lf 59930565189677) (lf 59930565189677))) (node (node (lf 954862087049461892) (lf 3293533) (lf 15570108504) (lf 954862087049461892)) (node (lf 3825639465) (lf 1135002771930857500) (lf 3825639465) (lf 3825639465)) (node (lf 48934106505241) (lf 1112511162878771208) (lf 48934106505241) (lf 48934106505241)) (node (lf 9224480056518695862450) (lf 122055186694156) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 52228882915351) (lf 900827138058944536) (lf 1062971565098647640) (lf 52228882915351)) (node (lf 139100905971885) (lf 7379472340983537303592) (lf 139100905971885) (lf 139100905971885)) (node (lf 105785658228184424395685918) (lf 16577495108) (lf 105785658228184424395685918) (lf 105785658228184424395685918)) (node (lf 70926889361469) (lf 8559982882616152113166) (lf 70926889361469) (lf 70926889361469)))) (node (node (node (lf 1335443) (lf 3211529) (lf 8117414150532183326740) (lf 1335443)) (node (lf 57728185999397) (lf 1135014320561684532) (lf 57728185999397) (lf 57728185999397)) (node (lf 15638012041) (lf 9371981911925203976236) (lf 15638012041) (lf 15638012041)) (node (lf 1108016365787996326) (lf 666607517547266056) (lf 1108016365787996326) (lf 1108016365787996326))) (node (node (lf 11543879812) (lf 3522871) (lf 107763145932836) (lf 11543879812)) (node (lf 434227) (lf 9371846792941266337816) (lf 434227) (lf 434227)) (node (lf 14430134419) (lf 9372081006510169096264) (lf 14430134419) (lf 14430134419)) (node (lf 16980484269) (lf 6051171644292049518604) (lf 16980484269) (lf 16980484269))) (node (node (lf 7895918115861830975622) (lf 3457383) (lf 130857722298476) (lf 7895918115861830975622)) (node (lf 16711622825) (lf 1035937872303685660) (lf 16711622825) (lf 16711622825)) (node (lf 103972048137830297449857048) (lf 1062926485121556492) (lf 103972048137830297449857048) (lf 103972048137830297449857048)) (node (lf 16980549861) (lf 8707745985290935238668) (lf 16980549861) (lf 16980549861))) (node (node (lf 122606218076303) (lf 109964249595932) (lf 122606218076303) (lf 122606218076303)) (node (lf 8523341871) (lf 7822320299542938452008) (lf 8523341871) (lf 8523341871)) (node (lf 1585320401457348696) (lf 16577790056) (lf 1585320401457348696) (lf 1585320401457348696)) (node (lf 139104664527069) (lf 129751902421006) (lf 139104664527069) (lf 139104664527069)))) (node (node (node (lf 10000343173) (lf 3522833) (lf 1153002877057957908) (lf 10000343173)) (node (lf 1044936279962468516) (lf 1026927930309902400) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 1794243) (lf 9298113875234985246772) (lf 1794243) (lf 1794243)) (node (lf 13282196222757233557544) (lf 738665110377365512) (lf 13282196222757233557544) (lf 13282196222757233557544))) (node (node (lf 18253709320) (lf 3178821) (lf 1071946878650204196) (lf 18253709320)) (node (lf 103915996881045) (lf 963857187447488540) (lf 103915996881045) (lf 103915996881045)) (node (lf 121510330785989) (lf 9372081013107238862932) (lf 121510330785989) (lf 121510330785989)) (node (lf 16040911023) (lf 666609716570521612) (lf 16040911023) (lf 16040911023))) (node (node (lf 101715094446217) (lf 3391859) (lf 990899676335620164) (lf 101715094446217)) (node (lf 9224227824150620029082) (lf 1144037459110920220) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 68725718605909) (lf 1044913185855266830) (lf 68725718605909) (lf 68725718605909)) (node (lf 70926621024345) (lf 8560280119092047478796) (lf 70926621024345) (lf 70926621024345))) (node (node (lf 10699552943005363372067) (lf 963877533244899358) (lf 10699552943005363372067) (lf 10699552943005363372067)) (node (lf 1441222253865320508) (lf 8486511172588747358248) (lf 1441222253865320508) (lf 1441222253865320508)) (node (lf 15504023779) (lf 107764152729668) (lf 15504023779) (lf 15504023779)) (node (lf 9445881521099733975230) (lf 999877188910628878) (lf 9445881521099733975230) (lf 9445881521099733975230)))) (node (node (node (lf 10134560903) (lf 3277083) (lf 10335485978) (lf 10134560903)) (node (lf 1417261) (lf 1035944475614822484) (lf 1417261) (lf 1417261)) (node (lf 15906480325) (lf 9150620990736868098106) (lf 15906480325) (lf 15906480325)) (node (lf 136904835670185) (lf 846751501434454024) (lf 136904835670185) (lf 136904835670185))) (node (node (lf 46732801187861) (lf 3293515) (lf 13154058308) (lf 46732801187861)) (node (lf 1564857) (lf 1116985074618007580) (lf 1564857) (lf 1564857)) (node (lf 52232641372183) (lf 9372063007504822370404) (lf 52232641372183) (lf 52232641372183)) (node (lf 111830139851395718072385586) (lf 8781343810401557757964) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 15944730714125) (lf 3441021) (lf 9445804930211334963268) (lf 15944730714125)) (node (lf 68723839311917) (lf 8264916051025648255006) (lf 68723839311917) (lf 68723839311917)) (node (lf 9298167940976811344076) (lf 135800021368858) (lf 9298167940976811344076) (lf 9298167940976811344076)) (node (lf 17114833147) (lf 6936642382528994508814) (lf 17114833147) (lf 17114833147))) (node (node (lf 99517145063587) (lf 1116999921246863400) (lf 99517145063587) (lf 99517145063587)) (node (lf 55531042054213) (lf 7084387488397454164012) (lf 55531042054213) (lf 55531042054213)) (node (lf 107598678076773038304280612) (lf 135805256138840) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 14167680481138641207360) (lf 8781650056275731136526) (lf 14167680481138641207360) (lf 14167680481138641207360))))) (node (node (node (node (lf 155655) (lf 9482770506747171569856) (lf 103364025614356) (lf 155655)) (node (lf 11745435815) (lf 1116999921649516590) (lf 11745435815) (lf 11745435815)) (node (lf 57729259987013) (lf 8265105209906579554348) (lf 57729259987013) (lf 57729259987013)) (node (lf 9003074085041038983332) (lf 8707493781512778776584) (lf 9003074085041038983332) (lf 9003074085041038983332))) (node (node (lf 900803497552822404) (lf 3506479) (lf 1044919782925336602) (lf 900803497552822404)) (node (lf 1360147564766552078) (lf 1135033563021803622) (lf 1360147564766552078) (lf 1360147564766552078)) (node (lf 1843407) (lf 9150548940839411433544) (lf 1843407) (lf 1843407)) (node (lf 13429788191944845590572) (lf 8781641045777941495816) (lf 13429788191944845590572) (lf 13429788191944845590572))) (node (node (lf 5838675991) (lf 3244383) (lf 122060555403356) (lf 5838675991)) (node (lf 4362543129) (lf 864793387331960860) (lf 4362543129) (lf 4362543129)) (node (lf 53332287332377) (lf 1112473779751305228) (lf 53332287332377) (lf 53332287332377)) (node (lf 8121131093) (lf 140746884644876) (lf 8121131093) (lf 8121131093))) (node (node (lf 10551960982613777399830) (lf 1026927927625547800) (lf 8781650099156684619868) (lf 10551960982613777399830)) (node (lf 1135012671898730668) (lf 9150359772062875484200) (lf 1135012671898730668) (lf 1135012671898730668)) (node (lf 140202699579551) (lf 720947) (lf 140202699579551) (lf 140202699579551)) (node (lf 114852565098911132447113276) (lf 738668408912248846) (lf 114852565098911132447113276) (lf 114852565098911132447113276)))) (node (node (node (lf 1089541) (lf 3178765) (lf 8191237155624174780436) (lf 1089541)) (node (lf 10920940888539839889416) (lf 954870335869190202) (lf 10920940888539839889416) (lf 10920940888539839889416)) (node (lf 876621) (lf 7896107279136445759534) (lf 876621) (lf 876621)) (node (lf 57731273498697) (lf 8707529810309797806088) (lf 57731273498697) (lf 57731273498697))) (node (node (lf 112161729912964) (lf 3506491) (lf 122056797306916) (lf 112161729912964)) (node (lf 1482931) (lf 8265105198911463276568) (lf 1482931) (lf 1482931)) (node (lf 51133264076883) (lf 9150548947436481200212) (lf 51133264076883) (lf 51133264076883)) (node (lf 69826438324327) (lf 639588117598289932) (lf 69826438324327) (lf 69826438324327))) (node (node (lf 48932092846101) (lf 3195245) (lf 882808886963765308) (lf 48932092846101)) (node (lf 11584834534455804051482) (lf 1008922871206674460) (lf 11584834534455804051482) (lf 11584834534455804051482)) (node (lf 6376087579) (lf 1112519959240359948) (lf 6376087579) (lf 6376087579)) (node (lf 16443547829) (lf 990868890010042380) (lf 16443547829) (lf 16443547829))) (node (node (lf 12953313433) (lf 125357412614172) (lf 12953313433) (lf 12953313433)) (node (lf 12953575583) (lf 9371846801737359360040) (lf 12953575583) (lf 12953575583)) (node (lf 1585337444088905816) (lf 15973376110) (lf 1585337444088905816) (lf 1585337444088905816)) (node (lf 9445872513900345131228) (lf 846754801177296910) (lf 9445872513900345131228) (lf 9445872513900345131228)))) (node (node (node (lf 11074117765) (lf 3277077) (lf 9445723839029763080212) (lf 11074117765)) (node (lf 1044936279962452104) (lf 1144021520621748288) (lf 1044936279962452104) (lf 1044936279962452104)) (node (lf 1679437) (lf 9150620987438333214772) (lf 1679437) (lf 1679437)) (node (lf 16712016103) (lf 8707601867903835865096) (lf 16712016103) (lf 16712016103))) (node (node (lf 1812127763) (lf 3293509) (lf 8707854084876131860516) (lf 1812127763)) (node (lf 6936804533563976614036) (lf 1134993975837704220) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 121510330671253) (lf 9298167937122211463254) (lf 121510330671253) (lf 121510330671253)) (node (lf 1958125) (lf 8707529812508821061644) (lf 1958125) (lf 1958125))) (node (node (lf 32437673631771) (lf 3375481) (lf 990899676335767620) (lf 32437673631771)) (node (lf 35738222026781) (lf 1144039658134208540) (lf 35738222026781) (lf 35738222026781)) (node (lf 68725987057693) (lf 16577101844) (lf 68725987057693) (lf 68725987057693)) (node (lf 113643491687329514818043960) (lf 8560289126291302236172) (lf 113643491687329514818043960) (lf 113643491687329514818043960))) (node (node (lf 1368227) (lf 1135014319085289502) (lf 1368227) (lf 1368227)) (node (lf 17248559295) (lf 8486529186987256873000) (lf 17248559295) (lf 17248559295)) (node (lf 8634112179769926238370) (lf 5906153523) (lf 8634112179769926238370) (lf 8634112179769926238370)) (node (lf 70927023841401) (lf 990869989521817614) (lf 70927023841401) (lf 70927023841401)))) (node (node (node (lf 747680011046158471) (lf 3490077) (lf 129752707727386) (lf 747680011046158471)) (node (lf 59927477723149) (lf 1008923977362178134) (lf 59927477723149) (lf 59927477723149)) (node (lf 15906480269) (lf 8265105220901695832128) (lf 15906480269) (lf 15906480269)) (node (lf 7315742819) (lf 8781496930589865377800) (lf 7315742819) (lf 7315742819))) (node (node (lf 83418980840616371454885892) (lf 3490133) (lf 129755526299716) (lf 83418980840616371454885892)) (node (lf 1564851) (lf 837764092583575580) (lf 1564851) (lf 1564851)) (node (lf 135254830145746) (lf 135805524607027) (lf 135254830145746) (lf 135254830145746)) (node (lf 2007251) (lf 738667310608580620) (lf 2007251) (lf 2007251))) (node (node (lf 51129237069837) (lf 3383707) (lf 1044956066809086022) (lf 51129237069837)) (node (lf 68723570745373) (lf 7896107270340352737310) (lf 68723570745373) (lf 68723570745373)) (node (lf 1135028616763703500) (lf 1112518860668239898) (lf 1135028616763703500) (lf 1135028616763703500)) (node (lf 17114816747) (lf 8191020979543525720078) (lf 17114816747) (lf 17114816747))) (node (node (lf 99517145063557) (lf 878304193461829676) (lf 99517145063557) (lf 99517145063557)) (node (lf 97926681115941660810297348) (lf 9150449846254446313516) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 130307497681061) (lf 1112516666208354398) (lf 130307497681061) (lf 130307497681061)) (node (lf 141304359002305) (lf 6936669407425293664276) (lf 141304359002305) (lf 141304359002305))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3252619) (lf 120956211920916) (lf 77978150488493595035746308)) (node (lf 15503515811) (lf 878307492533633076) (lf 15503515811) (lf 15503515811)) (node (lf 57729259986953) (lf 8412724198492798189612) (lf 57729259986953) (lf 57729259986953)) (node (lf 57731273252903) (lf 78074452492296) (lf 57731273252903) (lf 57731273252903))) (node (node (lf 900812294652502148) (lf 3473717) (lf 8560280126788628873242) (lf 900812294652502148)) (node (lf 16040452263) (lf 1144052852273938499) (lf 16040452263) (lf 16040452263)) (node (lf 123159128408264) (lf 9371954905720602493000) (lf 123159128408264) (lf 123159128408264)) (node (lf 13429788191944442740780) (lf 8781650052977196253192) (lf 13429788191944442740780) (lf 13429788191944442740780))) (node (node (lf 10671562903) (lf 3440993) (lf 140752253354076) (lf 10671562903)) (node (lf 12953526453) (lf 1026922976333217820) (lf 12953526453) (lf 12953526453)) (node (lf 66526963769417) (lf 16577036300) (lf 66526963769417) (lf 66526963769417)) (node (lf 8389566517) (lf 8117414146134136815628) (lf 8389566517) (lf 8389566517))) (node (node (lf 12819095707) (lf 1144021517937393688) (lf 8707908159957497610334) (lf 12819095707)) (node (lf 4362592315) (lf 8412526037910170271784) (lf 4362592315) (lf 4362592315)) (node (lf 9371954918371161129118) (lf 14764703795) (lf 9371954918371161129118) (lf 9371954918371161129118)) (node (lf 139105067180253) (lf 8707601871202370748430) (lf 139105067180253) (lf 139105067180253)))) (node (node (node (lf 4630585349) (lf 3293453) (lf 81369766608916) (lf 4630585349)) (node (lf 92919941079177) (lf 1035935129162006586) (lf 92919941079177) (lf 92919941079177)) (node (lf 99740291233317385855844362) (lf 7084387492795500675124) (lf 99740291233317385855844362) (lf 99740291233317385855844362)) (node (lf 57731273269289) (lf 693629114103578632) (lf 57731273269289) (lf 57731273269289))) (node (node (lf 95668115988614) (lf 3309885) (lf 140748495257636) (lf 95668115988614)) (node (lf 1482805) (lf 8486511163792654336024) (lf 1482805) (lf 1482805)) (node (lf 64327672078421) (lf 8486511196778003169364) (lf 64327672078421) (lf 64327672078421)) (node (lf 13503516619794991923246) (lf 8707502790911056789516) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 84628054252196339615170568) (lf 3342701) (lf 9445615774628938547260) (lf 84628054252196339615170568)) (node (lf 12819341499) (lf 1135023662652096540) (lf 12819341499) (lf 12819341499)) (node (lf 14832853147) (lf 693632415926796302) (lf 14832853147) (lf 14832853147)) (node (lf 1040503) (lf 1071933684510670860) (lf 1040503) (lf 1040503))) (node (node (lf 12886196376) (lf 139651063988252) (lf 12886196376) (lf 12886196376)) (node (lf 17114325179) (lf 9150539916047970631720) (lf 17114325179) (lf 17114325179)) (node (lf 1843423) (lf 17180917879) (lf 1843423) (lf 1843423)) (node (lf 9335178535360133824700) (lf 8117450176030667472910) (lf 9335178535360133824700) (lf 9335178535360133824700)))) (node (node (node (lf 13221798021) (lf 3408153) (lf 90170288537626) (lf 13221798021)) (node (lf 15772115117) (lf 1026930679290298440) (lf 15772115117) (lf 15772115117)) (node (lf 7315628109) (lf 8412670162993851039802) (lf 7315628109) (lf 7315628109)) (node (lf 16712016101) (lf 9127378952) (lf 16712016101) (lf 16712016101))) (node (node (lf 14161191059) (lf 3227975) (lf 12617187388) (lf 14161191059)) (node (lf 9002857884217955877012) (lf 837761893560287260) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 990909030104334484) (lf 9150612004428334268512) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 2105581) (lf 6936669403027247153164) (lf 2105581) (lf 2105581))) (node (node (lf 85232590957988797898440714) (lf 3473785) (lf 1153029265337024580) (lf 85232590957988797898440714)) (node (lf 68723570860085) (lf 1135043453861691420) (lf 68723570860085) (lf 68723570860085)) (node (lf 105181121531399715726983196) (lf 98416223518740) (lf 105181121531399715726983196) (lf 105181121531399715726983196)) (node (lf 1153058410315284664) (lf 8707908114877520871436) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 55528088969251) (lf 878300894658461736) (lf 55528088969251) (lf 55528088969251)) (node (lf 1153027620231151800) (lf 9371981909726180720680) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 59930162520133) (lf 135805524607046) (lf 59930162520133) (lf 59930162520133)) (node (lf 70927023808577) (lf 1071934784022446094) (lf 70927023808577) (lf 70927023808577)))) (node (node (node (lf 2751668233) (lf 3457315) (lf 846761397039104026) (lf 2751668233)) (node (lf 11611185293) (lf 1135024766928781398) (lf 11611185293) (lf 11611185293)) (node (lf 5302181903) (lf 9371954901322555981888) (lf 5302181903) (lf 5302181903)) (node (lf 16846266603) (lf 74772696842248) (lf 16846266603) (lf 16846266603))) (node (node (lf 117110136283283) (lf 3490135) (lf 14764703814) (lf 117110136283283)) (node (lf 1564823) (lf 1008900880973791260) (lf 1564823) (lf 1564823)) (node (lf 53332287348821) (lf 9127223304) (lf 53332287348821) (lf 53332287348821)) (node (lf 2023635) (lf 8707601870102859120652) (lf 2023635) (lf 2023635))) (node (node (lf 51131384569877) (lf 3309953) (lf 1071984262045827142) (lf 51131384569877)) (node (lf 106115557187757) (lf 9371846796239801221150) (lf 106115557187757) (lf 106115557187757)) (node (lf 53332690034719) (lf 882803944261713956) (lf 53332690034719) (lf 53332690034719)) (node (lf 16846119099) (lf 9445399576558056931342) (lf 16846119099) (lf 16846119099))) (node (node (lf 125906229436549) (lf 1026927928967725100) (lf 125906229436549) (lf 125906229436549)) (node (lf 125907571875973) (lf 7896107278036934131756) (lf 125907571875973) (lf 125907571875973)) (node (lf 134705812644037) (lf 1153057309863182440) (lf 134705812644037) (lf 134705812644037)) (node (lf 17249067201) (lf 8117261028144852451348) (lf 17249067201) (lf 17249067201))))) (node (node (node (node (lf 1597573) (lf 3514795) (lf 130851816718356) (lf 1597573)) (node (lf 8486285992611741450374) (lf 1008913530995081268) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 57730333745161) (lf 8486529189186280128556) (lf 57730333745161) (lf 57730333745161)) (node (lf 131407277777063) (lf 6051198663690790535176) (lf 131407277777063) (lf 131407277777063))) (node (node (lf 1155085) (lf 3408183) (lf 8707863086577828479002) (lf 1155085)) (node (lf 131403384938639) (lf 8412490000317058220056) (lf 131403384938639) (lf 131403384938639)) (node (lf 14430150867) (lf 9150620998433449492552) (lf 14430150867) (lf 14430150867)) (node (lf 16980484325) (lf 9445795890026731372552) (lf 16980484325) (lf 16980484325))) (node (node (lf 14429642899) (lf 3391845) (lf 140752387571806) (lf 14429642899)) (node (lf 12953526441) (lf 954873077803057180) (lf 12953526441) (lf 12953526441)) (node (lf 103972048137830297584173128) (lf 98415686647820) (lf 103972048137830297584173128) (lf 103972048137830297584173128)) (node (lf 16980582645) (lf 882782498684698636) (lf 16980582645) (lf 16980582645))) (node (node (lf 12819095695) (lf 107214061027356) (lf 12819095695) (lf 12819095695)) (node (lf 4228341807) (lf 9150422822457658785832) (lf 4228341807) (lf 4228341807)) (node (lf 53332690051161) (lf 14899634270) (lf 53332690051161) (lf 53332690051161)) (node (lf 141304224719037) (lf 9530179598) (lf 141304224719037) (lf 141304224719037)))) (node (node (node (lf 2483200005) (lf 3375377) (lf 990873288056700948) (lf 2483200005)) (node (lf 128105521160357) (lf 900827140743299136) (lf 128105521160357) (lf 128105521160357)) (node (lf 1925325) (lf 7896107282434980642868) (lf 1925325) (lf 1925325)) (node (lf 66527500509225) (lf 8559982879317617229832) (lf 66527500509225) (lf 66527500509225))) (node (node (lf 927837191354310790) (lf 3440961) (lf 8191237164420267802660) (lf 927837191354310790)) (node (lf 93091568007182266614972436) (lf 756691601501437980) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (node (lf 51132995510293) (lf 8486529211176512684116) (lf 51132995510293) (lf 51132995510293)) (node (lf 16040943847) (lf 81373255860236) (lf 16040943847) (lf 16040943847))) (node (node (lf 84122774184073) (lf 3285391) (lf 990895278289256508) (lf 84122774184073)) (node (lf 16845873339) (lf 1026943867054456860) (lf 16845873339) (lf 16845873339)) (node (lf 14698569883) (lf 12013649934) (lf 14698569883) (lf 14698569883)) (node (lf 2089207) (lf 1044912086343942156) (lf 2089207) (lf 2089207))) (node (node (lf 15033958552) (lf 878304192522305566) (lf 15033958552) (lf 15033958552)) (node (lf 1581121) (lf 8486466136592473571368) (lf 1581121) (lf 1581121)) (node (lf 17248821469) (lf 135802303217724) (lf 17248821469) (lf 17248821469)) (node (lf 115457138711704186634747966) (lf 8781532962685419290638) (lf 115457138711704186634747966) (lf 115457138711704186634747966)))) (node (node (node (lf 4764852231) (lf 3522841) (lf 8707601877799440515098) (lf 4764852231)) (node (lf 128654538801314) (lf 1144024269602144328) (lf 128654538801314) (lf 128654538801314)) (node (lf 1810637) (lf 9371900854828492554298) (lf 1810637) (lf 1810637)) (node (lf 136904835899561) (lf 127552476479496) (lf 136904835899561) (lf 136904835899561))) (node (node (lf 1220629) (lf 3162443) (lf 129754989428796) (lf 1220629)) (node (lf 516135) (lf 963862685005709340) (lf 516135) (lf 516135)) (node (lf 1098999269653250196) (lf 9372063005305799114848) (lf 1098999269653250196) (lf 1098999269653250196)) (node (lf 958563) (lf 8117261023746805940236) (lf 958563) (lf 958563))) (node (node (lf 119857371898002) (lf 3219847) (lf 8560289157077627813956) (lf 119857371898002)) (node (lf 35738221977645) (lf 9297915704756752678942) (lf 35738221977645) (lf 35738221977645)) (node (lf 123709890978005) (lf 16577151002) (lf 123709890978005) (lf 123709890978005)) (node (lf 8523849851) (lf 9445795892225754628108) (lf 8523849851) (lf 8523849851))) (node (node (lf 55528894341157) (lf 963877533915988008) (lf 55528894341157) (lf 55528894341157)) (node (lf 1614019) (lf 6862999537914772619308) (lf 1614019) (lf 1614019)) (node (lf 59930430971941) (lf 120958292295768) (lf 59930430971941) (lf 59930430971941)) (node (lf 70926889394241) (lf 8781641049076476379150) (lf 70926889394241) (lf 70926889394241)))) (node (node (node (lf 79791760605869319544422404) (lf 3408169) (lf 8781496940485470027802) (lf 79791760605869319544422404)) (node (lf 15906218125) (lf 1117015865977405536) (lf 15906218125) (lf 15906218125)) (node (lf 1827023) (lf 8412670170690432434248) (lf 1827023) (lf 1827023)) (node (lf 1958123) (lf 1062924286098456584) (lf 1958123) (lf 1958123))) (node (node (lf 810731505810817156) (lf 3178845) (lf 15972810822) (lf 810731505810817156)) (node (lf 2023575) (lf 1144008871808172060) (lf 2023575) (lf 2023575)) (node (lf 53332287348809) (lf 1112492471180820488) (lf 53332287348809) (lf 53332287348809)) (node (lf 2056371) (lf 107761535320076) (lf 2056371) (lf 2056371))) (node (node (lf 10478164998020038606860) (lf 878296495538143256) (lf 1044956066809086040) (lf 10478164998020038606860)) (node (lf 139100906021037) (lf 9298113863140357341214) (lf 139100906021037) (lf 139100906021037)) (node (lf 69825364418591) (lf 12617441340) (lf 69825364418591) (lf 69825364418591)) (node (lf 68727732019293) (lf 693632412638461966) (lf 68727732019293) (lf 68727732019293))) (node (node (lf 8412526037914533249156) (lf 1144021519279570988) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 8412670170696942895236) (lf 9150485875051465343020) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 134706081079461) (lf 5682227753418909384712) (lf 134706081079461) (lf 134706081079461)) (node (lf 141304224751809) (lf 8781343814799604269076) (lf 141304224751809) (lf 141304224751809)))))) (node (node (node (node (node (lf 155653) (lf 17249018049) (lf 738671707447132180) (lf 155653)) (node (lf 6912548903) (lf 963877534318641198) (lf 6912548903) (lf 6912548903)) (node (lf 98531217785703672605851654) (lf 8412670155297269645356) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 8707908163813707907236) (lf 630578720528236552) (lf 8707908163813707907236) (lf 8707908163813707907236))) (node (node (lf 110511187370117) (lf 3359023) (lf 1044919782925189146) (lf 110511187370117)) (node (lf 1062952877763625100) (lf 1135032463510175844) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 16040714383) (lf 8265105225299742343240) (lf 16040714383) (lf 16040714383)) (node (lf 68726792478765) (lf 1062924286098604040) (lf 68726792478765) (lf 68726792478765))) (node (node (lf 954862087250813060) (lf 3342685) (lf 15838576728) (lf 954862087250813060)) (node (lf 3825639449) (lf 837768490630152220) (lf 3825639449) (lf 3825639449)) (node (lf 66526426882073) (lf 1112519958971924488) (lf 66526426882073) (lf 66526426882073)) (node (lf 2007157) (lf 127552744914956) (lf 2007157) (lf 2007157))) (node (node (lf 34636696870927) (lf 954870333587488792) (lf 1153043558988234840) (lf 34636696870927)) (node (lf 864795044787683500) (lf 7895981175048344272936) (lf 864795044787683500) (lf 864795044787683500)) (node (lf 140202833862871) (lf 573491) (lf 140202833862871) (lf 140202833862871)) (node (lf 68726792364093) (lf 9445426598155821203470) (lf 68726792364093) (lf 68726792364093)))) (node (node (node (lf 1597587) (lf 3260681) (lf 882786895523250196) (lf 1597587)) (node (lf 57727112224777) (lf 1144021519816441908) (lf 57727112224777) (lf 57727112224777)) (node (lf 127556839309448) (lf 9298276000423524368428) (lf 127556839309448) (lf 127556839309448)) (node (lf 1108016365720846502) (lf 8117233999950018412552) (lf 1108016365720846502) (lf 1108016365720846502))) (node (node (lf 13691363460) (lf 3359035) (lf 11006427172) (lf 13691363460)) (node (lf 483379) (lf 7896161310237346398232) (lf 483379) (lf 483379)) (node (lf 14698569875) (lf 8265105231896812109908) (lf 14698569875) (lf 14698569875)) (node (lf 139104127590573) (lf 78074720927756) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 1253401) (lf 3539303) (lf 140753327095916) (lf 1253401)) (node (lf 16711622809) (lf 1117002666804314140) (lf 16711622809) (lf 16711622809)) (node (lf 1794139) (lf 1062926485860220940) (lf 1794139) (lf 1794139)) (node (lf 16980549845) (lf 8781532961585907662860) (lf 16980549845) (lf 16980549845))) (node (node (lf 122606218043535) (lf 116561319460892) (lf 122606218043535) (lf 122606218043535)) (node (lf 8523341855) (lf 8412616109902717845544) (lf 8523341855) (lf 8523341855)) (node (lf 12987084341976450695256) (lf 15839158380) (lf 12987084341976450695256) (lf 12987084341976450695256)) (node (lf 139104664527037) (lf 130851414065166) (lf 139104664527037) (lf 139104664527037)))) (node (node (node (lf 11074084997) (lf 3178773) (lf 8560280123490093989908) (lf 11074084997)) (node (lf 1044928033423917192) (lf 1035935129564659776) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 1925315) (lf 8265105214304626065460) (lf 1925315) (lf 1925315)) (node (lf 15638257893) (lf 738665111585325064) (lf 15638257893) (lf 15638257893))) (node (node (lf 1204243) (lf 3195205) (lf 990882084149723172) (lf 1204243)) (node (lf 134702859460773) (lf 1008893184392282140) (lf 134702859460773) (lf 134702859460773)) (node (lf 121510330785941) (lf 8412724221582542372950) (lf 121510330785941) (lf 121510330785941)) (node (lf 17114718415) (lf 8117234002149041668108) (lf 17114718415) (lf 17114718415))) (node (node (lf 12416393353) (lf 3424627) (lf 1044942872669372484) (lf 12416393353)) (node (lf 1548349) (lf 1035953265466703900) (lf 1548349) (lf 1548349)) (node (lf 68725718605853) (lf 1044913186862333966) (lf 68725718605853) (lf 68725718605853)) (node (lf 113643749955258445950943320) (lf 8707854071681992327180) (lf 113643749955258445950943320) (lf 113643749955258445950943320))) (node (node (lf 11208532131) (lf 1008913529518686238) (lf 11208532131) (lf 11208532131)) (node (lf 1441222253865320504) (lf 9150593959243499175976) (lf 1441222253865320504) (lf 1441222253865320504)) (node (lf 15772459235) (lf 135802840088644) (lf 15772459235) (lf 15772459235)) (node (lf 9445881518900173848766) (lf 1044913185855422478) (lf 9445881518900173848766) (lf 9445881518900173848766)))) (node (node (node (lf 11208302727) (lf 3293467) (lf 120956614574106) (lf 11208302727)) (node (lf 33538124849165) (lf 1117009268907638868) (lf 33538124849165) (lf 33538124849165)) (node (lf 13758931085) (lf 9298276008120105762874) (lf 13758931085) (lf 13758931085)) (node (lf 9150634525732254580904) (lf 8117414143935113560072) (lf 9150634525732254580904) (lf 9150634525732254580904))) (node (node (lf 83417800140907063963435012) (lf 3342667) (lf 120959433146436) (lf 83417800140907063963435012)) (node (lf 1515687) (lf 1134999473395925020) (lf 1515687) (lf 1515687)) (node (lf 103367511432038939215151126) (lf 9372081021903331885156) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 2023669) (lf 9445426597056309575692) (lf 2023669) (lf 2023669))) (node (node (lf 33537051025429) (lf 3506557) (lf 120952453791814) (lf 33537051025429)) (node (lf 68723839311901) (lf 9371720695450234617886) (lf 68723839311901) (lf 68723839311901)) (node (lf 1008927827197329612) (lf 84668301336602) (lf 1008927827197329612) (lf 1008927827197329612)) (node (lf 16980599019) (lf 7231790287708884205582) (lf 16980599019) (lf 16980599019))) (node (node (lf 125906229436579) (lf 1135014319756378152) (lf 125906229436579) (lf 125906229436579)) (node (lf 97926681115943860034904130) (lf 7379535393577343860780) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 107598678058756990325784612) (lf 135805524607064) (lf 107598678058756990325784612) (lf 107598678058756990325784612)) (node (lf 141304359002361) (lf 8707908115977032499214) (lf 141304359002361) (lf 141304359002361))))) (node (node (node (node (lf 286727) (lf 3162371) (lf 107762072190996) (lf 286727)) (node (lf 11342766215) (lf 1135014320159031342) (lf 11342766215) (lf 11342766215)) (node (lf 40136939708425) (lf 8412679162496524402732) (lf 40136939708425) (lf 40136939708425)) (node (lf 1892455) (lf 8781280757807751200776) (lf 1892455) (lf 1892455))) (node (node (lf 900812293645844612) (lf 3375413) (lf 1062934181703254042) (lf 900812293645844612)) (node (lf 11142328850567594819598) (lf 1144040762276560998) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 1679561) (lf 9371909869724328706120) (lf 1679561) (lf 1679561)) (node (lf 13429720636300764741676) (lf 9445723832432693313544) (lf 13429720636300764741676) (lf 13429720636300764741676))) (node (node (lf 5838725143) (lf 3277151) (lf 127558113624156) (lf 5838725143)) (node (lf 8120705081) (lf 900822184887795740) (lf 8120705081) (lf 8120705081)) (node (lf 66526426865737) (lf 9395658764) (lf 66526426865737) (lf 66526426865737)) (node (lf 8121131061) (lf 7231970430594467725324) (lf 8121131061) (lf 8121131061))) (node (node (lf 10551960982613777367054) (lf 1035935126880305176) (lf 9445732885811436437596) (lf 10551960982613777367054)) (node (lf 1135011022429913260) (lf 7895990182247599030312) (lf 1135011022429913260) (lf 1135011022429913260)) (node (lf 9371954918371161194702) (lf 1466456) (lf 9371954918371161194702) (lf 9371954918371161194702)) (node (lf 114852675792886373586534460) (lf 738668410120208398) (lf 114852675792886373586534460) (lf 114852675792886373586534460)))) (node (node (node (lf 872488965) (lf 3195149) (lf 8560172037099036901396) (lf 872488965)) (node (lf 89464347826474012186542088) (lf 963877535123947578) (lf 89464347826474012186542088) (lf 89464347826474012186542088)) (node (lf 745551) (lf 9371846805035894243374) (lf 745551) (lf 745551)) (node (lf 57731273498665) (lf 8781316786604770230280) (lf 57731273498665) (lf 57731273498665))) (node (node (lf 1171471) (lf 3522875) (lf 127554355527716) (lf 1171471)) (node (lf 1532083) (lf 8412679151501408124952) (lf 1532083) (lf 1532083)) (node (lf 48933972369477) (lf 9298122900026426048596) (lf 48933972369477) (lf 48933972369477)) (node (lf 61030076833839) (lf 639588118806249484) (lf 61030076833839) (lf 61030076833839))) (node (node (lf 10330428896601853558792) (lf 3244397) (lf 8117450201319434911804) (lf 10330428896601853558792)) (node (lf 11585104751533025091634) (lf 1026937269984591900) (lf 11585104751533025091634) (lf 11585104751533025091634)) (node (lf 14967087323) (lf 666610813599121422) (lf 14967087323) (lf 14967087323)) (node (lf 16443416757) (lf 999876089399001100) (lf 16443416757) (lf 16443416757))) (node (node (lf 15100797081) (lf 126456924258332) (lf 15100797081) (lf 15100797081)) (node (lf 17114341567) (lf 7896161319033439420456) (lf 17114341567) (lf 17114341567)) (node (lf 15101321437) (lf 16577839214) (lf 15101321437) (lf 15101321437)) (node (lf 9445872513900345131196) (lf 8117414147233648443406) (lf 9445872513900345131196) (lf 9445872513900345131196)))) (node (node (node (lf 13221601413) (lf 3326229) (lf 8560289130689348747284) (lf 13221601413)) (node (lf 11745468579) (lf 954873085252239432) (lf 11745468579) (lf 11745468579)) (node (lf 6241755205) (lf 8265006138411358617658) (lf 6241755205) (lf 6241755205)) (node (lf 15638257865) (lf 9445471630853560107016) (lf 15638257865) (lf 15638257865))) (node (node (lf 5570256915) (lf 3342661) (lf 9445732855025110859812) (lf 5570256915)) (node (lf 9002857885867424759972) (lf 1144001175226662940) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 134705007206549) (lf 9371954913417183887446) (lf 134705007206549) (lf 134705007206549)) (node (lf 1958121) (lf 8781316788803793485836) (lf 1958121) (lf 1958121))) (node (node (lf 85231410240267290920763402) (lf 3408249) (lf 999906875724726340) (lf 85231410240267290920763402)) (node (lf 68723839311931) (lf 1117019159478976540) (lf 68723839311931) (lf 68723839311931)) (node (lf 68725718556701) (lf 1112492471986126868) (lf 68725718556701) (lf 68725718556701)) (node (lf 113643749955258445145505848) (lf 8707863078881247084556) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 1859747) (lf 1144021518340046878) (lf 1859747) (lf 1859747)) (node (lf 12953559225) (lf 9150611973642008690728) (lf 12953559225) (lf 12953559225)) (node (lf 1876069) (lf 12013207622) (lf 1876069) (lf 1876069)) (node (lf 70927023841377) (lf 999877188910776334) (lf 70927023841377) (lf 70927023841377)))) (node (node (node (lf 1122313) (lf 3440927) (lf 130852219371546) (lf 1122313)) (node (lf 1351112876580175884) (lf 1026938375871692886) (lf 1351112876580175884) (lf 1351112876580175884)) (node (lf 1695823) (lf 8486466149786613104704) (lf 1695823) (lf 1695823)) (node (lf 8255283307) (lf 8117450172732132589576) (lf 8255283307) (lf 8255283307))) (node (node (lf 83418980840616371656237060) (lf 3359063) (lf 130855037943876) (lf 83418980840616371656237060)) (node (lf 1466535) (lf 864785690750451740) (lf 1466535) (lf 1466535)) (node (lf 1108007568553951382) (lf 806221308240166920) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 2007219) (lf 8117306059743079727116) (lf 2007219) (lf 2007219))) (node (node (lf 51131384569883) (lf 3441023) (lf 1071977664975962182) (lf 51131384569883)) (node (lf 95507501207548606221221916) (lf 8265042151815214858270) (lf 95507501207548606221221916) (lf 95507501207548606221221916)) (node (lf 1135030266232471756) (lf 11006271524) (lf 1135030266232471756) (lf 1135030266232471756)) (node (lf 17114816731) (lf 8559955861018387841038) (lf 17114816731) (lf 17114816731))) (node (node (lf 125906229469349) (lf 878307491996762156) (lf 125906229469349) (lf 125906229469349)) (node (lf 97926681115943859833552900) (lf 9298023798844391161900) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 125909316706469) (lf 1112518865231642718) (lf 125909316706469) (lf 125909316706469)) (node (lf 17249067257) (lf 7231817312605183361044) (lf 17249067257) (lf 17249067257))))) (node (node (node (node (lf 1106053) (lf 3260675) (lf 122055723565076) (lf 1106053)) (node (lf 11745419399) (lf 900827139937992756) (lf 11745419399) (lf 11745419399)) (node (lf 57730333745221) (lf 9150593961442522431532) (lf 57730333745221) (lf 57730333745221)) (node (lf 108203214782563847118798886) (lf 639585919782993928) (lf 108203214782563847118798886) (lf 108203214782563847118798886))) (node (node (lf 106507) (lf 3506485) (lf 8707854079378573721626) (lf 106507)) (node (lf 12819226767) (lf 1144052856904466556) (lf 12819226767) (lf 12819226767)) (node (lf 5839167571) (lf 8486529204579442917448) (lf 5839167571) (lf 5839167571)) (node (lf 15906726117) (lf 8707908112678497615880) (lf 15906726117) (lf 15906726117))) (node (node (lf 10268893319) (lf 3490145) (lf 127558247841886) (lf 10268893319)) (node (lf 12416622761) (lf 1116994970222805020) (lf 12416622761) (lf 12416622761)) (node (lf 53332287234073) (lf 1112492471449255948) (lf 53332287234073) (lf 53332287234073)) (node (lf 7852564565) (lf 8560136003903971360780) (lf 7852564565) (lf 7852564565))) (node (node (lf 14966579355) (lf 107212987154460) (lf 8781695136252470034526) (lf 14966579355)) (node (lf 4362592303) (lf 9150395800859894513704) (lf 4362592303) (lf 4362592303)) (node (lf 9371954918370892693662) (lf 14765416540) (lf 9371954918370892693662) (lf 9371954918370892693662)) (node (lf 139105067180221) (lf 103363622961166) (lf 139105067180221) (lf 139105067180221)))) (node (node (node (lf 1409392645) (lf 3326221) (lf 990873288056553492) (lf 1409392645)) (node (lf 128104447402149) (lf 1116999922454822970) (lf 128104447402149) (lf 128104447402149)) (node (lf 1695949) (lf 8264979113515059462196) (lf 1695949) (lf 1695949)) (node (lf 66527500738633) (lf 693629115311538184) (lf 66527500738633) (lf 66527500738633))) (node (node (lf 113260302033030) (lf 3350935) (lf 8781496945983028166692) (lf 113260302033030)) (node (lf 33538661720085) (lf 9150593950447406153752) (lf 33538661720085) (lf 33538661720085)) (node (lf 51133264076821) (lf 9150593983432754987092) (lf 51133264076821) (lf 51133264076821)) (node (lf 13503584176538449985582) (lf 9445372553860781031436) (lf 13503584176538449985582) (lf 13503584176538449985582))) (node (node (lf 10330573028832560988168) (lf 3162479) (lf 990895278289109052) (lf 10330573028832560988168)) (node (lf 105016045559963) (lf 1144030862041055260) (lf 105016045559963) (lf 105016045559963)) (node (lf 14967070931) (lf 738668407637180430) (lf 14967070931) (lf 14967070931)) (node (lf 974951) (lf 1152998479011299340) (lf 974951) (lf 974951))) (node (node (lf 15033680024) (lf 878294296917508126) (lf 15033680024) (lf 15033680024)) (node (lf 12819226783) (lf 9298113868637915480104) (lf 12819226783) (lf 12819226783)) (node (lf 17248821471) (lf 17181892736) (lf 17248821471) (lf 17248821471)) (node (lf 9445872510601273245884) (lf 8191237152325639897102) (lf 9445872510601273245884) (lf 9445872510601273245884)))) (node (node (node (lf 1105927) (lf 3424537) (lf 6936714446720102334490) (lf 1105927)) (node (lf 12550791331) (lf 1035937878545055816) (lf 12550791331) (lf 12550791331)) (node (lf 6241755149) (lf 8486457139288823463994) (lf 6241755149) (lf 6241755149)) (node (lf 15638241481) (lf 9127526408) (lf 15638241481) (lf 15638241481))) (node (node (lf 10403111059) (lf 3260743) (lf 120958896275516) (lf 10403111059)) (node (lf 516153) (lf 864783491727163420) (lf 516153) (lf 516153)) (node (lf 1098999269653364884) (lf 9298185957018279116896) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 2105577) (lf 7231817308207136849932) (lf 2105577) (lf 2105577))) (node (node (lf 85232590957989897410068490) (lf 3506553) (lf 8191345268403510935620) (lf 85232590957989897410068490)) (node (lf 33539064438813) (lf 1144050653250650140) (lf 33539064438813) (lf 33539064438813)) (node (lf 105181121531399715726917660) (lf 135799618863124) (lf 105181121531399715726917660) (lf 105181121531399715726917660)) (node (lf 1121531563521933496) (lf 8781695091172493295628) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 29140078370853) (lf 878307491728326696) (lf 29140078370853) (lf 29140078370853)) (node (lf 565315) (lf 9298275998224501112872) (lf 565315) (lf 565315)) (node (lf 55531981545509) (lf 135805658841158) (lf 55531981545509) (lf 55531981545509)) (node (lf 70927023611969) (lf 1152999578523074574) (lf 70927023611969) (lf 70927023611969)))) (node (node (node (lf 4899151881) (lf 3227941) (lf 846761398247063578) (lf 4899151881)) (node (lf 15906218149) (lf 1144031966183538774) (lf 15906218149) (lf 15906218149)) (node (lf 7449862223) (lf 9298185939426093072448) (lf 7449862223) (lf 7449862223)) (node (lf 1941739) (lf 990866690986786824) (lf 1941739) (lf 1941739))) (node (node (lf 99516071190661) (lf 3211609) (lf 14898937926) (lf 99516071190661)) (node (lf 2023615) (lf 1026915279751708700) (lf 2023615) (lf 2023615)) (node (lf 48934106603593) (lf 12013600776) (lf 48934106603593) (lf 48934106603593)) (node (lf 2023603) (lf 8781388846397831544844) (lf 2023603) (lf 2023603))) (node (node (lf 51131384569869) (lf 107212584484888) (lf 1153049056546455622) (lf 51131384569869)) (node (lf 139101174472891) (lf 7896161313535881281566) (lf 139101174472891) (lf 139101174472891)) (node (lf 69825498701911) (lf 135800692457508) (lf 69825498701911) (lf 69825498701911)) (node (lf 9372081034554964132026) (lf 84671925010446) (lf 9372081034554964132026) (lf 9372081034554964132026))) (node (node (lf 6641602578041397330052) (lf 1035935128222482476) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 8412670172896167502018) (lf 8265042159511796252716) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 134705812644005) (lf 1153057310265835630) (lf 134705812644005) (lf 134705812644005)) (node (lf 141304358772929) (lf 8191048004439824875540) (lf 141304358772929) (lf 141304358772929))))) (node (node (node (node (lf 1204359) (lf 3547567) (lf 140747421515796) (lf 1204359)) (node (lf 1384489) (lf 1026927929504596020) (lf 1384489) (lf 1384489)) (node (lf 15638012101) (lf 9150611975841031946284) (lf 15638012101) (lf 15638012101)) (node (lf 1108016365787996386) (lf 81372987424776) (lf 1108016365787996386) (lf 1108016365787996386))) (node (node (lf 3020136461) (lf 3424567) (lf 8781650062872800903194) (lf 3020136461)) (node (lf 131404458745999) (lf 7896107267041817853976) (lf 131404458745999) (lf 131404458745999)) (node (lf 14698586323) (lf 9371981927318366765128) (lf 14698586323) (lf 14698586323)) (node (lf 15906676941) (lf 9445804897225986129928) (lf 15906676941) (lf 15906676941))) (node (node (lf 10671546503) (lf 3457381) (lf 129757942218856) (lf 10671546503)) (node (lf 12953526425) (lf 963880277192015900) (lf 12953526425) (lf 12953526425)) (node (lf 103971162662587912732344344) (lf 135799081992204) (lf 103971162662587912732344344) (lf 103971162662587912732344344)) (node (lf 16712114405) (lf 8117450174931155845132) (lf 16712114405) (lf 16712114405))) (node (node (lf 14966579343) (lf 107214463729692) (lf 14966579343) (lf 14966579343)) (node (lf 4228341791) (lf 9297996775047603634216) (lf 4228341791) (lf 4228341791)) (node (lf 70925010329693) (lf 16577708126) (lf 70925010329693) (lf 70925010329693)) (node (lf 141304224653533) (lf 120955809267726) (lf 141304224653533) (lf 141304224653533)))) (node (node (node (lf 4630683653) (lf 3440913) (lf 999880487445659668) (lf 4630683653)) (node (lf 128104447385737) (lf 954870336271843392) (lf 128104447385737) (lf 128104447385737)) (node (lf 1695939) (lf 9371846808334429126708) (lf 1695939) (lf 1695939)) (node (lf 13282196222757368004680) (lf 8707556831907562078216) (lf 13282196222757368004680) (lf 13282196222757368004680))) (node (node (lf 1006739465) (lf 3473729) (lf 8707745998485074772004) (lf 1006739465)) (node (lf 103916265447589) (lf 774706000279355420) (lf 103916265447589) (lf 103916265447589)) (node (lf 102762974726248130400632900) (lf 9150611997831264501844) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 17114718443) (lf 6936642381429482881036) (lf 17114718443) (lf 17114718443))) (node (node (lf 10268893321) (lf 3309935) (lf 8560280145480326545468) (lf 10268893321)) (node (lf 138001394393243) (lf 1035951066443415580) (lf 138001394393243) (lf 138001394393243)) (node (lf 16846119067) (lf 9530433550) (lf 16846119067) (lf 16846119067)) (node (lf 2023655) (lf 1062926485121859596) (lf 2023655) (lf 2023655))) (node (node (lf 1335331) (lf 878307491057238046) (lf 1335331) (lf 1335331)) (node (lf 1441187619047702584) (lf 9150548923247225389096) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 2105569) (lf 1112510066856788028) (lf 2105569) (lf 2105569)) (node (lf 115457138711704186634616894) (lf 9445615749340171108366) (lf 115457138711704186634616894) (lf 115457138711704186634616894)))) (node (node (node (lf 4764917767) (lf 3162395) (lf 103364428267546) (lf 4764917767)) (node (lf 128655344124076) (lf 963886881576763476) (lf 128655344124076) (lf 128655344124076)) (node (lf 1941709) (lf 8265105217603160948794) (lf 1941709) (lf 1941709)) (node (lf 16712016073) (lf 129751499767816) (lf 16712016073) (lf 16712016073))) (node (node (lf 29139004497941) (lf 3195211) (lf 130854501072956) (lf 29139004497941)) (node (lf 516119) (lf 1008898681950502940) (lf 516119) (lf 516119)) (node (lf 1761367) (lf 9372081019704308629600) (lf 1761367) (lf 1761367)) (node (lf 958515) (lf 8191048000041778364428) (lf 958515) (lf 958515))) (node (node (lf 119859250970779) (lf 3375485) (lf 8781650085962545086532) (lf 119859250970779)) (node (lf 35738221977629) (lf 9371702681051725103134) (lf 35738221977629) (lf 35738221977629)) (node (lf 139103053766869) (lf 1112492472388780058) (lf 139103053766869) (lf 139103053766869)) (node (lf 8389615707) (lf 9445804899425009385484) (lf 8389615707) (lf 8389615707))) (node (node (lf 88255274378863047984037892) (lf 1008913530189774888) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 1728707) (lf 7084360466799689891884) (lf 1728707) (lf 1728707)) (node (lf 57731139018789) (lf 135804450734168) (lf 57731139018789) (lf 57731139018789)) (node (lf 70926620958785) (lf 9445723835731228196878) (lf 70926620958785) (lf 70926620958785)))) (node (node (node (lf 92919001325703) (lf 3424553) (lf 8560172040397571784730) (lf 92919001325703)) (node (lf 103915460010125) (lf 1135030264486920288) (lf 103915460010125) (lf 103915460010125)) (node (lf 1958095) (lf 8486457146985404858440) (lf 1958095) (lf 1958095)) (node (lf 1925347) (lf 1071931485487415304) (lf 1925347) (lf 1925347))) (node (node (lf 954846693886673028) (lf 3195229) (lf 17180917830) (lf 954846693886673028)) (node (lf 9076653869361316282518) (lf 1008901980485435420) (lf 9076653869361316282518) (lf 9076653869361316282518)) (node (lf 66526963769431) (lf 135798813409288) (lf 66526963769431) (lf 66526963769431)) (node (lf 1859795) (lf 9395814412) (lf 1859795) (lf 1859795))) (node (node (lf 10478164998020038557708) (lf 878300893584719896) (lf 1062970465587003480) (lf 10478164998020038557708)) (node (lf 106115557138605) (lf 8486466131094915432478) (lf 106115557138605) (lf 106115557138605)) (node (lf 105785658228184424664186958) (lf 16577429564) (lf 105785658228184424664186958) (lf 105785658228184424664186958)) (node (lf 70926889558109) (lf 693632413846421518) (lf 70926889558109) (lf 70926889558109))) (node (node (lf 8412526040113556504708) (lf 878304193596047406) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 8412670172895966150788) (lf 9298059827641410191404) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 130307497435301) (lf 76974940848136) (lf 130307497435301) (lf 130307497435301)) (node (lf 17249050849) (lf 9445426601454356086804) (lf 17249050849) (lf 17249050849)))))) (node (node (node (node (node (lf 548869) (lf 141303956119745) (lf 738671708655091732) (lf 548869)) (node (lf 6912598055) (lf 1008913530592428078) (lf 6912598055) (lf 6912598055)) (node (lf 1646665) (lf 9150539918246993887276) (lf 1646665) (lf 1646665)) (node (lf 9003056068993060733092) (lf 8190984947447971807240) (lf 9003056068993060733092) (lf 9003056068993060733092))) (node (node (lf 110512261243017) (lf 3440943) (lf 1071941381092065306) (lf 110512261243017)) (node (lf 1433647) (lf 1144039662764933220) (lf 1433647) (lf 1433647)) (node (lf 15101190345) (lf 8412679177889687191624) (lf 15101190345) (lf 15101190345)) (node (lf 68726792429613) (lf 1071931485487562760) (lf 68726792429613) (lf 68726792429613))) (node (node (lf 1237015) (lf 3162463) (lf 15972810840) (lf 1237015)) (node (lf 8120639541) (lf 864790088797028380) (lf 8120639541) (lf 8120639541)) (node (lf 53332287332425) (lf 1112467182681440268) (lf 53332287332425) (lf 53332287332425)) (node (lf 8389599349) (lf 129751768203276) (lf 8389599349) (lf 8389599349))) (node (node (lf 52228882915343) (lf 963877532842246168) (lf 1062977062656868440) (lf 52228882915343)) (node (lf 9298023808194401697964) (lf 8264916056523206393896) (lf 9298023808194401697964) (lf 9298023808194401697964)) (node (lf 123710025162911) (lf 1466438) (lf 123710025162911) (lf 123710025162911)) (node (lf 114852675792889672658419772) (lf 90169483231246) (lf 114852675792889672658419772) (lf 114852675792889672658419772)))) (node (node (node (lf 1597603) (lf 3293449) (lf 882786896731209748) (lf 1597603)) (node (lf 57728185999369) (lf 878307492936286266) (lf 57728185999369) (lf 57728185999369)) (node (lf 647245) (lf 9372062976718496792620) (lf 647245) (lf 647245)) (node (lf 1908841) (lf 8191020976244990836744) (lf 1908841) (lf 1908841))) (node (node (lf 112161729912964) (lf 3391803) (lf 11006574628) (lf 112161729912964)) (node (lf 417827) (lf 8265096191712208519192) (lf 417827) (lf 417827)) (node (lf 8043744303020015894674) (lf 8412679184486756958292) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 9298226494919463764140) (lf 6936615359831718608908) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 48929945346069) (lf 3309929) (lf 140753461313646) (lf 48929945346069)) (node (lf 1531963) (lf 1135017065582231580) (lf 1531963) (lf 1531963)) (node (lf 6376104027) (lf 1112518859728715788) (lf 6376104027) (lf 6376104027)) (node (lf 16980549813) (lf 9445615748240659480588) (lf 16980549813) (lf 16980549813))) (node (node (lf 122608365592719) (lf 117660831105052) (lf 122608365592719) (lf 122608365592719)) (node (lf 12953575611) (lf 8486403086197690269736) (lf 12953575611) (lf 12953575611)) (node (lf 1585337444088922204) (lf 16577822828) (lf 1585337444088922204) (lf 1585337444088922204)) (node (lf 139104664395965) (lf 140747018862606) (lf 139104664395965) (lf 139104664395965)))) (node (node (node (lf 13221568645) (lf 3195157) (lf 8707854076080038838292) (lf 13221568645)) (node (lf 8560118005452542083208) (lf 1116999922857476160) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 1925339) (lf 9298167918430513791028) (lf 1925339) (lf 1925339)) (node (lf 128108608659657) (lf 8117306057544056471560) (lf 128108608659657) (lf 128108608659657))) (node (node (lf 1543675923) (lf 3227973) (lf 999889283538681892) (lf 1543675923)) (node (lf 134702859460757) (lf 1026907583170199580) (lf 134702859460757) (lf 134702859460757)) (node (lf 117112149942421) (lf 8486511197877514797142) (lf 117112149942421) (lf 117112149942421)) (node (lf 17114718383) (lf 8191020978444014092300) (lf 17114718383) (lf 17114718383))) (node (node (lf 828746454143238280) (lf 3539315) (lf 1071964470836248644) (lf 828746454143238280)) (node (lf 35738222026805) (lf 1117018059967332380) (lf 35738222026805) (lf 35738222026805)) (node (lf 68725987057749) (lf 9932529684) (lf 68725987057749) (lf 68725987057749)) (node (lf 113643749955258445950943288) (lf 8781641047976964751372) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 1351843) (lf 1026927928028200990) (lf 1351843) (lf 1351843)) (node (lf 1441222253865304120) (lf 9298167911833444024360) (lf 1441222253865304120) (lf 1441222253865304120)) (node (lf 15369789603) (lf 1044942877702815812) (lf 15369789603) (lf 15369789603)) (node (lf 9408965512754617893054) (lf 1071934784022298638) (lf 9408965512754617893054) (lf 9408965512754617893054)))) (node (node (node (lf 10134610055) (lf 3326235) (lf 122056126218266) (lf 10134610055)) (node (lf 59927477723173) (lf 1135023667417153620) (lf 59927477723173) (lf 59927477723173)) (node (lf 15906611405) (lf 7822320312737077985344) (lf 15906611405) (lf 15906611405)) (node (lf 1925227) (lf 8191201120230085984264) (lf 1925227) (lf 1925227))) (node (node (lf 83418980732527781374738436) (lf 3162451) (lf 122058944790596) (lf 83418980732527781374738436)) (node (lf 1515671) (lf 1144006672784883740) (lf 1515671) (lf 1515671)) (node (lf 103367511405016791359471638) (lf 135800021213210) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 2056437) (lf 90169349013516) (lf 2056437) (lf 2056437))) (node (node (lf 51129237069845) (lf 3539325) (lf 127550328864838) (lf 51129237069845)) (node (lf 33538661785629) (lf 7822257243650597011486) (lf 33538661785629) (lf 33538661785629)) (node (lf 1135030266232520916) (lf 1112510064575086618) (lf 1135030266232520916) (lf 1135030266232520916)) (node (lf 16980599003) (lf 666610814874189838) (lf 16980599003) (lf 16980599003))) (node (node (lf 99517413531813) (lf 1144021519011135528) (lf 99517413531813) (lf 99517413531813)) (node (lf 97926090784102505085681668) (lf 7822257251347178405932) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 128108474425541) (lf 135805658841176) (lf 128108474425541) (lf 128108474425541)) (node (lf 17249067261) (lf 9445804900524521013262) (lf 17249067261) (lf 17249067261))))) (node (node (node (node (lf 286739) (lf 3195139) (lf 9932685332) (lf 286739)) (node (lf 15503532199) (lf 1144021519413788718) (lf 15503532199) (lf 15503532199)) (node (lf 57730333745223) (lf 9150548925446248644652) (lf 57730333745223) (lf 57730333745223)) (node (lf 57731273482311) (lf 9445363544462503018504) (lf 57731273482311) (lf 57731273482311))) (node (node (lf 7379454317793297612932) (lf 3391797) (lf 1153006175592841242) (lf 7379454317793297612932)) (node (lf 11142328850567594819598) (lf 1135043458626453624) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 1843405) (lf 8486511190180933402696) (lf 1843405) (lf 1843405)) (node (lf 13429788191944845393964) (lf 8560289124092278980616) (lf 13429788191944845393964) (lf 13429788191944845393964))) (node (node (lf 84023517438318590189256710) (lf 3318163) (lf 129757136912476) (lf 84023517438318590189256710)) (node (lf 8120639529) (lf 954865381221548060) (lf 8120639529) (lf 8120639529)) (node (lf 48933972287513) (lf 12013633548) (lf 48933972287513) (lf 48933972287513)) (node (lf 8389566565) (lf 846753700457709580) (lf 8389566565) (lf 8389566565))) (node (node (lf 10671579287) (lf 1116999920173121560) (lf 8781695135152958406748) (lf 10671579287)) (node (lf 1135012671898681516) (lf 8264925063722461151272) (lf 1135012671898681516) (lf 1135012671898681516)) (node (lf 8265145767599913156766) (lf 974936) (lf 8265145767599913156766) (lf 8265145767599913156766)) (node (lf 141304224768221) (lf 8191093037137563779086) (lf 141304224768221) (lf 141304224768221)))) (node (node (node (lf 1409359877) (lf 3244301) (lf 8707745989688981749780) (lf 1409359877)) (node (lf 10920940896786378440712) (lf 1008913531397734458) (lf 10920940896786378440712) (lf 10920940896786378440712)) (node (lf 876623) (lf 8265096203806836424750) (lf 876623) (lf 876623)) (node (lf 66527500755017) (lf 84671522357256) (lf 66527500755017) (lf 66527500755017))) (node (node (lf 3154370575) (lf 3178813) (lf 129753378816036) (lf 3154370575)) (node (lf 1466531) (lf 8486466127796380549144) (lf 1466531) (lf 1466531)) (node (lf 48933972369429) (lf 9371909876321398472788) (lf 48933972369429) (lf 48933972369429)) (node (lf 69826438291503) (lf 8117206980551277395980) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 10330573011789929414664) (lf 3260781) (lf 8560172059089269456956) (lf 10330573011789929414664)) (node (lf 94905178124558541550665754) (lf 1035944469373550620) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 14832853203) (lf 666610818162524174) (lf 14832853203) (lf 14832853203)) (node (lf 2023543) (lf 1044912086343794700) (lf 2023543) (lf 2023543))) (node (node (lf 15101075615) (lf 136352529055772) (lf 15101075615) (lf 15101075615)) (node (lf 12819325103) (lf 8265096200508301541416) (lf 12819325103) (lf 12819325103)) (node (lf 141302345490653) (lf 17180917811) (lf 141302345490653) (lf 141302345490653)) (node (lf 9445872513900345000124) (lf 882783596988366862) (lf 9445872513900345000124) (lf 9445872513900345000124)))) (node (node (node (lf 11074183301) (lf 3326231) (lf 8707908119275567382548) (lf 11074183301)) (node (lf 12550791341) (lf 963880284506996808) (lf 12550791341) (lf 12550791341)) (node (lf 7315497029) (lf 9371846811632964010042) (lf 7315497029) (lf 7315497029)) (node (lf 15638257833) (lf 103363220307976) (lf 15638257833) (lf 15638257833))) (node (node (lf 10134659219) (lf 3162439) (lf 107764756545596) (lf 10134659219)) (node (lf 9002857885867424759956) (lf 774711497837576220) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 134704470204565) (lf 9371981935014948159574) (lf 134704470204565) (lf 134704470204565)) (node (lf 2105583) (lf 9445399575458545303564) (lf 2105583) (lf 2105583))) (node (node (lf 85232590831888008332066826) (lf 3424633) (lf 1044942872669519940) (lf 85232590831888008332066826)) (node (lf 33539064504365) (lf 1135033558256893980) (lf 33539064504365) (lf 33539064504365)) (node (lf 105181121531399715726983244) (lf 882803943187972116) (lf 105181121531399715726983244) (lf 105181121531399715726983244)) (node (lf 1153058410315284712) (lf 8781650055176219508748) (lf 1153058410315284712) (lf 1153058410315284712))) (node (node (lf 1351717) (lf 878296496611885096) (lf 1351717) (lf 1351717)) (node (lf 17248559293) (lf 9371972902526925963304) (lf 17248559293) (lf 17248559293)) (node (lf 59930430972003) (lf 16576610374) (lf 59930430972003) (lf 59930430972003)) (node (lf 70927023841345) (lf 1044913185855569934) (lf 70927023841345) (lf 70927023841345)))) (node (node (node (lf 1677795335) (lf 3473695) (lf 140747824168986) (lf 1677795335)) (node (lf 1351139265865949196) (lf 1035945575126450262) (lf 1351139265865949196) (lf 1351139265865949196)) (node (lf 6375989319) (lf 9150593972437638709312) (lf 6375989319) (lf 6375989319)) (node (lf 16040960235) (lf 8191237149027105013768) (lf 16040960235) (lf 16040960235))) (node (node (lf 99516071190675) (lf 3408215) (lf 140750642741316) (lf 99516071190675)) (node (lf 1466519) (lf 900814488306286620) (lf 1466519) (lf 1466519)) (node (lf 135254360342678) (lf 1112466082901360648) (lf 135254360342678) (lf 135254360342678)) (node (lf 2056439) (lf 8191093036038052151308) (lf 2056439) (lf 2056439))) (node (node (lf 33537050976269) (lf 3506559) (lf 1044957166320730182) (lf 33537050976269)) (node (lf 95509714830349899516968988) (lf 8486403080700132130846) (lf 95509714830349899516968988) (lf 95509714830349899516968988)) (node (lf 1826911) (lf 12013830180) (lf 1826911) (lf 1826911)) (node (lf 17114816699) (lf 8707529813608332689422) (lf 17114816699) (lf 17114816699))) (node (node (lf 125906229502117) (lf 900827139401121836) (lf 125906229502117) (lf 125906229502117)) (node (lf 125907840344261) (lf 9371810775139363586092) (lf 125907840344261) (lf 125907840344261)) (node (lf 130307766132933) (lf 1112519964743286878) (lf 130307766132933) (lf 130307766132933)) (node (lf 141304358969537) (lf 693635711173345300) (lf 141304358969537) (lf 141304358969537))))) (node (node (node (node (lf 1204357) (lf 3318163) (lf 127553281785876) (lf 1204357)) (node (lf 15503581351) (lf 954870335466537012) (lf 15503581351) (lf 15503581351)) (node (lf 48933166948361) (lf 9298167914032467279916) (lf 48933166948361) (lf 48933166948361)) (node (lf 108203214755541699262988326) (lf 8117206978352254140424) (lf 108203214755541699262988326) (lf 108203214755541699262988326))) (node (node (lf 122891) (lf 3522869) (lf 8781641055673546145818) (lf 122891)) (node (lf 16040583343) (lf 774702701744455704) (lf 16040583343) (lf 16040583343)) (node (lf 6107619411) (lf 9150611991234194735176) (lf 6107619411) (lf 6107619411)) (node (lf 16980484331) (lf 8781695088973470040072) (lf 16980484331) (lf 16980484331))) (node (node (lf 14429659287) (lf 3514795) (lf 129757271130206) (lf 14429659287)) (node (lf 12416622745) (lf 1135009369000722460) (lf 12416622745) (lf 12416622745)) (node (lf 66526963769369) (lf 1112496869495832588) (lf 66526963769369) (lf 66526963769369)) (node (lf 7852564533) (lf 8781496932788888633356) (lf 7852564533) (lf 7852564533))) (node (node (lf 10671546511) (lf 107213658325020) (lf 8781713150650979549278) (lf 10671546511)) (node (lf 4362592287) (lf 7822257249148155150376) (lf 4362592287) (lf 4362592287)) (node (lf 9371950412022486253726) (lf 16577691740) (lf 9371950412022486253726) (lf 9371950412022486253726)) (node (lf 139105067049149) (lf 107761669537806) (lf 139105067049149) (lf 139105067049149)))) (node (node (node (lf 2483134469) (lf 3162383) (lf 1044916484390305812) (lf 2483134469)) (node (lf 128104447402121) (lf 1135014320964337722) (lf 128104447402121) (lf 128104447402121)) (node (lf 1679555) (lf 8265006135112823734324) (lf 1679555) (lf 1679555)) (node (lf 66527500738601) (lf 8117261021547782684680) (lf 66527500738601) (lf 66527500738601))) (node (node (lf 113261375774854) (lf 3375425) (lf 882795692824231972) (lf 113261375774854)) (node (lf 93091568025198314593337380) (lf 9298185917435860516888) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 48933972254741) (lf 9298167936022699835476) (lf 48933972254741) (lf 48933972254741)) (node (lf 13503584176538181550126) (lf 5682263784414951669772) (lf 13503584176538181550126) (lf 13503584176538181550126))) (node (node (lf 10330573028832560971784) (lf 3211631) (lf 1044938474622861372) (lf 10330573028832560971784)) (node (lf 138001528627387) (lf 1008923970718318620) (lf 138001528627387) (lf 138001528627387)) (node (lf 16846151899) (lf 738668412200583182) (lf 16846151899) (lf 16846151899)) (node (lf 974935) (lf 990868890010189836) (lf 974935) (lf 974935))) (node (node (lf 15033958558) (lf 878296495940796446) (lf 15033958558) (lf 15033958558)) (node (lf 17114325167) (lf 8265105207707556298792) (lf 17114325167) (lf 17114325167)) (node (lf 17248821469) (lf 1112496872717058108) (lf 17248821469) (lf 17248821469)) (node (lf 2089087) (lf 8560172033800502018062) (lf 2089087) (lf 2089087)))) (node (node (node (lf 1006706695) (lf 3473689) (lf 738675005982015514) (lf 1006706695)) (node (lf 15772115119) (lf 1117002671837872200) (lf 15772115119) (lf 15772115119)) (node (lf 7315496973) (lf 9150539925943575281722) (lf 7315496973) (lf 7315496973)) (node (lf 15638241449) (lf 120955406614536) (lf 15638241449) (lf 15638241449))) (node (node (lf 14161240211) (lf 3293511) (lf 122058407919676) (lf 14161240211)) (node (lf 466983) (lf 900812289282998300) (lf 466983) (lf 466983)) (node (lf 1098995421161226388) (lf 9298194964217533874272) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 140753462198504) (lf 693631313126834188) (lf 140753462198504) (lf 140753462198504))) (node (node (lf 120409073901723) (lf 3539321) (lf 8560280149878373056580) (lf 120409073901723)) (node (lf 68723570860077) (lf 1144052852273938460) (lf 68723570860077) (lf 68723570860077)) (node (lf 105181121517887267174711324) (lf 10335182874) (lf 105181121517887267174711324) (lf 105181121517887267174711324)) (node (lf 1153058410315186360) (lf 9445777877827245113356) (lf 1153058410315186360) (lf 1153058410315186360))) (node (node (lf 55528357437477) (lf 900827139132686376) (lf 55528357437477) (lf 55528357437477)) (node (lf 581699) (lf 9372062974519473537064) (lf 581699) (lf 581699)) (node (lf 64328745951333) (lf 140754065293382) (lf 64328745951333) (lf 64328745951333)) (node (lf 70926889590881) (lf 8191345238716696985614) (lf 70926889590881) (lf 70926889590881)))) (node (node (node (lf 4899282953) (lf 3309861) (lf 8117414153830718210074) (lf 4899282953)) (node (lf 12684992653) (lf 1026943873429831776) (lf 12684992653) (lf 12684992653)) (node (lf 6375989263) (lf 7896161336625625464904) (lf 6375989263) (lf 6375989263)) (node (lf 16040943843) (lf 999873890375745544) (lf 16040943843) (lf 16040943843))) (node (node (lf 117110136316053) (lf 3227993) (lf 15570108486) (lf 117110136316053)) (node (lf 1368215) (lf 1116987273641295900) (lf 1368215) (lf 1368215)) (node (lf 66526426882133) (lf 9127780360) (lf 66526426882133) (lf 66526426882133)) (node (lf 2056419) (lf 9445471633052583362572) (lf 2056419) (lf 2056419))) (node (node (lf 10478020865789331144716) (lf 878288798956634136) (lf 1071986461069115462) (lf 10478020865789331144716)) (node (lf 103916399665325) (lf 8265096195010743402526) (lf 103916399665325) (lf 103916399665325)) (node (lf 53332690001951) (lf 12616958003) (lf 53332690001951) (lf 53332690001951)) (node (lf 2072701) (lf 6936669404126758780942) (lf 2072701) (lf 2072701))) (node (node (lf 8412526040113757855906) (lf 1116999921515298860) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 7822338331541218279556) (lf 8412616112101741101100) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 128108474179749) (lf 5239505895649074839560) (lf 128108474179749) (lf 128108474179749)) (node (lf 17249050873) (lf 8559982885914686996500) (lf 17249050873) (lf 17249050873))))) (node (node (node (node (lf 1335431) (lf 3383707) (lf 7231970434992514236436) (lf 1335431)) (node (lf 57727112241189) (lf 1035935128759353396) (lf 57727112241189) (lf 57727112241189)) (node (lf 13490495625) (lf 9298185928430976794668) (lf 13490495625) (lf 13490495625)) (node (lf 9076870068535266394278) (lf 6936642379230459625480) (lf 9076870068535266394278) (lf 9076870068535266394278))) (node (node (lf 5167620109) (lf 3473719) (lf 8707908122574102265882) (lf 5167620109)) (node (lf 1071961176664227982) (lf 8265042148516679974936) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 14295916691) (lf 9298276015816687157320) (lf 14295916691) (lf 14295916691)) (node (lf 15906676909) (lf 5460875833932270125068) (lf 15906676909) (lf 15906676909))) (node (node (lf 14429708439) (lf 3359079) (lf 130857453863016) (lf 14429708439)) (node (lf 16711688377) (lf 1008916274136809500) (lf 16711688377) (lf 16711688377)) (node (lf 103972048106303450790821912) (lf 1112510063635562508) (lf 103972048106303450790821912) (lf 103972048106303450790821912)) (node (lf 16712114389) (lf 8191237151226128269324) (lf 16712114389) (lf 16712114389))) (node (node (lf 14966841503) (lf 107214866432028) (lf 14966841503) (lf 14966841503)) (node (lf 8523341883) (lf 8265006128515753967656) (lf 8523341883) (lf 8523341883)) (node (lf 70925010329689) (lf 15570108467) (lf 70925010329689) (lf 70925010329689)) (node (lf 141304224653501) (lf 122055320911886) (lf 141304224653501) (lf 141304224653501)))) (node (node (node (lf 4630814725) (lf 3457297) (lf 1044916484390453268) (lf 4630814725)) (node (lf 128105521160329) (lf 963877535526600768) (lf 128105521160329) (lf 128105521160329)) (node (lf 1794255) (lf 7896161325630509187124) (lf 1794255) (lf 1794255)) (node (lf 13282128667113555558440) (lf 8781343808202534502408) (lf 13282128667113555558440) (lf 13282128667113555558440))) (node (node (lf 18253725708) (lf 3522881) (lf 90165859631140) (lf 18253725708)) (node (lf 103916265447573) (lf 837756396002066460) (lf 103916265447573) (lf 103916265447573)) (node (lf 102762974726248130400632852) (lf 9298185950421209350228) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 16040943791) (lf 7231790286609372577804) (lf 16040943791) (lf 16040943791))) (node (node (lf 10268876937) (lf 3482023) (lf 8781695117560772362300) (lf 10268876937)) (node (lf 12819325083) (lf 1117015860944044060) (lf 12819325083) (lf 12819325083)) (node (lf 9224371956933029675162) (lf 16577052686) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 2023639) (lf 1152998479011446796) (lf 2023639) (lf 2023639))) (node (node (lf 2617548835) (lf 900827138461597726) (lf 2617548835) (lf 2617548835)) (node (lf 11806492703664705601592) (lf 9371909852132142661672) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 6913040483) (lf 1112511166368432188) (lf 6913040483) (lf 6913040483)) (node (lf 9445881521099734106334) (lf 78071231725582) (lf 9445881521099734106334) (lf 9445881521099734106334)))) (node (node (node (lf 4765048839) (lf 3195163) (lf 107762474844186) (lf 4765048839)) (node (lf 128655344107682) (lf 1008922877850550356) (lf 128655344107682) (lf 128655344107682)) (node (lf 1679501) (lf 9298167921729048674362) (lf 1679501) (lf 1679501)) (node (lf 16712016041) (lf 130851011411976) (lf 16712016041) (lf 16712016041))) (node (node (lf 46731190542357) (lf 3244363) (lf 140750105870396) (lf 46731190542357)) (node (lf 93696104730989123072213014) (lf 1026913080728420380) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (node (lf 52232775721031) (lf 9150621013826612281444) (lf 52232775721031) (lf 52232775721031)) (node (lf 1007699) (lf 8559982881516640485388) (lf 1007699) (lf 1007699))) (node (node (lf 119859250946194) (lf 3391869) (lf 8781695121958818873412) (lf 119859250946194)) (node (lf 68723839311925) (lf 7379472335485979164702) (lf 68723839311925) (lf 68723839311925)) (node (lf 139103322218709) (lf 882803943590625306) (lf 139103322218709) (lf 139103322218709)) (node (lf 8389615675) (lf 5682263785514463297550) (lf 8389615675) (lf 8389615675))) (node (node (lf 88255274414894044026257412) (lf 1026927928699289640) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 1859779) (lf 7896017206044386557996) (lf 1859779) (lf 1859779)) (node (lf 64328745918533) (lf 135804584968280) (lf 64328745918533) (lf 64328745918533)) (node (lf 14167680482238421467232) (lf 8560289127390813863950) (lf 14167680482238421467232) (lf 14167680482238421467232)))) (node (node (node (lf 110511187370119) (lf 3457321) (lf 8781532969282489057306) (lf 110511187370119)) (node (lf 130304812884133) (lf 1144037463741677664) (lf 130304812884133) (lf 130304812884133)) (node (lf 1695887) (lf 9150539933640156676168) (lf 1695887) (lf 1695887)) (node (lf 2056427) (lf 990866690986934280) (lf 2056427) (lf 2056427))) (node (node (lf 954862087250813074) (lf 3244381) (lf 14764703832) (lf 954862087250813074)) (node (lf 1515577) (lf 1026916379263352860) (lf 1515577) (lf 1515577)) (node (lf 53332287348761) (lf 990890333439754248) (lf 53332287348761) (lf 53332287348761)) (node (lf 1859763) (lf 9395961868) (lf 1859763) (lf 1859763))) (node (node (lf 1302559) (lf 878304192119652376) (lf 1071977664975962200) (lf 1302559)) (node (lf 139101174472885) (lf 9298167906335885885470) (lf 139101174472885) (lf 139101174472885)) (node (lf 105784551419033653416149022) (lf 13153894451) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 70926889492573) (lf 8117261024846317568014) (lf 70926889492573) (lf 70926889492573))) (node (node (lf 8412526040113757855876) (lf 878307492130979886) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 56630687899719) (lf 9371846803936382615596) (lf 56630687899719) (lf 56630687899719)) (node (lf 134705543946405) (lf 6936606350433440595976) (lf 134705543946405) (lf 134705543946405)) (node (lf 17249050817) (lf 90169885884436) (lf 17249050817) (lf 17249050817)))))))
set_option maxRecDepth 524288 in
private def p40681 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x126c9765325838e07ea991c3df0cfa1122990c67f263f19f438152b18a5a4ac298ec04101194a6e39f929aa63719e433b87029283098400f80ba91d3250447452d9832a4b6298cc5a1196d4c5e2d0854ea62b116c2dc8492a627009422453118a720572987c1cd04c14c3602281450472024a90fc461243d4c2e025827301554c261ef8702a60f19ec224530584e648d2981c1c703e94c0622f80a4a5f34be405252ff8b3a155297ec29925f701848db52f98872056a97bc13f01154bd61ed841f257d4bce1399212916324ec4584835916a20d2978c299016d23f64ad88fca5df19ec130802708914bb603384eea5d74b5c974c01501694b9e13981f4a5cb0a64971c67b24694b8639287aca5bf03443da52dd80c202d296dc67b04c14b6629c815aa5af11a405245978e7e1cec2cb52d5887210d4969c73f0e761632968c2ed0dfe187a493c92707d1218e49d8862a59f071c14252cd838e09823c8c7910f361c0a965c271038e07e2964c93112054b1e1e583d105f94b1615882af00514b0e8dd868ea58306742c752bf80a2118426583f6a3b7119c8ed52bd832e066c17e52bb840a466a95cc457006a02848dd868c9263243c498459580a60fea2c8c595087e1642362c441088e163a35ec6c50d7a112295bc11b09d9492639d83b324911f0e39d87c2a56b0dec3b487aca5670b9c17181a8a56316c42b448e591ca10ca3a9c7390ea547e639c91f8a4df1ce493752af817a395a956c0bd1cb949be32e92048eaf1ce43ab4969a4de25a2495c95b1255473639c91cca5570c948e652a58cbe4a92197c2a502960cba954c2a5065d4a9e4b58968a54b1ce41918750a54714ac0c3814e918b256c46252a1919e24a294fc14f253b46f441551f98cc647e294dc49b09dd4a6605e8e60a52f20d445a88cc91232544448529581c20ae2452c96b11494a4e0b58feca047195c81152918c9e4a3e1078620a51b496415c528b81ba493e92782b8a5131ce432d8750a50f1c8c34d87aaa4b71cc4183925aa50b1ce4191871b0cbe1d42941c65f24a14976391925ca503195c0fe527f863649f61d683d2a4f703dc2b25279872a0ef244bc1731db5207640e889685730a8c15c52778e761d8c3df527592c223a2932c07724c949ce9348132a4e30aac1bf83130e4e0b3a937c96b12954996187873124c921fe49f887ea4db1a8c3d8526b9176253e4a8894ea4d3206c4aa42d385560b4a933c0e100e6386a932c22f0e96498e43f893f12a549861558313059d497e35187aca4bb1a6c3d6525b8e960adc92cc88f1299408e391869b0c021bdc3d54feb9fd605ac81152578e4e1eba45fc81d117d49562e1860090ab254442a525380e604d2491c93f1245494639c872106321d42927d24d026125064b08852903f207c4a086e2a49b223c429524b8b8618828e1c2df23860ef2447c961111d49263b787c29133207c44c82de90fb254443e491f92d6247a923c2170d86188a922c6fb05f9216639582d09037206c42c52438ed21eaa920c2ad0e761dbc38142cd85560b32168c2ab05a148fe875923d8efe439291dc75f065b0a9419648ed92d623b291cc7630f8148de33a9235838e096a919d22f01cd48c608b8146a45f2324425c93b109548b624d84d68f6b14cc0ad42cb85560b2a3d8c7b50dce1ec2915c73f022e126c27652298e721c7455452278dee180a910c739244148961ca83c505be470e8e188b6a3e71ce48f945c98e7a084c2e4861e8c171b9c37c84d48c0b1814374860aa44712c425b8f68a4430c8c38f8754a43f132c2b2521d81a2056a90dc04d0149486660684fd1825485e39486008feb1fd41d687c2a42b0c841245213809646e2908d207028d483e8f485d9124f232c31f8817902e249a140c28108d6012c053520d925a231e4a488c6a4170bc41e944e98e6e13a2904c469240f01240525205863e1d5a901c8c512b623d28d2c04d23490a36146888785be221c4a8889ca4031ce48fc51ff809a119405351f986461d5a26dd1f905e61f12269c4d30dd6136a8fec6e70df21342444c93f111147ee19082b1022246a28fcc73b09da1be43df424b841e188a122c24505ca092a554c3230ea92a9e5538aa9156213cc55a51f781ee135a8fac3250ead47ce1928754976747cc5de8bc509e62eca8f9d1f3176e13dc5d751f389fa14245d64aa7954a2aac27b8aa6954b13f42848aa4a3e316cc2ca51ef842e170c30f51ed8e3a1d3a8f5c3e91027231c409892d0d1947a61ea844f0bb200cc1f451e7889e176434651e58aaa478e41891e1927624028efc3d5089e178401f83e8a3bb1c8c38151db8cea11228ecc13f01f5475e01f83d507d2077c8eac8cb10ef243c43b51d3866a064c0ac51d18a7211228e7c7850d21473638d8752a397064405a51c992c2250a467c959119d471e00f80190119471616f888d238725ac44c51c1847a02328d5c3b90ec646aa41bc959106d46fe09e82fca37b256442e51bb9262243c41951b988be029a43ac82f129221d28dbc47f016d46d621d8441092546ce16c82dd078146c62a387110f11245648b8914a35f0e4c1528349065946b624a84e4a3571cec2c487e90f8546a639e820f05f9469e1d9876f0685469623283f8a347085c31251a1841e187a8cfc3010546076c1ad82b6a33b045c276519b8b7e18523a2c7310e89) (ReplayFast.packedGroup 6 0x46fe0a291bea73b149c9ce53d388064f469e783e6a79b177420593cca79f233c46153cd87d2184446188cf08094f2e2d0874319694f261439236a78f0ebc99b53c58afe243446a53c388c617e4353872507f94f0632081d70c794efe4678820a74f4e9c9dd538f807a4e3a9dec49f01b14eee0648167029d4ee63b98342a76f0bf49dac119023a00a29d9c0c9029d4ec63bb8690a75f11a405453ad8092028a9d5c4530efe1a4a9d4c4bb007a114c34286830aae240495d53a790ba4aea9d2c01d01154e8e46193a18a52226a9cfc5db0c7d4e762cd8550a3a312048e8539b87ee4e663948602a72f0c9c12f539591c223fa9c9c40d07cd4e469b48088a71f1a3490692baa437119490d538d8f7a22d44b6538b8df213ba453c3c1114e22e29c4c52711c94e1e25883e6a67b131c3814971915a25c299cc171006a0282973c05107f94b3e2f685ff0e054aee25d83eca57324f435952a38a524a7e0648152a4b71844202520f8d6647de49e88d6a3e304fc99e51ad88c2014426583fca33714ac4a24aa58272050417e4973890a02e24b5c0d101f9258629785310bda1c0a4afc67b25b64b3c12e495b88c24e0a4acc327128312144a0495180964b9a4a4c4852671165e2418596924f0f5449346798dde19e24a3c0952571251601a929e92871c3492d493f8832483a49dc099254524d639a92ba923b1cb48fb491b88f647c226dc73b09b5245e28b8aa491b71cd48cd46178e6a185a30cc7350c31185639a861487cf0f541f343eb87aa0faa1f6c3d507d90f961ea83e487d30f541f44331854a0cc2195c2a50655139639b84e491831cdc8d647498e621d223a6c7310e991d1e39887468e971cc43a544e78e6e139a3dec7330f791eee39987ba82ab02640aa414d813205320a9c09902a5054604c815088030f5c200440587ae10120a7c099029d0ade15182b685770a8c15d40b1812e02c2201c3d70805028604a80a08347120c0d148ad918222b2440c8c11101216e460885a9087230442148b592a2236a427c951109d043e45a810e903322d440c4867916a219a426c8b5109920e645a8838913f256c44f480f92b6203a479c91711e523ae48b88ea90d7245c4354841922e21020e1c93f0385243e49f891c910724fc441483f927e20fa483c961128523e64b0895e91ef258448d48a792c2229a434c96110d122164b5888491cf243c4b948b3921e22ca471c93b11f120464a4881091c3252447b48d39292234a24cc9590931226e4ac889a901b256440648df92b224d246ec959120d1b8e4a386e291b72514371449991ce1262219c8e10865228646f8432913f2374219489d91c610ca44dc8db08650b7e45082de90e7227c16f484f913a0b7a40ac89b05bd070e43981c2821f213c0874013902a004a407c80f0025206640c801290232044009480d901a004a9c2c3d50832176401991eb889e47aa9c1c04707f14aae39c92aaa4df2014937528f8e7a4a3a948c73d25214ade25192b6a4731cec91c528986464a222cac3db0b29491e39e9246a4971cf4925527f8fe649fa3fac73b0fe947b639c91eca40b1ce49024aa98e722aa28f7c73d23dd092e39e824aa3d310648f447bf8e761efa3e3c73b0f8d1f0639d87c0894f0f7425347558e721d523a8c7390ea11d3e39c874e87ef0f6c1fb47c58e761f1206cc2b101b10b3e15582ce8c431cf431051a38e7a468a312c73d0c49187639e861ca33f1c5c8cf51a18e7a468230fc73d0c3d188e39e86228b970f7c2e543f587b60fd21fec3db07f90fee1ed83fa87f30f6c1fc519d8e7e4672275c73f09d513b639f84ec89e31cfc278537b87b64dea14dc48505354b4637a92d0a57f0f6c95f538188fe4b72942c7f7250948de13a9236a453196c91451a587b646929bfc52526fb12a42b2490d9276243294fc09502c6032494f80a0a6f7014c23084c90bfe0ff29abc53126ad4de60e38028a6ef171c014537589be10cc20188dd12b623429b9c435087e159249ec90f12794dc62f385f30e051ad63dc86b4a583120c29685b125814dbe0e880e4a6cb04fc9b2536d809e07e29b5c12502fe06d29b4c06300ca0bf29b2d36501f94d9e308863ca6cb0074044536380820292414c8b510514d863a18c908127118490d409181220054049535f8e461eb28e4c7850aa908ee16f86e32392226a0ffc23b05f907de0ff801903ed0a6e034829b016d4d76189831d01f54d6e18a80faa6b3127429f53578a5e1c0a9aac23f05f9228e16f88c11145217e4ad885ea61f19f4987534987b611641fb41a38a72068c9a4482d92b620b29a9c1e904894d461ee8448a69f0f6c02983f8a26744b43bf9132a69b14cc22451a7855a469a9a5ca4114961f445234901920224ec4645349a652056a848d0911e8205b476e509182d205d484853478eda1f0a9a2c7850d1d4d0e02092d697b32f545e387d117b14d0614a82fca67f018499ec04301110d0e15683b106854cee12b8448a3eb1ce48fa46798dee19e431086c8a67302e43638592a66f0ab41a15335853219ec12d53338cfe1c0a998c273265f071c12f44ef8e7e13ba996c1b7036a0c741e9494392861b8a995c01f03f14ca600e80b492830a6433d894090e3245c4385327a6461c0a976c823108f256c423484992922122489c94f1225217642e89591185165e2cb858f016a)) (q (ReplayFast.packedGroup 6 0x54f25b6cfc5030e42125b5cb6d16e213f45b54693879e06da08ac3ff22cd044608a811100511a2e345842b0d2548960869224aaaf0a4c14b82fcaaab1e842b355538bc2176c7905551896e413aaa7d297014155361f491d5a3aa0782aa5c05700b6380aaa4c11b0051551e15781cd26ad321e26f85db190d54f639682d09de354f477c4ab584d609a48504aa1a1b609948574a9f9de217847a94a9d95622a7455a8a9f09fa2a8255ac50509fe324254ecab1190a2a7428b8c8a95632ad4aa38aab0a262ac2aa3c5190a2a332255ac4fb0a02140c55a481d903a1b8a0f8c1f107e61812aa2c2032449550e02d8473016152263869488aa8322944ae553f80b6015c729553d84ce3b9aa9dc04f01f554e606780faaa6f36346d0840f1b0d35ce2ec85db1ae52a9e55389172a6b54d427f84f9196954d6655850b1991245e28889170a0a3292a99cf0309be3bfaa98c16b0a52053aa97d1e30aa154b612f825b075e0a4c17e552b80b610122b3c567087215b2a94c44702ae0982a93c11d0226022aa92c47f0925548e3dc8580aa43005c052551f91ba230a961c45725860282a8ec4df2a37016c20155198a7206542c75517841e090aa20c4692881545695180eb06a6155aa89c7850aad4eee29493baaa2319d412f550f84f647faa86c4a92725542e25a939caa1324042ab550788be481a482c8671209541641580a0aa070f9c4808550a39711fc8e5550184ee02a2a7fc2e5028d53f60c89380a9f7050ca7cc2bf01f553de21d84390672057ca7ac02304bd53ce342889aa9e3016420154ef8066105c9f954ed81a253ae19c815ea9d314a4a5254e783ea07e43299250a9cb1f143df82e30dce1d4a554c6631551538e38487448feb1d8c2c287f4842300a4962821105f91a763b2876708910fbe34e865507de1802a70c3a30f75537e31488daa9bb005400f81fc853b0a740cd80b8a9b70f6c2308448a9b348a491083fa8fd31d8c3f487aaa9af1c343a554d58ec24aa2a69c3a7266d53463ad87baa99f1f9c1db86c7247149a63858511026249a43a454cd8e4e1da499b82e3075e48dc16642f38dce1bac2c284ed05e61f0aa65c6c10f8953261cb83c0a98f1af43e048c189ee2302a62c4592705530e37286f309ad325e2848748992b038409845618d4215843d84ba7992a2ea45d386291749325664b86370c62325264bcc9b0c5a325a935c7d9061a1d2493583c0a9831d8c3e152ff8a4e4bfaa5fc52d09021122a4dc3d7293552f630894b8a977206446c54b98c7e205c46b54b787721f1aa5ac7770ac552ce02592d6a96315942b685250eee226c494868e8d8b1104362858d07721f02a57c87f112551f6a3e921c91ef08a447b85e2a95b14cc2b248f791ee21eaa55c4470ac94cf6267933ca95314cc0af54a782d614a42a854a5886647842a754a3832a4872283c4030a0e13fc07354a18906067405a5477a73a149ca3b549f80a617dc1fe549d850e02e2a4dc8ef0cd25232a4cc529113d4f5e06493d6a92f16bc2b451eb87aa47aaa45c67b23a1503e395948aa57319eca07489da57222720eed1d503b906960d280b4a92b007c12d54938a6e19fc224549192622272a47c03f0bc20fb2a46c8d31141522e0f782cca8731084a1c5489860e1d1a8f5c5d923d5521e22783e6a90b237447d54838ad2159439287650e0552063b7947f87661f02a3ec3b102bd4fae01e93eaa8f7238c46a54798bd217e43815477a3c210ca9fbc85f27ed141e28384f3080551d64698860a8e7218c009547189be302aa37c835014151b608f84f0a4070f9c901851ca6ab08dc9aa546b8e46180aa34c4751135519e18b82cea84f509c050546581ce518e4268904a8c31314a12545f838e09d40fc534185224d02a2ec4a309dd516e2968562a8b3079401454578a56053a9b7d36f10195156033806905f9496e02984390a7a14ec96783fc91df11c492d44e5892a139425f927511dd514e0a19368a8a3007c0fd544f913221e4117544d8cd21a32a25c66f23a151260e685caa88f096c12f820b075e0a7aa22c59d0a9d510e235944184f602a2a1fc84b106150f64248860a80b1c84a02543b830e2512a1cc4630bde4e0aa1bc4df285150d63088c88a8670c6c121543182e22c6aa17c0fb0e5a03f2a16c19d09064b72a15c48505364af496e542988e218442005427a52e0fa2a12c6730ce21c0aa11c0fb01fa1cb416654218e560b4aa0fc0c902c624eaa0ec1f503f217ec167541b804603140fa82b301d1506646988fea82f137c201541587b64ffc8d65413a6ae1c0c3398448a82318d4571540f85320982a06c89f1211502e1ed846308914f3623893cca81320a403d54078a7a0d040af540388c6500aa02c3190ea5500e2fe934ea6db4db4167410589ba100a07fc105002e03faa00c5310a664cda9ffc4630bd217e41f893570ad61a6422453fd8a761c0a9a8c7a30f264d5c9a88702a7f7064490e53b382c64eca9fcc46b008209ec05353eb889a4faa9fbc9090afd4fd625d80e6a7e712dc1f353f188164fb29f7c48525e14fb62ee83e8a7d712ec1f353e9862a1cb416753e780a617f41fe53e5832202e29f1c3b30ede1f1a30fc5c30c3d4f8605a806705f94f7e24d84eca7bb010405353db90c610ca9ecc3d500b2103440c88cd07cd4f5e29588e510ce053a9eac52902a5) (q (ReplayFast.packedGroup 6 0xb640b48d7685b300e41ea809705520a9c16c88612d46204216cc14900260aa4152893b029a054c0bf85251b32364c23d85b1054a0b642c991a7133d372e29985689acb0ea414f401380265a94461401387c25aa46e580131aca5abcb4b81cf01a2010c150813f2cae0244a1780fb19d2367c11f935523a60b32b57d6990952569c2058d84ad2f35b46cf813f2d1f08f40484013802605c46a340139a8e00e404b96a3002551ce293857e9b97372c6ab803902d65a5c43088492d1e351a6e5d6a9012e5abc6b2d6a9007211441ea809705520a9c20383e7096235946e5816b2d2e016ca3956af80720f5415482a725ee015440888612d42355a6b2c4a909625a646b256ad867253d40ac54bb881652eab49c4bb2d255aae2ce9522ad5302f467956a786725962b52c03907aa025c15482a7101a5a8e02d8d84ad4305acb4b569f89621024ad3569d8e561802b4dcaa501f55a66021813f12d55a5e15482a527a935fe6cf840b1afd5a562078743191546862e191a0ad270aa4151803502e203aa8d0c64923415a4629685b10ac9572e02795ca80270aa415383d52d1e212c009568f85520a8c25d80eaa98b107ca62568d8a6615aab45c6110d655a269d984b710c2231cad352f780864bdab43c4b7291d470602291c0ad0b011411e81c70be207e2b41c3250ea5249e3088926a6cb010c9b2568182b610fc05a567f88ea2272b3ec4b1273959ee2338564acf303bc014567788924c261ee9308aceb1c7c3a75673883a17dc9a754bba97623bab38c3d70a4e11bc44d566f8b121f0ab36c413293559ae2e683f4a94714e4a51566988c610742f783f8accf19d412d53e788c64f9a9dcc4692959055e0ab93b883bb07741f4551b881a546ab32c09700b6103ca4d5663893613aab30c45900c24e04023841f2a4a597e0d6808aa8d3149ca34565d882623baaf8c47b2be11eee1cf8761065a25c43dd5259ac764964a44565ba60211fc974565981a20562b2bc139031e576aa0bc46f282d59560b8816f1cc9594e3af8788aca31c5c15c47878e1e1e1ab27c72d01ee519ab26c7090c6e592e18787468f0f1a1c3af83570f0d3f961888fe4ac2f0e7cb0b5649823e06a2098c10b0261591e452888cac8b3fa40b58ebaac8701e41174aa98e3e2aa2b20c203045158fe38982b8ac7b197c900563b8e1a0adab1cc3132c6f1c9c16656358ff60c7c8e656338e863d4ab18c5172b1f1c34ac7562f8e361d3ab16c75f255158ae1db87c4ac531f3cb13c75b0f7958963058fb8ac4723e44a6487590ea077a83ad07502c64082b10c16902de3fc2935c70724d5587e25483ecac3b1e842b4561b8ec21ef2b0cc3150e5607b416856178ec215e43de43198e420c643aa561586321c8416648b1916220c2b09c457014158460b38ed8ac1f231c450527d87ba55e23f7c31f0fde49f2b06c19125f2029400e84350169582e38f91f2ac13085c14f5607a3ea48040485605a3f247d404442bd808a0af411c81f4ac07022c3308088ac0314cca75543fa87e039aaffc7a70e0557e6296847b2bf157f68d38590abf70ce40ac55f98b5a164aa7bd4f70151574eae992daabeb012cafa55f7888a1b22afac27d015557ce0bf80b8abe316cc24955ed890657b2af7c7ff037557b60ce92eaabd70c5c16555e988621ac2af3c05b11dd579625a851cabc710ec12f55e18caa1812aefc4450051577613280a0abb7034490e853b0f6a5766a1784d101f94cae00a932aabaf11c4acf520f88e2483cacf55d58b861872976c07b25da03929dfd3bf00f5574e92486c8aba304942cc81b8a37301048dc55cf81aa063c0ad55cd862a0b2aae5c2c303e957261389234ab8f0f3c1c755c5846607140fa55c38bf617ac38155c1860e0aeaadfc7850cd24b0aadec2a5073a228aaddc31701ee051aadcc2050c2f16fc30b55b786720972989c53d067a4c4aadac417270d56ce22e87a90b721a9c2b485fb0bd64d5aad8c275265d4d3e22c934eab5f07e40fb81c9058a1c0a141c46b050602a2ad6c41100b2137c9e28402ab570104ad4c2772371569e228803907cd56962109382ab47071c19c825eab43119c22386970ad5567e02c8404ab3b16b4249559b838e0962accc3e72b2f24042a75595919624c43445593823e13b28f7c64523dd564621c8492aa5f54bc0504c95918e0f9216cc52d23b504de1828c94825f04dc16c812eab1f0c1c3a4558d88be4d8aac5c46507ed56263a1841518fd561e22d8564ab0b01341fe558384525606931874aaaff071c0fe557da64a0a12abdc5bf047555e608b84eea6274c4c0af5451802a5142abbc46107f955d6a288088aae71984122557188c2011c1fe556f88e6546aab6c6ed0dca55ae95e9380aad3137c2048c76aacf11fc05a5565a04e177481f55638f521e9c3004fe58a221c2c3a44fb98abe1c943d54f938b123e461dc87c49f133ee47c48f910bb23e4a7dccfb90bba17847f24fb99f72176c7db484f8e620c44084884eaac313b4553555f8886019494e8029008e181294ec1c508860114032802898674b3c5edc05307f92bb61b0836706aa30ca574cbdb17ba2ba41a38aec97bb2f6c1a5835117b92f8e064803502a64a740504bdb95d62f6c1ae8be2aabb2a847835533aa663bf2272c57709c9556e806816520bd556608981a8aa7b08946b84b7181ee) (ReplayFast.packedGroup 6 0x1ccc39a86b0ad7b0b0cb5e533384c24c3c999545b88b616b4a2d5747803e4fbaa0dc01728354bc69789416aa0b058cb999504ae8b461c2ee90c8a3cf19a48f357438bb25d0ab42c45100721764b42574388a200e42058926aa2712ec2939512ae8305c43bf92c2ae7f01848e0573d87be0724014481d903a0adab9dc2170c455ce62b886b0ae6f19fc12d573583225cb2b40c31305f94e9e29493a6acff0264295967e84fb012c13e560dad025832b99c47519d15b8ea7d85292dc54fce01e93f2ae6304a40b380e6ae5f034c26856e3adf2230a1b7c0c902ca0ad40a7836f10c20494b71572dab460ce4b95c44702b92276334889cae535c8448293baae4f4b243455725a7d62404b905681802a005c0c8968090cb477c2f0826710c95c8e05a801d01f60c4c0d957218a5212ec0b38550ae3f00549f7571da21a43cc308911084fb09f4051571b8e7e1cec2c848b385360a7424282ab06264f82432c7852ddd0dbe0b280c9036a06ec0bf83bb029e219443088b310920dbc07597198eee12a42b35355a6aa46fc048571783220ce44a057158f0a05b42aa45e3921e178ab89c26104b60a141b981baae231fac91c570f871e093c1c4570dac9e0b3c3938566ae170f7424f8028ae13082c121570787520f4ab82c6f301b15c0e22783e92e03483434856ff80b2505ab7ec66928d15bee011953aadf319a4238889aadef19a4238889ea9f71134a7d56f5875a1f12978c48500aa4bc2024c0492b51525e2969496ade719a434756f183f6008c0814935920e248449a56d5853219ec364414382865b52b72c0012dc95bbe46589310d154f5e04c93d6addb1784b6456eb81aa00a2931d2630e8d5ba615582af03f55b9e2f085d921595b964679416adc7212407256e1807a12dc90153ed807e4fb2b6fc2ab055e1bb437f96dd8c0207eab6dc0430276033c07e56d9847208cc17e56d782260bf2b6ac2c12a755b360e396cc87630ec41c456d3919e23bab68c029019e4d02b67c13b019e048ab66c2712b955b2e13892e4ad9319a4409557f84e255fab63c00f01d55b0e0e396c283ff08d40ff56c58f6e164ab61c33904e20962b5fc9310d2153de13b94f6ad7b0344a9d56a38a660572674c09919d15a86a418448ad271e649ab566580c21092a2cc1f328b1568615582af03f952ee228803902d64ca4a09d1e30141069603381a4a65314a40b58554a3af119cad086a69c3305a40b78e189b3f05bc25b8d9981424a5c1f34d93a7d621749dd4d85827e4cfa6b6d3eb252e4ce26abc4672825351e23894f099d314ac44d4ccf8c5a567a0a6c0592cad046615882ad02bd01be08c81132a75004e03780131a7101be667814d00de098c6678d9308a200e404a8d7702ea475c0508d572cca20aa667c27900df004c0378d3891630284458836c8b031ee426f8cce80df01bc6b6814d85520a9c01c83d5012a35dc23f86d10da61b2c6cf8daf1b5220446ab8169029a02d46c280552975053623f88111aae0aa4152817f033a05346cc885f08ea1ee429589090b02167c6c5481183224ca43da42a1838e4f1a037cd6d05520a8415382a308a200e41ea80951aee33a46c9817508fe11748eb8d572d4221844318849102220c433a969300aa02846a391b7016a5a8c0cd81972b16071c1489341009e2a940ab82c1089207d44be823900de33ca8ebc2a9054e5af26b6d6bf0f52119c15482a1054a0a9c1518451007233a423f93150b72101c2b48567088e149429984a90d4e56cc6ab83e70b9a35b446191d7237a02740a956c18e52135ab5fc2a9054e00e41ea80951b265afc6ab96a102d621848de881111f60154a508d992b6a362ab5fc2a9054e114404a96bd9b0a53f467993d90962362ab5dc53d27f95ae603092f6a78f097c9e3825aa99b07f4a6686a6ad5b19d4b56557f809e0b0cabf56b78872111c35356b5a3c24bfab59c7430a455ac6241819d0171483e308920ead5f006c01381f4ad531ee464e56a58e560b32b4bc6e70dee181a9f0d2bd27c15a1e23387a925611ad623a86b4ad0b102c1f45665a37a5a820eec03f03b956fe2389664ab5b09acadf5545861255129ecc03327b14e9e01e93a6a71f114c9c74bdd88de56b2576caed17b950ee295943a97c7058c5f15269862249a29e6c03f27994ea621893a8acfb113cb4355b5889a59f2a8dc4732a3549661839258aa3b11cca8e54fb806656d248bc125122d4fc602194fa992f1c2c64b4499807e4fc20e1c2a703850f661ec8498a57700f495d49438546250ab1dc2752d0958e6183963aab8b0114ae25629873258a2a95c4732a55586e1cf961aab7318b4adc55c18e1a5702ad1c2712b4555562dd95548ac31ff42b0548f889e523aa66c3792999535e18394d6a9ab0e7ca6a429d890a0a7299cc45526714a8e0b392a2926b18b449a4813889e204c1f455b186fe58e2ac5c6752b611fe63fc92aaab0b0134ac5544988ca561295bc67d28912dc618b8b70a513045c94d456d8e7e4ada16cc71d2511004e009845d05b200e41ea809705520a9c6c987a91b0a16e402d856d0ad22034254843f1186124c20395a6a6fb19d43534d7f8e060b140fe42d99b0a1b44b4b846705b200e41f083d5012e0aa4153805b101a230c6ab8d7f0a66569c2dc937ca6db4db40fb56a384ca35b2b4bc0131b25595e20588ee85b3)))) (q (q (ReplayFast.packedGroup 6 0x19f4301559d88f65672c1cc1950f695e7e0538019278d4ca622a9328ada3071cb6853c588ee137c9e2956ea6f30374ae0512d856e52bc11642bb860a038415d4f138ca647b249ac7350b7e24d262ed0cf04ca428a09dc4d301a2050c6228b0b23fa01149b48c5d01ee04ec17e96d9038a07ec01487292611317626980d1188a2c2c8fe942f26124de2622c6e52f3d2c2e38086ed09a12c1e0b58d5c960b17f4a624aed896e12d48964ae9966e31741a88c44869f2ba4576834f160a0d24583434f86b60d3c5854ed38b3a167c79b4ebd809e0b0c0fe46719e263af40b38ed28b9719c42e554ff85ee53fac1bc3db08c252fac1ac0b7076a02d23b0c76106595bae02281f9062a5b649b496ea8947128c08d80d8b0671c7c3a95831855a562ac17c43d016d476602191d888cb119490342b1855a0ac40c88158a3b30aac15891d8b05b1bb438082ab056260ae2688102b03714e415682b1303560a626b8562b04f1ea42b35825855e0aac02781fab047089467a438d84fe0e32c10c5dd1add607e2329362b03b098ca88581b832a0582bc8c6752f210e3615682ab0f520e32c0cc2af055a4ae2c0bc2af05626056041807d0051604e31086c8b02309e4a88c2af055a5442c07c27318995fae13b91fe989b0bb417582af055a096412f867b053d311e33a82af055a09ec12f404d87b601349624c3780c25faa08cc533023130d615682ab186e30d462f8347188d30d615682ab069a0d7c61a4c37855a0aac61b8c4d06a631c2733c0fd062e040a732ce671cc95f4ebe98eeeb01b17349d88562867b034419e815eada7115c135978c8b9347ac8f380012da624a2125c24b2baa17240fc57cbaf96235ac05c0d30205602623183db0f524afc26591ad27fe10fc2b5570d862e5c32bead7d5105d601e029846107f121b64a7886ca96b11849bd80532aee17342f6868926ae52d2be4c4672f91597602c965cb00b19d4a05580388e2137cb7f87b929732354486857c829b10342ee8611044a52e40a6580181a2057ab36c05908e259b2a37d46f12655ffe1eb8527291a5bfabc2c4532f095ff68f493cf02995fee9e791e8aff309a48b557f78c22104c11285db2baf52e4aeb53bf8826016411293bf11dd4a8647792a10d195fd61878228afe7149c5ee57f18e86137c6645425a84a5e82bf7c8170c814fde29593f727655fb60b8933923c6542abf5c3db008e4b12bf4c4710f72167c26f8582afcf05a4aeec0372bb95f96a469436afc71a8c2b449118e86326a433c867122150de20794369837176c60d57dfa05a5f7c81249e993d207644f957e18df21eb2affc5db2bfd5f7e2078ba6822f045c27844db9926136c64257ddafb63afc01d8ee8afb700dc01a900290eb05bc15a88750141150e2a183e4927324dc49c88c511a60fa400088eeafb34784a8541a589060692685cd0b1e5e10547944d0b8816102479d4d099a16342417e57d78bba249abeac8c707d95f4e3dc8ef69837306c5c48631183947569f685dd23a95f460b19076af874914be157cfaf864dcc37c86e709ad3fae7f5816902ea3fcabe6c859070d5f2e49e86b0af931ea46e557c7a30e10248b855ff84d219a44a347978f2e57fabe2c7390e7a1b943789780a48b1bbc92257c3887e10d49b992e10ad138c626280d301f9386670c8e3102c6387abe0c4b70962411abdfd21918395ace2d096b2965f2b64597863116615ef602d93ccaf77064c19a96a2af73124455357b7876a06daae8d3eb1192478442584bb1b260324b90817f2ba2039abdad3cf27e5475e1f483e70b9a12a48eb57b381ae057abd8c211042a0bf298fc53306720e2c0af87970f4e008c06b931f04bd5dce0bf9772af5f4aacb1a81baaf5b010cb6d810305620bf2a09c17528265eae3c192feaf53137cbd3c59f0f723332bd2c0d101f55e8e09d9390af431ea423386a6af3f1bcc268552388f214ac0c39522af3b1ea48eb545380860234a298090af3750143a9871d03f55e663768752af2f0aac15781f4af2b1ddcbb35793a39a1d4c38f856aad030aacb404df3919e20aa6f8cdf11be64af2bc8c2ad055e09828f5c66923d54136826816321315e3eb7396c8af1b1e04b795583861e560abc5c417081239f2b81c5e12e0539d673a8417081a459294bc2f10c4945ae2289339252e4aea73cce79082a102c8b24e79a2f610248b54e459c8a39e4bc4c415081639ca73cce451d06102473c4e458832105c20691669c8739142048e42ab2f565ca4756b5ad6a20c2bc3c47711355de623a9778af0b1dfcb7957839192212c07657818c121992bbfc01f0032022abbec4332ef747842ab53db812a14ac9ed941eaef31dfc3348451012a0f542ce852728d2529449483e32ecd5dde0b18b42aeeb5bbc1f45773850e550abb8d3a327d55dbe288874aaedb19a4bb5c77f0d115da62dc845b0ad15d9e3348688aecb0afc17e57638862153a733c5271ccd367e01c84511b3d5d86334975caebf1784b7791deaebb1e040b792c2aeb705bc0505759837658d42b35757832a0ce498857558376044c0db469189be51ca2a2c0951196230c4668931113620d4348854501415aeeb5d8160aea70654b965751886a163aaa7c03908a25a7c0ba954eae9f04fc0dd55ad82ea56b2ba6d3cf290d5d2e2fa872703ed39fe2f086909ceb39fc2048e74ae93) (q (ReplayFast.packedGroup 6 0x166c9e247ed9186233cab7425588ba116422f84371a3604f40a287ed04aa605c5ba90e3043a364488191051dfe43c4ba19557220d2ec67df840b1f9d2dd6bdb8b7496d336fc5b44bada0be439c0c38f9696eb116468d813f04aa10dcc0b820b237e123422d84d30e721cfc1c78d83096e352a12ac7ed04aa011422c8d1b027e0514246845d2dbe471c04697b726d22dd437286f128ce5b725bac0452dbe4da437286f10c024b2a55ac4fd191d1fb612a848d23825cfc366806530a9095668d8145091a117422c8439086a095455a87ed0daa1b345d6875316ea468cbc04b758dfa1bdc5ba4bad8dd61b9c5bad579174616323f6cab504aa346c09e813f091a117422d845908be10e421a924717622dd45d691f523e61fb437595790b192eb6302924709a636dc6ae4b758c0a134c6df8b7509de1bac8f98c012dce2eb45d3911c980332f463d851319612ec622c9247156a123412a8c3f1a3604f409f845b17622da422c845b09a6123422e845f1da63c6c8a586cf2c0e378a5d8c45d08b243ac302924708b6134c2468bb1229e310485b4bb188b2116c24684d3248e117430290eb1872117c5d897dd024a2dd427786eb23e65f7c6ee92d9180130e685c8c4122ad2ec67908ee92aa62ec2600d33902e220bc42480e70192417a5d1c6c7076e1f025bac439086a16341c787ed23e92ad612a845908b6346c09f84d3027a123422e845f089613c465d8ba321d62ad4923860518022dd425a838f23ea1fdc61c915b217631062ed8bb0987312d42cd8f3f1962554c7744b75a28642e48ab8b7522a93006816902b204a400c5bac40f190d2ad655a8d1b027e11645d18cbb08b62da687284b520192ad636a86cd2c56123412a845d08b25f145d18cbb1a3604f4278845b027e134c0a2845f08720e3c3258653280a4aac3a98b750dda2da477d8ab518024d0485f4ba39976346c09e84f104aa116422d813f09a60514246845d08be01b45d18dcd071e1ce462086d50d9a192c329940525561d4cb158b750dda1c145b483b5035646fc1008c3908123bf261ccc811636319c1b28c389883181454f8d0b18f52eb620a97c6974732ec68d813f08b636fc22c845d175a18149238cbb1a3604f4278825508b604fc2698145091a117c21c806d071e1ce48fa831923e61fdc3768705156a0d146009341217e2da45b68ba318fa081461c4b6d881210545b6916e98732e8c63d8c7d187218b40ec8baf860644b255ac28515692eb665d8d1b027a13c412a845908b604fc269848d08ba10e436a86cd2f8a36fcb15838f0c96194ca0292ab175e2eb21c7c38f188231dc2898caa988313ec27e8c7e987f005c00e808c98030ce40ae81ab07112ebe09e84f1028a1994bcc814516ea2da40c99369011a005c0af824f06722ad65d78aa1180213ec5f84aa1956a2a825d7cb2b013a300a5d6c6d50d9a539468d92ab280a194c325848d04aa117422c97c5197604f4278845b027e134c6a68dbf217e2da45bacb75196632c465c8baf1882329463c83ff03b215ec8604b75975a13ec2bb8ba318f630e46418b7519012eb66538bad195e30fc656857916eb07643e690cc96d32da45bb84fb16e942fe1da95589e7f166cbf68cb10d0e32da6dfc4b70962404a6a6c1450ea61bb409e93409977095468d813f08ba116c22c845f0896353422c845b09a6123422e845f0daa1b3c92386051da65d1487f8cbb1d863cec25d8bb0997718142698dbf30a62ec663d8bb10c6632ea769d0eb1e36409c8a590b7229e45446f0c1712bfd36de30292472e8a37846858db69bc3491c3028de09bc718148718de1ae8a36dc6df840b22d240ccbfc90be9b7f42b481f97f9230d36de5d3985b18f535768a5917b1cf22e9a6a6cd4d21fe36dc8c1914d1aba431a6dbd0a7220a09a46ae902722a605c499c877f2d69357613485e11aa745ac8084d4d9e723c6c79f8f371d863cf477585271da61dfc25d959684ab346c0a2843700fa082c04198172e121b54366825530a90e3e6528c790a0232d212ac145027a04fc22e845b08b210dc21a942d29fa4e04c1a956d27c206ac92282d10f561bcc06c8029049a09541c7834f1aba36e46de8db71b763534c248dbe9a371234048820b30b2346c11f865f0d9a0a7ca169381032e13c454e8d911b1a0bf268dd859091a024422d84591a364bdc021801d00c6617c07e8b0b988a2c2cb6c4d1b891a0244c2c8d1b30ba354a6eed84f21d5376e6e68f1d096a3afa6e6c4b709623b126a9c73f01225c24022808b00c64da438084ee9a37123404898610d9e58f4c2c845d08b6116422f8a9d30c6617c022930d0116018c68d8263189a36449b44d1b9a3a555c6e68de11bb6354c6e18d1b081635b268ecd551b8a37946ee8d1d1bc617648b5586385326182ba2d6e72e896186c2c848d0122082c14f806101160114c2fd70930bb0c6c0dd585b897640fac2cc3a9076a06e2c2bc3af04bd615614f97b787525eda638c7cb0fa231c2c29d0e321fe12ec808585186365c1abeac0392fa92a7ec268a9eafab5f54050584f84d2428ac26c5d90bba3bcac25c0432bb5612622684090b365c92c23c3cd0375611605a80b9002a0854552972327c1547e26f859b2d3e547ca39433d8a7a0cf2c21c16f128d60ee023938307ee1ca4c1d5841883e57c2c1fc4cb2d2160f620f959cb077) (ReplayFast.packedGroup 6 0x10be2958099118620ac0589113007a0f54430886311a610bc78584510142098c87e846f0866174c86f881d224a19a4b4291270d9a448240ec7a90da2475c20591208ba75f9c65590b30d96449cb1d9121286e4422217c0b12686444a058c42f223620742e98f0b2b1a02c2618c0c927761ab649d817f27023e9a058c42f223620742e98f0b08be398429384bb089a00f41ea85df27d6230c46491e1016257949d295028163233c41b85992a4a124c7d3846d08fa025ca9f889b224e43f420184050d5a15dc058442f9862117caf89363085d5ca62049108ad9f117caf85363ab1a12ec01e8f0b02e2174ca1684071f4e4fac46188c9119e212c9b1906f21fa4424064953500b611cc28355d184ee437a40ed5d1103a059c9d2c17320de53dc86f481d880e20749f5442f9cc210bc23d8e61080e4fac464884b1186233c25d803d0b66078489086cd21fa44248938d4709ba54649d2906e885f5744368842f2241574678595d11862446aae8c40727d605c440ec8c923c212ec226939d2211174e04d881d0ba657c2618cf0b02e212ec2a08451007a0f8406d8db31f4e02f473085d30b6611ec9b195f120de101c3f695d12a6a364c88484d309ba13f4937817f015e55046184db3890606740d296b10b665ca42779540903b20748844daf84d25b3a40ed11b0a4e3c2c0b884bb08a200f42cd9503082a105c8908e610976150488d83e101b62074859823d0122045c87e910909a655a240ecf0b2212597c13486d122490a8633a82a08ef7008c0b045d382e2116422e90ef0976174c837936325ba39846b685df882e44222e9c45921de12ec22e91250b6605c401a843b1b6636bc29480c90ba6098c655826921be42cc6569235064e31fc94f8e6110c2212446380e700ea4faa2e9c0c90a5212ec0b88035087210d422a93392d9e2f8c4a2882b105e20c42ef85e10ba605fc42491e10b1e039c075855709ba0d4c182877b07b220729b1d42d1f4e16cc23d8db11b6a065429c85930b1e13743f695f108ba449496e96cf0bb2178489090b323824c3400e93690766058296ed125195609a486f975321651fb620395a70fda43f263bd109222612c49b18f0b08a200e404a83d521fa1024b4f88c31192233446791e1106a5e04211912118ee446ca51942d20de3e9c294816b08e6579c2ab889b0142449c34286cb224931deb4f88c311ba233c2048451007211bca8f951d18ee05fc7d3848725b95e0687e95f12d72446ca8e8fa6aedb14f429d9370ae9705c4c0f8f0aae87127c24e815e928332acb6690de927f2504893442fae7e117c217930b216510be903901d00661064054827704c6437c15a91d5089e09ec89241e18c4e1b5c892847d127e0784217973f1e1510be9c28667085e47a446188cf08325d0c038860d080a43f249fd1250c4e1b5c131893f1e1609a485992e5183702f47d3493f84c6117c05441e1883244942ec91e91196205c321874110ee24c449f860d0c4e1b5c23e803307c201b49c2868b0cce5d0c78581e125e6449431382450c0a306c8595743817a3e9c14c93ef2d621b2400f924925b50786892827304ee42cc86f81e10f0a0ad4889920920395cfe11292f321655ca637c85351746164aaa0d5410b1d5c960ce96b1034a4a6c2cb95418b2214dc5d1528daa824aa2608c20300ee08ba436c3152c6d0f1e08684fd031621b43a443c385560c5417e42d5878e0b541e14b6586824cca5b1c70d251a52225b0cb6118162d8c2bd8c1896c330445b0857516c930462bb857918215c865508ef8a8a74bdc09f945326d20c6c0d956ff84f65e7ab7cd7ef11ad5b7e230983eadbb1134b944c718fa631c2b67c4512fa95ad6230983cad5b114cbb645c988161722b2fc4552fd957962269720aa6b1134b92547d84f25ab248bc9172a694e9e22693a6a29f11f48a7476181a251f215dc71905750e7e1cf8760ab3b116cace55b380725f6aad7c4232e7d517603196cea577113495d4cbd823e32f208dc11b28b94dbe01d936ea7ff0f6c9ff52ed805e4bb2acbc27f2b6555b6b7495aea93711c4a4d5483888e520aaa9c76b0891209e40b8826a9cb1044b7f53bf8e4e55f4ba553a581925cc29d0c46f2a3d4cfe46888c529f54cbe01893bea407137c8fbc40f286925ae299805109964b7c90f81ad12d547be2cf852b300547962cd95e4a2f70244657942322d3079c07d5155890a0a6c14e93e0a2a71044bff515187ae5be28a7c3db08b24c1a8a6c4593081452e2298669292251328a1c6692741433637e86e909a943068f6967525cd42ee46188cf2cad42de3a18611081e326a812c3272b153cfe13191ea9da7116c0abc47f27de19ec14c801f0042112405c815725b5378e23f85b9027e4b7497d933f2e9e065c0cd831b2db25c226e6c5b908b61594297813f2db65d64ab04dbf883a4afa6dbc6c323dd357600a91b69a9b1a6ca354d1b836a06dc18e8146902311fc4084cbd8b0e4f7a2a1c5d90cd2113c1ea892b118a227c2a1976699771dfc3c290de997300f4ae84caf802e4e92656c271265d32ae1359124994f0aac18a92bc990f4e04030965e990304fc0d94c7f891e095263ec17123ca4ce263dd40501f531e60ba95dc98ef12c42cd852708de137c901936b0afd319eaf38c41a3ee1ace308866908e21aca61cc5290b3630060c393c496eb))) (q (ReplayFast.packedGroup 6 0x444e1048028914f229c8d7510984e64cc421d80a6a1fb1dac3df50ef89621684a8150b389be167c28d4daf8bc236ba80ec03902ea509a154c20b053d0a9e15382a91031221e44382889f4f00e422b946f23cd32e60b38cb89cc310eca554de3816a019c2784db5863e5e4a12ec67504b936c6854910d044a395a655c5e10bb6455a63bd51d279e477a618c41d234930ae1ed842498371b9c91349498b0e51b24a0c6fd0dee14fa49fc03f2e052416237915291671b9c37b8608903b1bf437484d08fdb11fc05a80210d391e4e31c869983b242b234bc8b301d910be3c986970f4659da076c0ed0d32444c22d881d223616b4b92969081db3e9c34c911308b6207488d85ad0a5a11ec48290ef1e1603b480e8db11b6a5a4495884a9099a10bc730813f2b3a5d3c0da87ed075613742c687632612531a34cd0fd0d323e9c40e8db322351a6648290ef1e161a6441788c72d3e442234ccf0b0a822414877881d223603b480e80bd1cc216cc34c912508ba31da34cc0ed203a3c2c48290ef127e02f4730813f0d3200e4050881d223636c46da8681129242cc4a081b50332067cb6c493f903a446c076893f20392526785890521de00e434c881d223603b480e8269014224fe0b594a320dd2416785881d223645347308db318351a6640e911b01da4074228845708aa43bc8929113099646b4296847b28b61a64a6d481da1fa03b480e881d2a0e3c2a459c0ed2a0e407240ec46f0ade03b480e8db5012a207473080bd1f4e11fc88484df0822539446888d5118a238c486893f120a4c5488984550b36454ca7d94730afa43bc0bf805108b20fdc05a80b907f212a400e80671b6e4f7c28e8c89024a1aac0d980fb1166449a482c81d1cc202f47d3847f01da40746d88db5091a1244482912705360a7455293e1308e055a482c81d1cc202f47d3893f22125394468809507ae241489284572ded24fe076901d0a4a14ac9fd906e920b124440e8e612212539446a890d017a3e9c23f80ed203a36c46da86d1224210943088905282a444a482c4df08de15bc2cd947302fe02d405c8067248e13c4663481da21203b480e813f120a43bc20f94c5012220742078657224120762b780ed203a2414877804308b2107c1fb84c709d636d46d896611f4e2074889859b0a4e137c09f93c502fe02bc6159453075206ca482c81d2226166c293845508de03b480e8409007231dc258951f0872540c0bf921d02d641ba40ec56f01da40746e684a9099643bc204881d10434f3cad3481d81da40746d88db529ca5474a0b8e611f4e0154021813f2c06378a0f0c3ab07a503b605890ef01da107c07680b121de2074889910908c20784785804727060fdc261882122364c5487e84eb08fa137c49f9439224a115c482493fa24e43f489095d523ed24160768821016243bc40e9113008e11841fb84c309d616e488493831e262a740a2931508fa449c87e83d708da59847d3911b03c23c2c6d88db5224a1b5c334865727b6023461f906f26d2064c3da4823830e4fda410c0b121de4534076481da212207483781e11e16115407680b121de5d2c2a0804701b64534b30841f298a4d2488d8fa70e52149c23b859b2a16135447d849f093a23740ad817f0afe137c87e481da2120784785845501da02c4877974b229a446c61889052a150dbe26f836e81db02c4877881d222603b40498f0a81db207488980b121de03b423085b92a4a4a647d3481da21203b473080b121de116487e81e11e1605c422a95f1223653942efd4192a1510be05e8f0a86df4eec433947281db3984203802f016243bc22c841d221243f4890812907ae01640f08f0b012a02f47d3847f01da444c2dc881120de03240b1836f11a223644168847101e20a407380e5037a01ec25482b3043a0894859805303ea4f9c131961322490dbea72965d2236449c296819d129103b687e8059221204a48908407005e02c487783db02e2115425a836f20de064405c80b5003a007c2ef80ed0566207403d8823104220b447e88cf2672542cb2e842e903b44841ed8db11b6a087411290b300a607ec1f885ff0bda496c99d96ba8bbf02c487783db108a212c467883129ca597499c842fa236449ca2592dc86df12d4017852901925cc442291bd119e4ecc951965d02fe0c9c49f41e18162486c87740b1885e39842ef836f1e1602c4889842f007a4c0402590b3275e098c73083e1103a4484212824503c25cfc2ee869f1749207636686d1224e5bb4892436f885e39841b78c1a8d5b03240b280e686df10bc7309109082e04a425b80b1222600f423f88110b7241bc2838f0b2bda4b5c97593af2236012c0bf82630a5642cc1b795d08a0f032401e81632466569a217c0b1222600f41f0845b21fa10bc88d852d0b5a11eca169343262a3e9c78584070846016c2398451221244849f984b70aca230c46487ed119e212c26e88ef2a321634893906f0d7a1b2c0b180c907be449490b85070bb229da217c6ad085e233c8de80b1222643f4237910909be10242e984031f4e002c9c0817f28ae204483746ad885e233c05891132b1a3c2c0b1906f21fa20447d391090ba71024a8e442f8162444c22d88c3085e563478581630b72174c837442f918602c4889845b085e41bc9a18f0b0b72174ea5690fd09525ca4ad3442f819214ac21786ad029d) (q (ReplayFast.packedGroup 6 0x3e5423d85b308b252846d9849321a2015436a840725ba43622b9c5732015041608295188ae70204727847b0b6615cc86784590926101c20e90d921a217e47ca96b11b660a1c36786d321ba436c334920e8bf315cc86780811c9e02f490d8ef88b2b02f47ca4573a1a602048688aed1df21144727813d0b6611ec09484b727e6141c46180bd20ba233c7ca95192d6213746a3829921b904f60408e4f082e434a040c08121a645348678c0f0102453486785b308f650b47ca813d262a116c29690d1084643648928573201604fcb4889112ed206d426681990f5a4a6c3b1858c8ae7020423d813d262a108c86c90d10a5a116cac68ef9229a433c22885b321a650b47ca93f31186233cab795e709ba4374a8c858d0d8e469c977413dab1a3be4040914d219e00e422885b308f6434ca168f9521aa12c41f388c31192233446388cf23c220d409e900b0ae64174a8c84dd2ade43422b9c03908a20f9c46191bd0a52141c9b593b2827b434c040914d219e12c4ac68ef9007211441ea942d1f2a0254a51905d21a214a40b58473122222842ab80a10d0a436a040d0d3010204f47ca8d85201615cc86f90d72b1a3be46be8d790b3e37340488145285643743dc94fd27024bec82e81ad2c565dda09ecdcd01022dbc86790d31532402c2b990df21ae167c023958d1df2024409e84f121a2137c32d85f90b2a0a14b908c0b2cbe16e486a4b6fa1a6435c54c900b16de303e20490d096df563477c845127e6230c467951d21a12a66040813f1b9a02422b9d0d121ae11bc1eb80812b1a3be404a8dcd0daa16f404890d90da61b3c08b90db21ba434c89084570c2219a426f840f11a2235c64296f7127a5ce2040d0d72b1a3be46be8d790102011411e8239046643646e685732a4e4af4b6c8f95032641742958a990da61b3c86890db21ba115cadf90d28ae73734040823d27023e542b98a99a1a2196e86f90d90bf2436c32d90dd08fa4c5486a87b10efe434cb03840f0e86327a32dc5f90d521b5a2b9d3811f2a3734040823d21b208cc86b958d1df216f436986cf21b6437422b90d10c46434c308840f2b7e323c2b98b6e810302046be8d791b9a4bdc805865b0daa08fc11b8a99219e303cab58f94981f4344ac68ef908a2373485090d7181e17e465790db2e421784a1d916b20ba43542dc93150f6a064c0c797c2981f434c6e690d72b1a434408b85f909be1024142972117e52a6632d86572989196e6e6958d1532082c10492fb1f2a43442fc865b050a1164c1d825a953343646e6808125ee402c8508243028a022c02390cf0bba2a647ca94fd270211fc82e817f262a4e9c86a4a999b9a434432dd0a121b2433c2ee958d0bf2102c14297210c0a2fda040c0611f2a4344040807d00c6435cac690d309e2137c2fc82852e422fcc54c840f0812146486c90cf181e196ca62436f88e6061c2cd836ea66304fcc25517b812232bc9ad917aa24b4344367805b0da6437486d88ef119e4492913d6f721b917e62fc92268b2b47042fb823d0b2a007cb2781faa633487482e52ff8b421dfc99452f18efe4bfa0eec5dd044a0772488c6cb21ba17e47ca96b9285a373235bc77f21bd121e86887c90ade101c22e806d083a436486994e509be167c3a188d511c6148428d81290952402c9f39507218242841228ef9044a2f145de80bd090e51b46f18f948bf31b442fc93f91df117e686c85f90d6e433a2fcd0d90c221aa4a62841f0bf2575436990df21b2434c3a7840f12211ade02d840b11de234446295a72d0a436c35b90d50962434a975c15721b94b7636790dd29364a6636990da8b2f16b4296819d2d6257e42cb94cf28b5449e72780bd1df22bb496e46b7a24e3e54228929921ae016c23886d10da6436486f95e70c224f343dc88d7214224f49e486b6a533449c7ca845d0da24364af388d1118a569c2549690a24f50b48935233817a3e5486891ef8b72117436990df2a4a101c408905d0d9643748698db323de435a576ce4f081a541c8058aed25d6234446293eb28824352576d50720160f8472790db2466435c2d992f121b21b5486f90d325322bb486a87b109a632ec98c52f188f61034a83900b21b64bc446188cf119624c422f965d0bb24374367933121aa32ec345933b84c602a2998d2d70a5a006c98352339c9e1034a83900b25e248cc46152f1a7d6477c86a94b321414bae36586d121ba597486c5299a412402c72790d3096e103401983e108d24a6486b847b2b3a16b429684250da21b3436a90db21ba521c46188cf1a8e13742c6858f07721f0491c86f90dce60a294cce4f081a00cca72929911a2436446294870da2436a94cd29925bb024c86752999c9e510486d84130c4e0f842ec97fd23d2437446592f31262205c85082450c0a08945d286cf0922190c86f8bc10fae4ebc131868aa467233ca7290d2a44f1b2c86e51d788a20fa2893d0d721a2434c26f8dcd0da24e0497d966121b251b48679247082a50d2892c8c32d0a477c77c92f32141373686b90d1084637344689125224137364628dcd2b1a3be26e6d0d321a2107c867840708a25a7cad393f321aa12a46e6900aa24b435c21190d9083e433cac68ef9224a234446296850d96436a65cc44d1971449620f90cf21a6174c7ca840725e1448686990d121b250dc86e511b83ce21b2098c5050261) (ReplayFast.packedGroup 6 0x359e3e58b429a3f2c3c58a85091621345676f8f1502da3d0a684d70d0ce107160e281f8960f342468a8b071b7934560ba81691acd342617c82f51a3e34240b68d14912f10dc22185648ce3225c3388feb02e25f42338c8970ce139c610197f5061e1c2cac04e6f82d205d48494e4f9d1e02f47ef4b2795e22c3c1ab8b32963f2c7c89990da963f1e0c3c0915896372c6c5938547163d2c365938b0d06ae2bba1f7c56724ba1bdc29883ef0ac938e62c88ac321ad2cf65978509167a18c456e4ad795ae18bc31d8ae095af2b5c3188b229c6f129c3ba87029b9b0f6c34d86009afb1cec1d6968099cb1f443eb8ce492e701fc03589730c452d361d4873d042e5a02592cb2515c618cc5a64d77884a11645ed48979aee225c75b816d1d89225e0b288969aef05bc7f54d478f962f22569cad315ca0d5c5674cdf95ae18dc5924ba797962e9a5e6c2cf0dd603625e5cbcb0c5618e431a8bd097972f2c317863317992f2e5e5863b19bd35065a6862d15c5338e5888b150fa22c62607cce319c21f346694ba996922c4c1ab8af48bf3084c2fc4aed888a009c130436d874e0db4af58317059a1b94b4086e70396534c07780f507a606ac97c921d0886111c232821504b622c63698284915f15342a58a5e8bf30864232453d9ce202f47db436d836206ac2fc836d115e14f45d488b115864bcc78148b186da06ac2fc80ef01ea0c5c1d388b12d024914a6992f91a2522c61b6964f036206ac2fc8aed027e0c5c0e382ab05f222c4a6992f31a825cdc9a08c0e9a834bcc1278873181f3c04768816d21ae05b47888ea71bfe3c3c2088c3891630be416482ab243a110c3b9853b1aee119438181ef04324ada1b6d64f036206ac2fc8aed027e071c04d813d1a82351c457836d02ea05a4848921d088635dc6078464915f528c457938b29a50db62fc964f036206ac09f8aed1a82351c1b68e89017a2dbc7eb48afa94657f21b6c4552c9e06c40d585f9027e04f46a08d4705f20c9c1dd82b3055635f41b688b1115e001401c802d237a39bc9ea8e3924b648726bec317036206ac2fc813f1a82351c17c81c70556098c6bb921d29a65cdc9a08f9f1af702f472c4d778886111c23282152469351e1d396812e3636726a0c13d2c9e06c40d585f915da04fc1d381c70ade14f45d48ac302ea05a46a396811a02359c90e843f013a2d8412780b9017a35026a3cac302d205d46478c0f19a302745b04c0f85920aac0f78c0e991f119421e8443016a323a607c2f900d208646078773191f487471b80bd1efd303ea69921d256e4ff25d4c7f3249114f62fc81ab0a792b0e5618b3996722cdc2bd8b42967315e42bb8b3895872b14561857515992dbe034956695db4b7c2b38a998ed2534a488c1731665229e01a95ac90e701a4059480f88a6115c78e46b788ae526a2fcc317059e1b9415583a7036206ac2fc932d049e079cb4086e9038e051c9b4821b0d9e1b5430e465b8bb2405a2fcc3a7062e0b3c37386e529a61cac0e382ab0bf20094b7581468bf306ac18b82cf074e1b94b4086e729a6056c94e81468ae72bcc57c854715e114f627686f909424874a694487a8b25a92232c0f52cf10e7e1069112844f22941cf4221872a229a0e1c4092b6a5064a0b4189805e12d4b98413d88ca433c90d808188ca433c24390d508c202042dc90d121a6449c09e8f9521b21074a92413d890e435486880811c9e104c02c813d21ae11bc1eb853d20163be401680951af635dc094912729ca48cc7ca88d111b2436c408885f1052115c82e807b0a564ecc0648221044e089444f81830312203c439866b038514f623290cf090e435477c8095027a435c0408e4f1afa35e44b592bf235a132c82e84070a5616e420e9373243e159c86893ff21b214c4391805921b61eb422b92dc890f3be422a80811c9e04f486b90d3090e402c0b8950b0ae623ea243c13d21ae434c2cd85270102393c243843f08fe43447ca841117ba30e40bf9318890f1194867845900a2434c77c8455027a435c29380950102393c29e966921b2106c2438493280616f4850824521be43041128743175114f677c809508aa14f482e816b08ca433c22c90d3027a435c29380811c9e436c2fc90d90836434461c966d25d63e522fcd0db08ca433c22c80811c9e3be4016841d0d9a59cc24990dd2e4216f433486b7258514f6869813d21ae149c0408e4f0a7a436c2fc86cd21ba11d4334915321a117e609e90d70a4e434c29e90db08ca433c22c859b0a82020472790d90836434402c84df17ba4b740bf90df0f62430490e877f0e86334429d84ea8a7b1194867845900a202047278d7d1af259a486c841b090e4d241fc84c70d2a51e429e940a890f1194867813d21ae020472790d1090e016496e90de88cb119486945958d0a59c2232c0811c9e04f486b846521aa53ec4618573919e539486844658102119477c8aed21a111960408e4f0b2a04f486b881120ba14ac2dc845b2a4a020472790d123de436c8688451012a0f841ea813d21ae020472790d3084a5394366922711a104f62b980811c9e541c77c80bd1f2a04f42cb90d4827b434c2b994a320ba541c77c816b0a52434423290cf08a204f40408e4f006653ec87788c321be233c36790dd2cba1b5486c44658ae6528c82e80990102393cb6f90d50a52119477c8455017a))))) (q (q (q (ReplayFast.packedGroup 6 0x1ef61ac813c8b53593c18b8a2b18a6315439585f9059d0b26383854b0f9206acb25894b129a4a9c47c81c916ce1fcc62d8579074a589a0e4c3592ca5060e5ac8b97073a052c1ac875f251a594a059c31700fa0bc41e987c9035606c41b6964f016607241648183161e2b045958b3115b21c1cb25894b254e585c3f98b3483070c5c03e82f103620b240e480b307a606ac100836d0fe6060a2d2c5090e8a123648985a483071ddc58187c92c9e060c55f8b191622347c58a83a51579060e3bb8b03054a1d7c2468ac5167e2d0c56e839d0e620c3cb25894b114a4a9c44c81830f7912362a3848d15922d542bc961712de24542d3448d8a8e1ddc58185090e8a0cc64aa89150b550b260e480b3062e01f417881ab03620f4c1b6964f0ffe2c5c5998b030fe62bca0e4c31700fa0bc440283d28167189c18c80b3062e01f417881ab03620f4cb27861f169a21cc3ff8f150ace1a843f68ad115ca2aec56c85470a1202bc7e540b38c4e0c5c03e82f107a61f240d581b105f20db4b27872b2d4a0794a0782cf06321fcc3ff8ac30592086456b8489039202cc56941c99c72435c27785350b2502ce59790cf1d6e2cf457e89130b5101f6198862706320cc471b8bcd1a122c1c1d58f111afa593c18b81c900fa02cc21a8437091a121c05d81b10ace3c547ca86a10fda2b445728abb15b22b9c2a380af1fad12365838d091c6e2f34198807d1596189c1d58f11091a187c4b98b20891b0c5c1b68d091c6e2f3419881c900fa02cc565940f091a2c3409e4acb8c4e101c868924b15ad01f6313831704864854041807d010e07b40f183ef158e18d44d78028958f26ac01443ef934600a2059c1c90662189c6848b0707560bd4788964f055606c42b383ef21a23c54590861f12e602cc35087ed15a22b9455d8ad90fae151c05792c71fb91fb631b8b4915fe2b1c5968547015e3e72350cb3116a62c042a38f9c8c3f187c6a08b468c3f187c56f862915c1187e318863716890fbe0e48b0707560bd47888d7d06da0fbc30f807f091202e4035461f862e1cac16796a503ca593c16445cb887a57da1f7c3170e565a940f983310c4e3424b2783f715ae4954365861e839306c493883311c6e2f346848b0707560bd4788964f0ffe072492e869b0ece561c3d841c98c4e0c5c09f824921a22c8461580f5062e58dc393964f0556072424684890d3a495a198c3310ffe0cc40d8927101ea0c5cb1b87271c6e2b2c5e68d09160e0eac17a8f111afa593c155813f03922b0c35041c988b615949b984930a624d5c1f787ad2e7a072436889730b951a863d892570d424f9c36887ed084a57c47274abd8af22bda198d64f06da35f458383ab1a120c5c55e940f03620cc45758b13158e2d2c5968b47167615e45818af895d70cc40d88d09160e0eac6be836d2c9e2bec5758ce315e62b346b38b3e964f2cac3eb8b3095f71c2438a8b3095ef1d1457c894b162e4a9cb134ae795ce15e455d464f83ce193c1214af396ae2ccc86c8b4115f22d4a575cb0707961a5a561c56f022e2b0a198c3170e4220143a9418383060cc255ecacb1a122c1c1d58f111afa0db45d48af30362593c59387150ace3adc66f854721ba2af457d8aeb0af22be486a8af6a1bb1a1c12e910e99bf2c5c5ab90d915f243545a94af98a121f4466f4af3ac9e435486e8af915e22bec5758af70ebe1f2c86f822712ba46c457950dd84ba566cb904ba9975204f286ad59b2c292ea66848f1106da0c5c5d4959b2d49433e58a8b5306ae2bda579c80915e52c0e385871116a52b2e56584692412433a57ec30f192d2b2e5658f11062e58dc39382810f661d949824acb9a122c1c1d58f111afa0db4b2790d503622b2ca028afd16062d4c2848b40960750145818b43167e1f2c34b4b038a12151c5648b5516021f342bc8fdd2d62463257ecb2b16662cd43e68696959706c4b278acb161e2b045958b33166a1f342bc961712de24542d44acb83622b2ca028afd16a62d5c5818b4121b21f4405791852d623f5257ed40521ba2d0c57e8b3f015e1f2cb2d8fd4a1bb151c8c08acd8fae1f345aa4acb959a2b2c56287cd0a8e460286ccb41159615e45ab4eb796223adc5a050d585562c1c17a92c6964b43445904ad795ae2c92580cac9015e2c02868d0d10c725042868cb470c762b7a867d30b2bd538de58383ab06da5cac71b4cdf8e8a25a4b0d4b2199be2c8278acb3f167618dc56e4e379e220db458383ab2cb24b34af54d0983623422658ccb10a92152c65f4cb19962153466a42c9859203bc07a82ab08ca5cf4221844524fa38da684cb0707563c441b68f152bd64bcc68450a1827a404c0b290649a1334240ac815d0046111c1305093827a404c0b78f009e2b2c1c1d582f51e220db4b2c8f152122541c09e906502d23c02848d507201704f40ba816d1da13fae28487d723013e5621a84390b253dfe84890d69e2b593c18b82ab0ace1c9cb1b8f1503924d5cac34f15ac9e4dcc05c964f112e04fc0358464960f3c446be836d2c9e0c5cb4081b103561b9416682cf01ea59640e3910904c23be47308b069e230db4b27831707525a040d881ab0dca0b3c07a83a92d021b941679659059a5c1c6be91091df22c1c3ff85669df35c6c39f8ac31b39393e7278f4a979b0c5c0778bcc9d6f0d5c5794ea78fa22d5a6decb3f1682) (ReplayFast.packedGroup 6 0xaac18b807d06e206ac1e4813f016621640f281f30e4206c41e7837d2372128cb0c837f0d2e1d143de8d971e02404c9b4808d15ce2b4c2cf865522164434a16847b2a821d0c3504ae782c64194988815d268e334488547bd8d2e15cc2d08ad3013a3aec25a87bd196e1d0c2898ae58be23c12569cb2b166e13dc59f4745862e21640f996190b9a049415982ab21fe40446c88eff02e24da43a2808d1597107c87144a38e7e49f49b480290ada4c442514ac987e2134a562c423083e181a561d06702c640524b7c1f303ca1cac15594592bbe25bc55ec775261125c66858f2092cb14e4c0049138846107c30247bb861e143431d874a8f1318ec93247878d5e1eea3a2c03d257612ecbc142339daa3c740b38ebe816702cc11995ba8a273c2c3bf8f0687f70f241b691be846701f41be80b316e208cc07b872d12260fec1b6968087f70f2403e436d8de61352119c045046507164b88572816701f41be836d038a144c3a282c301ea0fec05180b31df63c1c2f08ee6816701f41bf8789036202ca3a2c7870a2601f41be837106fe06c40d587890ae602cc3438745157a3bec75d85e109763b9c599972d12c7059c768478980fa144c489837d06e21d1478047878a260db403e837d06e23c1c3a2c0a301520064af145138362144a370c1711b5d144e03e837d06fe1b842b98721038a0dc42898bf7183e30145f48c1d18262bd43eb87110a1a07242d5891512c9144e03e837d06fe1b842b98721038a0dc41a283170556144c5fa8aef17ca2fc45fe8bfb0ebe1c543eb85090f12258c4ae894f114a1d1457e832f0c522e0c5af8bf9075646a2289c07d06fa0dfc37085730e420dc418b82ab0f0e144c1f18913157a4392560c33129c5144e2b98c0318122f9c60385130fae1c3ca71894f15e2258c0e44abd838a25ce22c83f48f0f18ac31a863918422e2c1e491a88dc31c840e2836d00fa0df41b8837f062e0aac4b980b3013a2c6c55e809d0f0e0f8c1fd86e115811e1e5958b33161e2cc42898b270c6a1e1cb1194e28dc3360c656959b0dc24b2a560cac1013a2b0c1f1984f21792b0e5958b331662144c34390c89583027413490eb07c62cac598851322092af603e81c506fa0dc400c91b504bd25ce489836d062e25cc07a8abd215201140a3497392260db44b98abd84d2443a4b9c91306da01f41be8371062e0aac8548d9712e632b4acd86e18cf60ea41059341053d12f64a9894d121e49d42f286e109791d4e55e8e568e431c8403e8317079e1d4a55fd0af2dce428a106c5db21d10716489807d06fa0dfc18b820d038a051c0d881ab01ea15cc1e480a31b2e3c0472b9681157b02f45b78f9c838b083403e837d06fe07142488572838b0214043820d12260db403e837d0556365c55e90a9079207148df4abda21e43fc09f9013298a108c8728cab096e30124b9c973221d0836248820c92e709a496590a8816732c4059420d80fa0df418b8973237208340514973835601f41be837112e2021c04292cb12e605740ac844729e925ce09f807d07920df41b8831705560b4437286eb237e036412c497180fa0f240d5837d06e20c5c0a380f501de09646be96811df20274689425992e6072c10a82588ae715cc55e8971182d2af62a6854b18052aeec00833d27f925ce0e595df04bd25c62a48c0892df110c01449138362244a4b3c5330a5e0362489c07d06fe159cadd807d06fe159c5b8837d008a244c119c2330389244e03e837f0ace03dc15583c9237e5314a6148ad88ee4f6a439c045265602323f6cdfd1e0a089477347bd996a301c660809d0a963c022d4c4b109763fc2272c4e502d6059c76744e59e92058c825436d80fa0df41bf845d26f90d562d0859b1ea10b2676196111e6d08d603480b4841b03d40a340b396922cb42a38b3a80fb0c5c1b6807d036206ac05982c9041a57ac1198146841b593c2b38209041a036c07a80ef2cb204fc11a8355212200a421b92071e02323c0b4813c86ab0e7c93e89a5132a26c44d489af134e2c0c2a38509021a139211ad615046a0c62164c07d062e0bc40c1c7ff07a502ce18b807d05e20f4c3ff80b3062e060c39082cf0362593c2b381ab06da596484882c883070c5c03e82f10362593c2b380b307a61f241b6818306aa1ef462f8c65173a15242d447bd816615340d5836d059304f4164814902d242842fcd5071e010d5605987bd06a90cbe1ce832e86ab0a940c1831700fa0bc41e987c9035606c4100835519b22f1c53e8b7f0e621c2c187839d0fda17e466b86312c96252c4a9889910fe04346658873059a073cbfa48738dd613ba3f6c30f062e57ac16781cf0e56335431b964d12a621fc116806d028d0d5605981830a920c5c03e82f107a61f240d5835517022d6c2d4c50906622bf21aac0b30306052c1b681ab0362593c2b3854905934194b2c815902ba424c00b84390149060e059831700fa0bc41e987c9035606c41b6964f030632dc6608c5916f62ed40a582c906aa3024a078cbf2c9a252c95396170fe6330a164c7c90fe6330cb0b897129a9060e0d8964f0ace02cc1b681830f7a31420c1c0b3062e01f417883d30f9206ac1b6964f0a96060c5bc8c57073a052c1ac875f255241dc456965912ce0b3c38281c8830702cc2a5831700fa0bc41e987c903560db4b27870703060b2431b86310b52)) (q (ReplayFast.packedGroup 6 0x18c9aa46998116023411b91be84e7167c139458b8abe13422b9c66908f223921c2c4512f790abe9e785d284e71044c0142598e86137c1128bbc838b0a7c130404d809a0e146d281c51ade09a413941c584b236841c28da5009a098c15782ad055615cc0fb81fd29ba19840e2457384b236841c28da5009a098c15782ad0556195c32a81f5002a07160258d0f04d604f4626825f08fe10ec0e2952505d706bc05a4259809a098ca8882eb0c4e013413186ff0dda0bb41708da504d235bc12c8249008a56846268c370c010e16c0e804c85d70134139c263055e0ab4687825f087602a212cc6ff0dda0abc15581f503ee014c30041c5855a0aac1c240f58c5a1a62077c03923d5020649488df0d65013602680810dfe1bb40e280ef1a1e117c07a8c3727ba3604623827304ee36945698d6f0c1235e436a85e10ae61a5a07ac04d010207140778d0f188e020402681c501de343c07a8cf51b4a4bcc6b7803104b23604564881284b3020402681c501de486c68740f58b9a0bac6d280f5234a36042f092f31add03d607a85cd0cc2107412c875285d71bb417682e10da21b4c14092d11b42092434b87510f7a35ba0e2cdab0df61bb417682eb05c20ab43348da50da21b4cac5951130224b446d087c10d2e1d441218d6f0d3e1a8c6bc83d3174e124461a858b038a1ef22c5cce5181d03be02680810dfe1bec37682ed05d60b8415680ef12a230dc6c084510dea1a346d286d10da6562ca8892d11b421f0434b87510486181c3518ba70922162c60746f5986e360401c845105da0bac17086f5055624b449988c7106a0fb405084a92f5a35240b194fd1ab125460778095010236ac026847f0df61bb41758cf5005a254436a86d10f821a5c6d284570d1a24a45738d8108b21074af893151b361eac6ca87b90efe2a4ca344ae7ad922b2620b8d8c92a333d407780811b4225446b798231b56361c57384132bad25466d598311b4a115c3468929119e59746c340ef809a020437682ed05c20ab40778da50da21b4c9688da10d2e1d440e282490f7a562c6b747bdb0462b9c6c6874317a1071661b983130423602077c04d01ea03bc61b95af0ea503be07a86d50d2e115c2e68cf5005a03bc0e28d6f0bc2360422c841d07ea0fe425480511a925d046ca81191b1a356409480c902c650fc05041c5855660940fb8d492eba09c409e40ef8daa1a5c22b8095010236ac026847f0cc2361c238931501de365207ac5cd05da0b846d085db0bb235bc6c094c504920712026c08101ea36ac69d8af11b4a19a43de8cf5009a254405e8d0e92a317346d282591ade25442f08c311b01013669d8af11b4a02046d586690f7a33d405e8d0f05da1bfc37682ef189a603c13b8d7912a21b5434b8573009a18224a8ccf51b4a0bb41778da1270a01346c047bd810236ac5788da50cd234ec3de86d51b42361c56994c52b1a173468784570d1a24a446795372bcd1ef615682af05da0bac040829f04c231346d58af11b4a19a469d809708f203d434b86d70846361c3de8d8112a2365422980ef8efe03ba4a8d4c50b9a369495f958d1a92343c4a3811902c635623decda50f7a36946d586691b0e108c22082af05562b246b7895104e2343c6bc80392b5a4c546ca4ac99b4a113c346892d118e2b248ef47bd8b9a17843de8d6e95e3020417682eb053e5e42575c88112ae592a573cdab0c22361a07ac2e105da03d412182ad2b162b9a569cad31b412b9e07a82e105da090c57381e918992b9e04080f505c20bb41248da1298a2b4e6d58d811b4a17246c340f58102195c36a86d101ea08f469d8cf5017a4bcc68740f585da0b8412094c501ea35bc6d58d0f1b02361c6d280390bc25b24564c4091b1903d66b782ed05c209048dc94c50d2e36046d285e101e91ef602296e88ea735bc2f08d808b171d0c6c641c580a65ba2040c6cb1b4a1b2c2c581c50d9a1ef46d086ed0d9e11f437f8701159235bc0228271010218040f48459083e453c1fb84930122156c09f84d4810353140768d810ea602023dec6cd05c21bb436787510d96162c0e286ff05da0abc15681cf0486180ca6287bd25b61b0c3638da1298a2e9c5e5849101da36046c6975f0e861ddc6074ac9b03231323ded6e71ae6371a3a9c5d90ae51d163178a828b1756340e240f581ea15ce37d86ed05d60b8415682ab068a1e041e987ad18ea31241a38c60894733241fdc4911915071636686ff0dda0bb417082ef19ea60646d082491a761b2c05e8da51a1e541c6a481c50c020136035804c838b09646b785db0389096602596e8838b0aacc118b9317120ad407ac277027903be1eb868f125259c444d8d9b0a52606c6ac40b38b160ee408f87c30df213b2051c3a10212226203ec0b300fa0df418b80ef04fa028c07a885881df0fecadd807d079206ac25181b106fa0dfc0e287450ae60274077873b1df103be03e837d07f60f2418b814701de03d41b88258838b01f41bf837d03620fecadd84a3038a3c0212cc2592d011d163a98d972d011c8672b8dfd02e23872251c3fb036201f41bf95bb0acd0fee0d880b300fa0dfc18b82ab079204fc42c83fb0ace128c03f9369298611842b4843f2629128e2b381f32c321cac04683f109ae0f7424f945887f702cc18b813f10b207ccb0c872b00fa0aac25183fb15921a86032808c8947) (q (ReplayFast.packedGroup 6 0x7dc64c86a50e464ad43d987c90a820cc4ac74cb7877a22ec44882b90ece036c641855f2c4915863d6856109161a7243dc395077d0b6e61e82db078f08a409e42db868a328431b8c3d03b20c3c38482b7112621fc44788b9196e5fd2114c35d165107de61e81d9194218dc18781f7185a080c114887b111e58e41a283c715460c7416d8b29074e0d4462741f7987a173410e8cc3198207da661c3a903b2328431b85cd043a42b4332804d0e7a085c0ec83c715460c740d88aa5237e324c853923109fa3232660c3a9187a07646508637078e2a8c18e81b105b6324c1a2838124b21f5c65143c783b218dc1878073046221ec447937916510b6e09e81d90c6e1c2418783d30f9259344a9894d10fe223cbfa82312b820b6c03680db00e62a8c0d881ab24622ca46498b73191a05942bb83c6996f080c61682d705b60ef41a3835b189e093c5ff4cb186020c6461e4cabac82323e627824f185908b61028633045931d6296856882f358b40bc886b115523ce39b82df11e613a25d4cff3013e3b6a0bdc179013e05ea164c2c9013e2ea20c5c14b031531cea2a80ba98cb0c14b1f4c618a9a3fca62fc0e301be25f24bbc9c3139214144bb49ab932e26740ec89aa8e2f1c5c0ec912c81471cd4051448d891a1d22051c2070145316e386928a98b30424ade4b4f86a20d4c5a74b838bea2e0a62bc5170e9507ce189837d07a501f609c807c83cb0fc45b8891d03ca07cc24f811128b201fcadd4c55a9264c9a629c39504060c24a274c518132113c1ea96e298930164094807a973b011c9a44b97973a2e5a623c43f2b2131062ec84152ee925868d6921f26f6258261bc27f284930d6298869d0ad530c616182712b8d30a640594b7036d309e2dd961c866f0cdc1c44bf188c2011c21095a507ee179c2f984c326ae1e5c2b4409f82c605c404f906484ab137c2078c8a8163549412a92fa813f2fc40b1809f016238ba60fd2b3028d2ff6207951c8163116c0b185b902de2ff421186d50d9a57c498a843f26e65da483684230d9a02c460f4c2588124fca058d06120ce02c42048c2189be167c3dc84da983f013482f94c50986179c09e8d5b0f2d305eaea8c8898131494bca9768980f3104a1b4c038a4a5da25fec0db02c600d45fe8c091806305c82f84b720ce301c22b83ed118641a483088cf286d305e06d8c0918061aa40b7841f262a10fcbb48be90279302622d85b90a5a4ac4b5a847b2d221c9426b922d07ba1be42c7858d033e1f9ca634c078bb241a2601c1630b7205bc6018c07080e107c60484b7183e305c7c092fd2139307e84392fd1ef5305e83695a71186233ca0b80551192238c36793ef1f062fb47c24c099ef241c46af8d6120fe0a7414d942b237e611a603c16302de036c6018407083e4184561905f2a3a208625b882098074c5421f847d2ed22fa483d4bfd82c605bc5f88bfd20d6300c3d4813c980716e422d86cb25625da42b3852f0a6213ac36996750f7e41b4833906f0b3e1ee466d8ccd0e86137c8424bfd82c61b448354bf182c6418a5f6c74321652f963119247043246da04fc163013e418a5e6c6112f9659722cbc27125c5027e05e809e81db4d5cb50409f809a04a45e68163006a05bc06d809b012a2f9420d906100b23dd42cb905d1586539426f809f11aa2364471882900f608948298bed20da1b3c0768bef8e86167c2904bed9ab6189c3548be92ed2111c29295972cda41aa5f4c7a90f421b5a5f2c16320c2058c5f28f7508222f340b1812917d241a25f5c90d2fd12fa60b185b908b654942cb80db0136107436a906b1586417c076845709be2f9e2cf96e097cb1b448344bcd82c605c48324bcb99b633743ec8c72976b4d5c261931b29b52ea681d816b1fe11d9e07182b88ecb3ee43b38765091e122c2244b9d973a2fb43e58bea973b1f4c3e78c24972f30a45f787d9184d2e4e1d383a925b52e0e189831b03f52e061d383a904c12dfe21b801b014d2dee13f8ebc96f31c9426847958f2a1e949844b6791924784465893102e61e142ab84310d112d7e293877f28892d6e0e582912ccd2d6639382ce96af032429484bb27d6230c46491bd10964784a8a4b558cea568c58a4b4d8d3a4b825a5c2f105c609225a4c2070d5e236a0c5c39d2552062c438c87111552d1e293847529492d16296961c95f7149c57d4189819206225a1c4530efe5c9c9784b41997632fa59ec45902ad2cee0ad8670966b12a4b354b338ebe0cba598c20b04812c461058b1104912c9e02992cf1afd2176951885d25752c86b6680cf2db12c6e33f833b19592c66069804f05861314081453588f614d42244b17882a4fca58ac67508c6562c0e385fd00a65332589c59f2fe12c46171829e961f127426a4b0d850e0982583c7852ebd2c0e334840f25412c0622893cc95ff116420e83f895fb00e40b585292a052bee04b978695f3013cb684af7861a532257ac50524d52bce06f85110fb249ac16e92688ea30c7c3a84807863e201cc194af18586013cb784ae7876a4eda569c3b52dad2b26389835f056d254638f968291cb0aec9268136897f1b6436f84be8f7b042c09a47538fd60dfc1e946ff86162254447881b117246cc09646fb8e1214643a5412182425522331c663063104ce08584f902651bd600b815a8ddb10c4215859b0962153a34cc69900ca) (ReplayFast.packedGroup 6 0x18dc655412f81f22ffc0a38c3d01060c5c6508c6919261f740978cd707062ca45d5964f281e320c64c85090a9218dc560412f81f22ffc6508147187a01bc4a688f918d2324c3ee8ca310161c1c86f8377189e2ca42a5965281f332840a38c3d00de255c45f8c6919261f7407c408381062eac6498c691546328428b8147187a01bc4ab88bf12aa206c3ee830d078a0b749294083992631a46508147187a01bc4ab88bf0fba020c0f38bff01f30f1c16a4083828e30f418a8c9318d22a8c650851700de255c45f895510361f741868083068a0b34b1b872d1946202c64185470ace3faa041c3c123660e5409a8c2d00da2cc2037cc6919261f741868a5b192e320c0378aa30a2e1d243a687090c4e32640418bab2c320c540f680f301f20e7c1214083861a1d243848c990e0e328c3a686270dba1b6439682ab0e6218c464e873d1b6e170c6168d4d072a55140f783c502162ffc45b8c8d114a126c8d786a50e0501be634830d19261f7464b8c832c9e01bc5d5808317fe04bcb268c99068a0c343a4874d0db21c1c3188ca3193a0de46db8c4f044230b20a3cca118d2324c3ee830d02ee051c64b8c82828f32846498c690fba05dcac784fd191a051c9448aa282ef31a46498957117e328411487dd05a9051e11487dd2c6204c64ab88bf05a9020e64b964d190632640f78b7080df31a452d81f717fe020c650830d00de324c3ee8131187a2ca40dd81b706c20b5445d894f192e320c5b880f703da078c0f58c990e121d243a384fd0c52051c6468c9d23f6067c2b641318fba0c34386835b05aa22ec4a78c972c621d246418aa3025f13f49448c8c80df04bc634808319420c340fb8bff009a2ca49098361013a04c416a83bd0fb20e4416e83970726328c5b98c4f035a04f46898aa306f230f462d80dd0e863aec782806f03fd04c61b081cf117a220c136412f810632841378c990e1207dc5ff8c6906d630f4097872d0e4e320c65187d906c61a1c16a88b911f21e342a68b28825f0dac61e8315010632840fb8bff18d20b34168834501b62ca404e812f189e0de465187d905aa22ec45c885510d204c40be854d190504be0fb8bff06d630f418a82cd05a22ca404e80db068a020c650826f19321c24634830d07260ef445d88b9129e2154434813102ee320c0a58b73035a2a8c288976f025e189c314806d193a083c123436b84de3264634808319420c340fb8bff06b6467c0ed888f11720ef41cb8b73035a2ca4551809d01ba3b9c9d68ffe84df31a40418ca103ee2ffc1b5886d1176171461e86570e1a0c3444882b901b62bd445e8883165202740718c830e5209bc658c6030b724332137c68104dd051e1908111302a051a2e2c083194231a40fb8bff06d621b445d889115ea22e44348855129e0c3418a96a52c32036c594809d02fa05dc0988c830e1615346518379189e052c5b981ad15465dbc313869b0b8904c6634830d16e22a8c0d98131191f32f464645c597fe0dac43683151176224457a872b0c0617142e38bff06d621b445d889115ea5c2412d4af5839e07b4b1c8c3c90db0b543e487d919461c8c2dc830d05aa0ef43ec83931946313c34d924286d70d8c1b58ca28107020c401963c8d4b1da462743c786c22ca21b5c34506b630f40f6886c83ef31a41e38c9303ee328418687dd0d2e202c66b8c3d191e22ec448894f19ba563c64b84fd19063234392849b2c622a8c1b581cf03d2570406d84d7300e13521b5c3210fba0c3452d97090486091461682090d4a605445d811b129e323427e958e83ef0f1c041cc9318d24a1432f8ca30fb61a5c658836b187a1c4c1af82d51176224456482b9039e036c12281f7010647cc91094d90dd6320c2b398532af213cc64643c798d20f1c180830d187a32dc65043c798d20f1c61e831503ce335c6518cb719421f6457a8c8319822a8c0d68b2916e60d9457b813d116e0ddc4528b33189d33063ec8fe512ae22fc647c6a51982323a57acc690e5a2dc41668aa3068a0ddc62781b3072632f457a8c8c996f200c94143c7878e1c4c3868ca3250a32821e3cc69078e328c1af8cb70f92200c2dd85b505aa328445d8891129e2b2415c8cdd2b1e073c06d824519be320c269804719862a8c045850500c64f7c6464cc3878e328c1af8cb70f92200c65082d5117622444a78cdf19061cc42da82a3064206b49158ccb19862dcc6468201244a30b266fc767165132de34b87d92c7a32821e3c7fd0d460f1c1a2837b1652313c1c98cb699af0e0c88d4cc399ba082c12181e7187a335c6614cdd8c4e197c32b8ca119321c243a34cd7868e332c65092850cbe328c12181cf159133461a2838316522ccc6514ccba91258e431381cf0485330e1278c4e99830e4c1e08345068e0d3461e911b19451a961ca83c483ef07dc0dd436b8cbe0c620fbc09106360f2c1e78b2903ee2ffc8dc809d027a0134689836706d64da461e8ca325ee49c20fbc0910d4a2ca46608c3d027a0d441ae8369189e31a465183a7066207dc40081b49983079cae646a5808645ea198c31b07a507de594834506a20d741b48c4f18d2328c1d381f719420c7c3fd83d283ef0d14594835d18d20d44627836919460e9c0fb8bab0636060a0fbcb2906ba31a40d78c9303ee06ac55141f78a2e1d041a2835d18d20d44627836919461da41b38bff0566)))) (q (q (ReplayFast.packedGroup 6 0x220e4418a589933326454a87d514f932663ed87cf14fd2d8e5b18a8f0fba29f264ac4f714d5323ea51905e8b171c942c54c8395221f3c54747958da21e52634c3b92471317634b8b630fb21f3c7c98a90989f1a5c5248a470f961f5c5258f93148130f605e8e5097e70dd41c0825e8f2b1e541ed90e897571f5c5204b638fb21f6c53d4ac1931e1f644c0498d888a009cb83898d07a5282e010982e931b0e9c130479587be189c505898d16c61a8c34d8ac117e61e5431b863514aa4a3c4eb4ac187be0f6c013801b15122a0c4fb928f13c607e40eb90a28f2b2d8c34d86a3009a282c3138445086e0f7c013801b087a2fcc31b8bab0e761d8c9a8879524ae07f45608bff8d821872560c43707b6006c56089f49757013434b8bff0fa61f445fd8bab07be1cf43108795185b0b949054bff87be2a3494789e697f70f7c522928f13a92fce34d804d0d2e0f7c540873d0c3a1884360879505ca0bc454383d30fa6290a5b1c98d1416189c1ef8b6317e61b2c30e4bf38d2e2a24545863b0fae29545d5c49114f12d8e4c68a0b0c4e1a5c1ed8b63151222fc54589e10e861f2c546927f135a2eac141869f13ea027478d4bab8d2e189c4c68b6314162a2454587d714f22dcc31a849114a92d8e1ef8b630c392dce1ef8a81251e277a5b1c3df251e1b044f189e50f96279a4c6c62707be263431082e50ead2d5e4f287cf13cd2636505862724a2287c1ed801b004a47d4b3a898d0202298c070900c966316142754b298e762bde3b1930895eb291c3148a4295930c0456445cbb0a249fc2e5462b950a18ac52c494f93ee18a44f94745929e1d14529494f8c56253a579ca4d0c562982099c0e10265282e3658a0a9583029c62e8efa9547295c52c87cb14b508a611489fe94170f6c876861121c123e647c89f913ee27bc3eb849113e123a647489e492c70f7c1ed80270036539c38e8606929f18a452b48bf917e2a2a47cc9f70c5e27d2475c9f713ea18c44e748e993aa1f644f148bf95121f6452248bd9476295c3ec8a58910701e44c843ef804e006c010802507dd21ee39381fa86af1cb4169434d892229021a4c35706920d344fc435793da0d5c524486d886e006c05248698e5a135a42ac437087a1fee61584928f1b05943c647e594be1d94532478d889a00f45ab477b80360084b02476587ba145c27e89852af229723a6d41f28ea54723a3c09f1ff91bfe27b8511130d1b7e1ed801b07ba009409f95d88dbb110c1ed83dd09a6135c39297688db32684513835914911a9691d964718c9193e03184ee8c8f121414e829b01725ac40c893471282604a301d47b0a39171621d983a8b0f2fd45f984fd17f515860b795dc898314b41ed84c90986315225fc6eb2fc10f1e33a833904f21dec12f43c5832a4c421e0c0ff2e5e03ea1dfc44d0a4e1674acc4391813e4a4c814437f889a56621b5c44d2a124aea1b0c7fb0ea10d6e714840d206d0cae05e8f9c86430f7c9bb42dd8632488408042db852e19ec130825b06660a1216ac7630e361f943d642cd813e258c78042bd81c23192137c37f0ffe0c4cb83426d838e09c415e42478ed21eca114ca0d0fb2282a110c7e7247107fe11c80450122471c18b81f483ef498c11841eb862249cc0a341e3992a22820e4c6472ba905f624e84d082ef0eac1d480b8828f1c2cbb74133892a04cc47484c0826f1c4c0ea82b7295e5902098c30501ba1c4c1b4924e825f13e4085813681f343349cc4083810601bc6508c6901f2328c0978c3d0fb21c1c594830d02621d1c3a4814715462bcc2828c83191a32f45b98af7116e22945998c4f06ee437c0bb82e70b6a4f7a0bbc177281e32620a3c6270e0e0c5c0bb8c990e5607bc34f81472d4a180c5b8895d06ee1bf464188a5189e07ac6688b7282ef59343148bab193a083c32741318fb204c20a3c1ef062e2dc4b528c8306ee15340e48c4e825f328463480f919461f643838b29010601bc186812f0e8e2d8c4ab80dd117e2a8ca6481ad16e504be650806f01062ca407c8ca3009a31a43ec8707061a189c0a38b7302fa3264097888f117207dc5d581e902ee078c9a98aa300da1bfa0f1c3212e12078a0fbc30d0c6232746db81e390f630b2097c767056e0ae464181cf01b604ba0bec2b3194231a43ec870700de0c3416d86291756327439e820f02fa563c4a6888f02ee0ae20bec7d90e0e0c340bb82b9111e22e40be8aa315e614146478c8282fb044c19082fd07220efa0bbc0dd02ed051e3138ca100de020c59480f919460acc63487d90e0e0c3457b88bb11221d9c15b82b91906073c06d80dd154604bc64c82db0c522eac64e83212a2d04be31387290d3e32c207cc06f14b61ff435180f90eca320a07ccca118d201bc0418b29028e1ff435180f9187a1c341868767112a23ac447894d06f6313c44688a507260cac097832d06f6313c0a58b730dbe038c13b827102fa15040b587ab0dd61c8c64c81e303d7144427b8aa3191a161c8ce41e38e1a535cc2684c082fb12fc2888177835a2a8a0a3c083027904be3ac8769065a313a07cc6a30ffa296c39383830ac1020e0378c69068a05f46518b2906960d746278c3d0ed21c9c3fe925e80df32846348147187a01bc4a9887f010603e45ff812f02ee328c0bec365165105de18b8345281e32641868cd72c6e2ca45d581cf0696) (q (ReplayFast.packedGroup 6 0x32c407e4cb78e4e1da41bc87ac9963282c22183db004a057c51a834b17fe41c40a58cab835a27225ffc445004e2ffa63ec3db07ba2de43ca87b1044e11140138bf30ed22dfc5ffc38304bd2dfe00d802502062dfa5f9ca650f2a1ec411383db004e006c01287ab250e1c9c5418a210206038c5bf837b03fa27dc5c1c1db20052dfe1ed8443086e006c012815f143f02941194a0b888610dc1ed801b004a27bc53d873b0ec6013498487250e4e15940818a65144215244fac0e3205127ce1ef83db2d390ace1ef83db056527c62228027136e09824f7c9ef14fe1f4c53d49ef8fba1f5454849b7876e1b1c154490f892219922f2ca43039e0f7c013801b142607ecb1c92911126291448786290b7e17924d5c7432255253e1ee8b3091770f7450d8a25143e28541ff8b311431203e1ed86970f2a48fa3f4c3df07b607540eb8a23150a1cac3044651888a009c5d1876f04bd07161ed82d70d8e2e8c0e286d68b97008421e80b5016e1b1c7c943238e3e299c19183db07ba1d5cabc91f90ca229cc52c8a8b09ea0ffc8a042d58e3e1342159c71d0ca61802113c1330f2a1a5c4d082d50b9626bc11387db0faa26c44d9871b0ec61eaa113c5cb135e089ca02899c844f26a42e589af05aa04cc4d0879507b6006c1ee802505660c04407897501f622ec4d887b10e360d1426c87ab0fd226943b489b30e324a544cf8227111922ee15985cb135e0b5409989a10f2a1a5c1ef83db07ba1ddc3e78b1f13660e2487592410efe1c7c81480e11349203e2e589af05aa1e5434b83db004e006c8fa87f92d0626c438e90eb0cbe1dfc0fd89ab2171172e16a813313421e5434b844307b6009c00d8021087a009418687d90fba1f4c4d889a913661ec43f494cf23561d8c8759287068a1c9439380bb1336056c4ca8ac7020626741ca843707b6006c052880f015e0ef47548f791f663d9445d85291122467c63e42d58266268434b844307be0f6c1ee8021087a009447c82d5135e1f743e989a913661ceca6791ab0ec6013405d899b02b626543cb9309234e1c9c4cf899d068e172a16ac133134223e43ca869707be0f7439c894f13521f544d9804d0f2e0b524a7c133134223e43fc89750abe2694012801b01fa110c21b83db07ba5e4ca0282e7133a13bc07089a709f2409a47cc697088610dc1ed801b07ba00944d8856b0fb226bc475c951280a1c7c07d84d691673b547bc887b817a38ba403cd4f0f2d1d4e2d992488b9702bc7d442c5804e006c391887a84df11140138bf2838b12444598664826710dc00d80a504de1e540e2831f131a04cc32e83db21d61a5c22183812ed200941b9815f086e0f6c00d843d0926201c0d880fd046648f44d8426f8f2a04cc0e287390cba197c1378027063e1114b83825a84df2dfc02683c90b96273c4f783db00361a6403b8e50838b1e541ed804d0266110c01281c516fe09bc2e582c5035e0bac0ad89b70b662eb22e5c3db088a009c00d8793195a0dc494081f4858b0f241e68b7f0f2a1a5c1ef83db00360f7401289f713e226643e887d713f627e439d94c10ec61d4c3cb92d90f5608cc392810284df07145bf87950d2e0f6c1378a0b05d60ea4c28970706265abc3c989f713e21f4416286c713f50b163e887d713f608844fc426f826630b413786cd1ac909be0e28445004e096a0e2c1330f2a006c2e58c2d038a1ec42dc86cd04de359496b8445004e006c1428261074e4ad45c183d284df1ec421b801b14164b5ca92985104de1954abe41c58b9630b40998445088610dc013801b004a1b340e281af05d6056c0528d6504c20e9c0f982c4838b1b346168697088a009c0108ca3075a1f04b7a876f294207122e5c443004a0df41b9838102be172a36fc6c704c1172e1e481330d2e110c1ed801b07ba009436695a92ed20b1465188eb0f8208cc373982a858b110cbb4869707b6006c01285b303621f1407d8233136226bc3e589b282671a5c22183db00360f7401285cb10da4814162837d06e60e040af97690dbe12442d981b109d603ec2698233134a26c44d7899d134625d44d387110dfe0c1c03a81328dbf110cbb4843707b610f424988eb04661b7c61548eb936226bc3eb89a8858b1e542e586d7079a0f6c902886d0d2e1114013801b00420b143c9825b195a0a4c363837106ea328c98184910362022c12442c58d2e172c43692050f2a0f6c875804d08860f7c1ee8025133223e41ba815f058a3724790907d0f2e05ac8ab42c593ee0f7c475928f058a27ca475c3df07b627d4475894f2ac6408a47cc9f708860f6cbb489f90f961dfc4fd91570c4223e24f9c9cf0c6e27ca59dc58924911fee222802704bd1e4e6ee8efa8c430f7c5ff45cb87b643a43ca87932e0e0c7c43685cb0036008418e808906260f7c6168621086e10f43fd84430036009424885b9035e03ec59d8ad68f270f7c61686210f2a1b5c2e583db088a10dc00d8021087a02dc36483ad07a60c740448cab1f2e02f43c94cab87b639423c9c0a51df5172e1ef928f0b961b5a1c8c9e514b22a143c98a22858b0f7c1ed80270036181430082c503e908ce1c882329947328c6558a7f0f9629f2655c7d10fae2a52651ca8f15221f3453d42eb804210f41754c9d86e2097a361c72509b10b5e1ef86c3234508c60a59070845708c416b822a93d327a40ea81d71439) (ReplayFast.packedGroup 6 0x1c7c26b4231844e058c00d802501f604cc21b83db1322288c06e835d203e0e2492492d92562332a0b1d4050157089c09987950d2e110c1ed802502c602ac0af835106ce0ecc51a82a507260d2c1208b63151e43ac310886d0efe22fc39a82310706036c2e58179029627241dc8f930b1255640d486c71582041c114830b0a7b081c8e1423196c628d41a580250886057c1ed8389046244a489589490b1229c426f90d684830d9c11380ab076628d41a58351004a110c0af869707b6282c12091ab1392052c6af8b290bca1c9c36f43b386ce0d441d986c319860aac3938b2887670d9c34b87d906a2058c0998b630c4222fc1d9862f09c3124445e43b386ce089c0558a370696058c34b813316c621b402683510e760094221815f07b6006c83e8f21225e052c04f8389139606b481683b90b960afc4f893910a790d9e1a88025044e110c055815f02c604cc3ca869707be0f6c5238a270e620a941b38a490db243ac31087070ef21dfc3eb88bf14820ecc4de8c4f077202cc2c486a90d8e28fc3e182290dce081c3008a4315ea16fc46d914522b62484270890686cf04cc523835102c6013459487230e4e290c1b386370c522fea361c3510d2e0f6c00d80250dfe0d9c08187430e4a370c5944351804a089c22180ab02be04cc34b83db100e291c52587cb149221b445983510d8608ca1a8c133100e22cc5098a470d2e292c3e58a49038a006c012855f02060d42459c6970266201c4368a4714961f2c52486ff1165201e34b82270156058c1ed84bd100e1f4c51c834b009a27b44f789ab225d27be1ef83db07ba1e5cab1873d1b922a1c3148a8c93db27b43618cc293db009411384430156057c1ed886d0dfe08ca403c697097a04cc0e28227015628d41a5804d048217945ff86df87b60f745bc8b7e8bcb089c1ef83db00360f740128cb10abe1e5c510810314ca038c6a84241844e1e541ed801b004a1ec4658855f1442040c53280e3203d02ae11381330f2a1a5c1ed801b004a02ac0e28241097a1da465b8fb90206330c5328a2101c60d745f98807203d090634b813301560714113879507b6006c0128a4714961f2c5248769196e3ee45098103147a1c341a880e30f624a1c1a2837b0bca290c5c189ec838b27bc9a540ab82661a5c1ef83dd248249240e280ab16c6291c5d58a488157089c3ca8443086e0f6c00d8025196e1c9408185650f620dec05592d9046507169248437092257c20b1c1330d2e058c0e28a4714921f2c5258241044e04cc0e2869702c6292452387d714821f2c52588690f2a0f6c875877f0ef21e042228027076626f436f8c4e8767289c0a5832f115621ac0bd41c5886e006c052869702c612f40e2824187661dbc36687c0838b07140b18133071231f20e2c2270d2e058c5b184bd10d21e541c182c718fa0b0c15f8c831f26335c0e283b704160a7c9c0824099af12f41c182c715d9320e22280270dbd31f6113869702c62d8c25e886904621b347c9423187b631f43ec8a350462272263ec3db146e08c44e542c787be0f748d382c7248121a6221802502be2cec0ad44bd99061f643e98a948707110c21b83db07ba08cc0f7c8690ad5058e31382270f2a1a5c22183db004a31f41b382ab0e4e32dc0af8b290dfe07bc3e989ef10da08cc0b1855f132629a428880df204d07be1558727165204cc3ca8697086e006c52587d1148222cc0558cd7070627543d882d328ce0c3c2a0855f039e07bc4c08a3d148614440a3870b097922ce099869705561c9c5948a4b0fa22904012822708861e5465b815f07b616e411946ff8f2a32dc11381330d2e1bfc5ff87b08dff0aac3938b29004a110c0af801b0dfe292c51387d11482157c07e8a41086e481c1ed8021087a04fc0d689bd016a052c45946ff85561c9c59480250886057c1ed801b0fa627bc51c855f01fa2ffc11881ad13990d9e0998697003600941b3810301f61c9494486c30abe1bfc4f78af78e761d8c02693088dff0f6c51f8a4109fa1f446e18dc515ee292a361c01b004a040c2d8c72507b60f742684367844e04cc3ca83db07ba330c50983070e1a0d443d8834506ce253444787670d8628f21b3c30707b6535c2698a3d028e13dc4c0927d147d0d4634b8133044e01341ed8cdd14961f44520855f147a038c403901f06ce0d444f68a27049e1da42d880250886056c1ed83dd035a573c27786ff204d16c61ed8021087a3fb41a189bd01763d942d88187205533763b1873b088610dc1ef83db07ba00943cb93090e4a28f42b280e32356407c0ad8351234e289a661c69707b60f743e98cc30e4a135a661ccc3044e10dc1ed801b143e1e543d88cd188860094a754ccb87b610dc00d8a1e9987089c221843707b615946618ccb203e0d741a58a25142216c49244ccb88860f6c0128cc12356056c8d38ccb046228440718a2a84630d2c1184ccb9372038c4e04cc387be0f744038cc10e7601343cb4cc194d2038c512480787be0f6c1ee8d51100d31f611381330d2e0f7c1ed801b07ba00945238a0b18fa157c5328cb11442040c1ae80e31aa2353c6604cb18d2e089c0998a471416157c532879508860f7c1ed83dd004a0aac65b815f146a0d2c6588163131e037c6a88cc18f2e407a0b1c727055610dc1ef83db07ba0c5ca3382d10f2e57d46b08d5102c6345a658c01b004a))) (q (ReplayFast.packedGroup 6 0x7bc055813705aa0d4416c816309220bcc18041638156253c59d8f9302c61b9c3ac968309220bcc354831713ae29345298a4f14521b043888495054a24d452a43178d820c8c1f18a0913be2a044c58a6d14621cd431983168647280c4ec8a63130a2bcc52e8a2b0e6a0c5e03c810b062d0b6605582d923f20c040b186e725490c0652d8a8707c629a216ac6970fb6326450380b314d658f434b8c9913ba0b5418482030c4e192c329865d14f229dc528832307fe254430b8989124a2204b21413781ee07bc34b87db026e326450389c52c7a277419682d585aa29dc179c2f306010cb634b8c9907be0f74313864b0cba29e452887350646254438f89892482042403c8a2f062f0a9462942d58b9a2774013801b24a218840fd8a1b01ea29e209bc0f703de58f407b81ef06a20b54131830106c6124405583170c4e192c1968a0913be0c2409b940514390cb63878687065a0f8c1a5435187b60f7438f88f909a10cb64eb8a01065a29521a5ca0313b2298c196c3090406075c2df88f6862f03dc16a826303de0c0424880ab003600848fa92512cea023c18b8e4506c6296c4eb8a01142a188418481370c5a295218bca61138e294c4c589df143a042428781d511c90c0616c865312c50b5607b81ef01560f6c013801b07ba0084012849111f226644d182f3158e0f8c16a89a485e71a7c15942c7938e0f8c4e04231815e384a0f7c6970fb226ba099c1330d821b1c45f8207045104ce100869707be189445f820704520edcb15856f053e02b40c68871065903de34b87d90776006c01283650266036c1188b63097a21a407b80fb285e03f41638a3507260bcc4e483b90b12532c0f742f387b60f740a581790a82134207bc69704622d8c25e886901b60d943ec81ad13920bcc1cb80f714420c041d9963e85e7036c1b2801b004a040c53282c70a9a28d41c9814b02f108c600d802504622544a0281028463006c0128c7a83df22fc0f787350d2e2d8c25e83bb01b60d943ec83df07ba15042669241146a0a941c9823101ee263c18581790296272462e8cbd0d8e29c4114810b0a7908c606d83650036009451080fb060258fc44688a5166632aa0f7c7350d2e12f45b183bb0fb20f6c1ee84d123fa1cb41798ba3144229c411482a3060258fc1ca8207111a226408689c902c70ee4b374133826608c418b86970fb2058c1a581ef14410d2e1b283012c7e223c45c8697097a0eec1ed83dd09ae1b9c5d1927904510c5e34b87d9088610dc2b58a650a9a404a118c13304620c5c31394050696058c1b286970c96197c32983510efe1df42a68a1714c6276453083012c7e16fc0ec85e311250d4621b801b014a3b12191c0ab14be194c1f18a76862f08c409994050696058c055835106460c5c764958d06b50c5e20584191d8256347104231826650141a58163015608c418b9035208a102c19183518ef630aa191c3650d2e1f6c5288a15149a296c8fa83012c7e253c4c18895149e206c0974317815622bc2a6816b14d212444348a4d1fde102c7fb423182660d2c0b18231115e15340b58a690c961974434894f14c629347f783ff14b908c61a59012826704cca0286970fb20eec0558b63097a21a404f81ef0462299425d80df15820c5c3958a8307c6138218bc317086e519c16895f51e0108c61ed83dd0e5a13620f7c443086e0f6c1ee81ee82670d9434b87d9077602ac221843707be0f6c1ee81330a8215a42b5834b097a288415183010e260374560928914e2135c39b86e70e522e8c5418229072a08c44749291117e081c1918899114622344ae8925159217842ee878b11b61d7c354947f14690c8e0868caa84630e5418081d907662b22099c3650d2e1f6c013801b026608c40b18227064a0d44434894f09225a0c8fa83230e3a58f4bcd864b0a9a059c52e8a61142e29344ec8a6303b20ffc82b43519436038c52f4323844e02ac248968323ea1c1438e963d0c4e192c19184b701c622ec8b2432394c2285c52689d914c60c0473a81d9040a01b489642318fb20f6c51080e309a62992113cc5f142e03744c2416387b6134a099c3db064502ae34b83db0f2a089c055823102c60d441b3834b21d604cc54a877f20520c8e2698cc082671e54055869706ce04cc159822702c61f3c1cc8a23150a0c041ae832313220374b2883b3911e22e41de43238f2a02ac34b823106ce04cc1598a8502c6288c1a8822707b6009c00d832512a25a0c53383232f36038c5ab81d9200504ce11380ab06ce0d441a5816302661e5434b83db1492284c875877f20520374071898112a228f21c1cc99149629243e68a4086cf0d9c055871b06a21ce41138443086e0f7c1ed801b07ba0094bc980a505c24c243cb876902be0e0c04f8f0d02ca3b521c1d01f1fda05a475f436781561c6c1a882270f2a111421b83db003610f43d887ab2626287a1a8c1630156006c01283508463058c055801b004a08c41a8c10312a203ea118c13306a208c45098a490156089c3ca869707be0f6c1ee834b163e0e24920871f147a15344fa435181561e5422184370e361d8c59487ab05c25e4a118c0ab088610dc11889510ad6203c113801b02c60094055823112a2040c21b84430ad60f6c5118a6701c640a42a48a7d10d2332a118c2310156058c00d802501f6203c1a5c443086e0f6c1ee856b0483) (q (ReplayFast.packedGroup 6 0x29c07a8179131e04bc632417994f602ec523807915220eb422184370036009418e81ab07a627240ad89af0ad202942a5812d146a0e740a58ba901b605e2096c445004e04b207ac0bb148e01e454883ad088a009c44688a501ea263c18e81ab07a627244d78b33146a04b63b783731746096a07ac079152203d4084810b139202cc53840f5912a206c51080f5060a04b4097c0dd135d03d6036807300ea278c52b86611855029e0d781b1139226bc4c78369060a0374b1f888d114a2ccc3a98a3480f302ec34b87b700f2328c05387cb148e03d451081af036227244c789af02120c1406e83692c7e225440d812d00ea124452b40f580f202ec34b80a70f96291c3db8ca306261a5c3e581af036227244c789af021203d40978a3481eb1d6c1ee8359031615bc2bd84eb14e1029e34b80790f6e328c24880a714ce02ec52480f50d2e01e43db8ca301562a8c1f18a85036226c43958a670626006c0108025132203f406f92612c3221641b889e5011e25bc4418cf0814f1edc34b8079009a02ec52480f50e5a07546518491154604044c889b1062611142218437003600841e981f306e227e4053808b0eea027403a8cef26110756222844305ea0e9c55e412f874e04561b883d282030f6c1ee891c81eb01e454780bb14921a5c3db8ca307be288c183870d01ea299c08092911516045431386570cc22a1455181ed1296253448f888f16922834c2881b1068a264415c80dd1361045634b80790f6e0f7c0809291151603d45338a8f194602ac00d802109222a8c3178e4501164a2418b8114820301e434b87b7194602ac08084911546006c010812e820303d4533807914461a5c3db8ca3020212444f28a850c4e2a3c1838aa30cca07b416b8953141a21fc608410181ea299c03c80bb14921a5c3db8ca307b6006c1ee80250e52135c0d880fa81eb01e454786970f6e328c05583df0036008407a9291020212443228aa3025f0234722410187be4a444f28a23004e006c54281fb07c618dc0ec8a590c9a42b207ac69700f21edc65180ab151603d40808a8507c6124452c410180f22a3c34b87b7194602ac00d80210922195c5518e450a1a18bc08a808a81eb2a2c511869700f21edc65189e501ea1244551807700f22a3c38687bb129a223c4a9887f060e10dc00d822d039e07544fc869f02020ae41a280a50509040607189b081eb2a2c48780f480f308c493782f300f22a14118831f015629641f1983314cd01e617982310d2e1f340978a77280a06c41798a1d0922294c0f78a6100360084012898b0202143c07092050cbe023c4ef80791c4504be118926f0d2e1f34118831f025e0aec16a983314bd0b561189405036207bc18f8a17130a02ac013801b004258f4bcd89d9011e076403c8e42857707bc526412f8d2e1f34118831f0e6602ac1ee83e314a24814313864b0cbe29544eb8205280a2854151830303b204bc52784ef24fa25240838983137e0aec1d291c4825f1a5c3e680ab07c62944387875b092a0b5409781b113050b562df8733124a1b8c5a482a3054a280450a8a2906e25c1a097c85b025d08c63db80bb01561a5c1c181ef147a04de17980f78922290c1f18a3a817702ac34b83bb01761edc3e78383097a12440f782f314b2299c1f18a84817703dc54a8697026e2d8c1dd8a8f061a02ec54284e1151e02ac34b83dd0c6a0f8c53381ed1296255c48f88ed04623e4c4e59481146e0b545988a7285ab1cc4280810d2b7a1a5c1ef82010c4a22fc10383ff045213a42b7962a84631aa436386c1045222fc10388da83db18d438486fb0e962644280928914e502ee05d8697077604dc07b8a95061622fc5b18a8f061a0b540f688e905b222f41db86c717461f147c9876f0ade16144e58a3714e60e5c152850107fe043447940bb8d2e0eec09b80f7152a0c2c45f8b63151e0c3416a81ed11d20b6445e863b0156008421e822900ee08bc19686a91f26272c05d8230865b22044ab8879123e185430c86db08121d2a191c99124fa29ca118c01b0042023403b82308617191431042d9840a080c45f82d7045107b634b83df0cae4a4445f81ed040e08a436386510d3e1b5a0f6ca8f0d2e22f41ef9291117e18bc32b82d90616299c94481ed062f1404539430b8c5e143408ad27d02290b665478697117a0f7c94888bf0c5e195c39889910a3207b4533814712ae0b6408ac11514e50b662c280b32492272c62c8a3683db195c1ef83db07ba1ca490b92410c0e1a7c51b81cf03da0d244a18a2285ab04dc34b849116c504de179813683df0f6c00d83dd004a23aa09bc0f7152a07bc5458a8501560f7c1ee82d50cbe19744f28a5907c6299c38f9241026e28da16ac0f7152a07bc545925105aa29648fc80f594462a14013801b13ca07ec07a42d5a4a22a1405580270036101c1f18a670e3e4a940fd839083df192c31041638cba59d209bc95113220c2c03c8137280a288a09bc62d040a0d1c38b40f78d2e1f6c07b89a9026e03dc0f780ab06a20bcc24882d70602253c1db86c717463e4c3e286e70eb21dbc2b79683254a058c163839705b22764531898514ba28ac18482050216140c16a42d987c6277c540898b14da28c41848205021613e416ac3ff054a23ca0b1c9d7149a294c4c18a4f1452295418482050e22042c39b8495054a0e4cabd413781ee) (ReplayFast.packedGroup 6 0x79c12f436187ba564a0f3c44507b6009c0128263050a09840f3820b055254ec12492bd032e2c2c5538d1c86a301e405186d3037620141b483cf07961fcc18d86cf0f920f7c948836506c20e0c99b8391072629bc53a898714d629c4502875b0a2e0d9c4b4835087270f74275438381461b3c0dd831b07960f3c1b086d300f20f7c02683db004e0f7437786e70c022d941c14391888610f40ca8592870701e405186d3037620141b483cf0fe610dc21e87c907be4a4422180270036008401283830ade16342c98199253602942b480fd0ce226a44d689af134a2b1c2a386290b490e0e05181bb07960f3c367831b06c20d943f988050da601e41ef929107ba0e0c2758a6f14ea29ac5388a0514da270c35786290af246521c1c445004e096c21e8021016e110c21b801b004a59240528569134e5c4c8b4867086c311140138021087a0aa412780b5239652841b0436580f2028c36981bb100a0da41e783cb0fe60c6c36784450886009c010843d09ba16341b282a9049e02d48e58361832e0d849e3436987be0f6c38287070e1e18045414365887a110c05181bb0fe613742c683cf100a1b4c1ef929106ca435c1b48443086e158c55391790f0a460a1b4c443086e0f6c1ee83690e5a0dce2b484d086d3028c369801b2602111401383692e250d961b289930aea26221b2c37301461f241b28367129625549538915070629e453f8a070eb60d421c1c0a30f9215d42d5854b13650dce548857514f50da6012953b0db90d9e188874886cb141427f8a7a86c715d42a3917886c3008421e92450352082c05b435b875e562a1acc74516e6295431a8a8886a31abca7040798cc20d4421b86d50d9a028c03c8a95075a57c43e243518daa02ea1a6c3db21c2178487c40bb8176028c524434b814601e454a434993a60d7c4ea4347839e1fa20f6c03b03d90cc622386c482f305cc0bc432f8fe2172a196c5090ec90c5e2298b5e86170c4462b43078e321d9a182c3dd0a690bae2d78b4485bf114c97842d9883e39ca058cc87016104de01a813685af00e48eb42d584fe2d5215ec4692a01051e1888146857709d458a42b98e161eea151c45b2d210a3e38d8360851b107c5ce4231875a5c42051c777014508a6229854484071134bb8420182825c8a0f7c0352a0907b6132887483b700fc8ea41d5889a540a0c5c119263d05ee01a974082f3114ca89414b8876520a09bc26b2ec104ce1eb96f6825f01cc03b8982825b27a44ef89d303b6273a080c1ef147a04dc05540a3820202ec05181ef147a110c21b801b004a26842b5854d280a284c08181308203028c03c8443086e006c012831f020207bc0d8856b01fa04b40999799025d04ce21b81ef088615ac03c940514d226cc512854d0263038c809412f87920d1401281ef036206bc18f87390042253c09182fd040204cc0989405025d04c60f79405026104ce222802706e654b4a404131937625fc5088a2b133e28b408484f9026104be012801b01fa110c0ad812f137225f44ce8a170296037c630412f854a009400d80fd0266089c809854d130a270452e8305021231941ce812e82670a944d2899512ea269c1ce830502120af4097c737238904b6012801b036203f421b80a5088606bc0ad86710fde26ca080c0a3086e10f493784928167110c21b8568814f248ca6f40a38d2e029c3eb80790176028c5258a4101661dbc924948116762e8c2b785850d521b044de8229147e22fc1d0810d040e02bc0c6886f11120a3a059c697014e1f5c05d80a3148201e45258731144e0a940808c4f016606b436386c1147e260411488bf02161414188839b040e0b7c40d8135025a01d445e410181460404053412d8d2e1f5c1a64101804a110c0b080bb137a289c3af83db13421b64197814b115222ac448886b02f615042a68a3d025a26040808a1309a60c1c06d963e825b0e7415280790176292c34b81090266213a051c697014e1f5c051812d13521cc403c81af036226544d9899f12ea0e740c581d5054a0c4408486a90d82266c4d680af040e0a32096c079088600944d481af02b626cc09691a681471a5c05387d700f2028c1d3811502f2328c50d8369025e04b499641798e6206bc0d88179049e06c408a8731035e05e40ea89fb013a07b208ac3a7062604520f6c993086e006c052802501f6289406e8eba82f30094221815b088a009c12d83a706e607cc1e98331234e0bfc4f38a25139a264c50782030546042405783a1110d028e21b801b014a1a5c05387d700f205e45178a39035e06c417583ad137625fc18881d513fa02bc0c586c1146607b44f581f314220a8c1b480dd0146223463241ed813a3a920eac6c7031716ccb7a4179804a110c0af84370036029434b80a70fae111401383dd087a0d643fd8261075207cc0bc8ca314361b1c09796f5036a55e4aa0417986b2029c03c83db00360f7401281af036203ec0bc81d502962ccc0c588a9115625f4448886b17460c1cb1f817b0dce089c2a084d883ab06c40d784370d8e5bd4958858512ee0b220c5c3590ebe04240c5856f0d8e5bd20bcc359144a27344c980dd073a1a92097c307035602cc4c48a6b0216141462d40f5829602bc750809f1ebd029e03c80bb088a009c5238a91075a029c18981f3193a0f4a053ca21014e0da44d740a78176291c03c8a911442)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x6c936810783ea041c7ff411f80f21ffc05584bb00f21ffc25480df112e028c10e80270036051c936811e828f0874013801b0702047e0fa81072151043605e8f9a821302f47b040df895201e406f80a300f202ec0d8810d020e0422086c8010b7249b2084c21d004e006c0fa84a9004a040c21b80a500420224084899d24ce25d2084c21d004e006c0fa82271c363ae4039809d12f5041e10e8027003607d41ef83db025a1c8c070c69b0c11037e938801b004a06c407e40a78a22264c27b927d14e9028e05180a706361f244c680bb84de01e2053c07907be0f7405d89e70e761d8c11880a713ba013436080df0e06278448f87230e361c9c4a589df13c6274c314850929ad037e35487630e760f7c1ee804d299e1b0438189d113c21c8c38d820713be537c4f140a780f202ec4f383ad01461f24a60856f04621aa43b1873b07be0f748d587f5136a276c086804d0166533c360870313c627444f087231182081c4ef80a711e102ee03c80a3017627743e480df0156006c0108491011a39144eb40df814601e405d89dd0922189c05187c90166278c4eb89970a1a06c40d78979136a01d406f810903d502ce05582f3092202cc4ef40bb8f9202ac3e889e305e60a3c4ef865d01670f8c4eb40a380f21ffc34b40798166028c03c801b0042047c044808d00da110c21b81070176200c40280e10cba582c18c91f30ac61c1436781e7028e151cb8e414793ba29dc50d8a41040a18b40ec814683cf01e400d8021023e022404680bb0cba47cc38283192c1603840518805020e1b4c059806d07b6276451e8a61142e081431681e7028f0d7c5d740bb83ee02ec03c801b0042047c04680a30da6022493e83df07b629c40a384910caa29ec90b84f314c9051e05d80790036008408f808924fa29c44f181f7020e02cc051806d07b6009c1ee8a830c5a051c0e781fb123a299411584f310f229ec48f92a710121fc4adc8a471522137cb144147820e01e405d89e30c5a02cc102801b0042047c044927d14e207dc05186d300da0f6c1ee824103b20d340eb8a2109be27dc48e814714ca291c279830914f608bc3f8887915224a9cb1442418daa42b20fbc0a30daa07da106d0e3220a178485341f7820e028c36790f1220618448834107817601e400d8021023e0234051830b0da60f6c0138a8901c21974540831903ce07ec55f40bb80f2006c010811f011a028c18586d3011249f405987c900da0f6c38380bb020e0c3c164824121c6441410686270caa07dc2f08a80841b1b4c367820c86170f7c32682cb8d9e1872164c30f040a18c4575822e848329e427e8a6e841b0f7c30e83db004e006c87890e3220a440c88386310c6e172454082632bc227cc0fa4107817601e400d8021023e022493e80b3014602344ed89dd09fa08340839102841b1b54051410787be0f6c367861d13c227744ed84fd0e821b4c3e48443086e10f4314810713be1fcc90b858d13ce27642b18362817701e400d8021023e124404640b380f2006c010811f011a124403c801b0042047c04483db07ba29f409f927d14e602cc27e84f3151e090453340b3823e01e400d8021011204fc22184370ad20f6c269985314cd028e03c801b0042047c044808d08860f6c01280a3017606c4937886d14fa2a3c09f81ab0166134c0ad89b1065a0b22083c9d513ca189c1ed89e306d20c34314874913be2534af089f3111e073c4e98107056d051e189843706fa0a1490382ca823f01e41ef811f0da61b2c36880a301760d2c30e89e5075a2a2c3e086e70ea22a3c3188e5b00ee30ac52c411f823e051a0f9c2251ca6184472f41e7831a0834875418d8bba178488e4147828e073c03c83db0156028c05d834b13ca0d1c1d689f903e6288c0ec8a852bc204d452c414780f2047c051834b13ca051c3138621151618b43188a8505e62a3a0a3c079023e028c4f280bb015604d452c8491185649bc53e864d0caa2a3c5458a85040a1c24ac184fd0a2e0c8a09ac0771ca6102472a411f8b7a1b5442a410b8072509a083c34913c9038638e801b00420234044865923e501e61b381e700f20f74615806d0922038453984eb09de047c1b0856f020e06944e589b7141a0e84057818d10de20fc06040e183ce0d9c1ed8079092229f46158087132201b41ef92911516110c1ee810b09fe03845478311026a2144429885b11da255c0a3838314fa110c21b83db07ba0c2c3828372870718a454287292ed213420a3ca8f062229f427f810b0e6a110c21b856314ce1c2c24a8c971182051c27387c9194615bc2ce860f01760eb43e18dd90eb2241a070cc2b010e26441ed801b004a2aa4331922905ba299c5118a8511ca0384ab2436783ce01e452c838306ce29cc281850109ea2644547960b14cd0d9e00d83dd00420d9a1c1c1e714b20f7c9488a8b00f2006c1ee802107060ffc5398367a4fa13bc0458366870729648b3862b0c5e48a454741e7814616f40f3436785ce0bdc12443658fca0d94288850b14f50d964c4832d131d0d8622183dd087a13ac1a8c4ef023e164a0f3c437087a124c03c83db03ce021c21241e7887a06ec05181e70d9e0f2c01080b505520d4457641e78376028c1a8844508860f2c40284370d9e1b4c03c804d004e006c01080a50ad2079ca5082a904c1079e18d80a3079e0f2c222802706c2) (ReplayFast.packedGroup 6 0x1b413887ed04f2447422b8da3009a098c9f7829b0172007400a801f02fe066c0c8819d004e41a403e919b2d36405a03bc27104f201c488e827700da1fb4131911f21ee02ac03b80bd014e3e8422c847f092602ce2de86d68157447488f83d708e2101c053910308b219a422b8095017a3e8436b8491079e02ac03e94e522a62344886889f0a4a309a055c19d036d029e016978f21d1029602c841300f3149ca4d4071814a0894138826304ee01b43f68279215e36c405390a308ae02540388077017a3e1c85280ab2162526c294852720a6068c03c40ab8cf6453c14c86cf0c8d029e22b802d0bb210648f580bd021642c47c3816b08fa0a649f29052814b09c413b8279044a42bc03687ed08ae02540398077017a3e1c40892c120a601f429590a7214a59b426f94e52162235436788e317de1a5a051c45b054611ec260407da22a01e611290aa804f09841bb825a804b099c09e4021889e5bca00dc3df07ba01e405280bb0156013406f80250e72124438d87f9250a0bcc8e687031652047c17382ff0eb21da418080b3014613bc399812f0036293c52984f901ed006e05d80a5004a01e49428491023e02cc00d80210ff2022c09a80aa804b02942dc80df026202ec055807907b600840128a5714ca040c39180e101c6408c8e0813513c5009606f813100fa02ec05586970fa600941808a69014e0402012c0bb00f200940e286cd24ed0096096821d028e037c09880bb015601e43b19287009a2ca439380a5065e533c8d585990eee110c21b8027003600840128359038a492493b87c30d9605840c18b4b0f6257d40fe92f704c603d41638e791a162db4a5d908a81eb00942218161137e280451480f507dd07162d980a483070bc41718242825b051c05d80790ec64a1c0268b2902620b143328ba7025a42b20a3c07907be1b0494b8220825b02ec03c8763250e01345948727299e1114013812d24da0dec130411f8036008404680df017602ac4ec81351499040602680790e462ca405d82f30201040e52b83e31505040652d80790e46038c3228657009a2ca454889e7151a1c2c102878881ef0f8c38a8a29149e0a9424a87bd10a2215c40f887f0ba2175411540a393060f8c4c5407d814a01f403c80a30e4a28f405d80ab0e4603da051c0a50922047c03e80bb014a02ac03c8a3b0146275432b8102814701f408f8a3b028e291405d80a50202291c03c821d061e01dc33280e1039e08b444089570572028a0a3c07d0176029405580790c8a040e0818a42823f047c098c4910149047e03e80e3148602ec05580a500f228ec081c3e30147028c51e40e380f20f7c6e640df81be029205dc0790ffa029603e8079014a038c34b87f7148e01f405280e30d2e01e405d878f0f32290422183df07ba10f402687e70e061cfc9698a3f023e07da071c07d014a02ec03c83df07ba1f240a3804d0f2e040c0e28a470ec62ca4a67925d0e4a1c9c4ff8a43147a038c509813113aa18dc0ec8e708263029403e87c900f2013408181c516521c941ef80bb028e0f743cb876324ba290c3938a13148e038ca6789ff148215049488a4515ea081ca6b894b12aa247c48a94df0d5249dc2b785a2820701e438d807d014a040c52387c90176110c21b856512a206ea052c0bb00fa01e42228443086e0f7c00d83dd087a04c43e4814703060d140269351014a15943928b290e0607143b49405250a0accabe834e830704c403e8147017601e41ef83dd009a1e5c09e4131817601e41ef83dd0d2e1e843cc878f026201345948703027a110c21e92d30e721cfc2a0818303d60d7450c8a2103ce07de27e8dde83d726bc4ce89b3134e0c34386857509fa12320f3ca250aea28620c1ca1b06ba26a2098c07901761e3c3cc87a100fa0f7c1ee82ab0e060ba45ac81bb088610dc93d40bb886e006c05280ba820f1b5421240e187be0f6c07041038e82060a071c3650fca49f42848c94817701f40dd807d00f2006c01280bb068a041c392879b0e361c9c34b810303ce04c44d08a3d148e284c2a4850901c504c600d802502061f7453289af1442152409841e780fa071403c8a411352297c53d8a1b061a0c1c44794cf117249e4503410780f2041c34b92ab030701f403c8af70389051e39c873b0389041e05d8079086e0f7c1ed83dd087a1e7c026879105f2124c36a860119a2041c0439214820f1ce439e8d5b1b2e344c6d1816b0c3d02ee083802500f2110ca03815f24fa02ec39392570da6091a05dc0790b6200941ed801b020602ec00d80790b620094081807d0306079c0a38a3d147e13cc2a480e381c640ea0f3ca19142e13cc2a4903b227605bc79b41839482286c0a3c35d0279041e03c8437087a041c2498c2b0daa1b443d8411f947e15d4525410780f20f6c09f927d0b6219c405dc9a7134a26a4279985280fb11140138b81017610dc00d80a500fa01e42218025028e20041e981af0626047c0ad8107134a16e4338414780fa01e40a38a5f03ce29a40c183d1063e1a5c3e88a6483cf051c44b80790fd608c436587b0828f1b7403c8183023f006c012935c820f1c941ed801b07ba00940d8855f01f6136206fc07901470f6c1ee858a80fb01e405192710952006c012807d01f9028e08f80790ffe006c25480250206037c44b80a3043a009c0a38381020d051e10e8079004e)) (q (ReplayFast.packedGroup 6 0x233c33d840f2a3a3964c1b80f11b6102ee36786968157006c717914f0a4a19ec22c809f02d638746d894bf257e1b3c72a8e59080e1a5c047c1870b3e4f12007c27704e21fb413c8e5d08ae390467b8cf304c60c9c1bd83391c5e2f8c70e800f02d636c426585b90acd003e23983d708ae176c01b821f044602540508833105624c443b91bd1136054c0a8866d0cd6003c06680cb030a077c40a868b0e26241a013ce5f1c260a648a7852508fa19ec13b82710fda09e472e845719f2013413193ef053602e400e8015003e019c0bf9529004e0b6c71782fd128a38740a080fa8103176c10f82630d52038433489291ca607cc46f847101021ac41d1808f0512222c42080c0811f115c02d8b031ca901de053804d04ee09e4138826300ee3c1c7738d131dfa176c0558ea5011e0ce405d94c5051a1164394939909521bf4987812d050e3c0c06a8f0918ce040e2078efe81ab3c1c8a785331e021b3c34b85132e4e0c5a05dc01b1dfa3c1c77385db1df6113c2e484991e12232c33d847d12621a2c3678513023e3c02055d2fb2cc20a6477d85c91e11023e13b80771dfa09c477382791e0e029c10e8263011e3bfc75d840f01563beca62828d083e45343949399012254cc8f985c3191218c464540ab80363b44064803b00b602641eb844f0b92126425b8f091186232433d88cf101a212c2e981d11e0603ac05582cc80ef006c053821d04f209c41318345017601dc22b810301aa04bcad981471ffe3d847f4900f201a176c02d8b0108165a14085901b118640440b5867b119e505c80980ab1585051e22b809f014220bc463814720c25a1482f414788ae027c050882f118e212441591bd106624c404a821d0192051c0ac84070c7202448e3868b0d1a049438884310cce03944a2929f06060c9c1ce923b04c222a463f88912be20adc5d6840b2cfa43c20acc1832d0a05647cb4183a14a477c8704159919e02541eb968500b655bc85190e309f24dba0a3c21d01d6039c0928091080e0f9c8708f9721460f5c02d813183a22032097c45704c65314146841f2732170c098812f201e4184a1d914d21e904bea6285cd083e115c02d812f013e3fa40b5901320224c54581847d203504bea6285c3051a107c09741319ec2027c097c0912c162b5a06ac27104f2087405d80d5025d020604080e0825b006c23d853918a9035619c845704f209c4131812d028e04c422385390bb603540ac817f030603e6a6280f90519060e30281a281ab176c0268017003a008c06a8261050e30fc04484071226107c0a284d3038a060c7ce8d9718ce555c88841c5850e01347b08d4b18ce555c80d4183a2d6060c87141318672057c131827108ae0ce409681470bb609e40ae817f078a30fc09889130347134c0d190e31aa643fa0d1c1a31f3a439488582af2d09068e0c19015274240320c1c171096a2cb20a3d0a91ffe4ce40b883c51062429cbec90aa826b006c22d847b0b5a112499192d3029504c620f8c3e825f0ce4131900f078a43c487a965f21e604b622d85332c0216e4bb48c3f01ae15943d3841f09ad047e22d934c820708740474101881e2dd207ad1e101e31b3c071d2ff0d2d023e02191f1027e007404880fb06fa12440dd4077803609c413c821d014e02ec0268263215e369c7d190f908e6016c047847d00ee18148758451031a102c08584991186233c202860d256e4414a8e91170b665464835809f02d640648879365098a133422d80ec80ef09e41388da7009a09dc03b408f803609e487c8271043a029c05d8fa300b642bc01b826322462c0487594c5008e0a3420f95d527321bf40e680f5261e0ccc19c80e3011e0c84078811101b1038e89186111b4e013400e936927e2406404f80e3164503de032821a81eb107c02391231f4603d414f8215011903d687c841f01ea20ac1da83b701ee115488795f9220a480c88b40f78142024461f813f23a6027c80c40f5919e579c071c40f220902ee13192fb04a20a6407180bb0b9a06342ed94c521d5038e85790a52162598406fc5c9214502ee01b80bb106620bc49888c701be038487c966121d6114424c40e188ae513206fd12321f65a14b3090ec8177006c9c0817f08fe4beca7e96611b0a31fc224852501be115c05d80a1013e406a06fd0f9220a41ac8759019081e5a2205dc09508ae51340508929013e454480740a780e2087472d80a7223e43dc13c911d0cd209dc782845704c602ec2038091187e0f5c6d1804d028a04fc8819017081243a4023914d011a44549b481ef23a641a205dc2771e0a09e4138826308e20f5c88e8669012a115c8568037017643a42f091df127e230c114877722a2300c88640bba206368c0268047083e45340468c3f012244540318065028a04fc26f82fd202e2c748e9809e814f09dc13890ad1b4601c472d8279223a013410e92fd1f42029c46190f70176477c8748077a98a107c03b40bba206368c02684070812471c61f809121d20b6c8df94c52abe453a053d0f70036233c33d82771e0a09e488e845700e2396c13890ad043a098c23e9103014e44542d9914d2a3243a483485e10812042c0b5910d0157116ca5f40a7a206016c6d1804d0ba6505c8748407298a01de8a791c7187e0244aaf82db237d01c613b827100da1fb40388077017a3e8203bc07708fa01c414c867b04ee) (q (ReplayFast.packedGroup 6 0xe42a446338a52149c8414631abaa187486683fc8c5f511ca2f462ba79e50da288c51128bd18a67a18edf1b263b22310d3cf2bcd187e46c88392a85186600081c286ff12c41bf434b882a0d2a21ac435087e309a30bc0352eb518569e78c2487670bec1d9460f89521ddc304d6ef291d07de237948d29c901ae17782ed00d607da157c2af1849181e22684b10ba610249e845e582f224049f545e3881231da2efc4b1291e24042d545d5adca23ea2e8c05b012e11bc20485d3004e5064376436d8dca0db22e5c2e5053d16fea368de286ef0ddc0c4433583260cd40ae45b1a97a50da2d7c13311a250da080d24b02021a822d5c52708a6166c3c2854e8b4b0624a31950a81e305bc07845a385b61a622c5c025160d03b626684c501d91626a31855684cb1154132456b8e4e15aa2b1c5890ac63b322c4c09f1e8e059c7714585a1fa1efc3b681c48af724342c1414782e24ce48f1814684bb4f8cb15825c84cb00dc13294128af31ee485a457386ea30b22b5c76906f21eba2b1d04902d63fea288d23705530d6c15445038a06144404f9034828f11340a34369acaa0da21a5c4530695047e229811e826b14b409a455f88e22f32101c0990405129615684a489cf11442734361847a0d82183c455060d0d1e22983468a8b10442a242478cfe091a2a8c375153110be026842e89831184260454d807e55322a5c45316cd15262278c4084070f541014545805e312229ec0970ae514d622a8afc83bb10640ee451988aa4072117c22f03511446281816b013e3fba285c50b02ea05b476b4183889a060a286c2e905f20922285cf0f20e605ac89a41ff808a02340ff93688a0b05a40b78fee8a073cac76081671dad12963b984a50e0513e676c81651d8513d623b882289cb13943a38ee483c306d40f081ba89d32f646a38bc487730ee405344e780723662270cdbd159a3a9c5a944d9979631c466c87cf18dd0d4e5ea8b9b06a62e52268c1c704ea07f225ecd151cde41e40b5913c89670c9c42e44ab88d65bfa250c697221a1d0c87f449582e61082246c035200911262268448890f010c1c844658086549ca2e4449a57624040a3436b89760daa222c41507c5110e0b88158887b3e1c21dc265027910de02782c3027254e20acc59d0a4e10820a1c13f008a14cc06895cf0ec2050c0ac4421897600f40ea44058b3e1a5a1ffc1752bba478c9ce43ef82ea05ac7bb41ed896612ac45a40f1856a15840f680f1105d0f8e2ee810b88a2042a123c279048d0f7e9c882238446090a1edc74307b50f76207874c87b7137c64543d388aa14a40b5952e878b09946cf413b808a04fcb4c95db032604ea1d9c0432f450ea6a7d83a7a79e53921d0c39f09e22c221cfc46705a61cb43d1856a873b0484278439b832259620dec1bd064e2c321ccc5df2a390e5e23784df0b3651ca0f3d697072d036617b82e500ca03640f34397928214fc37586068727034c068853e872303440144383896207521bec225215d0ddea1e93ba86e7137c5db42e185c20bb4124979686d3387c0ba8e2486cf09ac09e436582d638ba1b1c22b18e50d8621085f710e50d7e161953a86bb2dec161813f2df50d6609f96bc869b046c5534123899a5182088c2c3009e071c33d8271195a09b4ae495c50666555c1169369164204440908122869712c42ec83e4869314a476843478a525c52163c673058d0cf625084ea867719d413c95b6865f14cc103432d82d614e471743238192059407543218a62071218fc533184d0c3e7cd84b11f390c36a98817f0b210c2ebab813c86130644a3e430782ea5eaa181c065053d0c0633d81ea85e7443c14090a885930f3c34b42c78a6e0712162c67b2b450ae6965964f26490ade76892df1d750ace33a82792f41058608d8160854b131c19e9370851f12a418b426f8cea09e419c93c31575098604c9498848f0cec12f401b803630d20f2c01b03c903b600d80ec8483006c5a6422f80364ed2116c01b15cd08ae00d97b08243006c090422780366052111c01b073d044600d81108443006c232421f8036121a10cc01b15f1084600d8d56840f006c98341fb8036522a0fbc01b258907ce00d869c83d7006ca5f41e7803608420efc01b2925076600d91da839f006c35e41c580361122014c01b0051068e29785312b865ada0c1d50907c90566b6c939082a314ac600414789761542097d1ff025b09dc0ab411f82ea4722080c20f0c92492a078c8492d8d03569cd9382819b2da4c2940cb99921f4c66640c18a6659ea055c01b0426086401440a780364d1caa987c2810300d404f80a080ef05fc4ac40718cf660da013c3d70a4e4dd2007c07104ee09e41388263014e01dc3f68e5d001e39440138e5f2f1203ba013c07700e2003c728827104f218140538e55003609c472082791cba10548ef88c923c209dc3f6826308ae176c085867b004e116ca5f85b90d9e396434b975f0b3e1d0c3bb8cd32cea159a013c2791cba09dc13887ed1b621c840b584b11c5e0ce44b28e590d9e0c5c34b400f803601c413c80771cba029c1388e4104ee1fb401b826308b2020472f867b229e14947298027001e02ac8e885331cb236c406087212cb239540bf81008183115c050882b119e2ff472a40ab9caa09dc13887ed1c8200dc13c8e5d08ae098c72f8e2f0156028441891e11056) (ReplayFast.packedGroup 6 0x341c6fb89610ef1049e904812705123bec2dc92091a262582144c6112a56235c40b920905123c8c77483c71c010a26308952b11ae205c90491ad0b9a1fb431f4103818648243ba810283cb011491b81c704ea0d6c154829f260607fc0fc82e5283a4e440f298268187030c310842b21e610ac73c83e10d023c047ce9013221a033417995e7007a0a22215c3e108ce3bf41f0842b08cf119c9a193af0b72109462397e2885711c46858eff1e0a3a9475d86112bce234446b88c5127a2c5c21587331e061e2e36986b10efb1ee434b47338a5a11ec0ec46b5abce50dc758462181861884780950f21c91886310878b1df9188606186210efa0a04049934321c6403485187331ca1188678280c30d52184477f8ea51d763bec20795e711b220a43108dfd0a8a10cc3f64621a29a54cc063c28d083e5314b318c16818718848798621221a031c31086b51cf2030c887428991a217743c740c38b925ff413180c3242646e441d8e47110a0a2235ace7907c23abc7a18ec51e8a3cdc7958ddb0f29188606386b50f2243dc878900f21f24ebc20a86208f231e4488e9103202e4b5c9d78409007a012c131978e8f2b00f4ba695e68f23102c9a192d7275e00ac025826323d639740a690ae8f1f23141f546b5818e0f5468586b51e523cc47608f2f1d5619a422785d9096e025c23c93f303c6232c29289310d121ddcbb446b5818e342c77f8f071e0a3a9475d844f021d0a2632386b308e2184433486b10746113c9e6805b00be0a22323c5d9089e24e2310c03d1e7d043e31093f2818f031c780921b21c9031e323810f018e1df435a878b812643823bec09321d11ad604992d7009643ac72897f72145031e77d80c71df9122666d8c910912161228fc2250bb601ec4138642818f031c78242b98cd25fa405786b4818f116c3548611024e3bfc6fe8f071d4a34446868ebb1e0654ccb2e80592fee19a4324812911aa2364773855f015e238c4148053038e1ee40638545073a551410e851f0efa5754029957705722ab23becaaf16fa06ac63641278826103c702410f8c8e4d0c081cefb1dfa043c0818f04821f3c1435494c52baa0a34b31841f0c2254cc64440c7824e031c08746478c8e1df4780921b0f131094b67477da29a4392323c7750d52191c3e486d68ef716b422d847b0a5a57e42c6819925365a4225fc4bf28b51de6bfb8ea28c8f567421280931dfa1a5cace84250a5a16b423d92d308b6013477f8dfd1e0e3c147528ebb2cba19a432497f705d6191c46880af1dce04f4768892b10be13040648165296a10a40a74775ab3a107c9a18efa8ee700fc9f683e71e7612c47a1477188d2372a382c13d0e0a1a5a3a8c52b0ea11c7613384bb02e61c723b7cf4b1e720d2c7a0448da3be0f942468eec8a3b12c428e448d89623baa0f6c1ed12d903c686191392072123407847278c8e60e40ca87272902046c2c842d3a8420b4c2649570891b00dc246476da14a176c87b4769862e44623b3d76d29d91d9633d95d28d4f071c13a867508ce0acc35387a326d9172e2e5941c8deb14cc37a92d68ec704a42834761832259649fd833f087e6112100c0b5002a08023afd58b246e07641d794008eb309d4ac5923728be13445ad83af07851d4e25885348ea3025c334940d2a451d2e0b48e2e8e9338646fd81651bf11d1e133975e8c1300942f0860883670eec0d94219809e48dc26882c104311d1684f85dd20b5185e33a81c4874f0e9c8ef450f84d6185a075c0c9030e053c433952281cb032401d82b502ca24ec430884901d6143c0724741806200bc801471f844a1c7a39ec52d040d1cde392922c8e6b0264a4d473382524cba398c1290c6f5394301c4df0c05147e2e6863717b612a428f472b8c9a4ada393c1952d451c7e0648165056a4bb22b6d4f7027914ee2a082cd2c8913b634b877f0a2605ac83544478ada13b429d815a88735fac09e443380a648dc2fe8275038e2c440fc430d87ae14a404a86690866218c099893711a21844a4d94290d62002c26e87b706190bd63b882f4878f08949cf43b58c225aa219dd5a3088e53b217ac77303890736c0882790cea0cec19c825f0046072c0e6829f1aca0bd417183b5078e5aec21c87a52f9a1a9a38ec785089a1784a47871d119610c4b5f471d889a5424a47471b88124e1a2ddc3cf0f42309c2dd880b0e764d5a06cc2f901b11c6623082ea8e2f118418f4713856a137c5ef47118996159a387c0c90e1b5474a3a893a8e1700d40784709808a5b6404447058f021e0c88746ff8452523a37dc16909cd1bb615a816f01c91b7e2948edc82fb50bc0be80fc8dbb1ff4af7454d8bc2153228ac5152bc91b6e806816b191d1b6633a8279288d1b16b198f3c8d871d0c80b46c1a3ea501490091ed2ae91af658d86bd0dca1eaa35ec1c704e2313458d87ab0dd61ba459345e78cd205ea19bd7bb0d3106c6023846107ee130c4ad85e717e24dc434c879703620cda352c44f2b2a4aea34ec1710efe4ce40bd883108625dea0c5c2710a665cb419c97b32b46062c33e81af029519ce1998cac86d717641b5466586b65822331c36701dd197e1e683c905f9145628a80e68cb31184c0695768ca30f54258977c8c93103c63346478b6a0654c1c8647023606dc3f585908c8f14b40ca98391b96046cba8463b882a18e62ec810a8c6b)))) (q (q (ReplayFast.packedGroup 6 0x40e2dc8cf719e6116c09e816f056a54fc72983d702be234446c882d108e217c2b0842902061ccc7178e590a66573ca5684df073e4a6c584412b817a39043548e5d04d257fc3c5816f013e394409e87170dad040e15a816f006e025c06493b30646054c40c8103030a060425784b9065206fc0e0812b0475040e01b86ec81cb115c28740c38a82005c061833f0d52039422d85b921d2405c87b845108124fcc1e288c3027a233c2e9956f222a1374296847b05d6040c95840e581ca116c2dc86a907ba0e843d498272d0e5f2436997692cea1a5c21f852f0b0a135c2708729013e0d6c80643dd84d2176c070878b12524384467815e874343ac1c290f881cb10ec09e83dd01ca4384807816f0889039609e805b160240340b782b50e66039487385332b9e137c1d043dd87ba10543c583c520310f76806879b21d50cfe35485b9083e311c3cf841f0b72311ca628461067e1a6c2b4433f8b72107c230804d0d5253148da8c47008e0a1406a8c1b0de2171c9e3825f04b6511cae7833f012230fc0a2822a818742b406183dd0d5216e420f8c470f3f2fa4bb440c3a15a030c1eecfff214a428c204882102bd037e8568aa101bd030e856846101860f742dc94c50d36372a1eed6b51ffe429482983dd2155030e1428aa1215a1aa420f94c52baa030c852479b82de57fa3ccd66324051e566f9815e8f2309acb09470f8da23972072d05f0e1e428c80680e521cd17267cc8f970b923e8a324d0eb0c92438206fd0af01be42923c5c03f082a5e3a30fc61f02bd0d06207834102bd1df618c922926051886310840f12e10586a4081608c1313ec701841b1e5d13ee208840f1c11136e3698696874f54cc8fb434191ae205c9b3415f881e579a061c611081e2fe2037c657012100ee061801700de4bcc87f950720265634854921b08be00ec0af82830152098c8728e57221e105cb76415fa43642a4a8386d10daa439488780cd0e0a1822037c0171e0100be9168102802f030c0178407068211a49a185b92a0e5b3c9808093275e4c54623801726e65da436a86d10e4a4ad4be7815f070201ba1a0c0c3005e3bfc2dc845b080e1aa4ace8c470daa159411896630ef909ee79184091e61020e78f84091e59018e15a8be109f62f7a017c0c300c600bc9d7827b010501be0db806f0375020e04986a90ef64bcc0418e131f463e5c7c38f991f360e9c7cf40838d521dec04992f30f16541c97986a90ef6024c04193af04c64c0401580170b7209dc09e84db29521dc49dc83410e4a1b543d644db8e1e1e3c80c911720d6136c882478f88f2025c334878e8e1f1c3c871478f87aa113c8ef893f11861ddc601889a8e1f439c806905f2ab61c3c87040839ffe42bc85390ab2146020c852478b9caa39747288e531cb2178c720458f8a5609ca0a4c44f29dd01bebaa92b3242100be0618063005e01bc6fb81490f163ac47568dbf1d5200cc2dc845b1d56539446888c5290e12a42b286d50a4a09cc75a406f8186018c0378dfc8207040c2c7406f8da201ba3bed5331e065e9c34b406f9dfe1aa43bd84791dfa54cc78394f111ae235449e890d00de044e36a869680df0ae4781402f80c61aa403796731bfa044c7568e9f1d563aa401784b70ef63ac4a7288d1118a521c0a4c6d11d65044e368878b1bfa01bcb398eff1d7600bc77d84b71e063bf4783974d2a3901be752878b1dfe3c0c0378efb0da23b9c78385e31df901be3c58f031dfe16e4354841d262a311c36a976926e608c4bd79663153a044c76895cf1a3606ac3be806e82272a740a4818716d6044c60f478b8d521dee29686d50ef608c62dc976918d208c40db44db825212dc064816509b61ab23bcc1650646136ea1e893a8107547401784b72e99018e9a184230daa16e4ace8c470106018c021813f2e9e5da4b478caf2b6203ea041c6a91d5a3aac7588c211d69018e9a18efd26863bfc3bc84230b721b440269315236a311cace845b0daa4d0c041804523825a3c03280632f9e1594a6186990cbe5eec0db90bf2b91020e2dc8c472b3a4c5422d84db2f9e1594bb496632f5e020c78184df0bc632142cf8f5a81071aa493b8f271e3e1e2c3dc838101051e2e7938f1f0f26167c5fa4779884616e4368804d2b3a1b549a1828d298a59ccb3186571e2602445b88eff2686136c3ba8d1303611dd61428587004a557226dc6a91dde5f4c77b84df0b3e136a38fc71f082a1064702471f9e36106c70046219a163c622fcc16323ea5d62233c4790b3e1d42217c44f08b60a8c95884a90eee56541f241358546131409a442b87aa19a422791df1196230c4988c0911350f1e09480570e3d0d6e3a185dd181d0bce2c28cda8513116c093c52d08f610bc958410398d21632061c1030bf2030a081c0c30206482436981271dfe3c147528dfd0d2e3bf4238840f0c2254ac39988d71e0624f43c5843104e5049e9048ea50512049c77e4289a4123c12093c05b0b724bd4093813f036a05fc36992092cae235477f87331e062fac34b4127a4123bea081c0c324123bf40619209009a040c68581271e0a0a2475997fd1bed0a26af388d1118a3c1c8f48dfc824f48247528f050b725d3c09f81b50756010c71892092bce234446281271a26050c0e38135045d049e9048f0723be3b9a081c0c3241201340818f050b7248240938ea91d66) (q (ReplayFast.packedGroup 6 0xf240cc82fd27224a6c10582090662096a11dc6970b42101c06684d3047643848078535078a0c2c830423b80b608ec8068b01202d08ee34b85a102e22caa114c1cd065a00dc23c823b21ee43a488e83d72d3e0634334826904510cb6872910d08a210549f688c3119e057c87941cda152428c8568455007212c420a83e71186233c0af90a481d700ec7828ee71df6105422687731186233c0af8efc804f009c061832d074e013407587751af64abc233966900a202f43548e531c3a597c1b7843b039a38ba233c527012e02f422a8e531cba09a48a889292f0a044a075c097298a0a34a1c86d50b9a12a434b80eb095e17a4132813d09da119c87c44ed8a4e115434b87b90b3e11e404b84df0afa242447e8133273a153c6d3817109da1d9c80c45e9a1e6443c334845704d21a3449482b991ba237c15c44af806e12a48858d9d222e115433482690efe1a74ad692c3202a04f40b582a520cd03ae85490ab214a42bc22a859b07ae12ba013c0c3065a0e9c026879901d6009c6bd82470b3611e426f826f02be539472d426f8a4e2354486857d0f72136a013d53f1af6091c0138411081e396a123c0bd1ca5009e22a8479012e009c33492ac81d70e9c3cc86a9083e531414680470c820404b3187290bd212a4369874f0d2e16843cf87a104ca1ee409e826f1b1203ac09f933d2efe091a075c5270d52403c0e6817101d64182137c52708aa11e426f86030afa368c48488fd273a05c40b5901704de41a23d0d0f5216e44523cfd0ab215a480c8524799a55e442c886841f298a0a3402381010f3243ca1d3c3a70da200ec78183a70f3e37f404b8f0708a619a44828efc8f3f025c14694390daa12a41aa878b9e063c1c77e851308a619a41eb8b46874f00ec1d382451bfa1fb478185270b361e2c2de869704e63bf23c5cf050d523bf45ee8611015e2f0cb9d8b8e8e2f1ee45e443a78d52107ca6295d5051a598c1d34641851a598ca62841f01f204fc048922907bb02cc54e43a79e0a0e9c77e432d88b20cb420e95f0865b453438b864107ba1e2c05e914d1cb600dc22a847b229a1164af886d3080e1a5c729874302be184446888d7105a205c9e09805065a02821eec78b017a0f723cdd75720d10f768a68e5b1cba09a42ed80e107ba24a23c5d14d0eeb02f47204641a29a1e2c3ba87ed1e0a190477e47978b421a5a320c41b02be184446b88170da619043c7c7430d2d1e2e77387751e0a3c1cbfb8efc8eeb45346fe471781864abc01d40df806e11540af861111a2235c4168817088a028406f90de8e1f05c4a8544af8cd212ba376c5272b7d193e134869c873305c41cc460388f2057c26f94b888cf119cb5645c7891607122b0cdf91c0613d470045599c1218247648f4b1e5e539425a81290b36180a2a9c3d7095d0586a8c81610b2513d622682ae8973137c46a88e323c912be3bf8b4688cf4b2418b444588aa31e2215c479012e0f5ca46815e8853583ca4743a1a3c60a262ac84290aa5037e3a193c08187030c06f8541002e02f4368812b1b7e39047288e5308123974134878e825716e422d8043027e108cba786d5011638c46238db50c9e2a7206fc0c30a82005c05e812b01be0a241d08e5b1ca2177420a82d711860f76467815f1ca50e862dc86a9008604fcba78e31036a1b4c1dd817f02061ccc27596f515622a9c19fc4a90d2e0614ad388cb1186239c46788dd06524454bf490f686531d0c0af90f50f72167c3f042899c8216e4021813f2e9e38c436985b90d5235c48528697051213acb7a97a92155037e09580df065211e404b8e5b1ca2397420a85dd08550ca6354813f03820c8e11d9115223a43a42f190f684770f741d041c188b64ac436e86d681bf390409585b90d525d3c06f83cf0dad04ae2dc8711235a1a6c35491ad0b721c44a3585c70996116c9b9801b1cc225ac5f48285278d040e928967501fd030e2a080170206030c09541b1830e12a4a568fe88187150400b80bd0a82005c0d88103018639042dc845b1ca212dc38784510cd209a46d7948f0bc2027c4658dcb12624ec20d8c1030a82005c0958541002e02f42a080170206030c0d88e40837f5ea486f41b1883a1aa4368959d1cba39642dc845704d2311c729943b0daa137c71786972b9e1ee42cf823109e2333206bc0d70f2d060626193208207030c2a080170206116c21195f10da206047ff900f202a40642f1900c8303108c2dc86d1009a116caf886d5298a0a3432b966301222dc47ff8d4b201e1a5c80a90190362137c2cf8269050a302a081c541002e030c22d84230d5216e436a95f10926311c368810303025f3cbb4823126e61e9c254922d09ae127cb008697030a027c6d790f9222e41ac26f859f09e9061687397a921c1060621185b90da20134623845b2be21b5435494c5051a195c329966301222dc403181b104621a5c6c497a91b39018e21d82850eea018c09e4103884616e43688c4708b6124caf886d50206428c1ea84512f9e5da49b987a709ae127cb008697215642bc23390528207108c368804d0daa5314146865701222dc40818d710361040e34b90af026e04f2061c541002e030c0818153817a396a081c0c30a82005c081812b817a3872081c541002e02f42a08017018604ac72085b902061ea4b4397c92ed21b4c72c809f1c5e149434b859f01d5) (ReplayFast.packedGroup 6 0x5d5c0af9060822b115402286a90b6611ec12594a321d2417c87085292b7e10ac875866708ba1b4c0ef86970d82071c13a958b246e2e8c2d09447054207d41bc811509b1092e2a0804509a6403406690e90b6611e435490e107ae18440af88d1105a4ce4131824b1966168434b86d321d61154334836704c20d32186c04d037201ac013835d0619070609f873303810d7601c8451008a1aa40e3835d026a44348798e7902be2344462968507d2443c2e682750cea18ba1aec451021e1ccc1ae8348821f404c88690f31cf2043a1aec6a908b6567436b840705d60cb21a4d0f9223a406430a815e865b04f401c836723d6367c80b430d809a0c3409a90e4861b16cc35490e521d24034870845b0e661c9c01a815f0dae43ac04f88d105d620b41b39612848f19a4258844d07aa11e404b85290406059c064832d1136213447d85148453036414f41b980d6091c01d830d1df63bf46fe81b91d76528c7688c5104510c3677d8f051dfa37f499f815e848f00ec2a0806b004e091c11e85b308461b5477d95f101221a5c2588c7f027e16840574247807611e404b86211df63c1477e844d0962057c468885f118a150c61283e507ce3c1c75d85cd000a528c1ae8ed1201640949ea406b804e1aa41a4967300d6091c1e286a92ce6116402684fb061a180c0299673038e0e7420f8341827e4c343aa83dc861b16e497a8961017a33e2123c06b2ce61aa48a6843329465b7c8a685b32ce6054c2dd824708f202f472e8e571c5e115c186406bace61aa426083c52ce6014c1a0806b0a1e180e0a980bd1ca6397472c8e5708ae1bb2287c1530a1e16ee20d840f1ca5143e05e8e531cba33e470e8e5902be115c3a688d11c5e20b40c5850f02790d0602986a92ce6071c1ce841f298a0a3498685cd0bfe17b4aea87550b760db426a8701093e00a49b486a9016646d433983408b771aa4a6295d50b9a107c22c85b9009a1b5c2dd83418c2e180c20783408c0704f488e8603202d185e09e90f9201e180e334836730850d068fb83410c222ad2260d6730d5216cc8a684c1086602f4301430b88aa406480b900f061a56b41858fe88c0711e47298e5b081e115472d8e5d1c3a0c3401a81e30bd356b409e44c1a29a13042f486a92ce610ca2f4c6a92ce61b5a260c6d3009a02f48a6847b08b259cc2608bdb0b9a54fc72d8e5d1cae394c22b871906ce2c0a260ccf90982395a29ec1f30f5513ee37286eb0dce133c61944edacea47b45ed44af8b421362233c1f927d207f2222c491036d10a622a870e87ff1154334826b26890d2601386a92ce60d241e2cb0508650d26b398efd00760d24783805b012e114c7828f03081e01e21a4c5b308f6453478384fb00b600ec04b84530cd237f4782949b069214942af81952d890d2601d845300b6025c1a4949a86ef12d4094801082c3065429c8160865b114c29e4279830e0dda008c4530f0a05cc2ab88fb11fe226c424801101cd09be1ea8479012e19a421441cd88aa0ffa075c5390c2d037e30896f88187064c34c40278186009c06f80ea82f70f5401b866904d2178437f40eb82f603ac0e686d50d2e09bc1968278874f40543709116865b00dc1968607074e1b4487c43a7806e09a4bbc96ec865b43d4204832306531b4488b4323806e09a4b7642798daa1a5c2d0845521ce149c3dc90e121ce11e404b84df0afa242409986d121d509be1d390a2839b439436881cc81d700ec77d844d0daa1b44075417b82f609bc19683a7064612c401c8451078a232c46188c9119a239c46791e1106a0eb422285270b36181cada813d0a9e43dc0b5877704f2418419c838b07760f3c1948696878b12c401c84512d3e0fb42ee90f6875b44540af90f486470c8c1d3c0392156181c852432d84de4434854910b0bba105416b88c3119e174c879426fa1d24394873832d21c2166c23c84df04de057a196c323214505ee01d8f031dce3bec01f86071df9037e06f8027018601340bd832d187a4abc3ba83a729461b4425880bd1cba0d946d743a789621b4405e87211b5e39721a6d75720bd0cb623c809700763bec6fe83d5089a53ec46181b91d76528c7688529113619a4114c6d11e0d06e6a7d88c911c6212c20b847b0b6604a40c48ed12a32137428e85a1022505ee23d85b308461b5436884930d2e112c96a8c7f01d605ec0e684b10b4202bc021813f0d32067c7ca83ad037102be2698c2f015e2ddc0ca853b1655073601c90a9221e09a42f096c9081243ca0bdd0eb214643943c9866902f61dfc01b86db258503ae01d8ee71df6144c78384b10cd2523c2f0959481bf009c061804d01be03ac3ba92af039a08a4a518c3d10f608ec12dc415082e396a11dc4b10a6a168426d4229839a4abc61e86d30d2e168405e8e5b1c3a10541e29535027a078ebab8e2e839b02f472d8e5d1ca2105413480ee81d711e404b803b0fda3c147738efb1bfa1c7c2ee83d5089a00fc258877300ae232c4668817105201ec0948ebb29463b4429481e30cd23c1c369878f0c85037e23d85b301d60734196822908ba124c20386d30d2e168411d94a301be43843a9906081bf04fc02180df0333040c1a680fc81bf04fc02194a3080e1aa462291fd04b6037cba781b5079a0f240cc82fd2722082436c40df827a402caa780df21d1096e09f804304c610ecba781b5079a))) (q (ReplayFast.packedGroup 6 0x91c72c42b987c218142a0835c848f40548558033048e1c7483394f721ad096eac681df83be096c95682b884b7077c057801104b60ae401c91170c0e43e215cc1df1e0d096e0ef80ad004e02bc008803b022a050e22880ad009a443c6d385b921f210242e982af11a24064462813f02865d3cad381b5075612a4b6d81a883bf02bc1ea8011012e19a422781df04b60ae401c8d7b28d2181c46194fb1ca50ae605781df04b612c4227866907aa004423c80971e06149c2cd9469294a230c3bf834b29f6383c36a8e0884b702b401d80bd015e096c056803b089e19a423c8e570b72116c72983d5012e10242e988d1118a227c9bf95a684b702b401d80111af5077e057844f0cd202b401383e107aa004404b80450572150425881df0daa108c11e968f261a471c09f81172f36134c1c7859904b62d1c3bf869684b70f842a084d30962025c3c590f5202a1024a1841df8a82113c33483d508f2025c0ef852728d2228446188d30696174c87b41df84b6077a15cc0ad004e02bc22783d5002211e401d82c70daa108cb4791c1261a049409f8117009a1a5c196859f0ea20ae41ac90f31b124184bdd936886b3102415784df202616e464242b986ce04f4bc6813712520ae4807432da216367487a9015065a4da420484b721ae5eec2839066865b1a5c09b9014858f02b401d8027015e113c33483d50022096c13e82c7065a176407782d706ce230c1ac88cf2e66174c830432d858e01342278097221a368c87b81430ba641a4468852b02650b1e056803b04fa113c33483d5021e0cb41188d89201e22b408c90608463113c2e982af11a208c480b427d882a102487b425ba22a0eb487a88d104632314b4241df9e5a3d2c3b781b980b642ea057c0af046243aa057c1b908be02bc1189501015a026c01d950700223944873852725e619a423c809703be40341bb813c8463486c0dcc1b9015a01ac77d41b9815e02b40c2c06b187904560089116815f5634056806b015e43aa075c4232d1d02be07580ad004e01ac0088097015e1b54211968f027e439c2cd84530cd2150487080cd0aa61a5a057c0eb08a602b4035801121ce149c05740eb815a01ac87580ad004e01ac00880eb0daa108cb4781170d52439434b85b9030a311c11840eb802202b40358027007603ac873845721d202bc324852b050e5b0c82f40eb815a01ac013803b0022439c07586d508465a3c09f813d201a04dc34b40eb815a009c03580eb022a04ec8ec8d8302850456806813d21d243843ca80e481d703ac295905e81d7115c057d0e92b7e4382054c5e1291e099cb804011815e03ac008846b08f606e416382830cea12aa008c0eb2d9e101c05781b92a0e117c00880ad013600ec054950121b60454a7d88c9109641ac0c49018822b38ac3c68e3c815303acb67840708be02b404d803b00221134258811504fa56a4054802b04c60f9cbc788cb0daa24c4bc28696822b19a407596cf080e0044056809b0076541c05781b9089a0f5423c8097022a53ec46588c31262226c294825b02790d763d8835c84b711343c288650d1e098c9099052822b38bc334847904063872008c0ad01d6026c01d8541015e11e404b80112a0e5b3c0dc841d0daa43848758697019a417c1eb866908a61dfc2d094e8802303ac057811508be06e4a8092f32a0e02b404d803b0a8211e404b813d243643ac80680cd03be417c33481290a5200420dcd5070b66065429c95cf1a35045607580af25e60454bf58e50822b02bc72e80eb015e02b404d803b08a6390472d80250bb654fc5818e5281d70ecc3688379015e096c05681b9017a0de408a80ad03720ecc11d845d08f602bc0758e2e876702b40dc837908a202bc23c8097022a0ecc1e284171cba19a41ee94a306ca38bc29486510efe044a1eec0ad03720de405783c5082e397408a80391c3a091c0f180390bd10f1605681b906f2045425880af2b4e230c05e845107aa11e404b8e5d0cd2226c2948e2f294638746b681e306cd0ece1bc80af04b602b40dc80af06f2045425895a7118602f422883d508f2025c72e8e5b0cd203bc44d83670a52078a08ac0ad037202f405681b900d602bc08a86a90ef6395a017c2eb005d0de605780ad00d630f40dc402fad2215a43d3802e86bb5b9c5a040af815a563405740318062147a1a6c2d50d790d2620785b083ef0f5c0fb426f889e09ba158c2b10ec10c3602286c08317113c2a641198232062a185c46f0d210bbe22685d085430bbc1d94103a3ea040a130c40b0c8d092e13a82a083f3113438d41df80661d020ecc4c91769057eb1084f882a715042854115987a054c05e8e570a5a11ec08a81d91cb9045620a86690bb210ba057c1b900d6009c08a815f0a8216cc23d84230daa124cb47869718fe04fc2d080cd015d057e354815f0b6611ec21186d5262a5a3c0b090f3024a04fc832840920260334283415f88f6108c98a90e4822b009c0dc806b061a04542d9803907aa115423c80970d52077c12594a302be43dc88e90692d3e19a49d1415f89620f5423c8097082a0f9c46188cf02be43e48a1906083bf071c23d85b3008a1174369958b246e09d40ef86970d820584a4082a903f207d434d82a106e212ba125c03908aa0d2412590f7202e1024123879b0659092e22a8349007211e404b84150a860c2c19688d1048e) (q (ReplayFast.packedGroup 6 0x414835427b828600e4118d0f9221e181c88b407f8306050c03f813f06b203ac36781c386ce04f43828635221a553c87b407f80fe1b3413e4147812e403c879814721e901fe26980cd03861b34ad388c923c216cc228847d0d9e0c3434b807f0efe16841448cb502e21b0a03fd0f3202611cc02d807e83871b340e3867b08fa070c2ec8231067e0b142cb827b18fe14941034231a1e608c48854143808a071c33d847d015a150422d81f506e24c54366820703d6101c2928143038e09ee01c845104f64fcc32d83e884f7114446188cd237a20d413d8231202a2b0c8338081253e098c9cb427ba0c2403ca0f90f48287050c88b41c3812e405c8869115028f11dc0a341838306382c36681c7008a09ec0e18f451e62349c1af82790276436c7708c391e9a16cc3678f5b061a1ec436285a10f0633621afc1c7008a09ec0e18f45089a12c4798805b08e611f476584d309ea3d3436785b3061a01fa0e1cf310cf602b422d83710d9a1b3c0f58ecb1eb63d3425b86c506b9060e6fe81830d9a18820c1c35f027e03ac1af80ad038e01141b88359027604fc0e185b30d9e0c340c1847300b63c143d885d91e020d2c65d88c3119e100c26e8aa7103a485c55b8ce10a2e33520c1cf2f1e563b5c0a985d9096232ec294818283870de40e18f411e963b7486b8f7f0962176429483768387016c1c88f43097a070a1c8c5d311a223141a58f0086f33cbc79586331e1e054c2ec84b106ef1e140c14371827e19ec2dc845b03ea5d3c0da81eb172608ba1afc6cd089e11f41af84d31bb60dc41bb85b30d9e0c341bc847300b601fc7648ec527963b3a03fc045038e00f49f988c31192233c425840309ba54645538917071e021c03f8029018a506c07382710ce10de67978f2b27963cd21bbc67b1e823b1c7a5876f0bb2152c86b82c5195a12cc76e4371889e0dc415785d31d923b1446888c506950dc67958ec10b361794a9a8f0f058a3b5a1afc44f0cf6116c0f58ebb1dfa0abc781435d8ba651ec8594359827e013c21b82c306be60b407f83c1003a3114392870907920ec4640433f86ce146409e432f8b4207520a3c5270b3612c41ea845302e211240a3868328ed0cb62078bec863f14cc0e2430381da159a180c1e703890b1e00890fb222243b488c84f520350ab619c97428553116c18f429f97e22fa213cc67b195a0ab4088426f8d9a1094ace422188b60a8c39b92b0843f116c1804215881210548b941ff89be05b20fac47d08b60cba0c2c4d5093a453a069c0d31d2a103c73d416d88062354471852082470144b34410f9cea39b2070c411083645ba069c411083645c2057d1bb01c1020e3c092c280d75e84091979c8023020c05e8010804f12c413e853520c1004635480ad002202bc041809b004e034c03580830072043c0b68607015a026c01380af00221aa405681b11ca505b6041810f00d6115405780110da20612035c083017a05b40568083013601ac728416d815a020c04d8027015e004435480d3015e02b4041809b03fe009a08ac8c32b4d020e0578011015a1aa408a808301a7013c22e867504ea562c91b81c70a220ebc15485eb0be217ec3be829f2d9a07d417b82f905ca0854110821f01a603cc25285c72ac1020e087816d0b3602b40578115050201ac041958b04de0ce477d8ebb1da2105ca9a426f822a02bc087816d0b36149c056828100d6020c77d8ebb027a105c24a416d815e045414080111e05020e08780af015a1aa408a828100d6020c1378e010962013c13a958b246e071c28883af0cca0aa42f8877d15ca0a7c0fa96cd05ca085410f8dff072203cc6fd816d165d09be08a80af0502020c05686a904b5020e08a810f015e0044056806b0106158405680af03ff004435481b1808a09d4a88958b246e071c0ef83af05520ce414f822f03ea0be41b8844503fd020e78f8ec7089a1b4479680831e9630949e786b4822b02bc0569443004d043e056803b017a04540878e56822b02b401d80bd015e1b440d885b9015e1174087811500221aa43698e591cb61a5c08184150b3e1ee43a18488836302bc36885b9021e02b401d809b004e01ac05780110d5209ba087c0ad0076026c01380af0d52096c05780ad0076045422886d1021e16e435480af015a00ec04d8027009a06c46c481e4836302bc056803b0136009c08a845104f24f24368827d0b7211742e982af11a2405c462861f0362569a13cc011221602bc056803b0136009c36886a90022011403585b904f204fcba78e31036a1b4c1dd92052dea13ac0bf819915620cfa13cc0af015a00ec3688011022a11440c2d01504fa5ed41d64115815a00ec08a80ad01360612137c67504ea562c91b81c7288e0ebc14f82f705ca53fc35385fb0eaa10942788a9c822b02b401d809b004e02bc354811504b719d413a958b246e071ca2383af060647c2123d2b303c1045635480ad015e00ec04d806b022a009a0efc67504ea562c91b81c7288e0ebc2e54115815a01346c190e50b720792057c24704b602bc05681df013600ec2589507022a149c2cd8e5d082e00cc0ea901902e609e486d94f720d5045608a824784b602bc05681df013600ec22684b107aa11e404b8669048e149c2cd946904de5294461877f25e60d2ca7d90ad0daa3932123c1df25e6096c05781df2a0e02b404d803b0022) (ReplayFast.packedGroup 6 0x163658005243600140a886cd2d9e56342124151800a541c0a8854109a606cc36793010306436c3d8818d205e45843c181d8831b00ac2a081b3046105460a880052a0e06cc0f1818321b606348ac90472196462484a97c1007a032415a8778831b054400286cf03664d0c2dc86cd0c0a43ac12291170d2e42bc72e911d0b3e06341128bc083c706cc0fa910e8367001490d86cd0365076625a8910836706cc2a080050d9e0764a8384d302a2078c30287b109a6033438290a321d2176c65f41e389620ae20ecc183000906ce0a880050d9e541c33d8697030604f43c081b309a61ec4854901321ca033415a85e11886508465f41b388be1b3c34b878108fa541c9a192d7063e1b3498a93af0056101c13181b32146403482f8e51078e43a20d9c5490e8e42b20c1c45f2a0105469798004817712d42c4818880e312d42d540278efe0efa002c005017a1b3405d4005800a009c366914d1cba02ec05e80bb00e2001401381210b66453436784570902025c34b8e5b1c5e394c72b874325fe14a41eb8473081e1dfc2d0890311f6226c4738837119e199c3ef956f2a561edc26e860d0b225dcc36440bb80e2001401385b3229a1b3c05d8459015a3c1478087430a2616840a892012c5e13b43f68bc682a33c042898cd90f620d3412287ed1789048622c81fa80ff05c425a83a1267101c60028071004f01fc01380bd1e0d01fe01391170d9a009c00290f91cba137ca62841f051a1b3c8f69663223a5a5434b40278d9a01fc002802721ea44542078d7b08fa445420f814f0d9e035488586970e861dfc0c140d588b2011c20f814f01f2171406a813f25ee02440328243038a0c54bd28940804f01fc00280bd009a11dc36786970b3e0484a9f8e531cb633e426f8743081e55bc0ff815111ae23540928e2f11ce24340138e570efe0c2c3f1817f0365009e23e85b9004d048636786970b3e11f4a62841f051a053cb0385cd0952598c090877f062e240c47d88ff12622374470868b06ce09a40ec830b065a061c85682c520d1076614694c50e5236240f190a482431284886825521e501fe3668f03024200140ec86cf2a9618242cd84771bfa3c1434b8efd00fe1d0ca8e81511d7607fc4688ed100a2049447e80d1051e03f20ecc005083e0a3436796072cc607620f1d14f04f22c3a0eccf050d2e3bf4a99969483071164276934f193e17fc29e41218d9a0484781414f883e4c52090c00502423c04304800508fa16e4367804d1a261a5c77e80270b3e0544768412188fa107c14686cf2c0e4c547a48f430e863cacb31825480ff0d5406d84b50252156403f86371e6901fe18b93952d65009e23094ad063e19dc0ec4005804e01fc61e802721d6060c367807f004e01340028263309e0d9c02281c704da2c6c9718d832aae2e8c149822d0242246a002c02700fe060c36786cd03c64394870847d0b6643a434b840f0e8600144158831119e4784ab792ff09ba546482f40058efe168499c900d2946417c0b5852925fe584c48188fb000a239c8de88cf029e1f7cab7817f0f6e137448d41e3843e060e366802721d6009c0c190e1081e43a20c1c07f004e060c61e41c38b3e4d820c1c07f004e070c872818321ce149c2cd90e118724f140bf933120bd060e0e190e521ce115c870951d11a223f43678183019a0c5a0e1c5b90d9e070c09f8043033212a487390e921c2547446a88e3065a1a5a0e1d0e921ce116c2dc86970e864384a8e88d511c642cc25494ad201a1d3482f4183a2920e64818408fa3c6047a03fcefb004f009c05e8f0700fe16cc013847d089e3bf40478f01096253ec46188c9119e4784a8d84dd2a323b44294814781ea02ea047c06d04dd01fe0138f070d9a3bf4a998f052ff6546a013c07f004e3974366808f00fe009c3028e45084a0914b7382d7174a230c4678e412a7e394c134847308062fdc26e8143801e0a12082c45b03d5023e03f8dfd004f023c0138143007211f408282308287114423e9315080e1b3488e90f9215e4fb4461821f119e174c88b4027811e1b3413e860502865b9c228847d05ae230c46488cd119e478441a80270b661b3c34b81c3028e11cc02d840309ba54640c182690102078c88692ff20d1078e16b826900b611cc46188cf0806137434b88cb102e1d0c32186350efe404c00781031839060e85492ff20a5051e85290f721e609a43bf8634804f5b9c16b804d1186233c01385d31b3a442c85584b1067e36bc1d3816b027e010c83395db2f4a03440c982bf07bd009e87a814721e6166c09f8043067e009c068817d29d9050e367821f028642b487b85e32229050e01c96e708fa4c5420382d7119a20d434b88c3119e232c40b804d08b616e43a1863d0c1a050c2e981f5256e367485582692c2618d456187770605050eb7386970e8643d42cf85f919a5023e0478f0681eb1dfc98b408f889e023c3668a9f0c42123446588c91262478478084b10d9e113c34b85130b425d8cbb5408f88fa116c7738efd0bc61cf4781407f80fe397403f8183011e00e4729840904de395c25881f902860d9c46480f503c5023e01c847d1cb2394c20486071cae116c0fa86cf040e38bc34b8525011d050e6b684e71c3a528c1b2407f830601fc23e814304f604162d986cf007243e4887869708e6016c20484b103f216844618535119e))))) (q (q (q (ReplayFast.packedGroup 6 0x1481d4123800a441403786cd01e2048c26986cf09760104ad492f30571048e3668041000a56a43678e79227646043c0874725e64312082c00521fd03c607880f7800a4042078d343000a3cf401e845b08fa0f540028097089e19ec0fa8207020a14947948ed91e72016c36680c9030e342c79d85d907d2230c41b91bd101a550c0de81548183186c07b4081800a4412037c0051dfd018e293845107aa17641b5916b25761a1457d88c28057001472a4011a1c6001603780bd00de063407880c10056018c040812300a201bc0028011083e0a348a6813f09520244657822329f244648589111039a04f2078c063010201bc97a818c818300ac031800500222c1472f408180de018c015808128720632040c06f031a0204002801103c50206031914d000a004488c8011000a01bc0158063229a107c369828d2cc6581c060808121f611541cc80f08183018c20f802b0da6581c8a68005002216e488f911903861a5a040d18b22da463c1ed919080c7018c05e806f8056510c0ec4063800a018ca8380110182001400890ed02a201bc031802b02ca528c368808082cb12c4002801103f209b2037c005002243b40028011222205440318043025601ba0a8c0632a0e0762040c02b000a004410a823b20d901be09f802b000a004401c821508a244442dc81c10da60664254825507cd018e0378063000a00448768081082a00ac36880050022447a040c081000a0044ac68f088263011422e81b10cea562c91b81df2eae0c14199822881031504015800500220b1c11d86d308f616cc0b0906c80df0014008911102a20014008806f010203060c68e0c8103510c015406f8056001400886d100de0854116914680df0014008901b00de00ac06087330101030603781310b7200ac002801101821c9c36984a92cc609b48ae9163228e44c426f859f02de2cda098c5b900565a1c3d497c92ed2311c203808101e101be9a1802b000a00447928ecd1e6610240988f1700de3b8c06481650e1a1ccc7a7406f80224d0c0028ef51d9a04c478b82b51e4a3ccc20485b9005614cc0608727073e598c7a7806f09be108c61d4131a68600ac368813082a30014008911102a2063401581a3000a02b402281de8103020425b826c834716e43d4827f071a159cbb494c3034505462dc802b0502001400880ad1a5634a40f28e0c80df00440028f25042a01bc015413180220014792821500565a1c037c6d300dd0206002801122ba451c3a6907e80df00140088f251e9e3b347aa8f5d1e6612dc3a1835c80c700140088e5e805700ac90d81d9031a0044002802b298a107c040806f000a00ac8a694c5083e0a34b31806301021ca4320834101e101be80d813f00dd03c60028011203502060028011224602040158063000a45340088f0906ce001400891192cbe0542040c02b051a5314394806301b6135424e87010c160db42e6841f229a0014023801101e2190436a86990f560b8c1e4833505a204c422b8333070e098c0408833126206cc8c593ab233106ce00280112cbe50ec84b4131800a00447998f4f1e8e0dbc77140f180560a34a62872900c6036c26a849f0e020db420f8459008e4c3409885bd01e2124a098c02b2ce6001436b40f18882071cae482710052615c9b440638056001400892f52036001400891230056107c2dc92f5000a45341469663298a004409881eb05a60a140fd80f10ca6018c85840f18022001497a8457298a173414684a901e206cc20790ad0e1644fa0fdcf331e9e3bd478b8ef10e2507ae00280112ce63c240d981e383c6103c88f41e3800a004487d41b3a29a04f41188df301c904c601585b9009a053c0028011086a1b5c6d68bf080f7115c040402b83d600140089123005606cca8380050022406c0a892f3000a00440c1813d0e3a42c2015c1b3000a00448918469240e4d0c002801125e64ebc131802b0eee5e2c00280112ebe42c2015d343089e4c0401592f30b7211a41ea80050022025c95897690ace1dc462384a9080e0f9c46188c9119a46f4425882903c6015c80d90b120da04a406480e9026201ea0f1c005002238b471f8e93019224ec0c181651cd506ce002801121da00140089123002200140ec81b3040607640fd81b383b20634002801121da06cc0028011045e078c891422f8b7208ba0f1c1d903661ddc002801103c609e4ace842317d20d9c31a911e84f30014008911884db569c12ac8c3119e08c6002801121f6547488c422fae9e04ac3ff86d6836706cc0f5422d881e457a0f5c005002243b20d9c1b3000a004489141b383b206cc002801103d607ec101c1f9040503ae09f80ea840700e422883d5000a004404b90fb222211cc258969f0c0e230c464911923c2528c836816b0a52139ca79855683f7001400881f9000a004487d82c72036444423981711ada0d9c9d482032eae41b20fcc40921f507ae22d8c75031a116c6e58005015a07ac2b3813f0256010cba784cd2ed206d436b83cb035208bc17d954683d70014008911903c71144002801121f60abc80d41d9800a004478441b3800a00442dc85b30b7a06cc8768011000a00e40a881d9232e181c8bb41d98962001400881d92d3e43ea0ecc005002223248f087690d2d06ce00280111e8e3c947ac8f4f1eba3ccc3bf82ee831b001400880bd1cbd054600280112221) (q (ReplayFast.packedGroup 6 0xa1c0588423221a067c87940b1800a3e74b3090e501625ae402080452026033478090a91b5e53f416641e9800a3a3470b859f1b663a220f2c4df2972505a0f1c491191902b631291a10d4100ae3088ae0804f00ac0e240118a5638d2002c027002202b401d8004838317842dc9315188e4dcc307976883730084906948682471764a568dcb09521ddc1f6920d026d030e12381b481531bf437485eb186d025e334855e80570cc4015858c800b0014091910681031be429b802b06a21632015c5370ed60712013c02b004e00143689104805706e4013802b000a510c8c34027804e06e4002808125e6429a040c0810372541c2a080972436134a04bc1b9005600148719585083a440a040c66908f206e4a83845308be001404b81e321a61e1438e80c30152149c29485a9004640f2013c027038100ae04081e503720014ac6802b21c606e4013845f000a10640199107267647aa0f2d21b0371020604094430371078e0c181b883b31ddc61841cd91f624a4b568b35062d06e600280111dfd03f607e80ff019e5d92061c3d52922030a0cfc2610d6504de2ec976681ef178495d40c384ce39fa011d52125b100460618005026e0f840119107002203dc05686d104b6073207bc13707c2008c0029107002200148828005026e43c40dc910308a20f5407b81d9000a108c6c8804d08f2010c09f86990daa32bc8e983c90d2e418c640974f033e16643a8910083b3001409b81b92206108c6c8804d008604fc34c8caf05c6508a07bc005026e43c40dc80eb2205004600880f6826f04dc00281d8826f0044002856f21c6404420f94c5051a4bd42e690ff0a4e4bdc878966308ca0194091910703c604dc88241e3800a048c8838455002240446c8804d012e454449496ad0d2e16f4963974e82470014013812283bf14ac35b41c38a4e5aaa0aac03502e24fd205ec4550cd209ac8e74011817a0042098c123220d016e11290a68023001409880c31596030c008805b0262001487181378da61b4422e95f10d960014a6295d50d3e0764878869722061ee4308825d184602745a8405b80221b2c0e040118102009c0e08005220a070c09880051caa19a422b8035000a025c0ef81370022076487f90f12ce205c4293805b1056584ca4d8263020a0d840aa41df800a2b2a0e1c005038602040139106838704c4203802b026e0014882866908ae04c401a80db000a43fc87181d92b5a531414681c321a61ca415684d483b3438c8a69100826f0014ace9101262a11f40e08005220a115c334813703870014878906307ae22b209bc457009a16e422d80051b961ddc6c890e3298a17343448933106a039414f90d2826300ac0e181d908461b54098845107aa00140268d91220a1a5c334813721a6077c022823d0d3230fc8e99063115a44042d995f1236a31fcae441dfa20a11441f08035020a08349c7868d128e43fc496809f08b616e4a5688c72c3d0766098800502aa441487881b983725a12098c3e10046036c05686d10262073600290f122060e1485341c387c2008c0e0c005220d06f62058442806f00dc05741b382ea023a057c2690bb602bc05041b1882e1d8a0ccd22f0311063629581f6831704a420884b929c9023e0478790830f0b0c0288b1b2afe5b3413885f70bfe17b4170850d0e064cf4c05414f88aa529a06ad3e70bfa014c16a8275038e119c037c04f0432019c3ac4027804601bc013868101aa030a082c269214d04068538e55044a440a037c06f2436008a013c0050046061c013914f2ce6116423e81c700a61a040a794c5083e0a348a686cf0bfe4c34080849d09aa0e74276853d009a1d94082813f08ca0a5c14986c72e0e0d9c04882fd03d22e5c6f44187800a05969798efe829f11f40a74155800a440a06ac47d229a1b3406a415184d23902088c5c30ec9041658d82c50a7d008e00290e302a2008c0aa80c3800a009e05e8e54804700148788027027e010c0aa86810186541c00280ad009a418c6c8802321fe05ac0b28105220618e413483670222429a082c13f0086541c211810482cb3644026840708160244bbf9103047a168a082d77f0d3203ac16d402388fa116c1038043027e0dc4011942f2a8d030e23e8027000a0344061810503ea02f48828e550cde1174021813f02fa0712082c0c3004e541c08240c3800a43c400290e302aa1a0401380d1000a02f40618e5503ea010c09f813b21fe05f410694ed067d030e6c8804d080e10342058e550186440a0aac0272a0e01ba061c04301864cc2082c0050209054600281238d964412082c6cb1e7903c60b58dae80c73bc4aae405787aa11349c440319e0e47a478240278d9600440408063017a1b34013806300da00143c48efe804f03dc01380052201009e0188063000a1b3408284bb0d9e00cc88186970832009a018c063017a018c002901108b611f402b806d000a01bc2dc86cd262a4b5c36793af26165d14881840703e21a5c1318245214e08940c5975f15be2f0406e87d70061018e015801101ee03c4031800521e1018e0029105000a018c10f90ff02e21b3436791030d2e102c2ec86390efe4ea43524063800a048c87f910102e2018c366910282470014366910322025a1446191bd283e07d483140f1800a03c4037812320821b340a88005207e40cc20592f32b56401c2c5902082a3) (ReplayFast.packedGroup 6 0x6741c3819d057204d407194a3014611540ce837706ba12d40f886d52ce61a5c32782e283e3038c0ce85b30a7211ec0ca85930f6e0c3404b826081c7028c22a8095033a0ccc13083770a5259b48a8830d11f61b540714135a29a06741bc40e5806654249c940bb8a5202ea051c0a30b6a102c0ce80e505b611a4296856908f6071402687e70cfa04d42c640e58816028c2da819d0856116c11082eb01ca09fc0f88419057107c601c813d08ae048c0f8816906650396051840b08b60bac09e8221085606748a696df06f20d74072882b119e106415c965d04c108860ce8221070d10ae051819d0daa0c3220cc6cf0145088636980a2829700e40168e50826b14b423d92d30546126c0a540a3881601342d9845b08f614b41038027026a08842d9847b0a5a4b4c051440b870a06766d9804d0b6a06740d2971b16de4b1c0db4401844a100485842d9880e3a1c16c87351c69100604b90a487ff1a5c15c87b904f10fa622a85a487bf166c1c143db834e0e96ac682da85fb0f5c2379476857f1d2470c8dfe855f182c9ac429f853e0de43698db31cb10a7e10183790ade118c23f86d30b7e0a7c35480b11ca616142dc8e552f521a5a101c203053f1b2c72f420386f211fc3698e530da2395434b8e5b0b3603fe3dc820281f70f3455280fb0b7a06ea07dc3cd08fe2a9415f81bb01fe03ec8fe80b71f725c3a114c6d5004e4a6c25f84ee84471b541e5420388ea137c308943711ae235449e890d0afa160c218817f293a1ae20d3c0092d3d04de3e081a7074903e6293845322a20732063c3db07be166c063847f0da6080a063c3df0b3611fc1ed82030daa1664236847f08fa0f7c2cd852707d20b6c1148137018e1154157809505fa4544111829312520f5c22085410802184444e828707fe0a7cae483cf2e9e03e209bc3df0b3611fc08640c788aa02541ef859b08fa11fc01c86d508020abc2ec83e107be149c23f846d018e24a446181370a8e0fb2200c3df0b3611fc11843ef821a088a1f4c47d08fe08a402582ae87bf11fc23d827887bb149c8a84267a886012c13343db88f6167423f85a104f90f6622784571df50f2e22d85b90dae2fa46139497079e14c462383bb18510f1e87690e31ca209cc87043c5a1f241ac8828e5d0b1e448a1dfc46f08ea43ea1ddd26f037647d4b05955483cb11bc0f243b7876e029a1d9d4b70f8e0e961db80b8833302c4745404ba4360664a83835d04fe4c04025803b0ada1c74171419986660e9401d958d2a0e0de41ae827f03320dda1d2c333087200ec3c284530cd247fc131868f007614a404c84531252454413041998332052201dc09b00750c4615e813c842307cc7dc41ff92020d2a02fc46f03fd01762fa87a7277d002626f846f081212c42cd8527089a230c46488cf11ba238c8f0941708020c2c2be851b0a3a153c004800b00ba017c1d2875b0e0e0c44b3883d91146170437140a98a4e18640ea406b815201ac58c85fb04210ec62299150800b00141f743af800a10f2187c005061d0eb60028886874700145d843a1800a3e221cfc00524450e760028d30873300146994391800a3df21c6c0051a7902fe00280be870f00147d14385800a3e721bcc0051c250dde0028f9a86e3001469f436f800a3dca1b6c0051edd0dae0028f6886c300147b5435f800a3d7a1aec0051ec10d560028f6286a30014696434d800a34ba1a0c0051f8d0cd60028f78866700147ba4331800a3dea18ac0051f010c360028fa0860b00147d6428b800a0a2a181c0051ecd0bf60028fbe85df00147e042e3800a3e1a170c0051f190b7e0028d3685b7001475242d5800a3f2a169c0051fb10b460028fdc859b00147b242c7800a3db2162c0051ee10b0e0028fe2857300147d242b5800a3f9a157c0051fa50ab60028fda853f00147d54297800a3ea2149c0051f610a3e0028fbc851300147dd427f800a3e5a13ec0051f9909ee0028fc284f300147cf4271800a3f7a136c0051f6909ae0028fd684cf00147f04261800a3e6212ec0051f5d096e0028fc484ab00147e44247800a3842118c0051f9d08be0028fb6845b00147c54229800a3f42111c0051c29087e0028fb2843300147c74215800a34e2101c0051fa907ee0028d4483f300146a141ed800a34d20aec0e51056233c419893d126200d40b7826b08ae103c04a86690d6611c430896d322a25134a1b942925861ac43ae84970b9e175c1d1938c81f7007400a80fa8237025422980a108de137c229859b0a4e20ac41888dd2ce24784185857d0cd619b49ce82df0aaa0e940f694d0818f0014334915111360f547d740178162067cace800502361a5c00b80c70daa3e82063c00505524d0c75280050c4e3e6c7cf86a90da63e647d184df081e18441b380c70b91005e002811b0d2e3e6c7cf84751eea026429586d51f421b4c00b8f9902ba3e8a0f8c3671f4d057622b83d70cd25f9208dc0051f3600147cf859f0f7211d47cc84df02ba046c7ba80990a5615f4484890b11a650dc7d080170da23e8c22b813282bb00147cf8f9909be1f243548f9128da07aa08dc0051f3e00142998f9909be1f24354815d0f6a520408d81eb8b725e9a0cfc47f262902c672b80051f3a02c488786d10d525c7497d973b21e643fc9c0847f0da650b434b8f91221616fc2c040b1800a3e74b3090e525f6))) (q (ReplayFast.packedGroup 6 0x35c2dc819f1022101c0ea80ef01063a4c7358e990e9618e474b86d51cfa16fc7438e9d09be167c59b40ef82c60d9c72e40838022394403b80d71022075422881630296067c20383d508b611fc01180831d22436c71e874b021602842e6882b2e66199c0c48531076603bc36a8e9507c6392c0cf81151aed03be01181631d2216e474d8e7b067a5ea4742408390220754228819f080e0f54011866901de1b5408890d70d2e1d2c04141118cd202542dc845b022a11d4a5840ef81de19a422883d500463a3c71d81e32e6605a4415879081af3b4c03bc5b908b611fc08a816319f2006c2b385650f4e14bcaa38077033e01341e586550e561c0a03bd33506f64ae201bc0231cb100460e1845b022a004497385cd01ae00dc0ea807708ae025423f81630b72487c2b38157009a006c292877726be1c8c36e868b0ffe050409c8929036e0d0c0888d0522a233f2088c52f2a8e4d0499940118022387206bc0111c3a116c08a802302c64b9c6df81870b72159c03d86f11a9901ee6df845b25ce11fc2dc95550ace487c1e587a71a9a0a64aa38110806f004422d847f0a664c8c23f853308b604540118cf9009a387497380d125be5a340ca946d094d004622d847f02c6004403d85332646397422d8115009a07541b38cf9006d01ee0088025038637f403bc023012a115c0ec82691cb2397c7178e410a5659cc72d8e550b5e394a008c1630022397201bd68d01ae5802008c81108b611fc08a8023004a00446778ced006e081c2978531186616e40cf86cd02ae16fcab98e050fda0eec5d94037806e218446980251c1a380c01180251c0e067c20e8e05286e382201bc0251c1a37ec06480231c0e036c23f8163033e10747028e031c120f2c60382bf050e57cca2b401188b6025422b809f00f620cc4158931237a01dc01b8201040600440f842039c7e454471942018a5638ba01bc457022a008c749944d0b9a2f6c1fa8e49083a00dc74741f188b6062433391bd08ae11fc08a93b302fe16e49748658802301ec41588cf237a115c04a845b08fe04540118163004a14942978531276605fc0f885b9033e378c1d980b5080e10740268b6100aa0f2c0089417050a33f461941f180463a4c8a88e7680ef027c22d847f040e1494717929f00ee4eca0dcd5a71186114404a81b922a21ddc292856883c739ac8f58e68800f078cbd4400388a6000c00396fc83d30e6c158833919f505ee0cc836502f60da48e58191003a57ea0bdc02505b605c4123411583d212a40118163004a39641bc8cf91bfa013472e8e5f08fe19a423a81150332080c0f88e5102f6015c720872102ea013c068813d0322474c21b820083e30de423f804d004a37f467c81f10e4205d40688051027a472c0c891d300ce0806100836283e3008c72c80251bfa058c72e8457012a07c2101c0231cb2058c72e8669004a37f422b809506ca07c672a82fd1ca5015e29384750cd2115c04a83d50072015cb7e977d106a230c050868707d904560118e5903d2397c23a81631cba19a425481f11ca20f540128dfd02c6397422b837900463964408819f1c5e101c674811483e30de40f48e5f02c639746798cf7004a37f42658e551c3a067c20e8e531cb60f2c0aec15d027907a60ea802302c639641bc8cf9009a397472a829b053a45540f4814b03e2395c26985270b3603ec0d9813c83e31b340f841e9804601341bc8cf922aa0b9c9ef829d08fa395472c84590d9a1b3cb3a8e5b014e1a5c0f487431ca6137c20784a283e310940cf41e988b212140ea80230b3216842cf81e91a06204426584c90986389c98d809f038a157427041d982c63974131826906f24b9472041d5804a37f20e7d6cb02ad070e0b18e5c80233a0c00882d8833b11d40e1419583e647720c4c47f0389058e0118e5902c6080c72b4163853e0de40cf86d10849009601294431cb9009690d818902c6101c012831082c7067c1bc402583120d1472892091c3a00f40b18e5f0cd2065472085e1004a204a0cad4b30313395c72892f31c82541c70e871d0307060c09e416386f2117c096c29927de19ec0969494825f117c097412182c6138205dc2252149028e258832e8047067405d827f0046510c16d80a306ee062411d81210666528c1ae4189882a1b441864121814615040ce80bb04fe0c3c1bb802328860b6c22a845d0b6611ec9f9823b11920ccc47186d32a32048434b84dd061a1d0c2d0851a804702ec0518541033a0e1c13f802306660ddc187813505b65b3ca83804b080e0d7415c95350d9e1e5a09ac52902d604d41ae8161197235b4a9a83670b420b2209acdaf05c600e4229813509ce0f9c0ea8367119216848f0869703b2155a09ac415082e0c340758378804706741bb819d017609fc01182db29460d740518387026a35b40b0c40904c104d60ce802305b65d5c1b341218b6614e423d81950b26073c36a81608047117c01140bb833a02ec90d82da81c716841b740bb833a09840ce80bb0da20c3407182b9229a0a7c22c85b308f6028cb2e841311a2235c47e8847102e1b4c34b837702c216843a18333029e4d9c0c484a90b9a4b9c1ae40e38d9602ee07180a3033a048405d816b066502ee0718121026a16cc3668459229a028c0ce837906661b3c186837708aa1a5c3bf85a10e8602ec1ae90c1167d04d60ce838681c7) (q (ReplayFast.packedGroup 6 0x82c104848701c6035c23e86cf0ec9038e01c80ab0183000c13c400b87c2038c26982f7004613c4005812b04f2108c088400b80460f8407184d300721054ad388c911c60304005830304f605c4001400b882a569c46488e30c4e00d417b802309e20b94073836100161d5c34b95892d66124448b400b882a569c464884b1186233c01185bd0d9e0b0c308942911de32cc00584ff02a9039e20a95a71192238c01c859b0006137c1968ca502e216f41b740c1804601b406b82ef04d60cb436782d0815705ac0118315073a0e640d38330806b00d4032820f23e100d601a810f0182083c17282f70122008c27880ab2f71038e1cf80e3043d02ae3ab87550dd20b2a01ac10f0182083c03282e505ee008c08a8035263a0b6c05584f1051a01b409580e70d9e1d5c0a8838f096e12d410f40e78c3a035c3748755071e0e7c071c4b5059902ae623810f2b0d00d608a8023024a043c14680c105ee021405580352b1a0b6c062812b2b1a0b6c2038023051a039c09c83cf02ba038c135859f05a1038e0b880e2827304e40b8817506a904e61b5816f0609039eac682db00460a340db817f070a05c4166836127420c0a01ac0850156045408782f7006a031622d89670ac900d604280ab018a008c2038125021e0a3401a930105b500d6073821f059a09b422a84b5006a5194a8540e780720e7cad388c91096039c1b58351069a0d841ed8302822b03042de81ad23ea04e408a415d82ba087c0b882cc82bb0e7cad388c911c61e3c29141398182043c14680230b72563416d82f7088e04ac2de820f00ca1244046804502722c940a8817104d60bbc10f839f2ad105461b782cd073e562209cc6050d965752095c27105a607ec0fc822f034e096a08ad58d05b616f406091f50b721664011810f051a083c0328491091e122c0468045022a04ac592827105a60b1c11790ad0a4e597c25a844903ae2b62095c6050d2a0c0208ac2db0466027c272839f2b120b1a087c0c1021e107c107806505e20bdc01191f109a603dc22d85b90c3a11f435d831f0352045405589670389045604281b4821f0304107806525ee023402384d3262a11f430e80f78dfa1ba426b40c181ee1504060842300ca0bc417682f925ee1a6402384d281830a3407b8065041e108c98e8213042e030417b80230daa4bdc27891c10da2043c2588279022355a4130410f85b60a248758793051e179c16640f781ee01b41098217041e030406b8423262a16e49b940f780da084c10b820f0182035c0328423263a0b6c17882f725361b543258645298a008c09585b92996024409280f706820a2416182c5056a102426f845117cd03de011869704f203be2cf87b92f4e324c2808cda81af02c415640bd804609b2041c083011f000401182b904f209841bb847529ca235c49e86d10da60c3434b83ff0c2257a413940838002008c03b82b90106098419583870b72116c01680950cd2115c13c830d06ee063426f94e508220ccc46894ad118a12a4b31939304fe107436a84051909020e03b838504c20e1c1eb8001005a025402c82b92cba236415388d7127a104c23885b908b6008c33484572ffa025ca4d97490a4a09fc1ff8377243e309c0ae835c80ef020c15c8527011e19a403b82db08aa000404a837703ee0982047c00105720e1c04185270da61a5c1bb827304c1020e011827880f30bd499940778572012ca21838680af482416d400180020de2012c191036d007e22c841d00a20fda000c00103a900460ff95b4800300440e1801f1ca200940a880571c8e1784000810f02150006008805703320a646808cff003e000423f8163006e02e47128191013d015e000805706ca5c5c04140578386115c00f814b004a0544050882f118e20ac72883d5012a008c72c8e412dfa03dc70e8163003e00040088cf9009a397c01bd155053a0a6c07d402580025b2c04180110332007c72881c3004a01dc258803700ae397a03bc0231d023a1c71184bb00ad009600096cd2afe195c000957f0b9a5b2c0088199003e39440e18457012a391416b80771185007e0e18011003e009414380788107004406b819880f3397c03c8e5b0046396472a8c071ca501e60118e590332116408a949f083a39041fb826900a2023c70e402588b20454012841d1aba0fda03bc0231cb2397c1ee8e52804b004400f819908b2070c22b8095022a46dc00a805507ee101c0118e591cbe396c03c8e52803f116423f811500460a649f786cd0536005400f86cf07fa492c3b240038a4e0f7a000c01100ee009472881d5038603bc04a84591cae045401180011cca435c23a800325ce173473183d72295000e01190d701de023c70f400181de395c00080030105023eb2f8e5480071e1433484552b5a1a3c00189288107008c4538e26800303bc72b845508b2045401192e700a2173472a83f7017a107449495ad0002000c7478b031ced00960128dfd002201dc72b86a9012a03bc01c8083011e584c06bc36502ea07a40bd408f889a0f54011882b2dfa3962041c03901de004472b844d0046058c74890db02ea028441891e12b6a395203bc1631cba01dc7288b3d1cbd01de0088077004a058c14c895f08fe0a6c05c8191234e0d0c366867880ef0f84011802503323a4c7358e0d0a4e05d40a5808f0b363952008c47f0046058c0088e5100ee) (ReplayFast.packedGroup 6 0x154005830d070e098401182790b72000420b803908a2025422d805929ca11bc26f93d311a212a42b28525026601da02ac0050709002e002838504fe020cac682db00160152049c00d0b725d3c09f81b507564764011804308b6159c6e59769256606a421f82a105f6033c08e80ed2e7a50ca02ac00d0b725d3c09f81b50756008c20a958d05b6189c1c3827904c25a1426f88c3119e50a4a0b82b900aa07d436791f10352030c21b9432810709fc1c38023000209e40498697001a541c16d86cf0105024e8f488c911c6232c40b85d9001a541c16d85b90066105431387c90e86167c0818643167e01cc04e85232e321522002c00d000a541c16d40778d9a0ae2002c09304fe024c1c38005015602b401180770002115425894fb119209e48f08527028d02b60498387000a0fbc055c37704fe008c056800b015608b410c82df03da069a055c4b1001a04fc02185410bc2523c6d788cb02ea02ac498982d01a24cc4b4c97a52756064c0c78c452d020f0c9c881bb29f216f486f400581260e1c0568541001a02f414983ef027603ac06083a3000a18e411840bd8126150405e80c1000209fc01194fb071a085413c800904c103061ac800c817b008c0498387015a150400680c7027603ac060812b000a14a431d80bd052e09742cd81b3068e103c2ea40c781260e1c05680010296031c258827e818f031c0ba813c818f1154050882f1062231c8f094fb273a02f2060c0230a82003409d80eb0256001431d8334815b00341b3804b06ee09fc19d84b1026a0cca049c38706ee00340498001005a008c13c85270b3606cc09e80ad030e012a056c3770126000403b802d004609e4293859b036604f410a838d0d5200341308bdd023605fc0b596a70665024e1bb8093051a12a420f8459012a008c13c8261062e03e447f82b911c21b34196830c81271a5c146841f06ee0034028800d004604fc36a85bd012232bcb3182dd1539012e13482e2808f015c006c02301820b6ca21800d008e0db402586cd0589011e00680c105b6011c0498377007a02b40638003082e0376ac68000818f031c3668076815b099c36682c2801b00341bb8047073e024c06082db01ba02b4a21830d04f200441c340ad818e000403b94fb082e04a446488e30d9e02b418640dd81820b6ca218093001a0ddc023839f06c20b1c1b6834b0096232416291e1062e1b3c1b740c181820ddc023809306c20d341a881a706050306023809306ee05840b880390181024e0068384808f00341c2827f008e0d741bb8093000209e40c58260815b5acc34b4093801a0a34a6287290309011e13c827f00ee0ddc1469663008e107c22c800d01260ae4056830306da137ca1c863123ee0b1a056c2b904fe0ddc03b828d001a531439484d5093a433405682db2b1a01da056c077018e531414696630952011c20f8459012a11540568261273a23ec46e84750b36149c26f82fd0afa199c35585c7198d024e04982b8818f05c41d2409388a60ddc2cd852700ee0a3400694c50e52135424f849d00960b6c04a809302e205ac181835f0266056c484817f0615024e02582db012a19a42298077051a0ddc25482fd04c102162038599018e124a010c28d07dd003601086cd0b7200341868085298a000400680930042008c22d810908fa1b3c249827906ee098434b840708de137c09480590e86167c0b6409381260b6a042c5b900460034010847d08b61b3c7898493083e0fcc0008085022e4b5c16d810d04f209845898696810b0034010847d08b6124c1f880230d9e3c4c1bb8aa7067a081a01dc41f01b1008604282b90042150401d4085801a107c04240c5802e020a010c08305b5003613f845b018a039c1ae83870b7200f4227802105b64d0ca59804b00020b8c15c85e108fa1b34249830d0c0a091420391e9044a07740ed88cd15be003406e9408804303141c3844f004609e41ae802105721b3418680f70d9e2324130869706ee238c25b832c804303141c3844f06ba00f42dc802304f2039c1ea845b0d5219a40f7833302460c3404184230b72311c22d84930daa114401c80230cd25da43bb9277004224a449688c72f9e4dcc0e097af0952598ca61948701de0d8413d8c2504f903be36a84230b720f54b99810f081203bc12a410f884601341708391008a0cda073c26307aa008c1b8835d070e09e49d7844f05b60d9c13482e30232027c19980e7118603de1bb8c2504c1039e29591bd253e0c9c65686670cf65ccc15c40d9a8860b6c3658082818b1b4418686cb06ba510c16d845100460ddc13c82b904c218ac58b40858a82005e0368017057101963dc859f183100d62cf87308017002c0b081cb0b72008c1f082f105ee039c0d481b507c2039c071803500ca021407b8087043603642dc82f105ca0bb417c82f7018a08aa06cc2f101c60364032970a81ef16e403282f7262a02349b993bd044d021617b802305e206a42dc81b7010a311c8da97690aa21ffc12f83811859039e071803505ee008c27885b908b6019417294ad1b9603dc39284d7093e5d0c014804501ce089c042821b049e58041d785870fee60ca073c2f7004613c42dc809b037658d41ba8573153a0ebc36a879d158a0e8414297be81c716e4011806505e20bdc09f91f1036a082424381a8801700d4032806d0016008c97b91f1080e)))) (q (q (ReplayFast.packedGroup 6 0x4452040c0050b0a020409b407d800a003c02680d480f3003c011800508b25314053847f2a4a1074369802b048a1a5c3408be5080e00042c285bf00f204c487891010c221ee45e9407980f243ec87a859f0e2d01e63a180672232167c1b9406781be5972015c0050d2e000423f8101044a02ec85880230b0a16fc003807c801f001422c9525083a029c23f8be5009a5314033824500f2030c00791ff0056008c047910521f24474891911709be18445dd408f800a008c23f8459298a029ca92841d009a2f9403380790186003c8ff802b048a023c88190ad21ee3c1488a84df04d22e12047c00508fe1164a6280a72a4a10740268be500ce01e4061800f23fe00ac95b8245000202940c48525011e176c5dc8b8904d254ca047cee7214a42c404a808e814b001433f80ab267a0ecc06580d10eda176c77390b12152115c04a80a481a32ee45e785751781032e7819015221644646f090aa805700043f68101012a00ac22b80cb044a02ec20090b10f6e1844b368525017a163403e40cb88ae0254000911f21ee19a4011807d03ee24142928db101560712007c067001e486c142402b86fa4472007c00508b2549403c80c3083a003c01540c3800a4a6c0d296628057001403c80a708b2549420e847f0dae008c11183cf004a00ac12982f526b20622015c005014e1164a92841d0dae0f3c0dd8005014e1164a92841d0dae0f3c0128223004601e4a628067048a2f94b058b71000a09dc1a292b70f920134053845908fe00ac1c481f30fce4cf49ac81c504a203440618add171e2f0c0658bc88187030c27e8bbf17761e1c5c640d195c62f445eb8b9101971abc2b140c3973213f45cd40798046001403c847f08b20ff400a80b525ce5124a92841d014e2f9495b94c500ce1b5c02685bf01ae00140bf824500022ecc03e819101a236c406580c281a3159cb498564818714ecbf98f1521ed01e6002845907fa00548db829108fe02d402680c300f1032e000807d1b62166c08040c7a7c20012061c32515a501e6002952524de06ea033c05301864b2c00280c308b22f6c02980a72a4a107423f86d717ca013499281c7256e0c64396806705820c4c03c81c50cfe02ac3d9880b00460eca03cc49d26ae1352033c0050e5a0b3c07980790052019c9a040c3800a1164a629525083a03140614079898e133c03c933c818b0014034820b236d029e00294c5018a1b3414d80a701874854c2e8248814f001422c8157014e014c96540a7800a029cba380d0814f001436684590d9e030c002847f08b2531401180c50d9a031c36785bf009a0a7405386cb00020364071869701962f140a18c148197001414e80a70d961d0c073807300fa43dc6d184df22aa2aac065831d18d5039e5d984e917922e1c12087d301cd038e00080e309fa1a5c2cf87d100fa2efa071c697000a0a6c000859f1b3a01f48aa8b8b17ae0b9c14287d50cbe2e8206cc00508fe531401180c50d9a031c36785bf0002440c02d91010d2e038c5de80d91789038e002847f08b21b3c14e80a70d961b3407184e917922e1c3e9828501cf0e045cf40e3800a11fc2df84590d9e0a7405380d90fa22efa06cc00508fe1164367829d014e15dc2ba8b5d01af064401540d1800a098c99a40cf800a0ee41db80b8818759d406140c7825e0012062c0050046116424883f912e6005402891b70d7e06242ad860b23964d62061d71f07f901ee0029247236d01ae13a806b0ebd00ae0238001220601ec01590f1057603040028459039e441a060c41300b20254831910103be441203dc1650057486c77f9063000a486c22c966101860134015809f02d200146c8813d2022132cc04807a805700140268245018243c4881810102ae441c5f2802a8187030c87f816b009a03060028345048a11fc2df80c11b16363c8788d9122064404080828715b646dc05c84e300d2019c95e865f05fe2b541ca83bd075a22dc309888515c20a2c35486228187091406191010202429c87f813d0876099456788b10d2d03060028101048a03041488ad0818705ac0b4913a818309140808ad1000a0914878910302020a648838623005502f626f8571198d02b62488ca0815713240c04027800a11fc2d6852d004d024e294966c811f115cb3640838f8e1dac190407788de539426f857b11a9018e209920e800f1ee420884df000d017e02c805e80af001403381a1016901562fe85ef0489012e14c8004808f5984002403b896e06c2017caa100c5008600281a50b5a116c241852d0451005e00285ad08b6120c296802e801b002c00293ef000a121498a86cd07c25992005c0232215001600286d1000a1b2c00580050d96003403680d700460014a2182db002e098418686d30d2e0ddc258969f1192238c1968278801b0014365800d09221504a2180c505b500360068021008600143698023027e038cba780930f52030c0f083132f49008606c8004802f0c3413f80050076003400286d308ba430402886cb07f257541bb80050d960ae4130840f000a1b4c308878f1935002e0478005870e002c02a800d235a173497a8001000a005c0268261004609e4a7288d1125616e4388877706e22584025868a800b00140238384802f001400682d500ae002c00282d5001a132c010400b86ee003402a80570016001403b830d08461b3400b407784fe) (q (ReplayFast.packedGroup 6 0x4394057905f0a56026402490eb21c259b4bfb83d92966428a038c01521ca01c436680d3017a1092038c6970046439c00a90e5015e417c29580d300921b5c21183c68093438c03890e721c20054872845b003e1b4c0688697019e16e4365804880e30054872845b1b06049a024c4df2f4e43b200ac0230029007605e8000802b005446e88cf21ce438c2cd90e129ca0c2c000817f00e5005647d801f1b06013487180491df601c401190e70b3610a480686d3000a1a5c82f8307029e04f425480930002007400a80e2803b01346c188fb21c6012477d802321ce10a480680710da61a5c183813d0b36001482f814f0952024c29380eb003a399c05683c681d701346c188fb21c6012477d802321ce10a480680710da61a5c183813d0b36001482f814f0952024c000801f01c701540bf97f321c1024e00f805f012604fc02180ab018a03f2038c0710046439a038c0491df6438c47d8429201a43ac293859b023e04f46c1804d000a417c97f8697079e16f40714049a1c623eca2190eb08a6008c8738071027a0124806950b02ce01fc82f40718046439c03895072019039e22f80ba81c75d540db81bb005a0504552807900ce0142070c1210acd037e22e80818cea035a037c04f09a2562c13a82ab0ad601bcb5b86ef0102092a002c2b100090096012800481b303fc00240d78312001206ac0fb000900de01b800481a7067c00240d18b7e0012037c06f0009032e3ac800481870c2400240bda5fa001205dc12d000902e60bb8004816f08d400240b5a3960012059cca7000902be4088004815b455400240abb06a0012053c1a5000902966f8800481435cd40024097a7de0012049cd850009023e97d800481034fec002407fac1a001203ed525000901e69a0800480eb4af40024073a7020012034c0b70009019e034800480c70a440024061852a001202fc0610009016e05c800480ab02d40024051a36e0012023c197000900b60cd8004803f11fc002400fa436001422c8023001e11fc01695250b7a033c00f86cd053601ca00fc00508fe1164011802d2a4a16f406780470002007c2df8eff1dfa3c0c34b80071e1100b60238001003e3bfc2488005008e000400f841d005a1a5c00791ed1dfa008c23f85bf07e2101c48b8f051e061d0c2cf805e805b001400786cf039216f40238001083a007c77e802308fe16fc1f884070b9a3c14a998f0900aa0142015c52b03c9007e00f800508fe1b34007829b249611643678023019e018a00fc05b000a003c011801f005a00ac20e85ef0daa067c88b8697221e149c13990f880570014016802300da003c2e6845908fe014c2df802b0b7a1b4ca9290f9222e447406983f129ca137c02ac61111ae331c65488170a124d9a015c005004611fc2df802d00da003c22c91ed0d2e015488a90f5222e03843a185fd0056019a02ac00508fe008c06786970f72167c02a90f708361d0c05682f280ab00142cf847f04e65ea407f85270b724432016c005004601b4007847f224644642fe80550bde1b4c858911f21f616fc8f682590d2d007e0028023009a003c2e6845908fe01d46d69119005a1074b3986d50926067c85886970b32444413482650efe01fc5a1813d203605ac00f82a520d900b603a868121f602cc011911929ca234447e882d0d0200b436b80792222166cbf9817f0d26149c08f813c80f3001434083cb102204f483681690f2101d600284570d0200b404a800f0b9a1164334807500f2067c2dc83cb10220fc409e83670d1a24cc41a80a102d2159483090690a4a59b203cc005004611fc03a85bf00a6115c04a80790b7a01f488690f322165c7404b80bd0b5d01f6002866908ae008c016806d012a56b409e83cf004a01f4482906121ee05ac1f480af201e061c852407da22a43d4049906680f31a0436b4075800a1a04011800f0b9a116423f841d2ce617cc36a8493033e1a5c06785990a7a16fc03a90f3000e442a03ac00508ae008c04a877f2d5a24a449791e125fe01d46ce90ab20ce09a4158807f202901d63bf96fd0f722a4a02dc005012a003c22c90f107ae016c881841d0bde441401186d5033e115c88086cd0d2e43fc88396fd0399016e87880050046189c007845908fe016c88386cf0536033c039d24b00c75b54002405b800a104c00785cd08fe1844b2e88d7102e018c2fe805b0c7d018e002965d11ae24f401180c1220a0644a4e86b280a35394b2e8f4e801f008c002847f08b2003c03186d1083a25cc36a821115fe005402891a52ce653140008005236e11fc05a85b9239606bc0d682af038a095c128838b005e19c45778075152d018e007806309224d3a031c005298a09140538053001e000422c847f09220fe44b98015016a25242de86972cea3e4c5d3911f220643dc00380232229014e5f28004801f001402984592a4a1074a62800f0a1a029c5f28407000236246d18dad2a7a01e2029c00508b2549420e94c5001e1434053805300c61f24a2f86d680c7001422c8bdb2a4a1074a62800f0a1a1ce417d873f014e2f9420380010d2e36246d18d911b5a1b4c3088da70cd2018c14391b728a256ec03c8073155e2acc27e8ab880f31cec39f80670c222f0c5dd8bd309fa15d40118dde801f001423f8459014e549400786d301021074a6280010d2e01f403c911f220643dc01185bf000e) (ReplayFast.packedGroup 6 0x3bf478080231e060ea477f400b800e001422d9209009200340058f03014e009c94d82a2801700140039209001a3c2477f80490d2e3bf402c8015081a002c3dc859f00ee00ac0bf82b6801b1b3400a8005000e4824036800d0d9600c446188cf1dfa0f8477f826f29ca3c0a006c015003e001400392091e0a3bf4689804d1e1202040a6806b1dcd001e005800d000e405a006c6cd0016403c808800d20261b5434b80051d76406c00990150da20082009c00b201e40440069013000a3aec3dc82730b3e01dc295817f0dea3fa2006c0150752008c80a40078016001475d845f201e001c05d901a800f0054bfe814d20320a047ff400580160054002900f00464054003901307524042003c00b000a001c365901b003e008c36980730d2e4054807901101a2137c0f54007801600140119015002a403c206806d003e0f8480880d101a616e405784251fd21b54366864d0cc2195434b807300490016011800d000e43d48858d9d000a419c0b58013002e008c88b910b1b3a0014833816b002a10341f0804d096231442739119006e0d9a009c0231b3a00148338529002a103401986d30d2e028c8804007801a004c6cb800520ca14ac87980070da61a5c87f82730d964442009c0070da61a5c011801f08ba033c00a8013006601b41f0803b000a006c0b58035084a39143658003220e014c87883b5220500ee00a872f1b22069c6c440358da2001a00dc01520c20ea48314007800e003400a803300da391400d80351b1243cc002800302d6418201ac0150752539488797fb2219006e00a806d1c8a003401183e1009a43c487f8d91220a440c00280c10bb2441c01b833e800f007c01180d1001a025436686d50d2e01cc00390f121fe364488291070a4e16743bf80050762418c47d9328800f005401984170b3e006c1d480072221006e01180151b1243cc87c80050c661dfc1bf400d804601b400a83e101a600d421286d1220200d400680d3080e02bc2dc845b002a114404d8095006601b400f83e120c64414212852b0daa1b343308655220e0c8c8a890a71186543400d4035801a034c20380af0b72116c0118015006601b400f83e101a2109436a86d10d9a193433086550d2e033c01a8007004a41b201ac0d30caa198436884070b72116c011809b003e00540268d9d222e446419190ab009e006c25484c501da06e437b82632ada0d9a00dc04f0036159c578805d0f59009602c801508a20254019806d08de137c2cf8007078a06349e98cc7176e33146d4866d0e2a12b449a400d81a6101c05785b908b6008c00a8451012a00cc036801f07c20f5487a906100e214ac34b80cf21e20344212859f0da21b3432e90f921f60efc33487b92f4e226c66d88c309ee521a005c025006a002c01a800d002f008c880400d806a0034011801680430af40104017815e419a006c129002a12dc02b803500660264064803b001a113c0a4802327b223244668f03109620a4a5980e90a8a0744855400d802a00d4012800d002e212c464807d084e53ba03ec057006a0054012800d002e212c4128545081a12dc01988c907d621144678ccf00f9005e00a803b025212dc06d803307c21ab409e80171e060a0c88b407d802a00d40128057001a00ec0648099025212dc22d8059081a00cc03683e107aa21144258847119e2034464882511ea567c20183eb0a8a081426e81d3017e20f4421887d12325fd429185990b4e01f43e48425004e0ca202bc035004643d201ac025006a43cc00a83d500ae43c405786cd0da241841df90fb21f202642958669089e583c0a44057806a009487985b900da00541f08025006a43cc22d805680e3116c00a803307aa16dc36a86cf0da601f487b83bf21f643e420391e90cd247ac22788c319d2098c83093af05520d9c77e4035802a00cc03683e1081a01642378071096e04a426f8637006a4f4c2cc86970896041c03e4071804a43fc03886970093005403683e10daa0122040c0151e0a3c24bfe8f0680e301c4012806d002a0f8421280d321fd01ce7c8962b00b501c63e4807108de15bc012801f002a0f5477f90ff08a2116c2dc80af0d9a034406786d120c6027c88391050cd22ce49eb4071802a1034012803300e201cc36a8697006a00541f086cd0da24ebca599107220a083413196c8806b103425b803480e7005420680db07c243fc06681290c6e167c089407181ce510c036801507c2117c36b85bd00af109403e4049884a034a012c015004a103420b90f0804b00549f588c3237a008c00f804d004a01248338d9d27761e3465c817f027a0f241e680b7018d012600a93eb004a012446491e1089a0564a8586970da6015c09e83cf1972418a02bc01527d623248f081790f1a41aa024c0db0a7605cc0c14025802a4fac011807f004a05c46888d0d1dfa3c0c0048efe804b01fc00a80db0046113425d802521ea3c0c6b6804908ba1b4c34b80c3027a1e0c07285250101012603f80231e0600541d39117215602841b34025816a019c00f805700fe0054026852702b2108434b85990092344c9638024809300540ac86970da6113425d93eb1192478429385572a16230c04a8d6d220a16548784015801e012487590e107ae00548728023015e439c82f80710d9e1b5487690e90cd218440398001011e563414383d92cfd01ce01190e7002a))) (q (ReplayFast.packedGroup 6 0x134007800b2802000c00c824d000e01740d595eb15a60d3c6dc8dc121ae06fc6dd4003803e001401a80010b72037c29880af0cea003c297800b278e1a8c01180d3008a02ac22d806900de034400986d30d96510c00494010d3e159cb3a83570d2e138400190d70022003489f97a9226d004683a8efe801b167c1ad87430af2336a001c4e102be000c3a18353181e18b46318b4f1895000e001859f15d2137c2828f2e8017609cb6082b28013007c13a81c70ebe572c0104003a09a3d2a000c023003e002c004845d0da6033c00280350da2015405a817f01a21b2ca218003001a004400b8d0b1e5e18a47a58f570092000200bc4b1002e1a5c84c916f0b42102429a40178962166c9d0908522ea053ca42819c802346548b993a11ea90036058918e800700240028023006a02d4368801f0da61b2ca2180d100aa05fc0058415000602c48c590971e8e46448b680710a56167c23796890e8615fc8248909121600ec02188c511c2001cad38bef240212a41fd89168007002c20a8009000a008c01a80b5003e117436986cb288601540bf8069050e1a5c2d0800d0022000c2b18503004e3b1c02d8edc800712c4001803d1d8e0094760400380061b7c1c140118b4212c420a80392b4e14d4465893d0022000c1c19083213a10b4218968a802305c42b18503004e3fd2006c0230012001401a801f00aa003c01d8043000e031406f817d07261bbc37380b307810026004800501b9002600580110046013400f800d1e8a00146928f4d1a46349c22680350b3602ac02a80b502fe3b84b6e8ecb0076010c0008007008a03147a98f31018e002402c84991de50036008910f00160044011804d003e0034002803500d20154023802d002e0114027806700bd005e01a80b508a20044011802b0062426c00b965f00b200dc00d4031896200e40b583d309ce166c20a91928057008c008802d003e00d402a817f015600e4026800f00a200ac0b580c700b22a8401891170b36000cb6e8415209d00b60368dec805700d405a802b002d003600584b108a200e400883ed11924784006802d000a0044011801f006a015405a817f21364e84ada842900c23fe200dc01b1ff100b6008800b001a0014015c01f005a0144026803500b202d46b580c6801b00e4258845107da23248f0802302d64e7488b400b80224414002801f0046002c00780350da202ac02a80b5008e014406f81e7128217ec02c8037001a4914379853e80170044005917d0d96001403a400b8022441400580330169002e029802b000a1b4c22e801f006a01540bf800b2086016c847400b803e00d402a804702fe002c881803705023bfc22e80631aaa032a031c02300b642240de908080b7364c04296dc80a700ac0088023003e014c02d8005006a015405a817f00c61b4488185dd0d9601d480893a720c501d6058917e80c7460c8be9041211a1674b6e405b8046431486390070b3a00cc00f8055016a05fcb6e905880a7004426d9104805700aca838eff08a200e400290a7006a00ec0218001008a025c0038407220643c4883821d2fad00ce0028034805700440158de5006500ae369802a8067007c0168051009a031c002805880230044019804d003e014401680051b22016406340338022016c340800f003e001401a8055016a418c106817f274e4044a8380011dfe101c082816b0215004602d804d003e12c4002803500d201540bf80470066014c03180110bbe523c09e88c3119223748f08397062e362434b85bd079e06ec033c05d00f1018e00f8005006a01540bf80b500463c0c83390ab08be481c2f093a72029014e0198005006a02d402d84b10046014c83380f12155014e04d8033003e001401a805502fe02d402d84b10d0200449d080531b5d00ce00f8005006a0154023817f00d2016c011804d00b200cc03c8d8927423672019c00500b24bcc00f803500aa011c034804d1a2601e200dc039006a02d400f80ab0962008c02680430002001c20380c507ce139c063816b0e5e35a46b18ce70011004602d803309621a0400f803500aa02d40bf8011003642b41a588c311ba0e5c029c0610a05006e00f803500aa05fc05a8527008a000436a84e5003623ec46e83970a05004600f803500aa016c2cd84b1009a003c0088025215a35d4022800109a6013c02f81ad1655013e029804f00e900ce06e845f2a02014403f92070a4e166c026801f0066105c1d4837f1aea1e1465d807320aa32e48004061809a003c00f80350076010c00080ab000e011406282430062054a02dc005016201a40259110800300ec0218000805b0184016805a80a3019c031805080e702e41e880c680e345b48bf84df2315016601b805880df1b1c041405980ba0164003406d8e5e33ac0d38dd280931244bd4400b806e0124022800a80d3007c01a8068801b11740e3958b0cea00a425280d680030034000400b80160002003c0070001017e048800080bb051400040598472000202bc0870001014e11f8000809f08dc0004049847a0002022c4230001010e09f800080830104000403b8086000201bc045000100d602f800080630ba406a402baafe01ba013c59f01b1009620480a88043003c0d1401b88a603d200bd6e70e89004e326807a801b017c045400b80be0232003c05f011100160029507000d00160058005002a) (q (ReplayFast.packedGroup 4 0x24c48f38dac80170004002800d00d2012c005400d80824b5a005c00101a602bc0028003008a0f2c0068009080e004400590ad007e005c009809f209e5e3c8284017a15a00fc7a9978f1ea9004e08584e70bc25542006c01f006a01540238069009a016401b81c7001a01e2008c01f006a015402380ab009a00bc02880108017002400080d3000a011400183cb003e00d402a80470046034405585b9015e013400780510016004602c8037038e031c006d7050051002e20395e1050a002c6098c0d243213cc27f8c1d180a582c54d400b8bb22a7c2ee90db1b3e4022004c00101a60014022910300061b5c1e5801f006a02ac20385b9009a014406e8eff0012031c039805d037500266f286631bcd000e002800101a601a42dc800f0da6000c02b80df0a5e002400598510375002600f8005006a02ac03480010b721b2c00186d301a6011402b80c5043a510c01180d108b601bc02a8407009a06eca19831b30a209d40e3806b16f62fa42e68011001a00240528df50692375a004c00901c1003677f91031bce00346e740119a4237ac6f78dd1001b00e422889268013167c0048d2b1baa0274a384009af52019404e8d1880070014001803b0086001a001c001000a002406f852f00a216e436586d3003e008c06880350156116c034806f00aa) (ReplayFast.packedGroup 2 0x15000a000400e80088003003c00085b901a6101c0028035008a007c02a8047000600340058043007638c40dd926f000e0314a19804d01560c6c0638da30de21b9430080af004655842548097038e55fc36b802901e607f41318011253235ac37d8d268023113c2ec83e51196)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok40681 : (runProg 6 (evenMask 217) (s40681,get4 s40681 0) p40681).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R1.H1 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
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
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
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
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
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
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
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
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z738 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z740 := (m.upC 14 0 [12, 30, 46] (by decide))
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
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z770 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z833 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z852 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z868 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z885 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z887 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z909 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z911 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z918 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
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
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1004 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1009 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1012 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1069 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1072 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1079 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1092 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1112 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1113 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1115 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1129 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1130 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1174 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1188 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1189 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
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
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.pinC 26 0 (by decide))
  have Z1361 := (m.pinC 26 1 (by decide))
  have Z1363 := (m.upC 26 0 [27, 30] (by decide))
  have Z1364 := (m.upC 26 0 [27, 18] (by decide))
  have Z1365 := (m.upC 26 0 [27, 10] (by decide))
  have Z1371 := (m.upC 26 0 [30, 18] (by decide))
  have Z1372 := (m.upC 26 0 [30, 10] (by decide))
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
  have Z1447 := (m.sepC 28 (by decide))
  have Z1457 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1477 := (m.upC 28 1 [29, 30, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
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
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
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
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1876 := (m.upC 36 0 [37, 52] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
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
  have Z1905 := (m.sepC 37 (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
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
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2118 := (m.upC 41 0 [40, 43, 45] (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2121 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2129 := (m.upC 41 0 [43, 45, 57] (by decide))
  have Z2130 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2133 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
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
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2225 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2234 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2237 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2238 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2244 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2245 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2247 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2248 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2249 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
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
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2350 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2352 := (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2403 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2407 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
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
  have Z2436 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2438 := (m.upC 47 0 [46, 45, 63] (by decide))
  have Z2441 := (m.upC 47 0 [46, 43, 63] (by decide))
  have Z2447 := (m.upC 47 0 [45, 43, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2552 := (m.upC 49 0 [51, 53, 57] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2558 := (m.upC 49 0 [53, 57, 33] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2581 := (m.upC 49 1 [51, 57, 33] (by decide))
  have Z2582 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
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
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2708 := (m.upC 52 0 [53, 60, 36] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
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
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2831 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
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
  have Z2999 := (m.sepC 58 (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3069 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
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
  have Z3160 := (m.upC 61 0 [60, 63, 53] (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3170 := (m.upC 61 0 [63, 57, 45] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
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
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3285 := (m.lowC 63 0 [62, 61, 59, 55, 47] (by decide))
  have Z3289 := (m.lowC 63 0 [62, 59, 55, 47, 31] (by decide))
  have Z3290 := (m.lowC 63 0 [61, 59, 55, 47, 31] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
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
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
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
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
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
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3483 := (m.bitC 16 3 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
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
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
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
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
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
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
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
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3891 := (m.bitC 63 4 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 49] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 50] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 49] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 50] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4208 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 49] [32] 0 1 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4264 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4284 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [19, 49] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [19, 50] [32] 0 1 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4324 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [21, 49] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [21, 50] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4376 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [22, 49] [32] 0 1 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4424 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [25, 49] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [25, 50] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [28, 49] [32] 0 1 (by decide))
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
  have Z4592 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [41, 49] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [41, 50] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [42, 49] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [42, 50] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [42, 59] [32] 0 1 (by decide))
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
  have Z4692 := (m.poolC true [49, 62] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [50, 59] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 61] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [50, 62] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4731 := (m.poolC true [61, 62] [32] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 49, 61] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 49] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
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
  have Z5108 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 49] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 49, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 50, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 50] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 42, 50] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [19, 28, 42] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 42, 50] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 50, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 49, 61] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 49, 61] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [28, 49, 61] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 49, 61] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [41, 49, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 61] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 61, 62] [] 0 0 (by decide))
  have Z5890 := (m.poolC false [12] [24, 58] 0 1 (by decide))
  have Z5906 := (m.poolC false [23] [24, 58] 0 1 (by decide))
  have Z5942 := (m.poolC false [53] [24, 58] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [24] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [58] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 9] [58] 0 1 (by decide))
  have Z5981 := (m.poolC false [3, 23] [24] 0 0 (by decide))
  have Z5982 := (m.poolC false [3, 23] [24] 1 0 (by decide))
  have Z5983 := (m.poolC false [3, 23] [58] 0 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [58] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 29] [58] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [58] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 45] [24] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 45] [58] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 46] [58] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 54] [58] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 6] [58] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 12] [24] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 12] [58] 0 1 (by decide))
  have Z6053 := (m.poolC false [5, 23] [24] 0 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [24] 1 0 (by decide))
  have Z6055 := (m.poolC false [5, 23] [58] 0 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [58] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 29] [58] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 33] [58] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [58] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 43] [24] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 43] [58] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 45] [58] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 46] [58] 0 1 (by decide))
  have Z6089 := (m.poolC false [5, 53] [24] 0 0 (by decide))
  have Z6091 := (m.poolC false [5, 53] [58] 0 0 (by decide))
  have Z6092 := (m.poolC false [5, 53] [58] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 54] [24] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 54] [58] 0 1 (by decide))
  have Z6101 := (m.poolC false [6, 9] [24] 0 0 (by decide))
  have Z6103 := (m.poolC false [6, 9] [58] 0 0 (by decide))
  have Z6105 := (m.poolC false [6, 12] [24] 0 0 (by decide))
  have Z6107 := (m.poolC false [6, 12] [58] 0 0 (by decide))
  have Z6113 := (m.poolC false [6, 17] [24] 0 0 (by decide))
  have Z6115 := (m.poolC false [6, 17] [58] 0 0 (by decide))
  have Z6121 := (m.poolC false [6, 23] [24] 0 0 (by decide))
  have Z6122 := (m.poolC false [6, 23] [24] 1 0 (by decide))
  have Z6123 := (m.poolC false [6, 23] [58] 0 0 (by decide))
  have Z6124 := (m.poolC false [6, 23] [58] 0 1 (by decide))
  have Z6148 := (m.poolC false [6, 45] [58] 0 1 (by decide))
  have Z6153 := (m.poolC false [6, 51] [24] 0 0 (by decide))
  have Z6155 := (m.poolC false [6, 51] [58] 0 0 (by decide))
  have Z6185 := (m.poolC false [9, 23] [24] 0 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [24] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 23] [58] 0 1 (by decide))
  have Z6192 := (m.poolC false [9, 29] [58] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 33] [24] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [58] 0 1 (by decide))
  have Z6206 := (m.poolC false [9, 43] [24] 1 0 (by decide))
  have Z6208 := (m.poolC false [9, 43] [58] 0 1 (by decide))
  have Z6245 := (m.poolC false [12, 23] [24] 0 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [24] 1 0 (by decide))
  have Z6248 := (m.poolC false [12, 23] [58] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 29] [58] 0 1 (by decide))
  have Z6254 := (m.poolC false [12, 33] [24] 1 0 (by decide))
  have Z6256 := (m.poolC false [12, 33] [58] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 34] [58] 0 1 (by decide))
  have Z6265 := (m.poolC false [12, 43] [24] 0 0 (by decide))
  have Z6272 := (m.poolC false [12, 45] [58] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 46] [58] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 53] [58] 0 1 (by decide))
  have Z6353 := (m.poolC false [17, 23] [24] 0 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [24] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 23] [58] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [24] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [58] 0 1 (by decide))
  have Z6449 := (m.poolC false [23, 29] [24] 0 0 (by decide))
  have Z6450 := (m.poolC false [23, 29] [24] 1 0 (by decide))
  have Z6451 := (m.poolC false [23, 29] [58] 0 0 (by decide))
  have Z6452 := (m.poolC false [23, 29] [58] 0 1 (by decide))
  have Z6453 := (m.poolC false [23, 33] [24] 0 0 (by decide))
  have Z6454 := (m.poolC false [23, 33] [24] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 33] [58] 0 1 (by decide))
  have Z6457 := (m.poolC false [23, 34] [24] 0 0 (by decide))
  have Z6458 := (m.poolC false [23, 34] [24] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 34] [58] 0 1 (by decide))
  have Z6465 := (m.poolC false [23, 43] [24] 0 0 (by decide))
  have Z6466 := (m.poolC false [23, 43] [24] 1 0 (by decide))
  have Z6467 := (m.poolC false [23, 43] [58] 0 0 (by decide))
  have Z6468 := (m.poolC false [23, 43] [58] 0 1 (by decide))
  have Z6469 := (m.poolC false [23, 45] [24] 0 0 (by decide))
  have Z6470 := (m.poolC false [23, 45] [24] 1 0 (by decide))
  have Z6472 := (m.poolC false [23, 45] [58] 0 1 (by decide))
  have Z6473 := (m.poolC false [23, 46] [24] 0 0 (by decide))
  have Z6474 := (m.poolC false [23, 46] [24] 1 0 (by decide))
  have Z6476 := (m.poolC false [23, 46] [58] 0 1 (by decide))
  have Z6477 := (m.poolC false [23, 51] [24] 0 0 (by decide))
  have Z6478 := (m.poolC false [23, 51] [24] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 51] [58] 0 1 (by decide))
  have Z6482 := (m.poolC false [23, 53] [24] 1 0 (by decide))
  have Z6484 := (m.poolC false [23, 53] [58] 0 1 (by decide))
  have Z6485 := (m.poolC false [23, 54] [24] 0 0 (by decide))
  have Z6486 := (m.poolC false [23, 54] [24] 1 0 (by decide))
  have Z6488 := (m.poolC false [23, 54] [58] 0 1 (by decide))
  have Z6489 := (m.poolC false [23, 63] [24] 0 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [24] 1 0 (by decide))
  have Z6491 := (m.poolC false [23, 63] [58] 0 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [58] 0 1 (by decide))
  have Z6496 := (m.poolC false [29, 33] [58] 0 1 (by decide))
  have Z6500 := (m.poolC false [29, 34] [58] 0 1 (by decide))
  have Z6508 := (m.poolC false [29, 43] [58] 0 1 (by decide))
  have Z6512 := (m.poolC false [29, 45] [58] 0 1 (by decide))
  have Z6516 := (m.poolC false [29, 46] [58] 0 1 (by decide))
  have Z6528 := (m.poolC false [29, 54] [58] 0 1 (by decide))
  have Z6542 := (m.poolC false [33, 43] [24] 1 0 (by decide))
  have Z6544 := (m.poolC false [33, 43] [58] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 51] [24] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 51] [58] 0 1 (by decide))
  have Z6573 := (m.poolC false [34, 43] [24] 0 0 (by decide))
  have Z6574 := (m.poolC false [34, 43] [24] 1 0 (by decide))
  have Z6576 := (m.poolC false [34, 43] [58] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 46] [58] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 53] [58] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 54] [58] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 63] [58] 0 1 (by decide))
  have Z6629 := (m.poolC false [43, 45] [24] 0 0 (by decide))
  have Z6630 := (m.poolC false [43, 45] [24] 1 0 (by decide))
  have Z6632 := (m.poolC false [43, 45] [58] 0 1 (by decide))
  have Z6636 := (m.poolC false [43, 46] [58] 0 1 (by decide))
  have Z6638 := (m.poolC false [43, 51] [24] 1 0 (by decide))
  have Z6640 := (m.poolC false [43, 51] [58] 0 1 (by decide))
  have Z6644 := (m.poolC false [43, 53] [58] 0 1 (by decide))
  have Z6648 := (m.poolC false [43, 54] [58] 0 1 (by decide))
  have Z6652 := (m.poolC false [43, 63] [58] 0 1 (by decide))
  have Z6676 := (m.poolC false [46, 51] [58] 0 1 (by decide))
  have Z6680 := (m.poolC false [46, 53] [58] 0 1 (by decide))
  have Z6684 := (m.poolC false [46, 54] [58] 0 1 (by decide))
  have Z6698 := (m.poolC false [51, 63] [24] 1 0 (by decide))
  have Z6700 := (m.poolC false [51, 63] [58] 0 1 (by decide))
  have Z6712 := (m.poolC false [54, 63] [58] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 43] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 45] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 29] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 45] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 53] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 46] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 45] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 45, 46] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 45, 54] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 45, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 46, 53] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 43] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 53] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 45, 54] [] 0 0 (by decide))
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
  have Z7036 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 53] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [6, 9, 54] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 12, 29] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 12, 43] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 12, 46] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 46] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 29, 43] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 43] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 45] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 46] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 45] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 43, 46] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 43, 53] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 43, 54] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 45, 51] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 45, 54] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 46, 51] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 46, 53] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 46, 54] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 12, 53] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 45, 54] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 29] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [12, 17, 43] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [12, 17, 53] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 51] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 53] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 23, 54] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 29, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 29, 34] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [12, 29, 43] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 29, 51] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [12, 29, 54] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 33, 54] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [12, 34, 43] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [12, 43, 53] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [12, 43, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 45, 51] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 45, 53] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 45, 54] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 46, 51] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 46, 53] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 46, 54] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 51, 53] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 46, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 29, 54] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 45, 54] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 46, 53] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 46, 54] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 54] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 51, 54] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 46, 54] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 45, 54] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 45, 46] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [43, 45, 53] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [43, 45, 54] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 45, 63] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [43, 46, 53] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [43, 46, 63] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [45, 46, 53] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [45, 46, 54] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [45, 51, 54] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [45, 54, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [46, 51, 53] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [46, 53, 54] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [46, 54, 63] [] 0 0 (by decide))
  intro h8 h24 h78 h80 h85 h88 h99 h104 h108 h120
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u85 := posOk (f:=f) (i:=85) ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mpr h85)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u99 := negOk (f:=f) (i:=99) (fun eq => h99 ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u1 := Z1
  have u65 := Z2
  have u72 := (R u8 Z353 8)
  have u16 := (R u80 Z777 80)
  have u21 := (R u85 Z1042 85)
  have u27 := Z1360
  have u91 := Z1361
  have u37 := Z1871
  have u101 := Z1872
  have u40 := (R u104 Z2011 104)
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u69 := (R u101 (R u85 (R u65 Z239 65) 85) 101)
  have good : Claims4 f s40681 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3306,Z7204,(R u1 Z3 1)⟩,⟨Z936,Z4384,Z936,Z936⟩,⟨Z1786,Z5473,Z1786,Z1786⟩,⟨Z2588,Z6721,Z2588,Z2588⟩⟩,⟨⟨Z177,Z3515,(R (R Z7363 u99 99) u108 108),Z177⟩,⟨Z1140,Z4676,Z1140,Z1140⟩,⟨(R u101 Z1998 101),Z5759,(R u101 Z1998 101),(R u101 Z1998 101)⟩,⟨Z2753,(R Z6864 u108 108),Z2753,Z2753⟩⟩,⟨⟨Z509,Z3746,(R (R (R Z7668 u24 24) u88 88) u108 108),Z509⟩,⟨(R u27 Z1395 27),(R Z5112 u78 78),(R u27 Z1395 27),(R u27 Z1395 27)⟩,⟨Z2231,Z6008,Z2231,Z2231⟩,⟨(R u121 Z2944 121),(R (R Z6976 u24 24) u88 88),(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨Z735,Z4080,(R Z7822 u108 108),Z735⟩,⟨Z1541,Z5310,Z1541,Z1541⟩,⟨Z2406,(R (R Z6454 u24 24) u88 88),Z2406,Z2406⟩,⟨Z3173,Z7063,Z3173,Z3173⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3351,(R Z7241 u108 108),(R u65 Z27 65)⟩,⟨Z999,Z4460,Z999,Z999⟩,⟨Z1860,Z5500,Z1860,Z1860⟩,⟨(R Z2644 u99 99),(R Z6755 u99 99),(R Z2644 u99 99),(R Z2644 u99 99)⟩⟩,⟨⟨Z272,Z3578,(R (R Z7501 u24 24) u88 88),Z272⟩,⟨Z1254,Z5018,Z1254,Z1254⟩,⟨(R u121 Z2102 121),Z5787,(R u121 Z2102 121),(R u121 Z2102 121)⟩,⟨(R u120 Z2793 120),Z6885,(R u120 Z2793 120),(R u120 Z2793 120)⟩⟩,⟨⟨(R u91 Z558 91),Z3786,(R (R Z7684 u24 24) u88 88),(R u91 Z558 91)⟩,⟨(R u91 Z1428 91),(R Z5151 u78 78),(R u91 Z1428 91),(R u91 Z1428 91)⟩,⟨Z2248,Z6084,Z2248,Z2248⟩,⟨(R u121 Z2976 121),Z6997,(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩,⟨⟨Z761,(R Z4148 u78 78),Z761,Z761⟩,⟨(R u27 Z1570 27),Z5370,(R u27 Z1570 27),(R u27 Z1570 27)⟩,⟨Z2447,(R (R Z6478 u24 24) u88 88),Z2447,Z2447⟩,⟨Z3200,(R (R Z7114 u24 24) u88 88),Z3200,Z3200⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3397,(R Z7275 u108 108),(R u65 Z62 65)⟩,⟨(R Z1036 u88 88),Z4528,(R Z1036 u88 88),(R Z1036 u88 88)⟩,⟨(R u101 Z1896 101),Z5618,(R u101 Z1896 101),(R u101 Z1896 101)⟩,⟨(R Z2672 u56 56),(R (R Z6794 u24 24) u88 88),(R Z2672 u56 56),(R Z2672 u56 56)⟩⟩,⟨⟨(R (R (R (R u8 Z378 8) u16 16) u24 24) u40 40),Z3620,(R Z7534 u99 99),(R (R (R (R u8 Z378 8) u16 16) u24 24) u40 40)⟩,⟨Z1347,(R Z5064 u78 78),Z1347,Z1347⟩,⟨Z2141,Z5814,Z2141,Z2141⟩,⟨(R u120 Z2837 120),(R Z6908 u99 99),(R u120 Z2837 120),(R u120 Z2837 120)⟩⟩,⟨⟨(R u80 Z603 80),Z3833,(R (R Z7734 u99 99) u108 108),(R u80 Z603 80)⟩,⟨(R u85 Z1493 85),(R Z5176 u78 78),(R u85 Z1493 85),(R u85 Z1493 85)⟩,⟨Z2329,Z6148,Z2329,Z2329⟩,⟨Z3052,Z7022,Z3052,Z3052⟩⟩,⟨⟨(R u1 Z840 1),Z4220,(R u1 Z840 1),(R u1 Z840 1)⟩,⟨(R Z1629 u16 16),Z5397,(R Z1629 u16 16),(R Z1629 u16 16)⟩,⟨(R u57 Z2499 57),Z6528,(R u57 Z2499 57),(R u57 Z2499 57)⟩,⟨Z3259,(R Z7139 u99 99),Z3259,Z3259⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3445,(R (R (R Z7334 u24 24) u88 88) u99 99),(R u65 Z115 65)⟩,⟨(R u85 (R Z1094 u69 69) 85),Z4600,(R u85 (R Z1094 u69 69) 85),(R u85 (R Z1094 u69 69) 85)⟩,⟨(R u101 Z1936 101),Z5696,(R u101 Z1936 101),(R u101 Z1936 101)⟩,⟨(R u120 Z2692 120),(R (R Z6828 u24 24) u88 88),(R u120 Z2692 120),(R u120 Z2692 120)⟩⟩,⟨⟨Z475,Z3666,(R (R (R Z7643 u24 24) u88 88) u99 99),Z475⟩,⟨(R u91 Z1378 91),(R Z5083 u78 78),(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨Z2181,Z5860,Z2181,Z2181⟩,⟨(R u57 Z2926 57),Z6929,(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨(R Z670 u69 69),Z3875,Z7767,(R Z670 u69 69)⟩,⟨Z1514,Z5214,Z1514,Z1514⟩,⟨Z2369,Z6256,Z2369,Z2369⟩,⟨(R u57 Z3118 57),(R (R Z7041 u24 24) u88 88),(R u57 Z3118 57),(R u57 Z3118 57)⟩⟩,⟨⟨Z909,Z4296,Z909,Z909⟩,⟨Z1712,Z5436,Z1712,Z1712⟩,⟨Z2560,(R Z6638 u108 108),Z2560,Z2560⟩,⟨(R Z3289 u56 56),Z7164,(R Z3289 u56 56),(R Z3289 u56 56)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),(R u120 Z3310 120),Z7212,(R u1 Z8 1)⟩,⟨(R u91 Z964 91),Z4400,(R u91 Z964 91),(R u91 Z964 91)⟩,⟨Z1820,Z5479,Z1820,Z1820⟩,⟨Z2592,Z6727,Z2592,Z2592⟩⟩,⟨⟨(R Z188 u72 72),Z3540,(R Z7378 u108 108),(R Z188 u72 72)⟩,⟨(R (R Z1169 u21 21) u24 24),Z4700,(R (R Z1169 u21 21) u24 24),(R (R Z1169 u21 21) u24 24)⟩,⟨(R u120 (R u104 Z2043 104) 120),Z5763,(R u120 (R u104 Z2043 104) 120),(R u120 (R u104 Z2043 104) 120)⟩,⟨(R Z2774 u56 56),Z6869,(R Z2774 u56 56),(R Z2774 u56 56)⟩⟩,⟨⟨(R u27 Z518 27),Z3752,(R (R (R Z7672 u24 24) u88 88) u108 108),(R u27 Z518 27)⟩,⟨(R u27 Z1399 27),(R Z5119 u78 78),(R u27 Z1399 27),(R u27 Z1399 27)⟩,⟨Z2235,Z6038,Z2235,Z2235⟩,⟨(R u57 Z2948 57),(R (R Z6980 u24 24) u88 88),(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨Z740,Z4096,Z7834,Z740⟩,⟨(R Z1549 u78 78),Z5321,(R Z1549 u78 78),(R Z1549 u78 78)⟩,⟨Z2418,(R (R (R Z6460 u24 24) u88 88) u99 99),Z2418,Z2418⟩,⟨Z3181,Z7085,Z3181,Z3181⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3359,Z7251,(R (R u65 Z34 65) u69 69)⟩,⟨(R Z1011 u24 24),Z4476,(R Z1011 u24 24),(R Z1011 u24 24)⟩,⟨(R u37 Z1875 37),Z5508,(R u37 Z1875 37),(R u37 Z1875 37)⟩,⟨Z2649,Z6760,Z2649,Z2649⟩⟩,⟨⟨(R (R (R Z297 u69 69) u72 72) u78 78),Z3593,(R (R Z7506 u24 24) u88 88),(R (R (R Z297 u69 69) u72 72) u78 78)⟩,⟨(R u57 (R u27 Z1270 27) 57),Z5026,(R u57 (R u27 Z1270 27) 57),(R u57 (R u27 Z1270 27) 57)⟩,⟨Z2117,Z5791,Z2117,Z2117⟩,⟨Z2806,Z6891,Z2806,Z2806⟩⟩,⟨⟨Z580,Z3810,(R Z7688 u99 99),Z580⟩,⟨Z1457,(R Z5156 u78 78),Z1457,Z1457⟩,⟨(R u37 Z2285 37),Z6094,(R u37 Z2285 37),(R u37 Z2285 37)⟩,⟨(R u121 Z2980 121),(R (R Z7002 u99 99) u108 108),(R u121 Z2980 121),(R u121 Z2980 121)⟩⟩,⟨⟨Z776,(R Z4164 u78 78),Z776,Z776⟩,⟨(R u91 Z1584 91),Z5379,(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨(R (R Z2460 u16 16) u40 40),(R (R Z6485 u24 24) u88 88),(R (R Z2460 u16 16) u40 40),(R (R Z2460 u16 16) u40 40)⟩,⟨Z3204,Z7118,Z3204,Z3204⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3415,Z7281,(R u65 Z66 65)⟩,⟨(R Z1040 u88 88),Z4548,(R Z1040 u88 88),(R Z1040 u88 88)⟩,⟨(R u101 (R Z1904 u69 69) 101),Z5641,(R u101 (R Z1904 u69 69) 101),(R u101 (R Z1904 u69 69) 101)⟩,⟨Z2677,Z6801,Z2677,Z2677⟩⟩,⟨⟨(R u1 Z411 1),Z3637,(R Z7549 u108 108),(R u1 Z411 1)⟩,⟨Z1353,(R Z5070 u78 78),Z1353,Z1353⟩,⟨Z2160,Z5820,Z2160,Z2160⟩,⟨Z2858,Z6913,Z2858,Z2858⟩⟩,⟨⟨Z618,Z3854,(R Z7740 u99 99),Z618⟩,⟨Z1502,(R Z5181 u78 78),Z1502,Z1502⟩,⟨Z2342,(R (R Z6186 u24 24) u88 88),Z2342,Z2342⟩,⟨Z3075,Z7026,Z3075,Z3075⟩⟩,⟨⟨(R u65 Z866 65),Z4244,(R u65 Z866 65),(R u65 Z866 65)⟩,⟨(R u80 Z1635 80),Z5402,(R u80 Z1635 80),(R u80 Z1635 80)⟩,⟨(R u121 Z2529 121),Z6556,(R u121 Z2529 121),(R u121 Z2529 121)⟩,⟨Z3264,(R Z7144 u99 99),Z3264,Z3264⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3452,(R (R Z7339 u24 24) u88 88),(R u65 Z126 65)⟩,⟨Z1114,Z4620,Z1114,Z1114⟩,⟨(R u101 Z1940 101),Z5716,(R u101 Z1940 101),(R u101 Z1940 101)⟩,⟨(R u37 Z2703 37),Z6835,(R u37 Z2703 37),(R u37 Z2703 37)⟩⟩,⟨⟨Z483,Z3708,(R (R Z7648 u24 24) u88 88),Z483⟩,⟨(R u91 Z1382 91),(R Z5089 u78 78),(R u91 Z1382 91),(R u91 Z1382 91)⟩,⟨Z2195,(R (R Z5906 u24 24) u88 88),Z2195,Z2195⟩,⟨(R u121 Z2932 121),Z6949,(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨Z679,Z3880,(R (R Z7779 u99 99) u108 108),Z679⟩,⟨Z1519,Z5268,Z1519,Z1519⟩,⟨(R Z2379 u78 78),Z6276,(R Z2379 u78 78),(R Z2379 u78 78)⟩,⟨(R u121 Z3138 121),Z7047,(R u121 Z3138 121),(R u121 Z3138 121)⟩⟩,⟨⟨Z922,Z4320,Z922,Z922⟩,⟨Z1735,Z5448,Z1735,Z1735⟩,⟨Z2573,(R Z6652 u108 108),Z2573,Z2573⟩,⟨Z3293,(R (R Z7176 u24 24) u88 88),Z3293,Z3293⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3321,(R (R (R Z7231 u24 24) u88 88) u108 108),(R u1 Z16 1)⟩,⟨(R u91 Z973 91),Z4424,(R u91 Z973 91),(R u91 Z973 91)⟩,⟨Z1827,Z5487,Z1827,Z1827⟩,⟨Z2600,Z6731,Z2600,Z2600⟩⟩,⟨⟨(R Z192 u72 72),Z3566,Z7383,(R Z192 u72 72)⟩,⟨(R u85 Z1186 85),Z4728,(R u85 Z1186 85),(R u85 Z1186 85)⟩,⟨(R u120 (R u104 Z2054 104) 120),Z5771,(R u120 (R u104 Z2054 104) 120),(R u120 (R u104 Z2054 104) 120)⟩,⟨Z2778,Z6875,Z2778,Z2778⟩⟩,⟨⟨(R u91 Z541 91),Z3757,(R (R Z7676 u24 24) u88 88),(R u91 Z541 91)⟩,⟨(R u27 Z1404 27),(R Z5131 u78 78),(R u27 Z1404 27),(R u27 Z1404 27)⟩,⟨Z2239,(R (R Z6055 u24 24) u88 88),Z2239,Z2239⟩,⟨(R u57 Z2952 57),(R Z6985 u108 108),(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨(R u80 Z752 80),Z4116,Z7842,(R u80 Z752 80)⟩,⟨Z1553,Z5337,Z1553,Z1553⟩,⟨Z2431,(R (R (R Z6468 u24 24) u88 88) u108 108),Z2431,Z2431⟩,⟨Z3188,Z7091,Z3188,Z3188⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3376,Z7256,(R u1 Z38 1)⟩,⟨(R Z1015 u24 24),Z4492,(R Z1015 u24 24),(R Z1015 u24 24)⟩,⟨(R u37 Z1885 37),Z5556,(R u37 Z1885 37),(R u37 Z1885 37)⟩,⟨Z2656,Z6768,Z2656,Z2656⟩⟩,⟨⟨Z326,Z3602,(R (R Z7510 u24 24) u88 88),Z326⟩,⟨(R u121 (R u91 Z1296 91) 121),Z5033,(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,⟨Z2128,Z5796,Z2128,Z2128⟩,⟨(R Z2827 u56 56),Z6896,(R Z2827 u56 56),(R Z2827 u56 56)⟩⟩,⟨⟨(R Z588 u16 16),Z3816,Z7695,(R Z588 u16 16)⟩,⟨(R Z1473 u21 21),(R Z5162 u78 78),(R Z1473 u21 21),(R Z1473 u21 21)⟩,⟨(R u101 Z2310 101),Z6105,(R u101 Z2310 101),(R u101 Z2310 101)⟩,⟨(R u57 (R u27 Z3003 27) 57),(R Z7006 u99 99),(R u57 (R u27 Z3003 27) 57),(R u57 (R u27 Z3003 27) 57)⟩⟩,⟨⟨(R u80 Z822 80),(R Z4184 u78 78),(R u80 Z822 80),(R u80 Z822 80)⟩,⟨(R u91 Z1591 91),Z5384,(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨(R u80 Z2465 80),(R (R Z6490 u24 24) u88 88),(R u80 Z2465 80),(R u80 Z2465 80)⟩,⟨Z3208,(R Z7130 u108 108),Z3208,Z3208⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3432,Z7288,(R u65 Z70 65)⟩,⟨(R u85 Z1072 85),Z4564,(R u85 Z1072 85),(R u85 Z1072 85)⟩,⟨(R u37 Z1912 37),Z5673,(R u37 Z1912 37),(R u37 Z1912 37)⟩,⟨Z2682,(R (R Z6819 u24 24) u88 88),Z2682,Z2682⟩⟩,⟨⟨(R u65 Z437 65),Z3644,(R (R (R Z7634 u24 24) u88 88) u99 99),(R u65 Z437 65)⟩,⟨Z1357,(R Z5074 u78 78),Z1357,Z1357⟩,⟨(R Z2164 u108 108),Z5835,(R Z2164 u108 108),(R Z2164 u108 108)⟩,⟨(R u120 (R u104 Z2897 104) 120),(R (R Z6920 u24 24) u88 88),(R u120 (R u104 Z2897 104) 120),(R u120 (R u104 Z2897 104) 120)⟩⟩,⟨⟨Z642,Z3861,(R Z7752 u108 108),Z642⟩,⟨Z1506,(R Z5186 u78 78),Z1506,Z1506⟩,⟨Z2351,Z6196,Z2351,Z2351⟩,⟨Z3100,Z7030,Z3100,Z3100⟩⟩,⟨⟨Z885,Z4260,Z885,Z885⟩,⟨(R u80 Z1651 80),Z5409,(R u80 Z1651 80),(R u80 Z1651 80)⟩,⟨Z2544,(R Z6584 u99 99),Z2544,Z2544⟩,⟨Z3270,(R Z7155 u108 108),Z3270,Z3270⟩⟩⟩,⟨⟨⟨(R u8 Z147 8),Z3465,Z7343,(R u8 Z147 8)⟩,⟨(R u85 Z1126 85),Z4640,(R u85 Z1126 85),(R u85 Z1126 85)⟩,⟨(R u37 Z1970 37),Z5736,(R u37 Z1970 37),(R u37 Z1970 37)⟩,⟨(R u101 Z2732 101),Z6844,(R u101 Z2732 101),(R u101 Z2732 101)⟩⟩,⟨⟨Z489,Z3721,(R (R (R (R Z7653 u24 24) u88 88) u99 99) u108 108),Z489⟩,⟨(R u91 Z1387 91),(R Z5093 u78 78),(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨(R (R Z2221 u99 99) u108 108),Z5964,(R (R Z2221 u99 99) u108 108),(R (R Z2221 u99 99) u108 108)⟩,⟨(R u121 Z2936 121),Z6955,(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨Z689,Z3886,(R Z7791 u99 99),Z689⟩,⟨Z1527,Z5274,Z1527,Z1527⟩,⟨Z2385,(R (R Z6356 u24 24) u88 88),Z2385,Z2385⟩,⟨(R u121 Z3149 121),Z7051,(R u121 Z3149 121),(R u121 Z3149 121)⟩⟩,⟨⟨Z928,Z4344,Z928,Z928⟩,⟨Z1752,Z5464,Z1752,Z1752⟩,⟨Z2580,Z6698,Z2580,Z2580⟩,⟨(R u120 Z3298 120),(R Z7181 u108 108),(R u120 Z3298 120),(R u120 Z3298 120)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3327,(R (R Z7235 u24 24) u88 88),(R u65 Z22 65)⟩,⟨(R u91 Z982 91),Z4440,(R u91 Z982 91),(R u91 Z982 91)⟩,⟨Z1834,Z5493,Z1834,Z1834⟩,⟨Z2619,Z6748,Z2619,Z2619⟩⟩,⟨⟨(R u37 (R u1 Z212 1) 37),Z3572,Z7388,(R u37 (R u1 Z212 1) 37)⟩,⟨(R u85 Z1190 85),Z4958,(R u85 Z1190 85),(R u85 Z1190 85)⟩,⟨Z2086,Z5778,Z2086,Z2086⟩,⟨Z2784,Z6881,Z2784,Z2784⟩⟩,⟨⟨(R u91 Z550 91),Z3764,(R (R Z7680 u24 24) u88 88),(R u91 Z550 91)⟩,⟨(R u91 Z1424 91),(R Z5137 u78 78),(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨Z2243,(R Z6068 u99 99),Z2243,Z2243⟩,⟨(R u57 Z2956 57),(R Z6992 u99 99),(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨(R u80 Z757 80),(R Z4132 u78 78),Z7848,(R u80 Z757 80)⟩,⟨(R u27 Z1560 27),Z5355,(R u27 Z1560 27),(R u27 Z1560 27)⟩,⟨Z2435,(R (R Z6473 u24 24) u88 88),Z2435,Z2435⟩,⟨Z3196,(R (R (R Z7109 u24 24) u88 88) u99 99),Z3196,Z3196⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3390,(R Z7263 u99 99),(R u1 Z42 1)⟩,⟨Z1029,Z4512,Z1029,Z1029⟩,⟨(R u101 Z1891 101),Z5608,(R u101 Z1891 101),(R u101 Z1891 101)⟩,⟨Z2663,Z6774,Z2663,Z2663⟩⟩,⟨⟨(R (R Z350 u69 69) u72 72),Z3615,Z7525,(R (R Z350 u69 69) u72 72)⟩,⟨Z1330,Z5048,Z1330,Z1330⟩,⟨Z2133,Z5801,Z2133,Z2133⟩,⟨Z2832,Z6903,Z2832,Z2832⟩⟩,⟨⟨(R u80 Z592 80),Z3821,(R Z7703 u99 99),(R u80 Z592 80)⟩,⟨(R u85 Z1481 85),(R Z5171 u78 78),(R u85 Z1481 85),(R u85 Z1481 85)⟩,⟨(R u101 Z2317 101),(R (R Z6121 u24 24) u88 88),(R u101 Z2317 101),(R u101 Z2317 101)⟩,⟨(R u121 (R u91 Z3029 91) 121),(R Z7017 u108 108),(R u121 (R u91 Z3029 91) 121),(R u121 (R u91 Z3029 91) 121)⟩⟩,⟨⟨(R u80 (R Z828 u72 72) 80),Z4204,(R u80 (R Z828 u72 72) 80),(R u80 (R Z828 u72 72) 80)⟩,⟨(R u91 Z1598 91),Z5391,(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨(R u104 (R u80 Z2476 80) 104),(R Z6500 u99 99),(R u104 (R u80 Z2476 80) 104),(R u104 (R u80 Z2476 80) 104)⟩,⟨Z3219,Z7134,Z3219,Z3219⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3437,(R Z7313 u108 108),(R u1 Z92 1)⟩,⟨(R u85 (R Z1089 u69 69) 85),Z4584,(R u85 (R Z1089 u69 69) 85),(R u85 (R Z1089 u69 69) 85)⟩,⟨(R u104 (R u101 Z1932 101) 104),Z5678,(R u104 (R u101 Z1932 101) 104),(R u104 (R u101 Z1932 101) 104)⟩,⟨Z2687,(R (R Z6824 u24 24) u88 88),Z2687,Z2687⟩⟩,⟨⟨Z455,Z3651,(R (R Z7639 u24 24) u88 88),Z455⟩,⟨(R u27 Z1365 27),(R Z5079 u78 78),(R u27 Z1365 27),(R u27 Z1365 27)⟩,⟨Z2168,Z5850,Z2168,Z2168⟩,⟨(R u57 Z2915 57),(R Z6925 u108 108),(R u57 Z2915 57),(R u57 Z2915 57)⟩⟩,⟨⟨(R (R Z665 u69 69) u78 78),Z3866,Z7756,(R (R Z665 u69 69) u78 78)⟩,⟨Z1510,Z5199,Z1510,Z1510⟩,⟨Z2355,(R (R Z6246 u24 24) u88 88),Z2355,Z2355⟩,⟨Z3105,Z7034,Z3105,Z3105⟩⟩,⟨⟨Z898,Z4280,Z898,Z898⟩,⟨(R u37 (R u1 Z1677 1) 37),Z5417,(R u37 (R u1 Z1677 1) 37),(R u37 (R u1 Z1677 1) 37)⟩,⟨Z2553,(R Z6629 u108 108),Z2553,Z2553⟩,⟨Z3277,Z7159,Z3277,Z3277⟩⟩⟩,⟨⟨⟨Z161,Z3508,Z7349,Z161⟩,⟨(R u85 Z1130 85),Z4656,(R u85 Z1130 85),(R u85 Z1130 85)⟩,⟨(R u37 Z1974 37),Z5754,(R u37 Z1974 37),(R u37 Z1974 37)⟩,⟨(R u101 Z2740 101),(R Z6852 u99 99),(R u101 Z2740 101),(R u101 Z2740 101)⟩⟩,⟨⟨Z505,Z3729,(R (R (R Z7657 u24 24) u88 88) u99 99),Z505⟩,⟨(R u91 Z1391 91),(R Z5100 u78 78),(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨Z2227,(R (R Z5984 u24 24) u88 88),Z2227,Z2227⟩,⟨(R u121 Z2940 121),(R (R Z6971 u24 24) u88 88),(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨(R Z694 u16 16),Z4060,(R Z7818 u108 108),(R Z694 u16 16)⟩,⟨Z1533,Z5282,Z1533,Z1533⟩,⟨Z2392,(R (R Z6450 u24 24) u88 88),Z2392,Z2392⟩,⟨Z3160,Z7058,Z3160,Z3160⟩⟩,⟨⟨Z932,Z4364,Z932,Z932⟩,⟨Z1761,Z5468,Z1761,Z1761⟩,⟨Z2584,Z6714,Z2584,Z2584⟩,⟨Z3302,Z7185,Z3302,Z3302⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R u120 Z3307 120),Z7205,(R u1 Z4 1)⟩,⟨(R u27 Z941 27),Z4388,(R u27 Z941 27),(R u27 Z941 27)⟩,⟨Z1787,Z5474,Z1787,Z1787⟩,⟨Z2589,(R Z6722 u99 99),Z2589,Z2589⟩⟩,⟨⟨Z181,Z3531,(R Z7365 u99 99),Z181⟩,⟨Z1141,Z4684,Z1141,Z1141⟩,⟨(R u101 Z1999 101),Z5760,(R u101 Z1999 101),(R u101 Z1999 101)⟩,⟨Z2760,(R Z6865 u108 108),Z2760,Z2760⟩⟩,⟨⟨(R Z510 u78 78),Z3747,(R (R (R Z7669 u24 24) u88 88) u108 108),(R Z510 u78 78)⟩,⟨(R u27 Z1396 27),(R Z5113 u78 78),(R u27 Z1396 27),(R u27 Z1396 27)⟩,⟨Z2232,Z6012,Z2232,Z2232⟩,⟨(R u121 Z2945 121),(R (R Z6977 u24 24) u88 88),(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨Z737,Z4084,(R Z7824 u108 108),Z737⟩,⟨Z1544,Z5317,Z1544,Z1544⟩,⟨Z2407,(R (R Z6456 u24 24) u88 88),Z2407,Z2407⟩,⟨Z3174,Z7064,Z3174,Z3174⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3352,Z7242,(R u65 Z31 65)⟩,⟨Z1004,Z4464,Z1004,Z1004⟩,⟨(R u104 Z1863 104),Z5502,(R u104 Z1863 104),(R u104 Z1863 104)⟩,⟨(R Z2645 u99 99),(R Z6757 u108 108),(R Z2645 u99 99),(R Z2645 u99 99)⟩⟩,⟨⟨(R (R (R Z294 u69 69) u72 72) u78 78),Z3579,(R (R Z7502 u24 24) u88 88),(R (R (R Z294 u69 69) u72 72) u78 78)⟩,⟨(R u57 (R u27 Z1258 27) 57),Z5020,(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,⟨(R u121 Z2106 121),Z5788,(R u121 Z2106 121),(R u121 Z2106 121)⟩,⟨(R u120 Z2794 120),Z6887,(R u120 Z2794 120),(R u120 Z2794 120)⟩⟩,⟨⟨Z560,Z3789,(R (R Z7685 u24 24) u88 88),Z560⟩,⟨(R u91 Z1429 91),(R Z5152 u78 78),(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨Z2249,Z6089,Z2249,Z2249⟩,⟨(R u121 Z2977 121),Z6998,(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨Z765,(R Z4152 u78 78),Z765,Z765⟩,⟨(R u27 Z1571 27),Z5373,(R u27 Z1571 27),(R u27 Z1571 27)⟩,⟨(R (R Z2457 u16 16) u40 40),(R (R Z6480 u24 24) u88 88),(R (R Z2457 u16 16) u40 40),(R (R Z2457 u16 16) u40 40)⟩,⟨Z3201,(R (R Z7115 u24 24) u88 88),Z3201,Z3201⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3399,(R Z7277 u108 108),(R u65 Z63 65)⟩,⟨(R Z1037 u88 88),Z4532,(R Z1037 u88 88),(R Z1037 u88 88)⟩,⟨(R u101 Z1898 101),Z5623,(R u101 Z1898 101),(R u101 Z1898 101)⟩,⟨(R Z2673 u56 56),(R Z6797 u99 99),(R Z2673 u56 56),(R Z2673 u56 56)⟩⟩,⟨⟨(R (R (R (R u8 Z379 8) u16 16) u24 24) u40 40),Z3632,(R Z7537 u99 99),(R (R (R (R u8 Z379 8) u16 16) u24 24) u40 40)⟩,⟨Z1350,(R Z5065 u78 78),Z1350,Z1350⟩,⟨Z2148,Z5816,Z2148,Z2148⟩,⟨(R u120 Z2839 120),(R Z6910 u108 108),(R u120 Z2839 120),(R u120 Z2839 120)⟩⟩,⟨⟨Z605,Z3835,(R Z7735 u99 99),Z605⟩,⟨Z1496,(R Z5177 u78 78),Z1496,Z1496⟩,⟨Z2335,Z6153,Z2335,Z2335⟩,⟨Z3069,Z7023,Z3069,Z3069⟩⟩,⟨⟨(R Z852 u21 21),Z4224,(R Z852 u21 21),(R Z852 u21 21)⟩,⟨(R (R Z1630 u16 16) u24 24),Z5398,(R (R Z1630 u16 16) u24 24),(R (R Z1630 u16 16) u24 24)⟩,⟨(R u121 Z2516 121),(R Z6542 u108 108),(R u121 Z2516 121),(R u121 Z2516 121)⟩,⟨Z3260,(R Z7140 u99 99),Z3260,Z3260⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3446,(R (R (R Z7336 u24 24) u88 88) u108 108),(R u65 Z116 65)⟩,⟨Z1095,Z4604,Z1095,Z1095⟩,⟨(R u101 Z1937 101),Z5699,(R u101 Z1937 101),(R u101 Z1937 101)⟩,⟨Z2693,(R Z6830 u99 99),Z2693,Z2693⟩⟩,⟨⟨Z478,Z3668,(R (R (R Z7645 u24 24) u88 88) u108 108),Z478⟩,⟨(R u91 Z1379 91),(R Z5085 u78 78),(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨Z2188,Z5861,Z2188,Z2188⟩,⟨(R u57 Z2929 57),Z6930,(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨Z676,Z3876,Z7768,Z676⟩,⟨Z1515,Z5215,Z1515,Z1515⟩,⟨Z2376,(R Z6260 u99 99),Z2376,Z2376⟩,⟨(R u121 Z3132 121),Z7042,(R u121 Z3132 121),(R u121 Z3132 121)⟩⟩,⟨⟨Z911,Z4304,Z911,Z911⟩,⟨Z1726,Z5443,Z1726,Z1726⟩,⟨Z2563,(R Z6640 u108 108),Z2563,Z2563⟩,⟨(R Z3290 u56 56),Z7165,(R Z3290 u56 56),(R Z3290 u56 56)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3313,(R (R Z7227 u24 24) u88 88),(R u1 Z9 1)⟩,⟨(R u91 Z967 91),Z4412,(R u91 Z967 91),(R u91 Z967 91)⟩,⟨Z1821,Z5481,Z1821,Z1821⟩,⟨Z2593,Z6728,Z2593,Z2593⟩⟩,⟨⟨(R Z189 u72 72),Z3542,(R Z7379 u108 108),(R Z189 u72 72)⟩,⟨(R (R Z1172 u21 21) u24 24),Z4704,(R (R Z1172 u21 21) u24 24),(R (R Z1172 u21 21) u24 24)⟩,⟨(R u120 (R u104 Z2045 104) 120),Z5765,(R u120 (R u104 Z2045 104) 120),(R u120 (R u104 Z2045 104) 120)⟩,⟨(R Z2775 u56 56),Z6872,(R Z2775 u56 56),(R Z2775 u56 56)⟩⟩,⟨⟨(R u27 Z522 27),Z3753,(R (R Z7673 u24 24) u88 88),(R u27 Z522 27)⟩,⟨(R u27 Z1400 27),(R Z5127 u78 78),(R u27 Z1400 27),(R u27 Z1400 27)⟩,⟨Z2236,Z6040,Z2236,Z2236⟩,⟨(R u57 Z2949 57),(R (R Z6981 u24 24) u88 88),(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩,⟨⟨(R Z747 u16 16),Z4100,Z7835,(R Z747 u16 16)⟩,⟨(R Z1550 u78 78),Z5324,(R Z1550 u78 78),(R Z1550 u78 78)⟩,⟨Z2427,(R (R (R Z6465 u24 24) u88 88) u108 108),Z2427,Z2427⟩,⟨Z3183,(R Z7086 u99 99),Z3183,Z3183⟩⟩⟩,⟨⟨⟨Z35,Z3372,Z7252,Z35⟩,⟨(R Z1012 u24 24),Z4480,(R Z1012 u24 24),(R Z1012 u24 24)⟩,⟨(R u37 Z1876 37),Z5543,(R u37 Z1876 37),(R u37 Z1876 37)⟩,⟨Z2650,Z6761,Z2650,Z2650⟩⟩,⟨⟨(R (R Z298 u69 69) u78 78),Z3595,(R (R Z7507 u24 24) u88 88),(R (R Z298 u69 69) u78 78)⟩,⟨(R u121 (R u91 Z1284 91) 121),Z5029,(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,⟨Z2118,Z5793,Z2118,Z2118⟩,⟨Z2817,(R Z6892 u99 99),Z2817,Z2817⟩⟩,⟨⟨Z581,Z3811,(R Z7690 u108 108),Z581⟩,⟨(R Z1468 u21 21),(R Z5158 u78 78),(R Z1468 u21 21),(R Z1468 u21 21)⟩,⟨(R u37 Z2291 37),Z6096,(R u37 Z2291 37),(R u37 Z2291 37)⟩,⟨(R u121 Z2981 121),(R Z7003 u99 99),(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨(R u80 Z809 80),(R Z4168 u78 78),(R u80 Z809 80),(R u80 Z809 80)⟩,⟨(R u91 Z1585 91),Z5381,(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨(R (R Z2461 u16 16) u40 40),(R (R Z6486 u24 24) u88 88),(R (R Z2461 u16 16) u40 40),(R (R Z2461 u16 16) u40 40)⟩,⟨Z3205,(R Z7121 u108 108),Z3205,Z3205⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3417,Z7282,(R u65 Z67 65)⟩,⟨(R Z1041 u88 88),Z4552,(R Z1041 u88 88),(R Z1041 u88 88)⟩,⟨Z1905,Z5644,Z1905,Z1905⟩,⟨(R u120 Z2678 120),Z6803,(R u120 Z2678 120),(R u120 Z2678 120)⟩⟩,⟨⟨(R u1 Z417 1),Z3639,Z7554,(R u1 Z417 1)⟩,⟨Z1354,(R Z5071 u78 78),Z1354,Z1354⟩,⟨Z2161,Z5821,Z2161,Z2161⟩,⟨(R u120 (R u104 Z2888 104) 120),Z6914,(R u120 (R u104 Z2888 104) 120),(R u120 (R u104 Z2888 104) 120)⟩⟩,⟨⟨Z621,Z3858,(R Z7748 u108 108),Z621⟩,⟨Z1503,(R Z5182 u78 78),Z1503,Z1503⟩,⟨Z2345,(R (R Z6188 u24 24) u88 88),Z2345,Z2345⟩,⟨Z3076,Z7027,Z3076,Z3076⟩⟩,⟨⟨(R u85 (R u65 Z868 65) 85),Z4248,(R u85 (R u65 Z868 65) 85),(R u85 (R u65 Z868 65) 85)⟩,⟨(R u80 Z1642 80),Z5403,(R u80 Z1642 80),(R u80 Z1642 80)⟩,⟨Z2537,(R (R Z6573 u99 99) u108 108),Z2537,Z2537⟩,⟨Z3265,(R Z7152 u108 108),Z3265,Z3265⟩⟩⟩,⟨⟨⟨(R Z139 u99 99),Z3456,(R (R Z7340 u24 24) u88 88),(R Z139 u99 99)⟩,⟨Z1115,Z4624,Z1115,Z1115⟩,⟨(R u101 Z1941 101),Z5725,(R u101 Z1941 101),(R u101 Z1941 101)⟩,⟨(R u37 Z2706 37),Z6837,(R u37 Z2706 37),(R u37 Z2706 37)⟩⟩,⟨⟨Z484,Z3713,(R (R Z7649 u24 24) u88 88),Z484⟩,⟨(R u91 Z1383 91),(R Z5090 u78 78),(R u91 Z1383 91),(R u91 Z1383 91)⟩,⟨(R (R Z2217 u99 99) u108 108),Z5942,(R (R Z2217 u99 99) u108 108),(R (R Z2217 u99 99) u108 108)⟩,⟨(R u121 Z2933 121),(R Z6952 u108 108),(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨Z680,Z3881,(R Z7783 u99 99),Z680⟩,⟨Z1520,Z5269,Z1520,Z1520⟩,⟨(R Z2380 u78 78),Z6284,(R Z2380 u78 78),(R Z2380 u78 78)⟩,⟨(R u121 Z3142 121),Z7048,(R u121 Z3142 121),(R u121 Z3142 121)⟩⟩,⟨⟨Z923,Z4324,Z923,Z923⟩,⟨Z1736,Z5461,Z1736,Z1736⟩,⟨Z2574,Z6676,Z2574,Z2574⟩,⟨Z3294,Z7177,Z3294,Z3294⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3322,(R (R Z7232 u24 24) u88 88),(R u1 Z18 1)⟩,⟨(R u91 Z977 91),Z4428,(R u91 Z977 91),(R u91 Z977 91)⟩,⟨Z1828,Z5488,Z1828,Z1828⟩,⟨Z2604,(R (R Z6736 u24 24) u88 88),Z2604,Z2604⟩⟩,⟨⟨(R Z193 u72 72),Z3568,Z7384,(R Z193 u72 72)⟩,⟨(R u85 Z1187 85),Z4731,(R u85 Z1187 85),(R u85 Z1187 85)⟩,⟨(R u104 (R Z2059 u72 72) 104),Z5773,(R u104 (R Z2059 u72 72) 104),(R u104 (R Z2059 u72 72) 104)⟩,⟨(R Z2779 u56 56),Z6876,(R Z2779 u56 56),(R Z2779 u56 56)⟩⟩,⟨⟨(R u91 Z544 91),Z3760,(R (R Z7677 u24 24) u88 88),(R u91 Z544 91)⟩,⟨(R u91 Z1421 91),(R Z5132 u78 78),(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨Z2240,(R (R Z6056 u24 24) u88 88),Z2240,Z2240⟩,⟨(R u57 Z2953 57),Z6986,(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨(R u80 Z753 80),Z4120,Z7843,(R u80 Z753 80)⟩,⟨(R u27 Z1554 27),Z5346,(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨Z2432,(R (R Z6469 u24 24) u88 88),Z2432,Z2432⟩,⟨Z3192,Z7092,Z3192,Z3192⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3378,(R (R Z7258 u99 99) u108 108),(R u1 Z39 1)⟩,⟨Z1018,Z4496,Z1018,Z1018⟩,⟨(R u37 Z1888 37),Z5587,(R u37 Z1888 37),(R u37 Z1888 37)⟩,⟨Z2657,(R Z6770 u99 99),Z2657,Z2657⟩⟩,⟨⟨(R (R Z347 u69 69) u72 72),Z3603,(R (R Z7511 u24 24) u88 88),(R (R Z347 u69 69) u72 72)⟩,⟨Z1307,Z5037,Z1307,Z1307⟩,⟨Z2129,Z5797,Z2129,Z2129⟩,⟨(R Z2829 u56 56),Z6898,(R Z2829 u56 56),(R Z2829 u56 56)⟩⟩,⟨⟨Z589,Z3817,Z7696,Z589⟩,⟨(R u85 Z1475 85),(R Z5163 u78 78),(R u85 Z1475 85),(R u85 Z1475 85)⟩,⟨(R u101 Z2311 101),Z6107,(R u101 Z2311 101),(R u101 Z2311 101)⟩,⟨(R u57 (R u27 Z3012 27) 57),(R Z7007 u99 99),(R u57 (R u27 Z3012 27) 57),(R u57 (R u27 Z3012 27) 57)⟩⟩,⟨⟨(R u80 (R (R Z824 u72 72) u78 78) 80),(R Z4188 u78 78),(R u80 (R (R Z824 u72 72) u78 78) 80),(R u80 (R (R Z824 u72 72) u78 78) 80)⟩,⟨(R u91 Z1592 91),Z5387,(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨(R u104 (R u80 Z2470 80) 104),(R (R Z6491 u24 24) u88 88),(R u104 (R u80 Z2470 80) 104),(R u104 (R u80 Z2470 80) 104)⟩,⟨Z3209,Z7131,Z3209,Z3209⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3433,(R (R Z7308 u24 24) u88 88),(R u65 Z71 65)⟩,⟨(R u85 Z1077 85),Z4568,(R u85 Z1077 85),(R u85 Z1077 85)⟩,⟨(R u37 Z1913 37),Z5674,(R u37 Z1913 37),(R u37 Z1913 37)⟩,⟨(R u120 Z2684 120),(R (R (R Z6820 u24 24) u88 88) u99 99),(R u120 Z2684 120),(R u120 Z2684 120)⟩⟩,⟨⟨(R u65 Z441 65),Z3645,(R (R (R Z7636 u24 24) u88 88) u108 108),(R u65 Z441 65)⟩,⟨Z1358,(R Z5076 u78 78),Z1358,Z1358⟩,⟨(R Z2165 u108 108),Z5840,(R Z2165 u108 108),(R Z2165 u108 108)⟩,⟨(R u120 (R u104 Z2899 104) 120),Z6921,(R u120 (R u104 Z2899 104) 120),(R u120 (R u104 Z2899 104) 120)⟩⟩,⟨⟨Z643,Z3862,(R Z7753 u108 108),Z643⟩,⟨Z1507,(R Z5190 u78 78),Z1507,Z1507⟩,⟨Z2352,(R Z6206 u108 108),Z2352,Z2352⟩,⟨(R Z3101 u108 108),Z7031,(R Z3101 u108 108),(R Z3101 u108 108)⟩⟩,⟨⟨Z887,Z4264,Z887,Z887⟩,⟨(R Z1654 u88 88),Z5411,(R Z1654 u88 88),(R Z1654 u88 88)⟩,⟨Z2547,(R Z6592 u99 99),Z2547,Z2547⟩,⟨Z3271,(R Z7156 u108 108),Z3271,Z3271⟩⟩⟩,⟨⟨⟨(R u8 Z158 8),Z3483,(R Z7344 u99 99),(R u8 Z158 8)⟩,⟨(R u85 Z1127 85),Z4644,(R u85 Z1127 85),(R u85 Z1127 85)⟩,⟨(R u37 Z1971 37),Z5737,(R u37 Z1971 37),(R u37 Z1971 37)⟩,⟨(R u101 Z2734 101),(R (R Z6849 u99 99) u108 108),(R u101 Z2734 101),(R u101 Z2734 101)⟩⟩,⟨⟨Z495,Z3722,(R (R (R Z7654 u24 24) u88 88) u99 99),Z495⟩,⟨(R u91 Z1388 91),(R Z5095 u78 78),(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨Z2224,(R (R Z5981 u24 24) u88 88),Z2224,Z2224⟩,⟨(R u121 Z2937 121),Z6956,(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨Z690,Z3891,(R Z7792 u99 99),Z690⟩,⟨Z1528,Z5276,Z1528,Z1528⟩,⟨Z2386,Z6362,Z2386,Z2386⟩,⟨(R u121 Z3150 121),Z7052,(R u121 Z3150 121),(R u121 Z3150 121)⟩⟩,⟨⟨Z929,Z4348,Z929,Z929⟩,⟨Z1754,Z5465,Z1754,Z1754⟩,⟨Z2581,Z6700,Z2581,Z2581⟩,⟨(R u120 Z3299 120),Z7182,(R u120 Z3299 120),(R u120 Z3299 120)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3337,(R (R Z7236 u24 24) u88 88),(R u65 Z23 65)⟩,⟨Z985,Z4444,Z985,Z985⟩,⟨Z1838,Z5494,Z1838,Z1838⟩,⟨Z2627,Z6750,Z2627,Z2627⟩⟩,⟨⟨Z247,Z3574,Z7389,Z247⟩,⟨Z1193,Z4960,Z1193,Z1193⟩,⟨(R u121 Z2093 121),Z5780,(R u121 Z2093 121),(R u121 Z2093 121)⟩,⟨(R u120 Z2790 120),Z6882,(R u120 Z2790 120),(R u120 Z2790 120)⟩⟩,⟨⟨(R u91 Z554 91),Z3776,(R (R Z7681 u24 24) u88 88),(R u91 Z554 91)⟩,⟨(R u91 Z1425 91),(R Z5148 u78 78),(R u91 Z1425 91),(R u91 Z1425 91)⟩,⟨Z2244,(R Z6074 u108 108),Z2244,Z2244⟩,⟨(R u121 Z2973 121),(R Z6994 u108 108),(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩,⟨⟨(R u80 Z758 80),(R Z4136 u78 78),(R u80 Z758 80),(R u80 Z758 80)⟩,⟨(R u27 Z1564 27),Z5360,(R u27 Z1564 27),(R u27 Z1564 27)⟩,⟨Z2436,(R (R Z6474 u24 24) u88 88),Z2436,Z2436⟩,⟨Z3197,(R (R (R Z7111 u24 24) u88 88) u108 108),Z3197,Z3197⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3392,(R Z7272 u108 108),(R u1 Z43 1)⟩,⟨Z1030,Z4516,Z1030,Z1030⟩,⟨(R u101 Z1892 101),Z5609,(R u101 Z1892 101),(R u101 Z1892 101)⟩,⟨Z2667,Z6775,Z2667,Z2667⟩⟩,⟨⟨(R Z352 u69 69),Z3616,Z7526,(R Z352 u69 69)⟩,⟨Z1331,(R Z5057 u78 78),Z1331,Z1331⟩,⟨Z2135,Z5802,Z2135,Z2135⟩,⟨(R u120 Z2833 120),(R (R Z6905 u24 24) u88 88),(R u120 Z2833 120),(R u120 Z2833 120)⟩⟩,⟨⟨Z593,Z3823,(R Z7712 u108 108),Z593⟩,⟨(R u85 Z1482 85),(R Z5172 u78 78),(R u85 Z1482 85),(R u85 Z1482 85)⟩,⟨(R u101 Z2320 101),(R (R Z6122 u24 24) u88 88),(R u101 Z2320 101),(R u101 Z2320 101)⟩,⟨(R u121 (R u91 Z3038 91) 121),(R Z7018 u108 108),(R u121 (R u91 Z3038 91) 121),(R u121 (R u91 Z3038 91) 121)⟩⟩,⟨⟨(R u80 (R (R Z829 u72 72) u78 78) 80),Z4208,(R u80 (R (R Z829 u72 72) u78 78) 80),(R u80 (R (R Z829 u72 72) u78 78) 80)⟩,⟨Z1606,Z5392,Z1606,Z1606⟩,⟨(R u80 Z2477 80),(R Z6508 u108 108),(R u80 Z2477 80),(R u80 Z2477 80)⟩,⟨Z3233,Z7135,Z3233,Z3233⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3439,Z7317,(R u1 Z101 1)⟩,⟨(R u85 (R Z1091 u69 69) 85),Z4588,(R u85 (R Z1091 u69 69) 85),(R u85 (R Z1091 u69 69) 85)⟩,⟨(R u104 (R u101 Z1933 101) 104),Z5679,(R u104 (R u101 Z1933 101) 104),(R u104 (R u101 Z1933 101) 104)⟩,⟨Z2688,(R (R Z6825 u24 24) u88 88),Z2688,Z2688⟩⟩,⟨⟨Z459,Z3661,(R (R Z7640 u24 24) u88 88),Z459⟩,⟨(R u27 Z1371 27),(R Z5080 u78 78),(R u27 Z1371 27),(R u27 Z1371 27)⟩,⟨(R Z2169 u108 108),Z5851,(R Z2169 u108 108),(R Z2169 u108 108)⟩,⟨(R u57 Z2916 57),Z6926,(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨(R (R Z666 u69 69) u78 78),Z3868,Z7759,(R (R Z666 u69 69) u78 78)⟩,⟨Z1511,Z5206,Z1511,Z1511⟩,⟨Z2356,(R (R Z6248 u24 24) u88 88),Z2356,Z2356⟩,⟨(R u57 Z3106 57),Z7035,(R u57 Z3106 57),(R u57 Z3106 57)⟩⟩,⟨⟨Z901,Z4284,Z901,Z901⟩,⟨(R u101 (R u65 Z1692 65) 101),Z5431,(R u101 (R u65 Z1692 65) 101),(R u101 (R u65 Z1692 65) 101)⟩,⟨Z2554,(R Z6630 u108 108),Z2554,Z2554⟩,⟨Z3280,Z7161,Z3280,Z3280⟩⟩⟩,⟨⟨⟨Z165,Z3509,Z7351,Z165⟩,⟨(R u85 Z1131 85),Z4664,(R u85 Z1131 85),(R u85 Z1131 85)⟩,⟨(R u104 (R u101 Z1986 101) 104),Z5755,(R u104 (R u101 Z1986 101) 104),(R u104 (R u101 Z1986 101) 104)⟩,⟨(R u101 (R u85 Z2742 85) 101),(R Z6853 u99 99),(R u101 (R u85 Z2742 85) 101),(R u101 (R u85 Z2742 85) 101)⟩⟩,⟨⟨(R Z506 u78 78),Z3742,(R (R (R Z7658 u24 24) u88 88) u99 99),(R Z506 u78 78)⟩,⟨(R u91 Z1392 91),(R Z5101 u78 78),(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨Z2228,Z5988,Z2228,Z2228⟩,⟨(R u121 Z2941 121),(R (R Z6972 u24 24) u88 88),(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨(R Z695 u16 16),Z4064,(R Z7819 u108 108),(R Z695 u16 16)⟩,⟨Z1535,Z5283,Z1535,Z1535⟩,⟨Z2401,(R (R Z6451 u24 24) u88 88),Z2401,Z2401⟩,⟨Z3166,(R Z7059 u99 99),Z3166,Z3166⟩⟩,⟨⟨Z933,Z4368,Z933,Z933⟩,⟨Z1762,Z5470,Z1762,Z1762⟩,⟨Z2585,Z6715,Z2585,Z2585⟩,⟨Z3303,Z7186,Z3303,Z3303⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R u120 Z3308 120),(R Z7206 u99 99),(R u1 Z5 1)⟩,⟨(R u27 Z945 27),Z4392,(R u27 Z945 27),(R u27 Z945 27)⟩,⟨Z1788,Z5475,Z1788,Z1788⟩,⟨Z2590,(R Z6724 u108 108),Z2590,Z2590⟩⟩,⟨⟨Z182,Z3536,(R Z7366 u99 99),Z182⟩,⟨(R Z1147 u88 88),Z4688,(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨(R u101 Z2000 101),Z5761,(R u101 Z2000 101),(R u101 Z2000 101)⟩,⟨Z2762,(R Z6866 u108 108),Z2762,Z2762⟩⟩,⟨⟨(R Z511 u78 78),Z3749,(R (R (R Z7670 u24 24) u88 88) u108 108),(R Z511 u78 78)⟩,⟨(R u27 Z1397 27),(R Z5115 u78 78),(R u27 Z1397 27),(R u27 Z1397 27)⟩,⟨Z2233,Z6024,Z2233,Z2233⟩,⟨Z2946,(R (R Z6978 u24 24) u88 88),Z2946,Z2946⟩⟩,⟨⟨Z738,Z4088,(R Z7826 u108 108),Z738⟩,⟨(R Z1547 u78 78),Z5319,(R Z1547 u78 78),(R Z1547 u78 78)⟩,⟨Z2414,(R (R (R Z6457 u24 24) u88 88) u99 99),Z2414,Z2414⟩,⟨Z3178,Z7067,Z3178,Z3178⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3355,(R Z7248 u99 99),(R u65 Z32 65)⟩,⟨Z1005,Z4468,Z1005,Z1005⟩,⟨(R (R Z1868 u99 99) u108 108),Z5506,(R (R Z1868 u99 99) u108 108),(R (R Z1868 u99 99) u108 108)⟩,⟨(R Z2646 u99 99),Z6758,(R Z2646 u99 99),(R Z2646 u99 99)⟩⟩,⟨⟨(R (R (R Z295 u69 69) u72 72) u78 78),Z3589,(R (R (R Z7503 u24 24) u88 88) u99 99),(R (R (R Z295 u69 69) u72 72) u78 78)⟩,⟨(R u57 (R u27 Z1267 27) 57),Z5021,(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,⟨(R u121 Z2109 121),Z5789,(R u121 Z2109 121),(R u121 Z2109 121)⟩,⟨Z2797,(R (R Z6889 u24 24) u88 88),Z2797,Z2797⟩⟩,⟨⟨Z565,Z3792,(R (R Z7686 u24 24) u88 88),Z565⟩,⟨(R u91 Z1430 91),(R Z5154 u78 78),(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨Z2276,Z6091,Z2276,Z2276⟩,⟨(R u121 Z2978 121),Z6999,(R u121 Z2978 121),(R u121 Z2978 121)⟩⟩,⟨⟨Z768,(R Z4156 u78 78),Z768,Z768⟩,⟨(R u27 Z1572 27),Z5376,(R u27 Z1572 27),(R u27 Z1572 27)⟩,⟨(R Z2458 u16 16),(R (R Z6482 u24 24) u88 88),(R Z2458 u16 16),(R Z2458 u16 16)⟩,⟨Z3202,(R (R Z7116 u24 24) u88 88),Z3202,Z3202⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3412,Z7279,(R u65 Z64 65)⟩,⟨(R Z1038 u88 88),Z4536,(R Z1038 u88 88),(R Z1038 u88 88)⟩,⟨(R u101 Z1899 101),Z5625,(R u101 Z1899 101),(R u101 Z1899 101)⟩,⟨(R u120 Z2674 120),(R Z6799 u108 108),(R u120 Z2674 120),(R u120 Z2674 120)⟩⟩,⟨⟨Z406,Z3633,(R Z7546 u108 108),Z406⟩,⟨Z1351,(R Z5066 u78 78),Z1351,Z1351⟩,⟨Z2150,Z5817,Z2150,Z2150⟩,⟨(R u120 Z2840 120),Z6911,(R u120 Z2840 120),(R u120 Z2840 120)⟩⟩,⟨⟨(R u80 Z608 80),Z3837,(R Z7737 u99 99),(R u80 Z608 80)⟩,⟨Z1500,(R Z5178 u78 78),Z1500,Z1500⟩,⟨Z2339,Z6155,Z2339,Z2339⟩,⟨Z3073,Z7024,Z3073,Z3073⟩⟩,⟨⟨(R u65 Z859 65),Z4228,(R u65 Z859 65),(R u65 Z859 65)⟩,⟨(R (R Z1631 u16 16) u24 24),Z5400,(R (R Z1631 u16 16) u24 24),(R (R Z1631 u16 16) u24 24)⟩,⟨(R u121 Z2519 121),(R Z6544 u108 108),(R u121 Z2519 121),(R u121 Z2519 121)⟩,⟨Z3262,(R Z7141 u99 99),Z3262,Z3262⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3447,(R (R Z7337 u24 24) u88 88),(R u65 Z117 65)⟩,⟨Z1112,Z4612,Z1112,Z1112⟩,⟨(R u101 Z1938 101),Z5705,(R u101 Z1938 101),(R u101 Z1938 101)⟩,⟨Z2697,Z6833,Z2697,Z2697⟩⟩,⟨⟨Z480,Z3670,(R (R Z7646 u24 24) u88 88),Z480⟩,⟨(R u91 Z1380 91),(R Z5086 u78 78),(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨Z2193,Z5862,Z2193,Z2193⟩,⟨(R u121 Z2930 121),Z6931,(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨Z677,Z3878,(R (R Z7776 u99 99) u108 108),Z677⟩,⟨Z1516,Z5221,Z1516,Z1516⟩,⟨(R Z2377 u78 78),(R Z6265 u108 108),(R Z2377 u78 78),(R Z2377 u78 78)⟩,⟨(R u121 Z3136 121),Z7043,(R u121 Z3136 121),(R u121 Z3136 121)⟩⟩,⟨⟨Z918,Z4308,Z918,Z918⟩,⟨Z1733,Z5444,Z1733,Z1733⟩,⟨Z2565,(R Z6644 u108 108),Z2565,Z2565⟩,⟨Z3291,Z7167,Z3291,Z3291⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3317,(R (R Z7228 u24 24) u88 88),(R u1 Z10 1)⟩,⟨(R u91 Z970 91),Z4416,(R u91 Z970 91),(R u91 Z970 91)⟩,⟨Z1822,Z5482,Z1822,Z1822⟩,⟨Z2594,Z6729,Z2594,Z2594⟩⟩,⟨⟨(R Z190 u72 72),Z3563,(R Z7380 u108 108),(R Z190 u72 72)⟩,⟨(R Z1173 u24 24),Z4708,(R Z1173 u24 24),(R Z1173 u24 24)⟩,⟨(R u120 (R u104 Z2049 104) 120),Z5767,(R u120 (R u104 Z2049 104) 120),(R u120 (R u104 Z2049 104) 120)⟩,⟨(R Z2776 u56 56),Z6873,(R Z2776 u56 56),(R Z2776 u56 56)⟩⟩,⟨⟨(R u27 Z531 27),Z3754,(R (R Z7674 u24 24) u88 88),(R u27 Z531 27)⟩,⟨(R u27 Z1401 27),(R Z5128 u78 78),(R u27 Z1401 27),(R u27 Z1401 27)⟩,⟨Z2237,(R (R Z6053 u24 24) u88 88),Z2237,Z2237⟩,⟨(R u57 Z2950 57),Z6982,(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨(R Z749 u16 16),Z4104,Z7836,(R Z749 u16 16)⟩,⟨(R Z1551 u78 78),Z5332,(R Z1551 u78 78),(R Z1551 u78 78)⟩,⟨Z2429,(R (R (R Z6466 u24 24) u88 88) u108 108),Z2429,Z2429⟩,⟨Z3184,(R Z7088 u108 108),Z3184,Z3184⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3373,Z7253,(R u1 Z36 1)⟩,⟨Z1013,Z4484,Z1013,Z1013⟩,⟨(R u37 Z1879 37),Z5550,(R u37 Z1879 37),(R u37 Z1879 37)⟩,⟨Z2651,Z6762,Z2651,Z2651⟩⟩,⟨⟨Z300,Z3596,(R (R Z7508 u24 24) u88 88),Z300⟩,⟨(R u121 (R u91 Z1293 91) 121),Z5030,(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,⟨Z2119,Z5794,Z2119,Z2119⟩,⟨Z2819,(R Z6894 u108 108),Z2819,Z2819⟩⟩,⟨⟨(R Z586 u16 16),Z3813,Z7691,(R Z586 u16 16)⟩,⟨(R Z1469 u21 21),(R Z5159 u78 78),(R Z1469 u21 21),(R Z1469 u21 21)⟩,⟨(R u101 Z2304 101),Z6101,(R u101 Z2304 101),(R u101 Z2304 101)⟩,⟨(R u121 Z2982 121),(R Z7004 u99 99),(R u121 Z2982 121),(R u121 Z2982 121)⟩⟩,⟨⟨(R u80 Z810 80),(R Z4172 u78 78),(R u80 Z810 80),(R u80 Z810 80)⟩,⟨(R u91 Z1586 91),Z5382,(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨(R u104 Z2463 104),(R (R Z6488 u24 24) u88 88),(R u104 Z2463 104),(R u104 Z2463 104)⟩,⟨Z3206,Z7122,Z3206,Z3206⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3420,Z7283,(R u65 Z68 65)⟩,⟨(R u85 Z1069 85),Z4556,(R u85 Z1069 85),(R u85 Z1069 85)⟩,⟨(R u37 Z1910 37),Z5656,(R u37 Z1910 37),(R u37 Z1910 37)⟩,⟨(R u120 Z2679 120),Z6805,(R u120 Z2679 120),(R u120 Z2679 120)⟩⟩,⟨⟨(R u1 Z424 1),Z3641,Z7560,(R u1 Z424 1)⟩,⟨Z1355,(R Z5072 u78 78),Z1355,Z1355⟩,⟨Z2162,Z5822,Z2162,Z2162⟩,⟨(R u120 (R u104 Z2891 104) 120),Z6915,(R u120 (R u104 Z2891 104) 120),(R u120 (R u104 Z2891 104) 120)⟩⟩,⟨⟨Z639,Z3859,(R Z7749 u108 108),Z639⟩,⟨Z1504,(R Z5184 u78 78),Z1504,Z1504⟩,⟨Z2348,Z6192,Z2348,Z2348⟩,⟨Z3077,Z7028,Z3077,Z3077⟩⟩,⟨⟨(R u85 (R u65 Z875 65) 85),Z4252,(R u85 (R u65 Z875 65) 85),(R u85 (R u65 Z875 65) 85)⟩,⟨(R u80 Z1644 80),Z5405,(R u80 Z1644 80),(R u80 Z1644 80)⟩,⟨Z2541,(R (R Z6574 u99 99) u108 108),Z2541,Z2541⟩,⟨Z3267,(R Z7153 u108 108),Z3267,Z3267⟩⟩⟩,⟨⟨⟨Z141,Z3463,(R (R Z7341 u24 24) u88 88),Z141⟩,⟨(R (R Z1116 u21 21) u24 24),Z4628,(R (R Z1116 u21 21) u24 24),(R (R Z1116 u21 21) u24 24)⟩,⟨Z1958,Z5727,Z1958,Z1958⟩,⟨(R u37 Z2708 37),Z6842,(R u37 Z2708 37),(R u37 Z2708 37)⟩⟩,⟨⟨Z485,Z3716,(R (R Z7650 u24 24) u88 88),Z485⟩,⟨(R u91 Z1384 91),(R Z5091 u78 78),(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨(R Z2219 u108 108),Z5954,(R Z2219 u108 108),(R Z2219 u108 108)⟩,⟨(R u121 Z2934 121),Z6953,(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨Z681,Z3883,(R Z7785 u99 99),Z681⟩,⟨Z1521,Z5270,Z1521,Z1521⟩,⟨(R Z2381 u78 78),(R (R Z6353 u24 24) u88 88),(R Z2381 u78 78),(R Z2381 u78 78)⟩,⟨(R u121 Z3143 121),Z7049,(R u121 Z3143 121),(R u121 Z3143 121)⟩⟩,⟨⟨Z924,Z4328,Z924,Z924⟩,⟨Z1737,Z5462,Z1737,Z1737⟩,⟨Z2577,Z6680,Z2577,Z2577⟩,⟨(R u120 Z3295 120),Z7178,(R u120 Z3295 120),(R u120 Z3295 120)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3323,(R (R Z7233 u24 24) u88 88),(R u65 Z19 65)⟩,⟨(R u91 Z979 91),Z4432,(R u91 Z979 91),(R u91 Z979 91)⟩,⟨Z1832,Z5491,Z1832,Z1832⟩,⟨Z2616,(R Z6741 u108 108),Z2616,Z2616⟩⟩,⟨⟨(R u37 (R u1 Z201 1) 37),Z3569,Z7385,(R u37 (R u1 Z201 1) 37)⟩,⟨(R u85 Z1188 85),Z4732,(R u85 Z1188 85),(R u85 Z1188 85)⟩,⟨(R u57 Z2067 57),Z5774,(R u57 Z2067 57),(R u57 Z2067 57)⟩,⟨(R u120 Z2780 120),Z6878,(R u120 Z2780 120),(R u120 Z2780 120)⟩⟩,⟨⟨(R u91 Z546 91),Z3762,(R (R Z7678 u24 24) u88 88),(R u91 Z546 91)⟩,⟨(R u91 Z1422 91),(R Z5135 u78 78),(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨Z2241,Z6060,Z2241,Z2241⟩,⟨(R u57 Z2954 57),Z6988,(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨(R u80 Z754 80),(R Z4124 u78 78),Z7844,(R u80 Z754 80)⟩,⟨(R u27 Z1558 27),Z5349,(R u27 Z1558 27),(R u27 Z1558 27)⟩,⟨Z2433,(R (R Z6470 u24 24) u88 88),Z2433,Z2433⟩,⟨Z3193,(R (R Z7107 u24 24) u88 88),Z3193,Z3193⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3380,(R Z7259 u99 99),(R u1 Z40 1)⟩,⟨Z1019,Z4504,Z1019,Z1019⟩,⟨(R u101 Z1889 101),Z5591,(R u101 Z1889 101),(R u101 Z1889 101)⟩,⟨Z2661,(R Z6772 u108 108),Z2661,Z2661⟩⟩,⟨⟨(R (R Z348 u69 69) u72 72),Z3613,Z7520,(R (R Z348 u69 69) u72 72)⟩,⟨Z1324,Z5039,Z1324,Z1324⟩,⟨Z2130,Z5799,Z2130,Z2130⟩,⟨(R Z2830 u56 56),Z6900,(R Z2830 u56 56),(R Z2830 u56 56)⟩⟩,⟨⟨(R Z590 u16 16),Z3818,(R Z7699 u99 99),(R Z590 u16 16)⟩,⟨Z1476,(R Z5164 u78 78),Z1476,Z1476⟩,⟨(R u101 Z2313 101),Z6113,(R u101 Z2313 101),(R u101 Z2313 101)⟩,⟨(R u57 (R u27 Z3014 27) 57),(R Z7008 u99 99),(R u57 (R u27 Z3014 27) 57),(R u57 (R u27 Z3014 27) 57)⟩⟩,⟨⟨(R u80 (R (R Z825 u72 72) u78 78) 80),Z4192,(R u80 (R (R Z825 u72 72) u78 78) 80),(R u80 (R (R Z825 u72 72) u78 78) 80)⟩,⟨(R u91 Z1596 91),Z5388,(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨(R u80 Z2471 80),(R (R Z6492 u24 24) u88 88),(R u80 Z2471 80),(R u80 Z2471 80)⟩,⟨Z3210,Z7132,Z3210,Z3210⟩⟩⟩,⟨⟨⟨Z88,Z3434,Z7309,Z88⟩,⟨(R u85 Z1079 85),Z4572,(R u85 Z1079 85),(R u85 Z1079 85)⟩,⟨(R u37 Z1914 37),Z5675,(R u37 Z1914 37),(R u37 Z1914 37)⟩,⟨(R u120 Z2685 120),(R (R (R Z6822 u24 24) u88 88) u108 108),(R u120 Z2685 120),(R u120 Z2685 120)⟩⟩,⟨⟨(R u65 Z443 65),Z3647,(R (R Z7637 u24 24) u88 88),(R u65 Z443 65)⟩,⟨(R u27 Z1363 27),(R Z5077 u78 78),(R u27 Z1363 27),(R u27 Z1363 27)⟩,⟨(R Z2166 u108 108),Z5841,(R Z2166 u108 108),(R Z2166 u108 108)⟩,⟨(R u120 (R u104 Z2902 104) 120),Z6922,(R u120 (R u104 Z2902 104) 120),(R u120 (R u104 Z2902 104) 120)⟩⟩,⟨⟨Z644,Z3863,Z7754,Z644⟩,⟨Z1508,(R Z5191 u78 78),Z1508,Z1508⟩,⟨Z2353,(R Z6208 u108 108),Z2353,Z2353⟩,⟨(R Z3102 u108 108),Z7032,(R Z3102 u108 108),(R Z3102 u108 108)⟩⟩,⟨⟨Z894,Z4272,Z894,Z894⟩,⟨(R u37 (R u1 Z1666 1) 37),Z5415,(R u37 (R u1 Z1666 1) 37),(R u37 (R u1 Z1666 1) 37)⟩,⟨Z2551,(R Z6596 u99 99),Z2551,Z2551⟩,⟨Z3274,(R Z7157 u108 108),Z3274,Z3274⟩⟩⟩,⟨⟨⟨(R u8 Z159 8),Z3491,(R Z7346 u108 108),(R u8 Z159 8)⟩,⟨(R u85 Z1128 85),Z4648,(R u85 Z1128 85),(R u85 Z1128 85)⟩,⟨(R u37 Z1972 37),Z5741,(R u37 Z1972 37),(R u37 Z1972 37)⟩,⟨(R u101 (R u85 Z2736 85) 101),(R Z6850 u99 99),(R u101 (R u85 Z2736 85) 101),(R u101 (R u85 Z2736 85) 101)⟩⟩,⟨⟨Z499,Z3726,(R (R (R Z7655 u24 24) u88 88) u99 99),Z499⟩,⟨(R u91 Z1389 91),(R Z5096 u78 78),(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨Z2225,(R (R Z5982 u24 24) u88 88),Z2225,Z2225⟩,⟨(R u121 Z2938 121),Z6957,(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨Z691,(R Z4052 u78 78),(R Z7793 u99 99),Z691⟩,⟨Z1530,Z5277,Z1530,Z1530⟩,⟨Z2388,(R Z6368 u99 99),Z2388,Z2388⟩,⟨Z3155,(R (R Z7056 u24 24) u88 88),Z3155,Z3155⟩⟩,⟨⟨Z930,Z4352,Z930,Z930⟩,⟨Z1759,Z5466,Z1759,Z1759⟩,⟨Z2582,Z6712,Z2582,Z2582⟩,⟨Z3300,Z7183,Z3300,Z3300⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3339,(R (R Z7237 u24 24) u88 88),(R u65 Z25 65)⟩,⟨Z989,Z4448,Z989,Z989⟩,⟨(R u104 Z1856 104),Z5496,(R u104 Z1856 104),(R u104 Z1856 104)⟩,⟨(R Z2641 u99 99),(R (R Z6752 u24 24) u88 88),(R Z2641 u99 99),(R Z2641 u99 99)⟩⟩,⟨⟨(R u8 Z261 8),Z3575,Z7390,(R u8 Z261 8)⟩,⟨Z1194,Z5013,Z1194,Z1194⟩,⟨(R u121 Z2096 121),Z5782,(R u121 Z2096 121),(R u121 Z2096 121)⟩,⟨(R u120 Z2791 120),Z6883,(R u120 Z2791 120),(R u120 Z2791 120)⟩⟩,⟨⟨(R u91 Z555 91),Z3780,(R (R Z7682 u24 24) u88 88),(R u91 Z555 91)⟩,⟨(R u91 Z1426 91),(R Z5149 u78 78),(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨Z2245,(R Z6076 u108 108),Z2245,Z2245⟩,⟨(R u121 Z2974 121),Z6995,(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩,⟨⟨(R u80 Z759 80),(R Z4140 u78 78),(R u80 Z759 80),(R u80 Z759 80)⟩,⟨(R u27 Z1565 27),Z5361,(R u27 Z1565 27),(R u27 Z1565 27)⟩,⟨Z2438,(R (R Z6476 u24 24) u88 88),Z2438,Z2438⟩,⟨Z3198,(R (R Z7112 u24 24) u88 88),Z3198,Z3198⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3394,(R Z7273 u108 108),(R u1 Z44 1)⟩,⟨Z1031,Z4520,Z1031,Z1031⟩,⟨(R u101 Z1894 101),Z5616,(R u101 Z1894 101),(R u101 Z1894 101)⟩,⟨(R Z2668 u56 56),Z6776,(R Z2668 u56 56),(R Z2668 u56 56)⟩⟩,⟨⟨(R u8 Z354 8),Z3617,Z7528,(R u8 Z354 8)⟩,⟨Z1344,(R Z5058 u78 78),Z1344,Z1344⟩,⟨Z2138,Z5804,Z2138,Z2138⟩,⟨(R u120 Z2834 120),Z6906,(R u120 Z2834 120),(R u120 Z2834 120)⟩⟩,⟨⟨(R u80 Z596 80),Z3824,Z7719,(R u80 Z596 80)⟩,⟨Z1483,(R Z5173 u78 78),Z1483,Z1483⟩,⟨(R u101 Z2322 101),(R (R Z6123 u24 24) u88 88),(R u101 Z2322 101),(R u101 Z2322 101)⟩,⟨(R u121 (R u91 Z3040 91) 121),(R Z7019 u108 108),(R u121 (R u91 Z3040 91) 121),(R u121 (R u91 Z3040 91) 121)⟩⟩,⟨⟨Z830,Z4212,Z830,Z830⟩,⟨(R (R Z1627 u16 16) u24 24),Z5394,(R (R Z1627 u16 16) u24 24),(R (R Z1627 u16 16) u24 24)⟩,⟨(R u104 (R u80 Z2481 80) 104),Z6512,(R u104 (R u80 Z2481 80) 104),(R u104 (R u80 Z2481 80) 104)⟩,⟨Z3234,Z7136,Z3234,Z3234⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3441,(R (R Z7332 u24 24) u88 88),(R u1 Z103 1)⟩,⟨(R u85 (R Z1092 u69 69) 85),Z4592,(R u85 (R Z1092 u69 69) 85),(R u85 (R Z1092 u69 69) 85)⟩,⟨(R u104 (R u101 Z1934 101) 104),Z5680,(R u104 (R u101 Z1934 101) 104),(R u104 (R u101 Z1934 101) 104)⟩,⟨(R u120 Z2690 120),(R (R Z6826 u24 24) u88 88),(R u120 Z2690 120),(R u120 Z2690 120)⟩⟩,⟨⟨Z471,Z3663,(R (R Z7641 u24 24) u88 88),Z471⟩,⟨(R u27 Z1372 27),(R Z5081 u78 78),(R u27 Z1372 27),(R u27 Z1372 27)⟩,⟨Z2170,Z5852,Z2170,Z2170⟩,⟨(R u57 Z2918 57),Z6927,(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨(R (R Z668 u69 69) u78 78),Z3873,Z7761,(R (R Z668 u69 69) u78 78)⟩,⟨Z1512,Z5207,Z1512,Z1512⟩,⟨Z2361,Z6252,Z2361,Z2361⟩,⟨(R u57 Z3111 57),Z7036,(R u57 Z3111 57),(R u57 Z3111 57)⟩⟩,⟨⟨Z906,Z4288,Z906,Z906⟩,⟨(R u101 (R u65 Z1703 65) 101),Z5432,(R u101 (R u65 Z1703 65) 101),(R u101 (R u65 Z1703 65) 101)⟩,⟨Z2557,(R Z6632 u108 108),Z2557,Z2557⟩,⟨Z3283,Z7162,Z3283,Z3283⟩⟩⟩,⟨⟨⟨Z175,Z3510,Z7358,Z175⟩,⟨Z1138,Z4668,Z1138,Z1138⟩,⟨(R u104 (R u101 Z1987 101) 104),Z5756,(R u104 (R u101 Z1987 101) 104),(R u104 (R u101 Z1987 101) 104)⟩,⟨(R u101 (R u85 Z2745 85) 101),(R Z6854 u99 99),(R u101 (R u85 Z2745 85) 101),(R u101 (R u85 Z2745 85) 101)⟩⟩,⟨⟨(R Z507 u78 78),Z3743,(R (R (R Z7659 u24 24) u88 88) u99 99),(R Z507 u78 78)⟩,⟨(R u91 Z1393 91),(R Z5108 u78 78),(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨Z2229,(R Z5996 u99 99),Z2229,Z2229⟩,⟨(R u121 Z2942 121),(R (R (R Z6973 u24 24) u88 88) u99 99),(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R Z697 u16 16),Z4072,(R Z7820 u108 108),(R Z697 u16 16)⟩,⟨Z1537,Z5287,Z1537,Z1537⟩,⟨Z2403,(R (R Z6452 u24 24) u88 88),Z2403,Z2403⟩,⟨Z3170,(R Z7061 u108 108),Z3170,Z3170⟩⟩,⟨⟨Z934,Z4376,Z934,Z934⟩,⟨Z1763,Z5471,Z1763,Z1763⟩,⟨Z2586,(R (R Z6719 u24 24) u88 88),Z2586,Z2586⟩,⟨(R u120 Z3304 120),Z7187,(R u120 Z3304 120),(R u120 Z3304 120)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3309,(R Z7208 u108 108),(R u1 Z7 1)⟩,⟨(R u27 Z954 27),Z4396,(R u27 Z954 27),(R u27 Z954 27)⟩,⟨Z1818,Z5478,Z1818,Z1818⟩,⟨Z2591,Z6726,Z2591,Z2591⟩⟩,⟨⟨Z187,Z3539,(R Z7368 u99 99),Z187⟩,⟨Z1148,Z4692,Z1148,Z1148⟩,⟨(R u104 Z2042 104),Z5762,(R u104 Z2042 104),(R u104 Z2042 104)⟩,⟨Z2771,(R Z6867 u108 108),Z2771,Z2771⟩⟩,⟨⟨Z512,Z3750,(R (R (R Z7671 u24 24) u88 88) u108 108),Z512⟩,⟨(R u27 Z1398 27),(R Z5116 u78 78),(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨Z2234,Z6032,Z2234,Z2234⟩,⟨(R u57 Z2947 57),(R (R Z6979 u24 24) u88 88),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z739,Z4092,(R Z7827 u108 108),Z739⟩,⟨Z1548,Z5320,Z1548,Z1548⟩,⟨Z2415,(R (R (R Z6458 u24 24) u88 88) u99 99),Z2415,Z2415⟩,⟨Z3180,(R (R Z7083 u24 24) u88 88),Z3180,Z3180⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3357,(R Z7250 u108 108),(R u65 Z33 65)⟩,⟨Z1009,Z4472,Z1009,Z1009⟩,⟨(R u37 Z1873 37),Z5507,(R u37 Z1873 37),(R u37 Z1873 37)⟩,⟨Z2647,Z6759,Z2647,Z2647⟩⟩,⟨⟨(R (R Z296 u69 69) u72 72),Z3591,(R (R (R Z7505 u24 24) u88 88) u108 108),(R (R Z296 u69 69) u72 72)⟩,⟨(R u57 (R u27 Z1269 27) 57),Z5022,(R u57 (R u27 Z1269 27) 57),(R u57 (R u27 Z1269 27) 57)⟩,⟨Z2112,Z5790,Z2112,Z2112⟩,⟨Z2804,Z6890,Z2804,Z2804⟩⟩,⟨⟨Z569,Z3799,(R (R Z7687 u24 24) u88 88),Z569⟩,⟨Z1447,(R Z5155 u78 78),Z1447,Z1447⟩,⟨(R u37 Z2278 37),Z6092,(R u37 Z2278 37),(R u37 Z2278 37)⟩,⟨(R u121 Z2979 121),Z7000,(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨Z770,(R Z4160 u78 78),Z770,Z770⟩,⟨(R u91 Z1580 91),Z5377,(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨(R (R Z2459 u16 16) u40 40),(R (R Z6484 u24 24) u88 88),(R (R Z2459 u16 16) u40 40),(R (R Z2459 u16 16) u40 40)⟩,⟨Z3203,(R (R Z7117 u24 24) u88 88),Z3203,Z3203⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3413,Z7280,(R u65 Z65 65)⟩,⟨Z1039,Z4544,Z1039,Z1039⟩,⟨(R u101 Z1901 101),Z5636,(R u101 Z1901 101),(R u101 Z1901 101)⟩,⟨Z2676,Z6800,Z2676,Z2676⟩⟩,⟨⟨(R u1 Z408 1),Z3635,(R Z7547 u108 108),(R u1 Z408 1)⟩,⟨Z1352,(R Z5067 u78 78),Z1352,Z1352⟩,⟨Z2152,Z5818,Z2152,Z2152⟩,⟨(R u120 Z2841 120),Z6912,(R u120 Z2841 120),(R u120 Z2841 120)⟩⟩,⟨⟨(R Z615 u108 108),Z3841,(R Z7739 u99 99),(R Z615 u108 108)⟩,⟨Z1501,(R Z5180 u78 78),Z1501,Z1501⟩,⟨Z2341,(R (R Z6185 u24 24) u88 88),Z2341,Z2341⟩,⟨Z3074,Z7025,Z3074,Z3074⟩⟩,⟨⟨(R u85 (R u65 Z862 65) 85),Z4232,(R u85 (R u65 Z862 65) 85),(R u85 (R u65 Z862 65) 85)⟩,⟨(R (R Z1632 u16 16) u24 24),Z5401,(R (R Z1632 u16 16) u24 24),(R (R Z1632 u16 16) u24 24)⟩,⟨(R u121 Z2523 121),Z6554,(R u121 Z2523 121),(R u121 Z2523 121)⟩,⟨Z3263,(R Z7143 u99 99),Z3263,Z3263⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3449,(R (R Z7338 u24 24) u88 88),(R u65 Z125 65)⟩,⟨Z1113,Z4616,Z1113,Z1113⟩,⟨(R u101 Z1939 101),Z5708,(R u101 Z1939 101),(R u101 Z1939 101)⟩,⟨Z2700,Z6834,Z2700,Z2700⟩⟩,⟨⟨Z481,Z3697,(R (R Z7647 u24 24) u88 88),Z481⟩,⟨(R u91 Z1381 91),(R Z5087 u78 78),(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨Z2194,Z5890,Z2194,Z2194⟩,⟨(R u121 Z2931 121),(R (R Z6947 u24 24) u88 88),(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨Z678,Z3879,(R (R Z7778 u99 99) u108 108),Z678⟩,⟨Z1517,Z5249,Z1517,Z1517⟩,⟨(R Z2378 u78 78),Z6272,(R Z2378 u78 78),(R Z2378 u78 78)⟩,⟨(R u121 Z3137 121),(R Z7044 u99 99),(R u121 Z3137 121),(R u121 Z3137 121)⟩⟩,⟨⟨Z920,Z4312,Z920,Z920⟩,⟨Z1734,Z5445,Z1734,Z1734⟩,⟨Z2570,(R Z6648 u108 108),Z2570,Z2570⟩,⟨(R u120 Z3292 120),Z7172,(R u120 Z3292 120),(R u120 Z3292 120)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3319,(R (R (R Z7229 u24 24) u88 88) u99 99),(R u1 Z15 1)⟩,⟨(R u91 Z971 91),Z4420,(R u91 Z971 91),(R u91 Z971 91)⟩,⟨Z1826,Z5485,Z1826,Z1826⟩,⟨Z2597,Z6730,Z2597,Z2597⟩⟩,⟨⟨Z191,Z3564,(R Z7382 u108 108),Z191⟩,⟨(R Z1174 u21 21),Z4724,(R Z1174 u21 21),(R Z1174 u21 21)⟩,⟨(R u120 (R u104 Z2051 104) 120),Z5769,(R u120 (R u104 Z2051 104) 120),(R u120 (R u104 Z2051 104) 120)⟩,⟨(R Z2777 u56 56),Z6874,(R Z2777 u56 56),(R Z2777 u56 56)⟩⟩,⟨⟨Z534,Z3756,(R (R Z7675 u24 24) u88 88),Z534⟩,⟨(R u27 Z1403 27),(R Z5129 u78 78),(R u27 Z1403 27),(R u27 Z1403 27)⟩,⟨Z2238,(R (R Z6054 u24 24) u88 88),Z2238,Z2238⟩,⟨(R u57 Z2951 57),(R Z6983 u99 99),(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨(R u80 Z751 80),Z4112,Z7838,(R u80 Z751 80)⟩,⟨(R Z1552 u78 78),Z5333,(R Z1552 u78 78),(R Z1552 u78 78)⟩,⟨Z2430,(R (R (R Z6467 u24 24) u88 88) u108 108),Z2430,Z2430⟩,⟨Z3187,Z7090,Z3187,Z3187⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3375,Z7254,(R u1 Z37 1)⟩,⟨(R Z1014 u24 24),Z4488,(R Z1014 u24 24),(R Z1014 u24 24)⟩,⟨(R u37 Z1880 37),Z5552,(R u37 Z1880 37),(R u37 Z1880 37)⟩,⟨Z2655,(R (R Z6767 u24 24) u88 88),Z2655,Z2655⟩⟩,⟨⟨(R u8 Z308 8),Z3598,(R (R Z7509 u24 24) u88 88),(R u8 Z308 8)⟩,⟨(R u121 (R u91 Z1295 91) 121),Z5031,(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,⟨Z2121,Z5795,Z2121,Z2121⟩,⟨Z2824,Z6895,Z2824,Z2824⟩⟩,⟨⟨(R Z587 u16 16),Z3814,Z7693,(R Z587 u16 16)⟩,⟨Z1470,(R Z5160 u78 78),Z1470,Z1470⟩,⟨(R u101 Z2307 101),Z6103,(R u101 Z2307 101),(R u101 Z2307 101)⟩,⟨Z2999,(R Z7005 u99 99),Z2999,Z2999⟩⟩,⟨⟨(R u80 Z813 80),(R Z4180 u78 78),(R u80 Z813 80),(R u80 Z813 80)⟩,⟨(R u91 Z1590 91),Z5383,(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨Z2464,(R (R Z6489 u24 24) u88 88),Z2464,Z2464⟩,⟨Z3207,(R Z7128 u99 99),Z3207,Z3207⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3430,Z7287,(R u65 Z69 65)⟩,⟨(R u85 Z1070 85),Z4560,(R u85 Z1070 85),(R u85 Z1070 85)⟩,⟨(R u37 Z1911 37),Z5671,(R u37 Z1911 37),(R u37 Z1911 37)⟩,⟨(R u120 Z2680 120),(R (R Z6818 u24 24) u88 88),(R u120 Z2680 120),(R u120 Z2680 120)⟩⟩,⟨⟨(R u65 Z434 65),Z3642,(R (R Z7633 u24 24) u88 88),(R u65 Z434 65)⟩,⟨Z1356,(R Z5073 u78 78),Z1356,Z1356⟩,⟨Z2163,Z5831,Z2163,Z2163⟩,⟨(R u120 (R u104 Z2893 104) 120),Z6916,(R u120 (R u104 Z2893 104) 120),(R u120 (R u104 Z2893 104) 120)⟩⟩,⟨⟨Z640,Z3860,(R Z7750 u108 108),Z640⟩,⟨Z1505,(R Z5185 u78 78),Z1505,Z1505⟩,⟨Z2350,Z6194,Z2350,Z2350⟩,⟨(R Z3099 u108 108),Z7029,(R Z3099 u108 108),(R Z3099 u108 108)⟩⟩,⟨⟨Z883,Z4256,Z883,Z883⟩,⟨(R u80 Z1648 80),Z5407,(R u80 Z1648 80),(R u80 Z1648 80)⟩,⟨Z2542,(R (R Z6576 u99 99) u108 108),Z2542,Z2542⟩,⟨Z3268,(R Z7154 u108 108),Z3268,Z3268⟩⟩⟩,⟨⟨⟨(R u8 Z146 8),Z3464,(R (R Z7342 u24 24) u88 88),(R u8 Z146 8)⟩,⟨(R (R Z1119 u21 21) u24 24),Z4632,(R (R Z1119 u21 21) u24 24),(R (R Z1119 u21 21) u24 24)⟩,⟨(R u37 Z1969 37),Z5735,(R u37 Z1969 37),(R u37 Z1969 37)⟩,⟨(R u101 Z2729 101),Z6843,(R u101 Z2729 101),(R u101 Z2729 101)⟩⟩,⟨⟨Z488,Z3718,(R (R Z7651 u24 24) u88 88),Z488⟩,⟨(R u91 Z1385 91),(R Z5092 u78 78),(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨(R (R Z2220 u99 99) u108 108),Z5956,(R (R Z2220 u99 99) u108 108),(R (R Z2220 u99 99) u108 108)⟩,⟨(R u121 Z2935 121),Z6954,(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨Z688,Z3885,(R Z7787 u99 99),Z688⟩,⟨Z1526,Z5272,Z1526,Z1526⟩,⟨Z2382,(R (R Z6354 u24 24) u88 88),Z2382,Z2382⟩,⟨(R u121 Z3144 121),Z7050,(R u121 Z3144 121),(R u121 Z3144 121)⟩⟩,⟨⟨Z927,Z4332,Z927,Z927⟩,⟨Z1750,Z5463,Z1750,Z1750⟩,⟨Z2579,Z6684,Z2579,Z2579⟩,⟨Z3297,(R Z7179 u99 99),Z3297,Z3297⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3326,(R (R Z7234 u24 24) u88 88),(R u65 Z21 65)⟩,⟨(R u91 Z980 91),Z4436,(R u91 Z980 91),(R u91 Z980 91)⟩,⟨Z1833,Z5492,Z1833,Z1833⟩,⟨Z2618,Z6742,Z2618,Z2618⟩⟩,⟨⟨(R u37 (R u1 Z207 1) 37),Z3570,Z7386,(R u37 (R u1 Z207 1) 37)⟩,⟨(R u85 Z1189 85),(R Z4906 u78 78),(R u85 Z1189 85),(R u85 Z1189 85)⟩,⟨(R u57 Z2076 57),Z5776,(R u57 Z2076 57),(R u57 Z2076 57)⟩,⟨(R u120 Z2781 120),Z6879,(R u120 Z2781 120),(R u120 Z2781 120)⟩⟩,⟨⟨(R u91 Z548 91),Z3763,(R (R Z7679 u24 24) u88 88),(R u91 Z548 91)⟩,⟨(R u91 Z1423 91),(R Z5136 u78 78),(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨Z2242,Z6064,Z2242,Z2242⟩,⟨(R u57 Z2955 57),Z6990,(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨(R u80 Z755 80),(R Z4128 u78 78),Z7846,(R u80 Z755 80)⟩,⟨(R u27 Z1559 27),Z5354,(R u27 Z1559 27),(R u27 Z1559 27)⟩,⟨Z2434,(R (R Z6472 u24 24) u88 88),Z2434,Z2434⟩,⟨Z3194,(R (R Z7108 u24 24) u88 88),Z3194,Z3194⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3382,(R Z7261 u99 99),(R u1 Z41 1)⟩,⟨Z1025,Z4508,Z1025,Z1025⟩,⟨(R u101 Z1890 101),Z5601,(R u101 Z1890 101),(R u101 Z1890 101)⟩,⟨Z2662,Z6773,Z2662,Z2662⟩⟩,⟨⟨(R (R Z349 u69 69) u72 72),Z3614,(R Z7524 u108 108),(R (R Z349 u69 69) u72 72)⟩,⟨Z1329,Z5045,Z1329,Z1329⟩,⟨Z2132,Z5800,Z2132,Z2132⟩,⟨(R Z2831 u56 56),Z6901,(R Z2831 u56 56),(R Z2831 u56 56)⟩⟩,⟨⟨(R Z591 u16 16),Z3820,(R Z7701 u99 99),(R Z591 u16 16)⟩,⟨Z1477,(R Z5165 u78 78),Z1477,Z1477⟩,⟨(R u101 Z2316 101),Z6115,(R u101 Z2316 101),(R u101 Z2316 101)⟩,⟨(R u57 (R u27 Z3015 27) 57),(R Z7016 u108 108),(R u57 (R u27 Z3015 27) 57),(R u57 (R u27 Z3015 27) 57)⟩⟩,⟨⟨(R u80 (R (R Z827 u72 72) u78 78) 80),Z4196,(R u80 (R (R Z827 u72 72) u78 78) 80),(R u80 (R (R Z827 u72 72) u78 78) 80)⟩,⟨(R u91 Z1597 91),Z5390,(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨(R u104 Z2475 104),Z6496,(R u104 Z2475 104),(R u104 Z2475 104)⟩,⟨Z3211,Z7133,Z3211,Z3211⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3436,(R Z7311 u99 99),(R u1 Z89 1)⟩,⟨(R u85 Z1083 85),Z4580,(R u85 Z1083 85),(R u85 Z1083 85)⟩,⟨(R u37 Z1915 37),Z5677,(R u37 Z1915 37),(R u37 Z1915 37)⟩,⟨(R u120 Z2686 120),(R (R Z6823 u24 24) u88 88),(R u120 Z2686 120),(R u120 Z2686 120)⟩⟩,⟨⟨(R u65 Z450 65),Z3649,(R (R Z7638 u24 24) u88 88),(R u65 Z450 65)⟩,⟨(R u27 Z1364 27),(R Z5078 u78 78),(R u27 Z1364 27),(R u27 Z1364 27)⟩,⟨(R Z2167 u108 108),Z5845,(R Z2167 u108 108),(R Z2167 u108 108)⟩,⟨(R u120 (R Z2907 u88 88) 120),(R Z6923 u99 99),(R u120 (R Z2907 u88 88) 120),(R u120 (R Z2907 u88 88) 120)⟩⟩,⟨⟨Z660,Z3864,Z7755,Z660⟩,⟨Z1509,(R Z5192 u78 78),Z1509,Z1509⟩,⟨Z2354,(R (R Z6245 u24 24) u88 88),Z2354,Z2354⟩,⟨(R Z3103 u108 108),Z7033,(R Z3103 u108 108),(R Z3103 u108 108)⟩⟩,⟨⟨Z896,Z4276,Z896,Z896⟩,⟨(R u37 (R u1 Z1672 1) 37),Z5416,(R u37 (R u1 Z1672 1) 37),(R u37 (R u1 Z1672 1) 37)⟩,⟨Z2552,(R Z6600 u99 99),Z2552,Z2552⟩,⟨Z3276,Z7158,Z3276,Z3276⟩⟩⟩,⟨⟨⟨(R u8 Z160 8),Z3495,Z7347,(R u8 Z160 8)⟩,⟨(R u85 Z1129 85),Z4652,(R u85 Z1129 85),(R u85 Z1129 85)⟩,⟨(R u37 Z1973 37),Z5753,(R u37 Z1973 37),(R u37 Z1973 37)⟩,⟨(R u101 Z2738 101),(R Z6851 u99 99),(R u101 Z2738 101),(R u101 Z2738 101)⟩⟩,⟨⟨Z501,Z3727,(R (R (R Z7656 u24 24) u88 88) u99 99),Z501⟩,⟨(R u91 Z1390 91),(R Z5099 u78 78),(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨Z2226,(R (R Z5983 u24 24) u88 88),Z2226,Z2226⟩,⟨(R u121 Z2939 121),Z6958,(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨(R Z692 u16 16),Z4056,(R Z7794 u99 99),(R Z692 u16 16)⟩,⟨Z1531,Z5278,Z1531,Z1531⟩,⟨Z2389,(R (R Z6449 u24 24) u88 88),Z2389,Z2389⟩,⟨Z3158,Z7057,Z3158,Z3158⟩⟩,⟨⟨Z931,Z4360,Z931,Z931⟩,⟨Z1760,Z5467,Z1760,Z1760⟩,⟨Z2583,Z6713,Z2583,Z2583⟩,⟨(R u120 Z3301 120),Z7184,(R u120 Z3301 120),(R u120 Z3301 120)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3341,Z7238,(R u65 Z26 65)⟩,⟨Z993,Z4452,Z993,Z993⟩,⟨(R u104 Z1857 104),Z5497,(R u104 Z1857 104),(R u104 Z1857 104)⟩,⟨Z2642,Z6753,Z2642,Z2642⟩⟩,⟨⟨(R u8 Z262 8),Z3577,Z7392,(R u8 Z262 8)⟩,⟨(R Z1199 u88 88),Z5014,(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨(R u121 Z2100 121),Z5786,(R u121 Z2100 121),(R u121 Z2100 121)⟩,⟨(R u120 Z2792 120),Z6884,(R u120 Z2792 120),(R u120 Z2792 120)⟩⟩,⟨⟨(R u91 Z557 91),Z3784,(R (R Z7683 u24 24) u88 88),(R u91 Z557 91)⟩,⟨(R u91 Z1427 91),(R Z5150 u78 78),(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨Z2247,Z6080,Z2247,Z2247⟩,⟨(R u121 Z2975 121),Z6996,(R u121 Z2975 121),(R u121 Z2975 121)⟩⟩,⟨⟨(R u80 Z760 80),(R Z4144 u78 78),(R u80 Z760 80),(R u80 Z760 80)⟩,⟨(R u27 Z1566 27),Z5366,(R u27 Z1566 27),(R u27 Z1566 27)⟩,⟨Z2441,(R (R Z6477 u24 24) u88 88),Z2441,Z2441⟩,⟨Z3199,(R (R Z7113 u24 24) u88 88),Z3199,Z3199⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3395,(R Z7274 u108 108),(R u1 Z45 1)⟩,⟨Z1035,Z4524,Z1035,Z1035⟩,⟨(R u101 Z1895 101),Z5617,(R u101 Z1895 101),(R u101 Z1895 101)⟩,⟨(R Z2670 u56 56),Z6777,(R Z2670 u56 56),(R Z2670 u56 56)⟩⟩,⟨⟨(R (R (R (R u8 Z377 8) u16 16) u24 24) u40 40),Z3619,(R (R Z7532 u99 99) u108 108),(R (R (R (R u8 Z377 8) u16 16) u24 24) u40 40)⟩,⟨Z1345,(R Z5061 u78 78),Z1345,Z1345⟩,⟨Z2140,Z5805,Z2140,Z2140⟩,⟨(R u120 Z2836 120),Z6907,(R u120 Z2836 120),(R u120 Z2836 120)⟩⟩,⟨⟨(R u80 Z602 80),Z3830,Z7728,(R u80 Z602 80)⟩,⟨(R u85 Z1487 85),(R Z5175 u78 78),(R u85 Z1487 85),(R u85 Z1487 85)⟩,⟨Z2325,(R (R Z6124 u24 24) u88 88),Z2325,Z2325⟩,⟨(R u121 (R u91 Z3041 91) 121),(R Z7021 u108 108),(R u121 (R u91 Z3041 91) 121),(R u121 (R u91 Z3041 91) 121)⟩⟩,⟨⟨(R u1 Z833 1),Z4216,(R u1 Z833 1),(R u1 Z833 1)⟩,⟨(R Z1628 u24 24),Z5396,(R Z1628 u24 24),(R Z1628 u24 24)⟩,⟨(R u57 Z2490 57),Z6516,(R u57 Z2490 57),(R u57 Z2490 57)⟩,⟨Z3258,(R (R Z7138 u99 99) u108 108),Z3258,Z3258⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3443,(R (R Z7333 u24 24) u88 88),(R u1 Z104 1)⟩,⟨(R u85 (R Z1093 u69 69) 85),Z4596,(R u85 (R Z1093 u69 69) 85),(R u85 (R Z1093 u69 69) 85)⟩,⟨(R u104 (R u101 Z1935 101) 104),Z5691,(R u104 (R u101 Z1935 101) 104),(R u104 (R u101 Z1935 101) 104)⟩,⟨(R u120 Z2691 120),(R (R Z6827 u24 24) u88 88),(R u120 Z2691 120),(R u120 Z2691 120)⟩⟩,⟨⟨Z472,Z3665,(R (R Z7642 u24 24) u88 88),Z472⟩,⟨(R u27 Z1377 27),(R Z5082 u78 78),(R u27 Z1377 27),(R u27 Z1377 27)⟩,⟨Z2175,Z5854,Z2175,Z2175⟩,⟨(R u57 Z2924 57),Z6928,(R u57 Z2924 57),(R u57 Z2924 57)⟩⟩,⟨⟨(R (R Z669 u69 69) u78 78),Z3874,Z7764,(R (R Z669 u69 69) u78 78)⟩,⟨Z1513,Z5212,Z1513,Z1513⟩,⟨Z2367,Z6254,Z2367,Z2367⟩,⟨(R u57 Z3112 57),Z7037,(R u57 Z3112 57),(R u57 Z3112 57)⟩⟩,⟨⟨Z908,Z4292,Z908,Z908⟩,⟨(R u101 (R u65 Z1704 65) 101),Z5435,(R u101 (R u65 Z1704 65) 101),(R u101 (R u65 Z1704 65) 101)⟩,⟨Z2558,(R Z6636 u108 108),Z2558,Z2558⟩,⟨(R Z3285 u56 56),Z7163,(R Z3285 u56 56),(R Z3285 u56 56)⟩⟩⟩,⟨⟨⟨Z176,Z3512,Z7360,Z176⟩,⟨Z1139,Z4672,Z1139,Z1139⟩,⟨(R u104 (R u101 Z1988 101) 104),Z5758,(R u104 (R u101 Z1988 101) 104),(R u104 (R u101 Z1988 101) 104)⟩,⟨(R u101 (R u85 Z2746 85) 101),(R Z6863 u108 108),(R u101 (R u85 Z2746 85) 101),(R u101 (R u85 Z2746 85) 101)⟩⟩,⟨⟨(R Z508 u78 78),Z3745,(R (R (R Z7667 u24 24) u88 88) u108 108),(R Z508 u78 78)⟩,⟨Z1394,(R Z5109 u78 78),Z1394,Z1394⟩,⟨Z2230,Z6006,Z2230,Z2230⟩,⟨(R u121 Z2943 121),(R (R (R Z6975 u24 24) u88 88) u108 108),(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨Z724,Z4076,(R Z7821 u108 108),Z724⟩,⟨Z1539,Z5296,Z1539,Z1539⟩,⟨Z2404,(R (R Z6453 u24 24) u88 88),Z2404,Z2404⟩,⟨Z3172,Z7062,Z3172,Z3172⟩⟩,⟨⟨Z935,Z4380,Z935,Z935⟩,⟨Z1773,Z5472,Z1773,Z1773⟩,⟨Z2587,Z6720,Z2587,Z2587⟩,⟨(R u120 Z3305 120),(R (R Z7203 u24 24) u88 88),(R u120 Z3305 120),(R u120 Z3305 120)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p40681 ok40681)
