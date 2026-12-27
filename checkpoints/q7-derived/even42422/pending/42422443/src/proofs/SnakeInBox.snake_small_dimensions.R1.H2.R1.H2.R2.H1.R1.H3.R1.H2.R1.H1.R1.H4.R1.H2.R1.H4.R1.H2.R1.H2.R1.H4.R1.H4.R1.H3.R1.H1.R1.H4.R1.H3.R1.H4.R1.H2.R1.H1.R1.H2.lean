import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1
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
private def s32811 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3244315) (lf 57349) (lf 57349)) (node (lf 11745435815) (lf 1135023667417153620) (lf 11745435815) (lf 11745435815)) (node (lf 1695939) (lf 9150593972437638709312) (lf 1695939) (lf 1695939)) (node (lf 1925227) (lf 8707745986390446866446) (lf 1925227) (lf 1925227))) (node (node (lf 1812111379) (lf 3424597) (lf 1812111379) (lf 1812111379)) (node (lf 7583703085) (lf 1008892084880769052) (lf 7583703085) (lf 7583703085)) (node (lf 14295802005) (lf 9372081032898448162936) (lf 14295802005) (lf 14295802005)) (node (lf 7584194609) (lf 8781370839695903424538) (lf 7584194609) (lf 7584194609))) (node (node (lf 10404369013426501148690) (lf 878297595049787416) (lf 10404369013426501148690) (lf 10404369013426501148690)) (node (lf 12953526453) (lf 9371846796239801221150) (lf 12953526453) (lf 12953526453)) (node (lf 53332555767837) (lf 882803943993278496) (lf 53332555767837) (lf 53332555767837)) (node (lf 2023655) (lf 8707655926492527198244) (lf 2023655) (lf 2023655))) (node (node (lf 2214846493) (lf 131948912074796) (lf 2214846493) (lf 2214846493)) (node (lf 96718788228421268019740704) (lf 1026926274868150316) (lf 96718788228421268019740704) (lf 96718788228421268019740704)) (node (lf 15504023779) (lf 135804584968272) (lf 15504023779) (lf 15504023779)) (node (lf 70927023808609) (lf 1153051255569743952) (lf 70927023808609) (lf 70927023808609)))) (node (node (node (lf 565253) (lf 3391797) (lf 565253) (lf 565253)) (node (lf 11879653541) (lf 1080989267981631588) (lf 11879653541) (lf 11879653541)) (node (lf 761933) (lf 8855446071655795523656) (lf 761933) (lf 761933)) (node (lf 68726792478765) (lf 9445723835731228196878) (lf 68726792478765) (lf 68726792478765))) (node (node (lf 83418980840616371454885892) (lf 3318163) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 483379) (lf 8412580074508629049372) (lf 483379) (lf 483379)) (node (lf 14430036119) (lf 792711603165724686) (lf 14430036119) (lf 14430036119)) (node (lf 958515) (lf 1071941381092147226) (lf 958515) (lf 958515))) (node (node (lf 51129505521685) (lf 107212853051420) (lf 51129505521685) (lf 51129505521685)) (node (lf 16845889723) (lf 1035920280117411880) (lf 16845889723) (lf 16845889723)) (node (lf 9298154428528259072156) (lf 792723697793630244) (lf 9298154428528259072156) (lf 9298154428528259072156)) (node (lf 16980598971) (lf 8117450194722365145136) (lf 16980598971) (lf 16980598971))) (node (node (lf 6510092321) (lf 1144021519413788718) (lf 6510092321) (lf 6510092321)) (node (lf 1597507) (lf 1135023662652096556) (lf 1597507) (lf 1597507)) (node (lf 130307497681061) (lf 6051198666989325418510) (lf 130307497681061) (lf 130307497681061)) (lf 141304359002353))) (node (node (node (lf 11342651527) (lf 3522875) (lf 11342651527) (lf 11342651527)) (node (lf 61027123601455) (lf 1026904284635430936) (lf 61027123601455) (lf 61027123601455)) (node (lf 14966972615) (lf 9298185950421209350228) (lf 14966972615) (lf 14966972615)) (node (lf 1135037413930598604) (lf 8117288049742616723476) (lf 1135037413930598604) (lf 1135037413930598604))) (node (node (lf 14429659287) (lf 3309935) (lf 14429659287) (lf 14429659287)) (node (lf 16443154597) (lf 8265105201110486532124) (lf 16443154597) (lf 16443154597)) (node (lf 14295834777) (lf 1112511163281424398) (lf 14295834777) (lf 14295834777)) (node (lf 1859795) (lf 8117360113933724549152) (lf 1859795) (lf 1859795))) (node (node (lf 18144022454287) (lf 878307491057238046) (lf 18144022454287) (lf 18144022454287)) (node (lf 105565599989916) (lf 9298059825442386935848) (lf 105565599989916) (lf 105565599989916)) (node (lf 9371954918371161194702) (lf 96762392371248) (lf 9371954918371161194702) (lf 9371954918371161194702)) (node (lf 139105067180253) (lf 8191345257408394657840) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 1335331) (lf 1008913531397734458) (lf 1335331) (lf 1335331)) (node (lf 954875284611965122) (lf 1117019159478976556) (lf 954875284611965122) (lf 954875284611965122)) (node (lf 6912794663) (lf 9445426598155821203470) (lf 6912794663) (lf 6912794663)) (lf 9482770506747171700960))) (node (node (node (lf 95668115988614) (lf 3227975) (lf 95668115988614) (lf 95668115988614)) (node (lf 12819226767) (lf 9150296715071022415900) (lf 12819226767) (lf 12819226767)) (node (lf 51132995624981) (lf 9298240000213807661152) (lf 51132995624981) (lf 51132995624981)) (node (lf 8855513644349823500462) (lf 891794095449096212) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 10805780631) (lf 3219847) (lf 10805780631) (lf 10805780631)) (node (lf 1564823) (lf 9372026939125384740892) (lf 1564823) (lf 1564823)) (node (lf 6376087579) (lf 135799618797588) (lf 6376087579) (lf 6376087579)) (node (lf 16712114405) (lf 990879885126402080) (lf 16712114405) (lf 16712114405))) (node (node (lf 105014166282383) (lf 963877533915988008) (lf 105014166282383) (lf 105014166282383)) (node (lf 12953575611) (lf 9372026945722454507560) (lf 12953575611) (lf 12953575611)) (node (lf 70925010214945) (lf 135802840023108) (lf 70925010214945) (lf 70925010214945)) (node (lf 115457138711704186634616894) (lf 8707863109667572662340) (lf 115457138711704186634616894) (lf 115457138711704186634616894))) (node (node (lf 88255274414894044026257412) (lf 954873085252239432) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 4899528773) (lf 7822284277342989189172) (lf 4899528773) (lf 4899528773)) (node (lf 8121016361) (lf 8191093037137563779086) (lf 8121016361) (lf 8121016361)) (lf 3244301)))) (node (node (node (node (lf 548871) (lf 3490077) (lf 548871) (lf 548871)) (node (lf 15503515811) (lf 1035945575126450262) (lf 15503515811) (lf 15503515811)) (node (lf 1925315) (lf 8855473088855513284672) (lf 1925315) (lf 1925315)) (node (lf 13355992209000642732130) (lf 8117459183229922230286) (lf 13355992209000642732130) (lf 13355992209000642732130))) (node (node (lf 14161191059) (lf 3408215) (lf 14161191059) (lf 14161191059)) (node (lf 106114751783081) (lf 1134992876326191132) (lf 106114751783081) (lf 106114751783081)) (node (lf 9003002017000365523092) (lf 135804584968243) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 8657969201) (lf 7305703371390492999706) (lf 8657969201) (lf 8657969201))) (node (node (lf 981871590655615122) (lf 900827138058944536) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 12953526441) (lf 8855446048566051340318) (lf 12953526441) (lf 12953526441)) (node (lf 105181121531399715726983244) (lf 87966299349024) (lf 105181121531399715726983244) (lf 105181121531399715726983244)) (node (lf 13872528070710259515448) (lf 8191237164420267802660) (lf 13872528070710259515448) (lf 13872528070710259515448))) (node (node (lf 35736342749209) (lf 139651063988268) (lf 35736342749209) (lf 35736342749209)) (node (lf 17248559295) (lf 1008916274136809516) (lf 17248559295) (lf 17248559295)) (node (lf 8634112179769926238370) (lf 130849266335795) (lf 8634112179769926238370) (lf 8634112179769926238370)) (lf 70927023611969))) (node (node (node (lf 4764852231) (lf 3522869) (lf 4764852231) (lf 4764852231)) (node (lf 12550791331) (lf 1080990367493259366) (lf 12550791331) (lf 12550791331)) (node (lf 15906611405) (lf 9150611991234194735176) (lf 15906611405) (lf 15906611405)) (node (lf 68726792429613) (lf 8781713106670514438158) (lf 68726792429613) (lf 68726792429613))) (node (node (lf 810733705035423890) (lf 3514795) (lf 810733705035423890) (lf 810733705035423890)) (node (lf 1532083) (lf 7896107269240841109532) (lf 1532083) (lf 1532083)) (node (lf 16711868629) (lf 882803942785318926) (lf 16711868629) (lf 16711868629)) (node (lf 2023669) (lf 6493992592248802672672) (lf 2023669) (lf 2023669))) (node (node (lf 88521223397525) (lf 878307490923020316) (lf 88521223397525) (lf 88521223397525)) (node (lf 12819325083) (lf 1144006672784916520) (lf 12819325083) (lf 12819325083)) (node (lf 69825498701911) (lf 90165322604580) (lf 69825498701911) (lf 69825498701911)) (node (lf 9372081034554964132026) (lf 9445615768031868780592) (lf 9372081034554964132026) (lf 9372081034554964132026))) (node (node (lf 123705863954585) (lf 963877534721294388) (lf 123705863954585) (lf 123705863954585)) (node (lf 1630403) (lf 1144031961552699436) (lf 1630403) (lf 1630403)) (node (lf 130307497435301) (lf 666610815545278478) (lf 130307497435301) (lf 130307497435301)) (lf 141304358969537))) (node (node (node (lf 13423018118) (lf 3440961) (lf 13423018118) (lf 13423018118)) (node (lf 91277957943850287122137102) (lf 7822284261949826400280) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 14966972559) (lf 9150666041026793046100) (lf 14966972559) (lf 14966972559)) (node (lf 69826572574767) (lf 738671708118220820) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 14429708439) (lf 3424627) (lf 14429708439) (lf 14429708439)) (node (lf 466967) (lf 9150593952646429409308) (lf 466967) (lf 466967)) (node (lf 16711950489) (lf 1071955127135223822) (lf 16711950489) (lf 16711950489)) (node (lf 2007157) (lf 9445525687243228184608) (lf 2007157) (lf 2007157))) (node (node (lf 34636696870927) (lf 1026927928028200990) (lf 34636696870927) (lf 34636696870927)) (node (lf 138550948823196) (lf 8855392010868080934952) (lf 138550948823196) (lf 138550948823196)) (node (lf 9371954918370892693662) (lf 990888681219186736) (lf 9371954918370892693662) (lf 9371954918370892693662)) (node (lf 141304224653533) (lf 8707863098672456384560) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 15235063971) (lf 1135014320964337722) (lf 15235063971) (lf 15235063971)) (node (lf 1630279) (lf 1144046255204073516) (lf 1630279) (lf 1630279)) (node (lf 1108016365720846502) (lf 7305631307199385174030) (lf 1108016365720846502) (lf 1108016365720846502)) (lf 9482770504547611443392))) (node (node (node (lf 927837191354310790) (lf 3195211) (lf 927837191354310790) (lf 927837191354310790)) (node (lf 8781505959783715618958) (lf 6862945485923151052828) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 64327672045589) (lf 8855473108646722584676) (lf 64327672045589) (lf 64327672045589)) (node (lf 1974385) (lf 1062930883168305172) (lf 1974385) (lf 1974385))) (node (node (lf 10805780629) (lf 3441021) (lf 10805780629) (lf 10805780629)) (node (lf 2023575) (lf 756691601769955358) (lf 2023575) (lf 2023575)) (node (lf 14832853203) (lf 792718200235491354) (lf 14832853203) (lf 14832853203)) (node (lf 16980549845) (lf 1153009474127659040) (lf 16980549845) (lf 16980549845))) (node (node (lf 122606218076311) (lf 1080971124227833896) (lf 122606218076311) (lf 122606218076311)) (node (lf 12819325103) (lf 864786790262095916) (lf 12819325103) (lf 12819325103)) (node (lf 123710025212065) (lf 1071964475467087940) (lf 123710025212065) (lf 123710025212065)) (node (lf 140203773386943) (lf 1062958370958999622) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 125906229436579) (lf 1035937878545055816) (lf 125906229436579) (lf 125906229436579)) (node (lf 13490512069) (lf 8855392020763685584954) (lf 13490512069) (lf 13490512069)) (node (lf 7584129065) (lf 7231916388498450808846) (lf 7584129065) (lf 7584129065)) (lf 3162383)))) (node (node (node (node (lf 1335431) (lf 3309861) (lf 1335431) (lf 1335431)) (node (lf 8486285992611741450374) (lf 1144031966183538774) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 5436448837) (lf 9298276011418640646208) (lf 5436448837) (lf 5436448837)) (node (lf 1941739) (lf 990869989521752078) (lf 1941739) (lf 1941739))) (node (node (lf 1220629) (lf 3178845) (lf 1220629) (lf 1220629)) (node (lf 105564995961000) (lf 9150368772665060474908) (lf 105564995961000) (lf 105564995961000)) (node (lf 12618104422856248672278) (lf 806229005224329230) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 141303419363505) (lf 8707655920994969059354) (lf 141303419363505) (lf 141303419363505))) (node (node (lf 1286173) (lf 1026927927625547800) (lf 1286173) (lf 1286173)) (node (lf 16711622825) (lf 9298239963929923944478) (lf 16711622825) (lf 16711622825)) (node (lf 105181121531399715324264476) (lf 990879885126164512) (lf 105181121531399715324264476) (lf 105181121531399715324264476)) (node (lf 1153058410315284664) (lf 999889283538616356) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 53330676293663) (lf 900827139535339566) (lf 53330676293663) (lf 53330676293663)) (node (lf 12953526433) (lf 1117002666804314156) (lf 12953526433) (lf 12953526433)) (node (lf 59930162520101) (lf 140754065293392) (lf 59930162520101) (lf 59930162520101)) (lf 70926889525345))) (node (node (node (lf 1237127) (lf 3473719) (lf 1237127) (lf 1237127)) (node (lf 15704998050) (lf 1117024662070427760) (lf 15704998050) (lf 15704998050)) (node (lf 6376005711) (lf 9371981927318366765128) (lf 6376005711) (lf 6376005711)) (node (lf 110016824881924623630434348) (lf 7305604288900155785236) (lf 110016824881924623630434348) (lf 110016824881924623630434348))) (node (node (lf 954862087519273109) (lf 3178861) (lf 954862087519273109) (lf 954862087519273109)) (node (lf 31339638464533) (lf 8855337961075482624028) (lf 31339638464533) (lf 31339638464533)) (node (lf 15101255833) (lf 1112497969141694478) (lf 15101255833) (lf 15101255833)) (node (lf 2007219) (lf 8117306070738196004896) (lf 2007219) (lf 2007219))) (node (node (lf 121506572230805) (lf 1008913529384468508) (lf 121506572230805) (lf 121506572230805)) (node (lf 16980123835) (lf 7822257249148155150376) (lf 16980123835) (lf 16980123835)) (node (lf 105784551419033653416149022) (lf 1112518861339328548) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 70926889492573) (lf 8707755012281399296048) (lf 70926889492573) (lf 70926889492573))) (node (node (lf 123708011454621) (lf 1080971125033140276) (lf 123708011454621) (lf 123708011454621)) (node (lf 55531042054213) (lf 1117015860944044076) (lf 55531042054213) (lf 55531042054213)) (node (lf 1062975421309026468) (lf 9445399576558056931342) (lf 1062975421309026468) (lf 1062975421309026468)) (lf 141304224751857))) (node (node (node (lf 368669) (lf 3178821) (lf 368669) (lf 368669)) (node (lf 16040468655) (lf 8486529178191163850776) (lf 16040468655) (lf 16040468655)) (node (lf 7584096337) (lf 9372062998708729348180) (lf 7584096337) (lf 7584096337)) (node (lf 110621361578709332567638062) (lf 792714903646765076) (lf 110621361578709332567638062) (lf 110621361578709332567638062))) (node (node (lf 1261025489527685140) (lf 3375481) (lf 1261025489527685140) (lf 1261025489527685140)) (node (lf 1564857) (lf 9150611967044938924060) (lf 1564857) (lf 1564857)) (node (lf 1117015867253227672) (lf 1112473780288176148) (lf 1117015867253227672) (lf 1117015867253227672)) (node (lf 8121131061) (lf 8191237162221244547104) (lf 8121131061) (lf 8121131061))) (node (node (lf 86441664369572614550798358) (lf 1135014319085289502) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 4362592287) (lf 9298167911833444024360) (lf 4362592287) (lf 4362592287)) (node (lf 70925010329693) (lf 1062947930162167856) (lf 70925010329693) (lf 70925010329693)) (node (lf 16980549853) (lf 9445804919216218685488) (lf 16980549853) (lf 16980549853))) (node (node (lf 29140078370853) (lf 963877535526600768) (lf 29140078370853) (lf 29140078370853)) (node (lf 98531217785703672605851654) (lf 8855274920576303972398) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 7584145509) (lf 8707583856803861233678) (lf 7584145509) (lf 7584145509)) (lf 3260675))) (node (node (node (lf 3288604687) (lf 3178833) (lf 3288604687) (lf 3288604687)) (node (lf 3288719405) (lf 8412471988117571960860) (lf 3288719405) (lf 3288719405)) (node (lf 12544308434414017740820) (lf 9150666050922397696102) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 62129856946225) (lf 8707854076080038838292) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 1319065) (lf 3383707) (lf 1319065) (lf 1319065)) (node (lf 3825639465) (lf 900806791724892190) (lf 3825639465) (lf 3825639465)) (node (lf 16846151899) (lf 98416626106394) (lf 16846151899) (lf 16846151899)) (node (lf 16443416757) (lf 9445723845626832846880) (lf 16443416757) (lf 16443416757))) (node (node (lf 7010483411371519295630) (lf 107214463729708) (lf 7010483411371519295630) (lf 7010483411371519295630)) (node (lf 17114325167) (lf 1144009971319816236) (lf 17114325167) (lf 17114325167)) (node (lf 17248821469) (lf 108863664291910) (lf 17248821469) (lf 17248821469)) (node (lf 9445881518900173848766) (lf 999920069864292432) (lf 9445881518900173848766) (lf 9445881518900173848766))) (node (node (lf 1026919682362613922) (lf 1144024264971190339) (lf 1026919682362613922) (lf 1026919682362613922)) (node (lf 745551) (lf 8855473085556978401338) (lf 745551) (lf 745551)) (node (lf 8121098313) (lf 8191147080333092323342) (lf 8121098313) (lf 8121098313)) (lf 3277077)))) (node (node (node (node (lf 1597603) (lf 3440943) (lf 1597603) (lf 1597603)) (node (lf 97318121824421) (lf 1117015865977405536) (lf 97318121824421) (lf 97318121824421)) (node (lf 6241755205) (lf 9298113886230101524552) (lf 6241755205) (lf 6241755205)) (node (lf 2056427) (lf 1152999578523009038) (lf 2056427) (lf 2056427))) (node (node (lf 46732801187861) (lf 3293533) (lf 46732801187861) (lf 46732801187861)) (node (lf 1080969475564880040) (lf 8486340029205837201436) (lf 1080969475564880040) (lf 1080969475564880040)) (node (lf 14430134471) (lf 738668407637180430) (lf 14430134471) (lf 14430134471)) (node (lf 140753663541424) (lf 8117459189826991996954) (lf 140753663541424) (lf 140753663541424))) (node (node (lf 1946378261) (lf 1135014318682636312) (lf 1946378261) (lf 1946378261)) (node (lf 1414197357364863026) (lf 837761893560320040) (lf 1414197357364863026) (lf 1414197357364863026)) (node (lf 9298167940976811344076) (lf 1112518861070893088) (lf 9298167940976811344076) (lf 9298167940976811344076)) (node (lf 8389615675) (lf 8707854084876131860516) (lf 8389615675) (lf 8389615675))) (node (node (lf 6509830173) (lf 1026927929101942830) (lf 6509830173) (lf 6509830173)) (node (lf 106115288670369) (lf 1008922871206674476) (lf 106115288670369) (lf 106115288670369)) (node (lf 7852564517) (lf 1153052358504087662) (lf 7852564517) (lf 7852564517)) (lf 70926621089857))) (node (node (node (lf 11208351879) (lf 3391803) (lf 11208351879) (lf 11208351879)) (node (lf 7315267629) (lf 1144050657881211000) (lf 7315267629) (lf 7315267629)) (node (lf 5302181903) (lf 9298276015816687157320) (lf 5302181903) (lf 5302181903)) (node (lf 9298240007368016167116) (lf 6493974571253223391252) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 5838725143) (lf 3309933) (lf 5838725143) (lf 5838725143)) (node (lf 12416622757) (lf 8265096193911231774748) (lf 12416622757) (lf 12416622757)) (node (lf 15101239497) (lf 990869989521514510) (lf 15101239497) (lf 15101239497)) (node (lf 2023603) (lf 9445471644047699640352) (lf 2023603) (lf 2023603))) (node (node (lf 14832378013) (lf 1116999920441557020) (lf 14832378013) (lf 14832378013)) (node (lf 12953493661) (lf 8412616109902717845544) (lf 12953493661) (lf 12953493661)) (node (lf 140202833862871) (lf 1112496871911751728) (lf 140202833862871) (lf 140202833862871)) (node (lf 14020088513050675347548) (lf 999895880608383024) (lf 14020088513050675347548) (lf 14020088513050675347548))) (node (node (lf 8265006124671624773784) (lf 878307492936286266) (lf 8265006124671624773784) (lf 8265006124671624773784)) (node (lf 97926681115941660810297348) (lf 1080989262411497516) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1892455) (lf 7231817309306648477710) (lf 1892455) (lf 1892455)) (lf 141303956250849))) (node (node (node (lf 3154370575) (lf 3293509) (lf 3154370575) (lf 3154370575)) (node (lf 131404458762415) (lf 6198817663272125448220) (lf 131404458762415) (lf 131404458762415)) (node (lf 14430134419) (lf 8855464099248444571744) (lf 14430134419) (lf 14430134419)) (node (lf 140203907735727) (lf 8781442893991406600212) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 1261038684137005076) (lf 3473785) (lf 1261038684137005076) (lf 1261038684137005076)) (node (lf 1564851) (lf 9298194926834138529820) (lf 1564851) (lf 1564851)) (node (lf 1794139) (lf 882803943187972116) (lf 1794139) (lf 1794139)) (node (lf 7852564565) (lf 891800692518862880) (lf 7852564565) (lf 7852564565))) (node (node (lf 105014166282395) (lf 878304193193394216) (lf 105014166282395) (lf 105014166282395)) (node (lf 8523341883) (lf 8855473075661373751336) (lf 8523341883) (lf 8523341883)) (node (lf 70925010329633) (lf 1112497972765573188) (lf 70925010329633) (lf 70925010329633)) (node (lf 70927023726687) (lf 1062957271447371844) (lf 70927023726687) (lf 70927023726687))) (node (node (lf 88253503491431971867082756) (lf 1080971125838446656) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 8486466154191170060422) (lf 8855392014166615818286) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 8121098343) (lf 7231862345302922264590) (lf 8121098343) (lf 8121098343)) (lf 3547567))) (node (node (node (lf 663585) (lf 3293521) (lf 663585) (lf 663585)) (node (lf 35737416605737) (lf 9297915703657241051164) (lf 35737416605737) (lf 35737416605737)) (node (lf 14832804037) (lf 9372081023002843512934) (lf 14832804037) (lf 14832804037)) (node (lf 70926084202577) (lf 7231844337501482516506) (lf 70926084202577) (lf 70926084202577))) (node (node (lf 10404224882845128286226) (lf 3539327) (lf 10404224882845128286226) (lf 10404224882845128286226)) (node (lf 4362543129) (lf 1026907583170314270) (lf 4362543129) (lf 4362543129)) (node (lf 9224371956933029675162) (lf 738678303241830432) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 974951) (lf 7305703376888051138596) (lf 974951) (lf 974951))) (node (node (lf 8191210140627843072142) (lf 117660831105068) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 11806208975238511067168) (lf 1026922976333217836) (lf 11806208975238511067168) (lf 11806208975238511067168)) (node (lf 1153045214564941984) (lf 120958292295760) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 70927023841393) (lf 1062971565098647632) (lf 70927023841393) (lf 70927023841393))) (node (node (lf 3154452519) (lf 1026937276360065108) (lf 3154452519) (lf 3154452519)) (node (lf 1695949) (lf 9298276008120105762874) (lf 1695949) (lf 1695949)) (node (lf 13282196226605658701896) (lf 7305793436785970806798) (lf 13282196226605658701896) (lf 13282196226605658701896)) (lf 3490073))))) (node (node (node (node (node (lf 286725) (lf 3277083) (lf 286725) (lf 286725)) (node (lf 11342766215) (lf 1144030866671910996) (lf 11342766215) (lf 11342766215)) (node (lf 1794255) (lf 9298167925027583557696) (lf 1794255) (lf 1794255)) (node (lf 7449976939) (lf 8781532962685419290638) (lf 7449976939) (lf 7449976939))) (node (node (lf 5570207763) (lf 3490133) (lf 5570207763) (lf 5570207763)) (node (lf 4362477609) (lf 1026906483658686492) (lf 4362477609) (lf 4362477609)) (node (lf 16443416725) (lf 135800692301860) (lf 16443416725) (lf 16443416725)) (node (lf 70926084186193) (lf 7231862351899992031258) (lf 70926084186193) (lf 70926084186193))) (node (node (lf 102815008792731) (lf 878300893584719896) (lf 102815008792731) (lf 102815008792731)) (node (lf 12416622761) (lf 8855392005370522796062) (lf 12416622761) (lf 12416622761)) (node (lf 68725987057693) (lf 1112496870838009888) (lf 68725987057693) (lf 68725987057693)) (node (lf 2023639) (lf 8781442902787499622436) (lf 2023639) (lf 2023639))) (node (node (lf 35736342749213) (lf 131954482479148) (lf 35736342749213) (lf 35736342749213)) (node (lf 11806492703664302850080) (lf 1080969471201902636) (lf 11806492703664302850080) (lf 11806492703664302850080)) (node (lf 15772459235) (lf 129749620490291) (lf 15772459235) (lf 15772459235)) (node (lf 70927023808577) (lf 1153052355081388112) (lf 70927023808577) (lf 70927023808577)))) (node (node (node (lf 4630683653) (lf 3424565) (lf 4630683653) (lf 4630683653)) (node (lf 12416524453) (lf 1117018065000661092) (lf 12416524453) (lf 12416524453)) (node (lf 893005) (lf 9371954905720602493000) (lf 893005) (lf 893005)) (node (lf 68727060930661) (lf 8707863079980758712334) (lf 68727060930661) (lf 68727060930661))) (node (node (lf 83418980840616371656237060) (lf 3342687) (lf 83418980840616371656237060) (lf 83418980840616371656237060)) (node (lf 417827) (lf 8486367050803601473564) (lf 417827) (lf 417827)) (node (lf 9076798001593970114710) (lf 806241099852414990) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 1007699) (lf 1153006175592775706) (lf 1007699) (lf 1007699))) (node (node (lf 6241394717) (lf 878297595318222876) (lf 6241394717) (lf 6241394717)) (node (lf 1532059) (lf 1080956277062205480) (lf 1532059) (lf 1532059)) (node (lf 9298167940976408625308) (lf 882795694904606756) (lf 9298167940976408625308) (lf 9298167940976408625308)) (node (lf 17114816747) (lf 8191237171017337569328) (lf 17114816747) (lf 17114816747))) (node (node (lf 88521357631641) (lf 878307492533633076) (lf 88521357631641) (lf 88521357631641)) (node (lf 565315) (lf 1144030862041055276) (lf 565315) (lf 565315)) (node (lf 125909316706469) (lf 6493920524759159963662) (lf 125909316706469) (lf 125909316706469)) (lf 141304359002337))) (node (node (node (lf 13490135175) (lf 3350935) (lf 13490135175) (lf 13490135175)) (node (lf 61026184060943) (lf 1035911484024389656) (lf 61026184060943) (lf 61026184060943)) (node (lf 16040714439) (lf 8855473099850629562452) (lf 16040714439) (lf 16040714439)) (node (lf 1135039063399366860) (lf 8781370836397368541204) (lf 1135039063399366860) (lf 1135039063399366860))) (node (node (lf 10671546515) (lf 3482023) (lf 10671546515) (lf 10671546515)) (node (lf 16443154581) (lf 9371909845535072895004) (lf 16443154581) (lf 16443154581)) (node (lf 16711852185) (lf 1062947927880466446) (lf 16711852185) (lf 16711852185)) (node (lf 1859763) (lf 8191147090228696973344) (lf 1859763) (lf 1859763))) (node (node (lf 52229017165851) (lf 900827138461597726) (lf 52229017165851) (lf 52229017165851)) (node (lf 138551351525556) (lf 9371846801737359360040) (lf 138551351525556) (lf 138551351525556)) (node (lf 8265145767599913156766) (lf 98418102501424) (lf 8265145767599913156766) (lf 8265145767599913156766)) (node (lf 16980599021) (lf 8707854091473201627184) (lf 16980599021) (lf 16980599021))) (node (node (lf 10699552943005363372067) (lf 1026927929907249210) (lf 10699552943005363372067) (lf 10699552943005363372067)) (node (lf 1026932878649893058) (lf 1135033558256893996) (lf 1026932878649893058) (lf 1026932878649893058)) (node (lf 131407143526599) (lf 6051252710184853962766) (lf 131407143526599) (lf 131407143526599)) (lf 9482770506747171700928))) (node (node (node (lf 113260302033030) (lf 3293511) (lf 113260302033030) (lf 113260302033030)) (node (lf 16040583343) (lf 9371657643955939688476) (lf 16040583343) (lf 16040583343)) (node (lf 46734814781461) (lf 9372026976508780085344) (lf 46734814781461) (lf 46734814781461)) (node (lf 9372026984762365821102) (lf 8117459186528457113620) (lf 9372026984762365821102) (lf 9372026984762365821102))) (node (node (lf 10805780631) (lf 3375485) (lf 10805780631) (lf 10805780631)) (node (lf 2023615) (lf 9298275991627431346204) (lf 2023615) (lf 2023615)) (node (lf 6107586587) (lf 990873288056397844) (lf 6107586587) (lf 6107586587)) (node (lf 16712114389) (lf 999887084515360800) (lf 16712114389) (lf 16712114389))) (node (node (lf 122606352326799) (lf 1008913530189774888) (lf 122606352326799) (lf 122606352326799)) (node (lf 12953575599) (lf 9298275998224501112872) (lf 12953575599) (lf 12953575599)) (node (lf 12987084341976450695200) (lf 1112511166905303108) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 141304358985967) (lf 9445795923012080205892) (lf 141304358985967) (lf 141304358985967))) (node (node (lf 88255274414894044227608580) (lf 963880284506996808) (lf 88255274414894044227608580) (lf 88255274414894044227608580)) (node (lf 5436416071) (lf 9371846808334429126708) (lf 5436416071) (lf 5436416071)) (node (lf 6912811049) (lf 8707601871202370748430) (lf 6912811049) (lf 6912811049)) (lf 3260685)))) (node (node (node (node (lf 286739) (lf 3490079) (lf 286739) (lf 286739)) (node (lf 11745419399) (lf 1080981571400237142) (lf 11745419399) (lf 11745419399)) (node (lf 1925339) (lf 9150666030031676768320) (lf 1925339) (lf 1925339)) (node (lf 16040960235) (lf 8707754993589701623822) (lf 16040960235) (lf 16040960235))) (node (node (lf 10403111059) (lf 3424599) (lf 10403111059) (lf 10403111059)) (node (lf 132503030849705) (lf 7379481341585722294300) (lf 132503030849705) (lf 132503030849705)) (node (lf 1761367) (lf 135805658841139) (lf 1761367) (lf 1761367)) (node (lf 7583965233) (lf 792718202181648410) (lf 7583965233) (lf 7583965233))) (node (node (lf 981886983952629915) (lf 954870333587488792) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 12953526425) (lf 8855473070163815612446) (lf 12953526425) (lf 12953526425)) (node (lf 105180088500219139439820828) (lf 98417028759584) (lf 105180088500219139439820828) (lf 105180088500219139439820828)) (node (lf 17249018101) (lf 8707745998485074772004) (lf 17249018101) (lf 17249018101))) (node (node (lf 53328528793625) (lf 878300895061114926) (lf 53328528793625) (lf 53328528793625)) (node (lf 106115691323553) (lf 1026930672914726956) (lf 106115691323553) (lf 106115691323553)) (node (lf 1876069) (lf 130853897093200) (lf 1876069) (lf 1876069)) (lf 70926889590897))) (node (node (node (lf 4764917767) (lf 3359031) (lf 4764917767) (lf 4764917767)) (node (lf 12483674274) (lf 1117019164512288870) (lf 12483674274) (lf 12483674274)) (node (lf 129757137707204) (lf 9371972920119112007752) (lf 129757137707204) (lf 129757137707204)) (node (lf 110016824881924623630630988) (lf 9445804900524521013262) (lf 110016824881924623630630988) (lf 110016824881924623630630988))) (node (node (lf 954848893111279762) (lf 3228009) (lf 954848893111279762) (lf 954848893111279762)) (node (lf 1466531) (lf 8265042150715703230492) (lf 1466531) (lf 1466531)) (node (lf 14430150809) (lf 882783600276701198) (lf 14430150809) (lf 14430150809)) (node (lf 2056437) (lf 7231862355198526914592) (lf 2056437) (lf 2056437))) (node (node (lf 10805813403) (lf 900827138327379996) (lf 10805813403) (lf 10805813403)) (node (lf 16845856923) (lf 7822203205952626606120) (lf 16845856923) (lf 16845856923)) (node (lf 53332690001951) (lf 98417297195044) (lf 53332690001951) (lf 53332690001951)) (node (lf 2072701) (lf 891809488611885104) (lf 2072701) (lf 2072701))) (node (node (lf 123708011454623) (lf 1008913530995081268) (lf 123708011454623) (lf 123708011454623)) (node (lf 1728707) (lf 1026943867054456876) (lf 1728707) (lf 1728707)) (node (lf 134705543946405) (lf 8117234003248553295886) (lf 134705543946405) (lf 134705543946405)) (lf 141304358904033))) (node (node (node (lf 13423149190) (lf 3506497) (lf 13423149190) (lf 13423149190)) (node (lf 11879702695) (lf 9371810764144247308312) (lf 11879702695) (lf 11879702695)) (node (lf 16040714383) (lf 9298239993616737894484) (lf 16040714383) (lf 16040714383)) (node (lf 69826438291503) (lf 8707601874500905631764) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 14429642887) (lf 3506547) (lf 14429642887) (lf 14429642887)) (node (lf 516119) (lf 9371954881531346681884) (lf 516119) (lf 516119)) (node (lf 16711753881) (lf 1112519959374577678) (lf 16711753881) (lf 16711753881)) (node (lf 8389599349) (lf 7305793446681575456800) (lf 8389599349) (lf 8389599349))) (node (node (lf 52228882915343) (lf 1035935127282958366) (lf 52228882915343) (lf 52228882915343)) (node (lf 138551351476380) (lf 9150539916047970631720) (lf 138551351476380) (lf 138551351476380)) (node (lf 9371950412022486253726) (lf 1112510066051481648) (lf 9371950412022486253726) (lf 9371950412022486253726)) (node (lf 17249050861) (lf 8781650074967428808752) (lf 17249050861) (lf 17249050861))) (node (node (lf 1368227) (lf 1144021520219095098) (lf 1368227) (lf 1368227)) (node (lf 56630687899719) (lf 1135043453861691436) (lf 56630687899719) (lf 56630687899719)) (node (lf 1108012517094375590) (lf 720654011073822734) (lf 1108012517094375590) (lf 1108012517094375590)) (lf 9482761497348356702400))) (node (node (node (lf 270351) (lf 3260747) (lf 270351) (lf 270351)) (node (lf 1450033) (lf 7379454319987958022172) (lf 1450033) (lf 1450033)) (node (lf 64327135043605) (lf 9150621013826612281444) (lf 64327135043605) (lf 64327135043605)) (node (lf 7584211053) (lf 1071938082557263892) (lf 7584211053) (lf 7584211053))) (node (node (lf 12416393365) (lf 3506557) (lf 12416393365) (lf 12416393365)) (node (lf 9076653869361316282518) (lf 7379454321087469649950) (lf 9076653869361316282518) (lf 9076653869361316282518)) (node (lf 16846135515) (lf 882803943590625306) (lf 16846135515) (lf 16846135515)) (node (lf 16980549813) (lf 8191345248612301635616) (lf 16980549813) (lf 16980549813))) (node (node (lf 105014032031887) (lf 1116999921246863400) (lf 105014032031887) (lf 105014032031887)) (node (lf 12819325087) (lf 1026916379263352876) (lf 12819325087) (lf 12819325087)) (node (lf 17248821471) (lf 1112519962998456388) (lf 17248821471) (lf 17248821471)) (node (lf 9445881521099734106334) (lf 1071965570347958342) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 125906229469349) (lf 1080973874818842696) (lf 125906229469349) (lf 125906229469349)) (node (lf 1646791) (lf 9150539925943575281722) (lf 1646791) (lf 1646791)) (node (lf 8121000009) (lf 7305703364793423233038) (lf 8121000009) (lf 8121000009)) (lf 3211535)))) (node (node (node (node (lf 1597575) (lf 3457321) (lf 1597575) (lf 1597575)) (node (lf 1384489) (lf 1026943873429831776) (lf 1384489) (lf 1384489)) (node (lf 6241787981) (lf 9372062987713613070400) (lf 6241787981) (lf 6241787981)) (node (lf 16846282987) (lf 999877188910710798) (lf 16846282987) (lf 16846282987))) (node (node (lf 29139004497941) (lf 3195229) (lf 29139004497941) (lf 29139004497941)) (node (lf 1080969475564880040) (lf 9297942725255005323292) (lf 1080969475564880040) (lf 1080969475564880040)) (node (lf 12618104419007622332438) (lf 720654009127665678) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 141303419347121) (lf 9445525683944693301274) (lf 141303419347121) (lf 141303419347121))) (node (node (lf 18143888236565) (lf 1035935126880305176) (lf 18143888236565) (lf 18143888236565)) (node (lf 16711622809) (lf 9372026940224896368670) (lf 16711622809) (lf 16711622809)) (node (lf 139103322218709) (lf 1112510064977739808) (lf 139103322218709) (lf 139103322218709)) (node (lf 2056315) (lf 1062939679261327396) (lf 2056315) (lf 2056315))) (node (node (lf 2214830105) (lf 954870335063883822) (lf 2214830105) (lf 2214830105)) (node (lf 12953460897) (lf 1135017065582231596) (lf 12953460897) (lf 12953460897)) (node (lf 7315693637) (lf 1112518865097424988) (lf 7315693637) (lf 7315693637)) (lf 70926889525313))) (node (node (node (lf 1368199) (lf 3506487) (lf 1368199) (lf 1368199)) (node (lf 128655344124066) (lf 1135039060579942512) (lf 128655344124066) (lf 128655344124066)) (node (lf 7449747535) (lf 9150666034429723279432) (lf 7449747535) (lf 7449747535)) (node (lf 110016824881924623227781164) (lf 693635711844433940) (lf 110016824881924623227781164) (lf 110016824881924623227781164))) (node (node (lf 1237015) (lf 3195245) (lf 1237015) (lf 1237015)) (node (lf 11363716797751741530148) (lf 9150485866255372320796) (lf 11363716797751741530148) (lf 11363716797751741530148)) (node (lf 16711868617) (lf 78070694699022) (lf 16711868617) (lf 16711868617)) (node (lf 2056439) (lf 8191093047033168429088) (lf 2056439) (lf 2056439))) (node (node (lf 14832345243) (lf 1026927927893983260) (lf 14832345243) (lf 14832345243)) (node (lf 12550840477) (lf 8855274917277769089064) (lf 12550840477) (lf 12550840477)) (node (lf 105785658228184424664121374) (lf 1112519960850972708) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 14020102025499227619436) (lf 8781541988576371720240) (lf 14020102025499227619436) (lf 14020102025499227619436))) (node (node (lf 123708011454617) (lf 1116999922052169780) (lf 123708011454617) (lf 123708011454617)) (node (lf 97926681115943860034904130) (lf 1135030259721961516) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 1099004218327990436) (lf 5903651735997144842254) (lf 1099004218327990436) (lf 1099004218327990436)) (lf 141304224751841))) (node (node (node (lf 1207006484530167812) (lf 3195205) (lf 1207006484530167812) (lf 1207006484530167812)) (node (lf 97318524477583) (lf 8855464059666025971736) (lf 97318524477583) (lf 97318524477583)) (node (lf 101553901350691461298487368) (lf 9372081013107238862932) (lf 101553901350691461298487368) (lf 101553901350691461298487368)) (node (lf 110621361578709332299202606) (lf 8117360107336654782484) (lf 110621361578709332299202606) (lf 110621361578709332299202606))) (node (node (lf 10330428900450345598996) (lf 3408249) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 1515687) (lf 9298185919634883772444) (lf 1515687) (lf 1515687)) (node (lf 1117010369560772760) (lf 1112477078823108628) (lf 1117010369560772760) (lf 1117010369560772760)) (node (lf 8389566565) (lf 8707745996286051516448) (lf 8389566565) (lf 8389566565))) (node (node (lf 86441664369572614550765582) (lf 1144021518340046878) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (node (lf 8523358271) (lf 8486529186987256873000) (lf 8523358271) (lf 8523358271)) (node (lf 53332690051105) (lf 1112518862144634928) (lf 53332690051105) (lf 53332690051105)) (node (lf 16980484317) (lf 891820483728162884) (lf 16980484317) (lf 16980484317))) (node (node (lf 55528357437477) (lf 1008913531800387648) (lf 55528357437477) (lf 55528357437477)) (node (lf 8486466157489772093634) (lf 9150422825756193669166) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 8121016421) (lf 8781370833098833657870) (lf 8121016421) (lf 8121016421)) (lf 3318163))) (node (node (node (lf 5436088335) (lf 3211601) (lf 5436088335) (lf 5436088335)) (node (lf 3288719401) (lf 8486258964412544385052) (lf 3288719401) (lf 3288719401)) (node (lf 14832804051) (lf 9298240003512342544486) (lf 14832804051) (lf 14832804051)) (node (lf 8657969263) (lf 9445804903823055896596) (lf 8657969263) (lf 8657969263))) (node (node (lf 1515673) (lf 3408255) (lf 1515673) (lf 1515673)) (node (lf 3825639449) (lf 954849988058644510) (lf 3825639449) (lf 3825639449)) (node (lf 14967070875) (lf 135800021450778) (lf 14967070875) (lf 14967070875)) (node (lf 9298276040562678857908) (lf 9445732852826087604256) (lf 9298276040562678857908) (lf 9298276040562678857908))) (node (node (lf 8191075032088930599054) (lf 107214866432044) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 17114325151) (lf 1080962874132037676) (lf 17114325151) (lf 17114325151)) (node (lf 15101304993) (lf 135802974240838) (lf 15101304993) (lf 15101304993)) (node (lf 9408965512754617893054) (lf 1062970465587003472) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 125356406513826) (lf 1144024269602144328) (lf 125356406513826) (lf 125356406513826)) (node (lf 876623) (lf 9150620990736868098106) (lf 876623) (lf 876623)) (node (lf 8121098281) (lf 8707655914397899292686) (lf 8121098281) (lf 8121098281)) (lf 3375385)))) (node (node (node (node (lf 106663500726406) (lf 3457327) (lf 106663500726406) (lf 106663500726406)) (node (lf 11342766245) (lf 1135030264486920288) (lf 11342766245) (lf 11342766245)) (node (lf 7315497029) (lf 9371900862525073948744) (lf 7315497029) (lf 7315497029)) (node (lf 1941613) (lf 8191345238716696985614) (lf 1941613) (lf 1941613))) (node (node (lf 83417800140907063963435012) (lf 3342685) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 131954281685160) (lf 8855274910680699322396) (lf 131954281685160) (lf 131954281685160)) (node (lf 14430134423) (lf 806234502782550030) (lf 14430134423) (lf 14430134423)) (node (lf 140753663525040) (lf 990876586591518746) (lf 140753663525040) (lf 140753663525040))) (node (node (lf 51129237069845) (lf 1144021517937393688) (lf 51129237069845) (lf 51129237069845)) (node (lf 11585104751532957909018) (lf 900812289283031080) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 8265136760400524181660) (lf 1071944679626792992) (lf 8265136760400524181660) (lf 8265136760400524181660)) (node (lf 8523833403) (lf 9445804912619148918820) (lf 8523833403) (lf 8523833403))) (node (node (lf 4362346521) (lf 1035935128356700206) (lf 4362346521) (lf 4362346521)) (node (lf 141300197695649) (lf 1026937269984591916) (lf 141300197695649) (lf 141300197695649)) (node (lf 6778560549) (lf 1153057310265835630) (lf 6778560549) (lf 6778560549)) (lf 70926620958785))) (node (node (node (lf 13355835527) (lf 3440955) (lf 13355835527) (lf 13355835527)) (node (lf 7315234853) (lf 1144052856904466556) (lf 7315234853) (lf 7315234853)) (node (lf 7449862223) (lf 9372081006510169096264) (lf 7449862223) (lf 7449862223)) (node (lf 1135039063399416036) (lf 7231844334202947633172) (lf 1135039063399416036) (lf 1135039063399416036))) (node (node (lf 10268893331) (lf 3342701) (lf 10268893331) (lf 10268893331)) (node (lf 12416622741) (lf 8412670146501176623132) (lf 12416622741) (lf 12416622741)) (node (lf 16711950549) (lf 990890333842407438) (lf 16711950549) (lf 16711950549)) (node (lf 2056419) (lf 7231916398394055458848) (lf 2056419) (lf 2056419))) (node (node (lf 14832345237) (lf 1135014318951071772) (lf 14832345237) (lf 14832345237)) (node (lf 16980123829) (lf 8486403086197690269736) (lf 16980123829) (lf 16980123829)) (node (lf 140202833862863) (lf 891809487940640816) (lf 140202833862863) (lf 140202833862863)) (node (lf 14020102025498824900700) (lf 1062946276331094064) (lf 14020102025498824900700) (lf 14020102025498824900700))) (node (node (lf 1008911880453079196) (lf 900827140340645946) (lf 1008911880453079196) (lf 1008911880453079196)) (node (lf 97926681115943859833552900) (lf 1117018059967332396) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 6913024071) (lf 693632413309550606) (lf 6913024071) (lf 6913024071)) (lf 141303956250817))) (node (node (node (lf 9961593105864873598982) (lf 3342661) (lf 9961593105864873598982) (lf 9961593105864873598982)) (node (lf 131403519221903) (lf 7379409283991684235292) (lf 131403519221903) (lf 131403519221903)) (node (lf 8043744303020015894674) (lf 9298185957018279116896) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 140203773452463) (lf 9445525680646158417940) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 88520954929301) (lf 3506553) (lf 88520954929301) (lf 88520954929301)) (node (lf 1466535) (lf 9371981903129110954012) (lf 1466535) (lf 1466535)) (node (lf 6376104027) (lf 1112496870032703508) (lf 6376104027) (lf 6376104027)) (node (lf 7852564533) (lf 8117459193125526880288) (lf 7852564533) (lf 7852564533))) (node (node (lf 122606352326811) (lf 878307491728326696) (lf 122606352326811) (lf 122606352326811)) (node (lf 4228243487) (lf 9150620980841263448104) (lf 4228243487) (lf 4228243487)) (node (lf 70925010313297) (lf 107757508788275) (lf 70925010313297) (lf 70925010313297)) (node (lf 69826438225983) (lf 1071964470836330564) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 88255274414894044227608610) (lf 1116999922857476160) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 8486466157489704943750) (lf 9150539919346505515054) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 7584145481) (lf 7305649321597894688782) (lf 7584145481) (lf 7584145481)) (lf 3383707))) (node (node (node (lf 663601) (lf 3342675) (lf 663601) (lf 663601)) (node (lf 3288703017) (lf 9371702679952213475356) (lf 3288703017) (lf 3288703017)) (node (lf 16443482325) (lf 9298276037806919712880) (lf 16443482325) (lf 16443482325)) (node (lf 70926084202545) (lf 7305631313796454940698) (lf 70926084202545) (lf 70926084202545))) (node (node (lf 10404368998033204142098) (lf 878287699444989976) (lf 10404368998033204142098) (lf 10404368998033204142098)) (node (lf 8120705081) (lf 1116979577059901470) (lf 8120705081) (lf 8120705081)) (node (lf 1810525) (lf 792721498770374688) (lf 1810525) (lf 1810525)) (node (lf 974935) (lf 792723699739787300) (lf 974935) (lf 974935))) (node (node (lf 8191210140077751713934) (lf 123158389325868) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 11806492703664705568816) (lf 1080966172666970156) (lf 11806492703664705568816) (lf 11806492703664705568816)) (node (lf 1859683) (lf 135804450734160) (lf 1859683) (lf 1859683)) (node (lf 70927023841377) (lf 1071978764487606352) (lf 70927023841377) (lf 70927023841377))) (node (node (lf 6912548903) (lf 1035944475614822484) (lf 6912548903) (lf 6912548903)) (node (lf 1679555) (lf 8855337980866691924032) (lf 1679555) (lf 1679555)) (node (lf 13282160192310947151912) (lf 882783597659455502) (lf 13282160192310947151912) (lf 13282160192310947151912)) (lf 3522841))))) (node (node (node (node (node (lf 155655) (lf 3293467) (lf 155655) (lf 155655)) (node (lf 15503532199) (lf 1008923977362178134) (lf 15503532199) (lf 15503532199)) (node (lf 1925327) (lf 9371954901322555981888) (lf 1925327) (lf 1925327)) (node (lf 7449960547) (lf 9445615749340171108366) (lf 7449960547) (lf 7449960547))) (node (node (lf 10134659219) (lf 3539285) (lf 10134659219) (lf 10134659219)) (node (lf 7583834161) (lf 1080949679992438812) (lf 7583834161) (lf 7583834161)) (node (lf 121510330671253) (lf 135802974158899) (lf 121510330671253) (lf 121510330671253)) (node (lf 70926084186161) (lf 738675006653104154) (lf 70926084186161) (lf 70926084186161))) (node (node (lf 102815008776339) (lf 878304192119652376) (lf 102815008776339) (lf 102815008776339)) (node (lf 12416622745) (lf 9150539910550412492830) (lf 12416622745) (lf 12416622745)) (node (lf 68725718556749) (lf 891800691847618592) (lf 68725718556749) (lf 68725718556749)) (node (lf 2039929) (lf 882795692287361060) (lf 2039929) (lf 2039929))) (node (node (lf 53328528793629) (lf 136352529055788) (lf 53328528793629) (lf 53328528793629)) (node (lf 12953575601) (lf 954873077803057196) (lf 12953575601) (lf 12953575601)) (node (lf 15369789603) (lf 129754385449040) (lf 15369789603) (lf 15369789603)) (node (lf 70927023743073) (lf 9445732885811436437596) (lf 70927023743073) (lf 70927023743073)))) (node (node (node (lf 4630814725) (lf 3473717) (lf 4630814725) (lf 4630814725)) (node (lf 12416589993) (lf 1135032463510175844) (lf 12416589993) (lf 12416589993)) (node (lf 14832738501) (lf 8486529204579442917448) (lf 14832738501) (lf 14832738501)) (node (lf 62129722662957) (lf 8781650056275731136526) (lf 62129722662957) (lf 62129722662957))) (node (node (lf 99516071190675) (lf 3375457) (lf 99516071190675) (lf 99516071190675)) (node (lf 417811) (lf 8855301932278463594524) (lf 417811) (lf 417811)) (node (lf 15101255893) (lf 1112485874513608718) (lf 15101255893) (lf 15101255893)) (node (lf 679987) (lf 8707854079378573721626) (lf 679987) (lf 679987))) (node (node (lf 6241361941) (lf 878300893853155356) (lf 6241361941) (lf 6241361941)) (node (lf 2056379) (lf 1116985074618040360) (lf 2056379) (lf 2056379)) (node (lf 1826911) (lf 1112496871106445348) (lf 1826911) (lf 1826911)) (node (lf 17114816731) (lf 8707746005082144538672) (lf 17114816731) (lf 17114816731))) (node (node (lf 123705863954589) (lf 900827139937992756) (lf 123705863954589) (lf 123705863954589)) (node (lf 581699) (lf 1008923970718318636) (lf 581699) (lf 581699)) (node (lf 134706081079493) (lf 7231790287708884205582) (lf 134706081079493) (lf 134706081079493)) (lf 141304359002305))) (node (node (node (lf 13490266265) (lf 3375425) (lf 13490266265) (lf 13490266265)) (node (lf 11142112670088899641358) (lf 1080947480969183256) (lf 11142112670088899641358) (lf 11142112670088899641358)) (node (lf 13893165199) (lf 9150621005030519259220) (lf 13893165199) (lf 13893165199)) (node (lf 1957999) (lf 6493992585651732906004) (lf 1957999) (lf 1957999))) (node (node (lf 14429642899) (lf 3359091) (lf 14429642899) (lf 14429642899)) (node (lf 9002839869819446395028) (lf 8412724189696705167388) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 16711950537) (lf 1112518859862933518) (lf 16711950537) (lf 16711950537)) (node (lf 1728691) (lf 8707655924293503942688) (lf 1728691) (lf 1728691))) (node (node (lf 52229017165839) (lf 954870333990141982) (lf 52229017165839) (lf 52229017165839)) (node (lf 1135012671697354908) (lf 8265096200508301541416) (lf 1135012671697354908) (lf 1135012671697354908)) (node (lf 9371954918371161194654) (lf 96765009854512) (lf 9371954918371161194654) (lf 9371954918371161194654)) (node (lf 16980599005) (lf 8781641067768174051376) (lf 16980599005) (lf 16980599005))) (node (node (lf 11208532131) (lf 1080971125435793466) (lf 11208532131) (lf 11208532131)) (node (lf 1026937276696404162) (lf 1117024657037197356) (lf 1026937276696404162) (lf 1026937276696404162)) (node (lf 131407143297191) (lf 6493974567954688507918) (lf 131407143297191) (lf 131407143297191)) (lf 9482770506747171569856))) (node (node (node (lf 113261375774854) (lf 3342663) (lf 113261375774854) (lf 113261375774854)) (node (lf 16040452239) (lf 756690502258327580) (lf 16040452239) (lf 16040452239)) (node (lf 64327672045637) (lf 9298276029010826690656) (lf 64327672045637) (lf 64327672045637)) (node (lf 9372026984762097385646) (lf 990873288056635412) (lf 9372026984762097385646) (lf 9372026984762097385646))) (node (node (lf 1253527) (lf 3391869) (lf 1253527) (lf 1253527)) (node (lf 1368215) (lf 9372062967922403770396) (lf 1368215) (lf 1368215)) (node (lf 8255135771) (lf 990873289868673044) (lf 8255135771) (lf 8255135771)) (node (lf 16712114357) (lf 1062937480238071840) (lf 16712114357) (lf 16712114357))) (node (node (lf 122608365609119) (lf 1026927928699289640) (lf 122608365609119) (lf 122608365609119)) (node (lf 12953575583) (lf 9372062974519473537064) (lf 12953575583) (lf 12953575583)) (node (lf 12987084341976316379168) (lf 1062957276212330564) (lf 12987084341976316379168) (lf 12987084341976316379168)) (node (lf 141304358985951) (lf 990900775847329862) (lf 141304358985951) (lf 141304358985951))) (node (node (lf 99517145063587) (lf 1008916280780783688) (lf 99517145063587) (lf 99517145063587)) (node (lf 5436416069) (lf 9372026952319524274228) (lf 5436416069) (lf 5436416069)) (node (lf 8121098341) (lf 8781388847497343172622) (lf 8121098341) (lf 8121098341)) (lf 3293453)))) (node (node (node (node (lf 9518817198302440767492) (lf 3457315) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 15503581351) (lf 1117010368419266646) (lf 15503581351) (lf 15503581351)) (node (lf 1053962173398220994) (lf 9298239982621621616704) (lf 1053962173398220994) (lf 1053962173398220994)) (node (lf 15906726115) (lf 8781541969884674048014) (lf 15906726115) (lf 15906726115))) (node (node (lf 14161207443) (lf 3490135) (lf 14161207443) (lf 14161207443)) (node (lf 132504104607919) (lf 8412499009715336232988) (lf 132504104607919) (lf 132504104607919)) (node (lf 52232641470535) (lf 140754065293363) (lf 52232641470535) (lf 52232641470535)) (node (lf 141303419363565) (lf 8117360110635189665818) (lf 141303419363565) (lf 141303419363565))) (node (node (lf 981886983818403986) (lf 963877532842246168) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 16711688377) (lf 9298194927933650157598) (lf 16711688377) (lf 16711688377)) (node (lf 105181121531399715726917660) (lf 87968916832288) (lf 105181121531399715726917660) (lf 105181121531399715726917660)) (node (lf 16712114361) (lf 891802891542118436) (lf 16712114361) (lf 16712114361))) (node (node (lf 4362346527) (lf 878304193596047406) (lf 4362346527) (lf 4362346527)) (node (lf 141300197744801) (lf 1035937872303685676) (lf 141300197744801) (lf 141300197744801)) (node (lf 7315693667) (lf 135805658841168) (lf 7315693667) (lf 7315693667)) (lf 70926889590881))) (node (node (node (lf 4765048839) (lf 3408183) (lf 4765048839) (lf 4765048839)) (node (lf 15704899746) (lf 1135033563021803622) (lf 15704899746) (lf 15704899746)) (node (lf 1695823) (lf 8855473093253559795784) (lf 1695823) (lf 1695823)) (node (lf 110016824881924623630630956) (lf 5903651739295679725588) (lf 110016824881924623630630956) (lf 110016824881924623630630956))) (node (node (lf 954862087250813074) (lf 3309929) (lf 954862087250813074) (lf 954862087250813074)) (node (lf 1466515) (lf 8412616103305648078876) (lf 1466515) (lf 1466515)) (node (lf 15101255881) (lf 1112496869630050318) (lf 15101255881) (lf 15101255881)) (node (lf 2007267) (lf 7305649331493499338784) (lf 2007267) (lf 2007267))) (node (node (lf 121506840682651) (lf 954870333855924252) (lf 121506840682651) (lf 121506840682651)) (node (lf 12953542837) (lf 9297942731852075089960) (lf 12953542837) (lf 12953542837)) (node (lf 69825498701855) (lf 135800692539428) (lf 69825498701855) (lf 69825498701855)) (node (lf 70926889607277) (lf 8117459201921619902512) (lf 70926889607277) (lf 70926889607277))) (node (node (lf 106113677893785) (lf 1026927929504596020) (lf 106113677893785) (lf 106113677893785)) (node (lf 1859779) (lf 1035951066443415596) (lf 1859779) (lf 1859779)) (node (lf 1099008066820260036) (lf 8707529813608332689422) (lf 1099008066820260036) (lf 1099008066820260036)) (lf 141304358904001))) (node (node (node (lf 109962438312070) (lf 3522881) (lf 109962438312070) (lf 109962438312070)) (node (lf 12819243183) (lf 9371846792941266337816) (lf 12819243183) (lf 12819243183)) (node (lf 1071978770998018190) (lf 9372026969911710318676) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 110621361578709332567834702) (lf 7231916391796985692180) (lf 110621361578709332567834702) (lf 110621361578709332567834702))) (node (node (lf 7895918115861830975622) (lf 3539315) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 93696104730989123072213014) (lf 8486529180390187106332) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (node (lf 1117015867253227720) (lf 1152999578522771470) (lf 1117015867253227720) (lf 1117015867253227720)) (node (lf 8121131109) (lf 882793493264105504) (lf 8121131109) (lf 8121131109))) (node (node (lf 52231030431771) (lf 1080971123556745246) (lf 52231030431771) (lf 52231030431771)) (node (lf 4362592315) (lf 9298113868637915480104) (lf 4362592315) (lf 4362592315)) (node (lf 1843297) (lf 999895880608145456) (lf 1843297) (lf 1843297)) (node (lf 17249050845) (lf 9445732861622180626480) (lf 17249050845) (lf 17249050845))) (node (node (lf 1859747) (lf 900827140743299136) (lf 1859747) (lf 1859747)) (node (lf 98531217821735768226848834) (lf 1144050653250650156) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 1108016365720617126) (lf 8117288046444081840142) (lf 1108016365720617126) (lf 1108016365720617126)) (lf 3162371))) (node (node (node (lf 401423) (lf 3293515) (lf 401423) (lf 401423)) (node (lf 26941189365801) (lf 7822176177757792567324) (lf 26941189365801) (lf 26941189365801)) (node (lf 12544308438262509879364) (lf 9150666049822886068324) (lf 12544308438262509879364) (lf 12544308438262509879364)) (node (lf 70926084202605) (lf 1153002877057892372) (lf 70926084202605) (lf 70926084202605))) (node (node (lf 1253525) (lf 3539325) (lf 1253525) (lf 1253525)) (node (lf 1515577) (lf 8855193846986918133790) (lf 1515577) (lf 1515577)) (node (lf 14832853147) (lf 1112496870435356698) (lf 14832853147) (lf 14832853147)) (node (lf 16443547861) (lf 8707854082677108604960) (lf 16443547861) (lf 16443547861))) (node (node (lf 122606218076303) (lf 1135014319756378152) (lf 122606218076303) (lf 122606218076303)) (node (lf 17114325179) (lf 1080959575597105196) (lf 17114325179) (lf 17114325179)) (node (lf 15101321377) (lf 1153057307447263300) (lf 15101321377) (lf 15101321377)) (node (lf 9445881521099734106302) (lf 1153030364848586822) (lf 9445881521099734106302) (lf 9445881521099734106302))) (node (node (lf 98967322140834) (lf 1117002671837872200) (lf 98967322140834) (lf 98967322140834)) (node (lf 1646789) (lf 9298113878533520130106) (lf 1646789) (lf 1646789)) (node (lf 8120999977) (lf 792711605111881742) (lf 8120999977) (lf 8120999977)) (lf 3326223)))) (node (node (node (node (lf 1335443) (lf 3440941) (lf 1335443) (lf 1335443)) (node (lf 3288670245) (lf 1035951072684589152) (lf 3288670245) (lf 3288670245)) (node (lf 7315529805) (lf 9372081002112122585152) (lf 7315529805) (lf 7315529805)) (node (lf 1958123) (lf 1062927584633421838) (lf 1958123) (lf 1958123))) (node (node (lf 46731190542357) (lf 3244381) (lf 46731190542357) (lf 46731190542357)) (node (lf 131953275027624) (lf 7084360458003596869660) (lf 131953275027624) (lf 131953275027624)) (node (lf 12618104422856248573974) (lf 806232303759261710) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 140753663541484) (lf 882790194729222170) (lf 140753663541484) (lf 140753663541484))) (node (node (lf 2214830107) (lf 1080971123154092056) (lf 2214830107) (lf 2214830107)) (node (lf 9150449853405299277976) (lf 9372080983420424912926) (lf 9150449853405299277976) (lf 9150449853405299277976)) (node (lf 123709890928797) (lf 999887084515123232) (lf 123709890928797) (lf 123709890928797)) (node (lf 8523849851) (lf 1071946878650286116) (lf 8523849851) (lf 8523849851))) (node (node (lf 35736342732825) (lf 963877534318641198) (lf 35736342732825) (lf 35736342732825)) (node (lf 17248559281) (lf 1144024264971190316) (lf 17248559281) (lf 17248559281)) (node (lf 7315693605) (lf 1112518865231642718) (lf 7315693605) (lf 7315693605)) (lf 70926889394241))) (node (node (node (lf 1630343) (lf 3522871) (lf 1630343) (lf 1630343)) (node (lf 3288703013) (lf 1144046259834699888) (lf 3288703013) (lf 3288703013)) (node (lf 6375989319) (lf 9298239987019668127816) (lf 6375989319) (lf 6375989319)) (node (lf 139104396091627) (lf 8117261028144852451348) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 2080579607) (lf 3244397) (lf 2080579607) (lf 2080579607)) (node (lf 11363716797751741530132) (lf 9298059818845317169180) (lf 11363716797751741530132) (lf 11363716797751741530132)) (node (lf 14430052505) (lf 98415820800014) (lf 14430052505) (lf 14430052505)) (node (lf 2023651) (lf 8707601881097975398432) (lf 2023651) (lf 2023651))) (node (node (lf 10805813397) (lf 1035935127148740636) (lf 10805813397) (lf 10805813397)) (node (lf 16980074677) (lf 9150422822457658785832) (lf 16980074677) (lf 16980074677)) (node (lf 105785658223678075989245982) (lf 1153057305299779620) (lf 105785658223678075989245982) (lf 105785658223678075989245982)) (node (lf 14020102025499227619420) (lf 9445624775231123537968) (lf 14020102025499227619420) (lf 14020102025499227619420))) (node (node (lf 864779649745649816) (lf 1135014320561684532) (lf 864779649745649816) (lf 864779649745649816)) (node (lf 97926090784102505085681668) (lf 1144037459110920236) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 9003074083391570215076) (lf 6051225688587089690638) (lf 9003074083391570215076) (lf 9003074083391570215076)) (lf 141304224751809))) (node (node (node (lf 1171471) (lf 3227973) (lf 1171471) (lf 1171471)) (node (lf 131403519221927) (lf 8855473066865280729112) (lf 131403519221927) (lf 131403519221927)) (node (lf 5839167571) (lf 8855473100950141190230) (lf 5839167571) (lf 5839167571)) (node (lf 140203907735783) (lf 8191147083631627206676) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 1261038683667218452) (lf 3424633) (lf 1261038683667218452) (lf 1261038683667218452)) (node (lf 1515671) (lf 8855473069064303984668) (lf 1515671) (lf 1515671)) (node (lf 1117015867253129368) (lf 1112479277846396948) (lf 1117015867253129368) (lf 1117015867253129368)) (node (lf 8389566549) (lf 8781532972581023940640) (lf 8389566549) (lf 8389566549))) (node (node (lf 88521357615255) (lf 107213658357800) (lf 88521357615255) (lf 88521357615255)) (node (lf 4228341807) (lf 8855464068462118993960) (lf 4228341807) (lf 4228341807)) (node (lf 70925010329681) (lf 1071955129416925232) (lf 70925010329681) (lf 70925010329681)) (node (lf 9445872513900345131228) (lf 990899676335702084) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 55528894308389) (lf 1026927930309902400) (lf 55528894308389) (lf 55528894308389)) (node (lf 7896134315035445444742) (lf 8855301942174068244526) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 6913040457) (lf 9445453619753585475598) (lf 6913040457) (lf 6913040457)) (lf 3326211))) (node (node (node (lf 5436219407) (lf 3244369) (lf 5436219407) (lf 5436219407)) (node (lf 4362477615) (lf 8855193845887406506012) (lf 4362477615) (lf 4362477615)) (node (lf 14295916741) (lf 9372026979807314968678) (lf 14295916741) (lf 14295916741)) (node (lf 7584211025) (lf 6051252716781923729434) (lf 7584211025) (lf 7584211025))) (node (node (lf 1269787) (lf 3441023) (lf 1269787) (lf 1269787)) (node (lf 8120639541) (lf 963857187447603230) (lf 8120639541) (lf 8120639541)) (node (lf 14698569883) (lf 1112510064575086618) (lf 14698569883) (lf 14698569883)) (node (lf 991351) (lf 8781713116566119088160) (lf 991351) (lf 991351))) (node (node (lf 8191210140627843104918) (lf 107215269134380) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 1581121) (lf 900822184887795756) (lf 1581121) (lf 1581121)) (node (lf 141302345474209) (lf 1112518863621029958) (lf 141302345474209) (lf 141302345474209)) (node (lf 2105473) (lf 1071977664975962192) (lf 2105473) (lf 2105473))) (node (node (lf 125356406538405) (lf 963886881576763476) (lf 125356406538405) (lf 125356406538405)) (node (lf 876635) (lf 9150666026733141884986) (lf 876635) (lf 876635)) (node (lf 7583899689) (lf 8781442890692871716878) (lf 7583899689) (lf 7583899689)) (lf 3408153)))) (node (node (node (node (lf 172037) (lf 3309873) (lf 172037) (lf 172037)) (node (lf 11879653543) (lf 1144037463741677664) (lf 11879653543) (lf 11879653543)) (node (lf 630853) (lf 9371909869724328706120) (lf 630853) (lf 630853)) (node (lf 68726792478821) (lf 8707854072781503954958) (lf 68726792478821) (lf 68726792478821))) (node (node (lf 83418980732527781374738436) (lf 3162463) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 1466419) (lf 9150422815860589019164) (lf 1466419) (lf 1466419)) (node (lf 14967038151) (lf 738668412200583182) (lf 14967038151) (lf 14967038151)) (node (lf 1007733) (lf 999883785980477466) (lf 1007733) (lf 1007733))) (node (node (lf 6241361947) (lf 878288799225069596) (lf 6241361947) (lf 6241361947)) (node (lf 1564859) (lf 954855485616783400) (lf 1564859) (lf 1564859)) (node (lf 9298167940976811344028) (lf 1112519960582537248) (lf 9298167940976811344028) (lf 9298167940976811344028)) (node (lf 8255266875) (lf 7305793455477668479024) (lf 8255266875) (lf 8255266875))) (node (node (lf 6509830169) (lf 1116999921649516590) (lf 6509830169) (lf 6509830169)) (node (lf 141300197630113) (lf 1080980466318344236) (lf 141300197630113) (lf 141300197630113)) (node (lf 59930162274341) (lf 5682263785514463297550) (lf 59930162274341) (lf 59930162274341)) (lf 70926084087873))) (node (node (node (lf 13355901063) (lf 3473723) (lf 13355901063) (lf 13355901063)) (node (lf 1351139265060642852) (lf 7084252369413516525592) (lf 1351139265060642852) (lf 1351139265060642852)) (node (lf 6375989263) (lf 8412724220483030745172) (lf 6375989263) (lf 6375989263)) (node (lf 1080994218402152652) (lf 7305631310497920057364) (lf 1080994218402152652) (lf 1080994218402152652))) (node (node (lf 10671562903) (lf 3162479) (lf 10671562903) (lf 10671562903)) (node (lf 101716973625493) (lf 9150539909450900865052) (lf 101716973625493) (lf 101716973625493)) (node (lf 15101239449) (lf 1112510063769780238) (lf 15101239449) (lf 15101239449)) (node (lf 2056403) (lf 7305703374689027883040) (lf 2056403) (lf 2056403))) (node (node (lf 990879889489084564) (lf 1144021518205829148) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 16980123805) (lf 8855337967672552390696) (lf 16980123805) (lf 16980123805)) (node (lf 140202833862815) (lf 891811144321777712) (lf 140202833862815) (lf 140202833862815)) (node (lf 141304224768237) (lf 1071953475720052784) (lf 141304224768237) (lf 141304224768237))) (node (node (lf 1008911880453079192) (lf 954870335869190202) (lf 1008911880453079192) (lf 1008911880453079192)) (node (lf 125908377247941) (lf 1135032458745249836) (lf 125908377247941) (lf 125908377247941)) (node (lf 6913024039) (lf 8117261024846317568014) (lf 6913024039) (lf 6913024039)) (lf 141303956119745))) (node (node (node (lf 113811198697607) (lf 3162439) (lf 113811198697607) (lf 113811198697607)) (node (lf 11745419407) (lf 7895918118056491204636) (lf 11745419407) (lf 11745419407)) (node (lf 1744981) (lf 8855473106447699329120) (lf 1744981) (lf 1744981)) (node (lf 9372026984762366017742) (lf 882786896194338836) (lf 9372026984762366017742) (lf 9372026984762366017742))) (node (node (lf 10268893333) (lf 3539321) (lf 10268893333) (lf 10268893333)) (node (lf 1466519) (lf 9150666010240467468316) (lf 1466519) (lf 1466519)) (node (lf 6241869851) (lf 81369229582356) (lf 6241869851) (lf 6241869851)) (node (lf 7852433461) (lf 8707755003485306273824) (lf 7852433461) (lf 7852433461))) (node (node (lf 88521357582479) (lf 900827139132686376) (lf 88521357582479) (lf 88521357582479)) (node (lf 8523341871) (lf 9150666016837537234984) (lf 8523341871) (lf 8523341871)) (node (lf 53332555735073) (lf 107764152664132) (lf 53332555735073) (lf 53332555735073)) (node (lf 115457138711704186634747998) (lf 1153029265336959044) (lf 115457138711704186634747998) (lf 115457138711704186634747998))) (node (node (lf 88255274378863047984037892) (lf 1135014321366990912) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 1646665) (lf 9298239972726016966702) (lf 1646665) (lf 1646665)) (node (lf 7584145449) (lf 738668409583337486) (lf 7584145449) (lf 7584145449)) (lf 3178765))) (node (node (node (lf 5436219425) (lf 3375445) (lf 5436219425) (lf 5436219425)) (node (lf 62125695672361) (lf 900805692213264412) (lf 62125695672361) (lf 62125695672361)) (node (lf 14832803989) (lf 9372063014101892137072) (lf 14832803989) (lf 14832803989)) (node (lf 8657969261) (lf 720660608143589402) (lf 8657969261) (lf 8657969261))) (node (node (lf 10404369013426501156891) (lf 878288798956634136) (lf 10404369013426501156891) (lf 10404369013426501156891)) (node (lf 8120639529) (lf 1144001175226777630) (lf 8120639529) (lf 8120639529)) (node (lf 68725987057755) (lf 806241101060374560) (lf 68725987057755) (lf 68725987057755)) (node (lf 2040055) (lf 8117360116132747804708) (lf 2040055) (lf 2040055))) (node (node (lf 1318945) (lf 125357412614188) (lf 1318945) (lf 1318945)) (node (lf 11806492703664705568800) (lf 1116994970222805036) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 6913040483) (lf 122052099571763) (lf 6913040483) (lf 6913040483)) (node (lf 70927023841345) (lf 1153043558988234832) (lf 70927023841345) (lf 70927023841345))) (node (node (lf 6912598055) (lf 1080980471888609364) (lf 6912598055) (lf 6912598055)) (node (lf 1794253) (lf 9371846814931498893376) (lf 1794253) (lf 1794253)) (node (lf 13282196226605658472488) (lf 8117450176030667472910) (lf 13282196226605658472488) (lf 13282196226605658472488)) (lf 3162395))))) (node (node (node (node (node (lf 286727) (lf 3326235) (lf 286727) (lf 286727)) (node (lf 11745419427) (lf 1026938375871692886) (lf 11745419427) (lf 11745419427)) (node (lf 1794243) (lf 8855464081656258527296) (lf 1794243) (lf 1794243)) (node (lf 8255299691) (lf 891790796914212878) (lf 8255299691) (lf 8255299691))) (node (node (lf 10403094675) (lf 3359063) (lf 10403094675) (lf 10403094675)) (node (lf 91882494649641645491191848) (lf 1116978477548273692) (lf 91882494649641645491191848) (lf 91882494649641645491191848)) (node (lf 134705007206549) (lf 16576544819) (lf 134705007206549) (lf 134705007206549)) (node (lf 8657969233) (lf 7231916395095520575514) (lf 8657969233) (lf 8657969233))) (node (node (lf 837756402579759250) (lf 878307490654584856) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 16711622837) (lf 9298113863140357341214) (lf 16711622837) (lf 16711622837)) (node (lf 68725718556701) (lf 1112497970349654048) (lf 68725718556701) (lf 68725718556701)) (node (lf 8658034745) (lf 8117450188125295378468) (lf 8658034745) (lf 8658034745))) (node (node (lf 2214846489) (lf 138551552344108) (lf 2214846489) (lf 2214846489)) (node (lf 12953575585) (lf 963880277192015916) (lf 12953575585) (lf 12953575585)) (node (lf 15504007331) (lf 135805524607056) (lf 15504007331) (lf 15504007331)) (node (lf 70927023743041) (lf 9445804944504986124382) (lf 70927023743041) (lf 70927023743041)))) (node (node (node (lf 1105927) (lf 3506485) (lf 1105927) (lf 1105927)) (node (lf 828759099802173604) (lf 1144039662764933220) (lf 828759099802173604) (lf 828759099802173604)) (node (lf 15906480325) (lf 8855464086054305038408) (lf 15906480325) (lf 15906480325)) (node (lf 68727060930605) (lf 9445732842930482954254) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 117110136316053) (lf 3490145) (lf 117110136316053) (lf 117110136316053)) (node (lf 1482931) (lf 7822320292945868685340) (lf 1482931) (lf 1482931)) (node (lf 14430150857) (lf 882783596854009870) (lf 14430150857) (lf 14430150857)) (node (lf 111830139851395718072385586) (lf 9445804907121590779930) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 10478164982626875818004) (lf 878304192388087836) (lf 10478164982626875818004) (lf 10478164982626875818004)) (node (lf 16845856923) (lf 1134999473395957800) (lf 16845856923) (lf 16845856923)) (node (lf 53332690034775) (lf 1112497970618089508) (lf 53332690034775) (lf 53332690034775)) (node (lf 17114816699) (lf 8781532981377116962864) (lf 17114816699) (lf 17114816699))) (node (node (lf 106113677910169) (lf 954870335466537012) (lf 106113677910169) (lf 106113677910169)) (node (lf 1614019) (lf 1117010363385823276) (lf 1614019) (lf 1614019)) (node (lf 134706081079461) (lf 7305577264003856629774) (lf 134706081079461) (lf 134706081079461)) (lf 141304358969585))) (node (node (node (lf 11275534470) (lf 3408193) (lf 11275534470) (lf 11275534470)) (node (lf 11142328850567662002214) (lf 7084360455804573614104) (lf 11142328850567662002214) (lf 11142328850567662002214)) (node (lf 16040845519) (lf 9298194957620464107604) (lf 16040845519) (lf 16040845519)) (node (lf 69826572574823) (lf 7231862348601457147924) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 10671546503) (lf 3391859) (lf 10671546503) (lf 10671546503)) (node (lf 516153) (lf 8486511165991677591580) (lf 516153) (lf 516153)) (node (lf 15101141145) (lf 1071934784022142990) (lf 15101141145) (lf 15101141145)) (node (lf 9224480056518695862450) (lf 8781442900588476366880) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 52228882915351) (lf 1008913529518686238) (lf 52228882915351) (lf 52228882915351)) (node (lf 138551351525532) (lf 8486457129393218813992) (lf 138551351525532) (lf 138551351525532)) (node (lf 9371954918371161129118) (lf 135801497845808) (lf 9371954918371161129118) (lf 9371954918371161129118)) (node (lf 17249050869) (lf 9445723854422925869104) (lf 17249050869) (lf 17249050869))) (node (node (lf 1351843) (lf 1116999922454822970) (lf 1351843) (lf 1351843)) (node (lf 1026937276964839618) (lf 1135039055815114796) (lf 1026937276964839618) (lf 1026937276964839618)) (node (lf 1108016365720846534) (lf 7231844330904412749838) (lf 1108016365720846534) (lf 1108016365720846534)) (lf 9482770506746634698944))) (node (node (node (lf 113261375897743) (lf 3162443) (lf 113261375897743) (lf 113261375897743)) (node (lf 131403384938639) (lf 6420223628153316507676) (lf 131403384938639) (lf 131403384938639)) (node (lf 51132995510293) (lf 9372063005305799114848) (lf 51132995510293) (lf 51132995510293)) (node (lf 9372022478413690945710) (lf 999880487445594132) (lf 9372022478413690945710) (lf 9372022478413690945710))) (node (node (lf 10805780629) (lf 3416479) (lf 10805780629) (lf 10805780629)) (node (lf 2023591) (lf 9372080982320913285148) (lf 2023591) (lf 2023591)) (node (lf 14967087323) (lf 1112477079225761818) (lf 14967087323) (lf 14967087323)) (node (lf 16980549861) (lf 1071944679627030560) (lf 16980549861) (lf 16980549861))) (node (node (lf 87421577519247) (lf 1035935127954047016) (lf 87421577519247) (lf 87421577519247)) (node (lf 17114341567) (lf 9372080988917983051816) (lf 17114341567) (lf 17114341567)) (node (lf 15101321437) (lf 1112518863486812228) (lf 15101321437) (lf 15101321437)) (node (lf 141304358887647) (lf 999907975236288582) (lf 141304358887647) (lf 141304358887647))) (node (node (lf 125905424130211) (lf 1026930679290298440) (lf 125905424130211) (lf 125905424130211)) (node (lf 13490512069) (lf 9371846811632964010042) (lf 13490512069) (lf 13490512069)) (node (lf 7584129097) (lf 9445471634152094990350) (lf 7584129097) (lf 7584129097)) (lf 3326221)))) (node (node (node (node (lf 1204359) (lf 3227941) (lf 1204359) (lf 1204359)) (node (lf 15503515783) (lf 1135024766928781398) (lf 15503515783) (lf 15503515783)) (node (lf 1679437) (lf 9372026958916594040896) (lf 1679437) (lf 1679437)) (node (lf 16846266603) (lf 9445624756539425865742) (lf 16846266603) (lf 16846266603))) (node (node (lf 7748434236364146507923) (lf 3539287) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 132504104607913) (lf 8855220867485170778140) (lf 132504104607913) (lf 132504104607913)) (node (lf 52232641372183) (lf 806225706689396750) (lf 52232641372183) (lf 52232641372183)) (node (lf 132507192107185) (lf 8191147086930162090010) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 981886983952621714) (lf 1008913529116033048) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 12416524441) (lf 9150666011339979096094) (lf 12416524441) (lf 12416524441)) (node (lf 105181121517887267174711324) (lf 135800424103968) (lf 105181121517887267174711324) (lf 105181121517887267174711324)) (node (lf 17249018041) (lf 990882084149657636) (lf 17249018041) (lf 17249018041))) (node (node (lf 6509830175) (lf 878307492130979886) (lf 6509830175) (lf 6509830175)) (node (lf 12953526449) (lf 1080973869248479276) (lf 12953526449) (lf 12953526449)) (node (lf 6778806341) (lf 140749501890640) (lf 6778806341) (lf 6778806341)) (lf 70926889590849))) (node (node (node (lf 1171591) (lf 3424567) (lf 1171591) (lf 1171591)) (node (lf 15704998062) (lf 1144040762276560998) (lf 15704998062) (lf 15704998062)) (node (lf 5436465223) (lf 9150620998433449492552) (lf 5436465223) (lf 5436465223)) (node (lf 110016382146554406048989228) (lf 7231817312605183361044) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 954862087519248530) (lf 3539307) (lf 954862087519248530) (lf 954862087519248530)) (node (lf 1482805) (lf 8486403079600620503068) (lf 1482805) (lf 1482805)) (node (lf 16711950551) (lf 891811142040076302) (lf 16711950551) (lf 16711950551)) (node (lf 2007251) (lf 738678305187987488) (lf 2007251) (lf 2007251))) (node (node (lf 10537361557) (lf 963877533110681628) (lf 10537361557) (lf 10537361557)) (node (lf 12953542813) (lf 7379535391378320605224) (lf 12953542813) (lf 12953542813)) (node (lf 69825364418591) (lf 1112510065246175268) (lf 69825364418591) (lf 69825364418591)) (node (lf 70926889607261) (lf 8191246178216592326704) (lf 70926889607261) (lf 70926889607261))) (node (node (lf 123705863938201) (lf 1035935128759353396) (lf 123705863938201) (lf 123705863938201)) (node (lf 1613893) (lf 1080987063388209196) (lf 1613893) (lf 1613893)) (node (lf 1099008066820260004) (lf 8781316789903305113614) (lf 1099008066820260004) (lf 1099008066820260004)) (lf 141304358772929))) (node (node (node (lf 13423149208) (lf 3547567) (lf 13423149208) (lf 13423149208)) (node (lf 11879702671) (lf 8855446045267516456984) (lf 11879702671) (lf 11879702671)) (node (lf 6510223433) (lf 9298276022413756923988) (lf 6510223433) (lf 6510223433)) (node (lf 110620845065368920025317422) (lf 7305703368091958116372) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 1253401) (lf 3252619) (lf 1253401) (lf 1253401)) (node (lf 1515699) (lf 8855464061865049227292) (lf 1515699) (lf 1515699)) (node (lf 1008923978503880856) (lf 1153057303823384590) (lf 1008923978503880856) (lf 1008923978503880856)) (node (lf 8121131093) (lf 8117450185926272122912) (lf 8121131093) (lf 8121131093))) (node (node (lf 86440483642843358226989070) (lf 1116999920575774750) (lf 86440483642843358226989070) (lf 86440483642843358226989070)) (node (lf 4362592303) (lf 9371900844932887904296) (lf 4362592303) (lf 4362592303)) (node (lf 53332690051153) (lf 1112511165563125808) (lf 53332690051153) (lf 53332690051153)) (node (lf 16980549869) (lf 8781713125362212110384) (lf 16980549869) (lf 16980549869))) (node (node (lf 1351717) (lf 954870336271843392) (lf 1351717) (lf 1351717)) (node (lf 98530627489893313900199942) (lf 1144052852273938476) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 9076870067985174806694) (lf 8191075022739054264334) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3227907))) (node (node (node (lf 663567) (lf 3342667) (lf 663567) (lf 663567)) (node (lf 35737416622125) (lf 8264898035527627112476) (lf 35737416622125) (lf 35737416622125)) (node (lf 12544308438262509879316) (lf 9372026978707803340900) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 62129856946257) (lf 8191345242015231868948) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 12416458905) (lf 3359103) (lf 12416458905) (lf 12416458905)) (node (lf 4362543157) (lf 9150341752166807830558) (lf 4362543157) (lf 4362543157)) (node (lf 14967070931) (lf 84667764465690) (lf 14967070931) (lf 14967070931)) (node (lf 16443547829) (lf 8781641058972081029152) (lf 16443547829) (lf 16443547829))) (node (node (lf 122606218043535) (lf 1144021519011135528) (lf 122606218043535) (lf 122606218043535)) (node (lf 12819226783) (lf 1116988373152940076) (lf 12819226783) (lf 12819226783)) (node (lf 141302345490593) (lf 108857020432435) (lf 141302345490593) (lf 141302345490593)) (node (lf 9445881521099733975230) (lf 8781650087062056714310) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 125355601207458) (lf 1135017070347386952) (lf 125355601207458) (lf 125355601207458)) (node (lf 876621) (lf 8855446063959214129210) (lf 876621) (lf 876621)) (node (lf 6778593321) (lf 8117360104038119899150) (lf 6778593321) (lf 6778593321)) (lf 3227925)))) (node (node (node (node (lf 1597587) (lf 3408175) (lf 1597587) (lf 1597587)) (node (lf 10920724719606218145828) (lf 1080987068958376032) (lf 10920724719606218145828) (lf 10920724719606218145828)) (node (lf 663629) (lf 8855392028460266979400) (lf 663629) (lf 663629)) (node (lf 1925347) (lf 1071934784022380558) (lf 1925347) (lf 1925347))) (node (node (lf 46732801155093) (lf 3277149) (lf 46732801155093) (lf 46732801155093)) (node (lf 131954281685166) (lf 7379535384781250838556) (lf 131954281685166) (lf 131954281685166)) (node (lf 14967038163) (lf 1112477078420455438) (lf 14967038163) (lf 14967038163)) (node (lf 132507124990128) (lf 891797393983979546) (lf 132507124990128) (lf 132507124990128))) (node (node (lf 51129505521691) (lf 1116999920173121560) (lf 51129505521691) (lf 51129505521691)) (node (lf 1531963) (lf 783718697226567720) (lf 1531963) (lf 1531963)) (node (lf 139103322218653) (lf 1112511164489383968) (lf 139103322218653) (lf 139103322218653)) (node (lf 8389615723) (lf 1153011673150914596) (lf 8389615723) (lf 8389615723))) (node (node (lf 4362346525) (lf 1008913530592428078) (lf 4362346525) (lf 4362346525)) (node (lf 17248559265) (lf 963886874261880876) (lf 17248559265) (lf 17248559265)) (node (lf 7852564549) (lf 1112519965682810988) (lf 7852564549) (lf 7852564549)) (lf 70926621089889))) (node (node (node (lf 10134610055) (lf 3359035) (lf 10134610055) (lf 10134610055)) (node (lf 59926672416805) (lf 1135043458626453624) (lf 59926672416805) (lf 59926672416805)) (node (lf 7449731143) (lf 9372026963314640552008) (lf 7449731143) (lf 7449731143)) (node (lf 139104396091621) (lf 6051252713483388846100) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 5838675991) (lf 3260781) (lf 5838675991) (lf 5838675991)) (node (lf 93091568007182266614972436) (lf 9371846795140289593372) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (node (lf 16711868569) (lf 135799216144398) (lf 16711868569) (lf 16711868569)) (node (lf 2023635) (lf 8781388857392947822624) (lf 2023635) (lf 2023635))) (node (node (lf 121506840682645) (lf 1080971123422527516) (lf 121506840682645) (lf 121506840682645)) (node (lf 16980074653) (lf 9297996775047603634216) (lf 16980074653) (lf 16980074653)) (node (lf 140202833862875) (lf 882803945067020336) (lf 140202833862875) (lf 140202833862875)) (node (lf 14020102025499227553884) (lf 990888681219424304) (lf 14020102025499227553884) (lf 14020102025499227553884))) (node (node (lf 1008894837821505688) (lf 1144021519816441908) (lf 1008894837821505688) (lf 1008894837821505688)) (node (lf 97926681079912863791333380) (lf 1035953265466703916) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1099008066820014244) (lf 6493947546356924235790) (lf 1099008066820014244) (lf 1099008066820014244)) (lf 141304224686305))) (node (node (node (lf 3154239495) (lf 3260741) (lf 3154239495) (lf 3154239495)) (node (lf 105015240155279) (lf 9372026936926361485336) (lf 105015240155279) (lf 105015240155279)) (node (lf 102157552558725185994768402) (lf 9150621006130030886998) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 132507192058031) (lf 8707655917696434176020) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 1261038684137005078) (lf 3449251) (lf 1261038684137005078) (lf 1261038684137005078)) (node (lf 2023609) (lf 9150620974244193681436) (lf 2023609) (lf 2023609)) (node (lf 1117015867118911640) (lf 792714901700608020) (lf 1117015867118911640) (lf 1117015867118911640)) (node (lf 8389566517) (lf 9445615759235775758368) (lf 8389566517) (lf 8389566517))) (node (node (lf 88521357615247) (lf 878300894658461736) (lf 88521357615247) (lf 88521357615247)) (node (lf 4228341791) (lf 9150611973642008690728) (lf 4228341791) (lf 4228341791)) (node (lf 53332689952801) (lf 1112519961656279088) (lf 53332689952801) (lf 53332689952801)) (node (lf 2089087) (lf 999906875724660804) (lf 2089087) (lf 2089087))) (node (node (lf 55528894341157) (lf 1035935129564659776) (lf 55528894341157) (lf 55528894341157)) (node (lf 8486430125394151096454) (lf 9371846805035894243374) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 6913040425) (lf 6493992582353198022670) (lf 6913040425) (lf 6913040425)) (lf 3514795))) (node (node (node (lf 401441) (lf 3260753) (lf 401441) (lf 401441)) (node (lf 7583703087) (lf 9150341751067296202780) (lf 7583703087) (lf 7583703087)) (node (lf 121510330785941) (lf 9298276032309361573990) (lf 121510330785941) (lf 121510330785941)) (node (lf 7584210993) (lf 6493974574551758274586) (lf 7584210993) (lf 7584210993))) (node (node (lf 32437673631771) (lf 3506559) (lf 32437673631771) (lf 32437673631771)) (node (lf 4362543145) (lf 1008893184392396830) (lf 4362543145) (lf 4362543145)) (node (lf 16846119067) (lf 1112511164086730778) (lf 16846119067) (lf 16846119067)) (node (lf 1040503) (lf 7231916400593078714404) (lf 1040503) (lf 1040503))) (node (node (lf 8191210140627843104910) (lf 109964249595948) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 70922862469153) (lf 954865381221548076) (lf 70922862469153) (lf 70922862469153)) (node (lf 17248821409) (lf 120952453726259) (lf 17248821409) (lf 17248821409)) (node (lf 70927023841401) (lf 1153042459476590672) (lf 70927023841401) (lf 70927023841401))) (node (node (lf 1368103) (lf 1008922877850550356) (lf 1368103) (lf 1368103)) (node (lf 12175328519692063703106) (lf 9298239979323086733370) (lf 12175328519692063703106) (lf 12175328519692063703106)) (node (lf 8120770601) (lf 9445525677347623534606) (lf 8120770601) (lf 8120770601)) (lf 3424537)))) (node (node (node (node (lf 303109) (lf 3375413) (lf 303109) (lf 303109)) (node (lf 101716705222821) (lf 1035953271707844708) (lf 101716705222821) (lf 101716705222821)) (node (lf 7315628109) (lf 8486511190180933402696) (lf 7315628109) (lf 7315628109)) (node (lf 59930565189677) (lf 8781641049076476379150) (lf 59930565189677) (lf 59930565189677))) (node (node (lf 83418980840614172431630340) (lf 3211615) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 434227) (lf 7822284264148849655836) (lf 434227) (lf 434227)) (node (lf 14967038103) (lf 1112479277443743758) (lf 14967038103) (lf 14967038103)) (node (lf 958547) (lf 1062934181703188506) (lf 958547) (lf 958547))) (node (node (lf 2214830101) (lf 878294296783290396) (lf 2214830101) (lf 2214830101)) (node (lf 12819325083) (lf 963862685005742120) (lf 12819325083) (lf 12819325083)) (node (lf 9298167940976811278492) (lf 1153009474127421472) (lf 9298167940976811278492) (lf 9298167940976811278492)) (node (lf 17114833147) (lf 882802289357127728) (lf 17114833147) (lf 17114833147))) (node (node (lf 53330676293657) (lf 1135014320159031342) (lf 53330676293657) (lf 53330676293657)) (node (lf 9445602264933327044768) (lf 1117009263874179116) (lf 9445602264933327044768) (lf 9445602264933327044768)) (node (lf 130307497681093) (lf 5903624714399380570126) (lf 130307497681093) (lf 130307497681093)) (lf 141304359002361))) (node (node (node (lf 13356032135) (lf 3506491) (lf 13356032135) (lf 13356032135)) (node (lf 1433647) (lf 7822122132363240767512) (lf 1433647) (lf 1433647)) (node (lf 7449731087) (lf 8486511196778003169364) (lf 7449731087) (lf 7449731087)) (node (lf 1135039063399416012) (lf 720657309608706068) (lf 1135039063399416012) (lf 1135039063399416012))) (node (node (lf 10268893319) (lf 3285391) (lf 10268893319) (lf 10268893319)) (node (lf 12148056213) (lf 9298113862040845713436) (lf 12148056213) (lf 12148056213)) (node (lf 16711852233) (lf 999877188910473230) (lf 16711852233) (lf 16711852233)) (node (lf 2056371) (lf 792721500716531744) (lf 2056371) (lf 2056371))) (node (node (lf 1302559) (lf 878300893987373086) (lf 1302559) (lf 1302559)) (node (lf 16980025501) (lf 9150485872852442087464) (lf 16980025501) (lf 16980025501)) (node (lf 140202699579551) (lf 1112497971423395888) (lf 140202699579551) (lf 140202699579551)) (node (lf 17249050875) (lf 1153018270220681264) (lf 17249050875) (lf 17249050875))) (node (node (lf 1008911880453062808) (lf 963877535123947578) (lf 1008911880453062808) (lf 1008911880453062808)) (node (lf 8412670172896167502018) (lf 1080990361923141676) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 7449927751) (lf 8707556835206096961550) (lf 7449927751) (lf 7449927751)) (lf 141303419248833))) (node (node (node (lf 113811198828687) (lf 3211591) (lf 113811198828687) (lf 113811198828687)) (node (lf 16040452263) (lf 8264852999531353325596) (lf 16040452263) (lf 16040452263)) (node (lf 51132995625029) (lf 9150666047623862812768) (lf 51132995625029) (lf 51132995625029)) (node (lf 9372026984762366017710) (lf 8117450179329202356244) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 10268893333) (lf 3187075) (lf 10268893333) (lf 10268893333)) (node (lf 1564839) (lf 9298239962830412316700) (lf 1564839) (lf 1564839)) (node (lf 8255168603) (lf 98416223453204) (lf 8255168603) (lf 8255168603)) (node (lf 16980582645) (lf 8781541979780278698016) (lf 16980582645) (lf 16980582645))) (node (node (lf 122606352326807) (lf 954870334661230632) (lf 122606352326807) (lf 122606352326807)) (node (lf 8523341855) (lf 9298239969427482083368) (lf 8523341855) (lf 8523341855)) (node (lf 70925010313249) (lf 107760126132292) (lf 70925010313249) (lf 70925010313249)) (node (lf 115457138711704186634747966) (lf 8707854102468317904964) (lf 115457138711704186634747966) (lf 115457138711704186634747966))) (node (node (lf 88255274414891845003001860) (lf 1144021520621748288) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 44535120453701) (lf 9298276001523035996206) (lf 44535120453701) (lf 44535120453701)) (node (lf 8121016393) (lf 8117306060842591354894) (lf 8121016393) (lf 8121016393)) (lf 3195149))) (node (node (node (lf 1204243) (lf 3391829) (lf 1204243) (lf 1204243)) (node (lf 4362477613) (lf 954848888547016732) (lf 4362477613) (lf 4362477613)) (node (lf 16443416773) (lf 9372081028500401651824) (lf 16443416773) (lf 16443416773)) (node (lf 7584194641) (lf 8117288053041151606810) (lf 7584194641) (lf 7584194641))) (node (node (lf 10404369013426366930962) (lf 107212584615960) (lf 10404369013426366930962) (lf 10404369013426366930962)) (node (lf 8120639513) (lf 9297942726354516951070) (lf 8120639513) (lf 8120639513)) (node (lf 68725987057749) (lf 1112485875721568288) (lf 68725987057749) (lf 68725987057749)) (node (lf 2089207) (lf 8191147092427720228900) (lf 2089207) (lf 2089207))) (node (node (lf 18144022470681) (lf 126456924258348) (lf 18144022470681) (lf 18144022470681)) (node (lf 11806492703664705503264) (lf 1144016568389681196) (lf 11806492703664705503264) (lf 11806492703664705503264)) (node (lf 7181475939) (lf 122057803939920) (lf 7181475939) (lf 7181475939)) (node (lf 70927023808625) (lf 1071986461069115472) (lf 70927023808625) (lf 70927023808625))) (node (node (lf 11342766243) (lf 1117009268907638868) (lf 11342766243) (lf 11342766243)) (node (lf 1925325) (lf 8855446067257749012544) (lf 1925325) (lf 1925325)) (node (lf 13282196226605524254760) (lf 8191237152325639897102) (lf 13282196226605524254760) (lf 13282196226605524254760)) (lf 3195163))))))
set_option maxRecDepth 524288 in
private def p32811 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1ec481b4c578dea315a888c03b088a443e1278064a0bb0464040905d00a5443601a80e722170fac02444258ae61092876c4eb21d944260e3801aa15b089410e815902aa0baa212c4252159441e07390e7044a087483d91070369230612982ea91432284460425b8896096a883d07b07160a24175803700c1441607881bea1b710941d3847921b543e607390f887330e6487fc03121fd440e1c58259053144061109088a1ff00cc17550f9a1f202aa87ec6030ca143ee2df85f8a1f3003c02350f7876e43d67eb862ea1e71854878c25104593ec616686a71f6220b2133c03904ce0192877c16705d543b627486c69edf3dbc21a84371ef520d6166884f10691ffe47087fea1d7005405650bd8c2e42f23efc8e10fbd0f0e1d383c2917f274c4ef878113b5225e44b88bf10ad1c96392876ea1d3098417550e7805e011a872c55f0a19438e15780aca1c303c40de50df838e08c2463c8c70d4d437630a8662a1b70fb41e050d9802207ba86bc01103d943560078062a18f099430a90c6901722a440550d380ee372a868c0771dcd433e28590cd912621ca459c8b311c221ca3f7c8cf0fdd1ff63fe88df10a1222e46b888aa1970eb430b840ca193186430b86c6a0df139c83750c7846600440344f6f918a3dac21d8f66918b10cc2188f6e90ff231443f50c58b160abc0f950c380da381a860c017081942fe279810aa17b0734119508d8ade423285dc7670cc542e61d686c6a16f00bc03250b58aa21432859c38d037942c60738048a15f071c0f647e790861f9a856c4790a3542ae01790a984ca0192449c8e11125429e13290a58c2a3fba851c615046542860178062a13f1c0c37f854aa13b1c0c37f8540a137072c116509985b61b0c2e45097915a0eda84ac139037d096e12d8064a12701fc0554803917e200a848c6910cc5423e0e38232a11b1d9c2a3473f8e7e1d1c363508b806a0fa41eb5089838e07ba843c481015522662a48898871b0e341cd82eaa10b0ab4155801aa1073e8431850818426013283fc7cb0cb21f1240ec8a1103941f62148611081941ee0ae816105d522e6211801d00a63e843174549914222e22a2c54908061512807c6ff06da403a3b7c6ff0edd41e61f683c4a0ef1c5437b87790c921d7a83ac11d1d8141ce2b9851ea0e30b54168817aa0df15a428f486f90de0fda836c85310e541ae2648048a0d3404415a506786ce1eb41cf431b854203dc18d48f185420c6a477c8f111dd419603c8dec8e231bf41888710a0c713840a580faa0c30b841cf485391c2214a82fc85d1161417607d905b9f461f7282cc7e71086216a82bc06f1e7d2136426884f11d9415607680489047235c4115053812e0ad241bc8f1106d41466d1806f1ca1413e6e3904d80de3b32717c11d1c5d412e10285caa093211c1bc50479c76045471750458172115424950438dfe14e43b782e10945406680c82b4a0831bf4388500b8dfa402a81fc0f1037140f623986c6a0771b9c31b8754a07303c402450378dfa0c44805503586e21982414c34f06f11f663ec8828856b0a7c15a50338dfe1c7c3b5503191ce21fa817d02901a9204e4618812a05b212446ac8d711a940ae06b90298fae236a46cc81311862362813c82111a540960e88e3682ef11f4057417382e60b840bb50238fb22132810c0f1008d407e2c085aca01b0de480680d68fef235c3fb501d8dfa1b8480982d30e21406e37e86e5060e1c4280cd01501a5231647387f48fb71f6c46286a6a02f221c3f9501590421fd2809c5810b954046423882191ce2082807c7270edd20ae3ed882b05993ea61668fa90fe540363fb88d71091402e36f87109c5b048c71650098d7e0baa803c71f0d8d401637782c4a00703c40265001819a0baa3fcc11d022a39023ebc7d70ff13ffe15486ff0e4e1b1a162c2a705893ff6076804c9ff70d547fcc7190631221e47888869fef1c7c3b64ff58c223fba7f9c5731fe303a409b81be9fdf071c1164fed813a3fae42b87f1917e1fc27f4c4ed02113f9e35d85ae9fcb0d3c1c08fe3859a3ea442245b78e0208242c385c88b6316c435685b69fc33014631879918cd3f7e6058c7b0efa31f27eec08702113f6e37685ac9fb31ebc1b3876e893b12741ea48ad90b217ec3e9c7d311593f5e45a8855919e215224ac6fb092909261248819859a206446b882e87af0ea41eb4fd586120c3c0de481b9186206a7e9c2050b993f46031806500960124064836f061e3e5a7e7c3a30fba21441da845d00a604442904fcd84a219827e5c41b0b2618ba7e4c50d1f8f1f8c7e2c8bf112d3f0e1d1841b0b3a00941db4fc18412081c3304fbf81ce02a27dec859102322844084fbb88ce143a7dcc4f308193ede01282150b3607727dac04b00923ece18782269f63239c463485d91be21727d7c01100953eb6338862e9f570b3440f8fa991e220aa7d3c22100953e661b9871f1f311fa646f87e89f4b03841754fa391be1ff23f5c7ff11c21faa7d0c8b911421f92407c8cf101d3e7e2ca862e9f3b13fc36a8734914f22a4453431985420c627cdc45509213e6637f853d0f461dba7cbc701040a0baa32dc6ff0cb63e5610685ce9f273e4c63885e916b53e4e2e885d716b93e462e885d518653e3e10285c89f1b0bbc7c5c29f03ae0aca62bc6f90df6315a5e9c34d069e2f4a7c4c2ef06f5) (ReplayFast.packedGroup 6 0x13bc90248318a9220c290fc44900c54876012859d0775486e25083d4a43342841b790b6a42f0fac462c445006a231290ac03507520fac22052138832119c8c2889722d91446398855f0a2148462c99098a41f1f5442d83b6a41b02048f1520b8e4e0db43b6520986d604328c2c0232309481e224816d214113d627b84f5240b167c2d286c6a4073f141fb520187ce0f028ffc59d1f5947de01788c111ae47da8fec5670a3147ee3f38052a3f3059c0b588d705d647de07590e69f5b180c7d6510f805e443a8f3c3a7084e0f0c1e0859f22e2479c8b751f581e6039417551f38d2618fa8f8c4dd23c6154c7d1913ea3df10ec41748c587aa23141eb48c180c6230403251eda366014a23bc477236147ae0178fd0a1d3097487448c186de23028f4c02f1f4d45b62a9916ca3cf13dc20651e583d2006a8f1c14323c3138407d50f78ae21462877c43721ed13960b590ee89c7138c272846f23bf220c43451dda36210328edc455092211bc8188888a3b3109c24083c0a3af448c1e151d581d643fa8e9c03f05d54746043847d239f03b40554fb98c163ee28e6c1cd0b11472e1168231040247261b48268a38f1fbc40051c58296230a8e1c309044d4706125822ca37f079400d51bd81521bc405551bb82c6112485042678896099c83d90a0a37311f405851b78ae606da8dac4370b7e0f328d9d059076d46c6307860d0d8d46be040811920c546b60e685b2a357005403f81ed055e027a8d4c5eb14ed469e1328232a34b162c1db51a39066227a8d0c3a7084e10328b1c43722c50cae27b832b02194676213919ca33f130c0df519d8b520f0a8cdc6110459466627a86c6a32f09947fa513382ae44ca8aac11922a9461620c9184a32b1114032519388ce02728c8c3e1231142a622590a8a31f0fb402441a3805e068c0b0918d82ba462e46b8046a313166c1db518781e245728c2c46707690f1e2d483c6a3071f2c3e4871f0ee546061b687270ee545fe2c085c8a2fb0fe4202863ca2f7018c01b82eaa2f3200c1fb5177844240828bac07f01fd45ce1278ff4a2e3183c306916f88ea11fc363510389ba03fa472c68f04420a54881829b04aa3e94472516d89b6142a7d2c0ef1f4945ae1ee9038a2d3093417551638b360f848b1516790ba21428b2c4a10199458e1db85bf10a221741e840e1873a15bc14b829b049a235c070815f226945862fe81d30bf145262409148a2bf0a241165151a2a2456289cc023227145761f4915b806a0122855c44b21554566040811b01f5455e17580c78186031c00d5155810203ea8a9c41f0e621a14319461d8c3a143a30fc4670046107c310861f0a1e225c89051518ffa44828a7c00f0091453642884dd105d3ee62238fb8a2971bb42d7514987da0f023f5c7eb00b5451e01a801aa28b12ac1ea514381e2013a8a0c7d701ad44fe448850aa27b11741e0513ba1fe011a89cc62f1fae448289bc39d036944d61ce81bca26704a47ee513186fa20e4423512f89ba03f2896c3ed009d44ae42088f8a253049400e8052a24f07040ee512587ea1432416c1291059448e2d185ab0d8d22f627988bca243119c1dd445788c212340418456a23f1d9c3e3511d81c2235a88dc8a10c9d446601a83e90095445e12582eaa22b1374884c08101fd43de2df83d0a18f0f4432790979142218a846c69520bb088414d50458eae19327e8c221008d3f3e3538f9b90820c621ccc38b07313e4624585449f13039c0234f6f81de06fa473c4e1118523961cc804691c3110c1ea40678896019a46fc405045920b604380aa8387070c4164651802a02a2121c6030486194246bc21d044a0baa467c4450076018a466c03507524422465c3170896431a464c41d1f9d231e1d19096918b00bc7e848c3803a417245ec44721191fe637d9044893b04643fc4441888212721dac3a307690ee61d183b887770e8c1dd43b387460eca1dbc3a3076d124637d8490915f1bec7cd47098dea1c22249c6fb09251d8637b87608ebb1bdc3ae475f8dee1d7a1e6c3a507990f461d283d09153174c7c842b3853e0aca15bc29f056d0f3e1d283ce91030d347c4484f9ede10bc4624841909e21023fdc84f0ff5219e46b8866901b235c406484391ae22023eac8430fa9201e42188068fdb210c3f6483391c220ca446c8a91119220e4548882901322a440441c39186070a455c8e7118d227647388e49073239c41c47cf919e1f3a43dc8cf115521864678860905f237c41747cd91be1f32436c8df117921ae46f889c8d4f2334353486991961a9a433c8c90d4d1826457860888af21ec22b43f790d60fda419c86907ed20c643683f6905f219c1fb42cd90660b32416c8310599203641782cc8fa320b416641c3901a070a006c7d100191f563ea800c8f9f1f3c00647cd8f9a003284cc41b21ed41e61d39078a0ef0d7483b504b8e02412a7fbc6ff1fed404e38090129fb31bfc7ec4fd38e023f4a1edc3a907b50f4e1d483d28ed71bfc3b547738dfe1dca3b6c6ff0ed9116e1d5845a87830e9c1e047718dfe1dc2047c2ad011d172e38085ca9f2b1c047ca45cf8e02173a2e3c7010b8d3e3636d8f8c9f1f1c047c745c98e0217222e6c7010b990f661d483d887ab0ea41ea4589875a16221dfc3a7077d0f1e1d383c6878b0e9c1e244a38e06128a133c44b04cd1ae635c9098a227)) (q (ReplayFast.packedGroup 6 0x4e4604381068a87127c2a1538f8ee2403c1b38346a71b0944852538b8e321cd29c4c6db05694e1e29580d8a70b02642808a46a7070bfc97d538191aa1c229bfc6cb0e114df626180a8a6db02dc06946d18da24db29bdc6d70569213617d86cb0e320df44268732a6f31b4415951d38da2474a9bbc22103dd4dd638c88f0a6e70dc43b853718efa4dbe38a8760a6db40b48e9536b8fae49929b4c84511de1d7a94bd297008d493e365924ea6cf1d3428f53658e361d829b1c69f09214d8618186ef03d60b129afc6930e9618fa9aec7530c7d4d6e2118052a53f0dbc94f5359844e013a9abc205044d4cbe99793559e4a4d4e03d8f58a6a30ae411181eca69f13b4938534d8ea21b1a9a4c4ed02664d229a5c2eb21d20c741155273825e49ca9a4c323021545d618b9174a5630ea49584531888a00ec46783d5027e122c298534780fa3b4a419c41310654cde01490eea65f3d649979336a68b102400d532f9eb24cbc9a1c0791da54d060789094a65f03c499790e6a46348c4229533f802216dc1eb533d806a0f5a99dc5810b8d4ce60358e00a65f3d649978ed3051635946b3932d266f01bc7005335845600540865333819e15340de5331819e06d2997c0791eb14cb60178225043a41ec030509587264252995c4b9009d4ca600280faa64f022c0aa8108a64b0afc0f65323826a0e5c1a55321843607140f6531f8c224c2298ec5a70b421b1a98dc39707261a6298cc433082246148369240a62f0a841ab8834a62b0c8c1174a9f89ee0c9c54f531383de07d40e482c10d8d4c4626e811701f54c3e0179219a16e486494f530d883a00841da530b84ae094c7d2907b03794c260e39307864608c2982c429081618d42905303838e08aa980c8590a9218aa220cfab24b50f9e1d483e708814bfe3a5863aa4a70e3c10f829aa45f10a4917507d89ce41f2164c2f324a5036605c88ae81a3036416480d0a5fb1c543ae51d385ea1c22860c03d23a53ec606784d097c303b426b4a95a1d607ca524c1c703e5291e22a846e947b2a5451e809501262f8251eca3d148e0264524457d8afa3ec254fd0c102190f3e21c83ce952b28f454a8097153d02ee05d808ea5f71b3c38452f98a261ba43aa52f78a7a0dcc3b852f5a5ea37642c98de2a5eb166c2ca8e00a0b71bd417f80b5101905de15382ad02ed03fe040801d01fe416c02952db82720d1a8edc52b23b518ce05392da849307f4124462d817e02ec00d43ef8c5a0fbc31952f3a1fe006a978c06d00f632da242c137090a02ba945c0f125154bbe12f826305d54bb609c874d0a394bae10a8b5499474b9465152e9900621da973c41b0b260f941db524d8d1a4932814d02901ad4a2e09c928a9947350c0378ca2a5cb01b403d8cb4a5c720443f28052a5c31c0c37e84d0a5bf031400d52dd8e021bfc33352db8de20b1296cd2d91e7601bc6f952d980f64b5e0368e14a5ab072c11352d38186006a968c71524ba1cd444e88f2a59f11ec87652cd8fb21a9a965c529115d4b26014843900b54b1e0368dfa96bb3d5c0a58dfa967f2d7459f52c58dae0ad439d87d911d94b0e2f08ad4a58317845f852bf906e238a95ec40b08064aee38086ff0cb94ae604280a896bb4ae45ae85f50bce2d5a5aed2b916ba17bc63652b98be217dc2f58b54a56f43fc0264b3f967e4adc61385ed18654ade2f485f318512cfe59e8b3f0bca2ce295ac603086620ba848c767212149ee095927aa56708e43388630a56300ec22052af862e03f2956c11d09ba03ea955c13f03794aa601a9038a54f214c8c252a5846208b41b4825f05d520ce26d843110654a8e1ce91048a4700a41e8451d8a3a0ff429152a18092012c1008fb2a53f0124025820123e94a763ac8532a53721ac42850838846420c029529987260a5a94bc16502be235a1e7c029079d4a56145822ca5270fa4462515989ba4562948c61104614a3e44b850ea51b15dc945c397037d4a26403889aa50f1f740295285849e0182941c3b5112e142a940c15524fa43fc8c5527f88220ed293ec0eb057602a293dc3ff07fa49e6191810d24ef0054118461d8c3a0eea93ac049009602f446b5273810e49c6191810ca4df0e742bb9104a4db00bc12d4643a03607b231dc63b07fe190a935c657041a1722934c201044d499e05b82f301a61fcc3fa88871042124434f82b4840f006c842820705d5499605a818b01ad0d761ae875ea4c71c7c3d18754a4c31c6c478525f8daa141c39a51958076465292ec7150ebd496e36a82f920a51e863d083710cb23fda92cc6cf01a640a68148708a4af19543b85255816a494e04b80d2a4a3494459f8b3b0ba62ce2928d2510bda17846125251985e175c614524f8f1e0bec384902d06f94936305863ea4971c7c3b750b589b642d2924d0ed0e821462923c54f08a549163ea8864a4870dcc3b952418ab619e4229522f8ae248ba27ec4fd0c5548fe22d91b0a41320bc45886309fbb48247ee46a58d4a124291ec47308f646c2284cfc50a1148ee094815b1fb948e60ab81b6a46f11240b18062a46b0e740df5233873a0a6a918c82f10e148be3a4851890c3218443a522d89fa114a7decfbd076d42661d185930d024262915c00f009948a62798178a34f18548d351ff846e47fa913c0ed21cd47fe301883123fd48967de81dca447459c1db522189e2) (ReplayFast.packedGroup 6 0x337485883dd11920edc20593be8a63077c67d82a30ea610a409c906f1a9a0a94150841d004235046668ce909c214c4080813f2142100c202844b0a3e4d742ba86988a6310c41d1880110061ffc42a83f7113e1804320858b076e0f741ef844f0a6234ea666c1390ea610a427690728547077c67d82a300f6333466b4d21838e4d448744cd7853a10740108d77190e33bc9e2811d1002200c3f787e32776014c66e823501ce34a4873822304364ecc0e3831d1971333667d87cf8256055c68a42a3854a0a8c01083a31a92333467493c5023a13744008fa30fde21543e788912776009c66b92371a9a35040748135083a153c285910d08ba34ec0589191057e3482666cd4102ae233c69d80f507be4edc8508403199933ee67d807b00ee34227dbc41d004208d49718fb699f7077c67d80791a8135be01790b09a3f07cc19a86409a2b18449e44a49857e2922682c3fd19f3102c3204ccd99d244cc66b4cc7803207b265fc3f9080a190265cc2eb192600dc04284010035326635586bb0b65324e83d917a99171c0c06482ea9913184411893b32359320e198823083bf00346418cb3001a320c03c8c93083a00846448cc707ca322c1db885510ea10cc1f2867508a6077c3498ccd2482155465c8cbf191b10a43a9813920dd322e2c5859b220232620efc39305460a7c82e93d71932084c2cd8fbd03bd32260068c8300f2324c34782512531321608c80f899074f7c349802f054a0a8420e8611221e093c8b991110892018498a822d274a04fc0e58c8b190635bc6be8d2919de464427087fd0201320e14e802100f233e41c98291265a32246428c83231a323267ccd1f1a2a341467c918d8aaa346e1f293ae991749b4017829d1916346c7d2918ca7bf0ebc9ef53e387c20eda9f0c5bf0ce61d6463a52d3805e4b4c46b53df8c22443c127917307f208b431e863f0b0a4f7637385b29b1303748734d1b9b1201e468d53d9857e07d2912c025244945460119150a273107c89c538fa0664e3a9c2c6dd270921363c7884ca567108c95951c589c2471207fc11901fd4ad620a92b4a4b30bfc92c525585e64952920c4332481458e0129162a3e3045c8f8461f87ea187a22bc3a508ad090e33882429f171b4c7c5528b8aea4a2a9eac31124d146460129190a243008c890537985ea4de29b8c35326e1148e21c8522a6cb0d649b252ed8aea4bb290ec41b243949861ac9260a253108489448bd82b622f288ac11b222943d620d90f5076d4ece30890dea39b185c8e64633860a18ca922c6e10e21331e9d98cc6801b00349ea4805880a18fa006c06b00de00349ee841d004235dc9ef858b0ea60a9415086110c7e1a3c9ec8d09276633bc09c924520de35bc6be880509c2052c1ee81010ffa0eda9efc7530c2219029eec4291aed4f6e36382c103e5201601a90b110094f660998323262a0a341a3524587460a941519244a6bb10a49ae53d787260a6a9eac06f00da35029e9c399037d4f461f090eea79741b41db4131826247429dfc58b0c814eb6276812d0a3d20169e5800d053a35dc643806d1a8201ac684880502324eb4677480580d634240368d41001a35dc01a8021277e33bc40291af242a35f2402c2a505460a7c402880110221fbc04d80cf1fa2013c69482130b36077a9dfcc87053a4eb6276812d264e15cc07893bf27594f3e1b18268a7631d4c9d853cd8c2218fa6c1c23f1fe9003600688570fe24eec6c193cb80de3372006cd83001a00d4010841d00de3374890806d00d6350468480f11fa2166c69453c9864649dc083400d80de008466e8d6f024a00a40064d839b064ecc01083a3054a0a8c035806f1a1244346b7924580520f849224155810e0c7c1c9812924e60c8c205939104620d04117815500220aec10353bb88ce4eea9e3c55125394ede0108125230a3fac9db53c5823a4f12907c6ef0b59360e907802107460a94151806b00de34246c18cef023a4f1440087ef0f9e4edc01390b119b9360e035806f1a12321c0368d41241e008420e82a5053a0a7c9e493c719ba119c05087f110ae44842c9859b1b054f26643829d024a33749e3c087063e44729e1c2512629483e9e1806d241d20b6073882ca78b0a941509102a78701bc1f58d6ea41f008420e83a3054a0a7415180290f9a2144035806f1a12321c6a0920f2322360e6c188e51a5140d681a865ca41f108c1d282a5054600842c983e1241d4f0642883b6a77f05641c581baa77b16047c753bb854a0a7c00e812501413ff61f58ffca773109c8a4400d854a0a8c1d193b70fe200329dbc2a5053e119c05053b587d20f0a9d9c06f1b1147f627391fca76313b40998520a75f10442198675232241b422952138242484a18fc12b063e0564083511da75e012488e804aa75f00cc0188fa5275b235c02753ab86620cdc0da53a782b64e9a9d4c31d049a08aa9d3c4f3025604229d2c611063a08ba9d1c0e71fa14e868fa804ca07300bc81c539f8b7e231a906c40300c542e61d590b88227044c906539d8c2a08ba1f3c03b07cd432e1d3840d219618648b75245a48a43ba9cdc3a509b610d441753998a7a1dba91dc4f324751096276812d08494e5e26d850e878f109c1e35225a44a0eda8f7c4db23dd48461d19210a72b0f8c87753938c0619ac317466586b21c6c18c912b0ebd197e33284050cbd))) (q (q (ReplayFast.packedGroup 6 0xf748588f4f1f5a22d445d88550fce0eec029809507c239828b9c5930d0208e420e8021076e43d442c885b0c06152440887e71e2a0fbc029821503c61b5c179809321330ad480a80d0997308e4078802f004240e414e83dd008e086c83d90a100c210040e390e904c2006c65c808b18ea180c84c4c75883a00847358ea10b2604648f64b0b82de3da47a491bb1ef2361c6c280f1005e42ac34b8f7f281616fc33b829d008e3f4c10d8a2920f6018458581c721d2098400d80c518aa14bc2958c7518ba15dc3b84f4982de01dc77282391e92485477183eb088a00bc1eb85b9083a164c34090ab1dce180c21d91731f59504e78a943b1d094fee39f83429e9300bc0b78f4900ee3b6411c80210b261a041f090f50c0642a4773529f854e02b27a7c3e11ed53d260b78f3180ee3b9226fc60709be20ba6aac20d0b9905be1f2816e9a7f1b9c2da4d3d8272147229ac48b0a69233e18082ea82df00bc0b780f1119e34f422283eb07ae013c85493bd0d2e164c33f8c269a7b233c03d816f01e246ec9fd8d3d215634fa6a9c6a90d6e1bf424484d29a7f107401083af074616c42c986970cfe0edc428885510ea114c69f823b00a23c0c77f8acf025604e43018ff7282934fe2a6841d00420edc42d87e721ea014c30181111e9606fc2aa83971ea134f6467807b02de03c4017841d0042011c109821b21561a5c33f85cd1a7a354c6ab8d3f0b7e164c4634d3d9aaa39fca138d3c9aa703c4017829d0cfe011c10d91bb27f641ec8508405083a0084973885510ea114c2a6941e919f05bc923816f237601ec20e8021119e42ac6a94e91872e06f272bc139036d354e7a78f011e623d2421883af0d2e16c42cd93f7275e16fc33a8c6910a217342e3885d05be1aec1e687730a5231ba467c07b1e6205bc8dd8f491aa2354c078802f083a0a7402382670d2e086c7e98f4f0b7e19d483d8a2900c22c2c0e3826121d2006ca10808b018a395c7488c550a563174a1785731e8505be017816f07b60fac03d8079119e465467e929e82df1074010807b288242ac03c8ebd02de3b1c301866f0d2e164c97385bf10b221542a488a10fa621d4315864d0bf2333439587570f021c142a69412a42319fc908544180f23b128a8c4dd22a1471e8e380a0a87f117490e543d857602c2a1dc603287310ec6595437805e0182a1ad42d25124562a19c89907dd232e09f88caa80719bca0154318a9e50be8c28897285b1374233811b0a1542ce2bb90b2a8573cb42df8f44a8531c0c37f8544a84f16fc51454258b7e17ea923c3eb20713fde21892468f4b1e947fb429d81de0a72a11c13507220aec0df84b9016122ce45983eea843071c65c541f836e06f419790dea83b322ca0dc6fd09a950663018437105d505e1b38770a82b3d046598e8ca8271f04764534b810a4d2aa08d0e90459138e6728ce309c638d22c4c1c90b11477e22a91df148d18c63018630a81f162c1d9540d88961bfc38082650c2a199a88dd1f5008d19c62df85930ce2180c20d83b721ea231c42c826d2235502e7bf8f131ed20ebc2d88697042a166c33b85bf18d23f4c5aa540989ba4ad2a03c8590a920fbaa02c59d2449500e2ce93bea803022c00d53ff854e0aac0f853fd898e130428c53fb885e10c479753f9a1561a5a9fbc02523114fd606e808501554fce04080f8a7e3088c10d82eaa7df0c9411953ed825e04329f5c0bd05d54fa60e39324a7cf217487753e58036021487453dfa67630b29e4c1c7020b019420084050892006c1198061018604129e2d02723a54efe30190f4a77710c42ab8452a76f14fc3e242bd84460af2982c3a91cfe485a1edc44507b54b8e1f08d70a5a700bc1d49084a413180c3389208a59f1d9c2b58546a3ff0e8c8ff51f7838e0c8c11542bd857a07b23e8c8390fa145b6090916ca35b021c09780a8a2db119c8b6518d86460d1a8bdc59d046e18ba8b9c8b110da193c11f9194a1ab08bc1918174820b0dac0828174a0df147c967851c9cff00bc8424e2d9ee23b8474d81131cc9127624e8e2d023e049473f4e2d893a38b471a4fe9854e0aac0f94fbd8b363aba7c2c41d0042047476f8fc700a53bce78792131e213b7e26e811d0a19362609a8d7d87260d2a6bbc3fd081618fa1edc7010e0600ec1ed4d4d885218ec98286409a930fac66e4d4180a641641da4cdd81e2337212bc25702c2018266eccdd009d34ee8c287fd22b134a607390e69a430a2c9964cfba30a4164894449f8c2218f20b7c433085e3b7a01bc03702de127c06fc08501be0332677c54f0ab63bca129ccdd232a095c12988cf088a0ea40178d8921ce421407591f7191633a638083da99bb08948ca825704a6233c22283a924da00bc8428c8b07b61c042db92d299af048c8b6480587f22012666c4330cea114a659c4e1105d328626e84db1d39321e27088c9828603f2460c611049e08ba298c611049e4c52152c2a705520d220efc2ad055204320b3c5570ac23e12080c06302ce2302006c00d020232cc0ef800d020201ec65042a3825a055c86a8fe8853b088c0234101854633ec3a9842902720404850840320e5040667d82a30ea610a409c906f0a6201ec6be8ccd19de13840178c87054a0a74150841d004204fc0ae810110061f8c4648053046a34a46908ff49193200442a8fa30852107401080510232) (ReplayFast.packedGroup 6 0x21642a4806f15432a847e58f829543186c1d785b10cfa1a545dc43f1847601bc30d83af0b62008420e81350b260edc42c87d300a20fc478b8393026a2a8433e82510c2a43cc0738291045e00540548213066a17fc3c78ad287e3186c34a8acf0cfa19ac78d4155a4e6101c0aa40f98c360ebc0058021083a4bd41db885910b615243f380f907e236240298db50cfa38626dac11107260fbc3958347064636c66dd81191b51362607c943a9afb1cc430f862a87e303e430d83af25ea16c4a1d8393004210741db88590a92002c1f88669052e094433e866b1c550fc61c98b8107de1cac6c4901b17761e3c70c40f987e2002c33f8021083a186c1d792f5076e215443a885b0fce21642a485b1072603e4029862f07de327c08883f50e562e041a38795062e0c8c6d880ff1b8103e61f8800b0cfe008420e861b075e4bd41db88571f8a21447d185b10476379c6d0805101f204e40958ddf1b6a1cc42ad8ede81f30e4c5568acf0d2a094430a93c3045e0a446da8317008a02040da813f01f1333e30a93c287e3002c010841d0c360ebc97a83b710aa21d44288fa310b215242d88135072619fc30d83f117022ee41f78c9f0d2a1cac2a6879521e60d1c6be82a5283e333c0e5831d05760baa64fc62f07e6114a1f8c1350726186c11d8051193e24cc33f80e702aa2b3c0df81b51b6a1a542a6813f04a21854229822f07e24aba69ec5731a793f0e10994048c631674a038fc289fb19b43184159a8263c42005c61b083a0ebc1ce84fd001608ec2c983e50aee03c40df9135222e425409a812b027e392478791511d09002e27e921107ba0e74010841d226e164c1f283e10aee03c402781bf226a084c10e82250222014c3f287dd0fc220447d188550776117426792a91e1a4b8c0ee8c8b001605940ac8f6720c63a5a940cd2b1e22392464591c502b23a12908c4fd073a186c1d7913725ea4844334869107ca0f8470b8e070c0615dc078910d037e36a408888b8a423186c1d784fd07ba44dc97a85b124220f941f08cb51c0e15dc0788035009e44d410e822506de2ee4645866b07aa110c70b5211873a0a5a89bc3dd21fb08848a14c758dfa1bfc3e444fd804210741d190fd0cd21a4489b84fd18ea08ec03785931e2a0edc301843f10b2214441785490c561cac9088f0f23de137478890bf1d0948462ba909502724a049764c75873a008420e806f0b260edc87a885910b6180c2a488110fce3c546c68d8b07de014c39581111afa0d1c157831d0646078c63a821301ce0aec89d44fda26e43f434886690c36008420e83af07464bd41db885910a221542a48875242208ec6f28ddd0c0613f4666862b1bbe1534395909502721474940c6331af94846010841d0c3644dc1d792f5076e215443a885b0fce43f43488669073a43d402983f30c06044470b8453220b153488251378c360ebc078911784420e741488fd1002243640f69351054e1bbc2bb85ad226a1ad41b790fea1fb0e74010841d2886445c89b823b05360a5c109823f00de164c1db825110b23c542a488a10fa6180c21f866b21fa18ac2ff87570e561c143e151378aee008420e8593076e216c3f3805302224a8a88bd443073a186c010841d075e4bd41db885910aa15243e98875222e08ec14d82971bba084c1288de5199a1534a0a51178042107430d9443075e4bd41db885b0fce0e740298111222e32d465b92110aea384467d811d1b5236ec0738087063e4a0489b5211822206fc0738da919f638443a6940aa22f008420e861b075e4bd41db885b0fce014c088885510ea21642a485b1073a19fc90883ef184e0fcc39584530a9a140c0df81bb283e1f1c02280ef28160dcc88b8298a8870e7482e50bf82b604ac19190bea83f507c0df540ba8161472a1dc23b1bb950e61288296a8430c5c88a8dbaa83f02f40dd54158c0619ac2ff862b0e0a1cac3e5540b89861f2a27ec603199a13f495a51398c0619bc31741b9a48606e288bccbb197a445a30ec021024a119c89c861d22514efe28c903d88f640f230ec3f50fc63f143f0885508361872872c73121c9350601085190a3e11740888d40a42f13b4099851ea35b0afc8d651d18cde4efa338c1c70ce146ce029858b236545ce08c9439250d19c68748104854700bc14e826682df05bc33882a31a86485a7e5c6030cd63f2a151c67102de474479d82a304763beca058f2a85474744338816f1e76505477d82a31ca203a4795859d005e439c854917285473cac20e802107c2464467d885b1e6e1f9c2b982a300a550568e8816f0ce23caca058f3a854733ec79b8111054604641fc84031d16147c0ab810b066206ea151ccfb02323cdc1518e8aa817164c6a38d43005e03c414e804704ce45ce10991731e7947460b786711e56351c6a18f3b1d7e00bc8e8823b1df642a40e381051e7a4d4412e826123ea44ec10993e38b2645ca8e8d1d1083a00849f151d18222047c08a81231ca23a2c8e88f36a7c7014c3f08855248f1074010859327c545ce20e80210cd60f849cf4f498aee1f1a65cc397025606e2659c57308fa1472585c1250e62420a529c435196519c67a4924716163d248dd816f004242ac4278a5320720f748b98cb91b1619c46b851739ae619c46c64a5382de2c2c85586810d2e08e47a480f102fa00bc20e8021075e16c42c98a5322e6)) (q (ReplayFast.packedGroup 6 0x3874662841d1bc64fdc42888571f463f1409a8393250205540da854d1b7e04fc76f90f5225d456e05d915b23a347446e851b38c2249ec8d9863ca31b04ac8c652a9a30a215c7e287f108ce34ec040942d027e4ccc04e4d4d8c2244da1dac3b7076a162c22e8d4ca54701bc0358e3ea53f01bc0358ee4a53b0c8c99a51b38c2246ca336c13f0cd94a0609a8393037d48463fd80d2a3ab102c29051d180f238528d9c3230c7e1d3c64451a5810e45e609480a8a1f3039c02393d301ce4cac87c5177849a4e928adc3931fe5453608a81231d3e04c47b951378ea610a432050f5862e1cac1a34eef862e0d1a6e0c43f09c2052c94e4db58ea635326cdd3e710a12be602591d5009d29060378dd282b30ab494f40bb875e186c05d8021083a002c0ac8af91b6a37042c983b710b61f9c029811f0326164c30d83af0b6249b45c58a41008a489c6cd4dc1a4da42547734db580f22be4017926d02b2002c20e80210b260edc8e8885910b6215475b85490fce21d433f824f00a618c464f80650e56153428183f9080635047774d9b9cd6180c87a86691b8134d620e8021075e366c9ec811123652be689b8af896d7047c0294af982b210740108af916d6164c035807922b60eda5b5caf902b2002c20e80210b260edc42d87e700a62dac71f909502323b9c6678e7c96d70564005806f229a367c30a8119278636ca57cc159083a008457c859300d601e41db885b212a1f9c70b80530c2a04549e18dba95f3186c1d785b102b2002c20e80210b260edc42d87e700a604448bb8dcb1d5e42547738db504a234d45b5805915f145de0ac800b083a01bc8a68dc3192e32546da861521e609441c2838f002a072c11782eb065a0374054515b9b52216c08f91faa2ab0e5414d514d804201bc6e194031ba505660ac9137875e186c05d5059854e0aac0f64159a0b200bc936823b0016107401083a3221e444412784050892018498a822f063a05d405e80470426164c1db8851226e01e40ac51379d5a4f8c75b40bb84424fa405d50dd849a0e141484fcd8c2a3f3282cd0dd20b2186c1d780baa1bb42dc82c40bb844244040e393a926a207b415382c10b5a1ad436083ad0b0644ec87f801b261202ea85bc22127d1416611d905900d601e46ee50598476002c757904980de370a7c3c133269d233e15388ce9d4f09448514e7384a243726cdc2bf27b24c9400a81c91fb602ba69ac3851a6a18548798171045e005405e832d065e02a26ccc855234934d6939840b2629349e1ca829680170ebc0058d2707ba41648ca802f2162095c030815d1a6603c48a188d70e061aa435b86fd09a613542b984889a670f949714d27801600bc8bb8d351a66002c017905900c2057485b8405232a095c936841d21ae36641098d27045a0704a024d99873a0a4269acd33001600bc82c806102ae04fc93691bb2092008420e85931a6a42541db8d991f0e3a9c428932d09c23e8c69491551ce534ce005802f20b201840ae90b7080a465412b926d0c3608ec86b8d271b820a441ce86949a4f084c46b8d3327c6349a69acd911a6a500c6cd5117825606d286bc2a9055608ca84ac6030b2619ac87a508d8222420a82cc24f001541263ba800b0c3649b434a8fc3849e4a627dfd06d18dd3c6e44890b49b83093c14a4d7d87260a42637c55508a52e0620e912920b2448230ec821209113f621e882e80af1cc427e400b98de4e3402b83dd001635f430e83e101e2456c7b6461d9b82089410e82131afa164c6378b8100ae008420e83930c3a3efc90e885910b6152440887e71e36078c029872b055e04441a54fbf80ae2e046378d7d1b82087411283930c3a084c2c9802108ba3efc45a880f03ba07048794fbf80ae2e046378d7d072603c42c983dd1e361cac3988d3d07c2456c7b24f1b87de19a4a1c461d81e2164c1ee841d1bba0f8433e8f0d088600d490a910d07aa3924940861d037a15cc7874dc180ae36261ee91429afb0f9402b4c6f80ae44dc5c080570016186c1d786950b620f942c98bb90cd619f47c14c07802201225c0c05707c20f9411d83dd17024e349548f0c9703015c1f2839307c2164c11d800b0c360ebc34a905d0c361a542d88f151e2e3c343359215052e3c4412687590ee231ba550c633037d2a367e2850e90d713848bc91ae8f9b00d41ec40f9857e4c9400a8fbe80af015c005938d072603e2336c23f259118be2b993408bff45348c240a3819e028a2b4c58b22010fce15f80e70442435c7e843f18c0619b431540f98c36423202bc00b01f20fc41c9806f00ae164c1f98021083a0edc42d87e700a636d42b443f3804210741db88590a922a8202bc39300de164c11d861b075e16c41f98f1700a2008420e83b710b21524428823b074619f402b81391c9235f478740579c92094430a90f3151a4f0c0e080571d0a02043e643f3883a186c1d785b100de08ec2c98021076e21642a487d30c363c5c34a8f150cfa0a6c603860304260fcc31545699c92185408c93c31d090fc600583f101f10fce3c785fe87e30fc403783931b120fcc20e8db51e2d0fce6c48021083a164c1db885110d621642a483f100de186c1d785b10cfa18bc1f783f307ea1cc41c98db507263c3c12880e7212a15a45c08b6b0a9a3c443be80590a6536d612890f3052207047e14d89804210741f88593076e) (ReplayFast.packedGroup 6 0x1e46a483ed21b649d4025816b1fa604f424e8aae9a93105c7688e3b1da64c54117842d1cf20c5c76b8c8525d231ba551c5bf086e149c10f802f049e01940308405089204fc6a48aa307da43e47724d499eb23d5c7668e5d262a10b474a8f5d022613846a44eb987da43e2563c00521dd2a8e017806507f20184949926d07da436c1e1927500920f0476f933b02d60d9425e813d158e06845514e8187da3a0275bc0791d95149e293802f221e093c2028061045e0dac1f692749d5b0f8ca124e81a3ea0122293c21f0a4e3ab411d821f1d01149e888821f1d5a365420a8527227216547404527882a10cc458854910ba21e475b80791d960e941f192b5199a16fc29383cc9d6f01e47684eb592e207544be4eb38b2a43d2756cecd1e0a39742ca811f21e93a0603c8eaa9cf70f7482a4e7587ca0f847864e43882250c26cbc3e507c23da2699c5bf0b3634ca6cac449221d337688788c119ba093c8cd4d75875a0fec204863f27ba18f26a4c7590ab234c63ff889f0a6534862cd939e9a3321cc42993f699bb00540e69223235632fa529ca5310e24eea66ac8550775237e3a993fc843f3354017821f04ae46ec66e80bb004249b46a480f123d6346412788df00c20aac0ae918b1a62361c6cb8d751b2a364c2a793ae9a3318bc10f4cd599aa346410f80e7026a4a0425c80ab002a237a67ac68718dd3356017821f19ba03c466a83930c5e38f4127861100c20a5c14890d7027e34846708cf31a7635ea66ac21f01e20e4c71e926d075e087c8dd802f04ae03c48f583930c5e35244278cdd083a093c308919b045e018414b829121ae072c18b813f0cd208946908c8b0d521adc37e848909a2153422988730ffe214c66a8c85230a33d266ad3f719a938f60ab91169b331a1c7df4d2781e215dc89a4c878ae6318a43bc53f0f9113962b887490f8d10b63498d26843f346466e80bb075e00bc936910f049e44441fc8405089201847f788df045e00540e68317244a084c022821f244610b498a91e900f210748a68e9f220a3de43fe8c86885b093c1178fef01761074010842d23d23ad42cd8ef4885b3b947738fbd1db24a1424f421f805e337405d824f221e1014224806111be072c912822504263fbc1fc842d222249b410f84e500f2093c1178317027e3fbc20e8021262a366473a8e371d6e3ab47598c850cea16fc40188c710ee162c637849f0d263ae26ccc41d0042166c9fb88511f4636646428e4323a238f26ccce7b23a23a02699c675118d13961178317027e435c20e80211a6639246968eaf1e223bcc08f84e51b323a12716c58b226d34ce1178317083a166c9fb8851262a3e8c6998e2d1cce38cc08a8c869c5b34cc20e8021023e38b49f98e9c9c5b484c6438e2d1d2e3a849ae92858b7e19a44634d339c7e39f4642c0811909087e10f8d33083a00842cd80791deb3bd48e88edc843f10748828e691ef23b9442893151f46087a6cccc87226e36644005225845e0dac02380bd21a9488e2d986ef0dda43aa8f4c64123570cd419b80a891bf443c12788de9a3340e41278d18a2ab1a4c8aa4d19a35634628e8c675273d46ae01780650892101403088c121ae43e41b582e90a6205d28adc753242d34660178065080a018466e80bb21ae08bc1b592751b0e01e468c5105a7ee3c4a699c0791d69337612783e107ca33741ee91e9005e49b48ca8d331e9e3b647868d7320aa166c730811f21ea3da487cc02f00c223041b59274a1eb08ec301866b117140269d292749ffb180c45c47458e8a4d320b3c55d02cd38c62af8f709aa7354c08f81151c613b7e08f8dbf824639926a9ce7b023238f2359c6b320113376017825707ba0ebc66e8d3301e2450c112821d1aa615cc6df8061283a4cb26dfc289037a50749854d53a286087411280f1005e42c412b928520f6322c6a94dad95622abc2ec8ab29b3704d43a98cb29a6b00d47fe41f59b5a4abc0fa8d9b044234d46d6806f017639a467d862f1ee536b605d91d1017607d46cd82211a6a36b26cdc0bb1b3636fc94f4de3a45204326dfcd9b03ea02ec20e802100de3c4c6c393f710b61f9c029862f1ee633ec08e90f51cd1366e1d780bb1bc64bd4010841d03ea4fdc42d87e700a6044405d8e1500f237446cd8dad9b5a33ec3178e1c9b370e4c70a93f710aa21d46628cc321f2039c10981bf244a15340e08ccd21e638a21f9d223266d07d605d81f5253e0fca550cd9b076d0fce05d91d103eb01441f980bb083a00841c98dbf00de3b7c3178aa104423dcc8c284672552215c74f87f11f8a04ac0fa8f7909b644142854aa19dbe0e4c05d83af0b6210740108f131ee6166c23392a915423a7a76fc0bb1cd1388e01491629b7f0e4c02883f3017610740108dad1dbe088482e86690c5e38748c284672552215c42a8dbf0fe221d40fa8e231fee38520fac12b274e056c99891aa8147088486c81f51fa20abc0514edf87e602ec6d6839300a2107401083af0b624bd43178e1d08ce4aa46df8aa182560c8c5568abb068212e4550421f82263a7a10cc21f04320baa1f9c0bb1dbe4a7c1f9915b1dbe4abe05d929ea2b7014476f806f072604d407381b5027e4a042a680bb083a3c4c8ad93f710a2215c7d18fc51fe63dcc26e850b255a424e22e9092a2b7361c87ac1551d3d3b7e05d91d107e6039c02880bb22b6)))) (q (q (q (ReplayFast.packedGroup 6 0x1c6439992bf11e1402610090088e6f1cdc34e873a87070d940d5817886ff0d5c7fc42c787060b1c1bf4f9d8f4e44425d4c847113a3e725d2c403080a1ca257bcafb179a14bc5d34af595ea2e9457b852f17692bd65d48af50a522bf25d4c52b0a5a2ea27efcc111fbe416460751eb806a0fa48ae804b09564ef43e651e9883250d21cdc577073530463ab8c1099ab107466a43f1883e0fc2000c3e1000135d61d38d74a3c71064a165139882a44e27fbc419285d33be2098ff68abb15746774cd78842335a426c34d1099474696988c4a2a310648a8445789b6115a121c43f0485319e1868c669fbb021c7ee42b78dba0ada29dc3590a7546e674c92929b2b105c6ca51ab8d264bfa06fc03101bd448620c91209a17068c6854d85998636128cad3ff2625462e1f081f4a2f312c42a55133805e055c90691329edf0fac82a439b87363dba8a2c3a52831424622390909e930e747a44fada76a0f141fc9144906348041f48443228a457211bc60310623eb20eec23703b940d632e90350e4945b630192b2a2b7008c954514d81ce04d40da4fc9824a3f248944f63a29a3d8c3448f24a29b1a0433e8f28a28f01b46d25097a66e425c89ac66b0b7e180c21b864ea23f0cbc1185117846a33ea888c65906e21db2887c00f0095441e0368e529e3308d411c8f18a20b386c0368f40a1f308d487ac59d170143567f9932ea12b41647ef907da0b24252608cc111fbe416483e4c118efe1e1c3bc8c10a1770dbc13450958f26320282cc7990f06416283ec77f0eee303282cc78f18fd40261b78c8a99ab008466a80529fe708ec11c8ef69deb0f8469d4d69851649a2659c41922d913de27b8d68826f3fcc09b8ef5067632ca7f1c0350b020f5a30bc3c307821bb430b4661888e199c33087670d353efe64c86389f7b00d41eb93bd0095185e30b85ae9efb04fc8ac4f618ade447a784c8ed0e65161e10485870b9539e60e393e498cf1eec82042b785e6025c15b4c05980a39e4600878718cd39e63c2879d182530163cc87970efe30126a8c2bf03e502fe05e80bf00c53376032836f00c514ee38d83188a6f14ec29b840c999307bc18193f121fe500265dc4290e924932654c447259d326e22c80c5011d32462b89366991f068c6ae48b9917201bc75b8c9a9173330c11d81a3001619fc2ca806f195205646478eab195e0e942178cc919ba22e465d81191cf23242664c60305ba33220acc1a309020562661c06f1aa23ae46614d5180f6018475c8d50807700ec22283d69deb04dc07491b89de70a9c15680e722f13b7e75c8d649dbb01bc6544ed7888e42ea73cc12d1cf1056607381589dab01840b74d01816e3f8a67ec2ab0552469a0d1ccfd04d6068c03e80751a02325475c816e834733f403e81a319fa00bc03a8c9499fb33f40378ed499fb018467e4ed580f23252753c3df03e90b7615582a91d4d077e16c82dd05520ab4083922903bd3b4615582a70b5207ca75cc2ab05524a4275bc22120b13aae15582ad0752451a67ec07919f93a6601781a29d071b5c9c54e7989da077a6cac421083a3d526b6c1151d3135a6043832727d935267bb85531ef9000684a8fcb00024f9c4584d3187be02ea68ecfd3267616dc0f74ced88061482328c651264920ce209883310e63fda66accd50fc13376092801d082e44a484187dd0fbe20bc439922c976f10a48ad4b6b8826490256dcd77245d23060a1811309c234c245dc29706622012298c08727d9127e8fd88ba80af107c02b43f18e620fc210fc4ed02664a72030c06123d603c410f4253a36244da10fc061005e093c9e4416b803a2daa030c21f24da05ac0308d6b04a60f6c68e425382d6018493680791b190186129806107b70fb481c406180c20f6c0b5910f089201e468b40618a4a00bc0b582e305d2443c127840521aa01821edc16b07b636546c043db84a605ac292802f05c60ba4887824f07f201840ba85310d6a1aa42d7825787da0f0a129c25302d6087c1ed8d591ac246ec6b18d2501e216fc35a86a90b661bfc380802f221e093c1fc806102ae33b427082571ace127c4608cbf19ba1a4c19b8cdb1ada0464529c75915b5095e20b83a504761654a0c88b12271094e0b5821f1a0605ac10f80791ac105ae10f802f24da05ac12981a31ad1094e129802f14a6095c4514ac7889241f2529c253005e093c08281cd07da2b1a129d26d043e05ac7ad80791a923b520b5c16b005e4214200910e83470e9c842416b82d6068c129821f005e294c82a83ed1d6e3d4a563d10f07f2093c1e183c121f2452a0d1c02f04ae039c8588d29220e235c99681a30512037c25681bc94a705ac0178a5307da4152529c16b043e294c21184171cf23d62529c16b005e093c0308105039647e4129926d039a173c8878449043e415407683dd24462b1c73c8a531e122edc7b04a53874a19d49a18603176e3aac5298e82976f08ec2df8079176e16547694e7981da3372563d10f0892087c7668f051eae3a5400f8115158e1f74029823b19ba3d62563cfa310ba2b1c8f1416b82d63526017824f265a4082551c13f11cd228e1f6911c8a4f201c451416b8a4e087c0b58aa3049e465403c8ecb1d723b72551c21f005e093c88880611ea63da41f6900882d7149c10f802f24da0f2421b85bf154619d41f1824f00ca01842028449027e) (ReplayFast.packedGroup 6 0xcec19c81ff097a47541968305054e116c25580ed058912ae35d83ad0d8201048ca445ba1da116a0ffc3390676147431981ff038b086c0e241ff81e20ce419d851d0c66029c23984c103fe101c276808f008229720ffc3390676147405384c108e611e42558c710c6605d419682a70a3e0fe41fd854103fe0434085801506ca05e49bb8cc902de34e46b0807d1a0507fe0478a5d07f6010602091be82eb0a9c182833b067207fc6388b591a0a32fc31d81750f7e12f46da8dbf06ca47d407684c7158a1aa41478a5d058921ae0a591e8887b10f44354a5da1b2012a0bac33b060a0a9c19c81ff18e22d648bc833918e20cec6828cbf0c760cb446786a9213a29740ba853127660b1252ec7030216330467b8a5d1a9e345c03e8d8099ef1c0c0288af519ee045468b4cc18e060a3c8fd86fd0e0233dc68b811514e12d6665f81b30726069c1c38fa521422d6493a8d4f00da330293ac70323f729740288af4a2f30d8c9d24dbfa2f215e20ffc33b03fe18ec196828d03b52b4e6df8e3e83ff07fc56981c50c652b4e19d863b060a0b7c8fd868d15a54966732807b1ca547ee16f830505ce0a9c87f81ff00960cec31d931b067236d416f830505ce0a9c87f91fb03fe0cb40e280ed07d60b1435685c724b20054948526d80ee33e292cd269197e4964083849d14e149a61fd84090c8149661038064a4a301e403d806f1b8933e603c8f3696b332fc91f8cf90a8d2b4e078839e83ff07fc196820104552b160d987bf073d2aee5698abb09fe2b1218dc35706352b469c088e8959b14b41af936e83cb0c141138041008a07ac0f28a73126617ac49c801a926724cc00d4a739256006a538ca7116b22b42538cacd14e2174c5394acd8bc217b456651a98c920d72676c6cf0daa2b8a59ec2fd25f52ab66768aac94d729ac59e4a6194c201645484ced99da17bc8d44ced95a217dc5384c5b8aa6153c75f4c259dc63b0c03a8dce96b7172c5ab4aad96b62ab2564cac9158a17b453748a991523092620c3f919d930f661e85010a06310261ecc3d0a0e316a926cec11dc201d46e65241802a08ca5a2cb450a0e2d4291fc3f907fa151a917c1a706ca05d2916c3630416233a764c1a71d912aae555878b0eee2b82914c0611d9107160e281eea3f71eec80d51d587fe475206cc52f01b1478e1ff822e95672adc3bb8ab295f3235c57c51dd8f9a0f5422185b68f831bf437f87c095572b7c571877f15cd2a9e5538ab509fe2aaa826d04d220e29cc2ec8a74a20f17cc961504d94ee2b742ee8ad69f2718fc6bb923e9d930d946174a6b94d6177c2fb8a7294d729ac2f08aae95332a5c2ef8a9888b7116c39486c69cb70e9c6f1c6370b5931c637f8367119d236617e821711b21c22636c3630e0208344674c2f820e05c259ecab314ee178c56b48a9915230fc61785e518592cee2c58b3d167531ae035904c98534ce47694b5b94d617b45594b57a4a22d4e5a985d50bde17ac5ad4b5396a6177c2f18b5696a72d4c2fb8c6a984b30946148c690be231aa614c5df0bb631b2612cc29184a17646134c3f8bce17ac6384b5995ae175c53b41079bc6041a59ec5ed0bca25a259dc96b146217a45114b399cb63e4c6368ec918d50416283850313ed00e60e5803902092b2e2838503187d2b0e5e1805115b12b065608b590baa2cf2560c5d70bde30b2531ca63158217742fa8c249583298c59c85db16a5298e2e885e90bce2cea52fcd1300d632f252eca5d14be2b042978aca94bf14b42958ac294bb297c52e852914c536ae8838daa95132a247a6c07b258d2a2678f806f1bd12a065408a8909fe29fa101c2031e99205e41b853a848f0d541388247063220e440b512d81e244b2886c4db0a9e443289cd409116244e28dbc311044d442e07880352215144620f8510a3431cc485a510d824a105c00e83df08ce4a0a82bc41d076d3f9e20c8c8a9ea309449ce4f4d83fe006a391c7230ed53d1e09d8db497c312045f04f3f8b3a48ba79ac20104d1206640c82449917046c8ad472581e2450c112821d0e4a05940af8c8b2836235a392c0f1285206f41cc804883c7403c1b9817302f21c94061810c83b71844117400383c6000c0ed4f298d563f9a58ac2ff26d92bfe5888aff0c922c52764c5dd16ad396e72d8ec916aa174c5ac4ec98bda17846344e5b8be617642f28b529caf0e9c91091dc80e701cc9268f4c9bef057c0b293f0825b182c22391a080e704b472d80731d92395c8868f3480e73ca40398df69e53395c9828f349d27109c9004e579e7e47ec0968e5b1cae155c2a78ec9026e3d1a72bc02f215248a47a8812d1cb603b41e4817d207234a434c8fd30cea16fc62e8a55095a131425c8c5518e2310c2479258825b04b4794922d07b64902716c44b261d0fde040802302323fb4986412d825a48b2039c0731e7d04b68f18f4707ee3a4c09690571bee055c401c0f1236d0fde79f91fb1e7e0f948dd8f4d09c23cfc21891e31e8e05bc04081190822008c1d18e57027e4784400880310aa0fdc1db86011c59395e2b980f11cad4936926922ca3c748b48f1924da376490682b8df6a3c73d3426d812508ce107401191e307ca3cfa917c23b19a9478e941854f1e7d4426884928923c548b679f922980f23b22912c015021d4836027804b006647d28fdc06f1bed47e620d9404a0b3)) (q (ReplayFast.packedGroup 6 0x1efc2f98c7e95ff0cec1ac871b063649849b2875f01ea14949178aff162231b43238b0c95df2b4455387bf0eea029c19d88d1167a31ec26385f518712bb617e870895a32a9c3df84bd014e0cec5688c4b0be6313a55cc71b106e23bc18d926126ca2ae45834ad1954e1efc25e80a7065a2b445f585f317d12b4655386330f5e1efc3ba84bd014e1c645688c4918a2189c39b88e3106e23bc18d926126ca2ae45824ad18eea0bf43658ad127152a9e57587af0f7e1dd425e80a7065a0cec5538b4b169e2d245988b4d06b21b2c96886470c922d1c6368b2a95d718cc1c4839500720cb40f59361014a15c45754aa7814e0cb419d8aa695d7082c4678d2f046a352a565d26126ca2ae607a8525245d2a9e3d787bf0eea131c2b58ab9154e03d407b922f15da2bbc2f88aea95732cbc59a85f116652a9e5538b65168617c45b04aa7a4c21c6c42088ed24be2d8c5a085f116bd18ce3d787bf0eea06cc25e80a700720ce4196833b01da4d8426385710c66127407a8aa7163a2c9c58c8ab916512a9e5538b9f0be62e72553c49d01ea2a9c5bd8bc717922ae60ba92bf24c12a9e24e80f5157205d455385f316f92ae65e58aad8bee2e4a0bac6d502e92a9e47188370be649845e64633950e2a142f98a64840f35b476d40a78072132c31982bf014e12dc19680a5040e478c19d86ef18ce1bf419682a71f260f0485e85b494ff0d9c3b74207854e0cec01c86ef0dfa319c31980a7014a0afc25b8a7f060a0d8c916820694ff0e9c1d683fb1f2616d2319c03909960c14319900494bf0d9c3d4839e8c674d8437e832d009648b49814039807218cc52f82210982297252fc0390c66071452f88cf14e303c422dc45b19fe01ec6874a5f807218cc19684ab86c64c0a1c2c7bf0d3509ce2338a7e82eb4e2c92f871516fd01060208e5f023e3b3a020c123024a38ea01cc041007229c413980ed20f20c140d98175065a0a9c1c28a5f005e012c5378ac5095529be1b28363286d297e52f839f06c64c0c5538aad00da2d1471c8ec514de3aea556cdc31b8a367c6e390f91ba12a9e03580771bd2375c6f98da314df08ec87a4385854e0e1456582c50d52235c9064a5f87121efc59f84ab9f2e22a2020c03904e601040ba82a709560f140d98a5f14de05bc926806b00ee37ba52fc38500c2297c57c44ab84e600e40d98a7100820ce41968305054e12ac16286a9154e0e1446b8061221e041c24e8aac954f06cc536d26d1d821b6603d8ee0895706cc5658a5d24da344c76093f100da0d941b194371b9900e619c833b007212ac5388273065a1b645c58bbd17362de45dd8bab15061e3436a8199089e4e2c2b288a711d51b6619c833b007212ac5388273065a0c141538a6d171229f45ba8b8517262e4438c86d90f1a1cd447488e311aa20dc59e831b0ba62c6c5788b8d06ca3e5a536c339067600e42558a7104e6010418282a714d92a0646a88e9271529be790807b1ea929b62ea85eb0bde2a1c5cf8bb117822c941d881991f2e0e1c1e28ece807329c4139817506720cb419d8305054e00e45378051154e29b41c28aad0baa0a3c7cb8c3e94db014455c83b1078a2a045364ab98bd62af2540d355047234e486f930316b64222536ca6d00a22a041d88ff31e152a0655c8abf089e18a47894a6d80a208d411d8f2507622ae42278f3a807309cc020817514da08d411d8d931e860e4c1c28eed119e01ac12580391c3929b60208175065a0c141538b5716b22a0403b8a6d04723bb452e838727e12a066a58a8121be4c0c5adc61506c60804874826896b33c6477e4b5780820e4c0308acb1d6201ac6ef4acb84422972564c71906364afc9c54abb9ce204647524a718dca1bf41398305054e406c1c480ed058a4fc452e427389960cec19c84c714e212ac1398393072a0f740ba804520f201840fa805118d62b246e3855f1c0929c6139839307ba01040ba907900c207d455d4a6d8472364a139c0f1067229c4263804102ea0cec022907904e629bc5ab816f00ee4932139c27314da2b2c5abc0771d9d2b2e2c9827b82de4b62139c27b04e6175c2f68ac396de31b45e04a71898e01040ba8339067603c45a88a6f16ae011483c83eb14da2d640f785870bae29c45658ac296b33c042c98ef696af0ce419d84ab03a601145364b5199f23b025a2cdd700d63aa255dcc6b1bf92a067a1823b21123bf2537cc3d1575082e5a281cb041608aa255ca8114de12ac5d94a6f8a0e140c5cc4a6d96a229bc28184ff14d92d465a68b510a0229e2298c53109ee46625a2c1cb268a08c2537cb4514dd12ae2808ba088b701dc03c8d4683ff101c00d417180f2371a085c365095605c2020c1ff036612f419d8339188205d419683050082003c00a80a5099212c426385710ace0f5422d83830216023c35786c1058a4ddc0f7869b209622a21c1c365070612ae030839e88b713b4274808e808307fc25881ff08b612ac1fd804089570cec0ff84bd0672116c290840700831bf435a86a905ce1c0418280ed098e0b143e6804116b5116e0ff81b308b60d9c18287af16ae0e7a22dc1ff036612f419d8339188205d4182845b0d5a1b9416084c70ae212aa5abc1ff06760ce425e84c723aa0cb4153838511ae3ebc11844ab854e12ac1c290ff11ae0f545ab85c70b0e43ca255c39f0d360b7c1138b3e88b7) (ReplayFast.packedGroup 6 0x2a420bac10b014e0ce4196833b04e205d45718a9d14ee0d547fd81f9107a206c122805514c23b2400784c7009505d619d832d0672029c25e81e504da131c0ba86330bee234455a8a97106e3fea136c1e506760ce405384bd04da042c19680a504e229e4534853b14f61c6442087770cca23b403986450e660a5430d869483cb0cec19c810b060a0cb4052827118e212c41c181f7098e079453c8a6914b20d547fd8059107a206c12241e58dea0bf42fb81e484db33b43658abe83cb09c454b8a5b15520a841aa8059017220620bac1750bee2ad20bac5f71565042e19c810b014e05d42638a7c8303386403c8dd482eb2a1c2fb8a64829f0d8c146839e82170cec0858b270676029c5e584c71559042e0ba80a703ca09b45e2810b09622e9a085c0a7060a02941968b7d0e32053c5e686f70542141c0d9803903020d64085926086b3115436a86ef10762104421886711da11b42bd8739075e186c2d6418189162f341ac8af715f603dc18d80b9107e202c0c08150829f06cc258838320ce2e9c57d828d017203dc1ab831b029e2dba136c32d04da2c642fb84c716e909b60f286d50a0e05d4052832d060a1c641368b230c922ca43bb87af24be238c41b88ef159519260d984b10706419c58f8ae9051a02e407b835706362c5c0a7c83f03020164405814e84db1c6415086f50daa141c17e826d06ae0c6c41d884111da4e2c3bb85f70c9231c425881f7101a02e42638b868c93131c5ca426d8e321b5428380a5097a0cec18287d1119e09b432448cf908223b49c58777098e17dc5ca47d1814a0c141c185f7098e2bc2324c1b317922bf41b2839f051a2dc41aa88f1021703d4085426d8e321ddc136925e83cb12f4053832d06762c745cf8b7705fa1c643e88ba30eee19240f2811d24c107960f2883a8fa312f41968b770542029c5cf86f5014a0c1463884b1070607dc5cb8af306ae0c6c05c87d08c9312f41968b77014e2e7c365833b271609b647481e591aa18ca0bac4bd014e2364182832d014e12f4052826d03ca1b540ba83830c921e2c2f987af96322b2457446498daa029c1968b7d0e322bec18d884111da4e2c33e8738870706cc29e838282eb1b54053832d02ea2df45e6877906b24b443248647158505d63c5817511c620dc47785f316522c6438a8acb06362ba2136c0a706762c9c2f98bca83cb141c46c40a584fa09b40f280a50a0e29d43d78775097a029c19688d90c4e04744678b310be62faa467ca8f0d9631444679261188a20e463688f320ee2f6a547d05906b231442f98b4e91b32c742f98b9e919f0d64323926122564972052ca750f5e0e243ba84bd065a0cec18282a7014a2fb462988cf169a3e5c62386470cc9233e19d84bd0eea0794052832d17da1ebc6298ab911a2029c3198c4e814b29d4053832d067602945fc827d0be62cda13ec039041703b49b040a594ea1ebc1c48775014e0cec5478c810d9e0294467870118f203b4053833b19022f3c01c8305200a4d840e78b6704fa07ec46c40a5814e0cec6408039014a4d842f98b66814b0cb4052820a951f29d40f287af0f7e0e243ba8a8f11a21994053833b0c92191c5498b3d17be31b463b4a9386760c14549805117852a4e1538c6d1f2e2cb2547c83711de2bfa53ac1e504da1ebc3df8775097a029c196833b151e29d4468883711de2a4c2838c7f15fe2fda549cc4d17d21c6c9309365063603d4292922f16052a3e63d8507189129d60f2826d0f5e1efc1c48775097a0cb419d8305054e29d45478c6d1526141c62184c70bbe305a549c7bf18e6131c2ef8c34951f2a4c2838b5f17ba31fc5fb8f97151e31ca549cb4917b231345f48f9718862a3e325866494eb0cec25e87750c670bf426387090d9e1b2c2fb8c1883cb1ebc3df83890eea029c19c832d06760c141538a990c662b7456f8ae10d96205c46881e5151e19943258ad51f2e2bb453a41e586720e543df80a70c662b7401c8c6d220e29d49b08201014a0792319c2a7060a0ce405383890f7e18cc54385f315362992319c633054e0c1419d832d0672029c25e877507121efc3d78a99154e2b8c5738a9311a22b4453c8a9b9f2e131c54d4a938e360d6441b88ef160e1d7c549864718da2b62553c7190c4e1ccc67686cb157918ce1538305065a0ce405383890f7e2a6447488e311aa20dc553821315a21c642f98b070c662a42568c775097a029c19c833b15c62cf455f4aa791c623bc153830506760cb419c80a70eea0e243df87af15322a9c53c8ae71f2e0d6438d875f0c8e2b62553c8e3106e0a9c182832d0672029c1c487bf0f5e2a6429d88e311de0a9c182832d0672029c3ba83890f7e1ebc54c8f97098e2a6c56b8ae506b2191c92e4a9b8be236b254cca9b153a17cc5348f97098e2a62136c389065a09b43808c6d119e0824115426d84da2bac3df80a706724132319cc6d209914ee29d8a7a84db18cc3ba8aa715a22bbc36a826d0e324e2c47488e311aa20dc477831b161a09f45824b0d8f5e1efc3ba80a7161a2c3c5658c7c961b1dd45764b0786aa0c62582c395036615c45a8426d954e18cc3df83950366029c1968b0518da15c45a8827d04da2f42582cb0517e617745fa4b058be64b02577caa70f7e029c196833b15de2fdc2f98bf895df2a9c3d787bf0eea2bbc41b88ef15fe029c19d87af1902))) (q (q (ReplayFast.packedGroup 6 0x107401083b710aa21d442c87d3075237246e5842f154e2a84334845324a22a6c349868f1baa374c3c690fa954f325c64a874e954310241fd863e91ff23fc6e549718e9e18fa47fc07b1b8a2af455083a71b8e23fc6e1802508220edc42a8875154e0ea46e483ad00322acc8cd90f31f2a374c2df8d7512e2287a55ec3a71b8e23fc2cd8dc2956b004c02548ff956a162c1d38dc7154e10740108aa1076e215443a88ff157a37146e58ab3053625c61d48dc9085e19a4349863708a637543ca8a9a91ff162c1d38dc7083a00841db885b0fce005c0f582211b8a29244bb897100a6011408888ff0152024c6cf4abd94920a0c4aa4ab5992e325455a8ab98e9e49a255acaa915670e9c6e38aa103e92ab653b86c6954f2a9c1d38dc7075237241f081f51b8a29244ba4aa9a4a2372a553c975154e29246e24aa788120fec64b8c950e9e18fc34783a91b920eb46e985c70b7e275a550c3a71b8e0ea46e48a9d87be372a54dc3a91b9210241fd83ad0c7e1a3c6e985c70b7e28b23a7c7430e9e42e212ec1cb04ba466a478cfef25aa08b20a8c35711e20544405c80b107d2a660958d148aff1b4c38b857f0d4d13f626d84fc952f107c398943323412a4e1f687258ada1c92548c24d23352a3e38c831a951741946e24a87a2464f6a540c22d045e0734192916e80eb01d46e84a7da22a1ff48904a7b8196037a524c239149201ec7724085a7d202149f84a778c320c9486f4a49846a292453b8eb90c2209ac7f781c72766169c22d807b00da372c9a88325005e43a498e90b9011a006a524ca49046a29da53cc323046207342984a7780f63aba524c1c703e63534524931f116e17149d986111fde0da424e8eb9055e0ae419a926927660c5c0e3807b1dc238fc7668a77003a020423391c694ef44548818cd300fe4bca45bc611084e4ecc0e385a91a3d171645b8e7c807f00fc2e283d694eb104c8678452916f29d403d8e768a13136c20f91530e62154428488b694eb01846d9806f1cf929be01a8f6e94d700d41f58fa694d3182c347935c94cf0f8405d4a658b1610740108aa094c305bc9284a5b8042047426e928294b30cb414848f7853e0d447d5881891b3140c04c86488f3f1e7c92548cf85f61b3c0c4925511734054829486f861a4102421c6cf08aa22aa41ec36f22ad206e1b793ea90331b5c15947d1856e405416447af84060132351c69d0d4611ba39ac0b701ad0366297835f01b24dbc35cc88d11ed0c1e37283070589032e06592de8d2b02d40c582c881ab02dc06a4665816e115404b8493202e0352324c6d5056a209c3ec888311da11bc35187348a7f1c8c819863e8957180c21f886e860b079475c830500c212ac6c2800b0a7d12ae65a83e51171121620e8e22860b079403082ad1dba357216eceab1ae10ab60f281598956056432484ab00c232d41568d790842007c2428cf1023a137475c82dd1d5636146c58d7104760c12242ccb51de614fa156c2a7055a121429fc06b1a1512ae03084ab00c214fc1f690fd21b6337c6bc812519be34ac75c82dd1b0a3acc6c5453f8346342c0358cb4860b451494342ab897e12e43e541e59a86330c30d81e4849f304484a8c1483cb0794651422b8356018a053ceb90456029c34b422b9d723adc35886c30b5e361418282ab05520a9c33281a30a7e0e4c34883430d721ec4115828b049e2d4c45c4665847634aa29fc3930cc90c1629f80610609199635f86b105520a9c1a1834102721d52319d05f27290c16319853f060a192675b8d2a860b0c1429f8eb91b0a180c33482ab05520a9c00f822b051a0d0c1a0872b211918ce29f84ab9d5622e403783e3195d0c1629f82ab055218cc1828d8b1986186c29f826b0956068c6c488b88c670a2c115457b916221b489a453f860a3ae434b4305860a0e2425582dd194514ee110912c895701840f24389a5ca01ec10543058d1e029a13ec3e1191509162ef8a2284173b5474c8d5c83cb3b5474c8d36814f33f465140a58a7e0dcc064876f0d7a128a04fc35b016a20aa021c5a51cad00e607880a5014e00e419c832d067607941228043013e07ac15f87750dde005c1fd840719220e0c086849d041624b449c893b124e247c6768b3d09fe2a0204fc1e5072a116c19d8339007202940f28395048a0afc02181e9003601fc2c580cf055e09f41ee84c107da1474182826d1512008c20e809f01363fac1db4305860a091402182a70ce10d669368eea84fb00e4122804303d6012a085cec318b63b02021c305048a0afc01c81eb03ca0e2405280a706720cb419d82a7001e010c01790ff020e1c040858a6a83cb091419684ab060a0d6419c824503ca0afc01c827d014a162c196833b019e0abc153810b020e01fc88783dd09820fb428e8041013f10741368023076e215c3f8809f08ce047c770806f1b99042e24e851d0982042c906438387560e9c1fd851f0911082e49891e483ff07a437782a723ca4d140ff820a83cb0c1413e80a706720794122832d26050d660308a6f073d09b613692a31b3d09b695180791b51091601c830501da4012105c7292171029601c820b0149042e08581150232334a085ccd1023e339a052c0a500a2042a0bac3a707f618fc2da40a5814a06cc0538339060a05d40f2cc6d029e41320bac33902ea299c0f284c71515079619c80a70bee) (ReplayFast.packedGroup 6 0x109c0214ab7816e0bfc817870885ab0b54830461787fe185a526c61106464894118474188521d0483949f180524f42475c43118dd238e2188cf491731a1c039487f958638bc72f484195da404c32e43f387c20fca41cc419251e448240dc81b10722ed43bf8bb08beb17d459185db164117d62fa85e3177d133637e84cc90731e143cb8bcc90372f145e48781175d04b6096842707851fe65608c2716aa178c63447bd806a083c2e547b5a482043239dc2630c2a0c74119473787da4832386c437218d1a8e187881a8d2b14a4477888726de0b2c9654649812e2bf230ec309051e419a2bfc7770e2a497a0c1cab303061872137c26f05de3e348088b188acb071c9a845458dc216b2299c99f0f1e2672295c6cb249e1c24165902a8a0b00c4a0044b7a0d20b1a06ac45501aa21fc2384313833a035a071c6cb0f1a1c2204fc09f01c621ba15ac36305120e7a071c2b50f7a308c3dd8c370f6a30ec3ba80e317c60ce455b8b950a06189c39b88eb114e11442b240e381c629341798840856b1ef461180e3033a293213cc2f3030b024c36b901881c706140d38b01035a2adc2648c23096e130c0718c1d183600e49c38be3111240c49c241858992308c13c8be3067200e455b80bd01822c042a28c1d0a5606142618c1b0676140428e8eea84f30c4c5a182f104f2132461184c3096e306c60e86dd056a209c4419385148e2adc27f833d18750c4e189809f10dd0c4e13c87b518761b5c3ba809f06fa30dc2648c23096e130c60e8c1b08aa13fc237888311d61cec3138b9484f3130c60d8099156e0cf460d8099156e1b74264827905e20c4c5a1437d8f761c42189cc3b1836308c27f830d065e2e545f38719062630ac314873911c620dc7fd8bd706c60a241cf87bb186e18ec22882811e750c4e5ca8c3b1836308c27f809f18ce491461b839508a2189c1408f3b15b63cda13cc09f108221ba0c8c0b70591027e3718c1b0dbe1c2c0c88279013e2ff213cc6e517c6064452682f30dc6306c04b870b053e1b8461586df187609e492d881f104e1f6444388830a0a12bc61184ff0f2a19220c8c70b0dca2f8c3718c1b099212dc6118c1d0afe2c049c3888f204614cc5fe82ef06a20c4c0c8837c8a671b8c60d86e517c615fc58086df18761c2c2648c2309fe12dc60e86c9165e476c04c8ab7270e222441c8b2d0a662f5a2bfc70b0e1a1b8461586e517c61b8c60d86df18761ac405e857f0d2a2ff41b281a7073e1a8c1788b431f2e0a3c61885d1186d1a8e7c58b948d2b1b8c60d857f0dca2f8c3708c2b1f1a2e522bfc0bd096e307422a86df1876132461184ff0e1a1b8461586e517c61b2435886fd103e209c3ec8837110623b49c2846d156e1a542bf8bd715de206c61885d716851a5638586e517c61b7c61d836506d62ff45f383131d0515fe38586e118561b7c61d853317fa0c4c2c987368a670cbc58d409f965a2f5c3728be3053e1b846158c3b0daa293404b82f3056a207c41387d9110e1f5c44188ed013e14142578c2309fe1a8c39c86291729141652686d508ba27c460e84cf0df6115405b88af0926291c2a6857f086a136c29985052345027e44386e517c60bcc14f86ad15e21a546188c23095e307437d87f9013e0f240fb85ca84f3406c5f18b2f06a2062445c8c1b0dc612ec2548711184630745a1852b05e62e540e8827906f22124411888b26c60aca45cd01b17c60bcc36e88b905912cbe05a80b9149a12dc60e4b2da0362f8c37e8363061a21bc35886ad0dc61b8460d8b2d16860a24100839f05d6089c7d2817d0166073c3e88a4c965b30ac2f485d7186e49ac6184313862613248058c230f2a30ea595c197058d2ca61a68ff8964f408c58e4b25816e1f4258fc6db05652c7613a834f07012c6e7fd8be690830e543ba87bd0f761ed46118c3718761b5c5ca862710822c6c5eb8ab7065e2f9c38c873311d2208c15981cf03a24f545a148418dae189c58d8ab7065e2f9c7fd871910823c2258dc503258a024c04c8a4d0986306a58cc34f06f52c5e922863a9623139c28f4b0f87da0132093d375024e202441f4b0d8dc621ba583c6fb059a223424a4b058aa2153c7514b03823238d257fc119024d054607b815095fb0bcc9bd4afb8a0e38d257bc099012a240a579c119208d2bc637c81fd013d2bbe380820d05d52bb632e820d0cc52bae21383c095d3161c2e583ad00352b9e05e922e95cb3d7c2ca8f0695c71c0ca0d4ad98e960afc991481b8402206a56aca7726392b4662f8c610f1e2ffa133c57526cd0466561811915a22b5486d8e9515b22b4408c8111023e17145618ad50ae603c47458cf319e20244571806d037e36c41c882668b870fac2e1933c95c71d4c2b984290a3e03c40df931b1aed2b66745816f15af01b46dd4ad59586047c08c862f0b892b46561811f023217143178ac8959719543e24ac995922b0c08c806f00f636dc76a90db1d0d2b2620b8ac3023e04642e2801d022201bc03d8db70ea6436c74391bb1d1e10c41f280f10ae634f40df845d072e49fc6cc80729587049408c8e9b00f63a34030806f1b792afe10a8d20957b18449ae43d38e061c041e94ab381320ad2554c78d09fe3a0a54ec30f06221352096d22102592a6e5548ab3074e371c1d48dc9153a2a6a553c677284d2a6e54d858b154e49a254dc3a71b8e)) (q (ReplayFast.packedGroup 6 0x13145a949338662102400c86df0eaa1c841184923874e4cbc78581d71305205e08083310e8224a45e789231272205c3ca8789127624f436f871f0ea9205e40b8925124624e449884c9002e12ec05586fd054e1b9485c8a77060d205e498892312722f3c080892906620e9c1d58017055e0bbc49988fb01522f5c49d86df09121d54931892d0e4224f436e9053124e205c40f4bd7855e248c49c8bcf020224a41988741075a0e9c1d5872b0f261df449b893d068a4cbc7ff87310dc6397c04b892c9267248c264893892472f3c080892906621d0420383a70032004c200801705f61e3c3cd87830f3224ec498893d126e498c3d08f990e3e4cbc81d86e90dd601a44918109123a24cc057892517ae23fe0c6805911fd2f5e1a783a702fa108c13a805906f236e46fe8da5109213744118f8d1f912f3e08089290e820eb41d58bcf17ae24e43c18799127a24dc37f8bd897af04044948bcf0e820eb41d586fd17ae24c43ce893717b3029c3a24bd7820224a45e786fd075a0e9c1d5857317a3323c3a24bcf8e82101c1fd851f127614843c784bb12712f365188a350eee28ca5e5c4070dc60e0a5e2c79112612f0666c874497771d0400b80a9015e06cc2618b40976b188c4be4b2d930a1e2c4c14af381ee05fc2e247d1816a1f42152c4090032447a080c33102021a6c20480191769040620480191906102400c911f0e822eec5a08b2d080e005c1528af3021a04240d58101146628c43bb8a35071f14f4807410186621d041d3801308023d8c1c781010cfa30a2579c74117762d0c5a08bbd065a2bca5dec409003208c2579c3a7177a21fc2b98af2977b005c05484bd015d2eee43786e1061a402c80d83310e8210241d3801903e62eec5de822d051a43525dec3a7176228cc510801903e610241d386291e162e6411a81d71e4a457c4ab4bbba03621bc370801903e60c3480583310e820e9c4c3897d17762ec44c14bbb90de1b8c186900b06621d0420383fb074e004c997873115ca146426484c500912ed6146822c96eb0eb41d48b74976738040378f58976319f43438f58975f25b44f785ef14492eae51086291465239659d88e4974f0eb41d380190b6216b416081ec968f0eb41d482d30612172c5a34ba397462e9c50e877714352e9e3c0878d14752e8e51b8a390ef62862115c013080208aa5d0c32d04612e7e134822c973b02d413c4b9b875a0ea432b8f9497333ad40e881d313592e5e5ca8a3b0f12286a5cac7950efa28725becb7d146e1e6c50d4b93898612fc0264b91897227f25c6ca390efa28da5c5c74116fa1e3c3be92f714712e263a089dd13b61ddc3c689df25ee274a5c3c4090032320a5c2c969061227625bfc78d13a52df63c7879514312dee48b878f120d2de6394931d15712dde204801904592dd632a85c696e30eb41d48a2f209625ba5b7c3ad0752275c825895a96a30eb41d48a1f209625923a7ca2b0bca287a198c74106622cb430d83a715423b7c3a74b2d8812100495d8b50867b2cb419e8a3096cf1bfc38f90b896cb276c5b1c5d313a92066177881896a728942ea89ee848b2d4c12289e696a717545a9498f93c217544fc40d5935a27e44888a0705e6025c06a43318662263c1d38409003208b41328a8896c327b44f7877713e5263e19886988a6714cc4c74b5f874e0ea479385bf1e392d365a6896c96b7131c0234643875a0e9c00c86430dc216ca5abc0130baa174c2eb895d12d62d56265804696a7174c4f64b5187520eb42e383a71ab235ac2df867314512d3e00c901b248a07b25a3ca3114520cf62f08968859f0b3c358904086631d0420483a708022d1c1988d6b0d1e4aea198c3a70752356437f86fd05d21c042038401002e16fc5158a2f0eee1e0c3ac8a2d13ae358c1c98331067a48a484f4b47881200645a39295169d2d2e5a58a2c969f2d1c05384090032004c11693a90496446a5a6c95b0f1e25aa5a5ca2b0f1e275a5a4c9cd13da1e3c4f74b4784d60c144b84b45880e0fec26184c90a312cd659a8a3314621e3c4ec4b419682286450d878b142d2d0e49d89370f1624e25a0cb4114661e5c51b4b418f221e345184b3f93ca27bc3c889ea966f2cdc3c3879914712cf659e87870f2628ea59eca350efa28ca59bc9df0efe276a59acb3513ba1e2c4ed4b358f321e4c51b4b338f322862598c30905692cbe0098048965b17642ee896a954f131c48a47418e822a9c590c06f0302018458cc07b00e52a9e3a08ee900ee01ac03980610301239651089650be6288a3a0caa700e61d041d380611c0a01bc7ae47418e822c64553807300260ea401088e520420184109822100de10447158e0f1a66379a472cb19154e0c14039801304b607d420084090d1e4aec4728d7492e310241fd89708e831d047368aa700e6002c7c0841d07523db400980612746386478b802922c63e0c3478d748e832a9c039800b16420c1409c8f811b22101c1fd874121721d4423d85208e83101c3a04b2181222a9c039800b1f023ddc0928467164204ac20483fb074e0eac49684890dda1ba43204b219eee3a8c0928aa700e610741d48f6d07260f848ad4b1b8a4a128a58cc01322d52c069c182ff016e40aa577c06d1c312a9e553801300f601b48548e18954f01ec135869907520eb42e38f6d154e3e0a56dcfc70a1d2b0620e8d408087) (q (ReplayFast.packedGroup 6 0x277c4ee877b13a5144e0bb80410dfa04041988741075a0eac28987510eda1d123cec51513be1e144ec476d814e14545e047518a26010437e83ad074e0eac5e885730a2724cc02042d988da010406a8111002e4df405741778a26010406a811106621d0420383fb074e1b7c38f8b670eaa0a9c16c80a71aca1e7c0bb8567060a336428d8685098626c404989148de7101c1fd851f09761482289c0d508da0444080834a88db406c0204333866628cc3ce8a1a86671e4c3ca8a1683a71bac5b34041977a0354088810106621d0400b8041166e0db40e98b8d0e420cd497c80af0de627fc4d98a31013211b419941d38e820404020836d166e03540888331074e005c4ed89d913be1ddc4ee8721066a4be44d180af139e144c04c903b16a627540e9897486db21f445f404182021d041d683ab1ffe403c1b6804116fa276c5bf89dc80830354088840707f60e9c00b83350dd202bc28d887f274e01021b6c3ab075a3ffc39380d502220cc41d38017179e0db419a92f90ea202bc43f436d88120064393836d0eda43c408083310e821a6c59a4bd7897a241a5e7c407002e04341c78108971b2e343c787831475163637f871f014e42e2289c7410662040406a8bc10b1a277c3c089d30a26273c04c846c97830e9c0538d6513b22e5634283048b1b1bfc2c646f38e820eb41d383ab0f361e0c3cc86f30dd21224289887d142e1bfc38f80a720791bce37980d5074e21fc06a8111110b101c00b9270902f0e9c43f46f381aa101c1fd81110a360eb41d383ab002e1d4423686db0dfe3e647ff87450212029c675894d01ee271236dca03013226da236c3ad074e0eac66d8bc0866727fc19880d502220e9c00c80170eaa40ec3758a23136602bc04c81f3130a074e0eb8e4681ab11b406a833302020cc43a08409075a0e9c0e985ad0d561b9c59a86db171a44447f746db86620e9c3a0846d03a60eb42d686e706661e3c5f341d383a62f3c06a4545875a0e9c9074517875a0e9c2a245158db61e743c38a1c88db03540e9897c81ab03540e9cbd7102d035608083310e820e9c06a846d0a2e2cd499781d3146e18a44c241d388da03542c58517102e074c3a0833316fa14543798101075a0eac3c7878314763ffc1a1451788da0ccc0e988170e82145c4428b33968a2ccc50b4b458f3a1e6c51848858e820ccc236881703a6145c43e86ff075a0eac5ec487d90fa28743c18a1890fb1e6c3c48a388b23258c3cd896a88db1644236472d92c61e244b746db946a1e2450b45918dfa074c40b83ad074e0eac09c8bd08b1b0eb41d5874488db03542c5858d136a16445d786db06660bbc0e984fb102e1cb428a8a01095e283c22a846d110a1f645a2905312311cb620383fb0a321b8c388459183a6101c1fd84bf098a14622c6c0d50666074c40b83310e82101c1fd85910b1a1cb45ca85190bae17bc5ba84bf13d11cb610989688b1b1b4c3ca8793074e26c450b84af053e075428a8a0b1e16348c40c89fd08aa1cb440f858d0fb5164606a86d306661d043ca879303a613ec40b85911362285c2578515141627f422a846d110a1f6492d84c91229164606a86d306661d043ca81d309f6205c19883a7265e1cb45fa895712c60a7c28a84af12be258437d845508da21f444287db0fb2164440c4bf5880e0fec38886e30a322fb62628ae589922cba06ac33303a6205c198874101aa0eb41d3851715ca34fc5f1ca130f36288a572c3ad07561bf45ed8a130f3a2f6451040d58666074c40b874115ca28944d6878f0f2a1b5c5118a130a2a12bc26480d495cb0cc41d385b086670cc41d383330b62074c40b81010e820eb41d589d515ca029c5f189dd0a2e274c5f6895b2226276c3c089df0dfe1d125f6c10113aa2f8c4ee8331074e2b9499780a70666074c40b83ad07562fb43a28b991a492fce1b886591e692f8e0808331074e2b945f1932e86672b9440b8019066604044ea8331074e4cbc0f98bed867e27745f1c62912e92d4e4ea83ad00320ea40f8904b0ba6275a572c10113b20cc43a083a717610cce40b810108122b945a9833321bd2d4e4ee8741081200640f6924513b62cd43bb89df17be3fba572c409066e437a0e9c81703a610240808ae517d62772572c10106621d041d38b530b6227545728731265e27642e885e916dd2d4e5a9874106621cac0808b3513b61ddc4ef8b7513ae17845a682210d352f3e00c81f296a7102400c8bcf12fb00645a781f283a7205c0e98b5292d3004c264804683a71d043c98331081200645f68be303a60c444918d690459248e5ed898314422f5c31489231361074e1988bdb074e25f44b48983144218a40e98f0a92fb0cc45ed8741074e4cbc3988f0712fa2f5c3148b9912c925f61d38f0706624cbc5ed859512f92fb6198801917da2e9c0f74bed881200645f19245179e07ca5f1c7410f1e1cac080840900322cd45f18b8c96a710245a9881717d700645f4c33704612d4e5a98be78e8228dc3c18a3b02022cd4204801917c708b45efc40900324444393823097bb004c200806300ca196497b4bdb875a0e9c5ed4b5380322d4c5a7901b03e52d4e40b8331075a0e9c5eb8b5317b71b842da4bd7881200645e7c33304612d4e4998a25130e0404198874108120e9c00c89b503ae3c2c3128343146608b41928b9b1f3a28b451d87891436) (ReplayFast.packedGroup 6 0xccc26584c5097e243c259901b13ee281417b89aa86671d043bd819f00260ccc57289f709861b8c1bec37d009915f6009908086671c543a0877b0dee01041d8833313c9144e37e8409080e1b94220d0b9065a1ca2199c04107621b4c264901b095e24244d289e305ef1154164c29f0b36163c96682b6833f1d5c03480410e821d4425d89cf02ef12c426289d507622732034c0410e820dd403487570efa1d445c684c5097612c44f78a0107622892034c37502ee01a40cf82c9156907ee59a81fb03f22d2c5cd8532859328dc3a08b49075a0ea482582798bbe2d2a0cfc06902ee28dc17d86f50e822df41ba8b3514762dd426384ad09722d2c48c8a0f140202dc22a819b01ae1fcc4438493115e14942e0900f13920a841a6882a82ef12c403480410e8228940bb819f066505de0348a25008205dc50d819f898a27bc1d884bb140105de0348a3b16ea28b437c901b136a0a7c17780d513de12fc50081770e2212cc26586ab141e24647ce80b7033e267c164834f03fa3ea20bbca250bae25b206aca2500820f741d88a010dc61c445d740698e821e5406a817700d209e45cb833322221aac388851284f301a406a8177008212ec2588279098a2e6c27184af06e2196488892f70ee21aac38987270a4a1324388844107420d442be895f13f6242c4fa82f7137915f61d88965143e244450389c305ef0bdc0fd80b707960a84583444192ba27844f3890913c626ec4f482f703f61b5405b86fb08aa0a841a6857c84f312c43a0879300820b3c13c406981aa05dc0208069088212ec2e78643098a1bce25884e28c871d043c9804125ee1314258864313d625744f386550bae27a2321c2cf0caa190c1d886f192ca178c50f4643931e27ea2e7c041248a131427182070d561c42271c9f3144e0ec450144418e821e5402083ad07522e5c4cb80a5069e281437d84e3248a406c388904b142626ac3718a15053e0bbc4fb81fd07622794265890f016e1102271c7410666144c5cb406981aa05dc3a0879500d22e5c1998997128e138c289c5130a2f12c4509451392c62dd42eb8a1489c70d3c3a0879500820eb41d4924520361c448258a1313561b8c50a829f05de27dc37c81fd076227942658513121d01a606a817700820eb41d484c500d212c493484bb09c6406c82584c90a2e18a46cb8991128627a44d289090df207f417781d7016a23da28bc9f91332252450f89ad12220d3c37c81fd053e0bbc289d25b016a3eaa271c0d512d205da258d2450c8509e626289ea80d3035449080d502ee131413c8013071e012c009840100d20dd4020924509760e8447f89990762264a1d0c949076225121c7c013080201a41ba899111fe250a13cc0d502ee131400981af009106561d683a913d2412c4ae41778e821e3c1ba8939166a2e340bb89c703131c9c8888b7682ef05dc3a083750f1e06245bd8741032a1d045c6837517be2cd20cacb7d035e253c1ba8013080214cc03488fe83131c6415083750e821e3c5be8b8d04f205dc4a78351166a0be40c480b5032a203418cc1530caa19645a581fd0a65054e0fb8741166a0eb41d485cf169607f40fd8533169a0dc49b9828b0a4a09a402a815310160c6213cc741166a0eb41d486f90df62d2c50686550b9e14e416f8770832b1d043c78177129e0d4441d8ff882ef1d045c68b7d06ea2cd43c783a906e606945c5838f0a7a029492b8659138e28345a58c570a662f4c15081fd02ee245c17c80b7101a20ec9ba80f517ba05ca0bbc74106ea2cd45be8b8d0a7a0dcc05e8bdd02f1035606a8111002e05dc0ca901b26f906560bb80910e821e3c1ba83ad07562cd45be8b8d16ea2d2c37c8483097a12947ff8917141a271c17c8195016e0a841a680d30fe620dc4158a8f03fa253c29986591715081e1b9939882ef04443a0878f06ea101c1fd80170a4202bc055901b166a2df45c689ff179e2dd42838b4b0752131c25880e9169228341e5820681ab04443a087950f1e1e4c1ba8041080e0fec1d083a902ee035459a8b7d171a2f3c13c852113fe141c36a8b7519c6398c6728b4b07c216ec5a4841d1cca12b421784e3141a48c438b91de84f304443a08b7d171a2f3c3c7837500820ea413c8573097a12e46a98917169206541ef8e3e84f30cc425289b3097a283448b8195016e09e2236c3b114250b3e51083b113f903560bb901b0222035402083a9059e131423683e107ca3982167c2cf2036044437980d50e821e541ba8105068a1bf40208741075a0eac5cb8fff0dc2284c2c98ab91ce111b63a0879513ca26944f084c905de4dec2578909104e278c0ca87d7032105de0bb901b02221d045be8b8d179e0462198c3a707561bc4244417782221d043ca817701aa040426482d9935602644fb41778f1e0dd45be89b3012602645bd84bd13fd040657b89a70126242a06ac4bb179501063a083a70662040406a8111008205dc23682d90a261bcc3a8876d167a4cbc28b8a3b0e62397c25d86da8a2f0cc402087410a261db428b83a701aa044416c86f308da101c00b877d06a626d451282ef0f3e24640ca80931c764e244108847102e0de40848157228d1e7e020874102ee144c08084c90ea11db606a81110082144c16c86f308da05dc08083310e820e9c4ef89dd13461de44ec932f0e62397c0498099120e130c4e74751972e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2ac1c9810101ee1afc2b68fd882030fec25d84070a4203542898a03127a26dc28380991b5503de1c983870362005c25d81b3035608ac18686fd002612bc06682eb03ee0404084901b01ed042600b84bb015624144de8927012a141c92c410188120064952920a81ef005c05584070212040449f8903124a269c07b809515f5040615080170156085c0808dab0a0e242c4a289f505e602d457e835703f1085e150892d123a23ec497835705e602d432481f98df63eaa0d4c1f90351081e20383fb0272147a0fcc10f072612c493480d50812101c1fd801904620cb4197818912fa147c49e8a1d131226dc513850303ae2d620d4c409080e0fec00c8231065e147c0d441ad92f61e444c141a9881200645d0840907f618fc3a080d502a6043c00b834912fa2eec8078bdb17964e9c0d48791130624dc51081050c522aea0d4ca1712620b6450981050c4639c20c2c4070802057c2a14153946a1e4450e410f830a0e4c0874127851e011a087c1850e82049c3c680d500d20eb41d38b3513be274c0878b89040e195434786ab169616b45b1410f80d2049c3a0878d13a6043c48381a913721c6415082ff01aa277c0c2826b0dea05f44a080b506ae06b40a98357016a0a8417f86f5059a1f5c0fc41ad966a191432c86550a662d2c02c824883530354034821713bd043e3a081270f1a01a44e980d513be06140be8409003206a40d7810f21e2482a0c2c741024e1e3406a8069030a277c4e981ad042f15b480741ff8dea0bfc06b87f3110e1a9441541ad8e82049c3c68069030a274c06a89df166a1bd40be83a913720a840d68b89014a06a432c865513a2241c2998b4b016e0bfc1aa81fd22820b320d6c069030a26e43a081270f1a274c0be8941021e06bc0d6890683f30bfc06b41ad816a0bfc38c86f5035a1fcc06b41ad816a0d5c15080d500d2277c3a08b351056054c32c86550a662bc45a5410f802e101c0878069128226e438c87410f1a274c494831b01ee20ec41f880915fe141c4e78bd706ae0a8406a806913be1d0459a80b50632416a0c2c741024e1e342048019030a08c406a8741035a06c449e8189168506b61978930830b1d0409380d5177a06145d18189168106160d9832d03562ddc0be81ad030a254a0d6c741034e0144596418592360bfc05a891b030a26da0d3c367045606cc009865904d20804023415181ee016408c8d9c824f01a4204801913b62e8403489db1366085c0a88127122e2bf404982a51271067e3768640824f1d045a08a1900d2276c06a8a3902fa101c1fd8017034e06b44a781091272147c2818189138e0d5c07b8b030122049a0a8c74100d2276c06a8a391366085c5a084090032207c41b8151122e069c0d6894f12722a3c4e38727222208b20a8c0d514720ea40a880b5016e253c0528a0c82a3209c3eb89b305e605f406b40d580d21d043ab80d51746067c5e681ff0eee276c0a889b303f2085e0be81ab036606c44a78917173a24e20fcc7410eee26cc0fc871505aa2ef20fcc6d704d60a341478985133a25ac0fc82f103a20acc4128813042d0b561b089b30dae006400b839f065e0c241858985127225ac0f6891701520b540e880930fb2391471b88ed024608e439c42d585da0c2415981d112d5054606a80690e8207fc3bb89db0eae067c5e68ba3081200641808151029e0cb411941518e821ddc203801702fa06ac0d981b1129e042448b8939016a054419689c682a31c5418d80f702a220fc2978809141a2bfc28384a513fd07fe3a080d50eae2e8c03489dd146e0bdc2af8a0103fe131c48c82ff05aa05f40d581b112a224ec05a809501a60cb43f989c9106e1c6c18d42d580d2277417b833905aa1d0406a8757033e2f3403489dd05ee0c040a78ba303fe157c20383fb0026100400b85210af212b42a58365065a019461742d58e8203543ab819f179a01a44ee82f706022e8c0ff84c7014e0b8417482d5051e44ea0ffc55f140201a44ee82f70e8203543ab8041075a0e9c009801716c20ec451286ef067215f401c82e90b660cb40ff457d8026005c05593610099157e3ab874101aa157c5d142f781aa1d043ab8ba305ee28042afc4b90667004c25e804885ef0bdc4da806913ba1d0406a8757033e2f345d1857d0666157a2bec2f7145a035451b85e112d9157e03489dd0e8203543ab819f179a029c5d18409080e0eac184828f044e073c2af869b073e0b8c1b08b788abf05f40d581b312a21f4448c433388121004199828f0402199c34c433385be0b4c00c801304220a34562804685ef035451b87410eae2e8c1d680130752412c4b685f716b627ba0cfc77f0ef228da06ac7570e82067c06a82f70976157c289857d136a01041d484af098a132450789ef12320ec41798a25203a0ccc5164513854e144a2bec7410ef2035417b84bb0abe01041d489b1095e13142648a0b13d6245416782f3203a0ccc514455f94021de44fe42f785ee1de43bd8a1685ef28cc3c28a1a81ab1d5c3a0840707f6100400b82f701aa132c26284bf123212cc50d901b140214645078541136a02b429480b7012e0bcc4578e6f111e157c90840d589620bdc06a89ee85ef12c4053819f0eae1d043bd82f71426144c26484b1135a131425d89f912220bcc4f384af140e15f45a883338796199217bc7150e821dec37b80410da6) (ReplayFast.packedGroup 6 0x83434886930b8e16c450f85e10bc6288c5aa89e6841b03dc04f829908120fec1d3820d06920d9631f85b0869328842ee8a1e841b0eb41d485cb041a0a5214cc409075a10041d485ed0bae17bc2f48349167628a42e585c7041a198c3d4829886930eb400983a90d22171c4f48b55145503de1d683a912da0d2451285d70bd228b451985c70d2203da1b0c01903dd0d261a48a3708120fec1d683a70dc20d842d691f3169d0d861a48a3706b71b841d683a70b650d261b08349074e00641ad86930a8a07b42d8436181aa28ec4b6835b16ea1784516435b92da17cc519434992da17b4512432d804a346a18dc54d0f390c663d58bdc861b184493c43018ef61a52133c13904cd0bde36e8ab285e30e2418242d9806a477216ac3ed17c10b3e20f91a083c71e1c0f141858ada0612166c02120ad0b263bd8acc856b110c2e1403f888600fa152c3670f49027e395809e851f0a2c5f9428d82364aa213cc4190bfd096e20a8c9e849300748b9422b88324a0a10bc01d161507e620d91fe83e30fb48f341e38cd241f20d6c4211f9106a633a8eac82ff161491141538876137a0a7c41f21c9049e1f28f4e821f106c8bd410181d2508a07bc09f00d2277406a8a3b04d60c1407b8251052903de1b386ff0032004c146828f0caa0844009911a813f04043a0809f021e03dc5a08127061600640a784090459049e08080f70e82027c0878b41035a2e8a087c10f098e054c08080f701aa006400b81a903c6246c0938989177a0d84196832f073e26dc49e80a90612024c0bf896f03da40920d4c153020203dc00981a902a6040406a8953024e0d941c280d5020203dc1cf830912de0b4c04f8a3908120fec1d486412026178451741278026049a0f1c153020203dc0d6c013035318740234153821e027c08080f701aa1d04009815303521e2c0d681f113620cb419c89c516862f3c263891515e6253497b853d04b6078a0f8c1a9021e1d043c58aa70352043c3a080d5013e054c256878b141606b437f804104d60c1408089710d961bd41d683a7016e07c440f8827110e220c25c89fd08aa025c457846f0a4a1cbc53f82c90d5616b451041f18c922e420d6c7410f16040406a809f02a60d9c07b8b47073d06a6080874101aa027c0a9836701ee06a41cf82d306120eb41d4833d0b9628aa0d4c40907f618fc08783dd0082004c0d4840103e106a604f874101aa054c08083ad0752196c51581a905120cf20d4c09f02021d0406a815306ce03dc1cf83a9075a196c51583090679043e04f810f035228c44f680410e8210241fd83a9165a18fc3138d968353043c009804b020203dc3a080690f1627ac0d4840900320ad411641a98bee2e120a9ca390f1628d2087c09f020203dc06a8741075a0ea455a861d209628e45b085df145d027e04f84c515ca027e0808b0d0e82027c0878b3f01ee040418680d502a6297c37e826b060a25c420383fb003214640d48bdb248a4c944be86e1080e0eb41d580171ffe0ce4086849d178a24da0d4c0410e820b3c3c8846d13ed043e26584bf0e82027c087901b13561e444d8410f855e03dc080830d0e82035404f815314be1bf4135830512e2101c1fd80170a3202b408789f7121e285c04b81a90e6206b44be8bdb1c96075c50941a98cfa39c2087c6d70f2227f448a84ff0c92025c41388830966291c505409f820203dc06a8741080e0fec2008017021e06a415781f9143a027c26584bf123612cc28c8a03015a025c2a084ff1c82156473741f980261874025801316a906a60878101061a03dc0a784b10082004c20081a920ce49a40f8c06503e906a606a901b136d043e08080f700260f7408781a90c3a012a0d4c4b1014e1bf408080d50082102420384e3136e1b8c220410f87ba040407b84b101aa0104087845d0762138c30e8b750de1043e1ee810101ee12c406a8041021e130c27189f90c3a2dd44af85d713f5043e08080f701aa043c15783dd0962010400c83a90dc6138c30e81f112be2e6473a410f87ba0404009837c820301a40d481f913a60424483810f033a04020fcc1a900d205de25d89cf02ee01020d4c06913b61d0407b80d513be043c4d186d7166a0bd43c689d3035207e45a48b7504f107ee0a585c483f312b42bc89d109f6131c25c8907139e025c8298a471106209a0d4c0690e82276c3c689d3021e268c17a86d7053e03544ef85250a7214f44e88941017207e44dc87190352241c0fd8b49045622bc10b422b80d2276c17a88891042414c10bc4b9139d07ee03489db053e0bd40fc89b901721bd43a08217111e4c5c0fd85df16dd085e05c804107c212520fcc0b900d2276c37a8741166a03544ef83ad07561c9c7ff920b222219542998b4b06b607f4166888d0ba622bc4ea86ed139d06a603480d513be1d044ed878d13a614e44e8853d128202e4292810f13460bd437a8b35053e12f44e788af1112223c421931716ea16f45a5410fa03601a43a08b3501aa277c08786ef16ea2d945a5410f8dfe0a9c85c8b3513b62dd45a58b65074e32640f585e1169903de087901b00d2043c07b810902fa0402084c4b113aa010426189cf0762132c4e64101934612c44ea8041120e04044e783b1139a12cc4e8859b1649040625889d50dc612fc38889cd0bde256a07bc10f080e0fec00b81a9097606c40d9822b0a42)) (q (ReplayFast.packedGroup 6 0x16fc24a40e3813e1efc3ba80a7080e067417f80e311a2236c47787d70626034405982cb01220bac92e86a90c8a0e0c34b832f2765064e04f87751432243c50286cb05fe1c2446988db10421f5c39a819312620ce415989aa856f0e9c1d48045013e1efc3dd8309033e1c543ba83ad2096029c07b82b7142a286448786cb05fe1c2446888ef06ba265c100836304d21914346925d06be174c4a38a1320123f6c26842b78752011404f87bb033e1c543ba83ad20960eac15b8a2b1226067417f80e311a2236c47787d706261cd405982cb14122c6c3b042b7808a027c3dd8309033e1c543ba80a701ee110415b82c906ba253c4ce8389201219142288a0c856f011404f87bb122e0674184819f0e2a1d5c07b88f50fee034404882b708de1b2436b82c513650ade47a87f701a2024407b840907f6073c15b89b326c2288c4c286410c524b6215bc8f50fee23cc41082b705e627fc39a84a7141911be1d4809f11e622741848775075a412c20484011ad2199c236c6970c361cca220c30908da0674220446d813e1dd41d683a708da23d446a91d30ba6240c48881eb0dde16ca236c715013e1dd416488fd06ba24041c490090c8a2434228c5290eb90d76325835c88831c5404f877507560ea417f80e311a2236c47787d706261cd405982cb0ec2497429286450c96128c4ca82ed84024f3a0cfc09f0eea084c1d583a9033e1eec3df87ad147228745b882ed0882011448d82ff01c6236c3eb88a706261cd40598a11094e128c501852509fe158a220c5df13e50bb61098b71033a0bb448d419f813e0eb41d4904b0426067c22087a70f561294022845116de276c2ef89cc88a3068450a8a190bbe2792220c21313be2dc40d0819b143a246c3dc8a3905db177c02289f2833f067c1d683a9209603dc17689df08821144237846d153511be04f80a7075a0eac2bb87c50dfa0c443858aad1ad111b60378ebe88a3277c13f89888883084c5b88409002610044d0866704ea11444f9804916be0f9422044519342027c3ba804512360be42288b1d1472212425987f70e6a2842176c09f0eea1e9c3d5828f05da011423689db120e274c36582ff0e12236c3eb873524ca27441ad894088db027c3ba84511432267448b8275069e0be41c088490fee1cd49328a0d06b6253a228c09f0eea0bec365870911ba408c58e852b12010bb6147809f0f561e9c1d683a9209603dc0098049013e1dd417684511456275c4cd8a1505f62c7481680e288a311442ef89da88a3177c50c899d089e09d4220c0f11d7d0bb604f8775139a26444f68275069e0bec3658381270221220cfc09f014e03dc009840100ca018c220819f05da114437f86a300911146200801300c6019410983a916e227cc950804904461a8c8048a1120720f2c68342ed84260bb44ef8b7113e6068450e87b90bbe28e2176c4010026018c03280a70dfe1eac35184a4833f03dc2208401002601941008063013e011422887a70f5619641ad84d10d2e186c0cf93b3044e0bb423684a508de2744506884d137d1296252819b033a274a252c9070342243a237c735120e2414426891688db027c3ba87f30ff620dc46e937f13b62ca44e3419f88120fec1d683ab033e3ffa228c045013e1dd44ef891b03360be422887b9095a28e450883958d960e52228c9df0802004c032804512360be40cd821316e21be41008cdd013e029c20383fb075a0eac1d487c5143a1bf418884bf0e1612cc64982eb0a32280c3638a1101661b5427f84550e260c4c6888edb0fe616ec3ed44418802004c0328063013e1dd4053821306121eec3df87ad201228745b88a3914221b2c2ef89f3008a246c17f819d072b02dc8144389840242ea1c2cde907be37b21adc06907560ea406484a30ad64eda07bc35b01ee0df62048019252901a6034809f13b90d9604f80d514750d6e07b840907f60eb41d383a920960df41ad8221071210241fd83a70bb217441b28a2286b703dc11080f706c20d6c1be840907f618e41d483ad2096084c1c28394873f027c3ba891113f227544d686d503360be41cf437d86b60ea41d680f7209610241fd8a2906fa28c41b08639144217541cac06103e90d8620483fb075a0e9c370836086fb0ea41d680f7209628a420483fb074e174c510822106c90d6e1d483ad01ee412c20483fb074e08841be8a2906b628c42e9836514410d6e07b837d04420d6c1ca439f812e12da1cac40907f618e451989231306014449b437d80c203dc110840907f60e9c1be85d90ba20e541ad863906922eca1cac04108120fec1d38a2326be16c21bec0f707520eb4825822108120fec1d3837d07130d943a7437d81ee0ea41d6904b0442084c1c2837d145a10241fd835b0c722d4431183a71eb213142288a14870b176c2f885e714560d6c5a8437d93d217642e889ed06b6279a1b0c63f0b590d261a48987176a260a1a4cbab0c4e1894512420d80262d5402541ef875a0e9c36486d30d9616d451140f781ee027c20383fb002607bc106869300c2012c02384c709824ff44b1895f09fe0d82106c0f7013e004c02580470996131c1ca87ca83df10241fd8019041a0d240f781ed0c7e15121b0c3a706c10d2610680f7013e1a4c1a48545198d0d861b08f5500de37f21b0c01300960f740fa434986c2083607b809f075a0e9c00983a90532) (ReplayFast.packedGroup 6 0xeb41a481eb0dde05d20c9c04508120fec31f81a7032a0c0c1a580450166027c18887cb01ee0e9c009840125b2018c0b781a5032506565bb820101ee06520d3cb77040203dc1848195008a2a820cac3a725b205bc6b38d85074e004c200806302de41ec0c9cf25268e3d620c4c9d5050a0e7a0c2ca31141624544d882c513f9035606a8a3102a3035451485d3144103563a785d10bb2288a059c045146602cc1408986816703540228b77040210241d68401075202cc2e5865c81670ea41d68b770cb628b41b880f7060a0114200840901aa4aec5198201016601a4598830905d6089c0c28a7714fd02ce18283ad07561d8c363870b0165038e0b78f5881ab2ddc1d683a91f2a28b40228a3301aa0d8405940d596ee0eb41d48f95145a011451985d1144902ce2ec8a36812f01ac75f40458166038c02280b301c6064c50780d5012e28dc1d683a9209628b405b82ff02a201a44ee8775033606244cf8659032a14941654195881200648c082308313066c17f86f903fa09d458e8fe510921a8446a819482a3033c06a80e3016603dc00b87ad0c3a062425c8319036206ac0d3856d12762f3c0558951133e403c0a889c88313035430e817d06ce1eb418480b301c6064c5078097146e02dc06786ff075a0ea48258a2d014e004c2688207054214940c2923703120bac14789c903ee267c1aa81fe85431eb417f80b70df20e9c1d58a7f282e403c3558659139212244cf82a106aa02440fe8fa91629025e26284bf09961e9c50d8a01123201a480d886f033a26d4355809714fe149493340d58166064c50780e3014e0eb41d58a3b01aa1dd416b89dd06a60b9c51b86fd098a12fc265870b1436280448c86c70a5202dc38988af0d721d82173c9dd147603543ba870505f61f1425c84c7140224649c180b7033640aa16bc0b3147603540c98a0f01c61efc3dd8a1b146e0b5c022c04512310b5e29480d50eea067417f82cb8e6a02dc3f987fb110e2374248869f0329064e07180b3096a12cc25684a7123228dc50d8a01033a064c4da82cb17461d049c187c511b61f5c0688095067224ea165c0b301c612d448c84b3146e0bfc2538a01095a286c16587750f5a4e0c1ad88db26d62542165c0b301c612cc25684b51232129c5008a1b033a064c4da83a900d2029430e8339036d064e51b86cf05fe025c84c40e3816627bc1d683a9209628b405380f70596286c22781930796283c38180e283270ea46b98192859702cc4f783ad0752412c5168013009213242ef8a36858b025c55b424587560ea406484a2833f28e42948a18832b0bfc38440dd8dae1b2c4d940b3813e0eb40538409080e0eac200819f0eae03740ca8045048a0b140be85770f8a06f40df8311097e1c2c25986c70a821ca41b5810305ce02cc38a809f0eea0b2c4868a0513a227d417c835317520e0413f897885970b2c16b937111ea1fdc44588af12160be439a42e780261004359817b0402019216bc09f0eea274c4e784ff060222942b142c58752065402280dd033e027c1d6904b01ee0b143dc84ad09720b5c18982e713a10c4e38a809f0eea0d4c0cd891705f61b2c38488d111a623bc44e925d0c8a11b2173c09f0eea084c5b789db120e273c3658ab70122025c4d1936116c90b5e04f877505ae0b9c4ed89071602273a173c35306260b9c92789168627027c3ba89ff12160bec1ca42e788aa0d4c04f877505f202dc39a87f30ff623bc44388dd24ba124c9c185bf14550b5e04f8775121a28344e882f90a550b160ca804501ba067c3ab809f01ee101c1fd84010f8a129425f84b30a32150416282cb140a27d408584ff0db10b2e252809f0eea14a44e9890f06a60be439a87d710960e0413f897a858b3b8c15bc07b1d85091606e819f0eae027c07b86fd0f8a15dc22d419581ba067c3ab809f075a0ea4825821301ee004c0ca82d705ce1bf411387c5009209140f5845b035e0d2a0cac0a7075a0ea4825819f01ba084c07b801308020adc0ca82c50c8a192c34b899104022cbc3518fb300c609a4164c36927650b160098049033e037407b80a7075a0ea482582b7139a0d4c04f877524ba1d5c204801308020b1416480650cce37d40378f3c859323e4811809f0eea029c3518943031a0b1a162c27f12ed0ade1d380130092064c1f083e301c63c7c07889d71d9a063413a894b0d46266a0c9c01307520124200819307ca03c47958ed900e24c3c7034193874e0ea47a98f1d00fa03c476540e3802601241d383e107c616fc78f8f5b01e238b476680711bf50376071809f16ee03dc009804906c60c246b482010f7e1eec1d683a92096029c204840707f60e5c86f832308b60cbc175851f0326037424e4245848a2d444f485eb1455064e49c89350bbe24aa071c3a9008a027c3df87bb0612067c1d6904b014e03dc0098401056e01940318cdd040235a480481cf09a2064c1628a2b01c6244a162c309013e1eec3df80450026100415b80a700ca018c8048d69039e13440c9819f0eea0b2448b8a0d0a5202dc16588ef110e0b1497e42cb833a1fcc452831301a2158c179809109f60cc44d942c981ee0c2404f87bb0f7e01140098401056e3374053806500c640246b481cf09a2064c0cf82010eea038c4868529059223448e985d3120607ac48842c98e2a027c3ba88ef110e1d8497e82cb058b))) (q (q (ReplayFast.packedGroup 6 0x54407b804503fa26ac0ea86c90dce1b7c509819903de258a0ccc28b12f6265c1a7819883df17b450c41d58166274c17780a704d601145b38a1d06a60de44248823040e07bc3a0836d222612c44b18a1303aa2c7a103c63712f63e3450941fd82a2029c07b80b3008a1bac5b382070d2607f2103c151014e01143758b67016603dc0f781fd848a1d020f7c3ad074e0ea434887b10b5a171c50c8a130ba628520ccc2ef04d60eb41d383791092208c7c682b31426073c9ee415181ee09ac0598045075a0eac18280dd0e8231d439f4103875a0ea48d4875f131619143238f95135d037605980450206037459989d313b61e5c4ec4103863614544e940f781ee040c022410984fe0a144c1410388122faa07bc04502121d1c08180b301ee12940df8d0b008a2d9c08483ad0756054449e873f080e1004381909d1a2e14a44974151821202cc07b84a5037e342c02281511a26047444285c482a30eb41d5873e8207040c084c0b301ee12940df8d0b008a101c1d683ab002e1d04082815113a624c40cc810916ce1b1c28a8721222604344b185c5050641d20ccc0450dd21b7c37581ee82a31d0405980f7037e12940228017040e054405581990dbe1bac0fe836c83331e2405981051a1601145b3820d127a280c36d8198841b10241fd83ad075610041538b670d8e2a7c24e893c82a3081c3a080f7008a0e9c1d580170dd212240a8901b0151081e3a080b301ee06fc2528045074e0eac00b8207041a122405482a716ce091680d836c841b241c49480170156273c28080951c81081e0598929008a005c37486eb237a28f44e781998a02390207bc0b3008a005c07b86e90e8e1b7c375874106da02bc0f781fd1252273c4d181990a0202640788e4083fb005c0578b450f361e844ff893913662674280809904ea394a0f7c0b306da01144e9893113ee28644d5819705f61e6417b8a1710421e84423899704ea20a207bc0f702061d0402081090986132c4fb89e50762145a084c0b313a601141b68a1916ce1e640538a16820701141d683a707561d2c178873f0e021bf450a8a190ba616b450940f7808a0eb41d5810301ee02cc022874102120db44ed8b670f2e029c4ec410981660422081c0450342040c3a080410f12054426184cb033e2d9c379419f81e2342a0a8c0b3008a2d142c6836c820b1bf437f836c820701141d683ab01ef1d2c1788a710e7d037636f8b6681b30eb41d5815111ca1c0405f86e7200d02fe1d683a9017e171a05ec213041902ce5c3804480d34bc4652806f1a8d011620383fb002603dc02280b30096011c0348775017a131c26090f7099603c407284b501b225844b1896b12be13fc103896312b60684760827f12a9036602280130096011c26584c1098e01a405980d90f8a2dd406e89ff0bc227ea06ec0b3008a004c023804b098e132c03480d90f8a2dd407884c1080e0fec87b80bd01ee040c0fe84ff01ba17844eb410381b20114009804701e2012c26584c100d2101c1fd90f7098e02f407b8a1913b613fc06ec28303dd03660228013008e012c25a80e50996131c05e80690eea02cc3d6803901ba04140cf84070802150417e870911a2234c41b889d01b209144d48301136d036620384010a82281450e80d9128e2b9c07a92610afe27040818930848b23645548245137e0cbc4974245910e4e1c1808953139624f40818ae6820b011400980470096131c2038401096a01a405987ad0a82039401c80f1099613041fd90f7017a1dd407b89f713ea27fc50189a70a52474c46888ef26ca26f41978359020a24b2103c7ad007225bc4ab830111a2474a0ffcb5712cd07f605980450026011c02584c7099601a43e28b750bc228520f7c1a11d81069e51185e1143d067e0228013008e012c2638407080212d42a080f10996130403483fb21ee02f407b8a19141a13fc0cf8358817b011400980470096131c0228013008e03c450d80bd13ba0684022896d050601a40098047009603dc20383fb074e3aec26090f701da280476084671c7102f6022896d00d21dd4009804701661eec51b81a7017a00e44da91d311a620849bc81d1130d069e0f7806901661eb450d8a3b034e004c07b84070802018c2a38951031e30920f7c39700d301140098047016603dc0348365061603c483341a78a4a14b42948951048a283a0cacf2b0b7e3cf20c9c27b1e4906160378dd682eb00848f640b381660114472804508120fec31f8ba682a30cf44b38a290be628aa05fc4090026100400b83a915da2ba432e40b3808a083204fd04b02a101165bb81a706c606140e781750326186c059809f0eea080402280f708120eb41d3840107520d241b0819503de26c45189379104216b47ed884111a61aa435889fd27e24f3c9c180bf122907be204840107521a0433f866b10823cf20cac349039e0eb41d4865b0c36027c3ba83ad074e3f6c0f78627032a25fa0f7c9b1146227f417a9379204e4bea0d3c185039e05d40c980b3013e1dd45bb8045075a0ea41a483610f86196c0d3862713b226c451893c51031069e4bf8983032b17644c24189869a44c45944185830a2ddc10080f7238506165bb820101ee46dc059809f008a1f2c0c9861b03de05d43ba83a70026062418780490b6212b425c818483132ddc10080f7044d06160c28623031105d60c980450812) (ReplayFast.packedGroup 6 0x116c10890a91d8d0846760826f1c7208441228ea884df0f7c0179185221a21447618fa3240e487c7be85c4848b068c10342119d820f7c017841727ee458c1968851000a042c7d19207243e171409f92ac841f0944216420d802600bc0e38a770aca1844338801b226e023498e420987be009c86c93950b16217c42982cc840f004c01781c71fea0af473c41ff80c23a9a0fec061209d07be03d8eba83ab105433f8f9e83a7136c53a41a78426000a0d0c3df1fed066e7cd86088333119c285419780263fd40e382bd04be4bbc41e8a7a8323136c2a7850c8307009455f417780262b1a0b6cdcf0aaa37520a8d1ab0ece2102087c13f02da45642e24109840a404a082cf23020705bc6f840f781ee040c03d806d1d9a05bc6e5410381ee3afc5308eba81ef01ac03c80771bda3b5478f40dd80260824107801a81b31b8423f83c481ab007408c805281a715ec05e40bf8066084205ec423272502de56587ca816700d422183eb07a9027e0378dea81330e5c3e5409580c23c72022c7030999010609a83068033136c8f7913e802f48747eb810e8027036404f80a7017e1d0404c80b3008a005c00984c5097227fc3c18a031f321e8418c8b67128a264c37388ff0ada40cc32a80bc80270264009906b002e036404f80bf0e8202640598045003227fc3c18a031f321e8418c80d3128a264c06e84d280330ccc04c401788ba036405f80410e82026404a80b70992035400b84e30f0627b41d88a22802f02540228099016e132406c809f014e006400980171f321e845b386c90dd603dc4f6894313220e3c4d282fb06a209d40d7818314e503de04c809f063201143d08f9908ba02fc02080b701aa036405983b10742266406ec0f111fd035602286e701a9034e05f8099008a0eac1d4871f208502de597809581b2026426284ad098e025417c82fb122d025606c809f017e1d0404c8045012a02dc37380d314462444503829f03361e0c0c88a270fe63e643d0894913322dd45788a1e816f036404f80bf0e8201141d683a7016e1e0c6f18a2281a71b9c37589ac816f027c053804516ce0354513409581b2027c05380bf0e8201141d680130752011c82580d3012a1e0c2e98a2f03a626ba04ac0451366245c04a80b681a702fc020859b01b203742e98a0d01a6245a06ec0d91412244c069c19b1649025604a833f127102de06c809f014e01144d98a0d122e1bac0cd80b716ce034c51c87d706a6212c4c2827f06f1036604f80b3017e02640bb8045075a0e9c06c86e71bc503664ed8b6513aa17b45b740d5813e01141d68e5a813f02cc06a89d9008a037406a8a31013e02fc3a08783146a2d9c0848304813f0eb41d486b10dce027c06c40d581ba02fc3a080b3008a0eb41d48689166e0c145b380d90dce412c06a40dd97da026205fc04501321edc3d980bf01ba1bac2dc83ad074e0cf406a81eb0b65037607b80bf013201143d187b701ba176451a40dd808a02643db80dd0212040c08280dd06a603dc17d8099008a1edc3ba8151138a065c3688380832f065c19b893682a303dc2ec80be820b03dc05f8099008a1edc082410381ba0d4c07b80bf0b72026402287b30f6e1dd438d8199136205440814199875a0e9c440884901aa208c37385b3039e4de20a8c8f920462204082c5d9136103de05f80dd013201143d187b30f6e1dd45188a39050a191c1a980f7136604144e3871b26d22202082c0dd013201143d980f70f4628e405f87b71462191c1428401081216e432e8721055226cc17783530eea10241fd83ad074e0eac4c2837b1092211441188ef1f1a1d7c511869d0dce0acc36381cf1aae4d7c2da40f7813201143d187b3147202fc3db8a310c8e0374142877501ee0cd44e340f786a61c6c3af88f920460cfc5958938817f026402287a30f661edc07b80bf145503de04c80450f461edc07b80bf145103de02283ad074e17942f98b510dce1d2c2d640dd808a02643db80b313b21ecc4ed85f30bb22dba04cc1510166026402283ad075604145ec819901ee02cc4ec80dd172a36120ccc0990ea6011207bc1510166041404c8045075a0eac07b8377060a1d1207bc0f702a202cc0828099008a0eb41d58745013204e468540f7816603dc0cc8d0b033e06fa0ccc0450132101c1fd851b0dd202cc0a8801316ce03741b691131725054604c80450e9a1d0207bc197034224c205ec9ff13f6174c4fc409981ee01141d683a902a2026410980bd0dce1b7c0d387410d2206620d3c213016601141b687a1052102f604c8151014e03dc0228b67034e02cc3a080bd06d9069e0228213075a0e9c1d486910d261ec42d681998b8e0a640d3409982a2029c07b80b3008a0eb41d383a901322d9c1be895b0e5a1d0434886930b5a171c0ff8964813302cc02283ad07521b9c36f809912b6412c5b289d68133011437586df0d9206640a880f7034202644d989570f360bec384828b11ba2c9c4c540998332068402286df0dd21b2407b826b03aa0264204801902a24a5407b409985de257c48f8591013212da0eac045066e011436f86e70332054407b81d512b2270c4e3828b0f3625cc137898c83ab0bbc1a68199034203dc13583791092208c02286df0dce1aa40a880a7075a0eac39f87410f362f8c7c68984833302cc02284090032274c0cc819717d224c20ccc0b313a6)) (q (ReplayFast.packedGroup 6 0x368a096c19b194601a418c83ed02590c6606f807b033601bc18c8def024a0f8c21783c91be2153c26d842701e20fb4896918f0782453c101803108ba11d48db84a314ea1354343857700e50c6686d819b81be2a240cd80e715120f7c208842f00de01ec6eb919110aa21d409a8d9b1bde4a3413cc073048f156c34384528337037c1ef841100de01ec6d18dd72322215443a819b1bde0eac1d3419b991a37c44718cbb00e5037e06f8ca300d2182c21380f107da095c60383c10b3e0a3c8b740df951219141e2841d194601a4305819b048e037c6f68ddd1c2236ec1f0859b046a04740ba40df848e01b477d8f3701be3a2a123c13501ce021c18f927d2276080c11340df87c24fdc428885d0a4617041e7848b1f461fa42cd8439074a191408e84dd02ea20bc123813f229a0c6406f839125dd091e96480fd0e3a091a0cdc19b1bda37747088da907c2445a0cdc41d074a186c21c839500da3bec79b859b07c24fdc42887e91f46217429185bb03363a2c54c866d2629066e092846709ba29f40408279255a20e438c819a878b323409c8ca300d203c42b98803176e06fc838838702f60b94113913a876704641ca8db087631e0c57043ad88260f7c14643aba21a42fc6f843a99516434c03e8018874f01ec6db8def20a2068620883df191606841cb855b00e5025e036809687434bbc851439f80da3ce48e28e8a872b01b4728438f88ce36a21c5c421272d075630590a9002207520fdc14503f50e2691d8e8a832f065c6ee430d82560c321c1d01b09a502be9398a7909ee13cc24180ae87030afc54a40af8d5e0b0c27c8087025e02ba1bec08700350dee53187f8841313d4104437994ee45ba1bbc60f20790db61108d7c81530afc09a80a886cf120407680b086cb039c8d6436388524ec21b0c48708ed0d7e98e9136810b0afc0e3861521be15947f79321063a4bbc13d90ff010a09bc06580cc86bb165c23283b286b71a3c1acc22127ad042608487bd161d0d5e15f8135015202c400a845d281e35420e2cff5276607148e44355a54e217a16bc60f05ad037606e8ae8848309043ad8652863318449d28135045a005400881cb24fa0c621a9c61126290d3e90283be84af109c12b4349a0f247348b7433d8726453219cc0611bc9066e1ab819a866715dc91a433181d612e488e432780c2387a192c68f04a243cc7a882970b0e0e2c1ce8fcd0cbe111c393876e863703c48c743199f4a4002189c0611bc10c3e0308dde861749f487f430988ba2baa180c26b055a228a17fc13501d50bf685f8ac885f70584a1b42f78aaa3c8a17ac0611b410bbe30a825121210b9e1fe83f90ed205942a542cb888e0b2a16bc4f104110b2e27886130411004e0e3856523ee004c87442c589da04cc18642bd89ce112410442b3a47a1462154d39d0462098c12f82a7a3ea301a150cdd900c23bda14fce0100c23c9214ac447257a42720ffc02f010e006c0e5861103a204bc075d3f505d603aca1e41d584ca08b2021c3e52311006600c804300c201bc6e441a387da1d9c654923f09e213bc8eb409b87da07fa021c01900f63af200cc09b0032010c0ea806f192e068c12ac25121e64e7400881cb063a3a020eac0610031034e11d81d48087006403083e300de374c33a85bf0136325c0d190db07da373402180d30442071c9d4873681a701bc6e88dd3074a412430b85950476034c89c823f262a1712021c3ed21b6068c21391d915d60a541e1826d08ea45c4590933b024a48142ad8c2d183e2abc31b8579027a010c12a8299864e2e9214ac4270d264f7c1e1428f864a08c200cc01924a107fe24080ed20f2013c8a781eb0159042e1f680ed229e421a00cc0190896026c0d1807b19fe00bc1f692188033494404d83a503fe116c03d8ec70c0600bc20b81a321b60fb482a8ec1243238e41fc8449024a0f04761810b08ba0062009c0130a09031e00980c68507004c3d7427b802620f2065c0130195080e009820284df004c316426180263ee212ac0130a6d08460098e7e841b004c84242098026103200dc013003507fe04d845b00f63b1476383e30b7e00bc0d190db07da463c5759219009612f42248fd30216307a0fec11d0b89074618e8261045d026e04d81d11a6207f20e8c61b01ed054652c93028137026c0a881ff1da505460a881fd0135054604d842f03460f7c0378061192e074434781511b860884929829504b209548fa913a82a301bc20b93f710aa21d40a88687041e2c820a8c68f0c164d746e6845319de156c6e78b21088e05420e8c09b00de018464b81a31ba608346e684290ea60744824822104123f447d393fd09d213ac98e8d0483a31d4c21486750b7e01bc01083df082e166c9fb9163065a231c42b80050a9a084c3f8915502da139c5888ac10a32044409d81d108ba0284136420d87be01bc0308dd30042105c10690490442455410481811fa24c64076826c841b19d42df83df0b360cb4463855b0426455459041ef8aba3bc206ac0ed057e194204dc0f724a200bc85481ef04221d4c214802107be01ec92884171d8e16fc33a820d1d52166c9fb9163065a231c42c885110ae216c002854d04261f4c42e87f10fce485c2fc91b50e0a122c9138e3901aa2b240e880a1013611747d8420d88b649440f7821103460832122d06d05990846928802f00f6) (q (ReplayFast.packedGroup 6 0x22c2aa82890cf21d640d542d187ca0e9c021428d87ca010c8368b6a83571dd4135830501160e4c94c9373035606cc6318c7d1792303c02880f10c222b8452b81a5066e0cfc589823117ca301c46784b918990a267018de5064e008434383e5008641b4677428589ba06b20d9c1ab206e4f5a0d5c1b30355078e88583de8367109c9e641ab811e022c146806903d20b4c0f1941707220e1c87f82d1036606c40d58285061a345431d83b302fe3e24144919a861b022c047828d03d20b4c0f1941705a206c4142806907220e1c87f807b1aee0c343088ac320a23e2414488f085a3022c0f48401081a206c168823507a90b462aa855b2209078e146808b03c61dc43b582df05a21aec64c85c9044e2ce2169c08f051a022c31d86e10b6641042c2858305a60b445cf428d81160e4c31d8c990ed6078c370844e811f023c045835927663fd41b48f35066a42ba127cc05049e0a343cd878918f90a361278c05181e1e0460541e9851a07a223bcbfb18661e0c61b43d19eea15447bd43b18ce63d6a1bbcadd07622a92142c47715b907ae0368e1683d319cc3448f3c832b0b2479a40f98ee21dac16886ab2081023e047835900d1023e31d85a1011e4d7409c837723a9023e045808f01f20a247fa40f9811e0e441c38458811f0d6431d85a70116023c38881eb04360d0c90581e323921242047c28506b2022c427863b0b4e16a42c5849305c20b44164904101f212440f191810ed614fc9c783430d7a103c09581e9011e006c0138149151209c48288d8900460edc428885510ba21d41e88195048e50aa07cc13501f1124e24980ef08b1124e31d85a720824d440089020892309c403942858c761684402808b08a23e3c14241ef811a3e940f7435d880640d20ccc4190331091e2098246848301b48694207887609020b1c211040d043e0b1810e807b00f48b242ed88320d72021c41100850a8e10882a2851f186414740d987da0362144c28905d9122e86b8a80890f022c330428380660a0a241c42114b511de3828aaa82f7031c0bd40c589aa22a406280dc88db03c4236446f95c609ec0de446d8ada37dc0de446580323b6222cd0ff204107be24d80cc811707bc0454407a3ea1c3c95b42e581e2135201cc2e505a6086c99080392275060622c80ca81170604203808b232e0522227c86f089d032e06584a288ab01cc58c8aee88a300d41f5900282cf059c22884551c623b8a190c443006a09dc1f5803f27410c563a1832106850ae601a827707d61022077c22305720e4407783148803317c2008c6087a70f4c204416782ce352477444558ab2154477044518ac215742aa8eea889f491414d44419eaa15447ab440d881a15442ad8f38881b3d042aa8f368813430490d82ea880f442c0f79305012d10063bb8c6287f7442c04b42f795a20bdc632879918050bde3c987910f163002142c3eb26790a0624180b084ef1c0c674427585ee01ca138c275050209fc1388bd484eb09dc5b68275170509de142827716d1025e928809687ef0dcc1b7866284f31d9c2b787c8849f30147f08c5f0f062ffa0f1cc11049e3f7c0f1878b182507be9c6818082cf059c0f7420f8b360f12090c121078906462098190830342ac0c041d5806a0fac1fd418183020fdc0ea92150886025c1078278812f025c8698a8a878b10641e2418183aa0604037807900f629a46e243fb807e3ed20c0c3f7242a0fec03781d500f210446e18dcd1b9e009402183e50862215443a807b048e2a2c107818087f701bc0ea817107ee00d4213883083c3007c66a81e108ba438a1fbc1d50116037c703806b1db10f7e07883ed032e44b48c780330062089c2518a9c87ab01b46ee43cb80da36a21e2d121112e06621dace11170236a21d4c46710710d6e012859b08220f949e588e2866304941984325847e0c5c0ed428d8d1622e213cc68f1ea2403c73941d5a216022c192814883870fa48ae9119007e3eca0a4c14921863caa0a4c07b013d036e0378e08811742ac04583c90292036c87985870d1e09447a888bb1f99065e1f6847515d5052604583c901bf01e400c40db812e0ea205cc2bf026a036c95c408b81be465c06f860b011610a45348069194644dc3a981390b42169c8769072811709e40ea80df0c160d6c0348a891946022c70883e1017236a48c288511f464ecc98494208173073c0cb408b83aa037c1ad8a89194601a413c806d1e6e0a34039808b010a0e52045c27900da0f846a28029001a008406f81cf074a0494233918510a2215c42d885d0fe20f3c291848b0b7617041988f3901163a2c69d808107ee02e40a487d501420bcc0e1408b8116037a198c55109b60cc2146c27901be0d6c0ea8a8900da0f8479b8021083a2b641cb8395051a0b9e745812b04c303c4946408b84c24e9c173800f01160eaa13cc0df232e075403d806f082e0f8c13c8a69151200846468753027232ec6f883b500e60e9e83688e284f3075403d806f01be0f8c20b835b1bde2a2413c82bf15b204d407391a5016201cc6db845d0ab6296a13cc07b00de37bc20b842f20a20e9c8c2910d10aa37c443a88bd04f10eae9f890208663119c011822a83ab22dc06fc1d501bd04066948d6f0202089a06fc3c9064a037a18cc1350661066e013831a82eb166c096c41d02e9037e0cd842701be01bc03d812d2292) (ReplayFast.packedGroup 6 0x424865844d0e76079c95b870f15dd079e8db93d5213504262c086c301e213e419190bd27aa01349158033063e101c1ae826881b308dc885907907da08dc07883db01b2168c0848289099e076c141823901e2135c26780f1171e17d411181e7248a032c1cb86c508de09c206cd07907da08dc07883db0512133c26b80d90b5e1b042c280ca851315dc57742418b2a4baa11bc2372372090211bc24107da082c144820b05660fb40d8884f046e0f0c149c3f9051908de86d848121a21a042c5829309b6107c11c8981046d0ace12083ed07820fe4105828c85273b847328f750472047c7fe428d88b64c3a144c45b1c59078e0368e1083b700540c041b18362078c0ed806f0209076e0d881e303b60f6c19a41e380f606c20edc0791d8506c60ed8f3906d20f6c0d840a981ce02a20edcf391eae05bc1b441b78e8606620d9c427276a47ac74941af916e078a0ccc197240a095a07cc77501f106360cc818d016a06bc0d8cee300ee3ce20d7c079016a06640c682b6835710a43a9935d1aee0aca0ccc18d033206ac03580611c2506ae03c8199816a0634771806f00c2373a0c6cabd033206ac05a87750af206bc04581b10eb215640c68775011607a20d8c08b00ee3cf20d7c0b50eea15e40d585590332022c0d881b30eb206ba0d9c775064e318c1ba903326e60bdc58b8292836306ac0cc8673011606be03580611c2d06ae05a8199157a1dd42bc816701163b9c3ac81ab03b6318a0d5c08b0ce63b9a0ccc07b0331063663183270ee20dcc0c68b0883332af42aa80b50eea022c2bc81990eb219e407ccc63282e40cc07c82f6833302d404581ab00c206620d5c0b50116069603c8a40833301e476340b5957a06ac3e780b5035606647ab8f711d3a32847b8841901163dec6c08d7f0eea008408e8fc31e7219ec30881d104ba1dc40d78fa5034a3c4411a8053150a2f243f181350ef63f147dd8e66834b36046bf81a4835f04747e18f39035e3c4411a8a8506ae04d473341af823a36049d983172212058c733419980f606ac6ca861b198602d47e1861103a23d047918d4f081a3a3c12e802109ba04747d281a51dfe06bc285819908ba0bfc72a41af912a215402141a5805e097430881d12766071c7fa829d04f6324c9d58804828f0c4c77f40b5957a06cc05a8147035619ec3ac8775011606dc30881d10ee22f2411a8f0f2766069457081b1035e318a0dbc67b0eb21dd404585510c2207443b88c63179206bc1bb41b1865e0cdc607879518fd06be0d8827f181d02d655e8147051a3cdc20681b703661d640d58775011618448d981d11d161dc408e8c6315c206bc05a8a56836f06ac3ba808b1f8607a20a3c07b036e0d6c0a341a580a22f2205ac17d034a06c45898c0f06a202d41864147836619e42aa875903561dd404581470512321a0a3c1b30cf215543ac81ab0eea022c7e18f210512318c0788a5705be051c57042df824a04747268e871ade12e4416414782fa04ac0d281b11d0e2c4c6078351028e0c32144c77126e60bea0dbc1b30cf215543ac8775011606dc16f84290ae60a2463142df836e0d640d981ab0eea022c7e18efd01e20e5472290e714de04047e98ef905be1dc49f0439587ca4c620dbc1b30cf21d643ba808b036e10a409c853f072906de1ac81b30cf2186c661875903561dd40458061036e04d49c7839597920dde0288ae0836f0e8c33c8775005e0a740db903901e24c1472983dd008e393c68e883327c218049b988f0836f00bc14e8775207203c498283dd008e347498c821b1a9606dc79643598356015415081b30c36330c0d5808b05a7018469c802f053a1dd498290211fa63c7410d81b7a7c241ec9b9943683670b4c0458abd07a20b4c04581ab036606dc78a82351eb63dd426d83571cd635bc1ee8175023a46cc7504357824a44a47e38198836f2af4169808b03563d6c6c68d8b1eea00bc14e8357066239ac15f81351ade039c99080b120f612e40db435787ba474409342d380f606ce0d5808b03663f0c79e428d80c206aa0d9c1b30356022c6ca8357051a0b4a1abc1ab1b2a022c1ac80611e8a3c0c81c80f1260a0f7479988e3221a21cc72c885306ad0d6604582d380c23c9a0d5c2d306b206ac79c836980da384a1acc37706b20da433d87590eea022c11a81db17910dde1b482d30eea01b465a808f1bb90da655e81ab05a63c7c20e8ded06b2103479b84db23663a2c08e8dc10296227c8f488930ffe0e542859063026a039c849435985a606ac04581eb1e790b4e0d582d300f60cd60378df085a701ec169432798c6505c5ff42d385a606ac20b801f00de0b446f4430d85f24032169c1ab0eea186c661808f00de01ec6eb41ab836606aa144c7230ed640cc7df41b388521d4c09c8d7720e506ae144808b03563dec339877504d60c140478f111ee23d5c6c0839325324f5c0d99373043a093c2a691770632399c092820f06ee04ac65041ab85a61d643ba826b060a022c1c9929903664dcc127854d0ce606aa169c2d305121dd41358305011e022c7ba8d8d07a23c5426d839325324f5c0d99373043a093c2cd9177063239ac09283c485a70a240458f5b0eb20a24220808b076206aa0edd18126e6076a146c02505a10a263ba826b060a023c045806f051237fc1898e251c360084146428980de1dd41358305011e))))) (q (q (q (ReplayFast.packedGroup 6 0x3a472883e1056d06e60458f3d1bda06e41f9424195ae04740f141eb8002023c646808f23762bbc000808f237615bc3a583970f821f1c3b281eb048206620f5c2c3011e15bc1cb91bb01e248540a4806d151207ac16d42c3811e0a561cb856f01d109e6092811d07123942121c3970ade07ae0ad812b037506be2c9812c800306bc000807301323cda000c1af04f2023c90a91bb03d64b6411c806d1c22381c86d80011bf506be04791bb035e09e4047856d242a03c48dd826104863cec79e8f2b1bda107c1d28135217e0e5c7288e8b09ba12ac40392ab22b1090e1308279011e15b490a91bb026a42fc1cb83cb03d6090c894823925b1090e96c87e5114215243ee842122da1cac3e387570486381c6dd84dd228909e60478447242a46ec30a81af0ece0e5c13c865d1ec2161c5f442798c2a15b414a8447242a1d9c76b83970cba2bb481f82790b96057c38786c325dd0a061618280858f39547268e4f1c8a153c19642bf803e08d402941af95de01ca047c07d011e0f6c22a81898aee06ba047c18900e6023c03d83eb20722bba159ccd5023241420fbc41700de41446f78db707ca322a0c4c18900f9071630883eb01e2013c60391ca8373162c2cd81c51df506262bb808b072e1d2c3e587c70e164604644863a811f062458c808e831315dc047807d011603c40be83970e9606e43e3918103ee01ec7918f271e4219d42a78a4f18c22ffc5f782f9031107de03e808f0e9615dc1cb87cb0e1e022c3e3918101e206e463a807b03220aac1a3812b03ee3cbc7278f2d1c863a220fbc07d001a022c8c0861b198605f403781bd027e490c15986bd0d76057483d85c7094607dc13e85bf0cea302452a8bf118aa0be4163834d0df6340213ecf451cb244347a5417b8cea16fc1968c5d1bae35547fa408f80fa05ec0398f5d083a00846c78d911eba3db40458f8307c219dc2df81831e2e023c017829d2042084c10d88c720f6162c8be806282f703c4045817b037310a42bb8267072e04e427581b909c905ee2bb80f10c360aac15f817b072e1d2c3e587c70e1e09f476f8a89037a097483d427d9b2a0b947958f371d1609f472842e581e20b94078808b037a05840ae924304ba1aca172c14900da0b6e0de8e111b7636a409f8ef4857f15dc045839702561d2c3e39181068d0ade8c29167266d06c61c78e1082f71d2c3e0407d80fa05ec79d944100fa05ec06c819283230f8c1f28f1c82f706440bd807d060a03dc04b80df088a0fa41464191836201f4039817b0132442c15b83db00de05246f7854f0aee0fb433f8190821704d408542b7856e29bc982806f082a10c45448def20a20e8c26d854f024a119c1ab850b0c3e480a15bc06f05560e5c20a83050aee03c41308c75037a04ac09f82b302de00bc0ae81611c9a3a1c47383ab1fe50ace54481491bde0e148288d3b1b6d0aae0738135251905ee03e81b102f603dc86d8f3707da136c04b91b91e563afc2118d47060a0a3471683f91e7a0f048a2845d1122335a074c0e9026a06fa0bdc07d00e606c415583971a8e0c142bb83ed01e20f6c8c7912d04c206f46038033025641c40bd827b044e0dac98142ab9e3e05bc6f6809905133c7c79b82610746108c088813502563944745839f0c3e10f2111c3f90806099a062c70107b101f6062822300fa4d4a134c2bf005e071c2b2801b26424d2a11bd3f1064101f603d807c82af49cc1918307068901f60628223036201f47ae82371bf603dc21182390aea04e41cb8ff10376397409f815711ce3a5211bc055018a2a24111c22302de4944111807d25162c62111c22302de025a111c16f15de026403ec0c5044608dc9a9407580fa01d211bc16f25b2088e03d826902de088c062842303620bc40a480f700da01a470c8129046e2144923423780da384426d8239228a385c0fcc085040904a60b7806d1c22136c0a4843500d20bc411c82371bba16740fc83b51c2e039c0188033002205bc39d90ff21660e6c094907084d3088c062842303623d547ae8f530472136c21a8a8901ee09a4782801f04e21f74894935b1cba047474a839702ae4532138c4db228a42ac7ad42699ea60e9411c8d6105463d6c8a292090fba1cac89483971cba039c6b78135057e0aac0584223818a088a11bc06d1bba38442ce83b521623e241ee821323f204b40e0811d06fa36ea111c22302de0fea111d305151108162c983b483cf46e492840c580f603120eec2150b2a07720c8c3e31841042667790cd032102662ba8139072e02648cf92ec818b03140848f3083930fe49004109818a03661ed92d8819743248e540c58d02031204cc5750e9a0262062c237221608e41f681e707860ffc062823707b60364144847508fe3fa452e8bb9021207242c480cb040a0b92084c109171d0816078828915c61c447e98205044601241ff83f901e200c487f83f7216509060368cb483cf08dc07880c50b460fb41ed80d905122b8c6518378821317bc2ea8b2320962efa062c3ed0212185c11b80f107b603641448ae308ea031417281e70d8607348e68201009a09040198f170b9a1cec2034201953a4d5a0f3c3ed15c6079c02687bd06f5079e54e822705b6072c10093ef22dd031625484a300620312084c3ed0c2e036411b914b1e52436c1ed828907da161423a80cb05ca1b0c1de80f115c6) (ReplayFast.packedGroup 6 0x23c787409b802e442c00086691b2a022c05580a700da32dc04d40ab87aa01b470b8e07011f0f840c1401780021a5c85592c7002e0004053808f25b1005e7a68017242a000434d92d7117a08e40a4806d1c2237746dd83e1023a05d200bd10b002d027e053803507d6238438184a1007e0e342bb849908860f5c15a80f10e7e02dc3879358802f005c00080a725b23d34047c06900da08e40fc401795de4b647a6806d0252384a000c001011e005c04581b28003023c00b8001242a02d2049c85d03364e52047c09307b6023a049c017011e03c41f680932259023e00b8001016a323400080ab002e022c04780b52376027c0a48a8900de37bc2ad856d02f502ae00b8001016a46ec0478f1f083a00840dc8f2a813f01bc6fa4093980e022c049408f811e0f6c00b808f084e328c0348611036e18fa047c017000202d4646807b002e000405a91bb011e328c034809b81163fd40e3819505924d4422c408f802e000405a91bb02922a246ca80f1011601b46ee8e11046a023c6d48cfb07ba301c02780938c22472a047d1bb2476090415f87e110aa464200bc08f01b2005a047c01721b6024c00b800107b6027c047873105b5023e00b83db221600040478093013e052407883e3225a0794034918f00624fc404d905100660fb48a78c070d061dd416a831f08da2b0c2068c3518422ac481b833f08ee07cc2d59262813f024c2118017011e000479b873107b637b46a383ed01e2079404d918f225a453c728803300624fc409282d5063e11b47458f39216a4a248d7409380f6000404780170eea0f6c049801701e2463c018803307b600043428ca3013e1cc40f1409f978e01a413f82d51819024e53b80930d521d52049c1c7194629dc3aa86af0d5a2a1a047c01721b6005c8c3808f0126005c1ed8185002e0f6c000808f012608ec04f806f1bde00e621783e30071023e00b80010cfa436c000801701263bec0478f3707d200d411d81c321623cf47288603042d023e00b90db000219f400b809300023cdc3988efb0eea08ec04785951ca20fbc7d09128812701ec00b90db07b6024c0f140a587da03c4240813506ce41e405582af0b16069c9154093802e03c48ae80010d0a08e439880c7014a15342b68093025632840d640938ada005c078918f00660fb48a7912d00021dd41ed8093036a089c181907106460cac1a2810d25f20ff41e040a5802e03c48c78033225a00043ba83ed044e3f541888a9d0722029412740c780021dd400b83db0796023e1f680f1090204d405580b10586076c1c140398b2a032a00bc08f0326023c01c80c7002e01bc69c81e5000237a48dd82a3020a0b4c7934039811e00e406340cb8d061cc445982468073005c000806f1daa32940108683082a07941f292e710aa21d44758103242a37ac2178247007237ba063c08f018e005c00086830eea01bc6f491bb020a09d47f98ef70b62165462c85731e420b7c54b40c7811e3b5400b800100de375c11d80210d0610541f282d1035e18c4081873105fa37bc09b8da281534bbc852408f80f6005e00b8f3b000219f400b80011e763c7c0478e5101523cdc6a381e5019608ec77d8039838e15cc09c80f1100606fc063838700720b52065c0171e763c7c76a808f000239440548f370ae604e407880210836351c0f287750b26200c0df839101261cac69e845d05660eec276932702b64eb442c82d507f20ffc2a48fcb1e7a3f04576900f074102a633e812508ce1cc420d80a90c3e164c20d9301224102a609287312252085c3f183f51519023e00b80011e3e3cec76a80a90cfa023c09b8f36811f04d407387312216023c7958efb06ca3a2c1f0811d035d02a607381350502351c0f2823b1df6071c05480d5010a0224065408f8b3a18c41f783dd116a453c42a943f0155005e036801701c6385200bc06d0002108c11c808f027204dc00b857301e205bc8dd92391cba3a547ab8aa31005005e3428239026e37ec0d0872b1a7a117400b8db10b26335200bcd3d08ba04e42b980f109da4eb41ff80172612377200bd327196e32d400b86031c2e06fc191839125de1ed20d0cda9027215cc0f5408f80da08e40008685084610ac0d0910b011d068600081a1036205bc8dd84411eaa397474a8731050906c66fd8e111b5236ec6d881b10e62137456d9128834303c4000812b040605bc7aa8e5d034238f2101c2051bf5023e11c80010d0a03c409a8281011e080c0b791bb1eaa3a547a98f570e6204741388f1a84071dd46fd8e111b760084398811d1f0a420c56f85510c061d5470982cb1c2d023e91d9133105a0d946fd8e111c2611740478ddc83d703c404981be83431cc4049cbc706762914542809316e502662c983a8811f167428440739e3a3cb47448e4f072e322a000c08f23760bc403480730ade0794078800107da44b48c7914f040600c4859838d02ca43fc38788771539000604791bb03d60bc490a814901e24144039856f15120b94000806f011e46ec0398db7034202646f742f389ba02048ac91150a1e0274050837f05e620ec3fb926485e301ec00042e582b632e216dc06f1bdd0b561c8838705d50b0e2b682d520360d9a0f5c001011e0a5458c4001811e00040f58073191a0b0c2b78d4703ca06643b2873d072e1f1a161cf1f1e6e15bc0458f3d237637b490a8f2b072e)) (q (ReplayFast.packedGroup 6 0x3d4414880150022161c0e5831d11ae199c7d2815f019a14e40de4117812603c406dc3ed180e43ca069c00103ce037a049d0db022e024c052c0610002037a049c093014a01bc70f40a582ba00040ac809300de32f40bc815d0126029403780011c3a034c29d8dde814b045c06d80938126029430d8cc302da00040378ccb02f30fb48ec816082db0694049c117014a0574037816d0002186c66184270826024c308935f01962a4c0864093822e02940ae806f02da024c438416f82560c8c1a0416d884e05b48a48da682db0004658861b198602440b0c39307da095c0cc914306024d8418a415d822e037a0a3c19903e21d0c14c40a5814a051c0378e28828f029408b8079003200040378e0d0a76056419c823b007238ac09cc57702ad0296052811700f200640378001198a03c405bc3ed02720c02052c11700f20064000853b022e01e400c800100de02941d2866f0c06056413583ed0e4a034c05b814681a70c6c01386030c66034a052c0a50a76376a052c603082608ec06980c7116a049440780a51b4d055e07883ed06362b8c6038617223a0e6412690e106d608ca09ccc072751045e1f4915d022e3ef48f581c8825316dc8e0917e822f00d41f48fac820705b408185611c4d04362a7855b1c4d041621481008207155c0b641018d261d249e640fb8102052c07d85271b8103be34985710355038e8c08342813701e404d40dd80f2370a061d3491f0e093406140c58e06031206ac74b01a901162cf85a508f2109c02292492409030e061817881b3109c3079171069d03563498f4881970f8c66640c7803e08ec24f80d2815704ac1c98323231a0d0437587550c32032a054c4270b4a46c4104409f9c1a022c705409b9ba2022c6e94085a71a3762019c40b24e500c686280a0805b020401184dd022e0f14890915103163fb2000c02d0002005c00383ed006246740554031805a001c1f68001014e005c34b80850c2e1d9c2b780f115c60e5c04d8011006600c439d82eb0e1e1f1413083370551026e00383ed0002029c00b8697010a185c078856f161e026c1008a9d1ad2121a04dc00701e20fb400080170486026c64d8283092e029c34b80850c2e15bc5719215072e2c3c06e801b044e121c0e6822906064fea016c02d0002027c00b402d800e0fb400080170aee03c457183db0d2e02a401640b787c620ca016c57701e20e5c13081bd005a04ac83840ab8ade1d2c1cb80a701e20fb457181990eca1f14387802c8153029c30a8fef0aca29dc0e3865704be098c05490ff069209ec0f79122813f062400340858ade03c41f68ae3034605946fb92b70e1e03ba039c54f03a501a646683291935001e00380731e3e01a48dd8f23016e3c842a780ab01e2021420b808b1e4e000400b931b03220aac2bb8ccd1c7a39340de88731d0e04fc3ff915880e702ac03480b701e2027c2088085011646ec01780070002029c00b81912636098415585771c7a044403981bd027e05840ae80b501aa031c13e40d5a7e2011a063c021018e03547a083ad1d1d0356010910d1d1a3bf404091e10ffa010a063c2c724b102ae9828068813f01a498280071e5602140458001002e4c6c13082ab07c202dc0958e5102023cda042c06927f20002034ca890002005c003809f072e01a4042808b01b22b64055408580d2001c04f80210002005c34b819325ce215443a80d500de0f940008017072e19a46f78cef1be222f40634069800e01a40008017072e027c07180850116036456c8f371ca23f9c173408581c6000400b83970d2e021406a8f36810b00040538615010a4c2472881019fce3a2a071c3e122163caa04fc0b7013e00840008017000e19a41cb806f07ca375c6f7804310aa21d46778df1217e031e14a81f68157098409581f6813f001c010841d0002005c053809f015606e40638f2a8157000400b92ed08ba0e5c09c85751df6166c34b8f3b015608ec7f882b2813f001c77d8001002e038c795809f0002071434b409f813e0002071c0071bda3cdc010841d07c206e479d823b035e09e41448f3881ab071c05390a50aca196406a40d988521d242ba80a7191a4c6c13392db230213ac2748d050f8a1bf498e40d584be04e42ba874d072e1f1437e827b0375032e93b832a818f03c42ba83eb15c610a43a481391a9a088c7f1906e800f001c05bc0010272098400b40ab89da185419187b50e9a055c83f400780f6001a04dc13501ce00049468016805b01240278033044d001e00080070eea005e34d808b0d31001e6ca8001014e03c400b809b1eba35847aa85771e9a00bc98280b71eba022c7ad8f530b7e0e948dd8f570aee357c6ad80f10cd23c1411a801f042a02ac72e9129024a1f943ee87e10fc61f9c40888a10fa63e8c42e939b02a61fbc7e28457040e181400383dd009e3f4c3a5826102562eb45e18e9509fe0bca003c5bf0bfa17ec8da90ef0d9a123c003802d0d4e0764158883481570aac7ae409b81364c1405540b7853a408410d907b1d2102ae04d802f002e022c0788001014e1a642bb80ab053a408410d931b055606f483d80b58d521adc24492e08157005c04580010d32026c0788d950cd202ac11a825d1e1e39d4080931b1c7a39247f38e84815702d405582ab016e39d467d8e48816f166c0478b811cc102d67ba812719f60aac73540ab9eca) (ReplayFast.packedGroup 6 0x74e0038f728393001c7bb41c5800e3dc20e1c0071dc506f60038f588377001c7a941b9800e3d520dbc0071ead06ce0038f5c8363001c76641af800e37ea0d5c0071cb906a60038d60834f001c73541a5800e33820d1c0071c7d06860038e508337001c7ad4195800e3dea0c9c0071ee906460038f828317001c79c4189800e3afa0c2c0071dd1060e0038ee082f7001c74a4171800e38ca0b6c0071b7505960038e9e82bf001c750410d800e3a12084c0071d39040e0038e968203001c74540f9800e3daa07bc0071ecd039e0038e6081c3001c78640df800e3d9206ec0071e55035e0038d7281a7001c7b640d1800e3c12065c0071e2103060038efa8177001c78b40b5800e3aba052c0071e1d027e0038e488137001c78a4095800e34b2049c0071b5102160038e1680f7001c6e54079800e384a03ac0071bb901ce0038e1080df001c65a4051800e381a021c0071c2901060038e1880731d6407c402b8b36085445683b88033001c0008ebe800f0064003806100f2000401c808b00f63b1a003c01900de00e430d809b003201bc01c808b0056387c04980070082010c5358de48087024c03780390116380c90a8a6f1c4a36bc26d854f024a083a020c093000e00640378039011600ac70f8e0307ca186c04f842f0082088481080e121b238ac2c58245048d010600c806f0072186c04f842f0126001c045802b1c3e380c1f2802119963794021885510ea091c715869301960102015c06f003200e430d80d30135006600c8061000200e430d8cc301ce029400cc07b01820064015805124a20304015801900a229ac06f405187ca105c03780390126001c078822114d6011c070802721b2162c166885110aa217443a9395199a38242ad8e0e805701bc0b680390032024c0378de9044203046fe843321fa114481080e107ba025401380f71c090066060867500324854015808500f201d2015c01900de024c6f480bb02d9006606084170056008403c801900a201cc05a80c1005601e400c805100e602440788093000e0f9401c800d074619d4037808b0c360c3c64e8ddb1bc216fc677883310e621c4303860510a6217498682ed272a117c43388ab004e20543fa8f8901a23f4c11e8a4280e703c404980070ada4a02028c09300f200640038021082e014403980b587ca010c42a8875199a024c003806f007202d40868693008102d602188590fa6166c049800700de00e47048e1b03520b4410980e11c4101ce037830f1bb60bd48868de080a3024c03c801901e215b405a800707ca0084219806f01960144021885510ea01cc70482471c1d01ce20b8021008621643e9859b22c606a4013821320410146037830f05ea4c646f3402b818219d4219806f0072022c0498cab194e37f46f482a1012a0e942df83e300f2057c078802b1b4a01cc6ff854f19de136c419887910e2181c30287d310ba4e541e68027091a3e241098fd30352166445588690fea220c06884711486014453a407380de024c65680390c36330c007402b81e201e41f185bf074a007c049806f194e32ac33a8417086600e4045861b024a03746ff8cef106601cc084887310f221c4303860508d211843ef87d310ba219c4558053272a23a43fa916100561ccc1c991770e0e1ddc3c787750ee2035c52540dd81e20f8c219856d00de024c65680cb1c0a091c43987ff072642fc0de8f7d1b71032e01c86930195030603780dd01820fac0808a6b00f23712080c09321fa001a06ec67508660594060808524a248541f280390852105c03781010206114c439885327ee0372042c3eb0126001c07880848183024c03c80c1003105b603c815e82cb024c0378de900f218bc0af407580de37346e180751b9d03de9ca8861048d039e1f580e681c708c48ba801a81c31a4c91940418126001c2bb839d24de00e40458297049a460c02080d50e96038a065c0390126001c30d8cc301c101d620883e500e902ee07883eb010b450c603821d044a00d41f580c50072186c661808b0c22466c145824d0812235c8be84a102521f3203acd1919dd00e601c80851daa02ec135800100e902ee03c80851daa02ec1f281f4817700e40008ec4810b01ec049803900de0a7a01cc039010a024c07b803907ca02ea042c0930016001a01cc07b00de0c1401c808507d6231406540e7888a0a32065c09314d637a2042c039039e01bc049809500f2057c003806104424084013808507c619fc04980070442180c2df870d047e35f201cc09300720184063c00101ed00e601c809300de442c0b84039812601bc150823b060a025403c815f000e018497a867f07c6031c70180390fca1f7c2a4887304b6024c003806101ce37fc2a780ca8073024c00380610476007c20a8053022249bc7028039019718bc6fe40c78126001c1f1867f00c210bc11d84150c0602f42df80c7116222d42a4811110da21ec43c926f0c9a43ec06587811c09025604980951bf1057e0498ebb00c2371a042c0851c0500b6233802c819b09ac18280cc822f09ac182800e81cf024c066800681a7024c060c62f000d024e04980d2801f0e4c8a6813501ce059400792968127024c879801102ba056408b83e908862384845915d223203041128f96822f045c06f400f801e0c2a066c2510c2a111c96e80cc82bb0c747a840cd888e0e4c30a825121e6))) (q (q (ReplayFast.packedGroup 6 0x2ae004929f0132002405580c580d6088a055c0ab018a09ac182812500120fb40358eb3016a0884069c06b21ba080490640c580120512055c00921b601660358182807f1844213848b07810026004808b007e0244000826b060a016410281610335016600080f104d60c14004803f015606a402c80d1044215948bb913a80b300fc000862f001202ac0dc81251b2a10fc06283dd07d606ec2df933710be218c3ef88930ffe22843e9912901aa06cc339916101b608fc02c835301a5036e329864f0f021ddc89240d5800218bc0dc86931a4e46cc09f80d3a2b205ea062c00122ee03c4135830501161c948a18c07051e466c3b9828b01aa093a055c001072618bc078826b060a024406d825707da058489686ff04522b8c101936101aa04942a684db040e03ec0b78238801303140698001007e108c00e80090c5e06e409280bd01a229ac87e836d03760f7411f90968013108c00e812f21b6002405280bd0222046413080aa8013036c0978423003a049400480bd01950026301843f01e20fb4603812f0c2e108c135830502ae15dc07e93a9045a447411f80090471034e000803f046606f4078812f07da0c046038617049a08b2062c0c5013208f2062c03f0132000410d819b152604bc86d81950136064c2ca823b024a041c09c819081774f441f08354807f00041358305024e03c431780c5007e450c1ee83eb017605247e890d90b160b34428885d266e037c06b810307323f9a05dc3dd07d618bc20e93f710a20e4c42e815d266e037a01fc127018a046431780f104d60c14005841d075e00fc00e80bb0726034c0ae8725180e042600384670b36083c890885110ae3e8c3f88fc5005605940848b0522ee0a3c3b980d482bb031420e83dd07d64fdc7f388510206217499b40d3875e00fc0e980d307d6388c06f40d3a2ee03c413583050e4a301c8cd828f05161dcc0c680d5039102ee11081f707260294086826b060a3f9c1ee8725019621ac0a5855122a202ec2c591aa818b03c41358305072604ac0da80d3018a088404a90ac818b034c0788393025606d4062862f00aa450c1ee81f5263e0522069c0f1072604ac0da80c5037e15b4199862f04d60c1420e83af039e09d4856914307ba4fdc428885d266e037c07b833101a50316135830507d600d48a180c52159056601e8250829f15b48704149814a0adc070412780da0c14000862f075e00fc10c81270a9a15dc2b6819303220654092833109b60f7410790fd0135049e1d7803f0326049c349819101e24c6c87081bf027e04ac0af91e91fce15441ee87250329049e092841d075e00fc00e861102920fe430881cb27ae0e4c93d9177044a057c15c81271fcd052623383af007e18fc31e872b0b160eec1d4885109b6137442e819502be1c9490a815b07ba03e487083cf054a3e4205ec23b0b2a02f402940db800205645494099813200fc07880db000104be29d800081fb109405540b9a25a42b48704099828a00fc13582ad00d6080412a403f813229bc01f4099825e02e40d4809901164cbc053803f00021a4409b8155036606e40bd800f09ba047402a81b704820b3c4488fa301fa0c5c7a8412f98d602e605c808b00aa07cc097800b029104be05c812e826b053c1fa81cc8173022c02a80b92316000205cc08b00aa025c02a918a8133022c04c806d0609026604c8001028a026602a809903aa00fc0d4815502f604dc0dc811d035206f405c8135055616c40ef815d159d07560058d9703e90266635805503ea02646cb415d976206ca0a0c12303f904be0358464810f03b40978281010d031e1ee8c06807f022c01f407180563fda01fc03f018e05040008070828306ac0de8141037201ac0d8938d01a208ec89487dd199e03347d1817b235e06da0a0c06b0c5e06c2063c0c700aa07d401f8d97001602660358a6708c901a60928098807f01a401f81d4816705040fd403f879209141f5803f088600d413b90f302ba0a9a04cc4db083a0e8c2c980991702448431084fd10a101a6221803504ee0f2412280b3094201a411b407180e206c2034c61504c601a48474219847a002c00041df8b26165406841078cfa2a5a05cc3930172041a0e6c7310cfa18aa083c2970536096410c4087810e04bc93e81df0646041c9c886b5039a42f41b790ff06f9051602a8096820f021c097832303be14c417482e3020d05060a081448187030c10f40bd9f4202f213dc11f048509e689b83611e8d09d604a80d7090a06a208dcfa301c5016e7d1932900b500260a5843d235e00243f5402b82360bca012c0250055094675c8250802708440094269842209a20e5c1cb238102be09880ae83ff3ae40ff408f8cee023a138c06d0341099e44c83f084bf04fc19e425b8832458a02dc7e91f46016c19280fc84a318448cd91c122d1093e0c681b283f707ec0e1424783621214232407180e207920a2c1450211001e0038ca0848b001c16e4243800e2b4a105c007041509060038b5c847b001c7bf4239800e33ca119c0071b0d08a60038d7a8447001c773421b800e362a10bc0071a1108260038d0c840f001c6c84205800e3632101c0071b0108060038d0e83f3001c65b41f7800e3c4a0f9c0071ed107c60038f7883df001c77241eb800e39a20f3c0071e7507960038f1e83c7001c79e41db800e3cda0ecc0071a8d) (ReplayFast.packedGroup 6 0x8420e80070086022c04283b710a2215c535885d0fe201448778027000a011c06780ed007a024a007c3e114d60142003c009000e01d411081f900de071c85785652752003c175824b02a1003e004800700ea071c037856503f24ea487f801b14ee4404110861b04de0234026912307ba07d40d74007809e002400381af001e007c11d8423001607e403787e510b205ac029921d0126044408a812308ba4fd40b6807315f213b47ee404f9022013c0048007035e167411d8b810126002c0918f3f01da117400781f900de453c05681e1055e0aec0e0800304264ea495b404f8012002c039804f00af047c08a8093026205b2027c0090476001c0d7859d00ae2a0c00f935b0fc221543ee8fa300e6108c005813b0266024c0b6804f022601e202bc007039e186c2d840078012001c86d8072800f002411d801f0016048c9ad87e31f8a1f747d187e50a92108c2ca80bd026a02140208009199e3d44177816d000e0c5c4648078801f002430d83dd03ea0fb40d7400b8012002c03a822100f603c48a1812f14d63f441ee81af00a2009c0fa808b010a299486c400b801201ec02d80410016010c038800e809f00248c8921500a1003e004808b00e6108404281f900de0e4c0bc81af00ae024c8a6800f14de04fc03c884f00a2013c94d919080af002404c809b029e01e2005c00900820244039823b001606bc0858093225204943f287e30a923f1402b82cf010a01e48c380cc8123002400590db035d016e004807b00b6010c004800b012206ba02dc00900f6016c04f80928123436c004805b012602440218073073a07e4037823b001644a40d787dd1f46349c2bb813f017245640b6409f801201ec0828091801202440fc806f1a4e026c0b081ae8137002409f80730132166c03c915102b605b204cc00900e6049400e84db013201ec0058043013615440208d27073a1a4c937813f20ba01d42cd9151025605b204dc00908ce08ac10783dd21fa01d204cc00900e6136c2338125003a154c6598121112a162c3f780a30b3601d201ac00907d6485401a809900120084308808b0c3601e40398421024a026c03d800101e23e9c603807504620c8c084409b8012049426d817d0aa6083c04b8fa700e902665378092812b02540ed800900c201ca01cc6450a4a156401c409584d6000453640718c5e0002035c40b0c1a183c31a93be80d3099c288405b873a15dc074405983320fb4575917101a901568c288571f8a1fc44288fa30046119c20c80708013002404c8059034e01a404c80590012069c0558055216e026a02ac41d0132016404a80f90872081400481a7015601548c5919110a201ac111813702aa064c0af84dd023a097c02d409580b202640048a6f034d01a60cd810b018901660348a6f016e01a405980af0156015404f8059012a029407080d100d602d40aa918b021a27c408e814b10be21943ff87ed225e0c949644059815e027c05d80c30176007c057809f1b2a01a405980ab00aa02fc02c8275231605540de817b023a02f202cc0af1b2a016205fc0ab0c22072c035809f00d202cc135830504ea091c1c99177063203a205dc01f015e027c6ca80b700d203b421f80ab01be06ec06b84db00d611940aa800b020607cc2cd811d029602ec02d83dd2781027e03480b307da47648a4810b081e036402cc0af013e016205bc0b3016e036405b80b3019602540348117015502de03480af016e071490a80df017e042c061c485037102fe0578058816f02dc034810b015629bc0598275017e045c0db40bf815601a40858a6f016609d4242811701ed02ee1358305223a301c54840b780d229bc05b8069277201ac12340b78842027e00f806900aa021c0a080bd253d01a600492a30012069405580f100d202dc0d54069815602ec112821d001203c40d2809904d60c1404f806901ce0fac60380bf04a2466c17080c905160f4c3e6917f22f902fe00480ab013e039c07883eb180e453c03480bb044a06940ac40bb801244b405f40b38156088400480b3017604bc05fc4510356027c07340bb80124a8a057c0af026e436c53780bb00d6091c05a40bb815e02ce85b80aa815f02ac00480550c5e09b204fc0ab00120f844f8848510be036c04f40ab80020512036c1e322c60302019c033015d01a600481eb001609c2027c4db278d00f600e812523250026036800880531a5c03e40098132002406283050156002402a806b040206c40c4804f0052119490a81c3017e02d42cd80b30306049403484db078a07bc0b3842d007a4552059c009009e015405582010052119405f80b5242a070c1f581b1083a0e8c21f8099018604642e280b31d6610f48d784e103de18043ff80ef1a9a227c0c281290eb214d43e6404f8012015410080bb08ca0fac069824d049647d4027803d849609348fa921507d6089446b82b9180e453c01e8405260e05ca069c00901761194100809901a6087411280fd275208b420282b881fb0fac99f82d9080a1284117831d11ad034e00480bb08ca0fac06940bf87d600d411091010aca071c02481ed275203948fa82c104a2092c80f80be817702ac00481b100aa4f448c583e10176217c0c18853059a03ee2c58d4c81b7214c2b482cc81b301ac05a40ab8156002403582011a160fb40cb819901b201b40c480d5851e45dc0e580111d01)) (q (ReplayFast.packedGroup 6 0x4c01a844b00c200a2009c011000e111401080010036004c62d818a803703dc2a98464802700840008013000a070a009c0210002001c222808b07f215342a98a490026071c7fa93b300be01748c08af50302006a009c223084202d4009801f1a162924100842109f6095c8a481990b1600f410a82bf0fca2044893828e806b00843ba84fb0067059c000c011000100862248006802301840034005800a00449038006802301dc0028011000e01840be80c10316008404a90db058a3b540044021803e001c03081d9060a003422e817d09f6048c2108cd711361f9c029823b0066079c0d08021009a0022010c3ed005e051c01f825d06e23a02002c011001a05f4002809521b611f4004800f004200d40be90db0012003423e845d000e018420e8077020203040d0818b010213840a18113118620043f788550142075c1dd4035800a0254003817d21b6002476a8429001a11242b382bd09ce0b5c306909d207a01dc1824013811e0022002c0770022001c030817d060a0404009818b089200141f6828c800b00440be8009000e0184009818b242a03740608421006e003422e806d23220f84002885109063e8c0c793108027001c0308421006e003422e817d23e2001404081a109020024982806d01b900460be800700263b5400483ed04220184146817d000e004c76a800921b600dc04a800d090209ec1f6845d00c20fe422483c30b1600d434b80290eea01a40088579007207c2009c00702fa0104009817d116e00ec04a80410012001c0308077260a037408083e100aa058c0d04041800e018422d403b82fa001c030845b001a11ec239800704222b541294037800e05f40458ed5041600241f6940d1c5900b6240800c80130024030804303c9002600481ae804f002403d4015801201e2006c027000e0184006808b1daa00ec0f2400d804e00dc00a802d008e044409d813300ee001c030800100821f747d18ed5001a10741d18209044629240d185c502ee353404081c30b16138412491e102a6335407f8605029a118c2358fce8083008420e804100a5011e0038061007500b601b8027000e01840008043000e018400a803700023b54023804f00ee00b405a404f800e01840008015008e04f476a8037009e0394079845b00ee067c8748352809f00dc11a800700c2000400a8047027a02540038ed500c2000403b81a30c220c8c67d80c70461011e023800700c200540888037000200bc076838100ee415452480b507ba05d2023c007012a018400a8111006e00042c5804707ba013a016c6110059013e0038061000200bc03b905514922e040d14047825a010603b8a48802b00dc013800700c200040218015006e001c03080010082025401e804700a101060038ed5009e00dc030800106c60102027c015006e001c030800101ea003c0278ed5083a015c04a84290ea6148428e84d900ee1d4c0038061000229240d18abd01fe005c3df8eee80af01dc028ca4904e6068a027c00700c2000401b80270085005601b8027000e01840008043000e018407680b11daa473c0448015005e08349fa803700020aec1408077040246c4a08404780ee00da01dc001008500de0038061004e0794010841d1daa006412e80370342011c0c5804d06c63534080858b0226200442a83b722fe0f741f0803b01b901360038ed50c22074412e806100320764182809523ea32cc909889107ba3e8c0898c07260e0402023c00700c2006401b81a1023e009c0f28ed50c22074412e81d9060a00040bb9207012a040409e91f508ce28fc0ce818723d100de003802700c2079476a861103a2097420e81d9060a00bc0ff826901d6040406081110276025407684dd008e485401b80dd05d6464415d885121d6046a023c00700c2009c0f28ed504ba0764182861103a203ac09d809504d203040ff8101083a00640c58143008e4c444008855260a464406e4047800e018401381e51daa09740ec80ed04d2107403f8005015a0aec03682271a6a0372021c077036100c623380311701010603b85c4807b04941214035800e0184000822300ee078a016d3090279009e0038e9900c200041f68293078100460f4808b0d1219f40f3400f801e04640d1400f823204540b84007800e000404b400b83823eda003c00903f201bc003804300b200240078075035e001c021800b03f201bc2cd803d00e6009c049802d02da0264191861122ee072c03c823123ea13cc0088a4d008e05a446b40278012001c021800b007a01cc091808b035e003c03a859b083a0214076804102da137401a8611039601442e6825b232216fc013800510a23e8c07192ad02fe061c5284041801605f4043403d8012002c0038043001e01d401e8429011602140fc806f01de1d4c020804d01260b140b6804f23fa01e43ac843b0ab22302027c009035e166c162816d0102008420e81f900de1174239847b077646c44288857226e3e8c3f88c89013a0c5c0c38c84809b00240fc806f000e010c00780ef00821d4c01e84290116021423e813b04f229bc8fe8c9900a24cec03c876b0b7e294a01ec00900ae002a007d1010012088403781f9000e010c01e8429035e008420e808b010a162c2d385a121da003c1db885114d6217402890ef004e3e9c46f8046801f002400781ae807b00240d780732202162c00780090442) (q (ReplayFast.packedGroup 5 0x14a000c007001a005c00280011a1600940e18201007a012400e912909b610843ee87e10fc63e8c3f78fc50006002421383ed07862bac009845d08ea142c054802b0b89000e0018007011600040028049002e009489487e110aa1f9440e8019044619dc67d91210bde00d46c18286800f003c008803b005e010c02e80a7008a00dc002800107da08040164003800a0004007800b06ea00640c18025030a0054004800303de001c0e1804922521f942a488a10d020084111803f0ad60154301916d08ca1cac21b85bf208a1f1a010c00b000e070c0c18025009244a43ee8fa300ae00e40284007801e149400181ef0022001c02d80b4800f002c0c18a49004a44a43f28811003a107c0ee81c1000e017c19185c48007003c0058015001208040c28025030600343a58427009244a401387e5016a204430886410b16085400182af06960d0c191813c802b002c0078209004a085c0c1800d0746011c20c84670046186c0458049044600f467d8b8122521f743f087e30fde3f1400a81c323de054c1c586050da61ccc474803510ce071c0418030802b0f7402683e108c9004e0058183004a44a43f18fc5084200841fc80130386136c1ab850b227a0022007c001002a005c006802f000a009401e9129001e007e3ee804f1f46015a00bc00b012900560028048801f002c3ba800f000a070c01281832252108426d87e3035a0d5c7e287310052142c00f83ed0611003e019800b8016011c86d80288017002c2b880171579002e00580010081002e02c84ed09d213ac26c8abd014e012c0008005001e17141af800b00120fb400a400b816a00940248019083a03fc18b800b04610166214805900c21d4c28f406188f200a400080050092117408880fb19a9016621487530a3100ee0238028805b00b4351803a806304940184015884e0052025c3ff00d5009e7688026807b13ec01e404994920062007c00d001d00ee0178048805b00bc025402980020022012c00d0345007e00281ee8033001400c400d801a0004537800508c900360008005001a00b4004400d801a1174023808b044600ec100801f0cee16fc01280590169007e0178e7a800f007c0034011802200a200cc0110031017e8d3800680bb004403e405ba14e001a02cc163000d015e087800680ab0f9c003405180ce001a027d21f000d01369588006808f3b54003404580ca001a021c44b000d005e0088016807f004434b403b8022062201cc265000d00be0178006806f018c00340358b3602d2013c4270b520f1c8b88640803f138447388cb01fd006e8dd8006802b11e402283be802700840008013002a154c01340138042) (ReplayFast.packedGroup 0 0x16000400d800d005e00140c180250092108401e801d003e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok32811 : (runProg 6 (evenMask 217) (s32811,get4 s32811 0) p32811).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1.H2 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z306 := (m.upC 6 0 [7, 2, 22] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z355 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z361 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z362 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z367 := (m.upC 7 0 [5, 15, 23] (by decide))
  have Z368 := (m.upC 7 0 [5, 15, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z373 := (m.upC 7 0 [15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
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
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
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
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z672 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z673 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z675 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z686 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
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
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z733 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z738 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z740 := (m.upC 14 0 [12, 30, 46] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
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
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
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
  have Z911 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z913 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z918 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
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
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1079 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1092 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1157 := (m.upC 22 0 [23, 30, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1176 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1188 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1189 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1211 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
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
  have Z1270 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1295 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1331 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1360 := (m.pinC 26 0 (by decide))
  have Z1361 := (m.pinC 26 1 (by decide))
  have Z1363 := (m.upC 26 0 [27, 30] (by decide))
  have Z1365 := (m.upC 26 0 [27, 10] (by decide))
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
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1477 := (m.upC 28 1 [29, 30, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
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
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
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
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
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
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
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
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2032 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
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
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2155 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2159 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2162 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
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
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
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
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2350 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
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
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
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
  have Z2445 := (m.upC 47 0 [46, 63, 15] (by decide))
  have Z2449 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2451 := (m.upC 47 0 [45, 63, 15] (by decide))
  have Z2455 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2555 := (m.upC 49 0 [51, 57, 33] (by decide))
  have Z2556 := (m.upC 49 0 [51, 57, 17] (by decide))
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
  have Z2594 := (m.sepC 50 (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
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
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2714 := (m.upC 52 0 [54, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2831 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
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
  have Z2864 := (m.upC 55 0 [54, 51, 63] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2867 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2868 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2873 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2874 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2876 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2877 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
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
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3070 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3160 := (m.upC 61 0 [60, 63, 53] (by decide))
  have Z3161 := (m.upC 61 0 [60, 63, 45] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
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
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3483 := (m.bitC 16 3 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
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
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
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
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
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
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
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
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 49] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 50] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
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
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 49] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [14, 50] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4264 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4268 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4284 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [19, 49] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [19, 50] [32] 0 1 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4324 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [21, 49] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [21, 50] [32] 0 1 (by decide))
  have Z4355 := (m.poolC true [21, 55] [32] 0 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4372 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4376 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [22, 49] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [22, 50] [32] 0 1 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [25, 49] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [25, 50] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [28, 49] [32] 0 1 (by decide))
  have Z4500 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4504 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [31, 49] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [31, 50] [32] 0 1 (by decide))
  have Z4540 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4544 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 49] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 50] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [41, 49] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [41, 50] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [42, 49] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [42, 50] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [47, 49] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [47, 50] [32] 0 1 (by decide))
  have Z4660 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [49, 50] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [49, 55] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [49, 59] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [49, 61] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [49, 62] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [50, 55] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [50, 59] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 61] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [50, 62] [32] 0 1 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 49] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 49, 61] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 50, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 49] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 50, 61] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 49] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 49, 61] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 50, 61] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [41, 49, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [41, 50, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 61] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 59, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5898 := (m.poolC false [17] [24, 58] 0 1 (by decide))
  have Z5918 := (m.poolC false [34] [24, 58] 0 1 (by decide))
  have Z5922 := (m.poolC false [39] [24, 58] 0 1 (by decide))
  have Z5934 := (m.poolC false [46] [24, 58] 0 1 (by decide))
  have Z5946 := (m.poolC false [54] [24, 58] 0 1 (by decide))
  have Z5950 := (m.poolC false [63] [24, 58] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [24] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 12] [24] 1 0 (by decide))
  have Z6109 := (m.poolC false [6, 15] [24] 0 0 (by decide))
  have Z6110 := (m.poolC false [6, 15] [24] 1 0 (by decide))
  have Z6112 := (m.poolC false [6, 15] [58] 0 1 (by decide))
  have Z6113 := (m.poolC false [6, 17] [24] 0 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [24] 1 0 (by decide))
  have Z6115 := (m.poolC false [6, 17] [58] 0 0 (by decide))
  have Z6116 := (m.poolC false [6, 17] [58] 0 1 (by decide))
  have Z6121 := (m.poolC false [6, 23] [24] 0 0 (by decide))
  have Z6122 := (m.poolC false [6, 23] [24] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 23] [58] 0 1 (by decide))
  have Z6129 := (m.poolC false [6, 33] [24] 0 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [24] 1 0 (by decide))
  have Z6131 := (m.poolC false [6, 33] [58] 0 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [58] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [24] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [58] 0 1 (by decide))
  have Z6137 := (m.poolC false [6, 39] [24] 0 0 (by decide))
  have Z6138 := (m.poolC false [6, 39] [24] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 39] [58] 0 1 (by decide))
  have Z6145 := (m.poolC false [6, 45] [24] 0 0 (by decide))
  have Z6146 := (m.poolC false [6, 45] [24] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 45] [58] 0 1 (by decide))
  have Z6149 := (m.poolC false [6, 46] [24] 0 0 (by decide))
  have Z6152 := (m.poolC false [6, 46] [58] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 53] [24] 1 0 (by decide))
  have Z6160 := (m.poolC false [6, 53] [58] 0 1 (by decide))
  have Z6161 := (m.poolC false [6, 54] [24] 0 0 (by decide))
  have Z6162 := (m.poolC false [6, 54] [24] 1 0 (by decide))
  have Z6164 := (m.poolC false [6, 54] [58] 0 1 (by decide))
  have Z6165 := (m.poolC false [6, 63] [24] 0 0 (by decide))
  have Z6168 := (m.poolC false [6, 63] [58] 0 1 (by decide))
  have Z6172 := (m.poolC false [9, 12] [58] 0 1 (by decide))
  have Z6176 := (m.poolC false [9, 15] [58] 0 1 (by decide))
  have Z6180 := (m.poolC false [9, 17] [58] 0 1 (by decide))
  have Z6185 := (m.poolC false [9, 23] [24] 0 0 (by decide))
  have Z6194 := (m.poolC false [9, 33] [24] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [58] 0 1 (by decide))
  have Z6201 := (m.poolC false [9, 39] [24] 0 0 (by decide))
  have Z6202 := (m.poolC false [9, 39] [24] 1 0 (by decide))
  have Z6204 := (m.poolC false [9, 39] [58] 0 1 (by decide))
  have Z6209 := (m.poolC false [9, 45] [24] 0 0 (by decide))
  have Z6211 := (m.poolC false [9, 45] [58] 0 0 (by decide))
  have Z6236 := (m.poolC false [12, 15] [58] 0 1 (by decide))
  have Z6245 := (m.poolC false [12, 23] [24] 0 0 (by decide))
  have Z6254 := (m.poolC false [12, 33] [24] 1 0 (by decide))
  have Z6256 := (m.poolC false [12, 33] [58] 0 1 (by decide))
  have Z6261 := (m.poolC false [12, 39] [24] 0 0 (by decide))
  have Z6262 := (m.poolC false [12, 39] [24] 1 0 (by decide))
  have Z6264 := (m.poolC false [12, 39] [58] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 45] [58] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 46] [58] 0 1 (by decide))
  have Z6293 := (m.poolC false [15, 17] [24] 0 0 (by decide))
  have Z6301 := (m.poolC false [15, 23] [24] 0 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [24] 1 0 (by decide))
  have Z6304 := (m.poolC false [15, 23] [58] 0 1 (by decide))
  have Z6310 := (m.poolC false [15, 33] [24] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 33] [58] 0 1 (by decide))
  have Z6313 := (m.poolC false [15, 34] [24] 0 0 (by decide))
  have Z6316 := (m.poolC false [15, 34] [58] 0 1 (by decide))
  have Z6317 := (m.poolC false [15, 39] [24] 0 0 (by decide))
  have Z6318 := (m.poolC false [15, 39] [24] 1 0 (by decide))
  have Z6319 := (m.poolC false [15, 39] [58] 0 0 (by decide))
  have Z6320 := (m.poolC false [15, 39] [58] 0 1 (by decide))
  have Z6325 := (m.poolC false [15, 45] [24] 0 0 (by decide))
  have Z6328 := (m.poolC false [15, 45] [58] 0 1 (by decide))
  have Z6329 := (m.poolC false [15, 46] [24] 0 0 (by decide))
  have Z6332 := (m.poolC false [15, 46] [58] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 53] [58] 0 1 (by decide))
  have Z6341 := (m.poolC false [15, 54] [24] 0 0 (by decide))
  have Z6344 := (m.poolC false [15, 54] [58] 0 1 (by decide))
  have Z6345 := (m.poolC false [15, 63] [24] 0 0 (by decide))
  have Z6353 := (m.poolC false [17, 23] [24] 0 0 (by decide))
  have Z6363 := (m.poolC false [17, 33] [58] 0 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [58] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 34] [58] 0 1 (by decide))
  have Z6369 := (m.poolC false [17, 39] [24] 0 0 (by decide))
  have Z6370 := (m.poolC false [17, 39] [24] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [58] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 45] [58] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 53] [58] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 54] [58] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 63] [58] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 33] [24] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 33] [58] 0 1 (by decide))
  have Z6457 := (m.poolC false [23, 34] [24] 0 0 (by decide))
  have Z6458 := (m.poolC false [23, 34] [24] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 34] [58] 0 1 (by decide))
  have Z6461 := (m.poolC false [23, 39] [24] 0 0 (by decide))
  have Z6462 := (m.poolC false [23, 39] [24] 1 0 (by decide))
  have Z6463 := (m.poolC false [23, 39] [58] 0 0 (by decide))
  have Z6464 := (m.poolC false [23, 39] [58] 0 1 (by decide))
  have Z6469 := (m.poolC false [23, 45] [24] 0 0 (by decide))
  have Z6472 := (m.poolC false [23, 45] [58] 0 1 (by decide))
  have Z6473 := (m.poolC false [23, 46] [24] 0 0 (by decide))
  have Z6476 := (m.poolC false [23, 46] [58] 0 1 (by decide))
  have Z6482 := (m.poolC false [23, 53] [24] 1 0 (by decide))
  have Z6484 := (m.poolC false [23, 53] [58] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 54] [24] 1 0 (by decide))
  have Z6488 := (m.poolC false [23, 54] [58] 0 1 (by decide))
  have Z6536 := (m.poolC false [33, 34] [58] 0 1 (by decide))
  have Z6537 := (m.poolC false [33, 39] [24] 0 0 (by decide))
  have Z6538 := (m.poolC false [33, 39] [24] 1 0 (by decide))
  have Z6539 := (m.poolC false [33, 39] [58] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [58] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 46] [58] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 53] [24] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 53] [58] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 54] [24] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 54] [58] 0 1 (by decide))
  have Z6568 := (m.poolC false [33, 63] [58] 0 1 (by decide))
  have Z6569 := (m.poolC false [34, 39] [24] 0 0 (by decide))
  have Z6570 := (m.poolC false [34, 39] [24] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [58] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 53] [58] 0 1 (by decide))
  have Z6605 := (m.poolC false [39, 45] [24] 0 0 (by decide))
  have Z6606 := (m.poolC false [39, 45] [24] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 45] [58] 0 1 (by decide))
  have Z6609 := (m.poolC false [39, 46] [24] 0 0 (by decide))
  have Z6610 := (m.poolC false [39, 46] [24] 1 0 (by decide))
  have Z6612 := (m.poolC false [39, 46] [58] 0 1 (by decide))
  have Z6617 := (m.poolC false [39, 53] [24] 0 0 (by decide))
  have Z6618 := (m.poolC false [39, 53] [24] 1 0 (by decide))
  have Z6620 := (m.poolC false [39, 53] [58] 0 1 (by decide))
  have Z6621 := (m.poolC false [39, 54] [24] 0 0 (by decide))
  have Z6622 := (m.poolC false [39, 54] [24] 1 0 (by decide))
  have Z6624 := (m.poolC false [39, 54] [58] 0 1 (by decide))
  have Z6626 := (m.poolC false [39, 63] [24] 1 0 (by decide))
  have Z6628 := (m.poolC false [39, 63] [58] 0 1 (by decide))
  have Z6664 := (m.poolC false [45, 53] [58] 0 1 (by decide))
  have Z6680 := (m.poolC false [46, 53] [58] 0 1 (by decide))
  have Z6704 := (m.poolC false [53, 54] [58] 0 1 (by decide))
  have Z6710 := (m.poolC false [54, 63] [24] 1 0 (by decide))
  have Z6712 := (m.poolC false [54, 63] [58] 0 1 (by decide))
  have Z7037 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 53] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [6, 9, 54] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 12, 53] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 45] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 46] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 45] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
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
  have Z7172 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 54, 63] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 54] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [12, 17, 39] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 53] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 34, 45] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [12, 39, 53] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 39, 54] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 45, 53] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 54, 63] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 34, 53] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 45, 53] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 45, 54] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 45, 54] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 46, 53] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 46, 54] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 46, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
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
  have Z7836 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [46, 54, 63] [] 0 0 (by decide))
  intro h6 h8 h52 h66 h68 h85 h86 h94 h104 h108 h116
  have u6 := posOk (f:=f) (i:=6) ((cell (p:=z) (x:=5) (s:=0) (by decide) (by decide)).mpr h6)
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u66 := negOk (f:=f) (i:=66) (fun eq => h66 ((cell (p:=z) (x:=1) (s:=1) (by decide) (by decide)).mp eq))
  have u68 := posOk (f:=f) (i:=68) ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mpr h68)
  have u85 := posOk (f:=f) (i:=85) ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mpr h85)
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := (R u68 Z141 68)
  have u70 := (R u6 Z247 6)
  have u72 := (R u8 Z353 8)
  have u21 := (R u85 Z1042 85)
  have u27 := Z1360
  have u91 := Z1361
  have u30 := (R u94 Z1500 94)
  have u37 := Z1871
  have u101 := Z1872
  have u44 := (R u108 Z2223 108)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := (R u37 (R u6 (R u1 Z201 1) 6) 37)
  have u69 := (R u101 (R u85 (R u65 Z239 65) 85) 101)
  have good : Claims4 f s32811 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3445,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u91 Z967 91),Z4616,(R u91 Z967 91),(R u91 Z967 91)⟩,⟨(R u101 Z1894 101),Z5735,(R u101 Z1894 101),(R u101 Z1894 101)⟩,⟨Z2700,Z7134,Z2700,Z2700⟩⟩,⟨⟨(R u1 Z411 1),Z3710,(R u1 Z411 1),(R u1 Z411 1)⟩,⟨(R u8 Z1217 8),(R Z5095 u86 86),(R u8 Z1217 8),(R u8 Z1217 8)⟩,⟨(R u108 Z2158 108),Z5872,(R u108 Z2158 108),(R u108 Z2158 108)⟩,⟨(R u52 Z2872 52),Z7305,(R u52 Z2872 52),(R u52 Z2872 52)⟩⟩,⟨⟨(R Z644 u5 5),Z4068,(R Z644 u5 5),(R Z644 u5 5)⟩,⟨(R u91 Z1421 91),Z5276,(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨Z2342,Z6310,Z2342,Z2342⟩,⟨(R u121 (R u91 Z3040 91) 121),Z7509,(R u121 (R u91 Z3040 91) 121),(R u121 (R u91 Z3040 91) 121)⟩⟩,⟨⟨(R u8 Z779 8),(R Z4355 u86 86),(R u8 Z779 8),(R u8 Z779 8)⟩,⟨Z1631,(R Z5458 u86 86),Z1631,Z1631⟩,⟨(R u121 Z2516 121),(R Z6612 u104 104),(R u121 Z2516 121),(R u121 Z2516 121)⟩,⟨Z3270,(R Z7816 u104 104),Z3270,Z3270⟩⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z3564,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨(R u68 Z1027 68),Z4680,(R u68 Z1027 68),(R u68 Z1027 68)⟩,⟨(R u37 (R u6 Z1914 6) 37),Z5770,(R u37 (R u6 Z1914 6) 37),(R u37 (R u6 Z1914 6) 37)⟩,⟨Z2762,Z7162,Z2762,Z2762⟩⟩,⟨⟨Z484,Z3756,Z484,Z484⟩,⟨(R u57 (R u27 Z1267 27) 57),Z5142,(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,⟨(R u108 Z2205 108),Z6121,(R u108 Z2205 108),(R u108 Z2205 108)⟩,⟨(R u57 Z2918 57),(R Z7375 u104 104),(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨Z684,(R Z4132 u86 86),Z684,Z684⟩,⟨(R u94 Z1477 94),(R Z5322 u86 86),(R u94 Z1477 94),(R u94 Z1477 94)⟩,⟨Z2380,Z6353,Z2380,Z2380⟩,⟨(R u121 Z3138 121),Z7646,(R u121 Z3138 121),(R u121 Z3138 121)⟩⟩,⟨⟨(R u8 Z797 8),Z4420,(R u8 Z797 8),(R u8 Z797 8)⟩,⟨Z1659,(R Z5479 u86 86),Z1659,Z1659⟩,⟨Z2574,Z7039,Z2574,Z2574⟩,Z3292⟩⟩,⟨⟨⟨(R u68 Z175 68),Z3596,(R u68 Z175 68),(R u68 Z175 68)⟩,⟨Z1157,(R Z4960 u86 86),Z1157,Z1157⟩,⟨(R u101 Z1995 101),Z5805,(R u101 Z1995 101),(R u101 Z1995 101)⟩,⟨(R Z2804 u86 86),Z7196,(R Z2804 u86 86),(R Z2804 u86 86)⟩⟩,⟨⟨(R u91 Z548 91),Z3824,(R u91 Z548 91),(R u91 Z548 91)⟩,⟨(R u94 Z1351 94),Z5165,(R u94 Z1351 94),(R u94 Z1351 94)⟩,⟨(R u108 Z2264 108),Z6152,(R u108 Z2264 108),(R u108 Z2264 108)⟩,⟨(R u121 Z2942 121),Z7428,(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨Z726,Z4212,Z726,Z726⟩,⟨(R u94 (R Z1547 u86 86) 94),Z5380,(R u94 (R Z1547 u86 86) 94),(R u94 (R Z1547 u86 86) 94)⟩,⟨Z2429,(R Z6461 u104 104),Z2429,Z2429⟩,⟨Z3192,Z7673,Z3192,Z3192⟩⟩,⟨⟨Z830,Z4488,Z830,Z830⟩,⟨(R Z1760 u66 66),(R Z5500 u86 86),(R Z1760 u66 66),(R Z1760 u66 66)⟩,⟨(R u52 Z2604 52),Z7067,(R u52 Z2604 52),(R u52 Z2604 52)⟩,Z3311⟩⟩,⟨⟨⟨(R (R Z347 u69 69) u72 72),Z3645,(R (R Z347 u69 69) u72 72),(R (R Z347 u69 69) u72 72)⟩,⟨(R u85 Z1188 85),Z5070,(R u85 Z1188 85),(R u85 Z1188 85)⟩,⟨Z2124,Z5848,Z2124,Z2124⟩,⟨Z2855,(R Z7257 u104 104),Z2855,Z2855⟩⟩,⟨⟨(R u68 Z596 68),Z3868,(R u68 Z596 68),(R u68 Z596 68)⟩,⟨(R u91 Z1388 91),Z5189,(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨(R u37 Z2291 37),(R Z6204 u104 104),(R u37 Z2291 37),(R u37 Z2291 37)⟩,⟨(R u121 Z2974 121),(R Z7462 u104 104),(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩,⟨⟨Z758,Z4284,Z758,Z758⟩,⟨(R u91 Z1580 91),Z5414,(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨Z2455,(R Z6540 u104 104),Z2455,Z2455⟩,⟨Z3234,Z7760,Z3234,Z3234⟩⟩,⟨⟨Z908,Z4556,Z908,Z908⟩,⟨(R u52 Z1821 52),Z5599,(R u52 Z1821 52),(R u52 Z1821 52)⟩,⟨(R u52 Z2656 52),Z7090,(R u52 Z2656 52),(R u52 Z2656 52)⟩,Z3375⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3456,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R u91 Z977 91),Z4632,(R u91 Z977 91),(R u91 Z977 91)⟩,⟨(R u101 Z1899 101),Z5743,(R u101 Z1899 101),(R u101 Z1899 101)⟩,⟨(R Z2722 u21 21),Z7139,(R Z2722 u21 21),(R Z2722 u21 21)⟩⟩,⟨⟨(R u65 Z441 65),Z3718,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1232,(R Z5100 u86 86),Z1232,Z1232⟩,⟨Z2168,Z5934,Z2168,Z2168⟩,⟨(R u52 Z2877 52),Z7334,(R u52 Z2877 52),(R u52 Z2877 52)⟩⟩,⟨⟨(R Z666 u69 69),Z4084,(R Z666 u69 69),(R Z666 u69 69)⟩,⟨(R u91 Z1425 91),Z5294,(R u91 Z1425 91),(R u91 Z1425 91)⟩,⟨Z2350,(R Z6317 u104 104),Z2350,Z2350⟩,⟨(R Z3075 u44 44),Z7526,(R Z3075 u44 44),(R Z3075 u44 44)⟩⟩,⟨⟨Z783,(R Z4368 u86 86),Z783,Z783⟩,⟨(R u94 Z1636 94),(R Z5466 u86 86),(R u94 Z1636 94),(R u94 Z1636 94)⟩,⟨Z2537,(R Z6621 u104 104),Z2537,Z2537⟩,Z3274⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3570,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R u85 Z1079 85),Z4696,(R u85 Z1079 85),(R u85 Z1079 85)⟩,⟨(R u101 Z1939 101),Z5776,(R u101 Z1939 101),(R u101 Z1939 101)⟩,⟨Z2771,Z7170,Z2771,Z2771⟩⟩,⟨⟨(R Z506 u66 66),Z3763,(R Z506 u66 66),(R Z506 u66 66)⟩,⟨(R u121 (R u91 Z1293 91) 121),Z5149,(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,⟨(R u108 Z2252 108),Z6130,(R u108 Z2252 108),(R u108 Z2252 108)⟩,⟨(R u121 Z2930 121),Z7399,(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨Z698,Z4148,Z698,Z698⟩,⟨(R u85 Z1487 85),(R Z5326 u86 86),(R u85 Z1487 85),(R u85 Z1487 85)⟩,⟨Z2388,(R Z6369 u104 104),Z2388,Z2388⟩,⟨Z3155,Z7651,Z3155,Z3155⟩⟩,⟨⟨Z810,Z4440,Z810,Z810⟩,⟨(R u101 (R u65 Z1698 65) 101),(R Z5487 u86 86),(R u101 (R u65 Z1698 65) 101),(R u101 (R u65 Z1698 65) 101)⟩,⟨Z2586,(R Z7045 u104 104),Z2586,Z2586⟩,Z3297⟩⟩,⟨⟨⟨(R (R u68 (R Z189 u66 66) 68) u72 72),Z3616,(R (R u68 (R Z189 u66 66) 68) u72 72),(R (R u68 (R Z189 u66 66) 68) u72 72)⟩,⟨Z1173,Z5003,Z1173,Z1173⟩,⟨(R u101 Z1999 101),Z5811,(R u101 Z1999 101),(R u101 Z1999 101)⟩,⟨Z2815,(R Z7207 u104 104),Z2815,Z2815⟩⟩,⟨⟨(R u91 Z557 91),Z3837,(R u91 Z557 91),(R u91 Z557 91)⟩,⟨(R u27 Z1365 27),Z5175,(R u27 Z1365 27),(R u27 Z1365 27)⟩,⟨(R u108 Z2268 108),Z6162,(R u108 Z2268 108),(R u108 Z2268 108)⟩,⟨Z2946,Z7433,Z2946,Z2946⟩⟩,⟨⟨Z738,Z4232,Z738,Z738⟩,⟨(R u94 (R Z1551 u86 86) 94),Z5386,(R u94 (R Z1551 u86 86) 94),(R u94 (R Z1551 u86 86) 94)⟩,⟨Z2433,Z6469,Z2433,Z2433⟩,⟨Z3198,Z7679,Z3198,Z3198⟩⟩,⟨⟨(R u65 Z866 65),Z4508,(R u65 Z866 65),(R u65 Z866 65)⟩,⟨Z1765,(R Z5505 u86 86),Z1765,Z1765⟩,⟨(R Z2642 u116 116),Z7073,(R Z2642 u116 116),(R Z2642 u116 116)⟩,Z3315⟩⟩,⟨⟨⟨(R Z352 u69 69),Z3663,(R Z352 u69 69),(R Z352 u69 69)⟩,⟨Z1199,Z5076,Z1199,Z1199⟩,⟨Z2136,Z5853,Z2136,Z2136⟩,⟨Z2859,(R Z7269 u104 104),Z2859,Z2859⟩⟩,⟨⟨(R u108 Z604 108),Z3876,(R u108 Z604 108),(R u108 Z604 108)⟩,⟨(R u91 Z1392 91),(R Z5193 u86 86),(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨(R u101 Z2307 101),Z6245,(R u101 Z2307 101),(R u101 Z2307 101)⟩,⟨(R u121 Z2978 121),(R Z7467 u104 104),(R u121 Z2978 121),(R u121 Z2978 121)⟩⟩,⟨⟨Z763,Z4300,Z763,Z763⟩,⟨(R u91 Z1590 91),(R Z5420 u86 86),(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨Z2465,Z6562,Z2465,Z2465⟩,⟨Z3257,(R Z7773 u104 104),Z3257,Z3257⟩⟩,⟨⟨Z918,Z4572,Z918,Z918⟩,⟨(R u68 Z1848 68),Z5676,(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R u52 Z2660 52),Z7108,(R u52 Z2660 52),(R u52 Z2660 52)⟩,Z3382⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3495,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z985,Z4648,Z985,Z985⟩,⟨(R u37 Z1906 37),Z5750,(R u37 Z1906 37),(R u37 Z1906 37)⟩,⟨(R u101 (R u85 Z2736 85) 101),(R Z7146 u104 104),(R u101 (R u85 Z2736 85) 101),(R u101 (R u85 Z2736 85) 101)⟩⟩,⟨⟨Z459,Z3742,Z459,Z459⟩,⟨(R (R Z1248 u72 72) u86 86),Z5112,(R (R Z1248 u72 72) u86 86),(R (R Z1248 u72 72) u86 86)⟩,⟨(R Z2193 u44 44),Z6106,(R Z2193 u44 44),(R Z2193 u44 44)⟩,⟨Z2894,Z7340,Z2894,Z2894⟩⟩,⟨⟨Z671,Z4100,Z671,Z671⟩,⟨(R u91 Z1429 91),Z5308,(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨Z2355,Z6325,Z2355,Z2355⟩,⟨(R Z3100 u116 116),(R Z7541 u104 104),(R Z3100 u116 116),(R Z3100 u116 116)⟩⟩,⟨⟨Z787,Z4384,Z787,Z787⟩,⟨(R u94 Z1644 94),(R Z5470 u86 86),(R u94 Z1644 94),(R u94 Z1644 94)⟩,⟨Z2548,(R Z6628 u104 104),Z2548,Z2548⟩,Z3278⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3577,(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨(R (R u85 (R Z1093 u69 69) 85) u86 86),Z4712,(R (R u85 (R Z1093 u69 69) 85) u86 86),(R (R u85 (R Z1093 u69 69) 85) u86 86)⟩,⟨(R u37 Z1960 37),Z5782,(R u37 Z1960 37),(R u37 Z1960 37)⟩,⟨Z2777,Z7179,Z2777,Z2777⟩⟩,⟨⟨(R Z511 u66 66),Z3810,(R Z511 u66 66),(R Z511 u66 66)⟩,⟨Z1321,Z5153,Z1321,Z1321⟩,⟨(R u108 Z2256 108),Z6136,(R u108 Z2256 108),(R u108 Z2256 108)⟩,⟨(R u121 Z2934 121),Z7405,(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨Z704,Z4164,Z704,Z704⟩,⟨(R u94 Z1530 94),Z5354,(R u94 Z1530 94),(R u94 Z1530 94)⟩,⟨Z2404,Z6392,Z2404,Z2404⟩,⟨Z3172,Z7657,Z3172,Z3172⟩⟩,⟨⟨Z819,Z4456,Z819,Z819⟩,⟨Z1726,(R Z5491 u86 86),Z1726,Z1726⟩,⟨(R Z2590 u116 116),Z7052,(R Z2590 u116 116),(R Z2590 u116 116)⟩,Z3301⟩⟩,⟨⟨⟨(R u8 (R u6 Z261 6) 8),Z3632,(R u8 (R u6 Z261 6) 8),(R u8 (R u6 Z261 6) 8)⟩,⟨(R u85 Z1178 85),Z5042,(R u85 Z1178 85),(R u85 Z1178 85)⟩,⟨(R u8 Z2031 8),Z5815,(R u8 Z2031 8),(R u8 Z2031 8)⟩,⟨Z2830,(R Z7230 u104 104),Z2830,Z2830⟩⟩,⟨⟨(R (R Z587 u4 4) u44 44),Z3858,(R (R Z587 u4 4) u44 44),(R (R Z587 u4 4) u44 44)⟩,⟨(R u91 Z1379 91),Z5180,(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨(R u108 Z2272 108),Z6172,(R u108 Z2272 108),(R u108 Z2272 108)⟩,⟨(R u57 Z2950 57),Z7448,(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨Z747,Z4248,Z747,Z747⟩,⟨(R u27 Z1559 27),Z5401,(R u27 Z1559 27),(R u27 Z1559 27)⟩,⟨Z2438,Z6482,Z2438,Z2438⟩,⟨(R u94 Z3203 94),Z7687,(R u94 Z3203 94),(R u94 Z3203 94)⟩⟩,⟨⟨Z894,Z4524,Z894,Z894⟩,⟨Z1788,Z5528,Z1788,Z1788⟩,⟨(R u52 Z2648 52),Z7079,(R u52 Z2648 52),(R u52 Z2648 52)⟩,Z3323⟩⟩,⟨⟨⟨(R u8 Z361 8),Z3689,(R u8 Z361 8),(R u8 Z361 8)⟩,⟨(R u8 Z1204 8),Z5082,(R u8 Z1204 8),(R u8 Z1204 8)⟩,⟨(R Z2141 u44 44),Z5863,(R Z2141 u44 44),(R Z2141 u44 44)⟩,⟨Z2863,Z7280,Z2863,Z2863⟩⟩,⟨⟨(R u108 (R u68 Z609 68) 108),Z3881,(R u108 (R u68 Z609 68) 108),(R u108 (R u68 Z609 68) 108)⟩,⟨(R u27 Z1396 27),(R Z5212 u86 86),(R u27 Z1396 27),(R u27 Z1396 27)⟩,⟨(R u101 Z2316 101),(R Z6262 u104 104),(R u101 Z2316 101),(R u101 Z2316 101)⟩,⟨(R u121 Z2982 121),Z7478,(R u121 Z2982 121),(R u121 Z2982 121)⟩⟩,⟨⟨Z771,(R Z4320 u86 86),Z771,Z771⟩,⟨(R u91 Z1597 91),(R Z5430 u86 86),(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨(R u108 Z2473 108),(R Z6570 u104 104),(R u108 Z2473 108),(R u108 Z2473 108)⟩,⟨Z3262,(R Z7803 u104 104),Z3262,Z3262⟩⟩,⟨⟨(R Z933 u66 66),Z4587,(R Z933 u66 66),(R Z933 u66 66)⟩,⟨(R u37 Z1879 37),Z5698,(R u37 Z1879 37),(R u37 Z1879 37)⟩,⟨(R u52 Z2664 52),Z7113,(R u52 Z2664 52),(R u52 Z2664 52)⟩,Z3417⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3539,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1016,Z4664,Z1016,Z1016⟩,⟨(R u37 Z1910 37),Z5759,(R u37 Z1910 37),(R u37 Z1910 37)⟩,⟨(R u101 (R u85 Z2746 85) 101),(R Z7151 u104 104),(R u101 (R u85 Z2746 85) 101),(R u101 (R u85 Z2746 85) 101)⟩⟩,⟨⟨Z478,Z3747,Z478,Z478⟩,⟨(R Z1252 u72 72),Z5133,(R Z1252 u72 72),(R Z1252 u72 72)⟩,⟨(R u108 Z2198 108),Z6113,(R u108 Z2198 108),(R u108 Z2198 108)⟩,⟨(R (R Z2910 u104 104) u116 116),Z7364,(R (R Z2910 u104 104) u116 116),(R (R Z2910 u104 104) u116 116)⟩⟩,⟨⟨(R u6 Z676 6),Z4116,(R u6 Z676 6),(R u6 Z676 6)⟩,⟨(R (R Z1469 u21 21) u30 30),(R Z5315 u86 86),(R (R Z1469 u21 21) u30 30),(R (R Z1469 u21 21) u30 30)⟩,⟨Z2376,Z6340,Z2376,Z2376⟩,⟨(R u57 Z3112 57),Z7554,(R u57 Z3112 57),(R u57 Z3112 57)⟩⟩,⟨⟨(R u8 Z792 8),Z4400,(R u8 Z792 8),(R u8 Z792 8)⟩,⟨Z1649,(R Z5474 u86 86),Z1649,Z1649⟩,⟨(R u52 Z2556 52),Z6710,(R u52 Z2556 52),(R u52 Z2556 52)⟩,Z3282⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3591,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u6 Z1111 6),Z4728,(R u6 Z1111 6),(R u6 Z1111 6)⟩,⟨(R u37 Z1971 37),Z5786,(R u37 Z1971 37),(R u37 Z1971 37)⟩,⟨Z2800,Z7190,Z2800,Z2800⟩⟩,⟨⟨(R u27 Z531 27),Z3816,(R u27 Z531 27),(R u27 Z531 27)⟩,⟨(R u94 Z1344 94),Z5158,(R u94 Z1344 94),(R u94 Z1344 94)⟩,⟨(R u108 Z2260 108),Z6145,(R u108 Z2260 108),(R u108 Z2260 108)⟩,⟨(R u121 Z2938 121),Z7410,(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨(R u94 Z713 94),Z4180,(R u94 Z713 94),(R u94 Z713 94)⟩,⟨(R u94 Z1538 94),Z5376,(R u94 Z1538 94),(R u94 Z1538 94)⟩,⟨Z2414,Z6456,Z2414,Z2414⟩,⟨(R Z3183 u30 30),(R Z7662 u104 104),(R Z3183 u30 30),(R Z3183 u30 30)⟩⟩,⟨⟨Z826,Z4472,Z826,Z826⟩,⟨Z1736,(R Z5495 u86 86),Z1736,Z1736⟩,⟨Z2594,Z7058,Z2594,Z2594⟩,Z3307⟩⟩,⟨⟨⟨(R u8 Z308 8),Z3639,(R u8 Z308 8),(R u8 Z308 8)⟩,⟨Z1183,Z5057,Z1183,Z1183⟩,⟨(R u121 Z2106 121),Z5839,(R u121 Z2106 121),(R u121 Z2106 121)⟩,⟨Z2841,Z7236,Z2841,Z2841⟩⟩,⟨⟨(R (R Z591 u4 4) u44 44),Z3862,(R (R Z591 u4 4) u44 44),(R (R Z591 u4 4) u44 44)⟩,⟨(R u91 Z1383 91),Z5185,(R u91 Z1383 91),(R u91 Z1383 91)⟩,⟨Z2276,Z6194,Z2276,Z2276⟩,⟨(R u57 Z2954 57),(R Z7453 u104 104),(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨Z753,Z4268,Z753,Z753⟩,⟨(R u27 Z1566 27),Z5408,(R u27 Z1566 27),(R u27 Z1566 27)⟩,⟨Z2445,Z6536,Z2445,Z2445⟩,⟨Z3219,(R Z7745 u104 104),Z3219,Z3219⟩⟩,⟨⟨Z904,Z4540,Z904,Z904⟩,⟨Z1815,Z5555,Z1815,Z1815⟩,⟨(R u52 Z2652 52),Z7085,(R u52 Z2652 52),(R u52 Z2652 52)⟩,Z3339⟩⟩,⟨⟨⟨(R u8 (R u6 Z368 6) 8),Z3694,(R u8 (R u6 Z368 6) 8),(R u8 (R u6 Z368 6) 8)⟩,⟨Z1212,Z5086,Z1212,Z1212⟩,⟨(R u108 Z2154 108),Z5868,(R u108 Z2154 108),(R u108 Z2154 108)⟩,⟨Z2867,Z7297,Z2867,Z2867⟩⟩,⟨⟨(R Z639 u5 5),Z3886,(R Z639 u5 5),(R Z639 u5 5)⟩,⟨(R u27 Z1400 27),(R Z5216 u86 86),(R u27 Z1400 27),(R u27 Z1400 27)⟩,⟨Z2325,Z6293,Z2325,Z2325⟩,⟨(R u57 (R u27 Z3014 27) 57),Z7503,(R u57 (R u27 Z3014 27) 57),(R u57 (R u27 Z3014 27) 57)⟩⟩,⟨⟨Z775,(R Z4340 u86 86),Z775,Z775⟩,⟨(R Z1627 u30 30),(R Z5448 u86 86),(R Z1627 u30 30),(R Z1627 u30 30)⟩,⟨(R Z2485 u104 104),(R Z6606 u104 104),(R Z2485 u104 104),(R Z2485 u104 104)⟩,⟨Z3266,(R Z7809 u104 104),Z3266,Z3266⟩⟩,⟨⟨(R u27 Z941 27),Z4600,(R u27 Z941 27),(R u27 Z941 27)⟩,⟨(R u101 Z1889 101),Z5705,(R u101 Z1889 101),(R u101 Z1889 101)⟩,⟨(R u52 Z2668 52),Z7128,(R u52 Z2668 52),(R u52 Z2668 52)⟩,Z3437⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3446,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u91 Z970 91),Z4620,(R u91 Z970 91),(R u91 Z970 91)⟩,⟨(R u101 Z1895 101),Z5736,(R u101 Z1895 101),(R u101 Z1895 101)⟩,⟨(R u37 Z2703 37),Z7135,(R u37 Z2703 37),(R u37 Z2703 37)⟩⟩,⟨⟨(R u1 Z415 1),Z3713,(R u1 Z415 1),(R u1 Z415 1)⟩,⟨(R u8 Z1218 8),(R Z5096 u86 86),(R u8 Z1218 8),(R u8 Z1218 8)⟩,⟨(R u108 Z2159 108),Z5898,(R u108 Z2159 108),(R u108 Z2159 108)⟩,⟨Z2873,Z7310,Z2873,Z2873⟩⟩,⟨⟨Z647,Z4072,Z647,Z647⟩,⟨(R u91 Z1422 91),Z5281,(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨Z2345,Z6312,Z2345,Z2345⟩,⟨(R u121 (R u91 Z3041 91) 121),Z7510,(R u121 (R u91 Z3041 91) 121),(R u121 (R u91 Z3041 91) 121)⟩⟩,⟨⟨Z780,(R Z4356 u86 86),Z780,Z780⟩,⟨(R Z1632 u30 30),(R Z5460 u86 86),(R Z1632 u30 30),(R Z1632 u30 30)⟩,⟨(R u121 Z2519 121),(R Z6617 u104 104),(R u121 Z2519 121),(R u121 Z2519 121)⟩,⟨Z3271,(R Z7817 u104 104),Z3271,Z3271⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3566,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u68 Z1029 68),Z4684,(R u68 Z1029 68),(R u68 Z1029 68)⟩,⟨(R u37 (R u6 Z1915 6) 37),Z5773,(R u37 (R u6 Z1915 6) 37),(R u37 (R u6 Z1915 6) 37)⟩,⟨Z2764,Z7164,Z2764,Z2764⟩⟩,⟨⟨Z485,Z3757,Z485,Z485⟩,⟨(R u57 (R u27 Z1269 27) 57),Z5143,(R u57 (R u27 Z1269 27) 57),(R u57 (R u27 Z1269 27) 57)⟩,⟨Z2222,Z6122,Z2222,Z2222⟩,⟨(R u57 Z2924 57),(R Z7376 u104 104),(R u57 Z2924 57),(R u57 Z2924 57)⟩⟩,⟨⟨(R u6 Z686 6),Z4136,(R u6 Z686 6),(R u6 Z686 6)⟩,⟨(R u94 (R u85 Z1481 85) 94),(R Z5323 u86 86),(R u94 (R u85 Z1481 85) 94),(R u94 (R u85 Z1481 85) 94)⟩,⟨Z2381,Z6363,Z2381,Z2381⟩,⟨(R u121 Z3142 121),Z7647,(R u121 Z3142 121),(R u121 Z3142 121)⟩⟩,⟨⟨Z804,Z4428,Z804,Z804⟩,⟨(R u37 (R u1 Z1666 1) 37),(R Z5480 u86 86),(R u37 (R u1 Z1666 1) 37),(R u37 (R u1 Z1666 1) 37)⟩,⟨Z2577,Z7041,Z2577,Z2577⟩,Z3293⟩⟩,⟨⟨⟨(R u68 Z176 68),Z3613,(R u68 Z176 68),(R u68 Z176 68)⟩,⟨Z1158,(R Z4961 u86 86),Z1158,Z1158⟩,⟨(R u101 Z1996 101),Z5807,(R u101 Z1996 101),(R u101 Z1996 101)⟩,⟨(R Z2805 u86 86),Z7200,(R Z2805 u86 86),(R Z2805 u86 86)⟩⟩,⟨⟨(R u91 Z550 91),Z3830,(R u91 Z550 91),(R u91 Z550 91)⟩,⟨(R u94 Z1352 94),Z5171,(R u94 Z1352 94),(R u94 Z1352 94)⟩,⟨(R u108 Z2265 108),Z6158,(R u108 Z2265 108),(R u108 Z2265 108)⟩,⟨(R u121 Z2943 121),Z7429,(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨Z728,Z4216,Z728,Z728⟩,⟨(R u94 (R Z1548 u86 86) 94),Z5381,(R u94 (R Z1548 u86 86) 94),(R u94 (R Z1548 u86 86) 94)⟩,⟨Z2430,(R Z6462 u104 104),Z2430,Z2430⟩,⟨(R u94 Z3193 94),Z7675,(R u94 Z3193 94),(R u94 Z3193 94)⟩⟩,⟨⟨(R Z852 u21 21),Z4492,(R Z852 u21 21),(R Z852 u21 21)⟩,⟨(R Z1761 u66 66),(R Z5501 u86 86),(R Z1761 u66 66),(R Z1761 u66 66)⟩,⟨Z2632,Z7068,Z2632,Z2632⟩,Z3312⟩⟩,⟨⟨⟨(R (R Z348 u69 69) u72 72),Z3649,(R (R Z348 u69 69) u72 72),(R (R Z348 u69 69) u72 72)⟩,⟨(R u85 Z1189 85),Z5072,(R u85 Z1189 85),(R u85 Z1189 85)⟩,⟨Z2126,Z5849,Z2126,Z2126⟩,⟨Z2856,Z7259,Z2856,Z2856⟩⟩,⟨⟨(R u108 Z598 108),Z3873,(R u108 Z598 108),(R u108 Z598 108)⟩,⟨(R u91 Z1389 91),Z5190,(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨(R u37 Z2294 37),Z6209,(R u37 Z2294 37),(R u37 Z2294 37)⟩,⟨(R u121 Z2975 121),(R Z7463 u104 104),(R u121 Z2975 121),(R u121 Z2975 121)⟩⟩,⟨⟨Z759,Z4288,Z759,Z759⟩,⟨(R u91 Z1584 91),Z5415,(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨(R Z2458 u44 44),Z6552,(R Z2458 u44 44),(R Z2458 u44 44)⟩,⟨Z3239,Z7767,Z3239,Z3239⟩⟩,⟨⟨Z909,Z4560,Z909,Z909⟩,⟨(R u52 Z1824 52),Z5616,(R u52 Z1824 52),(R u52 Z1824 52)⟩,⟨(R u52 Z2657 52),Z7092,(R u52 Z2657 52),(R u52 Z2657 52)⟩,Z3376⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3465,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u91 Z979 91),Z4636,(R u91 Z979 91),(R u91 Z979 91)⟩,⟨(R u101 Z1901 101),Z5747,(R u101 Z1901 101),(R u101 Z1901 101)⟩,⟨(R u101 Z2729 101),Z7142,(R u101 Z2729 101),(R u101 Z2729 101)⟩⟩,⟨⟨(R u65 Z443 65),Z3719,(R u65 Z443 65),(R u65 Z443 65)⟩,⟨Z1234,Z5105,Z1234,Z1234⟩,⟨Z2170,Z5946,Z2170,Z2170⟩,⟨(R u52 Z2878 52),(R Z7335 u104 104),(R u52 Z2878 52),(R u52 Z2878 52)⟩⟩,⟨⟨(R Z668 u69 69),Z4088,(R Z668 u69 69),(R Z668 u69 69)⟩,⟨(R u91 Z1426 91),Z5303,(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨Z2351,(R Z6318 u104 104),Z2351,Z2351⟩,⟨(R u108 Z3090 108),Z7528,(R u108 Z3090 108),(R u108 Z3090 108)⟩⟩,⟨⟨Z784,Z4372,Z784,Z784⟩,⟨Z1640,(R Z5467 u86 86),Z1640,Z1640⟩,⟨Z2541,(R Z6622 u104 104),Z2541,Z2541⟩,Z3275⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3572,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R (R u85 (R Z1089 u69 69) 85) u86 86),Z4700,(R (R u85 (R Z1089 u69 69) 85) u86 86),(R (R u85 (R Z1089 u69 69) 85) u86 86)⟩,⟨(R (R Z1957 u70 70) u104 104),Z5778,(R (R Z1957 u70 70) u104 104),(R (R Z1957 u70 70) u104 104)⟩,⟨Z2774,Z7172,Z2774,Z2774⟩⟩,⟨⟨(R Z507 u66 66),Z3795,(R Z507 u66 66),(R Z507 u66 66)⟩,⟨(R u121 (R u91 Z1295 91) 121),Z5150,(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,⟨(R u108 Z2253 108),Z6131,(R u108 Z2253 108),(R u108 Z2253 108)⟩,⟨(R u121 Z2931 121),Z7401,(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨(R u94 Z700 94),Z4152,(R u94 Z700 94),(R u94 Z700 94)⟩,⟨(R u85 Z1493 85),Z5331,(R u85 Z1493 85),(R u85 Z1493 85)⟩,⟨Z2389,(R Z6370 u104 104),Z2389,Z2389⟩,⟨Z3158,(R Z7652 u104 104),Z3158,Z3158⟩⟩,⟨⟨Z813,Z4444,Z813,Z813⟩,⟨(R u101 (R u65 Z1703 65) 101),(R Z5488 u86 86),(R u101 (R u65 Z1703 65) 101),(R u101 (R u65 Z1703 65) 101)⟩,⟨Z2587,Z7047,Z2587,Z2587⟩,Z3298⟩⟩,⟨⟨⟨(R (R u68 (R Z190 u66 66) 68) u72 72),Z3618,(R (R u68 (R Z190 u66 66) 68) u72 72),(R (R u68 (R Z190 u66 66) 68) u72 72)⟩,⟨(R u85 Z1175 85),Z5011,(R u85 Z1175 85),(R u85 Z1175 85)⟩,⟨(R u101 Z2000 101),Z5812,(R u101 Z2000 101),(R u101 Z2000 101)⟩,⟨Z2824,Z7212,Z2824,Z2824⟩⟩,⟨⟨(R u91 Z558 91),Z3840,(R u91 Z558 91),(R u91 Z558 91)⟩,⟨(R u27 Z1372 27),Z5177,(R u27 Z1372 27),(R u27 Z1372 27)⟩,⟨(R u108 Z2269 108),Z6164,(R u108 Z2269 108),(R u108 Z2269 108)⟩,⟨(R u57 Z2947 57),Z7444,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z739,Z4236,Z739,Z739⟩,⟨(R u94 (R Z1552 u86 86) 94),Z5387,(R u94 (R Z1552 u86 86) 94),(R u94 (R Z1552 u86 86) 94)⟩,⟨Z2434,Z6472,Z2434,Z2434⟩,⟨(R u94 Z3199 94),Z7680,(R u94 Z3199 94),(R u94 Z3199 94)⟩⟩,⟨⟨(R u85 (R u65 Z868 65) 85),Z4512,(R u85 (R u65 Z868 65) 85),(R u85 (R u65 Z868 65) 85)⟩,⟨Z1773,(R Z5506 u86 86),Z1773,Z1773⟩,⟨(R Z2644 u116 116),(R Z7074 u104 104),(R Z2644 u116 116),(R Z2644 u116 116)⟩,Z3316⟩⟩,⟨⟨⟨(R u8 (R u6 Z355 6) 8),Z3666,(R u8 (R u6 Z355 6) 8),(R u8 (R u6 Z355 6) 8)⟩,⟨Z1201,Z5078,Z1201,Z1201⟩,⟨Z2137,Z5854,Z2137,Z2137⟩,⟨(R u52 Z2860 52),(R Z7270 u104 104),(R u52 Z2860 52),(R u52 Z2860 52)⟩⟩,⟨⟨(R u68 Z605 68),Z3878,(R u68 Z605 68),(R u68 Z605 68)⟩,⟨(R u91 Z1393 91),Z5198,(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨(R u101 Z2310 101),Z6254,(R u101 Z2310 101),(R u101 Z2310 101)⟩,⟨(R u121 Z2979 121),Z7474,(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨Z764,Z4304,Z764,Z764⟩,⟨(R u91 Z1591 91),(R Z5425 u86 86),(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨(R u108 Z2467 108),Z6564,(R u108 Z2467 108),(R u108 Z2467 108)⟩,⟨Z3258,(R Z7774 u104 104),Z3258,Z3258⟩⟩,⟨⟨Z924,Z4576,Z924,Z924⟩,⟨(R u108 (R u68 Z1853 68) 108),Z5677,(R u108 (R u68 Z1853 68) 108),(R u108 (R u68 Z1853 68) 108)⟩,⟨(R u52 Z2661 52),Z7109,(R u52 Z2661 52),(R u52 Z2661 52)⟩,Z3384⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3512,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z989,Z4652,Z989,Z989⟩,⟨(R u37 Z1907 37),Z5751,(R u37 Z1907 37),(R u37 Z1907 37)⟩,⟨(R u101 Z2740 101),(R Z7147 u104 104),(R u101 Z2740 101),(R u101 Z2740 101)⟩⟩,⟨⟨Z471,Z3743,Z471,Z471⟩,⟨(R Z1249 u86 86),Z5113,(R Z1249 u86 86),(R Z1249 u86 86)⟩,⟨(R Z2194 u44 44),Z6109,(R Z2194 u44 44),(R Z2194 u44 44)⟩,⟨Z2900,Z7342,Z2900,Z2900⟩⟩,⟨⟨Z672,Z4104,Z672,Z672⟩,⟨(R u91 Z1430 91),Z5309,(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨Z2367,Z6328,Z2367,Z2367⟩,⟨Z3105,(R Z7543 u104 104),Z3105,Z3105⟩⟩,⟨⟨(R u8 Z788 8),Z4388,(R u8 Z788 8),(R u8 Z788 8)⟩,⟨(R u94 Z1646 94),(R Z5471 u86 86),(R u94 Z1646 94),(R u94 Z1646 94)⟩,⟨(R u52 Z2553 52),Z6664,(R u52 Z2553 52),(R u52 Z2553 52)⟩,Z3279⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3578,(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨(R u85 (R Z1094 u69 69) 85),Z4716,(R u85 (R Z1094 u69 69) 85),(R u85 (R Z1094 u69 69) 85)⟩,⟨(R u37 Z1961 37),Z5783,(R u37 Z1961 37),(R u37 Z1961 37)⟩,⟨Z2779,(R Z7180 u104 104),Z2779,Z2779⟩⟩,⟨⟨Z512,Z3811,Z512,Z512⟩,⟨(R Z1329 u30 30),Z5154,(R Z1329 u30 30),(R Z1329 u30 30)⟩,⟨(R u108 Z2257 108),(R Z6137 u104 104),(R u108 Z2257 108),(R u108 Z2257 108)⟩,⟨(R u121 Z2935 121),Z7406,(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨(R u94 Z707 94),Z4168,(R u94 Z707 94),(R u94 Z707 94)⟩,⟨(R u94 Z1532 94),Z5359,(R u94 Z1532 94),(R u94 Z1532 94)⟩,⟨Z2406,Z6396,Z2406,Z2406⟩,⟨(R Z3180 u30 30),Z7658,(R Z3180 u30 30),(R Z3180 u30 30)⟩⟩,⟨⟨Z822,Z4460,Z822,Z822⟩,⟨Z1733,(R Z5492 u86 86),Z1733,Z1733⟩,⟨(R Z2591 u116 116),Z7053,(R Z2591 u116 116),(R Z2591 u116 116)⟩,Z3302⟩⟩,⟨⟨⟨(R u6 (R Z272 u5 5) 6),Z3633,(R u6 (R Z272 u5 5) 6),(R u6 (R Z272 u5 5) 6)⟩,⟨Z1180,Z5043,Z1180,Z1180⟩,⟨Z2032,Z5816,Z2032,Z2032⟩,⟨Z2831,Z7232,Z2831,Z2831⟩⟩,⟨⟨(R Z588 u44 44),Z3859,(R Z588 u44 44),(R Z588 u44 44)⟩,⟨(R u91 Z1380 91),Z5181,(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨(R u108 Z2273 108),Z6176,(R u108 Z2273 108),(R u108 Z2273 108)⟩,⟨(R u57 Z2951 57),Z7450,(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨Z749,Z4252,Z749,Z749⟩,⟨(R u27 Z1560 27),Z5403,(R u27 Z1560 27),(R u27 Z1560 27)⟩,⟨Z2439,Z6484,Z2439,Z2439⟩,⟨(R u94 Z3204 94),(R Z7733 u104 104),(R u94 Z3204 94),(R u94 Z3204 94)⟩⟩,⟨⟨Z896,Z4528,Z896,Z896⟩,⟨Z1812,Z5529,Z1812,Z1812⟩,⟨(R u52 Z2649 52),Z7080,(R u52 Z2649 52),(R u52 Z2649 52)⟩,Z3326⟩⟩,⟨⟨⟨(R u8 Z362 8),Z3690,(R u8 Z362 8),(R u8 Z362 8)⟩,⟨(R u8 Z1207 8),Z5083,(R u8 Z1207 8),(R u8 Z1207 8)⟩,⟨(R u108 Z2144 108),Z5864,(R u108 Z2144 108),(R u108 Z2144 108)⟩,⟨(R u52 Z2864 52),Z7292,(R u52 Z2864 52),(R u52 Z2864 52)⟩⟩,⟨⟨(R u108 (R u68 Z611 68) 108),Z3882,(R u108 (R u68 Z611 68) 108),(R u108 (R u68 Z611 68) 108)⟩,⟨(R u27 Z1397 27),(R Z5213 u86 86),(R u27 Z1397 27),(R u27 Z1397 27)⟩,⟨(R u101 Z2317 101),(R Z6264 u104 104),(R u101 Z2317 101),(R u101 Z2317 101)⟩,⟨Z2998,Z7482,Z2998,Z2998⟩⟩,⟨⟨Z772,(R Z4324 u86 86),Z772,Z772⟩,⟨(R u91 Z1598 91),(R Z5439 u86 86),(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨(R u108 Z2474 108),(R Z6572 u104 104),(R u108 Z2474 108),(R u108 Z2474 108)⟩,⟨Z3263,(R Z7805 u104 104),Z3263,Z3263⟩⟩,⟨⟨(R (R Z934 u66 66) u86 86),Z4588,(R (R Z934 u66 66) u86 86),(R (R Z934 u66 66) u86 86)⟩,⟨(R u37 Z1880 37),Z5699,(R u37 Z1880 37),(R u37 Z1880 37)⟩,⟨(R u52 Z2665 52),Z7115,(R u52 Z2665 52),(R u52 Z2665 52)⟩,Z3432⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u69 69),Z3540,(R (R (R u65 Z34 65) u66 66) u69 69),(R (R (R u65 Z34 65) u66 66) u69 69)⟩,⟨(R u68 Z1018 68),Z4668,(R u68 Z1018 68),(R u68 Z1018 68)⟩,⟨(R u37 Z1911 37),Z5760,(R u37 Z1911 37),(R u37 Z1911 37)⟩,⟨Z2753,Z7158,Z2753,Z2753⟩⟩,⟨⟨Z480,Z3749,Z480,Z480⟩,⟨(R (R Z1253 u72 72) u86 86),Z5134,(R (R Z1253 u72 72) u86 86),(R (R Z1253 u72 72) u86 86)⟩,⟨(R u108 Z2200 108),Z6114,(R u108 Z2200 108),(R u108 Z2200 108)⟩,⟨(R (R Z2911 u104 104) u116 116),(R Z7371 u104 104),(R (R Z2911 u104 104) u116 116),(R (R Z2911 u104 104) u116 116)⟩⟩,⟨⟨Z678,Z4120,Z678,Z678⟩,⟨(R Z1470 u30 30),(R Z5317 u86 86),(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨Z2377,Z6341,Z2377,Z2377⟩,⟨(R u57 Z3118 57),Z7566,(R u57 Z3118 57),(R u57 Z3118 57)⟩⟩,⟨⟨(R u8 Z794 8),Z4404,(R u8 Z794 8),(R u8 Z794 8)⟩,⟨Z1651,(R Z5475 u86 86),Z1651,Z1651⟩,⟨(R u52 Z2557 52),Z6712,(R u52 Z2557 52),(R u52 Z2557 52)⟩,Z3283⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3593,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u6 Z1114 6),Z4732,(R u6 Z1114 6),(R u6 Z1114 6)⟩,⟨(R u37 Z1972 37),Z5788,(R u37 Z1972 37),(R u37 Z1972 37)⟩,⟨(R Z2801 u86 86),Z7192,(R Z2801 u86 86),(R Z2801 u86 86)⟩⟩,⟨⟨(R u91 Z541 91),Z3817,(R u91 Z541 91),(R u91 Z541 91)⟩,⟨(R u94 Z1345 94),Z5159,(R u94 Z1345 94),(R u94 Z1345 94)⟩,⟨(R u108 Z2261 108),Z6146,(R u108 Z2261 108),(R u108 Z2261 108)⟩,⟨(R u121 Z2939 121),Z7424,(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨(R u94 Z716 94),Z4184,(R u94 Z716 94),(R u94 Z716 94)⟩,⟨(R u94 Z1539 94),Z5377,(R u94 Z1539 94),(R u94 Z1539 94)⟩,⟨Z2416,Z6457,Z2416,Z2416⟩,⟨(R Z3184 u30 30),(R Z7664 u104 104),(R Z3184 u30 30),(R Z3184 u30 30)⟩⟩,⟨⟨(R Z827 u72 72),Z4476,(R Z827 u72 72),(R Z827 u72 72)⟩,⟨Z1737,(R Z5496 u86 86),Z1737,Z1737⟩,⟨(R u52 Z2597 52),(R Z7060 u104 104),(R u52 Z2597 52),(R u52 Z2597 52)⟩,Z3308⟩⟩,⟨⟨⟨(R Z326 u5 5),Z3641,(R Z326 u5 5),(R Z326 u5 5)⟩,⟨Z1184,Z5063,Z1184,Z1184⟩,⟨Z2112,Z5841,Z2112,Z2112⟩,⟨Z2850,Z7237,Z2850,Z2850⟩⟩,⟨⟨Z592,Z3863,Z592,Z592⟩,⟨(R u91 Z1384 91),Z5186,(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨(R u37 Z2278 37),Z6196,(R u37 Z2278 37),(R u37 Z2278 37)⟩,⟨(R u57 Z2955 57),Z7455,(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨Z754,Z4272,Z754,Z754⟩,⟨(R u27 Z1570 27),Z5409,(R u27 Z1570 27),(R u27 Z1570 27)⟩,⟨Z2449,(R Z6537 u104 104),Z2449,Z2449⟩,⟨Z3231,(R Z7746 u104 104),Z3231,Z3231⟩⟩,⟨⟨Z905,Z4544,Z905,Z905⟩,⟨Z1817,Z5556,Z1817,Z1817⟩,⟨(R u52 Z2653 52),Z7086,(R u52 Z2653 52),(R u52 Z2653 52)⟩,Z3341⟩⟩,⟨⟨⟨(R u8 (R u6 Z369 6) 8),Z3706,(R u8 (R u6 Z369 6) 8),(R u8 (R u6 Z369 6) 8)⟩,⟨(R u8 Z1213 8),Z5087,(R u8 Z1213 8),(R u8 Z1213 8)⟩,⟨(R u108 Z2155 108),Z5869,(R u108 Z2155 108),(R u108 Z2155 108)⟩,⟨Z2868,Z7298,Z2868,Z2868⟩⟩,⟨⟨(R Z640 u5 5),Z4052,(R Z640 u5 5),(R Z640 u5 5)⟩,⟨(R u27 Z1401 27),(R Z5219 u86 86),(R u27 Z1401 27),(R u27 Z1401 27)⟩,⟨Z2329,Z6301,Z2329,Z2329⟩,⟨(R u57 (R u27 Z3015 27) 57),(R Z7504 u104 104),(R u57 (R u27 Z3015 27) 57),(R u57 (R u27 Z3015 27) 57)⟩⟩,⟨⟨Z776,(R Z4344 u86 86),Z776,Z776⟩,⟨(R Z1628 u30 30),(R Z5450 u86 86),(R Z1628 u30 30),(R Z1628 u30 30)⟩,⟨Z2488,(R Z6608 u104 104),Z2488,Z2488⟩,⟨Z3267,(R Z7810 u104 104),Z3267,Z3267⟩⟩,⟨⟨(R u27 Z945 27),Z4604,(R u27 Z945 27),(R u27 Z945 27)⟩,⟨(R u101 Z1890 101),Z5713,(R u101 Z1890 101),(R u101 Z1890 101)⟩,⟨(R u52 Z2670 52),(R Z7129 u104 104),(R u52 Z2670 52),(R u52 Z2670 52)⟩,Z3439⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3447,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u91 Z971 91),Z4624,(R u91 Z971 91),(R u91 Z971 91)⟩,⟨(R u101 Z1896 101),Z5737,(R u101 Z1896 101),(R u101 Z1896 101)⟩,⟨(R u37 Z2712 37),Z7136,(R u37 Z2712 37),(R u37 Z2712 37)⟩⟩,⟨⟨(R u65 Z434 65),Z3715,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u8 Z1221 8),(R Z5098 u86 86),(R u8 Z1221 8),(R u8 Z1221 8)⟩,⟨Z2161,Z5918,Z2161,Z2161⟩,⟨Z2874,(R Z7312 u104 104),Z2874,Z2874⟩⟩,⟨⟨Z656,Z4076,Z656,Z656⟩,⟨(R u91 Z1423 91),Z5282,(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨Z2346,Z6313,Z2346,Z2346⟩,⟨Z3052,(R Z7523 u104 104),Z3052,Z3052⟩⟩,⟨⟨Z781,(R Z4360 u86 86),Z781,Z781⟩,⟨(R u94 Z1634 94),(R Z5464 u86 86),(R u94 Z1634 94),(R u94 Z1634 94)⟩,⟨(R u121 Z2523 121),(R Z6618 u104 104),(R u121 Z2523 121),(R u121 Z2523 121)⟩,⟨Z3272,Z7836,Z3272,Z3272⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3568,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u68 Z1032 68),Z4688,(R u68 Z1032 68),(R u68 Z1032 68)⟩,⟨(R u101 Z1936 101),Z5774,(R u101 Z1936 101),(R u101 Z1936 101)⟩,⟨Z2766,Z7165,Z2766,Z2766⟩⟩,⟨⟨Z488,Z3758,Z488,Z488⟩,⟨(R u57 (R u27 Z1270 27) 57),Z5144,(R u57 (R u27 Z1270 27) 57),(R u57 (R u27 Z1270 27) 57)⟩,⟨(R u108 Z2250 108),Z6124,(R u108 Z2250 108),(R u108 Z2250 108)⟩,⟨(R u57 Z2928 57),Z7385,(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨(R u6 Z689 6),Z4140,(R u6 Z689 6),(R u6 Z689 6)⟩,⟨(R u94 (R u85 Z1482 85) 94),(R Z5324 u86 86),(R u94 (R u85 Z1482 85) 94),(R u94 (R u85 Z1482 85) 94)⟩,⟨Z2382,Z6364,Z2382,Z2382⟩,⟨(R u121 Z3143 121),Z7649,(R u121 Z3143 121),(R u121 Z3143 121)⟩⟩,⟨⟨Z807,Z4432,Z807,Z807⟩,⟨(R u37 (R u1 Z1672 1) 37),(R Z5481 u86 86),(R u37 (R u1 Z1672 1) 37),(R u37 (R u1 Z1672 1) 37)⟩,⟨Z2584,Z7043,Z2584,Z2584⟩,Z3294⟩⟩,⟨⟨⟨(R u68 Z187 68),Z3614,(R u68 Z187 68),(R u68 Z187 68)⟩,⟨(R Z1169 u21 21),(R Z4962 u86 86),(R Z1169 u21 21),(R Z1169 u21 21)⟩,⟨(R u101 Z1997 101),Z5808,(R u101 Z1997 101),(R u101 Z1997 101)⟩,⟨Z2806,Z7203,Z2806,Z2806⟩⟩,⟨⟨(R u91 Z554 91),Z3833,(R u91 Z554 91),(R u91 Z554 91)⟩,⟨Z1357,Z5172,Z1357,Z1357⟩,⟨(R u108 Z2266 108),Z6160,(R u108 Z2266 108),(R u108 Z2266 108)⟩,⟨(R u121 Z2944 121),Z7431,(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨Z733,Z4220,Z733,Z733⟩,⟨(R u94 Z1549 94),Z5383,(R u94 Z1549 94),(R u94 Z1549 94)⟩,⟨Z2431,(R Z6463 u104 104),Z2431,Z2431⟩,⟨(R u94 Z3194 94),Z7676,(R u94 Z3194 94),(R u94 Z3194 94)⟩⟩,⟨⟨(R u65 Z859 65),Z4500,(R u65 Z859 65),(R u65 Z859 65)⟩,⟨(R Z1762 u66 66),(R Z5503 u86 86),(R Z1762 u66 66),(R Z1762 u66 66)⟩,⟨Z2639,Z7070,Z2639,Z2639⟩,Z3313⟩⟩,⟨⟨⟨(R (R Z349 u69 69) u72 72),Z3651,(R (R Z349 u69 69) u72 72),(R (R Z349 u69 69) u72 72)⟩,⟨(R u85 Z1190 85),(R Z5073 u86 86),(R u85 Z1190 85),(R u85 Z1190 85)⟩,⟨Z2134,Z5850,Z2134,Z2134⟩,⟨Z2857,(R Z7266 u104 104),Z2857,Z2857⟩⟩,⟨⟨(R u108 (R u68 Z600 68) 108),Z3874,(R u108 (R u68 Z600 68) 108),(R u108 (R u68 Z600 68) 108)⟩,⟨(R u91 Z1390 91),Z5191,(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨(R u37 Z2296 37),Z6211,(R u37 Z2296 37),(R u37 Z2296 37)⟩,⟨(R u121 Z2976 121),(R Z7465 u104 104),(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩,⟨⟨Z760,Z4292,Z760,Z760⟩,⟨(R u91 Z1585 91),Z5416,(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨(R Z2461 u44 44),Z6558,(R Z2461 u44 44),(R Z2461 u44 44)⟩,⟨Z3240,(R Z7770 u104 104),Z3240,Z3240⟩⟩,⟨⟨Z911,Z4564,Z911,Z911⟩,⟨(R u52 Z1830 52),Z5649,(R u52 Z1830 52),(R u52 Z1830 52)⟩,⟨(R u52 Z2658 52),Z7093,(R u52 Z2658 52),(R u52 Z2658 52)⟩,Z3378⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3483,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨(R u91 Z980 91),Z4640,(R u91 Z980 91),(R u91 Z980 91)⟩,⟨(R u101 (R Z1904 u69 69) 101),Z5748,(R u101 (R Z1904 u69 69) 101),(R u101 (R Z1904 u69 69) 101)⟩,⟨(R u101 Z2732 101),Z7143,(R u101 Z2732 101),(R u101 Z2732 101)⟩⟩,⟨⟨(R u65 Z447 65),Z3722,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1236,Z5109,Z1236,Z1236⟩,⟨Z2181,Z5950,Z2181,Z2181⟩,⟨Z2887,Z7337,Z2887,Z2887⟩⟩,⟨⟨(R Z669 u69 69),Z4092,(R Z669 u69 69),(R Z669 u69 69)⟩,⟨(R u91 Z1427 91),Z5305,(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨Z2353,(R Z6319 u104 104),Z2353,Z2353⟩,⟨(R u108 Z3094 108),(R Z7531 u104 104),(R u108 Z3094 108),(R u108 Z3094 108)⟩⟩,⟨⟨(R u8 Z785 8),Z4376,(R u8 Z785 8),(R u8 Z785 8)⟩,⟨Z1642,(R Z5468 u86 86),Z1642,Z1642⟩,⟨(R u52 Z2542 52),(R Z6624 u104 104),(R u52 Z2542 52),(R u52 Z2542 52)⟩,Z3276⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3574,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R (R u85 (R Z1091 u69 69) 85) u86 86),Z4704,(R (R u85 (R Z1091 u69 69) 85) u86 86),(R (R u85 (R Z1091 u69 69) 85) u86 86)⟩,⟨Z1958,Z5779,Z1958,Z1958⟩,⟨Z2775,Z7173,Z2775,Z2775⟩⟩,⟨⟨(R Z509 u66 66),Z3799,(R Z509 u66 66),(R Z509 u66 66)⟩,⟨(R u121 (R u91 Z1296 91) 121),Z5151,(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,⟨(R u108 Z2254 108),Z6132,(R u108 Z2254 108),(R u108 Z2254 108)⟩,⟨(R u121 Z2932 121),Z7402,(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨Z701,Z4156,Z701,Z701⟩,⟨(R u94 Z1527 94),Z5338,(R u94 Z1527 94),(R u94 Z1527 94)⟩,⟨Z2392,(R Z6372 u104 104),Z2392,Z2392⟩,⟨Z3160,Z7654,Z3160,Z3160⟩⟩,⟨⟨Z815,Z4448,Z815,Z815⟩,⟨(R u101 (R u65 Z1704 65) 101),(R Z5489 u86 86),(R u101 (R u65 Z1704 65) 101),(R u101 (R u65 Z1704 65) 101)⟩,⟨(R Z2588 u116 116),Z7050,(R Z2588 u116 116),(R Z2588 u116 116)⟩,Z3299⟩⟩,⟨⟨⟨(R u68 (R Z191 u66 66) 68),Z3619,(R u68 (R Z191 u66 66) 68),(R u68 (R Z191 u66 66) 68)⟩,⟨(R u85 Z1176 85),Z5020,(R u85 Z1176 85),(R u85 Z1176 85)⟩,⟨(R Z2009 u104 104),Z5813,(R Z2009 u104 104),(R Z2009 u104 104)⟩,⟨Z2827,Z7228,Z2827,Z2827⟩⟩,⟨⟨Z560,Z3841,Z560,Z560⟩,⟨(R u27 Z1377 27),Z5178,(R u27 Z1377 27),(R u27 Z1377 27)⟩,⟨(R u108 Z2270 108),Z6165,(R u108 Z2270 108),(R u108 Z2270 108)⟩,⟨(R u57 Z2948 57),(R Z7445 u104 104),(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨Z740,Z4240,Z740,Z740⟩,⟨(R u27 Z1554 27),Z5388,(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨Z2435,Z6473,Z2435,Z2435⟩,⟨(R u94 Z3200 94),Z7681,(R u94 Z3200 94),(R u94 Z3200 94)⟩⟩,⟨⟨(R u85 (R u65 Z875 65) 85),Z4516,(R u85 (R u65 Z875 65) 85),(R u85 (R u65 Z875 65) 85)⟩,⟨Z1786,(R Z5507 u86 86),Z1786,Z1786⟩,⟨(R Z2645 u116 116),Z7076,(R Z2645 u116 116),(R Z2645 u116 116)⟩,Z3317⟩⟩,⟨⟨⟨(R u8 (R u6 Z356 6) 8),Z3668,(R u8 (R u6 Z356 6) 8),(R u8 (R u6 Z356 6) 8)⟩,⟨Z1202,Z5079,Z1202,Z1202⟩,⟨(R Z2138 u44 44),Z5857,(R Z2138 u44 44),(R Z2138 u44 44)⟩,⟨Z2861,(R Z7271 u104 104),Z2861,Z2861⟩⟩,⟨⟨(R u108 (R u68 Z606 68) 108),Z3879,(R u108 (R u68 Z606 68) 108),(R u108 (R u68 Z606 68) 108)⟩,⟨Z1394,Z5204,Z1394,Z1394⟩,⟨(R u101 Z2311 101),Z6256,(R u101 Z2311 101),(R u101 Z2311 101)⟩,⟨(R u121 Z2980 121),Z7476,(R u121 Z2980 121),(R u121 Z2980 121)⟩⟩,⟨⟨Z765,Z4308,Z765,Z765⟩,⟨(R u91 Z1592 91),(R Z5427 u86 86),(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨(R u108 Z2468 108),Z6568,(R u108 Z2468 108),(R u108 Z2468 108)⟩,⟨Z3259,(R Z7775 u104 104),Z3259,Z3259⟩⟩,⟨⟨(R (R Z930 u66 66) u86 86),Z4580,(R (R Z930 u66 66) u86 86),(R (R Z930 u66 66) u86 86)⟩,⟨(R u108 (R u68 Z1859 68) 108),Z5678,(R u108 (R u68 Z1859 68) 108),(R u108 (R u68 Z1859 68) 108)⟩,⟨(R u52 Z2662 52),(R Z7110 u104 104),(R u52 Z2662 52),(R u52 Z2662 52)⟩,Z3390⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3530,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u52 Z1002 52),Z4656,(R u52 Z1002 52),(R u52 Z1002 52)⟩,⟨(R u37 Z1908 37),Z5752,(R u37 Z1908 37),(R u37 Z1908 37)⟩,⟨(R u101 (R u85 Z2742 85) 101),(R Z7149 u104 104),(R u101 (R u85 Z2742 85) 101),(R u101 (R u85 Z2742 85) 101)⟩⟩,⟨⟨Z472,Z3745,Z472,Z472⟩,⟨(R (R Z1250 u72 72) u86 86),Z5116,(R (R Z1250 u72 72) u86 86),(R (R Z1250 u72 72) u86 86)⟩,⟨(R Z2195 u44 44),Z6110,(R Z2195 u44 44),(R Z2195 u44 44)⟩,⟨(R (R Z2906 u104 104) u116 116),(R Z7354 u104 104),(R (R Z2906 u104 104) u116 116),(R (R Z2906 u104 104) u116 116)⟩⟩,⟨⟨(R u6 Z673 6),Z4108,(R u6 Z673 6),(R u6 Z673 6)⟩,⟨Z1446,Z5312,Z1446,Z1446⟩,⟨Z2368,Z6329,Z2368,Z2368⟩,⟨(R u57 Z3106 57),(R Z7544 u104 104),(R u57 Z3106 57),(R u57 Z3106 57)⟩⟩,⟨⟨Z789,Z4392,Z789,Z789⟩,⟨(R u94 Z1647 94),(R Z5472 u86 86),(R u94 Z1647 94),(R u94 Z1647 94)⟩,⟨(R u52 Z2554 52),Z6680,(R u52 Z2554 52),(R u52 Z2554 52)⟩,Z3280⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3579,(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨(R u6 Z1107 6),Z4720,(R u6 Z1107 6),(R u6 Z1107 6)⟩,⟨(R u37 Z1969 37),Z5784,(R u37 Z1969 37),(R u37 Z1969 37)⟩,⟨Z2781,Z7182,Z2781,Z2781⟩⟩,⟨⟨(R u27 Z518 27),Z3813,(R u27 Z518 27),(R u27 Z518 27)⟩,⟨(R Z1330 u30 30),Z5155,(R Z1330 u30 30),(R Z1330 u30 30)⟩,⟨(R u108 Z2258 108),(R Z6138 u104 104),(R u108 Z2258 108),(R u108 Z2258 108)⟩,⟨(R u121 Z2936 121),Z7408,(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨(R u94 Z709 94),Z4172,(R u94 Z709 94),(R u94 Z709 94)⟩,⟨(R u94 Z1533 94),Z5360,(R u94 Z1533 94),(R u94 Z1533 94)⟩,⟨Z2408,Z6400,Z2408,Z2408⟩,⟨(R Z3181 u30 30),Z7659,(R Z3181 u30 30),(R Z3181 u30 30)⟩⟩,⟨⟨(R Z824 u72 72),Z4464,(R Z824 u72 72),(R Z824 u72 72)⟩,⟨Z1734,(R Z5493 u86 86),Z1734,Z1734⟩,⟨Z2592,Z7054,Z2592,Z2592⟩,Z3303⟩⟩,⟨⟨⟨Z300,Z3635,Z300,Z300⟩,⟨Z1181,Z5047,Z1181,Z1181⟩,⟨(R u57 Z2067 57),Z5828,(R u57 Z2067 57),(R u57 Z2067 57)⟩,⟨Z2837,Z7233,Z2837,Z2837⟩⟩,⟨⟨(R (R Z589 u4 4) u44 44),Z3860,(R (R Z589 u4 4) u44 44),(R (R Z589 u4 4) u44 44)⟩,⟨(R u91 Z1381 91),Z5183,(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨(R u108 Z2274 108),Z6180,(R u108 Z2274 108),(R u108 Z2274 108)⟩,⟨(R u57 Z2952 57),Z7451,(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨Z751,(R Z4256 u86 86),Z751,Z751⟩,⟨(R u27 Z1564 27),Z5404,(R u27 Z1564 27),(R u27 Z1564 27)⟩,⟨Z2443,Z6486,Z2443,Z2443⟩,⟨Z3205,(R Z7742 u104 104),Z3205,Z3205⟩⟩,⟨⟨Z898,Z4532,Z898,Z898⟩,⟨Z1813,Z5538,Z1813,Z1813⟩,⟨(R u52 Z2650 52),Z7081,(R u52 Z2650 52),(R u52 Z2650 52)⟩,Z3327⟩⟩,⟨⟨⟨(R u8 Z363 8),Z3691,(R u8 Z363 8),(R u8 Z363 8)⟩,⟨(R u8 Z1209 8),Z5084,(R u8 Z1209 8),(R u8 Z1209 8)⟩,⟨(R u108 Z2145 108),Z5865,(R u108 Z2145 108),(R u108 Z2145 108)⟩,⟨(R u52 Z2865 52),Z7293,(R u52 Z2865 52),(R u52 Z2865 52)⟩⟩,⟨⟨Z618,Z3883,Z618,Z618⟩,⟨(R u27 Z1398 27),(R Z5214 u86 86),(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨(R u101 Z2320 101),Z6272,(R u101 Z2320 101),(R u101 Z2320 101)⟩,⟨(R u57 (R u27 Z3003 27) 57),Z7486,(R u57 (R u27 Z3003 27) 57),(R u57 (R u27 Z3003 27) 57)⟩⟩,⟨⟨Z773,(R Z4328 u86 86),Z773,Z773⟩,⟨Z1606,(R Z5444 u86 86),Z1606,Z1606⟩,⟨Z2477,Z6592,Z2477,Z2477⟩,⟨Z3264,(R Z7806 u104 104),Z3264,Z3264⟩⟩,⟨⟨(R (R Z935 u66 66) u86 86),Z4592,(R (R Z935 u66 66) u86 86),(R (R Z935 u66 66) u86 86)⟩,⟨(R u37 Z1885 37),Z5702,(R u37 Z1885 37),(R u37 Z1885 37)⟩,⟨(R u52 Z2666 52),Z7116,(R u52 Z2666 52),(R u52 Z2666 52)⟩,Z3433⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z3550,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨(R u68 Z1021 68),Z4672,(R u68 Z1021 68),(R u68 Z1021 68)⟩,⟨(R u37 (R u6 Z1912 6) 37),Z5767,(R u37 (R u6 Z1912 6) 37),(R u37 (R u6 Z1912 6) 37)⟩,⟨Z2758,Z7160,Z2758,Z2758⟩⟩,⟨⟨Z481,Z3750,Z481,Z481⟩,⟨Z1254,Z5135,Z1254,Z1254⟩,⟨(R u108 Z2201 108),Z6115,(R u108 Z2201 108),(R u108 Z2201 108)⟩,⟨(R u57 Z2915 57),(R Z7372 u104 104),(R u57 Z2915 57),(R u57 Z2915 57)⟩⟩,⟨⟨(R u6 Z680 6),Z4124,(R u6 Z680 6),(R u6 Z680 6)⟩,⟨(R u94 (R u85 Z1475 85) 94),(R Z5318 u86 86),(R u94 (R u85 Z1475 85) 94),(R u94 (R u85 Z1475 85) 94)⟩,⟨Z2378,Z6344,Z2378,Z2378⟩,⟨(R u57 Z3123 57),Z7643,(R u57 Z3123 57),(R u57 Z3123 57)⟩⟩,⟨⟨(R u8 Z795 8),Z4412,(R u8 Z795 8),(R u8 Z795 8)⟩,⟨Z1652,(R Z5477 u86 86),Z1652,Z1652⟩,⟨Z2560,Z7037,Z2560,Z2560⟩,Z3284⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3594,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R (R Z1117 u21 21) u30 30),Z4910,(R (R Z1117 u21 21) u30 30),(R (R Z1117 u21 21) u30 30)⟩,⟨(R u37 Z1973 37),Z5796,(R u37 Z1973 37),(R u37 Z1973 37)⟩,⟨(R Z2802 u86 86),Z7193,(R Z2802 u86 86),(R Z2802 u86 86)⟩⟩,⟨⟨(R u91 Z544 91),Z3818,(R u91 Z544 91),(R u91 Z544 91)⟩,⟨Z1347,Z5162,Z1347,Z1347⟩,⟨(R u108 Z2262 108),Z6148,(R u108 Z2262 108),(R u108 Z2262 108)⟩,⟨(R u121 Z2940 121),Z7425,(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨(R Z719 u70 70),Z4188,(R Z719 u70 70),(R Z719 u70 70)⟩,⟨(R u94 Z1542 94),Z5378,(R u94 Z1542 94),(R u94 Z1542 94)⟩,⟨Z2418,Z6458,Z2418,Z2418⟩,⟨Z3186,(R Z7665 u104 104),Z3186,Z3186⟩⟩,⟨⟨(R Z828 u72 72),Z4480,(R Z828 u72 72),(R Z828 u72 72)⟩,⟨Z1755,(R Z5497 u86 86),Z1755,Z1755⟩,⟨(R u52 Z2598 52),Z7062,(R u52 Z2598 52),(R u52 Z2598 52)⟩,Z3309⟩⟩,⟨⟨⟨Z345,Z3642,Z345,Z345⟩,⟨(R u85 Z1186 85),Z5065,(R u85 Z1186 85),(R u85 Z1186 85)⟩,⟨Z2117,Z5843,Z2117,Z2117⟩,⟨Z2853,(R Z7249 u104 104),Z2853,Z2853⟩⟩,⟨⟨(R u68 Z593 68),Z3864,(R u68 Z593 68),(R u68 Z593 68)⟩,⟨(R u91 Z1385 91),Z5187,(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨(R u37 Z2285 37),(R Z6201 u104 104),(R u37 Z2285 37),(R u37 Z2285 37)⟩,⟨(R u57 Z2956 57),Z7458,(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨Z755,Z4276,Z755,Z755⟩,⟨(R u27 Z1571 27),Z5412,(R u27 Z1571 27),(R u27 Z1571 27)⟩,⟨Z2450,(R Z6538 u104 104),Z2450,Z2450⟩,⟨Z3232,(R Z7747 u104 104),Z3232,Z3232⟩⟩,⟨⟨Z906,Z4548,Z906,Z906⟩,⟨Z1818,Z5582,Z1818,Z1818⟩,⟨(R u52 Z2654 52),(R Z7087 u104 104),(R u52 Z2654 52),(R u52 Z2654 52)⟩,Z3372⟩⟩,⟨⟨⟨(R u8 Z373 8),Z3707,(R u8 Z373 8),(R u8 Z373 8)⟩,⟨Z1214,(R Z5092 u86 86),Z1214,Z1214⟩,⟨(R u108 Z2156 108),Z5870,(R u108 Z2156 108),(R u108 Z2156 108)⟩,⟨(R u52 Z2870 52),(R Z7299 u104 104),(R u52 Z2870 52),(R u52 Z2870 52)⟩⟩,⟨⟨(R Z642 u5 5),Z4056,(R Z642 u5 5),(R Z642 u5 5)⟩,⟨(R u27 Z1403 27),(R Z5221 u86 86),(R u27 Z1403 27),(R u27 Z1403 27)⟩,⟨Z2332,Z6302,Z2332,Z2332⟩,⟨(R u121 (R u91 Z3029 91) 121),Z7506,(R u121 (R u91 Z3029 91) 121),(R u121 (R u91 Z3029 91) 121)⟩⟩,⟨⟨Z777,(R Z4348 u86 86),Z777,Z777⟩,⟨(R Z1629 u30 30),(R Z5451 u86 86),(R Z1629 u30 30),(R Z1629 u30 30)⟩,⟨(R u57 Z2490 57),(R Z6609 u104 104),(R u57 Z2490 57),(R u57 Z2490 57)⟩,⟨Z3268,(R Z7811 u104 104),Z3268,Z3268⟩⟩,⟨⟨(R u27 Z954 27),Z4608,(R u27 Z954 27),(R u27 Z954 27)⟩,⟨(R u101 Z1891 101),Z5716,(R u101 Z1891 101),(R u101 Z1891 101)⟩,⟨(R u52 Z2672 52),Z7131,(R u52 Z2672 52),(R u52 Z2672 52)⟩,Z3441⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z3449,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨(R u91 Z973 91),Z4628,(R u91 Z973 91),(R u91 Z973 91)⟩,⟨(R u101 Z1898 101),Z5739,(R u101 Z1898 101),(R u101 Z1898 101)⟩,⟨(R u37 Z2714 37),(R Z7137 u104 104),(R u37 Z2714 37),(R u37 Z2714 37)⟩⟩,⟨⟨(R u65 Z437 65),Z3716,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1223,(R Z5099 u86 86),Z1223,Z1223⟩,⟨Z2162,(R Z5922 u104 104),Z2162,Z2162⟩,⟨(R u52 Z2876 52),Z7333,(R u52 Z2876 52),(R u52 Z2876 52)⟩⟩,⟨⟨(R Z665 u69 69),Z4080,(R Z665 u69 69),(R Z665 u69 69)⟩,⟨(R u91 Z1424 91),Z5283,(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨Z2348,Z6316,Z2348,Z2348⟩,⟨(R u52 Z3070 52),Z7525,(R u52 Z3070 52),(R u52 Z3070 52)⟩⟩,⟨⟨(R u8 Z782 8),(R Z4364 u86 86),(R u8 Z782 8),(R u8 Z782 8)⟩,⟨(R u94 Z1635 94),(R Z5465 u86 86),(R u94 Z1635 94),(R u94 Z1635 94)⟩,⟨(R u121 Z2529 121),(R Z6620 u104 104),(R u121 Z2529 121),(R u121 Z2529 121)⟩,⟨Z3273,Z7848,Z3273,Z3273⟩⟩⟩,⟨⟨⟨Z88,Z3569,Z88,Z88⟩,⟨(R Z1037 u116 116),Z4692,(R Z1037 u116 116),(R Z1037 u116 116)⟩,⟨(R u101 Z1937 101),Z5775,(R u101 Z1937 101),(R u101 Z1937 101)⟩,⟨Z2768,Z7166,Z2768,Z2768⟩⟩,⟨⟨Z501,Z3762,Z501,Z501⟩,⟨(R u121 (R u91 Z1284 91) 121),Z5148,(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,⟨(R u108 Z2251 108),Z6129,(R u108 Z2251 108),(R u108 Z2251 108)⟩,⟨(R u57 Z2929 57),Z7397,(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨(R Z694 u30 30),Z4144,(R Z694 u30 30),(R Z694 u30 30)⟩,⟨(R u94 Z1483 94),(R Z5325 u86 86),(R u94 Z1483 94),(R u94 Z1483 94)⟩,⟨Z2383,Z6368,Z2383,Z2383⟩,⟨(R u121 Z3144 121),Z7650,(R u121 Z3144 121),(R u121 Z3144 121)⟩⟩,⟨⟨Z809,Z4436,Z809,Z809⟩,⟨(R u101 (R u65 Z1692 65) 101),(R Z5485 u86 86),(R u101 (R u65 Z1692 65) 101),(R u101 (R u65 Z1692 65) 101)⟩,⟨Z2585,Z7044,Z2585,Z2585⟩,Z3295⟩⟩,⟨⟨⟨(R (R u68 (R Z188 u66 66) 68) u72 72),Z3615,(R (R u68 (R Z188 u66 66) 68) u72 72),(R (R u68 (R Z188 u66 66) 68) u72 72)⟩,⟨(R Z1170 u21 21),Z4980,(R Z1170 u21 21),(R Z1170 u21 21)⟩,⟨(R u101 Z1998 101),Z5809,(R u101 Z1998 101),(R u101 Z1998 101)⟩,⟨Z2811,Z7205,Z2811,Z2811⟩⟩,⟨⟨(R u91 Z555 91),Z3835,(R u91 Z555 91),(R u91 Z555 91)⟩,⟨(R u27 Z1363 27),Z5173,(R u27 Z1363 27),(R u27 Z1363 27)⟩,⟨(R u108 Z2267 108),Z6161,(R u108 Z2267 108),(R u108 Z2267 108)⟩,⟨(R u121 Z2945 121),Z7432,(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨Z737,Z4228,Z737,Z737⟩,⟨(R u94 (R Z1550 u86 86) 94),Z5385,(R u94 (R Z1550 u86 86) 94),(R u94 (R Z1550 u86 86) 94)⟩,⟨Z2432,(R Z6464 u104 104),Z2432,Z2432⟩,⟨(R u94 Z3197 94),Z7677,(R u94 Z3197 94),(R u94 Z3197 94)⟩⟩,⟨⟨(R u85 (R u65 Z862 65) 85),Z4504,(R u85 (R u65 Z862 65) 85),(R u85 (R u65 Z862 65) 85)⟩,⟨(R Z1763 u66 66),(R Z5504 u86 86),(R Z1763 u66 66),(R Z1763 u66 66)⟩,⟨(R Z2641 u116 116),Z7072,(R Z2641 u116 116),(R Z2641 u116 116)⟩,Z3314⟩⟩,⟨⟨⟨(R (R Z350 u69 69) u72 72),Z3661,(R (R Z350 u69 69) u72 72),(R (R Z350 u69 69) u72 72)⟩,⟨Z1193,Z5074,Z1193,Z1193⟩,⟨Z2135,Z5851,Z2135,Z2135⟩,⟨Z2858,(R Z7267 u104 104),Z2858,Z2858⟩⟩,⟨⟨(R u68 Z602 68),Z3875,(R u68 Z602 68),(R u68 Z602 68)⟩,⟨(R u91 Z1391 91),Z5192,(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨(R u101 Z2304 101),Z6236,(R u101 Z2304 101),(R u101 Z2304 101)⟩,⟨(R u121 Z2977 121),(R Z7466 u104 104),(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨Z761,Z4296,Z761,Z761⟩,⟨(R u91 Z1586 91),Z5417,(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨(R u108 Z2462 108),Z6560,(R u108 Z2462 108),(R u108 Z2462 108)⟩,⟨Z3245,(R Z7771 u104 104),Z3245,Z3245⟩⟩,⟨⟨Z913,Z4568,Z913,Z913⟩,⟨(R u108 Z1846 108),Z5671,(R u108 Z1846 108),(R u108 Z1846 108)⟩,⟨(R u52 Z2659 52),Z7094,(R u52 Z2659 52),(R u52 Z2659 52)⟩,Z3380⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3491,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u91 Z982 91),Z4644,(R u91 Z982 91),(R u91 Z982 91)⟩,⟨Z1905,Z5749,Z1905,Z1905⟩,⟨(R u101 Z2734 101),Z7144,(R u101 Z2734 101),(R u101 Z2734 101)⟩⟩,⟨⟨Z455,Z3724,Z455,Z455⟩,⟨Z1245,Z5111,Z1245,Z1245⟩,⟨Z2188,Z6102,Z2188,Z2188⟩,⟨Z2889,Z7338,Z2889,Z2889⟩⟩,⟨⟨(R Z670 u69 69),Z4096,(R Z670 u69 69),(R Z670 u69 69)⟩,⟨(R u91 Z1428 91),Z5307,(R u91 Z1428 91),(R u91 Z1428 91)⟩,⟨Z2354,(R Z6320 u104 104),Z2354,Z2354⟩,⟨(R u108 Z3097 108),(R Z7540 u104 104),(R u108 Z3097 108),(R u108 Z3097 108)⟩⟩,⟨⟨(R u8 Z786 8),Z4380,(R u8 Z786 8),(R u8 Z786 8)⟩,⟨(R u94 Z1643 94),(R Z5469 u86 86),(R u94 Z1643 94),(R u94 Z1643 94)⟩,⟨(R u52 Z2544 52),(R Z6626 u104 104),(R u52 Z2544 52),(R u52 Z2544 52)⟩,Z3277⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3575,(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨(R (R u85 (R Z1092 u69 69) 85) u86 86),Z4708,(R (R u85 (R Z1092 u69 69) 85) u86 86),(R (R u85 (R Z1092 u69 69) 85) u86 86)⟩,⟨(R u37 Z1959 37),Z5780,(R u37 Z1959 37),(R u37 Z1959 37)⟩,⟨Z2776,Z7178,Z2776,Z2776⟩⟩,⟨⟨(R Z510 u66 66),Z3809,(R Z510 u66 66),(R Z510 u66 66)⟩,⟨Z1307,Z5152,Z1307,Z1307⟩,⟨(R u108 Z2255 108),Z6134,(R u108 Z2255 108),(R u108 Z2255 108)⟩,⟨(R u121 Z2933 121),(R Z7403 u104 104),(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨(R u94 Z703 94),Z4160,(R u94 Z703 94),(R u94 Z703 94)⟩,⟨(R u94 Z1529 94),Z5353,(R u94 Z1529 94),(R u94 Z1529 94)⟩,⟨Z2401,Z6380,Z2401,Z2401⟩,⟨Z3161,Z7655,Z3161,Z3161⟩⟩,⟨⟨Z816,Z4452,Z816,Z816⟩,⟨Z1712,(R Z5490 u86 86),Z1712,Z1712⟩,⟨(R Z2589 u116 116),Z7051,(R Z2589 u116 116),(R Z2589 u116 116)⟩,Z3300⟩⟩,⟨⟨⟨(R (R u68 (R Z193 u66 66) 68) u72 72),Z3620,(R (R u68 (R Z193 u66 66) 68) u72 72),(R (R u68 (R Z193 u66 66) 68) u72 72)⟩,⟨(R u85 Z1177 85),Z5038,(R u85 Z1177 85),(R u85 Z1177 85)⟩,⟨(R u8 Z2029 8),Z5814,(R u8 Z2029 8),(R u8 Z2029 8)⟩,⟨Z2829,Z7229,Z2829,Z2829⟩⟩,⟨⟨Z565,Z3854,Z565,Z565⟩,⟨(R u91 Z1378 91),Z5179,(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨(R u108 Z2271 108),Z6168,(R u108 Z2271 108),(R u108 Z2271 108)⟩,⟨(R u57 Z2949 57),Z7447,(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩,⟨⟨Z745,Z4244,Z745,Z745⟩,⟨(R u27 Z1558 27),Z5389,(R u27 Z1558 27),(R u27 Z1558 27)⟩,⟨Z2437,Z6476,Z2437,Z2437⟩,⟨(R u94 Z3202 94),Z7685,(R u94 Z3202 94),(R u94 Z3202 94)⟩⟩,⟨⟨Z883,Z4520,Z883,Z883⟩,⟨Z1787,(R Z5508 u86 86),Z1787,Z1787⟩,⟨Z2646,Z7077,Z2646,Z2646⟩,Z3321⟩⟩,⟨⟨⟨(R u8 (R u6 Z357 6) 8),Z3670,(R u8 (R u6 Z357 6) 8),(R u8 (R u6 Z357 6) 8)⟩,⟨Z1203,Z5081,Z1203,Z1203⟩,⟨(R Z2140 u44 44),Z5859,(R Z2140 u44 44),(R Z2140 u44 44)⟩,⟨Z2862,Z7278,Z2862,Z2862⟩⟩,⟨⟨(R u68 Z608 68),Z3880,(R u68 Z608 68),(R u68 Z608 68)⟩,⟨(R u27 Z1395 27),Z5205,(R u27 Z1395 27),(R u27 Z1395 27)⟩,⟨(R u101 Z2313 101),(R Z6261 u104 104),(R u101 Z2313 101),(R u101 Z2313 101)⟩,⟨(R u121 Z2981 121),Z7477,(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨Z768,Z4312,Z768,Z768⟩,⟨(R u91 Z1596 91),(R Z5428 u86 86),(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨Z2471,(R Z6569 u104 104),Z2471,Z2471⟩,⟨Z3260,Z7789,Z3260,Z3260⟩⟩,⟨⟨(R (R Z932 u66 66) u86 86),Z4584,(R (R Z932 u66 66) u86 86),(R (R Z932 u66 66) u86 86)⟩,⟨(R u37 Z1876 37),Z5689,(R u37 Z1876 37),(R u37 Z1876 37)⟩,⟨(R u52 Z2663 52),Z7112,(R u52 Z2663 52),(R u52 Z2663 52)⟩,Z3415⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3538,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R Z1010 u4 4),Z4660,(R Z1010 u4 4),(R Z1010 u4 4)⟩,⟨(R u37 (R u6 Z1909 6) 37),Z5757,(R u37 (R u6 Z1909 6) 37),(R u37 (R u6 Z1909 6) 37)⟩,⟨(R u101 (R u85 Z2745 85) 101),(R Z7150 u104 104),(R u101 (R u85 Z2745 85) 101),(R u101 (R u85 Z2745 85) 101)⟩⟩,⟨⟨Z475,Z3746,Z475,Z475⟩,⟨(R (R Z1251 u72 72) u86 86),Z5128,(R (R Z1251 u72 72) u86 86),(R (R Z1251 u72 72) u86 86)⟩,⟨(R u108 Z2197 108),Z6112,(R u108 Z2197 108),(R u108 Z2197 108)⟩,⟨(R (R Z2908 u104 104) u116 116),(R Z7362 u104 104),(R (R Z2908 u104 104) u116 116),(R (R Z2908 u104 104) u116 116)⟩⟩,⟨⟨Z675,Z4112,Z675,Z675⟩,⟨Z1447,(R Z5313 u86 86),Z1447,Z1447⟩,⟨Z2371,Z6332,Z2371,Z2371⟩,⟨(R u57 Z3110 57),(R Z7545 u104 104),(R u57 Z3110 57),(R u57 Z3110 57)⟩⟩,⟨⟨(R u8 Z791 8),Z4396,(R u8 Z791 8),(R u8 Z791 8)⟩,⟨(R u94 Z1648 94),(R Z5473 u86 86),(R u94 Z1648 94),(R u94 Z1648 94)⟩,⟨(R u52 Z2555 52),Z6704,(R u52 Z2555 52),(R u52 Z2555 52)⟩,Z3281⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3589,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1108,Z4724,Z1108,Z1108⟩,⟨(R u37 Z1970 37),Z5785,(R u37 Z1970 37),(R u37 Z1970 37)⟩,⟨Z2790,Z7188,Z2790,Z2790⟩⟩,⟨⟨(R u27 Z522 27),Z3814,(R u27 Z522 27),(R u27 Z522 27)⟩,⟨Z1331,Z5156,Z1331,Z1331⟩,⟨(R u108 Z2259 108),(R Z6140 u104 104),(R u108 Z2259 108),(R u108 Z2259 108)⟩,⟨(R u121 Z2937 121),Z7409,(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨Z710,Z4176,Z710,Z710⟩,⟨(R u94 Z1536 94),Z5361,(R u94 Z1536 94),(R u94 Z1536 94)⟩,⟨Z2411,Z6454,Z2411,Z2411⟩,⟨(R Z3182 u30 30),(R Z7661 u104 104),(R Z3182 u30 30),(R Z3182 u30 30)⟩⟩,⟨⟨(R Z825 u72 72),Z4468,(R Z825 u72 72),(R Z825 u72 72)⟩,⟨Z1735,(R Z5494 u86 86),Z1735,Z1735⟩,⟨(R Z2593 u116 116),Z7056,(R Z2593 u116 116),(R Z2593 u116 116)⟩,Z3304⟩⟩,⟨⟨⟨(R u8 Z306 8),Z3637,(R u8 Z306 8),(R u8 Z306 8)⟩,⟨Z1182,Z5053,Z1182,Z1182⟩,⟨Z2086,Z5829,Z2086,Z2086⟩,⟨Z2839,Z7235,Z2839,Z2839⟩⟩,⟨⟨(R (R Z590 u4 4) u44 44),Z3861,(R (R Z590 u4 4) u44 44),(R (R Z590 u4 4) u44 44)⟩,⟨(R u91 Z1382 91),Z5184,(R u91 Z1382 91),(R u91 Z1382 91)⟩,⟨(R u108 Z2275 108),Z6185,(R u108 Z2275 108),(R u108 Z2275 108)⟩,⟨(R u57 Z2953 57),Z7452,(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨Z752,Z4264,Z752,Z752⟩,⟨(R u27 Z1565 27),Z5405,(R u27 Z1565 27),(R u27 Z1565 27)⟩,⟨Z2444,Z6488,Z2444,Z2444⟩,⟨Z3211,(R Z7743 u104 104),Z3211,Z3211⟩⟩,⟨⟨Z901,Z4536,Z901,Z901⟩,⟨Z1814,Z5550,Z1814,Z1814⟩,⟨(R u52 Z2651 52),Z7083,(R u52 Z2651 52),(R u52 Z2651 52)⟩,Z3337⟩⟩,⟨⟨⟨(R u8 (R u6 Z367 6) 8),Z3692,(R u8 (R u6 Z367 6) 8),(R u8 (R u6 Z367 6) 8)⟩,⟨(R u8 Z1211 8),Z5085,(R u8 Z1211 8),(R u8 Z1211 8)⟩,⟨Z2150,Z5866,Z2150,Z2150⟩,⟨(R u52 Z2866 52),Z7295,(R u52 Z2866 52),(R u52 Z2866 52)⟩⟩,⟨⟨Z621,Z3885,Z621,Z621⟩,⟨(R u27 Z1399 27),(R Z5215 u86 86),(R u27 Z1399 27),(R u27 Z1399 27)⟩,⟨(R u101 Z2322 101),Z6276,(R u101 Z2322 101),(R u101 Z2322 101)⟩,⟨(R u57 (R u27 Z3012 27) 57),Z7502,(R u57 (R u27 Z3012 27) 57),(R u57 (R u27 Z3012 27) 57)⟩⟩,⟨⟨Z774,(R Z4332 u86 86),Z774,Z774⟩,⟨Z1626,(R Z5445 u86 86),Z1626,Z1626⟩,⟨(R u108 Z2480 108),(R Z6605 u104 104),(R u108 Z2480 108),(R u108 Z2480 108)⟩,⟨Z3265,(R Z7807 u104 104),Z3265,Z3265⟩⟩,⟨⟨Z936,Z4596,Z936,Z936⟩,⟨(R u37 (R Z1888 u5 5) 37),Z5703,(R u37 (R Z1888 u5 5) 37),(R u37 (R Z1888 u5 5) 37)⟩,⟨(R u52 Z2667 52),Z7117,(R u52 Z2667 52),(R u52 Z2667 52)⟩,Z3434⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z3563,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨Z1026,Z4676,Z1026,Z1026⟩,⟨(R u37 Z1913 37),Z5769,(R u37 Z1913 37),(R u37 Z1913 37)⟩,⟨Z2760,Z7161,Z2760,Z2760⟩⟩,⟨⟨Z483,Z3752,Z483,Z483⟩,⟨(R u57 (R u27 Z1258 27) 57),Z5139,(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,⟨(R u108 Z2203 108),Z6116,(R u108 Z2203 108),(R u108 Z2203 108)⟩,⟨(R u57 Z2917 57),(R Z7374 u104 104),(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨(R u6 Z682 6),Z4128,(R u6 Z682 6),(R u6 Z682 6)⟩,⟨(R u94 Z1476 94),(R Z5319 u86 86),(R u94 Z1476 94),(R u94 Z1476 94)⟩,⟨Z2379,Z6345,Z2379,Z2379⟩,⟨(R u121 Z3132 121),(R Z7644 u104 104),(R u121 Z3132 121),(R u121 Z3132 121)⟩⟩,⟨⟨Z796,Z4416,Z796,Z796⟩,⟨Z1657,(R Z5478 u86 86),Z1657,Z1657⟩,⟨Z2573,Z7038,Z2573,Z2573⟩,Z3291⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3595,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1148,Z4912,Z1148,Z1148⟩,⟨(R u37 Z1974 37),Z5797,(R u37 Z1974 37),(R u37 Z1974 37)⟩,⟨(R Z2803 u86 86),(R Z7194 u104 104),(R Z2803 u86 86),(R Z2803 u86 86)⟩⟩,⟨⟨(R u91 Z546 91),Z3823,(R u91 Z546 91),(R u91 Z546 91)⟩,⟨(R u94 Z1350 94),Z5163,(R u94 Z1350 94),(R u94 Z1350 94)⟩,⟨(R u108 Z2263 108),Z6149,(R u108 Z2263 108),(R u108 Z2263 108)⟩,⟨(R u121 Z2941 121),(R Z7426 u104 104),(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨Z724,Z4204,Z724,Z724⟩,⟨(R u94 Z1545 94),Z5379,(R u94 Z1545 94),(R u94 Z1545 94)⟩,⟨Z2427,Z6460,Z2427,Z2427⟩,⟨(R u94 Z3188 94),(R Z7666 u104 104),(R u94 Z3188 94),(R u94 Z3188 94)⟩⟩,⟨⟨(R Z829 u72 72),Z4484,(R Z829 u72 72),(R Z829 u72 72)⟩,⟨Z1759,(R Z5499 u86 86),Z1759,Z1759⟩,⟨(R u52 Z2600 52),Z7065,(R u52 Z2600 52),(R u52 Z2600 52)⟩,Z3310⟩⟩,⟨⟨⟨Z346,Z3644,Z346,Z346⟩,⟨(R u85 Z1187 85),Z5066,(R u85 Z1187 85),(R u85 Z1187 85)⟩,⟨Z2122,Z5847,Z2122,Z2122⟩,⟨Z2854,Z7251,Z2854,Z2854⟩⟩,⟨⟨(R u108 Z595 108),Z3866,(R u108 Z595 108),(R u108 Z595 108)⟩,⟨(R u91 Z1387 91),Z5188,(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨(R u37 Z2290 37),(R Z6202 u104 104),(R u37 Z2290 37),(R u37 Z2290 37)⟩,⟨(R u121 Z2973 121),Z7459,(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩,⟨⟨Z757,Z4280,Z757,Z757⟩,⟨(R u27 Z1572 27),Z5413,(R u27 Z1572 27),(R u27 Z1572 27)⟩,⟨Z2451,(R Z6539 u104 104),Z2451,Z2451⟩,⟨Z3233,Z7756,Z3233,Z3233⟩⟩,⟨⟨Z907,Z4552,Z907,Z907⟩,⟨Z1819,Z5584,Z1819,Z1819⟩,⟨(R u52 Z2655 52),Z7089,(R u52 Z2655 52),(R u52 Z2655 52)⟩,Z3373⟩⟩,⟨⟨⟨Z406,Z3708,Z406,Z406⟩,⟨(R u8 Z1215 8),(R Z5093 u86 86),(R u8 Z1215 8),(R u8 Z1215 8)⟩,⟨(R u108 Z2157 108),Z5871,(R u108 Z2157 108),(R u108 Z2157 108)⟩,⟨(R u52 Z2871 52),Z7301,(R u52 Z2871 52),(R u52 Z2871 52)⟩⟩,⟨⟨(R Z643 u5 5),(R Z4064 u86 86),(R Z643 u5 5),(R Z643 u5 5)⟩,⟨(R u27 Z1404 27),Z5233,(R u27 Z1404 27),(R u27 Z1404 27)⟩,⟨Z2341,Z6304,Z2341,Z2341⟩,⟨(R u121 (R u91 Z3038 91) 121),Z7507,(R u121 (R u91 Z3038 91) 121),(R u121 (R u91 Z3038 91) 121)⟩⟩,⟨⟨Z778,(R Z4352 u86 86),Z778,Z778⟩,⟨(R Z1630 u30 30),(R Z5453 u86 86),(R Z1630 u30 30),(R Z1630 u30 30)⟩,⟨(R u57 Z2493 57),(R Z6610 u104 104),(R u57 Z2493 57),(R u57 Z2493 57)⟩,⟨Z3269,(R Z7815 u104 104),Z3269,Z3269⟩⟩,⟨⟨(R u91 Z964 91),Z4612,(R u91 Z964 91),(R u91 Z964 91)⟩,⟨(R u101 Z1892 101),Z5734,(R u101 Z1892 101),(R u101 Z1892 101)⟩,⟨(R u52 Z2673 52),Z7132,(R u52 Z2673 52),(R u52 Z2673 52)⟩,Z3443⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p32811 ok32811)
