import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H3_R1_H1_R1_H2_R1_H4_R1_H4_R1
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
private def s11428 : Store4 := (node (node (node (node (node (lf 155655) (lf 16040714383) (lf 9372026940224896368670) (lf 155655)) (node (lf 14765260957) (lf 128108608413863) (lf 12013142084) (lf 14765260957)) (node (lf 1441965) (lf 2056371) (lf 6493974567954688507918) (lf 1441965)) (node (lf 11658630516849915559964) (lf 3244315) (lf 11658630516849915559964) (lf 11658630516849915559964))) (node (node (lf 3288457229) (lf 1108007568553951382) (lf 9298167918430513791028) (lf 3288457229)) (node (lf 122606218043535) (lf 9150666052579047833768) (lf 4563566604) (lf 122606218043535)) (node (lf 3288719401) (lf 141303956185273) (lf 84666958954516) (lf 3288719401)) (node (lf 106115691323553) (lf 3309885) (lf 106115691323553) (lf 106115691323553))) (node (node (lf 14429708439) (lf 53332690001951) (lf 8486466154184659615816) (lf 14429708439)) (node (lf 1008911880453062808) (lf 13503584177088541540398) (lf 1071944679626637324) (lf 1008911880453062808)) (node (lf 12349513906) (lf 9445881521099734106302) (lf 792721500716531744) (lf 12349513906)) (node (lf 126458200178887) (lf 3244383) (lf 126458200178887) (lf 126458200178887))) (node (node (lf 2214830107) (lf 123710025212065) (lf 12013043724) (lf 2214830107)) (node (lf 128105521225897) (lf 70926083956785) (lf 122052099473420) (lf 128105521225897)) (node (lf 16711622837) (lf 9482770506747171700928) (lf 1062946276331094064) (lf 16711622837)) (node (lf 1925339) (lf 6346391615862070296604) (lf 1925339) (lf 1925339)))) (node (node (node (lf 1646745) (lf 14698602707) (lf 8486403088396713525292) (lf 1646745)) (node (lf 52228882915343) (lf 9076870067985174806694) (lf 720654007852449804) (lf 52228882915343)) (node (lf 7449468943) (lf 16980582645) (lf 8560009904213916385294) (lf 7449468943)) (node (lf 12953575583) (lf 3195173) (lf 12953575583) (lf 12953575583))) (node (node (lf 5436219407) (lf 12691792315561036808216) (lf 8855301948771138011194) (lf 5436219407)) (node (lf 4362346527) (lf 16846266603) (lf 720660604922314764) (lf 4362346527)) (node (lf 7583834161) (lf 1153058410315186360) (lf 96761587040276) (lf 7583834161)) (node (lf 1153027620231119024) (lf 3227973) (lf 1153027620231119024) (lf 1153027620231119024))) (node (node (lf 10805780631) (lf 1576329145255452702) (lf 9372026971011221946454) (lf 10805780631)) (node (lf 10773348923201055662114) (lf 9372026984762366017710) (lf 5369004044) (lf 10773348923201055662114)) (node (lf 1515687) (lf 2105473) (lf 990879885126402080) (lf 1515687)) (node (lf 57729259987013) (lf 3309929) (lf 57729259987013) (lf 57729259987013))) (node (node (lf 6241361947) (lf 140752589668512) (lf 806241099852414990) (lf 6241361947)) (node (lf 163831125229612) (lf 132507192074417) (lf 140746078846988) (lf 163831125229612)) (node (lf 16711622809) (lf 3227907) (lf 120952453726276) (lf 16711622809)) (node (lf 893009) (lf 7822194192156302082076) (lf 893009) (lf 893009)))) (node (node (node (lf 3154239495) (lf 6241820693) (lf 9372026949020989390894) (lf 3154239495)) (node (lf 122606352326811) (lf 66527500754985) (lf 990869989521211404) (lf 122606352326811)) (node (lf 131404458762415) (lf 16980549861) (lf 792711605111881742) (lf 131404458762415)) (node (lf 17114325179) (lf 3162411) (lf 17114325179) (lf 17114325179))) (node (node (lf 5436219425) (lf 16846135515) (lf 9298167925027583557696) (lf 5436219425)) (node (lf 106113677910169) (lf 1135039063399416036) (lf 84667764260876) (lf 106113677910169)) (node (lf 132503030849705) (lf 17114816699) (lf 120952453726228) (lf 132503030849705)) (node (lf 1459221260487163973) (lf 3211591) (lf 1459221260487163973) (lf 1459221260487163973))) (node (node (lf 1270046982634954770) (lf 6510338129) (lf 9298276037806919712880) (lf 1270046982634954770)) (node (lf 15503532199) (lf 70926084202601) (lf 96762392346636) (lf 15503532199)) (node (lf 1466519) (lf 70927023808625) (lf 990888681219162148) (lf 1466519)) (node (lf 5436416069) (lf 3309935) (lf 5436416069) (lf 5436416069))) (node (node (lf 6241394717) (lf 130307766132963) (lf 135799216144398) (lf 6241394717)) (node (lf 401453) (lf 1153054011731804336) (lf 122052099571724) (lf 401453)) (node (lf 104466155454618) (lf 3522833) (lf 130849266335812) (lf 104466155454618)) (node (lf 565261) (lf 8855247889082935050268) (lf 565261) (lf 565261)))) (node (node (node (lf 13825720463) (lf 16376365269) (lf 8855337974269622157364) (lf 13825720463)) (node (lf 122608365609119) (lf 108807751488355205353373736) (lf 1071934784021839884) (lf 122608365609119)) (node (lf 1071961176731410598) (lf 2089207) (lf 999877188910710798) (lf 1071961176731410598)) (node (lf 1581121) (lf 3309867) (lf 1581121) (lf 1581121))) (node (node (lf 10182981046451145187346) (lf 1135030266232520916) (lf 9372026958916594040896) (lf 10182981046451145187346)) (node (lf 123708011454617) (lf 1957999) (lf 87966299193356) (lf 123708011454617)) (node (lf 1080969475564863656) (lf 139104664527069) (lf 84667764604954) (lf 1080969475564863656)) (node (lf 1468229558448218118) (lf 3227993) (lf 1468229558448218118) (lf 1468229558448218118))) (node (node (lf 119859250970779) (lf 53332689952801) (lf 98415820259340) (lf 119859250970779)) (node (lf 11879653543) (lf 70926084202545) (lf 1071953475719790604) (lf 11879653543)) (node (lf 9076653869361316282518) (lf 70926889590849) (lf 1062946276330995760) (lf 9076653869361316282518)) (node (lf 15638012103) (lf 3187075) (lf 15638012103) (lf 15638012103))) (node (node (lf 121506840682651) (lf 61029942616135) (lf 16576544804) (lf 121506840682651)) (node (lf 368653) (lf 2056439) (lf 140746078945292) (lf 368653)) (node (lf 8389140539) (lf 3293461) (lf 8389140539) (lf 8389140539)) (node (lf 16040714439) (lf 9372026939125384740892) (lf 16040714439) (lf 16040714439))))) (node (node (node (node (lf 286739) (lf 925777) (lf 6862963506918730334248) (lf 286739)) (node (lf 1302559) (lf 131407143526599) (lf 16576544836) (lf 1302559)) (node (lf 1433647) (lf 1859795) (lf 720654010268516366) (lf 1433647)) (node (lf 11658900736126092673052) (lf 3277083) (lf 11658900736126092673052) (lf 11658900736126092673052))) (node (node (lf 5435940877) (lf 1108007568553853078) (lf 9371954894725486215220) (lf 5435940877)) (node (lf 8191210140627843104918) (lf 9150666052578913616040) (lf 108856348934156) (lf 8191210140627843104918)) (node (lf 4362477615) (lf 1153058410315284712) (lf 84667764260884) (lf 4362477615)) (node (lf 106115288670369) (lf 3350935) (lf 106115288670369) (lf 106115288670369))) (node (node (lf 117658348617879) (lf 69825498701855) (lf 8855401035659521736776) (lf 117658348617879)) (node (lf 303139) (lf 1648386740300070958) (lf 96760244764684) (lf 303139)) (node (lf 134152768102578) (lf 9445881521099733975230) (lf 8191147090228696973344) (lf 134152768102578)) (node (lf 1646665) (lf 3277151) (lf 1646665) (lf 1646665))) (node (node (lf 15944730714125) (lf 141302345490593) (lf 16576446476) (lf 15944730714125)) (node (lf 15637815465) (lf 111225344864161882050265136) (lf 127550328700940) (lf 15637815465)) (node (lf 12953526425) (lf 9482770506746634698944) (lf 1071953475720052784) (lf 12953526425)) (node (lf 15705260238) (lf 6346436651858344083484) (lf 15705260238) (lf 15705260238)))) (node (node (node (lf 1646761) (lf 119861130461395) (lf 9372026947921477763116) (lf 1646761)) (node (lf 88521357615255) (lf 1908841) (lf 792711602964119564) (lf 88521357615255)) (node (lf 97318524477583) (lf 16712114405) (lf 78069889269774) (lf 97318524477583)) (node (lf 17114341567) (lf 3227941) (lf 17114341567) (lf 17114341567))) (node (node (lf 3288604685) (lf 12691900407449786056728) (lf 9298167921729048674362) (lf 3288604685)) (node (lf 88521357631641) (lf 1941613) (lf 84664811470860) (lf 88521357631641)) (node (lf 97318524526761) (lf 17114833147) (lf 96762392346644) (lf 97318524526761)) (node (lf 1153027620231119008) (lf 3260741) (lf 1153027620231119008) (lf 1153027620231119008))) (node (node (lf 12416458905) (lf 12913288357932668993566) (lf 8855473106447699329120) (lf 12416458905)) (node (lf 10773348927599370608674) (lf 8855513644349823500462) (lf 120952453365772) (lf 10773348927599370608674)) (node (lf 1515671) (lf 70927023841401) (lf 999887084515360800) (lf 1515671)) (node (lf 5436416071) (lf 3211631) (lf 5436416071) (lf 5436416071))) (node (node (lf 18143888187405) (lf 15504023779) (lf 1112485874513608718) (lf 18143888187405)) (node (lf 163831125213218) (lf 141303419347177) (lf 108857020432396) (lf 163831125213218)) (node (lf 9150449853405299277976) (lf 3318163) (lf 122052099571780) (lf 9150449853405299277976)) (node (lf 663565) (lf 8855211860285916020764) (lf 663565) (lf 663565)))) (node (node (node (lf 1215997190170861574) (lf 5704818709) (lf 8264979113515059462196) (lf 1215997190170861574)) (node (lf 88521357582479) (lf 62129454227529) (lf 999877188910170124) (lf 88521357582479)) (node (lf 131403519221903) (lf 16443547829) (lf 8117360104038119899150) (lf 131403519221903)) (node (lf 12819226783) (lf 3195179) (lf 12819226783) (lf 12819226783))) (node (node (lf 1225023082331373580) (lf 14832853147) (lf 9371954901322555981888) (lf 1225023082331373580)) (node (lf 123705863954585) (lf 1080994218402152620) (lf 990876586591076364) (lf 123705863954585)) (node (lf 864788446912544936) (lf 2072701) (lf 720660607338283034) (lf 864788446912544936)) (node (lf 1630279) (lf 3227975) (lf 1630279) (lf 1630279))) (node (node (lf 119857371906203) (lf 8657838175) (lf 9372063014101892137072) (lf 119857371906203)) (node (lf 15503581351) (lf 62129856913489) (lf 990888681219162124) (lf 15503581351)) (node (lf 1564839) (lf 70927023808577) (lf 5369266212) (lf 1564839)) (node (lf 57729796874309) (lf 3342703) (lf 57729796874309) (lf 57729796874309))) (node (node (lf 1946329101) (lf 134706081112293) (lf 12013142036) (lf 1946329101)) (node (lf 3288702989) (lf 1153054011597586608) (lf 127550328799244) (lf 3288702989)) (node (lf 137451705688242) (lf 3178773) (lf 140746078945348) (lf 137451705688242)) (node (lf 761869) (lf 9371756723147742019612) (lf 761869) (lf 761869)))) (node (node (node (lf 13825851535) (lf 1761367) (lf 9371900851529957670964) (lf 13825851535)) (node (lf 87421577519247) (lf 128108608659657) (lf 84664140333068) (lf 87421577519247)) (node (lf 1071953480082833550) (lf 2023655) (lf 1044913185855504398) (lf 1071953480082833550)) (node (lf 4362477601) (lf 3326251) (lf 4362477601) (lf 4362477601))) (node (node (lf 10182981059645553156114) (lf 1135030266232520860) (lf 9298276011418640646208) (lf 10182981059645553156114)) (node (lf 1008894837821505688) (lf 69826438291503) (lf 990879885126008844) (lf 1008894837821505688)) (node (lf 1482931) (lf 2089087) (lf 87965493919776) (lf 1482931)) (node (lf 117661570236615) (lf 3342681) (lf 117661570236615) (lf 117661570236615))) (node (node (lf 1286173) (lf 70925010329633) (lf 135799215603724) (lf 1286173)) (node (lf 128104984289447) (lf 62129856716849) (lf 108856349327372) (lf 128104984289447)) (node (lf 12953526453) (lf 70926889525313) (lf 1071953475719954480) (lf 12953526453)) (node (lf 15570903238) (lf 3219847) (lf 15570903238) (lf 15570903238))) (node (node (lf 10738704538) (lf 131407277777123) (lf 98418102403120) (lf 10738704538)) (node (lf 3288703013) (lf 2023603) (lf 1071977664975962124) (lf 3288703013)) (node (lf 8389091381) (lf 3326229) (lf 8389091381) (lf 8389091381)) (node (lf 13893165199) (lf 8855446048566051340318) (lf 13893165199) (lf 13893165199))))) (node (node (node (node (lf 141839281831942) (lf 14430150867) (lf 9372026945722454507560) (lf 141839281831942)) (node (lf 52229017165851) (lf 9076870068535266394278) (lf 78066667864076) (lf 52229017165851)) (node (lf 7449485359) (lf 1859763) (lf 720654011073822734) (lf 7449485359)) (node (lf 12953575611) (lf 3293467) (lf 12953575611) (lf 12953575611))) (node (node (lf 3288604687) (lf 8120885333) (lf 9372026952319524274228) (lf 3288604687)) (node (lf 8191210140627843072142) (lf 16040960235) (lf 5368872972) (lf 8191210140627843072142)) (node (lf 4362477609) (lf 1153058410315284664) (lf 990876586591076372) (lf 4362477609)) (node (lf 141300197630113) (lf 3547567) (lf 141300197630113) (lf 141300197630113))) (node (node (lf 1253401) (lf 1576329145255452758) (lf 8855446071655795523656) (lf 1253401)) (node (lf 55528894308389) (lf 132507192058031) (lf 4563697676) (lf 55528894308389)) (node (lf 16376045746) (lf 9445881518900173848766) (lf 87966299488288) (lf 16376045746)) (node (lf 44535120453701) (lf 3318163) (lf 44535120453701) (lf 44535120453701))) (node (node (lf 1946378261) (lf 141302345474209) (lf 12013142028) (lf 1946378261)) (node (lf 15637881001) (lf 132507192107241) (lf 129749620391948) (lf 15637881001)) (node (lf 16711688377) (lf 9482770504547611443392) (lf 1153018270220681264) (lf 16711688377)) (node (lf 663621) (lf 6862963500321660567580) (lf 663621) (lf 663621)))) (node (node (node (lf 13423149208) (lf 1744981) (lf 8855274920576303972398) (lf 13423149208)) (node (lf 88521357615247) (lf 66527500755045) (lf 78069889089548) (lf 88521357615247)) (node (lf 131403519221927) (lf 16712114389) (lf 78070694576142) (lf 131403519221927)) (node (lf 12819325103) (lf 3260709) (lf 12819325103) (lf 12819325103))) (node (node (lf 5436088333) (lf 14967087323) (lf 9372026955618059157562) (lf 5436088333)) (node (lf 106113677910173) (lf 130307900350637) (lf 792718200033984524) (lf 106113677910173)) (node (lf 106114751783085) (lf 16980598971) (lf 990888681219162132) (lf 106114751783085)) (node (lf 1153027620231053472) (lf 3293509) (lf 1153027620231053472) (lf 1153027620231053472))) (node (node (lf 101165808427158) (lf 122610245099679) (lf 9372026976508780085344) (lf 101165808427158)) (node (lf 10773348927599370633253) (lf 9372026984762097385646) (lf 122052099211276) (lf 10773348927599370633253)) (node (lf 1564851) (lf 70927023841393) (lf 1044923081460154400) (lf 1564851)) (node (lf 57729796874311) (lf 3260783) (lf 57729796874311) (lf 57729796874311))) (node (node (lf 2214830101) (lf 1876069) (lf 98415820701710) (lf 2214830101)) (node (lf 1417261) (lf 132507057856689) (lf 1044943972181000204) (lf 1417261)) (node (lf 483355) (lf 3162383) (lf 127550328799300) (lf 483355)) (node (lf 761925) (lf 7379508363183486566428) (lf 761925) (lf 761925)))) (node (node (node (lf 113811198828687) (lf 14765695186) (lf 8265006135112823734324) (lf 113811198828687)) (node (lf 105014166282383) (lf 62129453998121) (lf 1044913185854963724) (lf 105014166282383)) (node (lf 131403384938639) (lf 16443416757) (lf 8707655914397899292686) (lf 131403384938639)) (node (lf 17114325167) (lf 3244331) (lf 17114325167) (lf 17114325167))) (node (node (lf 1812111379) (lf 14967070875) (lf 9150666030031676768320) (lf 1812111379)) (node (lf 123708011454623) (lf 1135039063399415980) (lf 87963346403340) (lf 123708011454623)) (node (lf 1080961229026328744) (lf 139105067180253) (lf 720660608143589402) (lf 1080961229026328744)) (node (lf 1468229559387750471) (lf 3260743) (lf 1468229559387750471) (lf 1468229559387750471))) (node (node (lf 981886983952629915) (lf 6510338081) (lf 9372081028500401651824) (lf 981886983952629915)) (node (lf 126455515512999) (lf 62129856913457) (lf 999895880608120844) (lf 126455515512999)) (node (lf 1564823) (lf 70927023743041) (lf 96762392510512) (lf 1564823)) (node (lf 7047028805) (lf 3539313) (lf 7047028805) (lf 7047028805))) (node (node (lf 6241361941) (lf 134155989721314) (lf 98416626106394) (lf 6241361941)) (node (lf 368677) (lf 2056437) (lf 129749620490252) (lf 368677)) (node (lf 4362559541) (lf 3227925) (lf 1071984262045827140) (lf 4362559541)) (node (lf 892941) (lf 7896107269240841109532) (lf 892941) (lf 892941)))) (node (node (node (lf 113261375897743) (lf 6376054855) (lf 8855401024664405458996) (lf 113261375897743)) (node (lf 105014032031887) (lf 136904835899593) (lf 87963077869580) (lf 105014032031887)) (node (lf 1071961176731410574) (lf 2023639) (lf 1062927584633421838) (lf 1071961176731410574)) (node (lf 8657575985) (lf 3178813) (lf 8657575985) (lf 8657575985))) (node (node (lf 10182981059645553180693) (lf 1135028616763703452) (lf 9372062987713613070400) (lf 10182981059645553180693)) (node (lf 1008911880453079196) (lf 1648379043718676526) (lf 999887084514967564) (lf 1008911880453079196)) (node (lf 1532083) (lf 70927023726687) (lf 87966299226144) (lf 1532083)) (node (lf 126457663258823) (lf 3162463) (lf 126457663258823) (lf 126457663258823))) (node (node (lf 18143888236565) (lf 6510223393) (lf 98418102239244) (lf 18143888236565)) (node (lf 15637749927) (lf 70926084153393) (lf 5369266188) (lf 15637749927)) (node (lf 12416622761) (lf 70926621089857) (lf 1153018270220582960) (lf 12416622761)) (node (lf 1794255) (lf 6862891440528599253016) (lf 1794255) (lf 1794255))) (node (node (lf 120957017759898) (lf 131407277777095) (lf 98418102501424) (lf 120957017759898)) (node (lf 3288702989) (lf 2056419) (lf 720654007852498958) (lf 3288702989)) (node (lf 8389140533) (lf 3162395) (lf 8389140533) (lf 8389140533)) (node (lf 16040845519) (lf 9371954882630858309662) (lf 16040845519) (lf 16040845519))))) (node (node (node (node (lf 4764852231) (lf 14698586323) (lf 6862999537914772619308) (lf 4764852231)) (node (lf 52229017165839) (lf 9076870068535266164902) (lf 693632409685573644) (lf 52229017165839)) (node (lf 61026184060943) (lf 9224480056518695862450) (lf 8191075022739054264334) (lf 61026184060943)) (node (lf 12953575599) (lf 3178789) (lf 12953575599) (lf 12953575599))) (node (node (lf 5436088335) (lf 5839167513) (lf 8265006138411358617658) (lf 5436088335)) (node (lf 1318945) (lf 15906726115) (lf 120952453234700) (lf 1318945)) (node (lf 7583703081) (lf 1121531563521933496) (lf 87966299193364) (lf 7583703081)) (node (lf 869299194036617376) (lf 3178821) (lf 869299194036617376) (lf 869299194036617376))) (node (node (lf 2214797333) (lf 1576312652513853470) (lf 8855446079352376918102) (lf 2214797333)) (node (lf 10773132750418941878306) (lf 9372026984762366017742) (lf 108856349065228) (lf 10773132750418941878306)) (node (lf 1564857) (lf 9408965512754617893054) (lf 1062937480237973536) (lf 1564857)) (node (lf 4899528773) (lf 3211625) (lf 4899528773) (lf 4899528773))) (node (node (lf 1946378253) (lf 140752589668572) (lf 16576544780) (lf 1946378253)) (node (lf 163830319906850) (lf 132507192107185) (lf 130849266237452) (lf 163830319906850)) (node (lf 16711622825) (lf 9482761497348356702400) (lf 108857020432452) (lf 16711622825)) (node (lf 761937) (lf 7084324429206577840156) (lf 761937) (lf 761937)))) (node (node (node (lf 1171471) (lf 6241820741) (lf 8855301942174068244526) (lf 1171471)) (node (lf 105014166282395) (lf 57731273498665) (lf 78070694395916) (lf 105014166282395)) (node (lf 105015240155279) (lf 16712114357) (lf 792711604306575374) (lf 105015240155279)) (node (lf 12819325087) (lf 3309861) (lf 12819325087) (lf 12819325087))) (node (node (lf 5436219405) (lf 14832853203) (lf 8855446067257749012544) (lf 5436219405)) (node (lf 123705863954589) (lf 139104127639725) (lf 84666958954508) (lf 123705863954589)) (node (lf 106114751783081) (lf 17114816747) (lf 5369266196) (lf 106114751783081)) (node (lf 1153027619828400288) (lf 3162439) (lf 1153027619828400288) (lf 1153027619828400288))) (node (node (lf 1270031589472165906) (lf 9371954918371161129118) (lf 9372026978707803340900) (lf 1270031589472165906)) (node (lf 11745435815) (lf 1974385) (lf 96761587040268) (lf 11745435815)) (node (lf 1466535) (lf 70927023841345) (lf 96761587040292) (lf 1466535)) (node (lf 7047028807) (lf 3285391) (lf 7047028807) (lf 7047028807))) (node (node (lf 2214830093) (lf 57731139018789) (lf 98415820800014) (lf 2214830093)) (node (lf 3288703013) (lf 141303419347121) (lf 120952453726220) (lf 3288703013)) (node (lf 138001528610971) (lf 3211535) (lf 129749620490308) (lf 138001528610971)) (node (lf 892997) (lf 7896017197248293535772) (lf 892997) (lf 892997)))) (node (node (node (lf 11678236815) (lf 16376307922) (lf 8855301945472603127860) (lf 11678236815)) (node (lf 122606352326799) (lf 108807456308923179341512744) (lf 1062927584632881164) (lf 122606352326799)) (node (lf 131404458745999) (lf 2040055) (lf 78070694838286) (lf 131404458745999)) (node (lf 17114325151) (lf 3260715) (lf 17114325151) (lf 17114325151))) (node (node (lf 10182836931263069331474) (lf 139103322218709) (lf 9298239982621621616704) (lf 10182836931263069331474)) (node (lf 123705863938201) (lf 1135039063399366828) (lf 87965493886988) (lf 123705863938201)) (node (lf 1080969475564880040) (lf 141304224653533) (lf 8117288053041151606810) (lf 1080969475564880040)) (node (lf 1468220762355195910) (lf 3293511) (lf 1468220762355195910) (lf 1468220762355195910))) (node (node (lf 119859250954395) (lf 70925010329681) (lf 9372081032898448162936) (lf 119859250954395)) (node (lf 57727649128485) (lf 70926084202577) (lf 1062946276330831884) (lf 57727649128485)) (node (lf 1368215) (lf 70926889590897) (lf 990888681219326000) (lf 1368215)) (node (lf 7047094345) (lf 3252619) (lf 7047094345) (lf 7047094345))) (node (node (lf 6241361933) (lf 1892455) (lf 12013142052) (lf 6241361933)) (node (lf 3020201997) (lf 2007251) (lf 130849266335756) (lf 3020201997)) (node (lf 4362559517) (lf 3277077) (lf 1044943972181082182) (lf 4362559517)) (node (lf 14966972615) (lf 8855446047466539712540) (lf 14966972615) (lf 14966972615)))) (node (node (node (lf 2214715405) (lf 1108007568553951430) (lf 8855446060660679245876) (lf 2214715405)) (node (lf 122606218076303) (lf 9150666052579048063144) (lf 2416082956) (lf 122606218076303)) (node (lf 1450033) (lf 8658034793) (lf 1071934784022380558) (lf 1450033)) (node (lf 8657575969) (lf 3244349) (lf 8657575969) (lf 8657575969))) (node (node (lf 10671562903) (lf 1135030266232471708) (lf 9372081002112122585152) (lf 10671562903)) (node (lf 1008911880453079192) (lf 1648386740367253550) (lf 1044923081459761164) (lf 1008911880453079192)) (node (lf 3557072917) (lf 9445881521099734106334) (lf 792721499911225376) (lf 3557072917)) (node (lf 126458200129735) (lf 3211615) (lf 126458200129735) (lf 126458200129735))) (node (node (lf 18143888236557) (lf 141302345490653) (lf 135801497583628) (lf 18143888236557)) (node (lf 12416589993) (lf 62129454063665) (lf 120952453627916) (lf 12416589993)) (node (lf 12416622745) (lf 141304224751809) (lf 999895880608383024) (lf 12416622745)) (node (lf 1925327) (lf 7896017195049270280216) (lf 1925327) (lf 1925327))) (node (node (lf 14765236378) (lf 131407277777063) (lf 135801497845808) (lf 14765236378)) (node (lf 3020201997) (lf 2056403) (lf 78070694445070) (lf 3020201997)) (node (lf 8389140509) (lf 3195163) (lf 8389140509) (lf 8389140509)) (node (lf 14966972559) (lf 8855473070163815612446) (lf 14966972559) (lf 14966972559))))))
set_option maxRecDepth 524288 in
private def p11428 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x4460888158833304ec0cc436582060f6a1a2c16900e107460e881d5038e15da18cc31706320d92199c16d01d1093e130824e80ab01e402a423f88ee11e406e40d381a60a1a0ccc15b02b104662c980d30231060e10080c1811a006205dc16d0689011601a8065027e013c05d8381008a170205dc065006a02ec06080830332013c1c2838107420dd40c1803b0666083411f409583f606f41d18281012a024c06e85030019170e046836a8073084c01c418b83160bea164c10305910c86190829e868308b41a0457d810a0a0a0aac1550af917061ba8036886b07ec0a7405d80ba10d22dfc085048d0156119805482330e8c08c85928b7b13cc0e484ea863b0e8c04984b2829f0c6c18e81c081bf043c068c095002d0106006800b8b26043c1d181fb077a038c06f800b037a06ec0a7804101a102860ff80a08137006404d84b285fb07fc04f801884eb0bd417e82748b630c6c2d84331807e0132141c05d066107e60fc828288df07c4237401d8402007211dc23300f208ea1fac0ab07e916b612a821d048d04660c9811886bf025406e430987160e5201cc05d00710b36102821e85930b340ef82c882cb0d7c0b28308861f065417d40e9872203a20b0c189035504760b0830f023915f60ab81188ac3030c2be451d818603aa240c1fb074606ec041821b048d057e0af814087a713940f5856e87370af40c7c39b07a5036606f80d9031e005a045c385073203aa029c08b00a505760ae81408493006400d808302060922057c0af074511f60c3811888e30104110425f845a097c2d6446f83de079427a445d83e207ac240445b88ba116c014846688bb0084017847088b3116422e446981ae04fc066445d88fa11a4011845c88b31164010802f08dd1166232802908b1145626e80290919135e1c58380846309c411842838506070224bc51509ae125c01484f48a2b14742b080230a29147601780210a3916e62dc85bb89e6079427145b983e207ac2b645b78042145a2dac56b0112145a163c31b06320b1a0dcc00703710dae03c836a858b08740dbc007036d023e0478052822f0b140698284803b045c04a801c868b0414074427d83b209f2194c2a5056907f611681fd03c50a5e13c829706520eda174c1970689036e17480da83c3078415945b382e601622d8c317053d16be19b82650476078415845ad866e08e22d5c0c301910d0612f823a86270c4c08e40a18966028400c4331806a16ac1b9837d009d064619881910681163e1d9838086ff010411140dd81ba0dfa02fc05f010a091c1df83c104d60ecc0278001036d12ce00c801b0326163a04ec09d096516ae10985aa807300d401c45ab808e00e22d4c2a5046909f60fc827c89530a9425445a7866e0c222d2c21d0b41110610e82790881025e04b81ff0031168e132823a877b08041de45a184f206d22cfc3130289167601a806308a10f3e10e81b6874b03dc181c0c3079d045614283030441036e1d28113022a0254049818f01b6068c09b459b8562166619c823103c506360c683048b2f018c21a459587320de22c9c1fb00350f6604183d88b23064419883448af30a9417382b28a07012c2bc421787860ed2047c08f00ae05cc18282ff05ea085c11e436f80260dbc07343db8186039a11ac1fd04690f66081801687af038c09b43cf8212039a028c03500a10f360dc82bd078b0f441db43bd8226006a1d2c1130402007213fc27f01a909f613e81bc874707ec00c4305827a0c121b8c3a506e10e6e1d1839a86f70e8c1bd438987b60e221d0c3c5074100161eb800487730f5c1dc43b387ae0eca1b4c3d9077900161b48004868f0c5c281430b862e0c2a193c317064d0c8e18d8322867f0c6419f434586320d1a1a0c31906810bee18c834481c30c6c070428586360a12143c31b050d087e18e821e84430c741104223863a088a08ac2010229053e17d814e84930afc12483cd07870f3c1e144a983f2078a118c2310951163e085815887a30f141e8458d867a0afa2c5c1a1022204da29bc0e30019045608a801a8967026c0ac44a9845e0c1a1bfc0e502b10a261cc838484d70f6c1bf407185460a84135828880df12a4037806100e212ca254c53700ee01a425445378976019c29b4173827a05ca2c4c0bd0176058c0d44587805613da2c2c48f0a0b00ac28240cf819e04622c1c03b06eb0f5c1ba4305865a05ca127c22d049d053e0a7830505090e0e1e78382831f024c04a815882a70c640c8815282e304f40c78170864b0c5c1924309862e0c22281c1690611122e245802d0a211146044804e886b00d402743c98a060ea60118544868701d4259432b86320cac19f414582760512180c13d030a05c20a9c3310685050e1808158823b04ec0a1411b8236054c08e4377879e0dda1b5c23300a5050609d8140835f04f40b841ad835e051c0d6434f886a11441a7845286530dac1e442f787ae0ea210cc1530351059e18b81670651085610a82f704310c9e0b383268647034c135828486170c2c191439187b20e421ccc36b0731160615281e28aff0eb41c7c3c5071d0e4e1ed839286df0dbc1c94235846a078a2bec10501cd0c2618483248af7035c13780c8875f0f641d7436d87b20db22bcc04902b10df61ec837c86df0f6c1b7438b87ae0e2a068c31b01a20562070c0d30511036e07080db02b1) (ReplayFast.packedGroup 6 0x32030c2790366037c1de810b0a060a1c006812b01ee102202cc0df012e0ef404680170216140c006812f026202fa021c0010b7100260058009098a03d40214009801601642a9800b0011017e005855280b303dc021404d839e1692021c00b0086131429d802d0aa5010e0058001008601340fd859303d6128427184b706ca0b4c061839500be0e2c1dc8277037a07040e1821b04ba011c115828d05220322026c0430002002c02c84e3096e136c16981cd04f2017c00d801703fe020c02684e080bf040c1cd836480b307ac021404587360f6a021c00b008600041de856f09ba1514297804503f60e8c2c980830206042c1ed839707060f0c0f9856900ba14e417e82330ad6078c15382850382086c12a8246808b002c2a28001008615bc2b380450016006c0ff856b002e020c2b681cf009b08742d682170b410116005856d0ace09e426e810307b60e541c9838b07660f2c0f982bd0ad20b442b980450b4208742b582fd03a5011614982950b55010e005804183d207d426e403f80da04fc01b4001800200fc00581e909b900fe0fa8000801300b429d40018016000400483d2802b07ac272400981c6002c1768009008600fc25784a1098a01940b680c301ea005201fc0e305da0024021800b01f207ac2a9852f0a72030c039816d002b022c028400981be140c08580b08003002c000856f0a8e00b427240018016005426e80090002005600581eb03e6154c2b4800b0a8a14bc03580c301ee0bb407183bd002a010401f81c302ae040c08583db009a01c41ca81df0b4e0e2c158826d02c90056005852f0a8a011c06180e305da043c0a58149027e011408183db072a0dd41c58037007a032c01a820d04da14e415482fd046600540704045801614bc2a2804701c6006c2c981ff0ace088c2b5821d00c100fe005852f0a8a0284020856b0ace095410e805f0a72011413680588013070c0e5815709b6042c0fd804c8003002c26e84b7098a1284176803f02960524036813f01ea002400081fb03a1002600584a1096e038c176806d0292011c08781ff05fa013403d81af095e00240b683dc8003002c26d84a1096e011c07184e104460874030810307b60e541ba83b3000200da030c10f063604dc0cc83de807f0284005804100c209b402c81eb09c212dc26d803f095d016605080e305da043c04d81dd03be0ac4182801500b2055c09b80810139018602080a1001607ac27084a1098a12dc26d8259043a0116061813f01ea032c1c38391075e0da407381b505760912020c3a303b20cc4020403f84ba087404285bf00c20efc1e0826b07660004027400b88de07c40e281f1077a06ec01f804501c6002c04b81f1013e07942dc81630949011601f80450032023400d810303e2079425284b101ea084c01a83db027e01942c18394808b07c41de81bb03f600fc07581db001a07c409a810b002e04cc041808d016602ac022413583f600fc075809703b60034024822303e2027c1de828702d103ae01f81f105da03ac085801707ae04d4041808d016a02b4022c0ed03ca04b42528045096103ae01f81dd03e2050c0f284a501ea12c40618213027e01940b6803500761654075414381be0234021804b0092050c2d94043811a005c021853683a70cdc03d834083a30764026403f83e200fc0e2c1e50991058e275816309e100fe07a803e8377079427b416983b607942dc84f1088213aa01fc1f1007e04b208ac3770719027e2de81c503a613b201fc09f03860ef401f81ff045a006c085804d03c607441538285037900fe04f81c3077a05a400d8019021601340e88041037606f401f811482d3027c0e181f1077a07740ef81fb03a2038c176815902ae0034081810b00e205a419b82b104da099c11484c9038a131a133c4a5038a128a114c0c307b60e541c58165827e032a0abc0e305da0c6c006412d83ca07b4277409f83e2055c0f284b9094a1324096801b0032040c041809f07b613c41ca839705ee0f0c0f2821304aa16b40d884eb04de12040ec85b8825b0794096416384de084c10e8163036104b60f881ff09e207ec27584c9094a12e409f806d008e084c10e8255007a08a41bd83ba81c3006c085804d03b2038c0b282ed0b620ef409684b3056208e4153826901c20c820abc1f102ae00640418267096a12ac141849e84cf0064041801b020607c40f284b10972129402e81ab85120f6a0b5c15f0019043e0878017031204da0abc1f103fe079425884b9094a15f4278412d855e078a058c017016204da021c10b01c60bb40ec80df012e023400c81dd03be00542d9830505fe0bd415a82b1043e0514096829d008605ac0a140d580ce01dc292401583ba005402c40818312055c0a480d5014606ac14d82b1060a0cdc04080568267005c0588132817f170c0468019017e077413385b300b20bd41968591064e0d820b1c3a7075e1682026c0e305da056400683bd003200fc0b1804d03760d120b4c16904d20a8a0a1c2f902850a8e1a38325061a08e20b1c03f05da01340b1816902720a8c15681e304120934110431b802e04dc01f816300990c5e1c883da8593008c00f8526800300041e7429f8046007c2a6416585da0adc1598579027204d4153816501c20a7a154c173060a0aa415842a1866e09941b1411184ee0b22086c10d0221056618d83170541)) (q (ReplayFast.packedGroup 6 0x1a403f801d0136002c17282a5021a080400c82c70202071406e81ed01e504360b4802f03da04d206cc01d039a015a045c1f1091d007600580d9003a017c28b401d80d201fc17282a50402007400c82c70202024c04580dd01f2093206ec21507d60f8c1f481270321022e06e823f08ea022c23940d98016036412c851681b3002c06ac1f1014f1194038848e8017029c00580270372008c124808f80f2023a053c00b014e008c00384af098a001425040a783ca002a02bc1e50165014e01084c8809313bc009c1ed09b9002e00984dd001601aa009c05f0017002c009802581aa1372009c00f0016001c15281f1097200cc11a84f1010e071c06c400b8016009426e82a503fa061c17281b30026154c2b5852f038604fc039821d03be14e4119807900a608f411183ee804b003c01285a903e200ca012c00b001e07c4012403384ea12c2012c4c9094a04fc27880a7023e0b9414581b305560ae4019827506e2087425883d5046601e4171823d00a6088c20e401381c614dc2c581590092012c281810d04fd002e00780b300be003c22c800b004a134410c85408017023400780b308b2082400382e503660a94005823300f2032c02981c70446040415982b504da0c441388335060e082c02b836b041a054c04181b1074e0db41d781110025002e141800f0166002c089c1f109e1002e0f884c9096204fc01a80650426044c005803a85071294010852a84f7140c29b4275899212940cd848e84cf123c12ec1f10a2d08f60a28315067208f20d1c0d70402006c08180ef034606ea033c07300ce148a12cc05900e10866038821884ab07c42b6424d81e21342124c1e5048b079c26f4231891a025c270422b806a019401d40db891a061c23180db09cd087e166821f045e08e20e6c09b00e1023e119808e8337001c002407184020a941728071058e0732095c19b033e04aa114c18f0b19059628580010a9d000e001816482e305b40b841e1873205ae07a830282bb05740b541cd85ca04bc031810103c106e60dc81e5096e00041e441b983ca12dc017853e822304440dc4081827e020201ec375007901c615282ed040201c4163827b0399084607a807a839b0a9410081cd0b35083e09f84c8832306442ab82130a59064610782110a51054e0c8808d02a5086600f8510842f15140f884b88413116c235845f004611fa103c46f0ab100960128021097107fe08481050a2105a60f6851282af055c0b4851b005a125205dc0f1017503ae1aa80ea8073011c01c41b5841206d2002c0f5000903ae16780ea81f703ec23441e383c601cc03284ae83c7148403384a082eb05d4272414982da14e2092c149043102c60588123899e03ec26240e980d61372063c279079902060b680c30102049409180c701d20e1a0efc59d0b1e0b120eec46f00820f4a0b9c4ef097605cc018800109a5074e11984a883a309d417441cd80c604ba0e5c0cb05d6018c2d741c581260d7a052c14b028e02920c9c0ef032505c61f0817107c906ee13785aa836b093423841ab891614020d1c317070d066613c8193820a011209ec53303ca14d209dc13106560ad2045c13d027603d409f808a83130e1c063410b81ce042c21f41878136061622e846481ef03dc24e82c909f903de07b8485004e129207bc2c9005a13fa079c0f3099603bc26940f381e603dc2a841818312061c00b4175805e15ba0b9c4bb09de009c2484135826a13ba0abc169053e055a0b4c509053e12fa0b1c499004e130206ac01f075101a606a8163093601a4253416380ca0d0a06ac07301a9055e01384f2828706140b9413589a600a424840b3816604ce28a802f0b6d02ce26785550046143a040c0c302da02cc0c0812101020e7a098c32f067d04be1008580825b10840ba8430825715740f285648227071c1624057840e015a070c0e7069e038421c40e78676039a087c0ef0ac101ae0f5806a821703841a780eb81c203aa073c10b069e0384073410b86a20d541a6843a81d70d6c22b40e186ba0d4c07040e786a20d2c21b40e186b2115206fc4db000e123206cc3cf042e16b2065c3370b45032613a82b0817f02441b540b382da03a41ce8180816303f407f854e8157006c0c9801881430c34192409b83ca026a04ec1fb0379026e04d847b005e118204dc00108c2008c236408d854a07f2045c16d080d021612182be81030e2c063407b81860592038c11304020a9417382ca80d707cc0f88568808307bc020406384e608c202fc1f102590016061800480170ebc1b94005806a05b400283950a390006000800b08c6000400581eb090500061de800b0002017c27340618356165a02fc3bd001600040f5857080030004005805988ba1182028c28900a100060058001008714bc0f584a08003002c00080098aa607ac26240018002010c004805905a607a40f581e7012e002c27084db09ca137c0fd8251063a09240d1833b067a13a417782a080b3002c26e80590b26159a02cc0f703e6002c08183db072e0e0c2b385690746170c04185970a710006000804304f2002404b805905a607ac03084cc80b3017c000c0430012025c000800b00c607ac02c852e80c709e427084dd05a60186128821d009a0edc1da83d107860af41ec824680b306cc0ed8059039e025c00581eb00c215ac29c801701b2018c10e837f07ea) (ReplayFast.packedGroup 6 0x44089856a802300340f581e509c1003600e800d05b20cf41a4800b033a0042035c32b028e01bc18982b08023047c082806b061e0042044c55300a7041403d40118872049408f810508fa1042006c08900a613440f8808900220032044c1e5001a0d2400580930142047c00e82d704ae0cf40068349089a00bc0ce80a30872136c044821d0296088c22440a1803a00341a4800b0142014c04982d7067a040407a840a814702bc2c983a307f202d421c817f02ee11540c6842c8143003400781e502c9024e17d830f01a10076005801d0ae207c427b401d803a002c017808d83ca139a044c181035101f60f384fa803b0034005801d0002158a00ec00d00160072029c001001900760f280010ab50036006801d00a614642af802109e101ae208818b081d014e00e800d00d60cf403e82d900a607fc03dc07b021d014e029850c80fb003400e811080d70074006800b00ee158a02fc109045205aa00ec01d005e00a4051404b889a062c217401d821a0036006805f09e2002c27b833d09ba123c1a484c90066129409f808d00d600740ec80138026001c03e401d8426094c1a4853702ba012c04484230836028405c801c811b1324252813f09e2002c27b833d09ba0d24279808104de0b44227859f084902261298213084608dc20d407d894a001404784b080bf0034005803300be07941a484e109ce0b5c19e807d00d6128409f8425028a050408e833902b6007203ec4e109ce0cf41a484e301020c7c229811d02ce0c2c2128405018a113a02fc0db001b07c400581eb0692154c2b585170ae203fc19e805f04a601ac00681c303b2004c16283b107260c0a006c0e30aa614dc0af852f027e01cc211800d07e5017e2b5800b0ae20cf42a9805f00f90206098833f0656032203ec109074a01ee0c782be80d7062c18783d680bf15b41688570806701ac02f803309b901de27b80210a3d01d607782d50331003605b800c80df0674214841702f610da034c069025a10aa034c06902fa05ec2134069882605e420a405d80ba13bc03a84a480bb01dc0398530809f07c42b5401d81ce042c07080eb06ae10f200cc16d020206bc201401180021552005c04f0016004400e81850031013e02f801d01d1006621a827d0002080400c401b83ce132a00cc019003612a40da8068803b07ac0f2801d002200c402e401d8022007404b808d009e12da00ec01d0022079404d81e7096e10d413e80010402006400d809309be12a4117822100d30a940fc81c10b32045c080832880bb0004267404f83da12ea012c0250a2d00de0528160802300dc005804f03a609f4046801103e2132427984a504de075410980f5036215fc03d40118aa6145c26e85390a5e03e42da806100220012027c03700d6012201bc1eb0146002c01981d303ca008c01b808d09c100de2578251011212bc26284a103c604fc01a804f070209ac1ba83bf007600dc1138246806707ac124400b8016004c00ec00b03d6079426d401389d607c42b3400b8066080400c808300de02c400e800b002601f410b8111005601a426484f309ba129402e80d701de135c0dd401381020444015801302e503560f88554816301bc00e81b9005a00c4079406f800200ce0588267003a02c400582a500de03d40128157039209bc0f880f7006601ec11a838709e20ebc16240b1803a06e40168027014502062a481ed0a8901be264850d003e14f2033c1f10165018629c80610a5d0076037818301e2002c06a8111022a019c04080b1003a039208ac4dd09e6068c26441118aaa03760f884d081ab03c40378183021a00bc06a80db01ba07940f140dd805e007406e410d83d603ce0f284ce81e3000403740d9813e1372037c06f014f099c0f580a280df01bc05380d901e2008c06a80750046079404784de81e3020403a8073011e13ba06cc00b01b2008c06d800b01b2008c06a82e7027e080c1248079046608f41f840d981b21324072c1f10aa5036606c84dd011e017a06cc081036603640e7813f00d601e4119823d03b60fb206cc25509e5029e053802301b203760f284ae81b30364011819b01b7079426240d9804603560f284a0814f020405380b1896207c429c40a7800e09d40f880050aa5020629781f1094901c609f80fb022a00ea037c0570166017c03782cf001602cc0d981f109a2123c26484f3013e129413780fb01ae0e1c1c78389075e0eb41e381b70362089414c406f801602cc0f88275096208cc03c80cb016606cc11e81f109a21324279809f094a13e409f82dd03b6106200ec0ef0101002e005801d000201bc03881b9005a028e0f2848c80e301bc00e800b057207940f580da80df0074000800b04cd007600e8071030601f403781b9006200b426781ed09a501be00e807100fa029c00e8071030601bc00e807100be01f6119812e80e302cc02f80b303ca002c06a80b280df151401584dc80d304f401584b0803b007400582e500d201f403780710402006405581010106028c0dc8031005a12b426180f502e1028e080806f00fa028c053c05f0aa9028e07883eb0252049c1f383e301ca069a038c1ab00fe1612034c01d00d208040388151029a006404680a280d3002c0d5806900ff00c40dc40698a0a029a00ec01d01360b9415280d900fe01a407980b30162080400c82c70202071406e40f381b2))) (q (q (ReplayFast.packedGroup 6 0x132200cc00509dd0056002856880271374002c03703ca004c0f28001000a07ac2464005804e008c00281b900660b3c00c81e5002a0044003800b0052138200cc03303ca005400584c509ce0b5c25084e9027e097c05f820d095e05ac2ca822a800b00140208033002a002c04681e509c2094400a800709c21314005805f09d20cdc1778018800b00140fb803d03b206f413b801b002a002c25a84c1021203d4022401b83ee07640de828104ee053c00a809b000e038c176827b0342026409b813902060654076824f0036011401d403d807a01060f284b6807b00cc05f81e5007900be137802e807b005400584e7098a138c25084af01ea042402280c3027e00bc199828f0311001600281b880770054005807c800b079400784c501be091425080bf000a12ba00ac1e503d2005201bc11f000e01fa001c047000500be0b58309042100a612884e9066e0062012c2ed04ca072c0d2831880330694132836306ce164408e8068801b00f41ca4007800e003400bc555002707ac267400d83ca0374003c187000e0034009812309ba13140998593006e07ec27180c10156035c0f484af00320f4c00580ce8027003400380130b2607ec1d181030182020c01780f900c2154a009c133001b001c01981f1001a004c0f282cf0992123c06180ef03de13d400584f70606064c1ca8277071615ec27981d905d606f40fb8024802700340c3809708de164c01b81fb0746002c0aa80170232099419b81c1044206d41028238800f00341678007002600ec26e84c5005208c401884e7020a01ec19e84e905d6077201dc02f001a004c0998097000e0b3c2b581dd00160bac2b88573067a0222009c007001a0b3c0f88013012e11bc00582eb03ca009626484f109ee008427c401383ca07c4019848f00261322003c007004a131426d84e300ea139c018c00b03b90096003802f0ace15b40ee855300ea002c2b84007801a0b3c0f88007012e11bc00581e50049001e0f2809f091e13ac27981ef000e13d400584f6804b13c426e84c909ee13ac06c84f304de035c0124007820e001c0634021867a014a00bc2f300160bc2006c02d002e003404b8057022200b400580170692003404b803300420b840178029006212640ce8487023604140b6803a804300b400b800d012e02cc0458017069200b400680330062002c04b807705b206740108107096205b408d803b881a0c04207403184c201e40488055017a16240b78142802f005c04b80b303ca04440188017007613e4020805b00ba08b40654041802e00ec27c80310066098c19b823b0962129400584f702da014405d403b802e025c0334031806200d602084f48063005c04b81f5092d005e00b803f0062005c016800b006a026c01d81e509d2139c2708265066e0b6c12880b3006e136c10e821f088d00ee00b8035048a079401ac031002e00b423284f909e21374233803303960cdc02d8079094a12c410980350092123c01b84eb038e132409f801d007609b41bb83ab0361012601a845107020dd4107803a8063005c018803f81e61342018c017005a002c01f8049006213a427084e304a2075c059803304ca0cdc222823b03c6076c1fb83a3015a00740e883628093079401fc017005a13cc27c84dd0092099419b823b094a12c4109803500ca13241378070802f07ac00b403783b210d404a403185b60b7c2ba401781aa013c01680170066002c0f880590ae615c424181cb04ca0cdc02d80790a7214bc01a80fd090601642a9801d027e09b41398063028a08e4106803b06f20dcc1c783d106fa03342cb81270242021420f4017809e00b401b803f001600cc0f8856d0ae60b541328337047614bc29c8031002e0e8c0418553003a165c1368385071e03ea00bc56d03b6159c13c821d002e0dfc22140318ada070c0e785670062164a01fc00b03e215c201bc0d500420972018c09d0646007200bc0170206034c22583ff0486090416083c50b4100b6018802d040d00c601681ef03d21552016c46f008205d2012c2970099000e001803e803b040415b4011803a004400680250a9613c4015855e804b00740088025005a00c426a4025801a007400884bd005e150a00ec011004a0074278801f0002146200ec011004a00740168025801a004425e854b00460004283401d804e00042494011804a012c12d8011001a0d240058037067a06b4095806b09a2007c00e406b86920b6421c82fb0b2204c4035401d869204ac0d68511003a002c21982fb061e065c00b403780160282012c001001600440258025001a024c19e819f069200dc14582d1010201bc043808a806f0d24134800b01260cf412d803701da07c424784f30992021c061816b02120dbc1cb8393000e0f0c1e584eb04960b0c0ec821b04ee06fa01bc00b01260cf40cf825b069204ec21981f1006e123a012c011001a0092050c5870ac500de043803707f9024e27b801f0002147a012c0010049012e0068011042d00761a482688023003400882e1023e095c1a481ad033a09a42174011801a004400e81b904ae0d24134804a803b000400881eb001a0d240058163067a024c134825706920072049c00b02c6122402f84b480df100401b8438802307ac006800b05ae1364000800b0021012e0d6812b085d0076226804b05f6065c05483fa80230b5c0b1400d801a) (ReplayFast.packedGroup 3 0x7cc002800903e20052004c00d03da004a002c01100360024008801903e2023c0398004803707c4021401983e200d2002c02701fe00140288302801300440f88008801b00640118025005e011c009821300da04fc006816a80330064008c0410022006a002c0050291011600284f68083001425c403d800a12c201dc00509f100de00284f0806b00142a2402f800a1292014c0050ae1009e0028538804b00142644023800a123a008c005091e001425284c9000a13741098035000a001c23282ed027e009c011822b002212c427c80790049009e0f083788047001409f822b017e12c200dc00509ba13cc24784a5005e)) (q (ReplayFast.packedGroup 2 0x9401980050026011400080070082043c1ca8375000600dc17e803d007200ba001c0ef0186004c0878395071615ec2dd837508de002401d833705d60014009846f0002001c020802f003a09b4001400985b20082002c0a70062001401481f100890016004801f00090026009800f03da0032002c00f0012) (ReplayFast.packedGroup 1 0x140008003001600b2001c0050002000c00b81f1007d000e00180050002001c00c802b0007))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok11428 : (runProg 5 (evenMask 217) (s11428,get4 s11428 0) p11428).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H3_R1_H1_R1_H2_R1_H4_R1_H4_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z306 := (m.upC 6 0 [7, 2, 22] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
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
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z578 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z672 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z673 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z685 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z733 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z754 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z760 := (m.upC 14 1 [15, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z909 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1066 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1097 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1100 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1103 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1106 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1109 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1112 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1220 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1361 := (m.pinC 26 1 (by decide))
  have Z1379 := (m.upC 26 1 [27, 30] (by decide))
  have Z1380 := (m.upC 26 1 [27, 18] (by decide))
  have Z1381 := (m.upC 26 1 [27, 10] (by decide))
  have Z1383 := (m.upC 26 1 [24, 30] (by decide))
  have Z1384 := (m.upC 26 1 [24, 18] (by decide))
  have Z1385 := (m.upC 26 1 [24, 10] (by decide))
  have Z1387 := (m.upC 26 1 [30, 18] (by decide))
  have Z1388 := (m.upC 26 1 [30, 10] (by decide))
  have Z1390 := (m.upC 26 1 [18, 10] (by decide))
  have Z1393 := (m.lowC 26 1 [27, 24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1489 := (m.upC 28 1 [30, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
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
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1874 := (m.upC 36 0 [37, 32] (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1876 := (m.upC 36 0 [37, 52] (by decide))
  have Z1877 := (m.upC 36 0 [37, 4] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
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
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2027 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2130 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2245 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2248 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2403 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2407 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2441 := (m.upC 47 0 [46, 43, 63] (by decide))
  have Z2442 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2443 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2445 := (m.upC 47 0 [46, 63, 15] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2578 := (m.upC 49 1 [51, 53, 57] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2831 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2864 := (m.upC 55 0 [54, 51, 63] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2867 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2868 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2877 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2879 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3069 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3282 := (m.upC 63 0 [59, 55, 31] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z4909 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 50, 55] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [24] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [58] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [24] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [58] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [24] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [58] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [24] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [58] 0 1 (by decide))
  have Z6122 := (m.poolC false [6, 23] [24] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 23] [58] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [24] 1 0 (by decide))
  have Z6138 := (m.poolC false [6, 39] [24] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 39] [58] 0 1 (by decide))
  have Z6202 := (m.poolC false [9, 39] [24] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 39] [24] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 39] [24] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [58] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 33] [24] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 39] [24] 1 0 (by decide))
  have Z6464 := (m.poolC false [23, 39] [58] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [24] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [58] 0 1 (by decide))
  have Z6884 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 45, 54] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 39, 46] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  intro h8 h21 h30 h38 h44 h66 h68 h85 h98 h104 h108
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u21 := posOk (f:=f) (i:=21) ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mpr h21)
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u38 := posOk (f:=f) (i:=38) ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mpr h38)
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u66 := posOk (f:=f) (i:=66) ((cell (p:=z) (x:=1) (s:=1) (by decide) (by decide)).mpr h66)
  have u68 := posOk (f:=f) (i:=68) ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mpr h68)
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u67 := (R u66 (R u65 Z19 65) 66)
  have u69 := (R u66 (R u65 Z20 65) 66)
  have u73 := (R u66 (R u65 Z21 65) 66)
  have u81 := (R u66 (R u65 Z22 65) 66)
  have u97 := (R u66 (R u65 Z23 65) 66)
  have u2 := (R u66 Z35 66)
  have u70 := (R u68 (R u66 (R u65 Z62 65) 66) 68)
  have u74 := (R u68 (R u66 (R u65 Z63 65) 66) 68)
  have u82 := (R u68 (R u66 (R u65 Z64 65) 66) 68)
  have u4 := (R u68 Z141 68)
  have u72 := (R u8 Z353 8)
  have u91 := Z1361
  have u94 := (R u30 Z1500 30)
  have u37 := Z1871
  have u101 := Z1872
  have u39 := (R u38 (R u37 Z1873 37) 38)
  have u33 := (R u38 (R u37 Z1874 37) 38)
  have u45 := (R u38 (R u37 Z1875 37) 38)
  have u53 := (R u38 (R u37 Z1876 37) 38)
  have u5 := (R u38 (R u37 Z1877 37) 38)
  have u102 := (R u38 Z1905 38)
  have u121 := Z2913
  have good : Claims4 f s11428 := ⟨⟨⟨⟨⟨(R u1 Z9 1),(R u101 Z2000 101),Z5309,(R u1 Z9 1)⟩,⟨(R (R (R Z723 u70 70) u74 74) u94 94),Z2630,(R (R Z6538 u98 98) u104 104),(R (R (R Z723 u70 70) u74 74) u94 94)⟩,⟨(R (R (R (R Z1142 u70 70) u82 82) u85 85) u94 94),(R u121 Z2941 121),Z7070,(R (R (R (R Z1142 u70 70) u82 82) u85 85) u94 94)⟩,⟨(R u30 Z1521 30),Z3445,(R u30 Z1521 30),(R u30 Z1521 30)⟩⟩,⟨⟨(R u8 Z356 8),(R Z2219 u108 108),Z5636,(R u8 Z356 8)⟩,⟨Z768,Z2698,(R (R (R Z6907 u70 70) u74 74) u98 98),Z768⟩,⟨(R u8 Z1207 8),Z3096,(R (R Z7178 u74 74) u98 98),(R u8 Z1207 8)⟩,⟨Z1640,Z3603,Z1640,Z1640⟩⟩,⟨⟨(R u91 Z557 91),Z2389,Z5763,(R u91 Z557 91)⟩,⟨(R Z829 u72 72),(R Z2831 u39 39),(R Z6944 u70 70),(R Z829 u72 72)⟩,⟨(R (R (R Z1354 u74 74) u82 82) u94 94),Z3259,(R Z7426 u104 104),(R (R (R Z1354 u74 74) u82 82) u94 94)⟩,⟨(R (R Z1817 u67 67) u97 97),Z3753,(R (R Z1817 u67 67) u97 97),(R (R Z1817 u67 67) u97 97)⟩⟩,⟨⟨(R u30 Z674 30),Z2465,(R (R Z6062 u70 70) u98 98),(R u30 Z674 30)⟩,⟨Z1033,Z2879,(R (R Z6996 u70 70) u98 98),Z1033⟩,⟨(R u91 Z1424 91),Z3312,(R Z7664 u104 104),(R u91 Z1424 91)⟩,⟨(R u101 Z1901 101),Z5058,(R u101 Z1901 101),(R u101 Z1901 101)⟩⟩⟩,⟨⟨⟨(R u68 (R u66 Z182 66) 68),(R u121 Z2102 121),Z5468,(R u68 (R u66 Z182 66) 68)⟩,⟨Z739,Z2646,(R Z6886 u70 70),Z739⟩,⟨(R u21 Z1164 21),(R u121 Z2973 121),Z7078,(R u21 Z1164 21)⟩,⟨(R u91 Z1585 91),Z3489,(R u91 Z1585 91),(R u91 Z1585 91)⟩⟩,⟨⟨(R u8 Z363 8),(R u44 Z2245 44),Z5659,(R u8 Z363 8)⟩,⟨(R u8 Z785 8),(R u101 Z2734 101),(R Z6917 u70 70),(R u8 Z785 8)⟩,⟨(R u8 Z1221 8),(R Z3103 u108 108),(R (R Z7228 u74 74) u98 98),(R u8 Z1221 8)⟩,⟨(R Z1654 u94 94),Z3635,(R Z1654 u94 94),(R Z1654 u94 94)⟩⟩,⟨⟨(R u68 Z596 68),(R (R Z2406 u39 39) u45 45),Z5834,(R u68 Z596 68)⟩,⟨(R Z906 u2 2),Z2854,(R (R (R Z6951 u70 70) u82 82) u104 104),(R Z906 u2 2)⟩,⟨(R u91 Z1380 91),Z3264,(R Z7462 u104 104),(R u91 Z1380 91)⟩,⟨Z1821,Z3799,Z1821,Z1821⟩⟩,⟨⟨(R u30 Z681 30),(R (R Z2486 u104 104) u108 108),Z6122,(R u30 Z681 30)⟩,⟨(R (R u21 (R Z1066 u5 5) 21) u53 53),Z2892,(R (R Z7000 u70 70) u98 98),(R (R u21 (R Z1066 u5 5) 21) u53 53)⟩,⟨(R u91 Z1430 91),Z3321,(R (R Z7742 u98 98) u104 104),(R u91 Z1430 91)⟩,⟨(R u38 (R u37 Z1908 37) 38),Z5093,(R u38 (R u37 Z1908 37) 38),(R u38 (R u37 Z1908 37) 38)⟩⟩⟩,⟨⟨⟨(R u8 Z306 8),(R u44 Z2130 44),Z5583,(R u8 Z306 8)⟩,⟨Z754,Z2656,(R Z6895 u70 70),Z754⟩,⟨Z1183,(R u121 Z2977 121),(R Z7110 u104 104),Z1183⟩,⟨(R u91 Z1592 91),Z3517,(R u91 Z1592 91),(R u91 Z1592 91)⟩⟩,⟨⟨(R u8 Z373 8),(R u101 Z2310 101),Z5736,(R u8 Z373 8)⟩,⟨Z809,(R Z2800 u102 102),(R (R Z6924 u70 70) u104 104),Z809⟩,⟨Z1234,(R u121 Z3144 121),(R (R Z7266 u74 74) u104 104),Z1234⟩,⟨(R (R Z1736 u2 2) u33 33),Z3644,(R (R Z1736 u2 2) u33 33),(R (R Z1736 u2 2) u33 33)⟩⟩,⟨⟨(R (R Z643 u5 5) u45 45),(R u44 Z2440 44),Z5869,(R (R Z643 u5 5) u45 45)⟩,⟨(R u91 Z971 91),Z2864,(R (R Z6974 u70 70) u104 104),(R u91 Z971 91)⟩,⟨(R u91 Z1385 91),Z3269,(R Z7506 u82 82),(R u91 Z1385 91)⟩,⟨(R u44 Z1829 44),Z3824,(R u44 Z1829 44),(R u44 Z1829 44)⟩⟩,⟨⟨(R u30 Z687 30),Z2568,(R Z6140 u104 104),(R u30 Z687 30)⟩,⟨(R u30 (R u21 Z1097 21) 30),(R Z2910 u104 104),(R (R Z7011 u70 70) u104 104),(R u30 (R u21 Z1097 21) 30)⟩,⟨(R (R Z1494 u85 85) u94 94),Z3399,(R (R Z7746 u98 98) u104 104),(R (R Z1494 u85 85) u94 94)⟩,⟨(R u38 (R u37 Z1912 37) 38),Z5123,(R u38 (R u37 Z1912 37) 38),(R u38 (R u37 Z1912 37) 38)⟩⟩⟩,⟨⟨⟨(R (R (R Z348 u67 67) u69 69) u72 72),(R (R (R Z2169 u74 74) u98 98) u108 108),Z5613,(R (R (R Z348 u67 67) u69 69) u72 72)⟩,⟨Z760,Z2673,(R Z6899 u70 70),Z760⟩,⟨(R Z1196 u85 85),(R u121 (R u91 Z3038 91) 121),(R Z7147 u104 104),(R Z1196 u85 85)⟩,⟨Z1606,Z3524,Z1606,Z1606⟩⟩,⟨⟨(R Z481 u2 2),(R Z2376 u102 102),Z5749,(R Z481 u2 2)⟩,⟨Z822,Z2806,(R (R Z6938 u70 70) u104 104),Z822⟩,⟨(R Z1253 u72 72),Z3201,(R (R Z7354 u98 98) u104 104),(R Z1253 u72 72)⟩,⟨(R (R Z1788 u33 33) u39 39),Z3727,(R (R Z1788 u33 33) u39 39),(R (R Z1788 u33 33) u39 39)⟩⟩,⟨⟨(R (R Z670 u69 69) u73 73),Z2444,(R Z6030 u70 70),(R (R Z670 u69 69) u73 73)⟩,⟨(R u68 Z1021 68),Z2868,(R Z6980 u70 70),(R u68 Z1021 68)⟩,⟨(R u91 Z1393 91),Z3277,(R Z7649 u98 98),(R u91 Z1393 91)⟩,⟨(R u68 Z1854 68),Z3866,(R u68 Z1854 68),(R u68 Z1854 68)⟩⟩,⟨⟨Z701,Z2600,(R (R Z6372 u82 82) u104 104),Z701⟩,⟨(R u30 (R u21 Z1103 21) 30),(R u121 Z2935 121),(R (R Z7015 u70 70) u104 104),(R u30 (R u21 Z1103 21) 30)⟩,⟨(R u30 Z1504 30),Z3418,(R u30 Z1504 30),(R u30 Z1504 30)⟩,⟨(R u101 Z1996 101),Z5189,(R u101 Z1996 101),(R u101 Z1996 101)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R u38 (R u8 Z2027 8) 38),Z5315,(R u1 Z15 1)⟩,⟨Z724,Z2632,(R (R Z6540 u98 98) u104 104),Z724⟩,⟨Z1148,(R u121 Z2942 121),(R Z7072 u98 98),Z1148⟩,⟨(R u30 Z1526 30),Z3446,(R u30 Z1526 30),(R u30 Z1526 30)⟩⟩,⟨⟨(R u8 Z357 8),(R Z2221 u108 108),Z5637,(R u8 Z357 8)⟩,⟨Z773,Z2699,(R (R Z6908 u70 70) u74 74),Z773⟩,⟨(R u8 Z1209 8),(R Z3099 u108 108),(R (R Z7180 u74 74) u104 104),(R u8 Z1209 8)⟩,⟨Z1649,Z3613,Z1649,Z1649⟩⟩,⟨⟨(R (R Z560 u67 67) u73 73),Z2392,Z5764,(R (R Z560 u67 67) u73 73)⟩,⟨(R u21 (R u1 Z836 1) 21),(R (R Z2832 u39 39) u53 53),(R (R Z6947 u70 70) u82 82),(R u21 (R u1 Z836 1) 21)⟩,⟨(R (R Z1355 u82 82) u94 94),Z3260,Z7429,(R (R Z1355 u82 82) u94 94)⟩,⟨Z1818,Z3754,Z1818,Z1818⟩⟩,⟨⟨Z676,Z2471,(R (R Z6064 u70 70) u98 98),Z676⟩,⟨(R u68 Z1034 68),Z2882,(R (R Z6997 u70 70) u98 98),(R u68 Z1034 68)⟩,⟨(R u91 Z1426 91),Z3314,(R Z7665 u104 104),(R u91 Z1426 91)⟩,⟨(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u102 102),Z5073,(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u102 102),(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u102 102)⟩⟩⟩,⟨⟨⟨(R u68 (R u66 Z183 66) 68),(R (R Z2112 u73 73) u97 97),Z5505,(R u68 (R u66 Z183 66) 68)⟩,⟨Z751,Z2647,(R Z6889 u70 70),Z751⟩,⟨Z1180,(R u121 Z2974 121),(R (R Z7085 u82 82) u98 98),Z1180⟩,⟨(R u91 Z1586 91),Z3491,(R u91 Z1586 91),(R u91 Z1586 91)⟩⟩,⟨⟨(R u8 Z367 8),(R u44 Z2248 44),Z5691,(R u8 Z367 8)⟩,⟨Z804,Z2753,(R (R Z6918 u70 70) u82 82),Z804⟩,⟨Z1228,(R u121 Z3132 121),(R (R Z7230 u74 74) u104 104),Z1228⟩,⟨(R Z1655 u94 94),Z3637,(R Z1655 u94 94),(R Z1655 u94 94)⟩⟩,⟨⟨(R u68 Z608 68),(R Z2407 u39 39),Z5843,(R u68 Z608 68)⟩,⟨(R Z908 u2 2),Z2855,(R (R Z6953 u70 70) u82 82),(R Z908 u2 2)⟩,⟨(R u91 Z1381 91),Z3265,(R Z7463 u104 104),(R u91 Z1381 91)⟩,⟨(R u44 Z1823 44),Z3820,(R u44 Z1823 44),(R u44 Z1823 44)⟩⟩,⟨⟨Z682,(R u121 Z2516 121),Z6124,Z682⟩,⟨(R (R u21 (R Z1067 u5 5) 21) u53 53),Z2896,(R (R Z7001 u70 70) u104 104),(R (R u21 (R Z1067 u5 5) 21) u53 53)⟩,⟨Z1446,Z3326,(R (R Z7743 u98 98) u104 104),Z1446⟩,⟨(R u38 (R u37 Z1909 37) 38),Z5098,(R u38 (R u37 Z1909 37) 38),(R u38 (R u37 Z1909 37) 38)⟩⟩⟩,⟨⟨⟨(R (R Z326 u5 5) u39 39),(R u44 Z2132 44),Z5591,(R (R Z326 u5 5) u39 39)⟩,⟨Z755,Z2659,(R Z6896 u70 70),Z755⟩,⟨Z1184,(R u121 Z2981 121),Z7112,Z1184⟩,⟨(R u91 Z1596 91),Z3519,(R u91 Z1596 91),(R u91 Z1596 91)⟩⟩,⟨⟨(R u8 (R Z379 u4 4) 8),(R u101 Z2311 101),Z5737,(R u8 (R Z379 u4 4) 8)⟩,⟨Z810,(R Z2802 u102 102),(R Z6926 u70 70),Z810⟩,⟨(R Z1248 u72 72),Z3158,(R Z7297 u98 98),(R Z1248 u72 72)⟩,⟨Z1765,Z3645,Z1765,Z1765⟩⟩,⟨⟨(R (R Z666 u69 69) u73 73),(R u44 Z2441 44),Z5870,(R (R Z666 u69 69) u73 73)⟩,⟨(R u91 Z980 91),Z2865,(R Z6976 u70 70),(R u91 Z980 91)⟩,⟨(R u91 Z1387 91),Z3271,(R (R (R Z7523 u82 82) u98 98) u104 104),(R u91 Z1387 91)⟩,⟨Z1830,Z3825,Z1830,Z1830⟩⟩,⟨⟨(R u30 Z688 30),Z2578,(R (R Z6202 u74 74) u104 104),(R u30 Z688 30)⟩,⟨(R u21 Z1098 21),(R Z2911 u104 104),(R (R Z7012 u70 70) u104 104),(R u21 Z1098 21)⟩,⟨(R (R Z1495 u85 85) u94 94),Z3412,(R (R Z7747 u98 98) u104 104),(R (R Z1495 u85 85) u94 94)⟩,⟨(R u38 (R u37 Z1914 37) 38),Z5126,(R u38 (R u37 Z1914 37) 38),(R u38 (R u37 Z1914 37) 38)⟩⟩⟩,⟨⟨⟨(R (R (R Z349 u67 67) u69 69) u72 72),Z2170,Z5624,(R (R (R Z349 u67 67) u69 69) u72 72)⟩,⟨Z761,Z2676,(R (R Z6901 u70 70) u74 74),Z761⟩,⟨(R Z1197 u85 85),(R u121 (R u91 Z3040 91) 121),(R Z7148 u104 104),(R Z1197 u85 85)⟩,⟨(R u30 Z1620 30),Z3525,(R u30 Z1620 30),(R u30 Z1620 30)⟩⟩,⟨⟨(R Z484 u2 2),(R Z2379 u102 102),Z5750,(R Z484 u2 2)⟩,⟨(R Z825 u72 72),Z2824,(R Z6940 u70 70),(R Z825 u72 72)⟩,⟨(R u121 (R u91 Z1284 91) 121),Z3211,(R (R Z7401 u82 82) u98 98),(R u121 (R u91 Z1284 91) 121)⟩,⟨(R (R Z1813 u67 67) u97 97),Z3732,(R (R Z1813 u67 67) u97 97),(R (R Z1813 u67 67) u97 97)⟩⟩,⟨⟨Z671,Z2445,(R Z6032 u70 70),Z671⟩,⟨Z1022,Z2869,(R (R Z6992 u70 70) u98 98),Z1022⟩,⟨(R u91 Z1421 91),Z3279,(R Z7650 u98 98),(R u91 Z1421 91)⟩,⟨(R (R (R Z1865 u98 98) u104 104) u108 108),Z3868,(R (R (R Z1865 u98 98) u104 104) u108 108),(R (R (R Z1865 u98 98) u104 104) u108 108)⟩⟩,⟨⟨(R (R (R Z718 u70 70) u74 74) u94 94),Z2621,(R Z6454 u98 98),(R (R (R Z718 u70 70) u74 74) u94 94)⟩,⟨(R u30 Z1106 30),(R u121 Z2938 121),(R Z7025 u70 70),(R u30 Z1106 30)⟩,⟨(R u30 Z1507 30),Z3420,(R u30 Z1507 30),(R u30 Z1507 30)⟩,⟨(R u101 Z1997 101),Z5294,(R u101 Z1997 101),(R u101 Z1997 101)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u5 5) u33 33),(R u121 Z2093 121),Z5414,(R (R (R (R u1 Z18 1) u2 2) u5 5) u33 33)⟩,⟨Z728,Z2642,(R (R Z6884 u70 70) u74 74),Z728⟩,⟨(R u21 Z1152 21),(R u121 Z2943 121),(R Z7074 u104 104),(R u21 Z1152 21)⟩,⟨(R u91 Z1580 91),Z3447,(R u91 Z1580 91),(R u91 Z1580 91)⟩⟩,⟨⟨(R u8 Z361 8),(R u44 Z2226 44),Z5649,(R u8 Z361 8)⟩,⟨Z775,(R u101 Z2729 101),(R (R (R Z6909 u70 70) u74 74) u104 104),Z775⟩,⟨(R u8 Z1218 8),(R Z3101 u108 108),(R Z7182 u74 74),(R u8 Z1218 8)⟩,⟨Z1652,Z3620,Z1652,Z1652⟩⟩,⟨⟨Z565,(R (R Z2403 u39 39) u45 45),Z5770,Z565⟩,⟨Z898,Z2839,(R (R (R Z6949 u70 70) u82 82) u98 98),Z898⟩,⟨(R (R (R Z1358 u74 74) u82 82) u94 94),Z3262,(R (R Z7445 u98 98) u104 104),(R (R (R Z1358 u74 74) u82 82) u94 94)⟩,⟨Z1819,Z3756,Z1819,Z1819⟩⟩,⟨⟨(R u30 Z677 30),Z2477,(R (R Z6070 u70 70) u104 104),(R u30 Z677 30)⟩,⟨(R u68 Z1035 68),Z2886,(R (R Z6998 u70 70) u98 98),(R u68 Z1035 68)⟩,⟨(R u91 Z1427 91),Z3315,(R Z7666 u104 104),(R u91 Z1427 91)⟩,⟨(R u38 (R u37 Z1906 37) 38),Z5090,(R u38 (R u37 Z1906 37) 38),(R u38 (R u37 Z1906 37) 38)⟩⟩⟩,⟨⟨⟨(R (R u68 (R Z192 u67 67) 68) u72 72),Z2117,Z5528,(R (R u68 (R Z192 u67 67) 68) u72 72)⟩,⟨Z752,Z2649,(R (R Z6891 u70 70) u98 98),Z752⟩,⟨Z1181,(R u121 Z2975 121),(R (R Z7087 u82 82) u104 104),Z1181⟩,⟨(R u91 Z1590 91),Z3493,(R u91 Z1590 91),(R u91 Z1590 91)⟩⟩,⟨⟨(R u8 Z368 8),(R u101 Z2304 101),Z5704,(R u8 Z368 8)⟩,⟨Z806,Z2786,(R Z6920 u70 70),Z806⟩,⟨Z1229,(R u121 Z3138 121),(R Z7232 u74 74),Z1229⟩,⟨(R Z1656 u94 94),Z3639,(R Z1656 u94 94),(R Z1656 u94 94)⟩⟩,⟨⟨(R (R Z614 u74 74) u108 108),Z2421,Z5849,(R (R Z614 u74 74) u108 108)⟩,⟨(R Z909 u2 2),Z2857,(R (R Z6954 u70 70) u82 82),(R Z909 u2 2)⟩,⟨(R u91 Z1383 91),Z3266,(R Z7464 u104 104),(R u91 Z1383 91)⟩,⟨Z1824,Z3822,Z1824,Z1824⟩⟩,⟨⟨(R u30 Z683 30),Z2541,(R Z6130 u98 98),(R u30 Z683 30)⟩,⟨Z1095,Z2898,(R Z7005 u70 70),Z1095⟩,⟨(R u30 (R u21 Z1455 21) 30),Z3382,(R (R Z7744 u98 98) u104 104),(R u30 (R u21 Z1455 21) 30)⟩,⟨(R u38 (R u37 Z1910 37) 38),Z5117,(R u38 (R u37 Z1910 37) 38),(R u38 (R u37 Z1910 37) 38)⟩⟩⟩,⟨⟨⟨Z346,(R (R (R Z2165 u74 74) u98 98) u108 108),Z5601,Z346⟩,⟨Z758,Z2666,(R Z6897 u70 70),Z758⟩,⟨Z1193,(R u121 Z2982 121),Z7115,Z1193⟩,⟨(R u91 Z1597 91),Z3521,(R u91 Z1597 91),(R u91 Z1597 91)⟩⟩,⟨⟨(R u1 Z411 1),(R u101 Z2317 101),Z5747,(R u1 Z411 1)⟩,⟨Z813,(R Z2803 u102 102),(R (R Z6932 u70 70) u82 82),Z813⟩,⟨(R Z1250 u72 72),Z3192,(R Z7299 u104 104),(R Z1250 u72 72)⟩,⟨(R (R Z1786 u33 33) u39 39),Z3647,(R (R Z1786 u33 33) u39 39),(R (R Z1786 u33 33) u39 39)⟩⟩,⟨⟨(R Z668 u69 69),(R u44 Z2442 44),Z5871,(R Z668 u69 69)⟩,⟨(R (R Z985 u67 67) u81 81),Z2866,(R Z6977 u70 70),(R (R Z985 u67 67) u81 81)⟩,⟨(R u91 Z1388 91),Z3273,(R (R Z7644 u98 98) u104 104),(R u91 Z1388 91)⟩,⟨(R u44 Z1832 44),Z3832,(R u44 Z1832 44),(R u44 Z1832 44)⟩⟩,⟨⟨(R u30 Z690 30),(R (R Z2591 u82 82) u98 98),(R Z6262 u104 104),(R u30 Z690 30)⟩,⟨(R u30 (R u21 Z1100 21) 30),(R u121 Z2931 121),(R (R Z7013 u70 70) u104 104),(R u30 (R u21 Z1100 21) 30)⟩,⟨(R u30 Z1501 30),Z3415,(R Z7764 u98 98),(R u30 Z1501 30)⟩,⟨(R u38 (R u37 Z1915 37) 38),Z5149,(R u38 (R u37 Z1915 37) 38),(R u38 (R u37 Z1915 37) 38)⟩⟩⟩,⟨⟨⟨(R (R Z350 u69 69) u72 72),(R u44 Z2175 44),Z5628,(R (R Z350 u69 69) u72 72)⟩,⟨Z764,Z2687,(R (R Z6902 u70 70) u74 74),Z764⟩,⟨(R Z1198 u85 85),(R u121 (R u91 Z3041 91) 121),(R Z7149 u104 104),(R Z1198 u85 85)⟩,⟨(R u30 Z1621 30),Z3598,(R u30 Z1621 30),(R u30 Z1621 30)⟩⟩,⟨⟨(R Z485 u2 2),(R Z2380 u102 102),Z5751,(R Z485 u2 2)⟩,⟨(R Z827 u72 72),(R (R Z2829 u39 39) u53 53),(R Z6941 u70 70),(R Z827 u72 72)⟩,⟨(R u121 (R u91 Z1293 91) 121),Z3219,(R (R Z7403 u82 82) u104 104),(R u121 (R u91 Z1293 91) 121)⟩,⟨(R (R Z1814 u67 67) u97 97),Z3750,(R (R Z1814 u67 67) u97 97),(R (R Z1814 u67 67) u97 97)⟩⟩,⟨⟨Z672,(R u44 Z2453 44),(R Z6054 u70 70),Z672⟩,⟨(R u68 Z1025 68),Z2877,(R (R (R Z6993 u70 70) u98 98) u104 104),(R u68 Z1025 68)⟩,⟨(R u91 Z1422 91),Z3282,(R Z7651 u98 98),(R u91 Z1422 91)⟩,⟨(R u101 Z1895 101),Z4909,(R u101 Z1895 101),(R u101 Z1895 101)⟩⟩,⟨⟨(R (R Z721 u70 70) u94 94),Z2626,(R Z6462 u104 104),(R (R Z721 u70 70) u94 94)⟩,⟨(R u30 Z1109 30),(R u121 Z2939 121),(R Z7038 u74 74),(R u30 Z1109 30)⟩,⟨(R u30 Z1513 30),Z3441,(R u30 Z1513 30),(R u30 Z1513 30)⟩,⟨(R u101 Z1998 101),Z5297,(R u101 Z1998 101),(R u101 Z1998 101)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z101 1),(R u121 Z2096 121),Z5431,(R u1 Z101 1)⟩,⟨Z733,Z2645,(R Z6885 u70 70),Z733⟩,⟨Z1158,(R u121 Z2945 121),Z7077,Z1158⟩,⟨(R u91 Z1584 91),Z3488,(R u91 Z1584 91),(R u91 Z1584 91)⟩⟩,⟨⟨(R u8 Z362 8),(R u44 Z2227 44),Z5656,(R u8 Z362 8)⟩,⟨Z777,(R u101 Z2732 101),(R (R Z6911 u70 70) u74 74),Z777⟩,⟨(R u8 Z1220 8),(R Z3102 u108 108),(R (R Z7194 u74 74) u104 104),(R u8 Z1220 8)⟩,⟨(R Z1653 u94 94),Z3632,(R Z1653 u94 94),(R Z1653 u94 94)⟩⟩,⟨⟨(R u44 Z578 44),(R (R Z2404 u39 39) u45 45),Z5819,(R u44 Z578 44)⟩,⟨(R Z904 u2 2),Z2853,(R (R Z6950 u70 70) u82 82),(R Z904 u2 2)⟩,⟨(R u91 Z1379 91),Z3263,(R Z7450 u98 98),(R u91 Z1379 91)⟩,⟨(R u44 Z1820 44),Z3794,(R u44 Z1820 44),(R u44 Z1820 44)⟩⟩,⟨⟨(R u30 Z679 30),(R (R Z2482 u104 104) u108 108),(R (R Z6072 u70 70) u104 104),(R u30 Z679 30)⟩,⟨(R (R u21 (R Z1065 u5 5) 21) u53 53),Z2889,(R (R Z6999 u70 70) u98 98),(R (R u21 (R Z1065 u5 5) 21) u53 53)⟩,⟨(R u91 Z1429 91),Z3316,(R (R Z7733 u98 98) u104 104),(R u91 Z1429 91)⟩,⟨(R u38 (R u37 Z1907 37) 38),Z5091,(R u38 (R u37 Z1907 37) 38),(R u38 (R u37 Z1907 37) 38)⟩⟩⟩,⟨⟨⟨Z300,(R u44 Z2128 44),Z5538,Z300⟩,⟨Z753,Z2651,(R (R Z6893 u70 70) u104 104),Z753⟩,⟨Z1182,(R u121 Z2976 121),(R Z7108 u98 98),Z1182⟩,⟨(R u91 Z1591 91),Z3495,(R u91 Z1591 91),(R u91 Z1591 91)⟩⟩,⟨⟨(R u8 Z369 8),(R u101 Z2307 101),Z5734,(R u8 Z369 8)⟩,⟨Z807,Z2788,(R (R Z6922 u70 70) u98 98),Z807⟩,⟨Z1232,(R u121 Z3142 121),(R (R (R Z7249 u74 74) u98 98) u104 104),Z1232⟩,⟨(R Z1658 u94 94),Z3642,(R Z1658 u94 94),(R Z1658 u94 94)⟩⟩,⟨⟨(R (R Z640 u5 5) u45 45),Z2432,Z5859,(R (R Z640 u5 5) u45 45)⟩,⟨(R u91 Z967 91),Z2859,(R (R Z6972 u70 70) u98 98),(R u91 Z967 91)⟩,⟨(R u91 Z1384 91),Z3268,(R (R Z7502 u82 82) u98 98),(R u91 Z1384 91)⟩,⟨(R u44 Z1826 44),Z3823,(R u44 Z1826 44),(R u44 Z1826 44)⟩⟩,⟨⟨(R u30 Z685 30),Z2557,(R Z6138 u104 104),(R u30 Z685 30)⟩,⟨(R u21 Z1096 21),Z2900,(R (R Z7010 u70 70) u104 104),(R u21 Z1096 21)⟩,⟨Z1489,Z3384,(R (R Z7745 u98 98) u104 104),Z1489⟩,⟨(R u38 (R u37 Z1911 37) 38),Z5119,(R u38 (R u37 Z1911 37) 38),(R u38 (R u37 Z1911 37) 38)⟩⟩⟩,⟨⟨⟨(R (R (R Z347 u67 67) u69 69) u72 72),(R (R (R Z2167 u74 74) u98 98) u108 108),Z5604,(R (R (R Z347 u67 67) u69 69) u72 72)⟩,⟨Z759,Z2670,(R Z6898 u70 70),Z759⟩,⟨Z1194,(R u121 (R u91 Z3029 91) 121),(R (R Z7129 u98 98) u104 104),Z1194⟩,⟨(R u91 Z1598 91),Z3522,(R u91 Z1598 91),(R u91 Z1598 91)⟩⟩,⟨⟨(R Z480 u2 2),Z2367,Z5748,(R Z480 u2 2)⟩,⟨Z816,(R Z2805 u102 102),(R (R Z6936 u70 70) u98 98),Z816⟩,⟨(R Z1252 u72 72),Z3198,Z7301,(R Z1252 u72 72)⟩,⟨(R (R Z1787 u33 33) u39 39),Z3649,(R (R Z1787 u33 33) u39 39),(R (R Z1787 u33 33) u39 39)⟩⟩,⟨⟨(R (R Z669 u69 69) u73 73),Z2443,Z5872,(R (R Z669 u69 69) u73 73)⟩,⟨Z1002,Z2867,(R Z6979 u70 70),Z1002⟩,⟨(R u91 Z1390 91),Z3275,(R Z7646 u98 98),(R u91 Z1390 91)⟩,⟨(R u44 Z1835 44),Z3854,(R u44 Z1835 44),(R u44 Z1835 44)⟩⟩,⟨⟨(R u30 Z691 30),Z2594,(R (R Z6370 u82 82) u104 104),(R u30 Z691 30)⟩,⟨(R u21 Z1101 21),(R u121 Z2933 121),(R (R Z7014 u70 70) u104 104),(R u21 Z1101 21)⟩,⟨(R u30 Z1503 30),Z3417,(R Z7772 u104 104),(R u30 Z1503 30)⟩,⟨(R u101 Z1995 101),Z5174,(R u101 Z1995 101),(R u101 Z1995 101)⟩⟩⟩,⟨⟨⟨(R u8 Z355 8),(R Z2217 u108 108),Z5634,(R u8 Z355 8)⟩,⟨Z765,Z2695,(R (R (R Z6903 u70 70) u74 74) u82 82),Z765⟩,⟨Z1201,(R u44 Z3069 44),(R Z7150 u104 104),Z1201⟩,⟨(R u30 Z1622 30),Z3601,(R u30 Z1622 30),(R u30 Z1622 30)⟩⟩,⟨⟨(R u91 Z544 91),(R Z2381 u102 102),Z5752,(R u91 Z544 91)⟩,⟨(R Z828 u72 72),(R (R Z2830 u39 39) u53 53),(R Z6942 u70 70),(R Z828 u72 72)⟩,⟨(R u30 Z1324 30),Z3258,(R Z7424 u98 98),(R u30 Z1324 30)⟩,⟨(R (R Z1815 u67 67) u97 97),Z3752,(R (R Z1815 u67 67) u97 97),(R (R Z1815 u67 67) u97 97)⟩⟩,⟨⟨Z673,Z2464,(R Z6056 u70 70),Z673⟩,⟨(R u68 Z1032 68),Z2878,(R (R Z6995 u70 70) u98 98),(R u68 Z1032 68)⟩,⟨(R u91 Z1423 91),Z3303,(R Z7662 u104 104),(R u91 Z1423 91)⟩,⟨(R u101 Z1896 101),Z4983,(R u101 Z1896 101),(R u101 Z1896 101)⟩⟩,⟨⟨(R (R (R Z722 u70 70) u74 74) u94 94),Z2627,(R Z6464 u104 104),(R (R (R Z722 u70 70) u74 74) u94 94)⟩,⟨(R u30 Z1112 30),(R u121 Z2940 121),(R (R Z7045 u74 74) u104 104),(R u30 Z1112 30)⟩,⟨(R u30 Z1516 30),Z3443,(R u30 Z1516 30),(R u30 Z1516 30)⟩,⟨(R u101 Z1999 101),Z5303,(R u101 Z1999 101),(R u101 Z1999 101)⟩⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p11428 ok11428)
