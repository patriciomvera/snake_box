import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H3_R1_H3_R1_H2_R1_H2_R1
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
private def s16165 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 693632409685573644) (lf 57349) (lf 57349)) (lf 12483674284) (lf 70925010214945) (lf 3277149)) (node (node (lf 1206988890263601156) (lf 87970459942926) (lf 1206988890263601156) (lf 1206988890263601156)) (lf 134702859493557) (lf 70926084186161) (lf 6641584554839210524696)) (node (node (lf 2214830107) (lf 10738303008) (lf 2214830107) (lf 2214830107)) (lf 12819325087) (lf 68726792364093) (lf 9372026976508780085344)) (node (node (lf 15235063971) (lf 1044943972449714246) (lf 15235063971) (lf 15235063971)) (lf 102157552558725185994768402) (lf 3293453) (lf 108863664521286))) (node (node (node (lf 1335431) (lf 87968178241548) (lf 1335431) (lf 1335431)) (lf 12684992677) (lf 15638241445) (lf 3285391)) (node (node (lf 97317584773257) (lf 108861181181966) (lf 97317584773257) (lf 97317584773257)) (lf 1564839) (lf 2056419) (lf 8855446048566051340318)) (node (node (lf 6241624093) (lf 90167201890340) (lf 6241624093) (lf 6241624093)) (lf 141300197744801) (lf 1153061708849987774) (lf 16577003528)) (node (node (lf 8412526040113556504708) (lf 17180917852) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 6510272597) (lf 3211553) (lf 15570108467))) (node (node (node (lf 2617319431) (lf 11811553292) (lf 2617319431) (lf 2617319431)) (lf 62125695688745) (lf 66528037642341) (lf 3383707)) (node (node (lf 5838675991) (lf 96767358402586) (lf 5838675991) (lf 5838675991)) (lf 16711622809) (lf 16443416757) (lf 1080973873275338796)) (node (node (lf 122606352326799) (lf 891809490490933296) (lf 122606352326799) (lf 122606352326799)) (lf 1630279) (lf 70926889394241) (lf 806234502782550030)) (node (lf 57728185999397) (lf 12839366271999406669852) (lf 3359031) (lf 1152996279987568648))) (node (node (node (lf 1188963496369373188) (lf 140746078945292) (lf 1188963496369373188) (lf 1188963496369373188)) (lf 8855301943827497287824) (lf 8255283307) (lf 1080958478233501740)) (node (node (lf 3825410057) (lf 96767761055776) (lf 3825410057) (lf 3825410057)) (lf 95509714830349899919622172) (lf 1153058410315284712) (lf 9372026958916594040896)) (node (node (lf 123705863954585) (lf 8191246184813662093372) (lf 123705863954585) (lf 123705863954585)) (lf 647179) (lf 9482770506746634698944) (lf 806241101328810020)) (node (lf 128105521160357) (lf 1843297) (lf 3227975) (lf 891787500258377736)))) (node (node (node (node (lf 548869) (lf 9529573388) (lf 548869) (lf 548869)) (lf 33538393350181) (lf 140752589668512) (lf 3342687)) (node (node (lf 9961593097067773902854) (lf 8191093037137563779086) (lf 9961593097067773902854) (lf 9961593097067773902854)) (lf 1098981675520925874) (lf 141303419314353) (lf 963880281621315608)) (node (node (lf 1946378253) (lf 792723699739787300) (lf 1946378253) (lf 1946378253)) (lf 17114325151) (lf 141304224719037) (lf 9372063014101892137072)) (node (node (lf 88253503491431971867082756) (lf 127550328897616) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (lf 1744981) (lf 3260687) (lf 12013240400))) (node (node (node (lf 872488965) (lf 90165322481676) (lf 872488965) (lf 872488965)) (lf 1360121175547961382) (lf 57731273482311) (lf 3252619)) (node (node (lf 96767761850504) (lf 9530212366) (lf 96767761850504) (lf 96767761850504)) (lf 4362543157) (lf 1728691) (lf 9297969753449839362088)) (node (node (lf 12617777309) (lf 11006607396) (lf 12617777309) (lf 12617777309)) (lf 141300197728433) (lf 70927023841393) (lf 96760446189580)) (node (node (lf 6912598055) (lf 140752387571806) (lf 6912598055) (lf 6912598055)) (lf 8120885273) (lf 3227941) (lf 693629111150673928))) (node (node (node (lf 4764852231) (lf 108857020432396) (lf 4764852231) (lf 4764852231)) (lf 62126769446953) (lf 13282196226605860028456) (lf 1116987273641484332)) (node (node (lf 10268893319) (lf 108861986488346) (lf 10268893319) (lf 10268893319)) (lf 12819341499) (lf 974935) (lf 9298239971626505338924)) (node (node (lf 8191210140627843104918) (lf 1044931877553176624) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 127008023044231) (lf 70926084087873) (lf 12013649934)) (node (lf 89464347790445215167578120) (lf 69825498701855) (lf 3391803) (lf 693629116653715464))) (node (node (node (lf 110511187435657) (lf 1044957166320730124) (lf 110511187435657) (lf 110511187435657)) (lf 417827) (lf 68726792478765) (lf 109964048859200)) (node (node (lf 87971199107208) (lf 891800694397911072) (lf 87971199107208) (lf 87971199107208)) (lf 9298023808194401697964) (lf 1153058410315186360) (lf 1080980472224153684)) (node (node (lf 106113677893777) (lf 1044938474623041596) (lf 106113677893777) (lf 106113677893777)) (lf 6376005711) (lf 3227907) (lf 11006271524)) (node (lf 128104984289417) (lf 6510338129) (lf 3178833) (lf 74774039101448)))) (node (node (node (node (lf 286739) (lf 84668569567244) (lf 286739) (lf 286739)) (lf 59927477755949) (lf 106993846205060452603936802) (lf 3539303)) (node (node (lf 783713206245908614) (lf 792711606990929934) (lf 783713206245908614) (lf 783713206245908614)) (lf 93696104730989123072213014) (lf 111830139851395718072385586) (lf 8855446045267516456984)) (node (node (lf 2214830093) (lf 846766897147379748) (lf 2214830093) (lf 2214830093)) (lf 70922862567473) (lf 140754468896956) (lf 806229004821676040)) (node (node (lf 88255274414894044227608580) (lf 15570108496) (lf 88255274414894044227608580) (lf 88255274414894044227608580)) (lf 1761367) (lf 3277077) (lf 655411))) (node (node (node (lf 2483134469) (lf 11006148620) (lf 2483134469) (lf 2483134469)) (lf 11879702671) (lf 128108608413863) (lf 3449251)) (node (node (lf 10403111059) (lf 1044913186124136462) (lf 10403111059) (lf 10403111059)) (lf 8120639529) (lf 16980582645) (lf 1080973873006903336)) (node (node (lf 18144022421519) (lf 11006738468) (lf 18144022421519) (lf 18144022421519)) (lf 141300197695649) (lf 70927023808577) (lf 12013240332)) (node (lf 15503515811) (lf 1549304248956256280) (lf 3522857) (lf 846751500762972168))) (node (node (node (lf 13355786375) (lf 108858899480588) (lf 13355786375) (lf 13355786375)) (lf 11216124835161333661736) (lf 128108608659625) (lf 1008889889079164952)) (node (node (lf 10671546503) (lf 10335420442) (lf 10671546503) (lf 10671546503)) (lf 16845856923) (lf 2023639) (lf 1008916280579457088)) (node (node (lf 53328528793625) (lf 1044931877553274928) (lf 53328528793625) (lf 53328528793625)) (lf 126458200121478) (lf 141304358904001) (lf 891811142845382682)) (node (lf 92919941079177) (lf 105785658228184424664121374) (lf 3375425) (lf 738665111048454152))) (node (node (node (lf 7379454313395251101828) (lf 15570108428) (lf 7379454313395251101828) (lf 7379454313395251101828)) (lf 1466531) (lf 13429788193594314407980) (lf 136352864796792)) (node (node (lf 85232590957988797898440714) (lf 87968178733088) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (lf 4362592303) (lf 16980598971) (lf 1080987069293920352)) (node (node (lf 123708011454617) (lf 12617351228) (lf 123708011454617) (lf 123708011454617)) (lf 6375989263) (lf 3178761) (lf 135801498075184)) (node (lf 8560081976655523119240) (lf 8657838173) (lf 3293521) (lf 9127559176)))) (node (node (node (node (lf 1106053) (lf 846764694902669324) (lf 1106053) (lf 1106053)) (lf 59926403915789) (lf 59930430971941) (lf 3178861)) (node (node (lf 95668115988614) (lf 103363622961166) (lf 95668115988614) (lf 95668115988614)) (lf 1515671) (lf 2007251) (lf 9150666010240467468316)) (node (node (lf 51129505521677) (lf 891802893421166628) (lf 51129505521677) (lf 51129505521677)) (lf 96718788228421268288176160) (lf 141304358985951) (lf 98415418245128)) (node (node (lf 6641602578041397330052) (lf 14898937948) (lf 6641602578041397330052) (lf 6641602578041397330052)) (lf 122609976533143) (lf 3277083) (lf 1466460))) (node (node (node (lf 1351813) (lf 96763197653004) (lf 1351813) (lf 1351813)) (lf 1450033) (lf 1908841) (lf 3375485)) (node (node (lf 10182981059645553180690) (lf 87971265249306) (lf 10182981059645553180690) (lf 10182981059645553180690)) (lf 12953526425) (lf 16980549861) (lf 9298275998224501112872)) (node (node (lf 86441664369572614550798358) (lf 891809488611885104) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (lf 680003) (lf 70926889590897) (lf 1466380)) (node (lf 22542605918217) (lf 6376087579) (lf 3211569) (lf 999873890375270408))) (node (node (node (lf 7305658333200028598407) (lf 122052099571724) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 7084346957107568115856) (lf 136904835899561) (lf 1080949682140479516)) (node (node (lf 1677910025) (lf 90170691190816) (lf 1677910025) (lf 1677910025)) (lf 33539064504349) (lf 8121032761) (lf 9298167925027583557696)) (node (node (lf 10625756967207516225560) (lf 1044931877821808688) (lf 10625756967207516225560) (lf 10625756967207516225560)) (lf 15638012041) (lf 141303956250817) (lf 16577151002)) (node (lf 128104447402121) (lf 123160269340830) (lf 3522881) (lf 96766150443016))) (node (node (node (lf 106507) (lf 6051225688587089690638) (lf 106507) (lf 106507)) (lf 4094074917) (lf 70926084186217) (lf 1117024658647875696)) (node (node (lf 102265185861787) (lf 122056528871456) (lf 102265185861787) (lf 102265185861787)) (lf 4228243487) (lf 68727732019293) (lf 8855446079352376918102)) (node (node (lf 8265006124671624741008) (lf 108858899660870) (lf 8265006124671624741008) (lf 8265006124671624741008)) (lf 184725470322766) (lf 3178765) (lf 12616958003)) (node (lf 11745468579) (lf 70925010313249) (lf 3227993) (lf 1044909887589253128))))) (node (node (node (node (node (lf 90117) (lf 78071499702284) (lf 90117) (lf 90117)) (lf 12483657890) (lf 141302345490593) (lf 3342685)) (node (node (lf 1206988891270258698) (lf 6493992582353198022670) (lf 1206988891270258698) (lf 1206988891270258698)) (lf 134702591025317) (lf 62129722499121) (lf 8412471985918548705304)) (node (node (lf 18143888236557) (lf 140748226822176) (lf 18143888236557) (lf 18143888236557)) (lf 17114325179) (lf 114852675792889672658419772) (lf 9298276029010826690656)) (node (node (lf 1351717) (lf 127556637229126) (lf 1351717) (lf 1351717)) (lf 14430150867) (lf 3326221) (lf 13288128563))) (node (node (node (lf 1335443) (lf 10737680396) (lf 1335443) (lf 1335443)) (lf 103915728511141) (lf 16443547813) (lf 3482023)) (node (node (lf 87970662170760) (lf 9530114062) (lf 87970662170760) (lf 87970662170760)) (lf 1368215) (lf 2056403) (lf 6641602578033813061672)) (node (node (lf 51131384569869) (lf 11006509092) (lf 51131384569869) (lf 51131384569869)) (lf 106115557171361) (lf 1148555360443547838) (lf 135799215603724)) (node (node (lf 8412526040113757855876) (lf 1044957166589247582) (lf 8412526040113757855876) (lf 8412526040113757855876)) (lf 5839167513) (lf 3277089) (lf 15570722920))) (node (node (node (lf 4764803079) (lf 891816085010481164) (lf 4764803079) (lf 4764803079)) (lf 62126769446959) (lf 66527500738601) (lf 3441023)) (node (node (lf 5838725143) (lf 7305757414586021543962) (lf 5838725143) (lf 5838725143)) (lf 9150449853405299277976) (lf 991351) (lf 1135017068803883052)) (node (node (lf 122608365609119) (lf 108863462883376) (lf 122608365609119) (lf 122608365609119)) (lf 12027736550504854511682) (lf 70926621089889) (lf 98415820800014)) (node (lf 57727112224777) (lf 12839492374438441861148) (lf 3424567) (lf 8190993954647226564616))) (node (node (node (lf 1188972292462395396) (lf 127550328897548) (lf 1188972292462395396) (lf 1188972292462395396)) (lf 8855301943827363070096) (lf 68727060930667) (lf 1080962876280012852)) (node (node (lf 88520954929289) (lf 7305757417884556427296) (lf 88520954929289) (lf 88520954929289)) (lf 95509714816837451367415836) (lf 9445854497302812360888) (lf 9298276011418640646208)) (node (node (lf 123705863954577) (lf 891816087560699964) (lf 123705863954577) (lf 123705863954577)) (lf 876635) (lf 9482770504547611443392) (lf 891811143516471332)) (node (lf 128104447385737) (lf 6510338141) (lf 3162443) (lf 108860778528776)))) (node (node (node (node (lf 155655) (lf 720660604922314764) (lf 155655) (lf 155655)) (lf 26941055082509) (lf 17181712544) (lf 3514795)) (node (node (lf 9961593105863866925062) (lf 90169483231246) (lf 9961593105863866925062) (lf 9961593105863866925062)) (lf 1098981675319574692) (lf 17181843688) (lf 1008916277895102488)) (node (node (lf 4093878299) (lf 792723700545093668) (lf 4093878299) (lf 4093878299)) (lf 1581121) (lf 140754468946164) (lf 9372081028500401651824)) (node (node (lf 88255274414894044227608610) (lf 7248511056) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (lf 696403) (lf 3326223) (lf 7986708560))) (node (node (node (lf 73733) (lf 90166127788044) (lf 73733) (lf 73733)) (lf 1360121175480778766) (lf 57731273252903) (lf 3375481)) (node (node (lf 1204243) (lf 8560289127390813863950) (lf 1204243) (lf 1204243)) (lf 8120639541) (lf 9224480056518695862450) (lf 9297996775047603634216)) (node (node (lf 1302559) (lf 999889284478255140) (lf 1302559) (lf 1302559)) (lf 141300197728417) (lf 70927023841345) (lf 98418102239244)) (node (node (lf 11745435815) (lf 15570141288) (lf 11745435815) (lf 11745435815)) (lf 8120967193) (lf 3309861) (lf 720650709317550088))) (node (node (node (lf 9597689991) (lf 108857825738764) (lf 9597689991) (lf 9597689991)) (lf 11216124826914795126824) (lf 132506789404901) (lf 1080987063388209163)) (node (node (lf 14429659287) (lf 84668570009626) (lf 14429659287) (lf 14429659287)) (lf 12685107355) (lf 2040055) (lf 1080973873812209716)) (node (node (lf 1318945) (lf 96764271657008) (lf 1318945) (lf 1318945)) (lf 117661167575174) (lf 141304359002361) (lf 16577052686)) (node (lf 89464347826477860678582280) (lf 69825364418591) (lf 3522875) (lf 84671522357256))) (node (node (node (lf 110512261177481) (lf 122053039210508) (lf 110512261177481) (lf 110512261177481)) (lf 417811) (lf 68727060930661) (lf 117661167124566)) (node (node (lf 101165808427158) (lf 108862389141536) (lf 101165808427158) (lf 101165808427158)) (lf 9298023808194401632412) (lf 8389615675) (lf 1008923977697722454)) (node (node (lf 123705863938193) (lf 12617220156) (lf 123705863938193) (lf 123705863938193)) (lf 5436465167) (lf 3318163) (lf 12013830180)) (node (lf 128105521160329) (lf 70925010329681) (lf 3211601) (lf 9127460872)))) (node (node (node (node (lf 548883) (lf 10334978060) (lf 548883) (lf 548883)) (lf 59926672416781) (lf 15504023779) (lf 3211625)) (node (node (lf 86871083442310) (lf 96766553096206) (lf 86871083442310) (lf 86871083442310)) (lf 1515699) (lf 2023669) (lf 9297915703657241051164)) (node (node (lf 4093911069) (lf 103365099356196) (lf 4093911069) (lf 4093911069)) (lf 70922862469153) (lf 2089087) (lf 806234502379896840)) (node (node (lf 125905424130211) (lf 884816) (lf 125905424130211) (lf 125905424130211)) (lf 5839151175) (lf 3326229) (lf 1466448))) (node (node (node (lf 303109) (lf 1153011673150554124) (lf 303109) (lf 303109)) (lf 11745419407) (lf 127008828350631) (lf 3539321)) (node (node (lf 945853788618670227) (lf 127552879132686) (lf 945853788618670227) (lf 945853788618670227)) (lf 12953526453) (lf 16712114405) (lf 8855446054063609479208)) (node (node (lf 34636831121423) (lf 140748495257636) (lf 34636831121423) (lf 34636831121423)) (lf 141300197630113) (lf 70927023743073) (lf 127555362160652)) (node (lf 15503581351) (lf 6376104027) (lf 3440943) (lf 891787497707765768))) (node (node (node (lf 13355835527) (lf 13288128524) (lf 13355835527) (lf 13355835527)) (lf 132503030849705) (lf 132506789404841) (lf 1080947483117223960)) (node (node (lf 14429708439) (lf 10335518746) (lf 14429708439) (lf 14429708439)) (lf 1548349) (lf 2039929) (lf 1117002671636545600)) (node (node (lf 53328528777241) (lf 96764271755312) (lf 53328528777241) (lf 53328528777241)) (lf 15638012103) (lf 141304224751857) (lf 98416626106394)) (node (lf 128104447402149) (lf 140202833862871) (lf 3408193) (lf 738665111853760520))) (node (node (node (lf 7379454317793297612932) (lf 1153049056546455564) (lf 7379454317793297612932) (lf 7379454317793297612932)) (lf 1466515) (lf 13429788191944845590572) (lf 138551888052348)) (node (node (lf 102815008776339) (lf 10738171936) (lf 102815008776339) (lf 102815008776339)) (lf 4362592287) (lf 17114816699) (lf 1117015866312949856)) (node (node (lf 123708011454609) (lf 140750105870396) (lf 123708011454609) (lf 123708011454609)) (lf 62128917192783) (lf 3211529) (lf 11811577904)) (node (lf 8560118005452542083208) (lf 6510321697) (lf 3342673) (lf 8560289124092278980616)))) (node (node (node (node (lf 1204357) (lf 87967104499724) (lf 1204357) (lf 1204357)) (lf 59927477723149) (lf 15638241507) (lf 3195245)) (node (node (lf 88520417992841) (lf 891790797719519246) (lf 88520417992841) (lf 88520417992841)) (lf 1564851) (lf 2007219) (lf 9298239962830412316700)) (node (node (lf 51131384602653) (lf 108862657576996) (lf 51131384602653) (lf 51131384602653)) (lf 96718788228421268019740704) (lf 141304358756543) (lf 98415418376200)) (node (node (lf 8412526040113757855906) (lf 127550597431388) (lf 8412526040113757855906) (lf 8412526040113757855906)) (lf 1108007568553951382) (lf 3440927) (lf 974940))) (node (node (node (lf 1105927) (lf 999895880608120844) (lf 1105927) (lf 1105927)) (lf 26941189365801) (lf 62129454243941) (lf 3416479)) (node (node (lf 10182981059645553131524) (lf 8191093043734633545754) (lf 10182981059645553131524) (lf 10182981059645553131524)) (lf 16711688377) (lf 16980549845) (lf 9372080988917983051816)) (node (node (lf 88521357615247) (lf 891809489417191472) (lf 88521357615247) (lf 88521357615247)) (lf 811075) (lf 70926889590849) (lf 974860)) (node (lf 26940786647049) (lf 6107586587) (lf 3309873) (lf 1044909887320064008))) (node (node (node (lf 1122313) (lf 127550328799244) (lf 1122313) (lf 1122313)) (lf 8855301943827497320616) (lf 132506789159081) (lf 1134992877669023772)) (node (node (lf 270361) (lf 792721500716531744) (lf 270361) (lf 270361)) (lf 68723570860085) (lf 113643749955258445950943288) (lf 9371954901322555981888)) (node (node (lf 10625756967207516209176) (lf 127555160834096) (lf 10625756967207516209176) (lf 10625756967207516209176)) (lf 127556839325832) (lf 141303419248833) (lf 891811143248035872)) (node (lf 97318121808009) (lf 139653010940062) (lf 3547567) (lf 846751502910849032))) (node (node (node (lf 122891) (lf 7305604285601620901902) (lf 122891) (lf 122891)) (lf 7852171301) (lf 62129722695761) (lf 1135039057157390448)) (node (node (lf 102265051635858) (lf 9445732852826087604256) (lf 102265051635858) (lf 102265051635858)) (lf 8523341871) (lf 70926889492573) (lf 8855464099248444571744)) (node (node (lf 1335331) (lf 13288308806) (lf 1335331) (lf 1335331)) (lf 1513271053890756686) (lf 3195149) (lf 12617932860)) (node (lf 12550774947) (lf 8657838161) (lf 3178845) (lf 127552476479496))))) (node (node (node (node (node (lf 155653) (lf 999877188910170124) (lf 155653) (lf 155653)) (lf 12483674274) (lf 17181712606) (lf 3162463)) (node (node (lf 9887652997285959254020) (lf 6936714440123032567822) (lf 9887652997285959254020) (lf 9887652997285959254020)) (lf 134702859460773) (lf 62129454063665) (lf 8855193843688383250456)) (node (node (lf 33537319477275) (lf 6936768495413189017636) (lf 33537319477275) (lf 33537319477275)) (lf 12819226783) (lf 114852675792889672658288700) (lf 9372063005305799114848)) (node (node (lf 55528894308389) (lf 13288439878) (lf 55528894308389) (lf 55528894308389)) (lf 14295916691) (lf 3162383) (lf 13289021510))) (node (node (node (lf 89070240841860) (lf 792723697592205324) (lf 89070240841860) (lf 89070240841860)) (lf 103365905588388) (lf 1099005867797004452) (lf 3359091)) (node (node (lf 96766755192968) (lf 1044913185855602702) (lf 96766755192968) (lf 96766755192968)) (lf 9076653869361316282518) (lf 1859795) (lf 6862963506918730334248)) (node (node (lf 103914654638235) (lf 999889283538714660) (lf 103914654638235) (lf 103914654638235)) (lf 141300197728441) (lf 2105473) (lf 98416625664012)) (node (node (lf 3154452519) (lf 127558247841886) (lf 3154452519) (lf 3154452519)) (lf 8120967255) (lf 3326241) (lf 884787))) (node (node (node (lf 1543626759) (lf 103360267517964) (lf 1543626759) (lf 1543626759)) (lf 35737416605737) (lf 66528037642281) (lf 3539327)) (node (node (lf 10268893331) (lf 891797393983979546) (lf 10268893331) (lf 10268893331)) (lf 1531963) (lf 1040503) (lf 8855446056262632734764)) (node (node (lf 122606218076303) (lf 96763197915184) (lf 122606218076303) (lf 122606218076303)) (lf 12027664488512300269574) (lf 70926621089857) (lf 98415821029390)) (node (lf 57727649128457) (lf 12839492372788973043740) (lf 3522871) (lf 78074452492296))) (node (node (node (lf 1188972293469052932) (lf 7248510988) (lf 1188972293469052932) (lf 1188972293469052932)) (lf 434227) (lf 62129722712109) (lf 109963646206010)) (node (node (lf 101715631349897) (lf 103364830920736) (lf 101715631349897) (lf 101715631349897)) (lf 139100906021045) (lf 1153058410315284664) (lf 9372062987713613070400)) (node (node (lf 88521223381137) (lf 108864268189756) (lf 88521223381137) (lf 88521223381137)) (lf 12175328519692063621130) (lf 9482761497348356702400) (lf 98417297195044)) (node (lf 101716705222793) (lf 53332690051153) (lf 3195211) (lf 74772965359624)))) (node (node (node (node (lf 286727) (lf 891797393312530444) (lf 286727) (lf 286727)) (lf 59926672416805) (lf 6913040483) (lf 3342691)) (node (node (lf 9961593105864873598986) (lf 7305703364793423233038) (lf 9961593105864873598986) (lf 9961593105864873598986)) (lf 516153) (lf 16175136944) (lf 1080973871933161496)) (node (node (lf 6241361947) (lf 792723701618835492) (lf 6241361947) (lf 6241361947)) (lf 35738222010401) (lf 140754468946108) (lf 9372081032898448162936)) (node (node (lf 88255274378863047984037892) (lf 753744) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 761941) (lf 3195157) (lf 122057803939920))) (node (node (node (lf 2483101701) (lf 999889283538255884) (lf 2483101701) (lf 2483101701)) (lf 11879702695) (lf 13208400238713586335782) (lf 3408249)) (node (node (lf 221203) (lf 999877189850349582) (lf 221203) (lf 221203)) (lf 4362543145) (lf 8121131061) (lf 9298023796645367906344)) (node (node (lf 18144022454287) (lf 122056797306916) (lf 18144022454287) (lf 18144022454287)) (lf 106115288670369) (lf 70927023808625) (lf 135801497583628)) (node (node (lf 15503532199) (lf 17180917868) (lf 15503532199) (lf 15503532199)) (lf 1549291054145634328) (lf 3375401) (lf 738665108095467528))) (node (node (node (lf 10134560903) (lf 999907975236206604) (lf 10134560903) (lf 10134560903)) (lf 11216124835161333678124) (lf 136904835916005) (lf 1080987063388209219)) (node (node (lf 10671546515) (lf 999883785980477466) (lf 10671546515) (lf 10671546515)) (lf 16845873339) (lf 2089207) (lf 8855446063959214129210)) (node (node (lf 18144022470681) (lf 11811815472) (lf 18144022470681) (lf 18144022470681)) (lf 126457260597382) (lf 141304358969585) (lf 806234503587856410)) (node (lf 89464347826477860678565896) (lf 105785658228184424664186958) (lf 3309885) (lf 8191075019440519381000))) (node (node (node (lf 6198790635083801870468) (lf 14898937868) (lf 6198790635083801870468) (lf 6198790635083801870468)) (lf 1482931) (lf 68727060930605) (lf 123158725263456)) (node (node (lf 101165808427144) (lf 10738073632) (lf 101165808427144) (lf 101165808427144)) (lf 9298023808193998979228) (lf 8523833403) (lf 1080981571735781462)) (node (node (lf 106113677861009) (lf 122058407919676) (lf 106113677861009) (lf 106113677861009)) (lf 6375989319) (lf 3547567) (lf 1044933531652653104)) (node (lf 6789194545579406164104) (lf 53332689952801) (lf 3244369) (lf 1044909887320719368)))) (node (node (node (node (lf 548899) (lf 738678302235164684) (lf 548899) (lf 548899)) (lf 33538124849165) (lf 15504007331) (lf 3228009)) (node (node (lf 95667176464518) (lf 7305757407988951777294) (lf 95667176464518) (lf 95667176464518)) (lf 1564857) (lf 2056437) (lf 9150359765465805717532)) (node (node (lf 6241394717) (lf 891802892347424804) (lf 6241394717) (lf 6241394717)) (lf 96718788228421268288241712) (lf 14093889002893577470014) (lf 891811141637423112)) (node (node (lf 99517413531813) (lf 17180917840) (lf 99517413531813) (lf 99517413531813)) (lf 6376054855) (lf 3162395) (lf 2023504))) (node (node (node (lf 11074084997) (lf 891809487940616204) (lf 11074084997) (lf 11074084997)) (lf 12819226767) (lf 1108013067185963174) (lf 3187075)) (node (node (lf 10182836931263069306884) (lf 9530343438) (lf 10182836931263069306884) (lf 10182836931263069306884)) (lf 12416622745) (lf 16712114389) (lf 9298167911833444024360)) (node (node (lf 52229017165839) (lf 846773494217146416) (lf 52229017165839) (lf 52229017165839)) (lf 7121298999747529801888) (lf 70927023743041) (lf 7248175116)) (node (lf 15503515783) (lf 8255152219) (lf 3457327) (lf 74772159496200))) (node (node (node (lf 13355901063) (lf 1153030364848504844) (lf 13355901063) (lf 13355901063)) (lf 132503030833297) (lf 136904835915945) (lf 810733704497758236)) (node (node (lf 14429642887) (lf 122056126218266) (lf 14429642887) (lf 14429642887)) (lf 35738222026805) (lf 8121131113) (lf 8855446067257749012544)) (node (node (lf 10625756950164884652056) (lf 11811913776) (lf 10625756950164884652056) (lf 10625756950164884652056)) (lf 13490512009) (lf 141304224686305) (lf 98416626335770)) (node (lf 97318121824393) (lf 123710025162911) (lf 3440961) (lf 8191093033839028895752))) (node (node (node (lf 7379454317793767399558) (lf 884748) (lf 7379454317793767399558) (lf 7379454317793767399558)) (lf 33538930286629) (lf 13429788193594314358828) (lf 139651399680126)) (node (node (lf 837756402579759250) (lf 8560289137286418513952) (lf 837756402579759250) (lf 837756402579759250)) (lf 4228341791) (lf 139654890217658) (lf 1117024662405972080)) (node (node (lf 8265006124671624773784) (lf 13288210502) (lf 8265006124671624773784) (lf 8265006124671624773784)) (lf 1513271053890756686) (lf 3227913) (lf 12013928496)) (node (lf 8560118009301034123400) (lf 70925010313297) (lf 3227987) (lf 999873891315466248)))) (node (node (node (node (lf 1335429) (lf 999887084514967564) (lf 1335429) (lf 1335429)) (lf 11879686309) (lf 15369789605) (lf 3260781)) (node (node (lf 97316511015049) (lf 8191246159524894654478) (lf 97316511015049) (lf 97316511015049)) (lf 1466535) (lf 2023635) (lf 9297915704756752678942)) (node (node (lf 4093878285) (lf 90166128148516) (lf 4093878285) (lf 4093878285)) (lf 96718788228420168508112928) (lf 1153061709118619870) (lf 9127223304)) (node (node (lf 8412490009117514285188) (lf 15570108508) (lf 8412490009117514285188) (lf 8412490009117514285188)) (lf 1108003719927611542) (lf 3490079) (lf 14899634270))) (node (node (node (lf 1006706695) (lf 1044931877552914444) (lf 1006706695) (lf 1006706695)) (lf 62125695688749) (lf 62129454243881) (lf 3539325)) (node (node (lf 10182981059645553180676) (lf 90170288537626) (lf 10182981059645553180676) (lf 10182981059645553180676)) (lf 12416524441) (lf 16980549813) (lf 900818893063749676)) (node (node (lf 122606352326811) (lf 8191246178216592326704) (lf 122606352326811) (lf 122606352326811)) (lf 1876169) (lf 70926889525345) (lf 806229005224329230)) (node (lf 57727649128485) (lf 8255135771) (lf 3391797) (lf 74774038544392))) (node (node (node (lf 22541666164743) (lf 7248412684) (lf 22541666164743) (lf 22541666164743)) (lf 8855234388183685070992) (lf 8855486620552901755048) (lf 109962438246440)) (node (node (lf 204809) (lf 792721501521838112) (lf 204809) (lf 204809)) (lf 35738221977629) (lf 141303956283625) (lf 9150666030031676768320)) (node (node (lf 106113677910173) (lf 11812044848) (lf 106113677910173) (lf 106113677910173)) (lf 745551) (lf 9482770506747171700960) (lf 98417028988960)) (node (lf 128104984289445) (lf 1144037465621446814) (lf 3162439) (lf 846751503984590856))) (node (node (node (lf 221195) (lf 7305631307199385174030) (lf 221195) (lf 221195)) (lf 93091568025198314593337380) (lf 62129722695729) (lf 1144046256412147824)) (node (node (lf 102265185853586) (lf 1044923081728786464) (lf 102265185853586) (lf 102265185853586)) (lf 8523341855) (lf 70926889492541) (lf 9150666047623862812768)) (node (node (lf 6644080675) (lf 999907976175927366) (lf 6644080675) (lf 6644080675)) (lf 1513271053890756686) (lf 3244301) (lf 999907980940656710)) (node (lf 102266259734690) (lf 6510223393) (lf 3195229) (lf 9127690248))))) (node (node (node (node (node (lf 286725) (lf 78072573444108) (lf 286725) (lf 286725)) (lf 1417261) (lf 15101313184) (lf 3318163)) (node (node (lf 1171471) (lf 738668410388643854) (lf 1171471) (lf 1171471)) (lf 9002857885867424759972) (lf 70926083956785) (lf 9150341748868272947224)) (node (node (lf 51129505521691) (lf 7305703376888051138596) (lf 51129505521691) (lf 51129505521691)) (lf 17114325167) (lf 141304224768189) (lf 9298276037806919712880)) (node (node (lf 55528894341157) (lf 140750776959046) (lf 55528894341157) (lf 55528894341157)) (lf 14430134419) (lf 3211535) (lf 6174670899))) (node (node (node (lf 1089541) (lf 891802890870751244) (lf 1089541) (lf 1089541)) (lf 1433647) (lf 1892455) (lf 3539315)) (node (node (lf 96767761850510) (lf 78072574083086) (lf 96767761850510) (lf 96767761850510)) (lf 1515577) (lf 1859763) (lf 7084324435803647606824)) (node (node (lf 10738704538) (lf 90167201988644) (lf 10738704538) (lf 10738704538)) (lf 106115557105825) (lf 70927023841401) (lf 98417296834572)) (node (node (lf 6912548903) (lf 14899052638) (lf 6912548903) (lf 6912548903)) (lf 6510272537) (lf 3195173) (lf 1466476))) (node (node (node (lf 2617368583) (lf 12616957964) (lf 2617368583) (lf 2617368583)) (lf 62125695672361) (lf 13282160193960349040680) (lf 94567664214060)) (node (node (lf 10671562903) (lf 891797395863027738) (lf 10671562903) (lf 10671562903)) (lf 11585104751533025091634) (lf 974951) (lf 9150666019036560490540)) (node (node (lf 122608365592719) (lf 999895880608383024) (lf 122608365592719) (lf 122608365592719)) (lf 12027736546106338197510) (lf 70926620958785) (lf 9529876494)) (node (lf 89464347826477860678582308) (lf 12839492374438441811996) (lf 3359035) (lf 693629114774667272))) (node (node (node (lf 92919001391241) (lf 753676) (lf 92919001391241) (lf 92919001391241)) (lf 483379) (lf 59930565189677) (lf 1080966174814896186)) (node (node (lf 828750302635278472) (lf 8191246169420499304480) (lf 828750302635278472) (lf 828750302635278472)) (lf 139101174472885) (lf 1121531563521933496) (lf 9372081002112122585152)) (node (node (lf 123705863938201) (lf 12617121852) (lf 123705863938201) (lf 123705863938201)) (lf 5436465223) (lf 3162371) (lf 98417297424420)) (node (lf 128105521225897) (lf 53332690051105) (lf 3342667) (lf 999873890375827464)))) (node (node (node (node (lf 548871) (lf 84667764260876) (lf 548871) (lf 548871)) (lf 33538393350157) (lf 7181492323) (lf 3424615)) (node (node (lf 96217938927759) (lf 792711605917188110) (lf 96217938927759) (lf 96217938927759)) (lf 466983) (lf 17181843632) (lf 1117002668952191000)) (node (node (lf 51129237069837) (lf 96768029491236) (lf 51129237069837) (lf 51129237069837)) (lf 35738221944865) (lf 139105000128700) (lf 98415417589768)) (node (node (lf 88255274414894044026257412) (lf 14898937936) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (lf 16376307922) (lf 3227925) (lf 127555362160720))) (node (node (node (lf 106501) (lf 90167201529868) (lf 106501) (lf 106501)) (lf 12819243183) (lf 128108608643271) (lf 3424633)) (node (node (lf 679955) (lf 122055320911886) (lf 679955) (lf 679955)) (lf 3825541145) (lf 8389566517) (lf 1008916278968844328)) (node (node (lf 52229017165851) (lf 127554355527716) (lf 52229017165851) (lf 52229017165851)) (lf 141300197695665) (lf 70927023808609) (lf 12013142028)) (node (lf 11745419427) (lf 12691900407449786155032) (lf 3424553) (lf 792708304429219848))) (node (node (node (lf 11208302727) (lf 1044943972181000204) (lf 11208302727) (lf 11208302727)) (lf 11216124835161333678120) (lf 128108608659657) (lf 756688309945958424)) (node (node (lf 14429642899) (lf 84669643751450) (lf 14429642899) (lf 14429642899)) (lf 12819325083) (lf 2023655) (lf 963880284305670208)) (node (node (lf 53328528793629) (lf 999895880608481328) (lf 53328528793629) (lf 53328528793629)) (lf 1035945575462789254) (lf 141304358904033) (lf 846775146571595802)) (node (lf 97318121824421) (lf 105784551419033653416149022) (lf 3350935) (lf 87970057289736))) (node (node (node (lf 7379382255801213173892) (lf 127550597431308) (lf 7379382255801213173892) (lf 7379382255801213173892)) (lf 1532083) (lf 13429734148749317144620) (lf 131954818285680)) (node (node (lf 85232590831888008332066826) (lf 999887084515459104) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (lf 4362592315) (lf 17114833147) (lf 1117010368754810966)) (node (node (lf 123705863905425) (lf 127555966140476) (lf 123705863905425) (lf 123705863905425)) (lf 5302181903) (lf 3383707) (lf 98418102730800)) (node (lf 8560118009301034123428) (lf 6510321745) (lf 3260753) (lf 74774039199752)))) (node (node (node (node (lf 77978150488493595035746308) (lf 792721498568917004) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (lf 59927477723173) (lf 1876069) (lf 3309929)) (node (node (lf 95668115996815) (lf 846754801445732366) (lf 95668115996815) (lf 95668115996815)) (lf 1515687) (lf 2007267) (lf 9150422815860589019164)) (node (node (lf 33537319477261) (lf 8191246171619522560036) (lf 33537319477261) (lf 33537319477261)) (lf 96718788228421268288241696) (lf 115457138711704186634616894) (lf 98415418146824)) (node (node (lf 125905424130181) (lf 122053039210588) (lf 125905424130181) (lf 125905424130181)) (lf 122609976631495) (lf 3195163) (lf 753715))) (node (node (node (lf 1122437) (lf 96762392346636) (lf 1122437) (lf 1122437)) (lf 855780697969049742) (lf 1108012517094375590) (lf 3219847)) (node (node (lf 10182981046451145162756) (lf 720660608948895770) (lf 10182981046451145162756) (lf 10182981046451145162756)) (lf 16711622837) (lf 16712114357) (lf 9150666016837537234984)) (node (node (lf 52228882915343) (lf 103365904662576) (lf 52228882915343) (lf 52228882915343)) (lf 581699) (lf 70927023611969) (lf 417804)) (node (lf 1384489) (lf 6241869851) (lf 3506479) (lf 74772964802568))) (node (node (node (lf 13356032135) (lf 6174670860) (lf 13356032135) (lf 13356032135)) (lf 132504104607889) (lf 132506789388457) (lf 109961632940060)) (node (node (lf 1253401) (lf 10335649818) (lf 1253401) (lf 1253401)) (lf 68723839311931) (lf 8658034793) (lf 9150593972437638709312)) (node (node (lf 10625756967207516225564) (lf 122057602613296) (lf 10625756967207516225564) (lf 10625756967207516225564)) (lf 128106595147913) (lf 141304224686273) (lf 12013748250)) (node (lf 128104984289447) (lf 139653010940118) (lf 3473729) (lf 90169080578056))) (node (node (node (lf 7379454317793767399556) (lf 17180917772) (lf 7379454317793767399556) (lf 7379454317793767399556)) (lf 3825639461) (lf 1974385) (lf 1080987065535823968)) (node (node (lf 86871888846994) (lf 999887085454999584) (lf 86871888846994) (lf 86871888846994)) (lf 8523341883) (lf 2072701) (lf 1135039060915486832)) (node (node (lf 8265006124671624773776) (lf 999907975236386886) (lf 8265006124671624773776) (lf 8265006124671624773776)) (lf 184724396580942) (lf 3326217) (lf 103366106251324)) (node (lf 8560118009301034107016) (lf 53332555735073) (lf 3211609) (lf 122054918258696)))) (node (node (node (node (lf 1204359) (lf 1044923081459761164) (lf 1204359) (lf 1204359)) (lf 12685025453) (lf 16443580645) (lf 3309933)) (node (node (lf 97317584773263) (lf 891790798793261070) (lf 97317584773263) (lf 97317584773263)) (lf 1466519) (lf 2023603) (lf 1080973872335814686)) (node (node (lf 6241361933) (lf 999889283538616356) (lf 6241361933) (lf 6241361933)) (lf 141300197744817) (lf 1153061709118619838) (lf 12013600776)) (node (node (lf 8412526037914533249156) (lf 884828) (lf 8412526037914533249156) (lf 8412526037914533249156)) (lf 1108007568553853078) (lf 3178785) (lf 127555362193512))) (node (node (node (lf 1543577607) (lf 96764271394828) (lf 1543577607) (lf 1543577607)) (lf 35737416622121) (lf 66527500754985) (lf 3359103)) (node (node (lf 2080579607) (lf 792718202181648410) (lf 2080579607) (lf 2080579607)) (lf 16711622825) (lf 16443547829) (lf 900822191598682156)) (node (node (lf 105014166282383) (lf 8560181059691454447664) (lf 105014166282383) (lf 105014166282383)) (lf 125358554284164) (lf 70926889525313) (lf 806232303759261710)) (node (lf 31338833158153) (lf 12839492374438441861204) (lf 3522869) (lf 9126903816))) (node (node (node (lf 9740061028098481635332) (lf 655372) (lf 9740061028098481635332) (lf 9740061028098481635332)) (lf 8855301943827497320592) (lf 9150666052578913616040) (lf 1080956279210246184)) (node (node (lf 2214797321) (lf 8191147090228696973344) (lf 2214797321) (lf 2214797321)) (lf 68723839311925) (lf 141303956185273) (lf 9298239982621621616704)) (node (node (lf 88521357598865) (lf 140749300564016) (lf 88521357598865) (lf 88521357598865)) (lf 876623) (lf 9482770506747171700928) (lf 12013797408)) (node (lf 101716168319113) (lf 139652943757470) (lf 3211591) (lf 103363220307976))) (node (node (node (lf 1206980094170578948) (lf 8191075022739054264334) (lf 1206980094170578948) (lf 1206980094170578948)) (lf 103916265447589) (lf 70926084186193) (lf 6346436649659320827928)) (node (node (lf 1286173) (lf 127554087092256) (lf 1286173) (lf 1286173)) (lf 17114341567) (lf 68727329366109) (lf 9298240000213807661152)) (node (node (lf 1351843) (lf 122059079008326) (lf 1351843) (lf 1351843)) (lf 184725470445649) (lf 3260685) (lf 1112511167039520838)) (node (lf 11678351522) (lf 8657838113) (lf 3244381) (lf 140746616209416))))))
set_option maxRecDepth 524288 in
private def p16165 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x166403082af038d28f614885c30c6216cc11445838052160a2bbc5cf0aed28ee01980b68b0701fc03bc5830b9e17cc1bc407583d2006603a801900ed288e28083c283c3010c2cc41a380860d820cdc1e1054900760d1801d033521ee511887a83d707ac15245c58522176c2e245978c6e165a51cc84712d604644724a378ae628d631b857a9467037c07486529463140423849d18052071404089d104a128b611a82a4945715cc030460b86be0d74280860a873b13441ce436181be0182082c10506ce0d844b34a2782fe080a307c6310c1d0d861b081048fc30474090885686c30d7c1b3899310be0d84198898c8c171f84238459d8c161672511c36d131d28061c683c093e30f044b1c5fd0bd5186e30d86370bd522562c185cf0be62802082c965112a04122c6c6370b1925860148081038a27542bd82270c6e02542b9803b00c523ae06d80b68b1f18a42c748e7838a238e06e806580560192461c17f033d16562ca86350b3d22564c2850112f516962e785a486430c8415284df0ac921f61268157044e04ac04c487b92ea18861b4897e820b04144ba461d82fe07f230cc17f033118061c683c48b7310840cf430f8b9e160a082c35f06d628b42dc8105113e225423886190c6a16541b58369113a0c3c43e813d10f6042c1b58369113a04f443d812b0c010c3e089830f0c3618dc2d0812b145504162dc8369020a05044bf41058b7204ac5168369020a25844b188e3028a230c1af84710c3218d42ca81010c030d841ae89f0820b04141b488e7144618743108601144e25da082c5b9025628b40a281048b4718842d14281840a0a0410045fd8c6e17f2082c35f130a23ac4648471061e041430d86370b4228ae1fe81568b730dac2dc88a0944f0d7451545b992ca16e451487e3145a261451388528b7328b42dc4a2f87fa0dfa515c3f714551f8630e89cb078516e611c88eb061e1f8431b85b9049a089c04b8099009602a23f0c35f0c3611c43f04a2d92ca08444c24a2b82360f0a514c04b0136024a513c029142d23a61fd837e8fc321441b0857b0fc2020c02581170126026c4744a258b06173c2f9837e94470d7c4be8961042211c23f0c57b0c360d7c23887e110a228860148080943f28242f84a1786be285a505c4d1099a0f5a4f7c213043624da30fc17f004916ee14e84a7086906ce1f781b307f626822ccc02900c506ce0d983ef06ce25ea1b9c103140602b44f742838c421662140c17f044906ce50583e103660f641fe8a2083670ff450583970732134450f828106e60dac1af83e114420f6c28c851b07de25ac4548799133e23cc02980930132086c04f809b044e25543f8802913aa02044ce858106a6181c1a6861f0b7606cc217846f04960a942558417036e06ec494803902fe0a0c0cf4a2186d60fbc454814111e5287e1f7886685030dac1f782811151287601b80728a13141c28484aa85db01441aa834c8503014c1f08a0b07de0dcc1af8799133e0ff4479814107b2024c04c8399072e027c04d822712aa1fc4109802913aa02044ce858106a6181c1a6861f0b7610c42178471049613dc0db81bb12520f6c19584cd0a32146c15284ab09be0a04161816504420bb250dc221143305fc0ce4a179422020250ac22304b10cc6280821b024611c44d8808286430c8419882a4942709cc1388024942326c42384a0f83760622506c3ef07fa23ba505c36907de26624eac029038a2752504c6070b75281e2f9860306ee0d741e04a05832e0d32501c079005e044403f42bd80e201bc15e80ea94030fdc1bf49ff805e02144d8846e93fb181c30f49fb80720cfa4fcc0cf07350a2613682b50511179e2f3836493ef02044fac37713e7160c2e785f28aeb18a42ba44e9899613a2320c6370c3518fe320863e93d327a418a49f1815a03ba4f7c0ef137b26cc2bc45c78c82171a2dfc4870902264a0e3c1c7052226f42d6456d8ada16fa4f6c4cd09de1472317c5d50c5b18c4317428b84da0a2a159c26d05660a222dec5bd0c59202e086880a93d705542bd86370b4117662b685d88c4b132c25b82b709c515be2b78625092127a62e985bd8c7616f22e0c56f0b820a424f3c5d50b5f18c42d749e5899a0c1c29049e384de133427984aa850f09b414349e189d60b1e13382c68b2305fc0ff45118c421642286c511092a14324efc4d101960e0c1cd49db899612cc4ef44a18942109215fc4cb057d188e26589da882b133c0d88415086903b624a84a3071d03a6076829901d10afe15f84b509cd185e36d87010a8a1c12197c6dd0e0e14ac384431f865e0c7c152456b8ad6185a15dc2bb09d1184e26582bf09d116d630d86370c2507de31185b483e307c414b81f693bf0afc27349dd858213a24edc2c109cd276625984e093af00c410589d58102274e12589d18af618dc2dc49cf81260254038806f01a60c1415e8196939b15fc4e5c6210c01272601681c300c516ae30385aa8b5300c42d4808180f202024e3c1bb138b010c03149c380f6022a4e0c231012926fe0f480708bbb18d42ee49bd8c8217024ddc049011526e60f18070936f15e42c2c6350b0926d607182a4936718d42ca49b18c3e181c2c045a9831a06b62be86290b51065e26781ad0549064e0c98197004910de0d98436935f06b421a41e781960e6a0ebc1e703ae0a92206c40d0859) (q (ReplayFast.packedGroup 6 0x1b4e08e86d1842a0212367c4bb0a150a0e1b48ade81e302b4017828301e1175e1d5883e874b00a451541f783ee175a064c6d10da60e9436740c581920314012474186d6270a379c741007a1c4a377c47b06f11a3e1cd835085070a0c2bf80848d13086c10c890487570eac49a821512190eae107820b12210826104882e86370bc411f81a506350e9e1d583a70d160e9434743a787520e9c37943ab8dd61a241d586ee95eb0dac0464aa387d20df61b4837c8c7b12b4551456d8ada18f2579c36b06f12bc602a834c95df0e345734aed89060dea232c4650ad12bae09583d895d307940774ae7823e279c4e683c095cb27d45014ae387660da41b24ae180920d1a56fc3e906ed2b761f7837695ab040c109808281a328d42c28ad500fd031e06880c700dd2846508808495b704f41ec4373806e0d541b94a6f876e29ba56cc38d14c12b5e4f9837a95ab00040444ad38bd62b4651a89e7805e047c03f434580860d1218dc2ad063506be0128a13035e0a9218dc1cb13ce0c6a22cc2fb0a290afe22c82bf067d26c6018841913612b3e0298094959b0dac1bc8ab31385290e01c817f0842290a565c03104320202564c00100fd177e26d8ab31375148e08c85df15610c261848522958f089c4dd4ac5898618bc18a4ac3957a2b064f98ab0957f0c3c5034abd80522aee08c807e94d72abc1bb457194d615c200bc0170af92ae60178109015a01fc2bc857d0bba163c1a283a1074e02da55bca35156e17ac1bb4ab7808615e42be85dd0aea0d141d38060956b037405b4ab38b1617ca558c3f706ed271623d802d138a136c557c5770be52a161b38ab30b0529ee0148a7a8ae70d9c0148aaf150a15ca2f0c5e10bd9177e4f9807e8ae7010c2b985df15612ace021807f0af215f42ee857515630d1c21e81e0936311bc4d88080955f00a426d8aad93e6020212ec1b704b92aae024836f01112aa61e7839106952a9e1cc82bc86e701441a6837306952a9627d83f9078d2a8e15584c2954302dc005806087430e841a24a9f81a60e7a04ec04b013907ae0ec81ea94eb164c3014a2d846628b21cec387073927061f38a74813b02744e04a9d801602da54dca35153300bc03f4a9780a6187a545c0291516068a54ac12f077203ba53dc11106c329ec1b04595876e04b4077859502a929a61db812d14d203ba549c021033d16b62e085ad039523ae1c688ea8b132a3c0aa85a30b112a4601a806f00e6076c053405780ae0a92547c371026a0222546c04906de04b408189b7811226dc03f44bf82fe12fa4e2c1c313892a2e2b98a89946a280a288c5110afd2a1e1058080950312dc5404075814201d250cc207143128a60a08a28950b28d40404a838bc217fa540c2b709c929fe5108a370b3115ee01e857a94fb010c2bdc029023e03742bd807e94f728dc03f4a71806e29c2277c5650ac613bc2914a79860613cc2914a77882610d253ac3b3078126d607289b494c30ecc5304a73861e01fa538c35500a201ba537c0ad021a03ba536c2a5019a03440124a6b8b0a0222534c2830b120222533c4fb090211d2532c03d01ba017a531c227138529861f183c094bf01440124a5d89f612042384a5b93be0d2a51fca3f00d9296608780828c8b0ccc05081788ba7134c06b83ae84c302840f482608b930c5c2e485d28b97172c3224a5788e217661b183c2883b107421184aa889b12cc2268413084912462ec849094ab038c0ea4a47806e01445234a53823e020a321c2910c8527fe014807e93f30ad415249cf807a022243dc21314411b1e10986268c7700f40304637807a270a31ac053013118c626b86c68c5328d4313c02f01011886040800113851856024860d872a0d120f2c00b011107560ea81e50549181e02483448c0b014c04945f98af216144e1441b80a2106a1b9c04b139d01f603e83728beb01e44ff458386ce160a26dc36706f11036263840c885b131c21644c38986136a28bc4c50a2d1456262851481e301f40784343866e0d0a1a3c337068d03be03e80ee811b01ec046427d84ca09f2044c07b01110d1619b834480ff01e403f408380f2020a042c0790109176e43d85cf86ce18822e5c5db0b9516c62ed85b0852318c414845938b9e164a2c5c5cf0b150d9631b83648b4f18dc2d345c98c7617222e6c6070b990e063148380802f18a400b45e58c5218522f1c6290bf1178631485e08ad318d42b445678c6a159a2e1c6350c09124631384908823183420843818bea0e021b2c5e506c915a62f183648523170c14840178ad2005a2b3c567002d26ee1b7807b137527761c389f893b7132c4ee49d98996276215dc4cb05751476266851c8a471334291451f899a147a273c4cb09cd138e26584e289c3132c2704521899a1482059c2730165139626584e4886f133c21b49af899e26ba21ac4cf0869079e26881e6873713441cd439f89a20e7a2ddc49f0b75116622c89da94a3027c118813b012d293e04f80531381293601181fb01f5292e0508a4980a200d40ed8a4786aa01c2522c21d0b2112fe10e819c8567066425f82b2948707740ce4a2b810215ee2bd86371455290626b8678883700d430f41c78836107c25540c1843a08c42c8408b809201ec19b85730b0e177c03080630112022c1a280c105f206940e34a3f809a28fa2c1c0790b0528fe02782a4838f) (ReplayFast.packedGroup 6 0xa925b6c9cb078912fe0ed84be839f073c5b5c22d04b12da608e896e8ae300f42b843bf87660efa5b3c363077d2d9610f825896c713f433d4b6188fe2d7251bca21146e18ea5afc4cb099a158a5aec36b11992d6e09e8b59824a2d5e16580f8947f26d451f4b5583c6286a54ac10302a915be1f3856e9373012c04d89b882eb0cac09281749423047c27d8a1088fb11f44c840cd819a00924dec103137a2a525a9c31302b52a560818a9496a3042410187c8969f114c2464b4d80ee189a59dc369134d26e601a89b89673037408680b68283050404c4b17872204ac228460d8bc21832570c61b06e900660f589b500310bae11082ea95a3186c23a42ff85fe1482535ca6b03452ab6108850114af046c52b4a8582fe088413f81a085570b7c15540b181620092518c3f7129d1afe0028b0483a3121c35f40f383be074415240cd819a03ca4d5c47b12b50f3e24289aa8773084451841d3802202ea0a4c17f0291066e0e9819a860302c407e4149859608840fe412f825e0ee41e740f3860203cc0a44a69809600d450948b78212044408f88b694870edc08783c2941f133c268805306a1277609d80f891cb239409188f293630da44cc48fb864e0ccc4b948cd955a0de23d2c3e507ea23ea3d0c4cf06a11e5e1db83b311991e46139826f01f503d601180f48f0717ac1be477995ae01fa04bc141012d1dce26880d30549075605081d48b2b041c5344445820e1652124c249088918861b5862081e30424078476980522a1225bc21913610cc603c833085570aac25b4689890a2c5a30ac403167110461b786148703084c344433b8676104219cc33907011d1e1b78ae084070884101471d843a290a365c4d113b9005e00b8746850b12ac14281a08d87028419382628d7f0c4c12646bd8bd611ae1fe890488a30ecc1e74017802e1e42143c41308a226ba00bc7970e3a1dcc36582870bd6005c3b487a5148614543d04017802e1cdc10c87a485cb0fd41bd428795a21cda00bc7370c52005a133c42113f5005e2f5836b0e6e1e9437787a10e3a1dcc365826904ca00bc31380170b021e0c2d58a4306a61da40c78b3b036e105c133826506f21af435f847708d6117c36182e5050d1c763d284830e3a28d42f58af28e3b1b1c39b46cb8f2e1b2c3b98737043a1da408f86cb0ee61cdc1038031010a16043d285cd040e2d3410f87788d97081c39b86cb0e3a283c2c08a20941f00a410385ab0b9a283c3b482210ef21e945a68796941f09a41328a0e8d971cdc3c8836b0d961de411087690f4a2a1c24180768d97081c36585810c4d1b2e10386cb0f0600bc00b4b4d84ce0994091850105c5005e024833700f609ac1348016967709a41328b4c8d97081c59d85ab04d20994028803706aa01cc0db86cb0ed22d3601881888d970d543c8823904ca078c0ca87a5091a120c3654b3b84d6099406b802f023a2cea52ac367068d07560ea806f14aa01c20eac04f009a26d40ea8018969704f45a542c9843e0b2411781fc9697049407b4b4987662b9a5a3c2c109c92d161098b43964a27cc59a49bf806e0d644df4b4186d62b72590c3fd164100fe01f85d1062d2a861b483e506ed18e601e8a8e8adf0ecc1e145058ade18e42824577940e15dc2c98aa0967f17f432083c106c611ba0c6c00d03192cf61b38029156e020212ec22704b92bf6021860c958b272c57e4abf9612238e55788e28fb70fbc3ed4a7b813e2bfa3edc9e7023e0e3455f46cf807a29ea2c5c13506e20f9c1d9858a8b970dac55845bd86e202222c4c47b09b514561b586ee89db04d42c442f785ee13b416385cb0a2912de25b85bd0c7918361b6860c8a2f047c08e87da8513130414444e18562130a15bc2f7056d11161568445095a151456244b7895a09f2258c4b109c10f2607686ce835b06b40c74017802e020215bc4ed0792145a077cb3d01dd0a1e15b84b7050d2cf61ae8088967702d428880848c4712d43114b398a36050c1ed46718ce22cde4ed86130031162e2c583ce966b04640414b33806a09fc0ef819896630b3c07c4b2f841e048c0414b2d87de0dea543c031150d2c5e1b5803d038a2c5a595c57d165315d44734b27859603d2020c1bb049500fe01f8040964b0fdc1bd4b2380a618141a5812b07220f3a590c0db02a92c7e1fe837492c7258c1e1413195120dfa022c045026202222b8c57100c12a2654485ea963b008420a834c897f00d425f4b1b80a20d322c5c6090b16022258ccad306f12c5e1bc8aaf0b31078626d8aaf03c1274e4e98082962b08842c84b13939a020a588c1db0142098a587cad713cd2c3604c816301290df61f2837c83670de40d9837e961700dc19f4b09890a0dfa100c2cb0401181e1b78606960f0ff406f8af6960b0edc08380ee9607046c1f383b314452bae1fd837695530ecc2e1858507ce2a3c09a803b1551181e2ee85850092181c044839115d5080e0bf82cb04050d1e02183469603084c0404a73878629cc3014afb87fa037c57d837e95ff050430249bd937a01fa345c60507aa19b202bc3d50d15015602a80568b8300bc03f89f309b5010602085c095fb17bc1bb49f593ea01fa57dcaaf00c92be6029834a95ef00f41b58a6b00c10e9601e83a495bf0d1c2f0837894570d9c49ac3fd06ed2446011819e80db2a4c036490d86de181a482c36b06ed))) (q (q (ReplayFast.packedGroup 6 0x1c6e2528497071d1c561108a2689cb139422f471389ae1bd2388c1230da10eae00d801f00e10e061c083aa8e1b082c10989268dc71c2c197852d8e161c32294c529065e1c2c38845298a5a14d429486e28e1b14fc386470b8a8a14c438547118a5a149c36f470b8a761c2a382c9e7023e2e12379c1090eed183630683768db704444f58a028d0f0fa41bb86818bc2104233fc12901f115de1c685768c9f165c2c281e48c8f01441a6828700e118de32385688c530fdc2418b250bd617f43208aac8bb3043c4ff4549810616042bf89fd1396150e2ec8472855714ec15545338a8614cc36b85350e0914ce29985490dc9150e2a285430a5a1b6a04ac47f12e5024e04a83050125188601a8a9300e517e6087807e8b7b0d9c56143f987f22d4a25bc387019e02ca253c03d0b79127e3a4849f094e12dc2fc8acd044e2dca2fcc03b17061bca25bc4b7044e09c4137821d03f912de01c8af30bd216141b5827104e62e6c4e144a78f4e11ec3b587a303bb00e40ee8360893f1d243d382190062020451a85eb120a0fbc3cc444188f600c410c84b706be23320f9c0530699054e1b5863681cf09bc13980e6829b00ec53140e7827a03f202ec00d00b9015e1f28b48804f0a74149829f00ae08e40a680270eba2e64054871b03e6284c01c876703da039c0dd815283e7009c0a68b990e361d7439c80530e321e02013c14d1732015c39c8213004e18a42f5402780ae08e405487390906053426d8027145e1d6a013c21300a62b3c5098227004e02042c08a09049600e406841d1807206820a6c73900ae053439f8745042607442f58a3501062b5407f87910e79074602b814d0e8a120c517873e829b015c3d3848304261d7c0e8808115aa00040a6875683a30dac58f41af8bd617a451a85850c41061e50f81d082a7037c327414f853a0a6c138826f046e07f2068c71f03761daa02cc3630789015e3ba80570ebe1d241b584a700b204b4081846b0bd603442f44059894e19fc0248059029e05440a68710829f016425381530d02020c07f8790829b0dac13782730f2203fc04185790b0a110202cc67f00920d04253836b04e209bc103814d00b21d5438d8791030e03fc3b381fd0062089c2fc807e80b3081c10c8059030e1daa02cc29d05360a4c138849f053e09bc13980590e2607f401c81ae829b0dac02d8029014605340f98377029e27fa33fc4a70cfe1a1c3888029160d1a1e253879101fe280c2bf85a30d0e1c3e0958b208d0f09bc13980fc82a300a40a8467f894e19fc2bc86810f2203fc03f8083004e00c41038a5f030e1d8a340c75515961d340c38223040e1d3c08b80828cff16141b5826f04e619fc044812b173a03f43a845b980662e02253c5b906d61c94253879101fe1a1c2c28089139e1a02343c59f16411a162f483768b730dac39885b90bd2172a341c5fd06d601ec1fb8107076e2c941b2846307851a06387867f80762e0a2dcc58513660792253c12b04de09cc07e872488832e7c044436184e209b42dc425d85f2069415780bf147907ce014836b0af215f451a85850aea17ac12e418783b62df202bc75f0eea02741b0871500ae1c3c0888a030afe0ff406d8b9480af09c4139871500a6009406f809d053e0a4c0738039094e126c14e826d00ae139c0f984250eb2061c393876708f604c61fe8130830f070c32786870d021a0c22081870d0a095433f47598f46015e3ce809d053e0a4c38a80e706a60ff406f805716f11c563c287150e721c661b38b8e8e2b02743878a2b0e290d863ba87190eb227d439c8029137a040c00583608eb30a7414d8293053e1d624fac09d0e3d1c6638c8aa10bd617f408a8ad88eef00bc4fa47198eea1cc404e871907da0da4138802906ee17ac51a807f022e2e343bb4a5f84e209cc52f4b9f825603f25cec05117052e6e01d80249733012c5c144bd823612f22b0c14516f1146e2b2856109be146c152405780ae2be25cbc57f172b168c0aa812b16f12e4e4e683c68a4700c4291478395c61e0a131c1d7063e098a04cc145013117be2f78b2497230fdc5874b8f805229aa51bc223146d2e36118821f059607f25c5c2c501f929ae1fe8a6a867705f419d4643824212f628083c6851712f4145430d861a190a5c4ca350bd60a0a304c30f0c1128ae5018a350bd628aa5c3c11f14a62e164e68ad8970700dc50946d180621b421bec5ef06f902d6019811304f202d2065c0cb073d2c7e51a85eb163d2e0613c818e95cb0ff457241ad823a09e40d6808496ff111c2f2c5e50bd92df601a8b7a96cb0fdc1f2881c960b0da4436468f84622d922ddc4a90b761a3a0ffc21f03fd12fe56b80808567076c01a817f056612fa55bc0ab1695079609681e516090a5e01082c882f705ec2b34189852e03aa02ec1890016017405a4a65859603f23eec11d0fb924d61b38ab68d7b0d5c1a54571946a17ac49a4153946a1af20a7c14f02a615c212ecaf308ee299412e863689cb2a0427284b3033d2dee136827103312dc60a28092946f0ca45b84151810228d42f585790b0a0dac51b89cf02a224125bcc2310c692dde194825a829b0dac2f585e90bda28d42c2857513fe273c0a6863a86670ccc244826096eb04ec07e4b7384de09c41024b7183ba12241314a15864e28525b7c09f012f08c404b4b6b843e2daa3acc7570eb2) (ReplayFast.packedGroup 6 0x59c0b0819700462cc425b805507bd007e011801f02860f6c02ac303060d007e5058273003e039401b89b503aa031c02a816502be05b41ec80cf096e0e1c1a6843101f210cc24684f313c6147c059833f0c4612ec2b240b3896612e42b24055941609cc00f80e301ca00dc038801900aa03cc0678adb016612642528385084a0cfa063ca0b04e603941ed83d702be031c067419784e6007c07180e5006e05bc038819709420f7c58d80ce8943038c1398037003e05bc0388403099a0f4c00c80f30aae147c250833e8aaf0f641ef840301da147a183c307040915461db810d0f210eb61c680dd07de0eb2273c125027a03e2077c12d01dd044e2a88113147112ce25981c709cd155632085fd07ea13ec5b38a5c8aa705fc1108b328aa3239451c81211035143e278850e816323741f788da809b0134058453b8aaa143203bc0770105095e12b8551091d138601886d2818f014403880c700a90ab61b5864f06f5069617881a5055a16b225fc3f50c36299a25ac36b097d12a637e86ff0a761b52253cad7150d127e24182131199126e58089f315d9116e59485ec8213042408f88d2883b0dac0448ab30b950dce016868686c301441ab8072866b026c1b942cf859e03f211bcaab156616220d5c1ab046e07d2142c039083a0a12182c48511f90b6625b834a859b0b3438a42b795fa2a0c5304237852a08da14dc9f106e909f61f789f6818b0314075427184322882137c30514d9076625782df04f9013e25a8b4680330764027804d00310766037807103b226d20fec36b101107b6056844481cf1dd407381dd85361e4a0e8c3b715dd039e3ba80e704e209bc118820481cf1dd40e881fd0e720b640f687170e861e3c0ee87a701ce1e34014826f04e60adc04085790b0a2e7c25342db87660f9453942d98eea1ce424f82d882d305a436f42d98e2e1d4c3c4873905ab00a414fc5f90afa09b62c78253815a1bca0e8c77503a21ce424f87170f1215ec3a141d183a207f6013879283a31dd421c809f053e1ce43c9879903a21d5c08787850ed21c7a0e8c26f04e62dd20ccc5130dc61b9a068c1fd03320b543b081fd04a606643b680d1040e09c4136842103a1066616c819901a21e9c106872685b30664068821304161d9a0ccc2d903320344103827104da0b6c22b81d085b70b641b0819983fa0344103829d052607d40cc42d984a60344103803516f6078c3cf82130e65094e129843903fa0344103829d05260b6c3b7821905b21d8216dc253087207f40688207053a0a4c109820b05b21d9a129c43903fa0344103829d0526094c39382d9829e066453481f484a71e9c0fe80d1041a1caa0ccc27104da00e40cc41fd84a61e9c068820704e209bc15b82d50e4e07f4118849e85ab03443d382190e710ade3b282190e5d094e068820704e209bc129429f853e014c57f85ba84a700e45bd825303f9034606882b70e3d03463c9802701a211dc39c8a21146a17ac26d8785149e127a15bc79301a20a6e5cc81ed893e1ce20aec5b10c661382068c29d01a20a4c246845708b605740f689fb0952126c1c740d181a205765cc829d053608dc5b940d1891a1dd40ae836101a105763ba848f08ee123421c82d905a60cd40c1822504de09b435286a305aa0b6c35382b702b90cd61b0876a85b309c4137877b0e2a08143b5822713ae1ce215bc5590aa61ab20aec2d30a4a0a6c149826f04da15442ab855b066a1aec35586a90d721ad416c863d0d2618ac0ae863f056e1a72412c367169918ee06e863a902300a4466461b8c362bb2405c8df139e2372080c8b710162044080881a893b12741c7480b822a202a288c02f0a2118ee1b5863a8e1b1c34432820d1055070e3d7883d03862092288c11f13ce144405e4091809602424e7c3e707ca236a44bc3e91419187608e8896812b25c404a89668abb087430e44cb899613342ae49c788f617024dfc02913ed1bce015838d16711a0e08f87688bc3136c2f0890c8adf118c2b7458b87e213ec521458795721bca2a1c3710b15004e1b5812d0b2a022400985870b0a17a43414191841a01020bdc17b0409062e54f86cb01f9001e0c880070315128624a84a0869317f4320854281ab1b2c012834901aa0e7a4deca350bd626ae1f7837e8f3b2bf4385ca8315b1113e05683b700561e72221c12b14c9102e205866c863b04542bb42ab85e618ba0c2c443030a0aaa18cc44f14ed0bd617a89e0851b0c7414683188c5f0c54317863c865f144c197870b0dc105060298acf028202a24b9c02d138d241601b835500a201ca294c1bb038a24ba289c5130a51073e10e81ce88fb120c23e48eb89060f3a3d2c48313550e761fb87a486c300e41b0437397320dca067c0cf0739022e1b7808a80ab015450247a38afa15d42c78a9d00bd19c626b86708f3b0e343c88a7516711e461f78a008b172aa42c5857915911e0609d809f0c091d8e51a85eb16111d7e01583ef01ba2bda3aec0a1137d1d6e014893513fd1a1e1b38a6a8c1b0dac343436d86da010c2b4c3e90c19003e1b8807b0b0a15a40078a8e8eb32cd43aac9f316811d462418a2515a91d3e0178b5c8e9b0d5402881e3084228743a4ca5b16151d1610588cc8e7f002c39ec11511d5193e2f5864f0bd118ee1bc8aaf0c751cc60e2848515f515de01583ef01ba15da392c4a50849)) (q (ReplayFast.packedGroup 6 0x7a41ac80a1012a0eac03a821b035205840b380f70cad06a611c81e906b2028432e866d03920fec2d788fb0baa0a3433440958c4e0d9c2bc8a350b0a17ac4dd8aeb044e1f5c19989328103019c115807b125e02040df8029167a24d410389ff012a14d4493812304e90256103821b03522dbc04a41bf8a6a027404f80970fa906a610d802900f20d9c19b8889110e22145ad8879021e17e41db858308ca15e2040c22b01020db43eb40818eba00ec144407b80f6020410c87db1335025604a896c817f0dcc4528969012b027c0f04081806209f44ce407b817e28ac033822b01020e3c04a807b168102561038219042a025401889710c1a2d043fa85eb16b628d40d4409583d202844b88327081e0962040c0810432267a040c22b00ce08e404a80810fe105f61fa847f096901ee03c807a817f019c05f817d037e0b1c59e8207042a09d62de822b013e25c40f0c32704621a3c12f81b708ee07820dfc2c70e320db41158b6f132d05f63ed8b3d0432229a05fc0bf0fb605f20d4c5f90f9105f604e87f0817f1f6c4544081809200c403c833701020e9453f8579037e06e42c285dd04d226ec555874705f202fc2638a3c812b019c024803100f208e41b38337010223342c0857908ee16ac2c285dd04d226ec5558747121a089c17c84c70352030c1998261064e025411485b30c1e0a44206842d04ea05f40c742c784322cf2033c0671082019c3ed895484af2d6c49b40cb85ae0b1a033c06704ae032a1c7c03104f9095e105803106ce127c4fb83ef133d032e063806681931f6c49340c78a3e24c202cc50100b20cc2033c8310682021c433887510e208341b383ef06ee17b42ba897300cd01be260838e80cf120c1f7836706821efc01b83590172019c404804b1452026c436806f072a032c335406790ee1efc1b383770bd217742c2814b0092031c4e18aab121a21b4095839108060f7433686f10a9a095c1d380c900ce0c6c357426b806e0d6400cc09b003208d409f826a877319042fe85010772048402c454f8fb61f4a29ac7db110d0b9624382e48a5b0d9c014849e8a3f120c1098824881f089c20789ba82f7082c018848707ea12d2078c3b701e202b4162817a81730fd457685eb097e155420b80b88a372b4c5a042478bd617b451a85751442091c2cc423d95420f942f489f70b0a08f44e1450386ce13ce109848300ed13ae017849e897310641fb85890bd611ec1068115097113760908576897711ec4ae44b9871a2cfa20ec3f70455102e1f78ac50aa10dce452809d0fd90d2621f825885130d9c2b44277890a197a0c5c50116ce0ee2039c0350842078c1ac8072809b00d40bf8553029201345164073961601cc50d82891185021e0c5822b10ea219c4188087047201241fb8b41083a17ac2f481330b0a17744dd8747035208a42d9860f081a09dc10b850102360d22043c3730092004c04380a706860fdc1b387bf10e2204c42083590c52102c336866f108e14942a782cb0cea0bdc3324343890621020c5c8710316202213bc367156217cc2d285ed0bc617ac2fe83f7022a036c1c683431642056c1d88aa504ed062e25c818b013a21020c5c4b90456219c43a84bb04560fdc1b3862906b21374203884710da0b2c1ca818b0dd5137611583f715da17ac2c686291062051442382cb01fa133605580330e7912ee1fb836715da17ac2fe8551102512e611587bf06e620c2259c0ab0e7912be28083f7164a17ac2fe864114ad12ae2ff858f0e79129600885b886870fdc1c680db140e164c00242ab898e13241a1427784ee0aaa250c279000908ae11588228517088c5bb427d86ce09f20cfc65b051619520cec35903d200dc210819d1616067c1118288856b10845aa422b8fb623ca062c2b5018907de18b81f7045511d60e68258889f0d9c56e443f844e11dc566443388f6162420c8ad0881f16142f48b40860b120c18242df883206f416f437d87660f941e189cb06f901ee0168043066e17a413485e900f617742638a54868b2b7403dc07b005a010c1b383370bd617a42f685850bba15d44dd8aab14aa0d1403181a905f2030c0df82910b8a166c308842d081e0d9457183b702711096241890087bf1f6c40b43d98246288a1ebc50108e2182c57042df88ea001c16f8250870f049416589dc8303067400e8181098212aa135c09b012109a6134826b0acd074e2c781d2870b101c33b40bd961e0d7457340b987122c2a002c0bd000a02e20dac04906de16540028a8c836306c40da8024860f10645bf858886070d9c56f42ef8e520ac623d82370bc2177c06182b0840b0d5457c40f58596049407a820485630be451e41cb85be072a07bc0f70211045e08b821b010505b608c816c839712bc0cb856d0a05069e0f5845e82bb0ac40d3843f02ba072a163c2ef0b920b1a104c971070208242eb42a385320a8c0fa42c789d60bbc16b82c6835b13742554103806606b2077c10301dd0156243805483b314d40ec42b3821a113a045c02901150ab65af851a80bb000402e41ad842a06b2147c02f142109ce3458af883b311dc29641cd843a0aca0e4c1cd051e07220cbc2a903b105b609a89b682cb045c03b415f87c2181a07cc2a90c5d03ce1fb82ac81df004400689b30b0a03ba067c0510d79031e3408aa28167203c086885680ab11fc4ae401f803e) (ReplayFast.packedGroup 6 0x13443d041ef8c122af20ecc5330c2e1bf429886d48333144c0cc832f03b214e437241ed92be135c4a841e186d61f0a0e9c3fb12bd073e2948276839b0fa455f416d807a05b20e4c20b170d019e1fb848700cd070e42d84d710c1070613c838d01b61442057c031071a02ba0dfc5a10b3e165c2c28ae8830f082c25a4171830e0b920afc3f301b607b2081c20b13ed032648281ef05320e6a02bc0571279030e1b4836b113902fe1d981210535018603087ba815f09e4270810303a615f2039c70b0821019e08c8b350b0215fc50485a3062621f2030c061037a1eb2030c5290385010e149829d03ea2dea01ac47b1339001e0618035019214b4039800700861c744aa4043806a032403980670086018428a899c80cf02bc0648073006a030c003815f00ce05c45b482d3044602fa0b8c007018600d403980c900ce15cc10d817112d5057e29689510ed215cc084820313dd02be01a80af018504e625d89588193030c01a8029000e24d406489fe80cf019c01a4087950a28b458a4035806a0d9c043837701170fbc3f840878bd628d40458035018600bc313807f040e021c28b408b806a1f1404580c1000d047610d8626811700d40458a350bd6136c08e80350ff9047624187d88117030c045811d13de189a08ec1f702be030a045c0350186022c3ee8a98811700d4061800716a207da021c0c30052010c03c800703060d9c19b85790afa28d42c285dd04d215d42f589bb05560d1c2cc8379048210f4045406181862884014804300f20d9c19b85e90bda16142ee82690aea26ec55582ab0b32018411d825c815f2a2c1154087818600bc2f585e9146a161403f8087137501ce0618ad3089d019e3ad80c2806b001c057871d023a030c01a8b69027200d408e80af000e076c03980c308f6177c1138111045602840334139818602bc08e8035013a04e201ac0350092001c057822303b606fc11586c3087e06720dfc11d0222030a0cec1db033900d600380af023a030c11c80e7013a076c01a811104560284193817f0592154c0e7874b147d05965608116823b001c05781db037e028408e804902ca08740e683491621059608e8049037e001c05781db014205920dfc22b03c20476057809d023a22ca0b2c2230d8610fc50a411d8186271c03940af818602bc0e0811d126e057e0848203000d02be0618367039202bc017807f0af20594306877702be253a0b2c0c3005e1d5403f40af8452001c0e480c3037e02bc0b241bf8452001c21081e3006a030c1b3822b0ae206fa114c1c900e608a42c4895a8453030c54d85ea83ef2a6406141e188d62a2406141c980e6140c06141c180e6147c06141bf9432020a0d4c123126d06760508a1480e701cc0ce80c280e7030c017807f146a17ac4cf8073013a2d0445a419d823e267a039c99f0186146c4ae80c3000e22d403980c9819205c6101810880e7012c0b880c3000e0d9c4b88073041e23ac03b4171800e00d415a80c311d617020b2c7db111d04e63ed861c8197083c0b240c9823a25c2063c3e5077d030e00380c306ce219c1f783770bd2161406480c71375032600380c11011030e43a83431082001c1b38867165a030c2f540c7844e2912061c38d08160ee44098203108d00863ae83590042067403a40af86b226e2033c21d08e9006e00d8910800f030c41880c300ce001c4e28874800f05c4033847b0b1210642f8856b018e032403385890be215ac23d8419018e02bc2f485dd0186032c2f08747099210ac17785890bd217743a3842908f617841c984c900922b3411b82f90be215ac20c80c7141217ac2d3864106ce06f410684b9097e0b7c224843304a2001c26a84f9062e099424840cb80ce16242f8856b08f6106406380af018604e406587ae827311ec20c85890bd619042f88a090b4e0d9c0de820d097212fc16f83070496094421582f103ed032e033847b083216242f8856b1412030c21c8367091a210440481bd041a12e425f844908660944115887709a613dc18580cb1452026c2af8a790ccd025604a87be815f02bc09c8171818621d209cc06708f610642c485f10ad6031c064c0670b1217a42ee823901861efc39b873b013a20243a3842b0561031e0e084d9089102be0618841018621d403381bd090a030c2c48419041a10cc18385eb0be217b439b873b085219042d38a090ad60b7c237800708920d8c23084ad09ae14141c9838b015e0ce2061c06701861a0c06489288187032403381710352031c024823906ce24c423d8237159a178418180c305f210ac11485b70b3a161c5728138835318340b8c0c70192042e3eb809d111503de2f58a350d8d031e064890f018e03263ed80670882267a043c22704020422040c031090a1d12033c067019101ee056810b0175019e03d8341010e052c040806706ce1cdc39d834510cd019e07b8067068201ec0438b6f1011050e202867681ef0204021807b051221b2064c07b1061025604e8808810301ec43a806700f6020404e87be810301ec438807b0f7e0d64033834100f6021c050875d00760a240f483ab0cba01d40a583670102219c1f78b410cda17a40b885850cd226ec113831b04b2098427d821f0a7619ca040c0370472039c4018723100a07542058143059e200203dca2b00f6020404a8029126a279c49440958192019c497822b0a9e)))) (q (q (q (ReplayFast.packedGroup 6 0x23c253804301ef2c3c493408f8f7a239c43740438072014c07080430cee08842c88715011e29e413a404380860a72070c039053502fe03183e90101021e249849c8007000c004878280c3018c04380c7017e018c241827700c603840308355010e02fc01b8483040a03dc0fc40f594b60a52070c06100c602fc3a68483048102fe040806300c2038415581e101ee078415583e909060d5405f86f102ce05bc0b086590cc204245ac8224817f0da457685f114120cd41aa8483120a29c40db824b044e1bc40b188090d3e04dc40980f5051901860318483010201840548007010e02fc1158a330f6502fe24180a9017e09f43d540bf86d20fa457685ed0aea02a424180bf090602a451940bf8cde0d4c473881e80c3018c241808100c2001c05f80870f8220cc42a820d005a06ec55181910bd617b443985a70aea10640c689c8817f018c03080070102021c3e08855017e21cc0e281cc810f0204155806280c3018c040808705561efc003848300c2209c55181bb11c50186030819186a6120c1f48aa30be219bc3788a09014a058c31a8227032220c20c5caf9162e18d2030c48303e2018432f80a50d620d6c029836909060de42f88a0907d21acc5868227049603de1068830810f021c0318081017e038615580c7800e214a05fc48306a608ec144408780c60204043835b0072120c00382ab0f66213c0e283e90cde1ac4378816f05460afc346839f0dea0ea4376408780c602041b480e107c22bb42f6857501ee062c1f080f706d22bb42f585fd0906021c1d98369071a1e442a880c7017e03fc3d484f70f620b2c19582ea810f0f8407b836907c22bb42f6857511ce21c2021c2210086283c0298b0d053608cc1a8831914360a8c04340f786d203dc57640e180c6120c040836906f217b42ba82ab01c2062e3db88e710c503861b4848304d20de42f685750bd619042fe83e5076619dc325864d06ca02940c580e10f7d062e233833d0df50386029803901c205fc0128871108e1b2c0e2818b0df20e8c03242ab86d213aa134c48307d21bc2030c52900c1038611086c480c709a44c9403f80c6038401f429d80a62be414dc17f040608a20f3c279123906c6091829c819307841aa8051006e0d2c17686cb036203241c1829b161503260f380c8853b2c4c1ec429b89321c9214cc0dd0d210a5601b83550c8e0cfa149c25314ea2b62134c08104d2217a13fc0a9070909a6109813084770d4c57c826903e5073e01b833f089a0bb209fc05106b211541a64131970e263206ac38d10ad032e1068213105102064c78081129e1f6c41d4081934e0204098886d04761fda049c33102460d7c03b4081931e001c065809301aa25f443581e1000e25f419a88ad06d6268c040892a81ab0354003813f115e073c0f0c35500a2106c365834a839f120c42682130e9d04fe0038335109a173c27540d5934a0784241803704fe0dac0e7805106aa0bb41a5842701aa0a4c416821309e61b0407f8a4d027e22ea0e7c007039d09fe4028441111107860038335039f213422089168263024c4d240cb931e024c06589a3090a21ac09888f68197263c049829501520a6406589a50fee084c241896082a31d8c43d40cb82a20ff4065415191ea21fc34487cc8197120c109866102a2073c0f0836b0442032c4b641e18e621f0a0e7c1f104fe073c0f04151915605443f94299903a21a439887b8852b263c0498483052a090613b8355006e081412081f2852b001c115884d0b9e2b92149c483037a106422385e503650a464ef8b0a8127024c4ab428d844a1b02049c093134d030e01e8b41048e19ba049c98f0126030a144c0a50cdd030e061886c84d300e4134427f8906129c24d80290fa9030e24189990fee26f443d4093934e263c04980c3066a1d34457892d090621b44cc826b87de061a061c98f0126120c003877d109a25dc3bf826b01862c6213ec0e901b6194a05ac4a50169024e4ab89a90126269a0cdc21301a7225459a4093931e120c13b898f04fa001c0548483004e09fc1a98a0f00a62be40f98605012610c4069877309be0a2449684210336117a144c183041a19841128325080e13ba13fc4830b9e08ac4bb8b45109909f64c7827d0e9a24b4241827f04ef101c44b827684ff263c01b827d06b208143a68483041a07e60f98407112e035436281f903f6089431a86cd05a6034c1cd84a306120bdc380427d890608ac0038977109a10741098a25166909a60bf80d484832c7406a423b965621ea0ccc19902e609020fbc5250dfe07dc11d852705761bf20fbc5250e020bfc4f681f68477149411d81f784d207da084c109021b219c086881284ef029c33b413f821e2492048c09b0a42279409f8090830f00c40c342758e021a841e586f883b314cc0ec82750a8e14dc384427583b214cc370852f0db909a6290851d052a125427141398f4a04e200ec9d9003909962928264847f044447240c386ce030a0efc4cb0641069611f81a480df04240ef401b80de006a0d4c835035224ea0efc84b021a203202bc939106a015c49d40e583be09fc19180e505850076312861300390996200839d07d623ba130c3910a85097640583ed1461090633c867d0a4e19ea11dc7010dfe14ac36a42378fc2259a114c4b7004907de25481f70e06151436c41f78a7e14f429c86d683eb) (ReplayFast.packedGroup 6 0xfec037414f86b2013a037c0d50dfe059c2028b5b00dd041602c84810a4a143433d80590902149428680b3020a04de1aa86f6820b001c292850d09020fec08286ff06f605cc2f586df146a0c44363884281cb035433d40b380b2120405c80370a4a02cc09b814f09f6215c109816306b201b4072822102d1058e292804f166e29044c4414f826e02cc02c80b90a4a053c061c17f04420b3406a850b1732124c061414f890219ea036c9db1502184c4ec806c826f04dc059c0590172149404d814f01aa01640a780b30171013e0f1842104ce117c540804f0c4102ce240852502fe154c11080b309f6215c109816906b2058a0b4c52509d218c44c44163806e078c21084e48167088424085250d92084c42b83f10dfe059c0598404829f1204292850d12ce13f4188823702c504de02c848102d9035616680d50926142a06ac17f0442053c166850b0187126424b8284817f0f5c305836312c60dd205cc0b91082035405c80590a4a074c05f833508fe030c485888306d62c3a061c33508fe086401884b5111e13ec01882191596285c56b40bf81aa02e405f80d50172030c06a80b900b214940e9847f043200c425a80590a4a074c003888d013628a40a140d5929a02e609b8831026e035402c8169066a0834433835503fa02e20b4c137018e035209bc05901aa05a4494817506aa04dc02c417580b203542408169000e02f448a4169950e28d42f5848111d104de109817481ab26340658059090204dc02c84fb01961204292817501aa1bdc1e486e8826f0d640b4813682eb12040ba8a530712160458589fd082e299a09bc0cb09021494414885b038606f420c84490b6a299a035c037026d0076103801d0dea1bf433c806b02e61adc12286dc82eb047c27d8a53051e15fc1b18b6c82db14944b3850d16c505a61f8828f06c62bba0b3c69b02d61bfa0b1c1690d35042624288b280b30164016816312be1dd4084883f0ee2001c4a0805106aa0bb41a586150732052c09c80bd12a504260b18059005a257c2018775000e0424396883500a20d54176834b0c2a0e640a5883d01020fbc41c410992be28a444980c90eea01440fa835506960e64176861502961e9401b802f16ba042400f89ee82c7016401681630f4e21d402089ad06aa01441a5839905da07d430a814b11d602f44cf416380b200b40b180c710ee219c1aa8615080601441a5839903ea0bb41f780811706052c438416380b21b1c0b0ca350bd6120c0d94157800e120c514889b017b0e341f780bc829710c40f589b51209024e1088483012504261a58b1d045101a621781ac80b301644a6401f8656100c5a5813d027e05d4034801e80b3016442f40b396b602ca02cc995132600b40848059131904fe09e812502ed016608f805912ce2d6c10980830afe272c2be858f00b2259c195840311a20edc017838d015a0f1405b84f701ae159401b8355120a04de09f82be80b3084c0918501010615fc4e5805911a20edc30040598426048c041858113fa1e4c2bf89cb0a0201440fa8403027a2b6c30a83db07320e3402c83c508fa0d8c1ab84731636105c21881a70a96077a084c98d021228a45ad80f0821328a4451810392ce14040918213010616042bc85cd0b0a25d44dd804906de089c081824305c20b1414041038246020c2bf89cb0af21774198805906c60e840d840f19326084c52985790b0a00bc03c89751146234419b8049158e03c207ac00712f503861b588ae811b252c0038940808f0dc41f3813507662c0c08d85fb0c0616142e1800f0b4a2a3c022808d07a211840ab804708b20bec18640c9800e250a061c007120d020623d86f0800704641f6836916861de41be84690005019623d8b0e805b02040168065108102fe0038834811f29c4028835501e90196382895480af001c49d838d00ad018e267834e80c30ecc1f281b08087078c1b0402d805a01840318041800e261201fc3e507da23c2016c02d007e018404088750e9a24c40e4899e807f0324016c06300c202041b480bf00860d4c01680a9007e21941d986850b0a170c5918160807f00b4054804300c6018405f808104fe267c1a9803f06d2109445a87fd005205b201fc3b306d22c8c21281ef0ff900b6031802d0086018405f808106d200fc052887500c60184040836900821fbc453803d048e0dda020c7fd06a6030c45a403f90ea1ff411d8029020624c2016c04306a6018c03080bf01020da41bd85eb0be217a451a8a090b8600b44b88109051225c41a98369165e062c3de822704760824020882e805b018c0408061017e010c1a9828906d200b4432823b094e249a016c35315f20e44169836906f617b42ba85e90b8617c4504814b0766062c22883cd044e131417e808f0e6a1ef411d882f005a06ec032803f049d023e253835315f2014c07080f6808701840318043017e02044b88369011e121443787f9041e26fa047c97106d20dec2f585ed146a15d4047810990ca1fbc1078a20811f25c4597808e808702fc03180610102010c084813682c320843de8639100d04261b48109090a21bc3fc88b1005200f411e410986d20dec2f68575021104de43287ef13361a24453410986d22c3c0474043817e0184040806306d2010c13f8485060a21bc4cd8ac30ff1010e0318061079e018c0408369017e0dec2f6857500c2)) (q (ReplayFast.packedGroup 6 0x24c0388483036617b404488668137046c3054097818e024e038801d02c221ea046c02916ba0232048c2390a5207c432f408d944228d42f5810910220dfc1f7803c8113178c1d64077864a137c15683d30abd01c64cf87db10e900f61b588a8803b00f400e8954807b00f400e87f0807b007407a803d003a267c4338077133201c44948b89159501de53d88f301be29ec47983fd16f204ac36d40718072014c1188b79149e05fc066855c807b00744cf88a910ce00f4014871d006a18ea01ec867002e00f41b5892904e215e42c2808902a60be410c879b14fe0e9415781b901b228f2037c2190436244a031c4d100c5007600e87d9003a01bc00387db106901be00e806f011a01dc1a980a9012201c41394077811a01dc1a98af90276137449b812516b61b2c593408d80ee0234029809301522dc2049c08d04ba04e4246802d0a4a10240748298812302a412e840701d2194406f83de811b01dc4ae808d09ba095a046c48d0f4a00b429283f509f602341c3850c811b149420286fe80ef0acc460407187ee02c2037c01d0ebe224a02acb0f008311dc02a802c803b010400e8070808f046c037804680e3001c3f1404b946a165c35f8aba803b010400e83ef0f7e07443e5401d808200742b0808d0f7d0076073804b003900ee2368a72803b1efc051803b0e421f143fe87cf0232018423b847b08fe1fec3ff8353146e1f5c56585790afe16144e5800f0fee0ca410f8077045e0072007c56f001d01861b58b908097039c04887bf0e421ff423d847f0ff61ffc046804b00e21f2a01dc0610146024c3ef87bf0ffa11ec091821b010615fc4e585010f9e1fec1fb8353097a0e2413387d7025200ea049c7df0f7e1f143fe87cf06d6086c257406181221f7c03087bf0e421ff423d847f07de1fec3ff804f00960edc3e54091817a1efa030c7bf0ffa1fdc10d8060811b1c143fb4087837e0552040c551117101de10f825904be114c578834d052e075a038c9e70afe272c2a840598bfa12f2025c13d00b1010602580410fb60c74411406f89f611fc1be40698462087c1004041949e031c0378041149e001c04f8069000e00a403c809f06d20f941d9804f12ca088c52888c9021e176416d87790af211b4231863680df01045278007013e246c5658a350bd60a0c034c09712fd0106527804080971d7c0254059880612241a98adb0c2a0f6c1cc839703ae14640e3845f00d2117202bc2191115013e10d81b080971f6c404400f8766003a01dc18304f204840cf401d844e08b43a0803b06960e641314019803a0064037401d90be006600e80190102032200ec94d0033016400c8037056a013c003804b0102007423b891b12f601041358156809f012c514808100320074247898d003e03c2025c059003200dc15a804b00de013a025c081003a11dc2ed804f00ae001c02583e9017a25da027c85f129a013c098898e80df0204063404b800e129c5878914803301bc025809b006e0074068805906b201c422b833f010e0062037c08100ee253400e8477011a001c49d83ef126e001c41a89ef00dd01de03b808186aa00dc00e80d1091a123c040890501c60bb4267844b02960cfc067861513bd020622982ec80ef01dc003804112ca001c4298007012625ea03bc8a310be264c081898c80df0cc41b181b080db14041f780be80d70da4070404f8196013c42e4059891a0072027c0cb0416248200ec05900d600744a5895307ea013c19a889106d620fc02a8b0e809f01ac046801d80b201bc243801d00d60cd41aa852500da013c040809100ee1c4c43740918e2622c203bc05900d600741aa806f090e1494036804f010201dc389899a81030d5406a4077890e0fec1b5837b0bd628d40368b2f020a25c2036c487066a0fec43a88b506d6061c07b401d81020164037848700d600dc292814f003a01b433c800709ae260200ec3fb090e149404d800710a2227c4bc898106d60b9426b85eb003a01dc51a81af14b2048c11388c7029225c2040c05900de121c03585250122020451483fb0285024604d8081800e214444f891902f625e2037c99300d702e401b80590a4a02040a7809108fe01ac036806f09f607b433c406f80b2149405c806b012211fc33d850d00de04dc523406f80b2149401b80b9029e01ac0368081012211fc003867909ae24fa035c08100b2149404881d308fe02e40a7800700d613ec0f6893b06aa0394378406b8122001c04d808100b214940e9847f017201ac08280070a4a074c23f806e80d70164292850d0dfe059c0b781a900a20d54482806b02c5024602c85250172053c0408037106e25144a484fb07e211e426b811f012201b438380c30a1902460b384b10dfa05ac34c40818172016429280b3029e024427d84fd010203d41aa81050a4a19c44b4408189f614940a78481000e25ec082808081ab276c06a41638a4a10140cc83d3069504161aa805103c2106c5ad82d881030d5427e84fb12d20fec26b808101cb1bd40b780d580d62412048c0590172035408280b309020fec02c8525006e053c036817f04420b340728a29080a02440fb81d90a160b9c21181a081cb149407240d5820a016429280b90902026c06a8162826f0d5402883c91616108c0c9834b0a161b2c25b84f109cd035606a813682c702cc003809b020a016429280b90902) (ReplayFast.packedGroup 6 0xba200dc017003a01ac02d8b6510da0254411873b026a011c011884710e211ec1bd85e90b0a2bd4113801b03fd00ce1118024805b081c012c1db006e05fc062861880470fdc035801d06aa014402d81e9143a21b404a80d7026a04540aa85a10b3e168c2fe800f0bdd006e1aa8b1c802701441aa8748801700741aa805106960e44021802d00162554433803d11e60ff40098a4900ee0954111896b022e15f451a85e30bd600cc377899c8027002c479801d07fa010c454802710ce00b44aa835500a20d2c1cb839907220bb40318929159600c410c857d0afe12d45b085e30b4611dc01a89a1086207a418f8a1d01ae016422f841f038e14642b1855f07aa141c287823f0cfe055409688d28017010c044801b004600741aa805106960e6417680270086018c005888111b22b2c018821907de15fc25a817d139611dc23d890311fe10c40f4831f011e0202005c01b00460074013805106aa016c1fb8025043201bc085806108ee11fc23d8933125e0ca40f4808f143a22f406b801300161112012c01b004600740288355006e2cd4069857d08f6163c0368b1d125e009401884b280db008c59a857f0b4615f42f180d308f611fc23b83f70232006c00e835500a20d2c1cc8027005a00dc0f48a1d01ae05540ad82f300da0bcc25b812701d6009415382c108be105c2a484ff0a020c542ea85d10c5a171c26182f50d2a07ec34b406d86160d540288a1d01ae0d2c1c8808f126607041c6851101f20eba00dc01d06aa01441a58399008600dc0388023008601dc1038223047e020c51a85eb00362d04440401b808601dc1038023044608fc041857d0bc6034c23d801b116625bc1b5816480370fdc0218421003501661aa84d3039e0e241d74023803a010c028803703fa01b4404882300b220c4043837b01e6022c04685f31026008c10b85a5108e0b2c08a870f01f9021e021801d004e00b4420806d104620240fe835500a20d2c1cc82ed00c611dc23f847b10ee21c421881e9063e287406b8087011f0d540288a1d00c60d2c1cb839901d6137c22f81c705a2146427a85630a0e0f5433f408d90620074028837b01e612bc04585f31026211c01185a5059603ec07e80ff0e1d016600e882300da00b4420804303fa0d54028834b0722292403b820704aa088c42384af08f621c41338033071201642fb4087902604b41db8107010d022e1bd85eb0b1a13340124089814e023200dc01d06aa2c2c028834b072e0e44176803703b6292403b801b04aa0094019841480ef00741aa805106960e64176802703b62a4403b84130842062421a407786aa01441a5839700c600dc58580ed030101c605382bc808700b400e809d00860104420895712aa000c4704043803a0274016804306ba21044aa88e107fa2bba021c01d013a0d540138205005a0144031884112aa23840b2893700860864048890e8087007404e884102ca24dc102839707320d540f9805100c62d0c23b847f0f4a257c218842f0a12013403b82a480670d5401b81e30842099c021845f0712174a016c02d006608e4033c01d014e023a016c033047200740288071005a02241b48b05136223e41098066811300cc11c8071005a099457685eb146a1b1c019808910cd01c600e835503e60814028848d169e01c2044c01d06aa08141c8802700a2018c5b28aed0bd2170c044820d0422024c4368831108e04bc0454089847200741aa8b6515da17a42e185f1141207cc102848300a2208c436818b044e05c4125802d036e1234038c44b05222872019c239004e00741aa805100c60d2c04680a7006608341098211106202444234033803a0d5411c8483011a029c044835f00a20d2c1c880330fb623cc1fe809711a602640888227005e1b1c06d85f513a6285c2c0857d082e28242c785e3161609341c480710009025e1fe8750809b051c11a863480670074013823909060d5404680a701120d74028806300da208c433809b108e025c0a2804d059620c407e81150f2200cc05584aa812f00741aa80510696204c08384b70aa20e3405680db083617fc418858f1475023600e803706aa0144553834a811300741aa802700a20d2c031808904260844046870d01222112049c35500a2018c40a88190123106c02684b6811b009c044821300da2bb42f585fd0422083400e835500a2018c42385511062022e02688128113022403684f301fe04040a28b57022501b61f7806c81132bb42f58a350c4e219c4118aed0bda178c2f88a090bd616342fe801d06aa01441a58391090615444098099044e04541c680db000a092c1268b3f078e01c60c283ae80db0ff440d401d803a01b4045401d803a022403882130c4e00740388483144902263df806d812e007411c809f014a01c42418089091a024c0e2865f0356024403682070b2101b600e8071090602340fe83790be2282411c80a50112123432f866104a20654110866300e200742418867108e0b74036408d811201c400e848304260232048c01d0472027c0528090813f024c00e808900e2120c11c809f042600a44ea89d1102205441138a1702821504246802c813f219c00e8071090626ac049845b0039024e049801d00e2120c43d8a350bd602244d5899c812702244384091811201c4241848d01210226044809310121d7c4334089812e0d4c57c8391003a))) (q (q (ReplayFast.packedGroup 6 0xbc0308023002a000404281bb01ba16042be85ab0aea163c02e805e800b00bc01a806680070224001800b008d000e0448021002600c40478219008a001400c8a530af215f42bf89b30b1e272c001803d0022022c03a809908320232001c38d023e00641db80ad0b1629bc1e080b7008604ac1f08002802300641938b87009a028409f801f07c2010c27d80108043001400c8a4b004e0084046804906de0114047811f00e6013401b808b0a02086c08e85810af215fc4fe85dd139601ec3a3836308e610ec23840378032008403b806d006e025a01fc29f007d012e16a802c80770b540194011823e0e345c98a52801b1c444e683d8800b001403c400b8af60112002c045000a057c01e4005808a023c0028007800e0222004c38d022a0fcc06d8aef0a22279c02c83b50afe060c2d189cb07f2056c0e583c6800f045401780a50d8d0016044808f008a00140c1811907e6036c501838d0a2215fc2d189cb02b605540048aa5078e0aa40cb813313d100160318095005e012c0088005014600bc08880150076015c040808305da01fc10c812d0832036c21385810af215f42bf830f00fa27f42d580ef0b1e168c1b183bb077a002c0c7800708e60cec13d83ff0a09001604a804b0022016c002835505da00dc04f800c802301140f4800d801a00f2002c02f157615fc4e5857d0bc6163c2bc85dd02320fcc0468013004e036c1c680b7000a086420c8aa50762004413d874702ba16a2025c0a70089003609683f3036a012c01385a1001a2412051c03d151a009a04ac6cf008d0166033803100b22aec2bf85a30afa163c1f9811901b60e3439e815501460252053c119005e2aec052c57d0afe163c2d189cb07e6036c004873d02aa022c051c0ab0885027e4d782870e360cfa04dc121005700ac55a4099823e02ba027c3b307c6013a04bc19d0142154c193822303b605fc5b5826f03b60284116822f147e26d419681791622100c245407b878a0e841e14035871a047c0458097042a09e42c0857d170e17342c7809500f602ec06e8035015601ac0288501027a2e2c1714075871a025c2be858f012a035c1ac8074812f024c368808a812b024c250808a800300040f34093800208da048c0010f2d023e0008992811b00044c8408b8002259a044c00110bd021e000885c810700043c5408180021e1a03cc00111d901de000879280e300043da406f8002203a036c0010f2901ae00087e880cf000449040658002252a031c00112990186000894480b300044c540578002262202ac00110b1014600087e6809b00044c7404780021faa022c0011319010e0008994808300044a3403f8002233a01ec00111a100ee00088ca806b00043e3403380022312016c001117d009e0008974804b0004424402380021f9200ec001123d006e0008908802f00043e8401580022472009c0011245003e00088a2801b035c003400b81b602d2004c38d0c85001e0968a948007035c3224001800203d40038001003a000c04e80190456250c4c288530906066a001c00101ea0004001822b003a006400388a1130a214c003801d0012246c010898308f602f2004c36b000e00740188acb043205f42bc89870b0a0024220898280131d740a683328007000c0008007128622844c2848306d62d1442940038002001c450898510a60004003801d06d605944b2806108ee11ec23f8983130e0d640f4800912362b2c01885790afa087c2c2858f00050026210826700121172001c00316ed0026145871b086d000e113873f0e81000600680130016000c004800f000223dc59d8041007e2c3a009c3f70016000c004800f00022cec02a400f800600044cf8003000224040058003001200044ae800f11d602f2007c0030002002400e802706aa01441a583990016003c026895d07ee0bb4031843103d60a9450e82b9017a0e3457384770b7e0edc4d6808f11ad003e00e803706aa01440384009801200360018001133d002600480030002002c480801d013a04640288355116a269c130834a8017000c00088748013000c000899f000600044808003000221d400e809d116a002403b82070eb1002600e809d0006000445a836b10ea148c4984003803a0d540288063006e00643ae81dd0142075452382a105da29dc4d7871b16150006021800b00ce010c00e805106aa0004004800312510026000800b133223cc02188a9026a0fb43cd801d10ce005c035805106aa016c5658031043215e42bf84b50b0a168c23d8035008a2a3c57a81e9001a287406b801302b2105c0d285a880072a4410e802480030074021800b00d60d54028801700021d345488003001223e447f83e500c9002600b8001003a0d540288a9100061d3401680088007007402d886d012a208c39d80470066211a000c0270036000438288f8800300040048219125a24bc23d80028013046459a80d30af215fc23d89cb134a003c459400187ee046400e805106aa07a450e80d70012086402b892d09da0ecc00180010075002600e835500a207a450e80d70026105c035816507ee046403c806300b62cd406985490b0215e42bf830f08ee13dc23185ab0b0a26cc2d189cb02aa056c095830b05e6008c1d981351382179c44c810b07120054004821f039e16a40c782490c91008e457896d03ca087c46a825b059608bc116830113f2) (ReplayFast.packedGroup 3 0x304014808b000a086c5c380350039001e5b780890122022c060808f009a004c1f1800c800301140318001001601e40038008801701e41f9808903a200f2004c009010d0006022808900020064023800b0022080c02540118016080c0088a7d0075004600a887b0afa163c005803900a60e3408f8010802b00a401f400b8016006c0328219071a047c5c38a53008215f42c7825300562adc016400b8052023c009887b037603741c6811f0f450006000800b0089004601580ab0c3d002e044808b0032011c031808f10f600e42be858f071a29f404d802701562a5a000c089011600641c0802f0126000401a80128003)) (q (ReplayFast.packedGroup 2 0x46400380db0011002e000800500f100265cb8abc800f02740234005800a01a45b7809d000e01c4037810d05260152003c09d000e01ac02880c1170e086400b4007823e293c026838d15b20adc2ff826d00650016003878116de024c04e800500e201543ce8024800b022c04e800500d6013c0284005813a) (ReplayFast.packedGroup 1 0x1800f008a00040028089001201e40038029157a15f42ba81a3004d0026000800b07e6)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok16165 : (runProg 6 (evenMask 217) (s16165,get4 s16165 0) p16165).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H3_R1_H3_R1_H2_R1_H2_R1.H2 := by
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
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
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
  have Z565 := (m.sepC 11 (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z578 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z583 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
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
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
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
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z732 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z733 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z754 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z760 := (m.upC 14 1 [15, 30, 46] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z770 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z802 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z909 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z913 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z935 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z973 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z977 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1004 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1012 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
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
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1069 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1073 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1092 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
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
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1123 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1174 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1176 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1188 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1243 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1258 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1269 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1270 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1295 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1318 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1346 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.pinC 26 0 (by decide))
  have Z1361 := (m.pinC 26 1 (by decide))
  have Z1363 := (m.upC 26 0 [27, 30] (by decide))
  have Z1364 := (m.upC 26 0 [27, 18] (by decide))
  have Z1377 := (m.lowC 26 0 [27, 24, 30, 18, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [27, 24] (by decide))
  have Z1379 := (m.upC 26 1 [27, 30] (by decide))
  have Z1380 := (m.upC 26 1 [27, 18] (by decide))
  have Z1381 := (m.upC 26 1 [27, 10] (by decide))
  have Z1383 := (m.upC 26 1 [24, 30] (by decide))
  have Z1384 := (m.upC 26 1 [24, 18] (by decide))
  have Z1385 := (m.upC 26 1 [24, 10] (by decide))
  have Z1387 := (m.upC 26 1 [30, 18] (by decide))
  have Z1390 := (m.upC 26 1 [18, 10] (by decide))
  have Z1393 := (m.lowC 26 1 [27, 24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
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
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1881 := (m.upC 36 0 [38, 4] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1893 := (m.upC 36 1 [37, 4] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2032 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2036 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2037 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2121 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2130 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2245 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2246 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2249 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2296 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2350 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2403 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2436 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2443 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2447 := (m.upC 47 0 [45, 43, 63] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2449 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2451 := (m.upC 47 0 [45, 63, 15] (by decide))
  have Z2452 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2454 := (m.upC 47 0 [43, 63, 15] (by decide))
  have Z2455 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2581 := (m.upC 49 1 [51, 57, 33] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2708 := (m.upC 52 0 [53, 60, 36] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2873 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2874 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2879 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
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
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3069 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3281 := (m.upC 63 0 [59, 55, 47] (by decide))
  have Z3282 := (m.upC 63 0 [59, 55, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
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
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3991 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z4359 := (m.poolC true [21, 59] [32] 0 0 (by decide))
  have Z4657 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4659 := (m.poolC true [47, 55] [32] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [24] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 12] [24] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [24] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [24] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 39] [24] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 45] [24] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 53] [24] 1 0 (by decide))
  have Z6021 := (m.poolC false [3, 54] [24] 0 0 (by decide))
  have Z6022 := (m.poolC false [3, 54] [24] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 54] [58] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 6] [58] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 12] [24] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [24] 1 0 (by decide))
  have Z6053 := (m.poolC false [5, 23] [24] 0 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [24] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [58] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [24] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 45] [24] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 51] [24] 1 0 (by decide))
  have Z6089 := (m.poolC false [5, 53] [24] 0 0 (by decide))
  have Z6093 := (m.poolC false [5, 54] [24] 0 0 (by decide))
  have Z6094 := (m.poolC false [5, 54] [24] 1 0 (by decide))
  have Z6095 := (m.poolC false [5, 54] [58] 0 0 (by decide))
  have Z6106 := (m.poolC false [6, 12] [24] 1 0 (by decide))
  have Z6110 := (m.poolC false [6, 15] [24] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [24] 1 0 (by decide))
  have Z6138 := (m.poolC false [6, 39] [24] 1 0 (by decide))
  have Z6158 := (m.poolC false [6, 53] [24] 1 0 (by decide))
  have Z6161 := (m.poolC false [6, 54] [24] 0 0 (by decide))
  have Z6162 := (m.poolC false [6, 54] [24] 1 0 (by decide))
  have Z6164 := (m.poolC false [6, 54] [58] 0 1 (by decide))
  have Z6238 := (m.poolC false [12, 17] [24] 1 0 (by decide))
  have Z6250 := (m.poolC false [12, 29] [24] 1 0 (by decide))
  have Z6258 := (m.poolC false [12, 34] [24] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 39] [24] 1 0 (by decide))
  have Z6282 := (m.poolC false [12, 53] [24] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 54] [24] 1 0 (by decide))
  have Z6288 := (m.poolC false [12, 54] [58] 0 1 (by decide))
  have Z6314 := (m.poolC false [15, 34] [24] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 53] [24] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 54] [24] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [24] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [24] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 39] [24] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 53] [24] 1 0 (by decide))
  have Z6393 := (m.poolC false [17, 54] [24] 0 0 (by decide))
  have Z6394 := (m.poolC false [17, 54] [24] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 51] [24] 1 0 (by decide))
  have Z6482 := (m.poolC false [23, 53] [24] 1 0 (by decide))
  have Z6484 := (m.poolC false [23, 53] [58] 0 1 (by decide))
  have Z6485 := (m.poolC false [23, 54] [24] 0 0 (by decide))
  have Z6486 := (m.poolC false [23, 54] [24] 1 0 (by decide))
  have Z6510 := (m.poolC false [29, 45] [24] 1 0 (by decide))
  have Z6525 := (m.poolC false [29, 54] [24] 0 0 (by decide))
  have Z6526 := (m.poolC false [29, 54] [24] 1 0 (by decide))
  have Z6582 := (m.poolC false [34, 46] [24] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 46] [58] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 53] [24] 1 0 (by decide))
  have Z6593 := (m.poolC false [34, 54] [24] 0 0 (by decide))
  have Z6594 := (m.poolC false [34, 54] [24] 1 0 (by decide))
  have Z6605 := (m.poolC false [39, 45] [24] 0 0 (by decide))
  have Z6606 := (m.poolC false [39, 45] [24] 1 0 (by decide))
  have Z6607 := (m.poolC false [39, 45] [58] 0 0 (by decide))
  have Z6610 := (m.poolC false [39, 46] [24] 1 0 (by decide))
  have Z6614 := (m.poolC false [39, 51] [24] 1 0 (by decide))
  have Z6621 := (m.poolC false [39, 54] [24] 0 0 (by decide))
  have Z6622 := (m.poolC false [39, 54] [24] 1 0 (by decide))
  have Z6624 := (m.poolC false [39, 54] [58] 0 1 (by decide))
  have Z6665 := (m.poolC false [45, 54] [24] 0 0 (by decide))
  have Z6666 := (m.poolC false [45, 54] [24] 1 0 (by decide))
  have Z6667 := (m.poolC false [45, 54] [58] 0 0 (by decide))
  have Z6682 := (m.poolC false [46, 54] [24] 1 0 (by decide))
  have Z6690 := (m.poolC false [51, 53] [24] 1 0 (by decide))
  have Z6693 := (m.poolC false [51, 54] [24] 0 0 (by decide))
  have Z6694 := (m.poolC false [51, 54] [24] 1 0 (by decide))
  have Z6701 := (m.poolC false [53, 54] [24] 0 0 (by decide))
  have Z6702 := (m.poolC false [53, 54] [24] 1 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 53] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 45, 54] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 46, 53] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 45, 54] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 46, 51] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 46, 53] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 45] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 46] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 29, 34] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 46] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 45, 51] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 45, 53] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 45, 54] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 46, 51] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 46, 53] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 46, 54] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 54] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [12, 17, 46] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [12, 17, 54] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 23, 54] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 29, 34] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 34, 53] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [12, 39, 53] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 39, 54] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 45, 54] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 46, 54] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [12, 53, 54] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 29, 34] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 29, 54] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 34, 53] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 45, 53] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 45, 54] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 46, 53] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 46, 54] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 45, 46] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 45, 54] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 46, 53] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 46, 54] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 29, 54] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 45, 54] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 46, 54] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 46] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 54] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 39, 54] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [29, 45, 54] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [29, 46, 54] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 51, 54] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 53, 54] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 54, 63] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 45, 54] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 46, 53] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 54, 63] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 45, 54] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [45, 46, 53] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [45, 46, 54] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [45, 51, 54] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [45, 53, 54] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [45, 54, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [46, 51, 53] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [46, 53, 54] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [46, 54, 63] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  intro h8 h10 h36 h38 h44 h55 h74 h85 h98 h102 h108 h119
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u10 := posOk (f:=f) (i:=10) ((cell (p:=z) (x:=9) (s:=0) (by decide) (by decide)).mpr h10)
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := posOk (f:=f) (i:=85) ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mpr h85)
  have u98 := posOk (f:=f) (i:=98) ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mpr h98)
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := negOk (f:=f) (i:=119) (fun eq => h119 ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u21 := (R u85 Z1042 85)
  have u27 := Z1360
  have u91 := Z1361
  have u37 := Z1871
  have u101 := Z1872
  have u103 := (R u102 (R u101 Z1889 101) 102)
  have u97 := (R u102 (R u101 Z1890 101) 102)
  have u109 := (R u102 (R u101 Z1891 101) 102)
  have u117 := (R u102 (R u101 Z1892 101) 102)
  have u69 := (R u102 (R u101 Z1893 101) 102)
  have u104 := (R u102 (R u101 (R u98 Z1932 98) 101) 102)
  have u110 := (R u102 (R u101 (R u98 Z1936 98) 101) 102)
  have u118 := (R u102 (R u101 (R u98 Z1937 98) 101) 102)
  have u70 := (R u102 (R u101 (R u98 Z1938 98) 101) 102)
  have u57 := Z2912
  have u121 := Z2913
  have good : Claims4 f s16165 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R Z6885 u70 70),(R u1 Z3 1),(R u1 Z3 1)⟩,(R (R u85 (R Z1092 u69 69) 85) u117 117),Z2455,Z3746⟩,⟨⟨(R (R Z270 u8 8) u38 38),(R (R Z7080 u55 55) u119 119),(R (R Z270 u8 8) u38 38),(R (R Z270 u8 8) u38 38)⟩,Z1346,Z2874,Z4939⟩,⟨⟨(R u10 Z672 10),(R (R (R Z7486 u55 55) u118 118) u119 119),(R u10 Z672 10),(R u10 Z672 10)⟩,(R u91 Z1591 91),Z3178,Z5849⟩,⟨⟨(R u65 Z866 65),(R Z7791 u118 118),(R u65 Z866 65),(R u65 Z866 65)⟩,Z2086,Z3378,(R Z6590 u118 118)⟩⟩,⟨⟨⟨(R u65 Z26 65),(R (R Z6943 u70 70) u118 118),(R u65 Z26 65),(R u65 Z26 65)⟩,(R u85 Z1126 85),(R u98 Z2583 98),Z3823⟩,⟨⟨Z396,(R (R Z7143 u55 55) u119 119),Z396,Z396⟩,(R u91 Z1387 91),(R u121 Z2939 121),Z5294⟩,⟨⟨(R u10 Z690 10),(R (R Z7543 u104 104) u118 118),(R u10 Z690 10),(R u10 Z690 10)⟩,Z1642,(R Z3262 u119 119),(R (R Z6024 u55 55) u119 119)⟩,⟨⟨Z934,(R (R (R Z7842 u55 55) u110 110) u119 119),Z934,Z934⟩,(R u44 Z2224 44),Z3470,(R (R Z6693 u55 55) u119 119)⟩⟩,⟨⟨⟨(R u1 Z91 1),(R (R (R Z6980 u55 55) u70 70) u119 119),(R u1 Z91 1),(R u1 Z91 1)⟩,Z1208,Z2658,Z3881⟩,⟨⟨(R u27 Z522 27),(R (R Z7341 u55 55) u119 119),(R u27 Z522 27),(R u27 Z522 27)⟩,(R u91 Z1430 91),(R u121 Z2982 121),(R Z5469 u36 36)⟩,⟨⟨Z759,(R Z7657 u118 118),Z759,Z759⟩,Z1765,Z3280,Z6114⟩,⟨Z1004,(R Z2351 u38 38),Z3572,(R Z6730 u70 70)⟩⟩,⟨⟨⟨(R (R Z163 u8 8) u36 36),(R (R Z7015 u70 70) u104 104),(R (R Z163 u8 8) u36 36),(R (R Z163 u8 8) u36 36)⟩,Z1252,(R u37 Z2708 37),(R Z4809 u8 8)⟩,⟨⟨(R u44 Z585 44),(R (R Z7432 u55 55) u119 119),(R u44 Z585 44),(R u44 Z585 44)⟩,Z1524,(R Z3099 u108 108),Z5749⟩,⟨⟨Z810,Z7700,Z810,Z810⟩,(R u37 Z1881 37),Z3314,Z6354⟩,⟨Z1030,Z2435,Z3645,(R Z6853 u118 118)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),(R (R (R Z6899 u55 55) u70 70) u119 119),(R u1 Z7 1),(R u1 Z7 1)⟩,Z1106,(R (R Z2485 u104 104) u110 110),Z3757⟩,⟨⟨(R Z322 u8 8),Z7090,(R Z322 u8 8),(R Z322 u8 8)⟩,(R Z1356 u74 74),Z2903,(R Z5013 u36 36)⟩,⟨⟨(R u10 Z676 10),(R Z7504 u104 104),(R u10 Z676 10),(R u10 Z676 10)⟩,(R u91 Z1598 91),Z3197,Z5870⟩,⟨⟨Z904,(R (R Z7804 u104 104) u110 110),Z904,Z904⟩,Z2117,Z3386,(R (R Z6606 u104 104) u110 110)⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R Z6951 u70 70) u104 104),(R u1 Z36 1),(R u1 Z36 1)⟩,(R (R Z1170 u21 21) u55 55),Z2597,Z3854⟩,⟨⟨(R (R Z405 u70 70) u104 104),(R (R (R Z7161 u55 55) u110 110) u119 119),(R (R Z405 u70 70) u104 104),(R (R Z405 u70 70) u104 104)⟩,(R u27 Z1395 27),(R u121 Z2944 121),Z5350⟩,⟨⟨(R (R (R Z723 u70 70) u74 74) u110 110),(R (R (R Z7555 u55 55) u110 110) u119 119),(R (R (R Z723 u70 70) u74 74) u110 110),(R (R (R Z723 u70 70) u74 74) u110 110)⟩,Z1647,Z3266,(R Z6053 u70 70)⟩,⟨⟨(R u27 Z954 27),(R (R Z7848 u55 55) u119 119),(R u27 Z954 27),(R u27 Z954 27)⟩,(R u44 Z2233 44),Z3491,(R Z6715 u70 70)⟩⟩,⟨⟨⟨(R u1 Z101 1),(R (R Z7001 u70 70) u104 104),(R u1 Z101 1),(R u1 Z101 1)⟩,Z1219,(R Z2673 u36 36),Z4359⟩,⟨⟨(R u91 Z546 91),(R (R Z7368 u55 55) u119 119),(R u91 Z546 91),(R u91 Z546 91)⟩,(R u85 Z1475 85),(R u57 (R u27 Z3015 27) 57),Z5504⟩,⟨⟨Z773,(R Z7663 u104 104),Z773,Z773⟩,Z1811,Z3284,(R (R Z6162 u55 55) u119 119)⟩,⟨Z1012,Z2392,Z3591,(R Z6776 u118 118)⟩⟩,⟨⟨⟨Z185,(R Z7027 u70 70),Z185,Z185⟩,(R u57 (R u27 Z1269 27) 57),Z2762,(R (R Z4849 u8 8) u36 36)⟩,⟨⟨(R (R Z613 u74 74) u108 108),(R Z7458 u118 118),(R (R Z613 u74 74) u108 108),(R (R Z613 u74 74) u108 108)⟩,Z1548,(R Z3103 u108 108),(R Z5757 u36 36)⟩,⟨⟨Z817,(R Z7719 u110 110),Z817,Z817⟩,(R u37 Z1960 37),Z3321,(R (R Z6393 u55 55) u119 119)⟩,⟨Z1034,(R u44 Z2440 44),Z3689,(R (R Z6860 u104 104) u118 118)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R (R Z6926 u70 70) u110 110),(R u1 Z15 1),(R u1 Z15 1)⟩,Z1110,Z2511,Z3792⟩,⟨⟨(R Z347 u69 69),(R Z7115 u118 118),(R Z347 u69 69),(R Z347 u69 69)⟩,(R u27 Z1377 27),(R u57 Z2929 57),Z5038⟩,⟨⟨(R u10 Z682 10),(R Z7519 u118 118),(R u10 Z682 10),(R u10 Z682 10)⟩,Z1621,(R (R Z3210 u110 110) u118 118),Z5966⟩,⟨⟨Z909,(R (R (R Z7813 u55 55) u104 104) u119 119),Z909,Z909⟩,Z2170,Z3417,(R (R (R Z6621 u55 55) u104 104) u119 119)⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R (R Z6957 u55 55) u70 70) u119 119),(R u1 Z41 1),(R u1 Z41 1)⟩,(R u85 Z1177 85),Z2630,Z3861⟩,⟨⟨(R u65 Z443 65),(R Z7167 u118 118),(R u65 Z443 65),(R u65 Z443 65)⟩,(R u27 Z1403 27),(R u121 Z2973 121),(R Z5378 u36 36)⟩,⟨⟨Z729,(R (R (R Z7564 u55 55) u118 118) u119 119),Z729,Z729⟩,Z1651,Z3271,(R (R Z6078 u70 70) u110 110)⟩,⟨(R u91 Z977 91),(R u44 (R Z2249 u36 36) 44),Z3515,(R Z6720 u70 70)⟩⟩,⟨⟨⟨(R u65 Z118 65),(R (R Z7006 u70 70) u118 118),(R u65 Z118 65),(R u65 Z118 65)⟩,(R Z1227 u8 8),Z2677,(R Z4744 u8 8)⟩,⟨⟨(R u91 Z555 91),(R (R (R Z7375 u55 55) u104 104) u119 119),(R u91 Z555 91),(R u91 Z555 91)⟩,(R u85 Z1493 85),(R u121 (R u91 Z3041 91) 121),(R Z5710 u36 36)⟩,⟨⟨Z784,(R Z7674 u110 110),Z784,Z784⟩,(R (R Z1817 u97 97) u103 103),Z3299,Z6258⟩,⟨Z1018,Z2406,Z3614,(R Z6798 u104 104)⟩⟩,⟨⟨⟨Z190,(R (R (R Z7032 u55 55) u70 70) u119 119),Z190,Z190⟩,(R u121 (R u91 Z1295 91) 121),(R Z2777 u38 38),(R (R Z4865 u8 8) u36 36)⟩,⟨⟨Z643,(R (R Z7476 u110 110) u118 118),Z643,Z643⟩,(R u27 Z1558 27),(R u121 Z3138 121),(R Z5770 u36 36)⟩,⟨⟨Z822,(R (R (R Z7730 u55 55) u118 118) u119 119),Z822,Z822⟩,(R u37 Z1973 37),Z3351,(R Z6484 u118 118)⟩,⟨Z1038,(R u44 Z2447 44),Z3694,(R (R (R Z6872 u55 55) u110 110) u119 119)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z6935 u70 70),(R u65 Z19 65),(R u65 Z19 65)⟩,Z1114,Z2554,Z3810⟩,⟨⟨(R (R Z352 u69 69) u103 103),(R (R Z7126 u55 55) u119 119),(R (R Z352 u69 69) u103 103),(R (R Z352 u69 69) u103 103)⟩,(R u91 Z1381 91),(R u121 Z2933 121),Z5187⟩,⟨⟨Z686,(R Z7536 u118 118),Z686,Z686⟩,Z1630,Z3240,(R Z6006 u110 110)⟩,⟨⟨Z930,(R (R (R Z7835 u55 55) u110 110) u119 119),Z930,Z930⟩,Z2214,Z3446,(R (R (R Z6666 u55 55) u110 110) u119 119)⟩⟩,⟨⟨⟨(R u98 (R u65 Z71 65) 98),(R (R Z6976 u70 70) u110 110),(R u98 (R u65 Z71 65) 98),(R u98 (R u65 Z71 65) 98)⟩,Z1201,Z2647,Z3873⟩,⟨⟨(R u10 Z482 10),(R (R Z7305 u55 55) u119 119),(R u10 Z482 10),(R u10 Z482 10)⟩,(R u91 Z1426 91),(R u121 Z2977 121),Z5415⟩,⟨⟨Z747,(R Z7652 u104 104),Z747,Z747⟩,(R u37 (R u1 Z1677 1) 37),Z3275,(R (R (R Z6094 u55 55) u70 70) u119 119)⟩,⟨Z992,(R u37 Z2291 37),Z3546,(R Z6726 u70 70)⟩⟩,⟨⟨⟨Z139,(R (R Z7011 u70 70) u104 104),Z139,Z139⟩,Z1248,Z2688,(R Z4764 u8 8)⟩,⟨⟨(R u44 Z574 44),(R (R Z7409 u55 55) u119 119),(R u44 Z574 44),(R u44 Z574 44)⟩,Z1506,(R u44 Z3072 44),Z5736⟩,⟨⟨(R Z802 u8 8),(R Z7682 u118 118),(R Z802 u8 8),(R Z802 u8 8)⟩,(R u98 Z1860 98),Z3308,(R (R Z6288 u55 55) u119 119)⟩,⟨Z1025,(R (R Z2430 u103 103) u109 109),Z3619,(R (R Z6827 u55 55) u119 119)⟩⟩,⟨⟨⟨(R u37 (R u1 Z201 1) 37),Z7054,(R u37 (R u1 Z201 1) 37),(R u37 (R u1 Z201 1) 37)⟩,(R u10 Z1324 10),Z2870,(R Z4898 u8 8)⟩,⟨⟨(R (R Z668 u69 69) u109 109),(R (R Z7481 u55 55) u119 119),(R (R Z668 u69 69) u109 109),(R (R Z668 u69 69) u109 109)⟩,(R u27 Z1570 27),Z3166,Z5819⟩,⟨⟨Z828,(R (R Z7784 u110 110) u118 118),Z828,Z828⟩,(R (R (R Z2034 u8 8) u36 36) u38 38),Z3372,(R (R Z6525 u55 55) u119 119)⟩,⟨(R u85 Z1069 85),Z2451,Z3727,(R Z6878 u118 118)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R (R Z6895 u70 70) u110 110),(R u1 Z4 1),(R u1 Z4 1)⟩,(R (R u85 (R Z1093 u69 69) 85) u117 117),Z2471,Z3749⟩,⟨⟨(R (R Z271 u8 8) u38 38),Z7083,(R (R Z271 u8 8) u38 38),(R (R Z271 u8 8) u38 38)⟩,Z1348,Z2875,Z4946⟩,⟨⟨Z673,(R (R Z7488 u55 55) u119 119),Z673,Z673⟩,(R u91 Z1592 91),Z3180,Z5850⟩,⟨⟨Z883,(R (R Z7792 u55 55) u119 119),Z883,Z883⟩,(R u121 Z2093 121),Z3380,(R (R Z6593 u55 55) u119 119)⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R (R Z6944 u55 55) u70 70) u119 119),(R u65 Z31 65),(R u65 Z31 65)⟩,Z1132,(R u98 Z2587 98),Z3830⟩,⟨⟨(R (R Z401 u70 70) u104 104),(R (R (R Z7150 u55 55) u104 104) u119 119),(R (R Z401 u70 70) u104 104),(R (R Z401 u70 70) u104 104)⟩,(R u91 Z1390 91),(R u121 Z2940 121),Z5314⟩,⟨⟨Z691,(R (R (R Z7544 u55 55) u104 104) u119 119),Z691,Z691⟩,Z1644,(R Z3263 u119 119),(R Z6032 u70 70)⟩,⟨⟨Z935,(R Z7843 u118 118),Z935,Z935⟩,(R u44 Z2227 44),Z3472,(R (R Z6694 u55 55) u119 119)⟩⟩,⟨⟨⟨(R u1 Z92 1),(R Z6983 u70 70),(R u1 Z92 1),(R u1 Z92 1)⟩,Z1210,Z2662,Z3883⟩,⟨⟨(R u27 Z531 27),Z7344,(R u27 Z531 27),(R u27 Z531 27)⟩,Z1446,(R u57 (R u27 Z3003 27) 57),(R Z5471 u36 36)⟩,⟨⟨Z760,(R (R Z7658 u55 55) u119 119),Z760,Z760⟩,(R Z1786 u36 36),Z3281,(R Z6138 u104 104)⟩,⟨Z1005,(R Z2353 u38 38),Z3575,Z6743⟩⟩,⟨⟨⟨(R (R Z164 u8 8) u36 36),(R (R Z7023 u70 70) u110 110),(R (R Z164 u8 8) u36 36),(R (R Z164 u8 8) u36 36)⟩,Z1253,Z2755,(R Z4834 u8 8)⟩,⟨⟨Z596,Z7435,Z596,Z596⟩,Z1525,Z3100,Z5750⟩,⟨⟨Z812,(R Z7702 u118 118),Z812,Z812⟩,(R u37 Z1885 37),Z3315,Z6366⟩,⟨Z1031,(R u44 Z2436 44),Z3661,(R (R Z6854 u55 55) u119 119)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R Z6917 u70 70),(R u1 Z9 1),(R u1 Z9 1)⟩,Z1107,(R (R (R Z2487 u104 104) u108 108) u110 110),Z3763⟩,⟨⟨(R Z323 u8 8),(R (R Z7093 u55 55) u119 119),(R Z323 u8 8),(R Z323 u8 8)⟩,(R Z1358 u74 74),(R (R (R Z2906 u104 104) u118 118) u119 119),(R Z5014 u36 36)⟩,⟨⟨(R u10 Z677 10),(R Z7506 u110 110),(R u10 Z677 10),(R u10 Z677 10)⟩,Z1606,(R (R Z3205 u110 110) u118 118),Z5871⟩,⟨⟨Z905,(R (R (R Z7805 u104 104) u110 110) u118 118),Z905,Z905⟩,(R u44 (R u10 Z2121 10) 44),Z3390,(R (R Z6607 u104 104) u110 110)⟩⟩,⟨⟨⟨(R u10 (R u1 Z37 1) 10),(R (R Z6953 u70 70) u110 110),(R u10 (R u1 Z37 1) 10),(R u10 (R u1 Z37 1) 10)⟩,(R (R Z1174 u21 21) u55 55),Z2604,Z3858⟩,⟨⟨Z406,Z7163,Z406,Z406⟩,(R u27 Z1398 27),(R u121 Z2945 121),Z5361⟩,⟨⟨Z724,(R Z7558 u118 118),Z724,Z724⟩,Z1648,Z3268,(R Z6054 u70 70)⟩,⟨⟨(R u91 Z967 91),(R (R (R Z7849 u55 55) u118 118) u119 119),(R u91 Z967 91),(R u91 Z967 91)⟩,(R u44 Z2242 44),Z3495,(R Z6716 u70 70)⟩⟩,⟨⟨⟨(R u65 Z115 65),(R (R Z7003 u70 70) u110 110),(R u65 Z115 65),(R u65 Z115 65)⟩,(R Z1224 u8 8),Z2674,Z4657⟩,⟨⟨(R u91 Z548 91),(R (R Z7371 u104 104) u110 110),(R u91 Z548 91),(R u91 Z548 91)⟩,(R u85 Z1481 85),(R u121 (R u91 Z3029 91) 121),(R Z5613 u36 36)⟩,⟨⟨Z777,(R (R Z7664 u104 104) u118 118),Z777,Z777⟩,(R (R Z1813 u97 97) u103 103),Z3291,(R (R Z6164 u55 55) u119 119)⟩,⟨Z1014,Z2401,Z3596,(R (R Z6777 u55 55) u119 119)⟩⟩,⟨⟨⟨Z186,(R (R Z7028 u70 70) u118 118),Z186,Z186⟩,(R u57 (R u27 Z1270 27) 57),Z2764,(R (R Z4860 u8 8) u36 36)⟩,⟨⟨(R (R Z614 u74 74) u108 108),(R (R Z7459 u55 55) u119 119),(R (R Z614 u74 74) u108 108),(R (R Z614 u74 74) u108 108)⟩,Z1550,(R u57 Z3112 57),(R Z5761 u36 36)⟩,⟨⟨Z818,(R (R (R Z7721 u55 55) u110 110) u119 119),Z818,Z818⟩,(R u37 Z1962 37),Z3326,(R (R Z6394 u55 55) u119 119)⟩,⟨Z1035,Z2443,Z3690,(R (R (R Z6861 u55 55) u104 104) u119 119)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R (R (R Z6930 u55 55) u70 70) u119 119),(R u1 Z16 1),(R u1 Z16 1)⟩,Z1111,(R u121 Z2516 121),Z3794⟩,⟨⟨(R (R Z348 u69 69) u103 103),(R (R Z7116 u55 55) u119 119),(R (R Z348 u69 69) u103 103),(R (R Z348 u69 69) u103 103)⟩,(R u91 Z1378 91),(R u121 Z2930 121),Z5086⟩,⟨⟨(R u10 Z683 10),(R (R Z7520 u55 55) u119 119),(R u10 Z683 10),(R u10 Z683 10)⟩,Z1626,Z3211,Z5974⟩,⟨⟨Z913,(R (R (R (R Z7815 u55 55) u104 104) u118 118) u119 119),Z913,Z913⟩,(R u44 Z2172 44),Z3420,(R (R (R Z6622 u55 55) u104 104) u119 119)⟩⟩,⟨⟨⟨(R u10 (R u1 Z43 1) 10),(R Z6958 u70 70),(R u10 (R u1 Z43 1) 10),(R u10 (R u1 Z43 1) 10)⟩,(R u85 Z1186 85),Z2636,Z3864⟩,⟨⟨(R Z455 u74 74),(R (R Z7168 u55 55) u119 119),(R Z455 u74 74),(R Z455 u74 74)⟩,(R u91 Z1421 91),(R u121 Z2974 121),Z5399⟩,⟨⟨Z732,(R (R Z7566 u55 55) u119 119),Z732,Z732⟩,Z1652,Z3272,(R Z6086 u70 70)⟩,⟨(R u91 Z980 91),(R u37 Z2278 37),Z3539,(R Z6722 u70 70)⟩⟩,⟨⟨⟨(R u65 Z127 65),(R (R (R Z7007 u55 55) u70 70) u119 119),(R u65 Z127 65),(R u65 Z127 65)⟩,Z1234,Z2680,(R Z4747 u8 8)⟩,⟨⟨(R u91 Z557 91),(R (R (R Z7386 u55 55) u110 110) u119 119),(R u91 Z557 91),(R u91 Z557 91)⟩,Z1500,Z3052,(R Z5714 u36 36)⟩,⟨⟨Z790,(R (R Z7675 u110 110) u118 118),Z790,Z790⟩,(R u98 Z1847 98),Z3301,(R Z6262 u104 104)⟩,⟨Z1019,Z2414,Z3615,(R Z6800 u110 110)⟩⟩,⟨⟨⟨Z191,(R Z7033 u70 70),Z191,Z191⟩,(R u121 (R u91 Z1296 91) 121),(R Z2778 u38 38),(R (R Z4866 u8 8) u36 36)⟩,⟨⟨Z656,(R (R (R Z7477 u55 55) u110 110) u119 119),Z656,Z656⟩,(R u27 Z1559 27),(R u121 Z3144 121),(R Z5771 u36 36)⟩,⟨⟨Z823,(R (R Z7732 u55 55) u119 119),Z823,Z823⟩,Z2019,Z3352,(R (R Z6485 u55 55) u119 119)⟩,⟨Z1039,(R u44 Z2448 44),Z3696,Z6874⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z6940 u70 70) u110 110),(R u65 Z21 65),(R u65 Z21 65)⟩,Z1115,(R u98 Z2570 98),Z3811⟩,⟨⟨Z384,(R Z7139 u110 110),Z384,Z384⟩,(R u91 Z1383 91),(R u121 Z2934 121),Z5188⟩,⟨⟨Z687,(R (R Z7537 u55 55) u119 119),Z687,Z687⟩,Z1631,Z3247,(R Z6018 u118 118)⟩,⟨⟨Z931,(R (R Z7837 u110 110) u118 118),Z931,Z931⟩,(R Z2219 u108 108),Z3463,(R (R (R Z6667 u55 55) u110 110) u119 119)⟩⟩,⟨⟨⟨Z88,(R Z6977 u70 70),Z88,Z88⟩,Z1202,Z2648,Z3875⟩,⟨⟨(R u10 Z484 10),Z7315,(R u10 Z484 10),(R u10 Z484 10)⟩,(R u91 Z1427 91),(R u121 Z2978 121),Z5417⟩,⟨⟨Z752,(R Z7654 u110 110),Z752,Z752⟩,(R u37 (R u1 Z1678 1) 37),Z3277,(R (R (R Z6095 u55 55) u70 70) u119 119)⟩,⟨Z1001,(R u37 Z2294 37),Z3550,(R Z6727 u70 70)⟩⟩,⟨⟨⟨Z141,(R (R Z7012 u70 70) u104 104),Z141,Z141⟩,Z1249,Z2692,(R Z4766 u8 8)⟩,⟨⟨(R u44 (R u10 Z578 10) 44),(R Z7426 u104 104),(R u44 (R u10 Z578 10) 44),(R u44 (R u10 Z578 10) 44)⟩,Z1507,Z3074,Z5737⟩,⟨⟨(R Z803 u8 8),(R (R Z7683 u55 55) u119 119),(R Z803 u8 8),(R Z803 u8 8)⟩,(R (R Z1869 u104 104) u108 108),Z3310,Z6314⟩,⟨Z1027,(R (R Z2432 u103 103) u109 109),Z3620,(R Z6833 u110 110)⟩⟩,⟨⟨⟨(R u37 (R u1 Z207 1) 37),Z7059,(R u37 (R u1 Z207 1) 37),(R u37 (R u1 Z207 1) 37)⟩,(R u10 Z1327 10),Z2871,(R Z4899 u8 8)⟩,⟨⟨(R (R Z669 u69 69) u109 109),Z7482,(R (R Z669 u69 69) u109 109),(R (R Z669 u69 69) u109 109)⟩,(R u27 Z1571 27),Z3172,Z5839⟩,⟨⟨Z830,(R (R (R Z7785 u55 55) u110 110) u119 119),Z830,Z830⟩,(R (R Z2035 u8 8) u38 38),Z3373,(R (R Z6526 u55 55) u119 119)⟩,⟨(R u85 Z1073 85),(R u44 Z2452 44),Z3742,(R (R Z6879 u55 55) u119 119)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z6896 u70 70),(R u1 Z5 1),(R u1 Z5 1)⟩,(R (R u85 (R Z1094 u69 69) 85) u117 117),(R (R (R Z2482 u104 104) u108 108) u110 110),Z3750⟩,⟨⟨(R Z272 u38 38),Z7084,(R Z272 u38 38),(R Z272 u38 38)⟩,Z1351,Z2878,Z4948⟩,⟨⟨Z674,Z7501,Z674,Z674⟩,(R u91 Z1596 91),Z3181,Z5851⟩,⟨⟨Z898,(R (R (R Z7794 u55 55) u118 118) u119 119),Z898,Z898⟩,(R u121 Z2100 121),Z3382,(R (R Z6594 u55 55) u119 119)⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u69 69) u97 97),(R Z6947 u70 70),(R (R (R u65 Z34 65) u69 69) u97 97),(R (R (R u65 Z34 65) u69 69) u97 97)⟩,(R (R Z1147 u70 70) u118 118),(R Z2589 u118 118),Z3833⟩,⟨⟨(R (R Z402 u70 70) u104 104),(R Z7159 u110 110),(R (R Z402 u70 70) u104 104),(R (R Z402 u70 70) u104 104)⟩,(R u91 Z1393 91),(R u121 Z2942 121),Z5315⟩,⟨⟨Z700,(R Z7552 u110 110),Z700,Z700⟩,Z1645,Z3264,(R Z6038 u70 70)⟩,⟨⟨(R u27 Z941 27),(R (R Z7844 u55 55) u119 119),(R u27 Z941 27),(R u27 Z941 27)⟩,(R u44 Z2229 44),Z3475,(R (R (R Z6701 u55 55) u118 118) u119 119)⟩⟩,⟨⟨⟨(R u1 Z99 1),(R (R Z6986 u70 70) u110 110),(R u1 Z99 1),(R u1 Z99 1)⟩,Z1212,Z2665,Z3886⟩,⟨⟨(R u91 Z541 91),(R Z7362 u104 104),(R u91 Z541 91),(R u91 Z541 91)⟩,Z1447,(R u57 (R u27 Z3012 27) 57),Z5490⟩,⟨⟨Z765,(R (R Z7661 u104 104) u110 110),Z765,Z765⟩,(R Z1787 u36 36),Z3282,(R Z6158 u118 118)⟩,⟨Z1008,(R Z2354 u38 38),Z3579,(R (R Z6746 u55 55) u119 119)⟩⟩,⟨⟨⟨(R (R Z167 u8 8) u36 36),(R (R (R Z7024 u70 70) u110 110) u118 118),(R (R Z167 u8 8) u36 36),(R (R Z167 u8 8) u36 36)⟩,(R u57 (R u27 Z1258 27) 57),Z2757,(R (R Z4839 u8 8) u36 36)⟩,⟨⟨Z608,(R (R Z7442 u55 55) u119 119),Z608,Z608⟩,Z1533,(R Z3101 u108 108),Z5751⟩,⟨⟨Z814,(R (R Z7703 u55 55) u119 119),Z814,Z814⟩,(R (R u37 Z1888 37) u38 38),Z3316,(R Z6370 u104 104)⟩,⟨Z1032,Z2437,Z3663,(R (R Z6857 u104 104) u110 110)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),(R Z6923 u70 70),(R u1 Z10 1),(R u1 Z10 1)⟩,Z1108,(R u57 Z2490 57),Z3774⟩,⟨⟨(R Z324 u8 8),Z7109,(R Z324 u8 8),(R Z324 u8 8)⟩,(R u27 Z1363 27),(R (R (R Z2908 u104 104) u118 118) u119 119),(R Z5017 u36 36)⟩,⟨⟨(R u10 Z678 10),(R Z7509 u118 118),(R u10 Z678 10),(R u10 Z678 10)⟩,Z1618,(R (R Z3208 u110 110) u118 118),Z5872⟩,⟨⟨Z906,(R (R (R (R Z7806 u55 55) u104 104) u110 110) u119 119),Z906,Z906⟩,(R u44 (R u10 Z2130 10) 44),Z3413,(R Z6610 u104 104)⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z6954 u70 70),(R u1 Z38 1),(R u1 Z38 1)⟩,(R u85 Z1175 85),(R Z2616 u55 55),Z3859⟩,⟨⟨(R u10 (R u1 Z411 1) 10),(R Z7164 u118 118),(R u10 (R u1 Z411 1) 10),(R u10 (R u1 Z411 1) 10)⟩,(R u27 Z1399 27),(R u57 Z2950 57),Z5371⟩,⟨⟨Z726,(R (R Z7559 u55 55) u119 119),Z726,Z726⟩,Z1649,Z3269,(R Z6056 u70 70)⟩,⟨⟨(R u91 Z971 91),(R (R (R Z7852 u55 55) u118 118) u119 119),(R u91 Z971 91),(R u91 Z971 91)⟩,(R u44 (R Z2245 u36 36) 44),Z3508,(R Z6717 u70 70)⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z7004 u70 70),(R u65 Z116 65),(R u65 Z116 65)⟩,(R Z1225 u8 8),Z2675,Z4659⟩,⟨⟨(R u91 Z550 91),(R Z7372 u104 104),(R u91 Z550 91),(R u91 Z550 91)⟩,(R u85 Z1482 85),(R u121 (R u91 Z3038 91) 121),Z5689⟩,⟨⟨Z778,(R (R (R Z7665 u55 55) u104 104) u119 119),Z778,Z778⟩,(R (R Z1814 u97 97) u103 103),Z3295,Z6238⟩,⟨Z1015,Z2403,Z3603,Z6788⟩⟩,⟨⟨⟨Z188,(R (R (R Z7029 u55 55) u70 70) u119 119),Z188,Z188⟩,(R u121 (R u91 Z1284 91) 121),Z2768,(R (R Z4861 u8 8) u36 36)⟩,⟨⟨(R (R Z617 u74 74) u108 108),(R (R (R Z7466 u55 55) u104 104) u119 119),(R (R Z617 u74 74) u108 108),(R (R Z617 u74 74) u108 108)⟩,Z1552,(R u57 Z3118 57),(R Z5764 u36 36)⟩,⟨⟨Z820,(R (R Z7725 u55 55) u119 119),Z820,Z820⟩,(R u37 Z1969 37),Z3339,Z6478⟩,⟨Z1036,Z2444,Z3691,(R Z6870 u110 110)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R Z6932 u70 70),(R u1 Z17 1),(R u1 Z17 1)⟩,Z1112,(R u121 Z2529 121),Z3795⟩,⟨⟨(R (R Z349 u69 69) u103 103),Z7119,(R (R Z349 u69 69) u103 103),(R (R Z349 u69 69) u103 103)⟩,(R u91 Z1379 91),(R u121 Z2931 121),Z5099⟩,⟨⟨(R u10 Z684 10),(R Z7533 u110 110),(R u10 Z684 10),(R u10 Z684 10)⟩,Z1628,(R Z3233 u55 55),Z5994⟩,⟨⟨Z920,(R (R (R Z7817 u55 55) u104 104) u119 119),Z920,Z920⟩,(R u44 Z2175 44),Z3441,(R (R (R Z6624 u55 55) u104 104) u119 119)⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z6973 u70 70),(R u65 Z64 65),(R u65 Z64 65)⟩,(R u85 Z1188 85),(R Z2642 u119 119),Z3866⟩,⟨⟨(R u10 Z480 10),(R (R (R Z7170 u55 55) u118 118) u119 119),(R u10 Z480 10),(R u10 Z480 10)⟩,(R u91 Z1423 91),(R u121 Z2975 121),Z5401⟩,⟨⟨Z733,(R Z7640 u118 118),Z733,Z733⟩,Z1653,Z3273,(R (R Z6089 u70 70) u118 118)⟩,⟨(R u91 Z982 91),(R u37 Z2284 37),Z3540,(R (R Z6723 u70 70) u104 104)⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z7008 u70 70),(R u65 Z129 65),(R u65 Z129 65)⟩,Z1243,Z2682,(R Z4755 u8 8)⟩,⟨⟨(R u91 Z558 91),(R (R Z7390 u55 55) u119 119),(R u91 Z558 91),(R u91 Z558 91)⟩,Z1501,(R u44 Z3066 44),Z5734⟩,⟨⟨(R Z799 u8 8),(R (R (R Z7676 u55 55) u110 110) u119 119),(R Z799 u8 8),(R Z799 u8 8)⟩,(R u98 Z1848 98),Z3304,(R Z6282 u118 118)⟩,⟨Z1021,Z2415,Z3616,Z6801⟩⟩,⟨⟨⟨Z192,(R (R (R (R Z7034 u55 55) u70 70) u118 118) u119 119),Z192,Z192⟩,Z1318,(R Z2779 u38 38),(R (R Z4867 u8 8) u36 36)⟩,⟨⟨(R Z665 u69 69),Z7479,(R Z665 u69 69),(R Z665 u69 69)⟩,(R u27 Z1565 27),(R (R Z3155 u109 109) u117 117),(R Z5783 u36 36)⟩,⟨⟨Z826,(R (R (R Z7774 u55 55) u104 104) u119 119),Z826,Z826⟩,(R (R Z2032 u36 36) u38 38),Z3353,(R (R Z6486 u55 55) u119 119)⟩,⟨Z1040,Z2449,Z3701,(R Z6875 u118 118)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z6941 u70 70),(R u65 Z22 65),(R u65 Z22 65)⟩,(R u85 Z1122 85),(R u98 Z2577 98),Z3814⟩,⟨⟨Z385,Z7140,Z385,Z385⟩,(R u91 Z1384 91),(R u121 Z2937 121),Z5206⟩,⟨⟨(R u10 Z688 10),(R (R Z7540 u104 104) u110 110),(R u10 Z688 10),(R u10 Z688 10)⟩,Z1632,(R Z3258 u119 119),(R (R Z6021 u55 55) u119 119)⟩,⟨⟨Z932,(R (R (R Z7838 u55 55) u110 110) u119 119),Z932,Z932⟩,(R Z2220 u108 108),Z3465,(R (R Z6682 u55 55) u119 119)⟩⟩,⟨⟨⟨(R u1 Z89 1),(R Z6978 u70 70),(R u1 Z89 1),(R u1 Z89 1)⟩,Z1205,Z2654,Z3879⟩,⟨⟨(R u10 Z485 10),(R (R Z7318 u55 55) u119 119),(R u10 Z485 10),(R u10 Z485 10)⟩,(R u91 Z1428 91),(R u121 Z2979 121),(R Z5433 u36 36)⟩,⟨⟨Z754,Z7655,Z754,Z754⟩,(R u102 (R u98 Z1750 98) 102),Z3278,Z6106⟩,⟨Z1002,(R u37 Z2296 37),Z3564,(R (R Z6728 u70 70) u118 118)⟩⟩,⟨⟨⟨Z149,(R (R (R Z7013 u70 70) u104 104) u118 118),Z149,Z149⟩,Z1250,Z2696,(R (R Z4789 u8 8) u36 36)⟩,⟨⟨(R u44 (R u10 Z580 10) 44),(R Z7428 u110 110),(R u44 (R u10 Z580 10) 44),(R u44 (R u10 Z580 10) 44)⟩,Z1512,Z3089,Z5747⟩,⟨⟨Z806,(R (R (R Z7685 u55 55) u118 118) u119 119),Z806,Z806⟩,(R u37 Z1879 37),Z3311,(R Z6338 u118 118)⟩,⟨Z1028,(R Z2433 u103 103),Z3642,(R Z6836 u118 118)⟩⟩,⟨⟨⟨(R u37 (R u1 Z212 1) 37),Z7073,(R u37 (R u1 Z212 1) 37),(R u37 (R u1 Z212 1) 37)⟩,Z1329,Z2872,(R Z4900 u8 8)⟩,⟨⟨(R (R Z670 u69 69) u109 109),(R Z7483 u118 118),(R (R Z670 u69 69) u109 109),(R (R Z670 u69 69) u109 109)⟩,(R u27 Z1572 27),Z3173,Z5847⟩,⟨⟨(R u1 Z840 1),(R Z7788 u118 118),(R u1 Z840 1),(R u1 Z840 1)⟩,(R (R Z2036 u8 8) u36 36),Z3375,Z6582⟩,⟨(R u85 (R Z1089 u69 69) 85),(R u44 Z2453 44),Z3743,(R (R (R Z6881 u55 55) u118 118) u119 119)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R (R Z6898 u70 70) u118 118),(R u1 Z6 1),(R u1 Z6 1)⟩,Z1095,(R (R (R Z2483 u104 104) u108 108) u110 110),Z3756⟩,⟨⟨Z300,(R Z7089 u110 110),Z300,Z300⟩,Z1355,Z2879,Z4949⟩,⟨⟨Z675,Z7503,Z675,Z675⟩,(R u91 Z1597 91),Z3188,Z5869⟩,⟨⟨Z901,(R (R Z7796 u55 55) u119 119),Z901,Z901⟩,(R u121 Z2106 121),Z3384,(R (R Z6605 u104 104) u110 110)⟩⟩,⟨⟨⟨Z35,(R Z6950 u70 70),Z35,Z35⟩,Z1148,Z2594,Z3841⟩,⟨⟨(R (R Z403 u70 70) u104 104),(R (R Z7160 u110 110) u118 118),(R (R Z403 u70 70) u104 104),(R (R Z403 u70 70) u104 104)⟩,Z1394,(R u121 Z2943 121),Z5316⟩,⟨⟨(R (R (R Z719 u70 70) u74 74) u110 110),(R (R Z7554 u110 110) u118 118),(R (R (R Z719 u70 70) u74 74) u110 110),(R (R (R Z719 u70 70) u74 74) u110 110)⟩,Z1646,Z3265,(R Z6046 u70 70)⟩,⟨⟨(R u27 Z945 27),(R (R (R Z7846 u55 55) u118 118) u119 119),(R u27 Z945 27),(R u27 Z945 27)⟩,(R u44 Z2230 44),Z3489,(R (R (R Z6702 u55 55) u118 118) u119 119)⟩⟩,⟨⟨⟨(R u1 Z100 1),(R (R (R Z6990 u55 55) u70 70) u119 119),(R u1 Z100 1),(R u1 Z100 1)⟩,Z1214,(R Z2670 u36 36),(R Z3991 u8 8)⟩,⟨⟨(R u91 Z544 91),(R Z7367 u118 118),(R u91 Z544 91),(R u91 Z544 91)⟩,(R Z1469 u21 21),(R u57 (R u27 Z3014 27) 57),Z5503⟩,⟨⟨Z770,(R Z7662 u104 104),Z770,Z770⟩,(R Z1788 u36 36),Z3283,(R (R Z6161 u55 55) u119 119)⟩,⟨Z1011,(R Z2355 u38 38),Z3589,(R Z6771 u104 104)⟩⟩,⟨⟨⟨Z184,(R (R (R (R Z7025 u55 55) u70 70) u110 110) u119 119),Z184,Z184⟩,(R u57 (R u27 Z1267 27) 57),Z2760,(R Z4845 u8 8)⟩,⟨⟨(R Z612 u74 74),Z7456,(R Z612 u74 74),(R Z612 u74 74)⟩,Z1539,(R Z3102 u108 108),Z5752⟩,⟨⟨Z816,(R (R (R Z7710 u55 55) u104 104) u119 119),Z816,Z816⟩,(R u37 Z1959 37),Z3317,(R Z6390 u118 118)⟩,⟨Z1033,Z2439,Z3670,(R Z6858 u104 104)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),(R (R Z6924 u70 70) u104 104),(R u1 Z11 1),(R u1 Z11 1)⟩,Z1109,(R u57 Z2499 57),Z3787⟩,⟨⟨Z334,(R Z7112 u110 110),Z334,Z334⟩,(R u27 Z1364 27),(R (R (R Z2909 u104 104) u118 118) u119 119),(R Z5018 u36 36)⟩,⟨⟨Z680,(R (R Z7510 u55 55) u119 119),Z680,Z680⟩,Z1620,(R (R Z3209 u110 110) u118 118),(R Z5954 u70 70)⟩,⟨⟨Z908,(R (R (R Z7810 u55 55) u104 104) u119 119),Z908,Z908⟩,(R (R (R Z2166 u74 74) u108 108) u110 110),Z3415,(R Z6614 u104 104)⟩⟩,⟨⟨⟨(R u10 (R u1 Z40 1) 10),(R (R Z6956 u70 70) u118 118),(R u10 (R u1 Z40 1) 10),(R u10 (R u1 Z40 1) 10)⟩,(R u85 Z1176 85),Z2623,Z3860⟩,⟨⟨(R u10 (R u1 Z415 1) 10),(R (R Z7165 u55 55) u119 119),(R u10 (R u1 Z415 1) 10),(R u10 (R u1 Z415 1) 10)⟩,(R u27 Z1402 27),(R u57 Z2953 57),(R Z5375 u36 36)⟩,⟨⟨Z728,(R (R Z7562 u55 55) u119 119),Z728,Z728⟩,Z1650,Z3270,(R (R Z6070 u70 70) u104 104)⟩,⟨(R u91 Z973 91),(R u44 Z2246 44),Z3510,(R Z6719 u70 70)⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z7005 u70 70),(R u65 Z117 65),(R u65 Z117 65)⟩,(R Z1226 u8 8),Z2676,(R Z4735 u8 8)⟩,⟨⟨(R u91 Z554 91),(R (R Z7374 u104 104) u118 118),(R u91 Z554 91),(R u91 Z554 91)⟩,(R u85 Z1487 85),(R u121 (R u91 Z3040 91) 121),(R Z5709 u36 36)⟩,⟨⟨Z781,(R Z7673 u110 110),Z781,Z781⟩,(R Z1815 u97 97),Z3298,Z6250⟩,⟨Z1016,Z2404,Z3613,(R (R Z6791 u55 55) u119 119)⟩⟩,⟨⟨⟨Z189,(R (R Z7031 u70 70) u118 118),Z189,Z189⟩,(R u121 (R u91 Z1293 91) 121),(R Z2776 u38 38),(R (R Z4864 u8 8) u36 36)⟩,⟨⟨Z640,(R Z7474 u110 110),Z640,Z640⟩,(R u27 Z1554 27),(R u121 Z3132 121),(R Z5765 u36 36)⟩,⟨⟨Z821,(R (R Z7728 u55 55) u119 119),Z821,Z821⟩,(R u37 Z1971 37),Z3341,(R Z6482 u118 118)⟩,⟨Z1037,(R u44 Z2446 44),Z3692,(R (R Z6871 u110 110) u118 118)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z6934 u70 70),(R u1 Z18 1),(R u1 Z18 1)⟩,Z1113,Z2541,Z3799⟩,⟨⟨(R (R Z350 u69 69) u103 103),(R Z7122 u110 110),(R (R Z350 u69 69) u103 103),(R (R Z350 u69 69) u103 103)⟩,(R u91 Z1380 91),(R u121 Z2932 121),Z5135⟩,⟨⟨Z685,Z7534,Z685,Z685⟩,Z1629,Z3234,(R Z5998 u104 104)⟩,⟨⟨Z925,(R (R Z7834 u110 110) u118 118),Z925,Z925⟩,Z2207,Z3443,(R (R (R Z6665 u55 55) u110 110) u119 119)⟩⟩,⟨⟨⟨(R u98 (R u65 Z65 65) 98),(R (R Z6974 u70 70) u104 104),(R u98 (R u65 Z65 65) 98),(R u98 (R u65 Z65 65) 98)⟩,(R Z1199 u119 119),(R Z2646 u119 119),Z3868⟩,⟨⟨(R u10 Z481 10),(R Z7301 u110 110),(R u10 Z481 10),(R u10 Z481 10)⟩,(R u91 Z1424 91),(R u121 Z2976 121),Z5412⟩,⟨⟨Z739,(R (R Z7641 u55 55) u119 119),Z739,Z739⟩,(R u37 (R u1 Z1672 1) 37),Z3274,(R (R (R Z6093 u55 55) u70 70) u119 119)⟩,⟨Z989,(R u37 Z2285 37),Z3542,(R (R Z6725 u70 70) u110 110)⟩⟩,⟨⟨⟨(R u65 Z130 65),(R (R (R Z7010 u70 70) u104 104) u110 110),(R u65 Z130 65),(R u65 Z130 65)⟩,Z1247,Z2686,(R (R Z4758 u8 8) u36 36)⟩,⟨⟨Z565,(R (R (R Z7395 u55 55) u118 118) u119 119),Z565,Z565⟩,Z1504,(R u44 Z3069 44),Z5735⟩,⟨⟨(R Z801 u8 8),(R (R Z7680 u55 55) u119 119),(R Z801 u8 8),(R Z801 u8 8)⟩,Z1854,Z3305,(R (R Z6286 u55 55) u119 119)⟩,⟨Z1022,(R (R Z2429 u103 103) u109 109),Z3617,(R (R Z6804 u55 55) u119 119)⟩⟩,⟨⟨⟨Z193,(R (R (R Z7036 u55 55) u70 70) u119 119),Z193,Z193⟩,(R u10 Z1321 10),Z2859,(R Z4885 u8 8)⟩,⟨⟨(R (R Z666 u69 69) u109 109),(R Z7480 u118 118),(R (R Z666 u69 69) u109 109),(R (R Z666 u69 69) u109 109)⟩,(R u27 Z1566 27),Z3158,(R Z5784 u36 36)⟩,⟨⟨Z827,(R Z7782 u110 110),Z827,Z827⟩,(R (R (R Z2033 u8 8) u36 36) u38 38),Z3359,(R Z6510 u110 110)⟩,⟨Z1041,Z2450,Z3726,(R (R Z6876 u55 55) u119 119)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z6942 u70 70),(R u65 Z25 65),(R u65 Z25 65)⟩,(R u85 Z1123 85),(R u98 Z2581 98),Z3816⟩,⟨⟨Z387,(R Z7142 u118 118),Z387,Z387⟩,(R u91 Z1385 91),(R u121 Z2938 121),(R Z5273 u36 36)⟩,⟨⟨(R u10 Z689 10),(R Z7541 u104 104),(R u10 Z689 10),(R u10 Z689 10)⟩,Z1641,(R Z3259 u119 119),(R (R Z6022 u55 55) u119 119)⟩,⟨⟨Z933,(R (R (R (R Z7840 u55 55) u110 110) u118 118) u119 119),Z933,Z933⟩,(R Z2221 u108 108),Z3469,(R Z6690 u118 118)⟩⟩,⟨⟨⟨(R u1 Z90 1),(R (R Z6979 u70 70) u118 118),(R u1 Z90 1),(R u1 Z90 1)⟩,Z1206,Z2656,Z3880⟩,⟨⟨(R u27 Z518 27),(R Z7335 u104 104),(R u27 Z518 27),(R u27 Z518 27)⟩,(R u91 Z1429 91),(R u121 Z2981 121),(R Z5444 u36 36)⟩,⟨⟨Z758,Z7656,Z758,Z758⟩,(R u98 (R Z1762 u97 97) 98),Z3279,Z6110⟩,⟨Z1003,(R Z2350 u38 38),Z3570,(R (R (R Z6729 u55 55) u70 70) u119 119)⟩⟩,⟨⟨⟨(R Z162 u8 8),(R (R (R (R Z7014 u55 55) u70 70) u104 104) u119 119),(R Z162 u8 8),(R Z162 u8 8)⟩,Z1251,Z2699,(R Z4795 u8 8)⟩,⟨⟨(R u44 Z583 44),Z7429,(R u44 Z583 44),(R u44 Z583 44)⟩,Z1513,Z3096,Z5748⟩,⟨⟨Z808,(R (R Z7687 u55 55) u119 119),Z808,Z808⟩,(R u37 Z1880 37),Z3312,(R (R Z6342 u55 55) u119 119)⟩,⟨Z1029,(R (R Z2434 u103 103) u109 109),Z3644,(R (R Z6837 u55 55) u119 119)⟩⟩,⟨⟨⟨(R (R Z269 u8 8) u38 38),Z7077,(R (R Z269 u8 8) u38 38),(R (R Z269 u8 8) u38 38)⟩,Z1344,Z2873,Z4937⟩,⟨⟨Z671,(R (R Z7484 u55 55) u119 119),Z671,Z671⟩,(R u91 Z1586 91),Z3175,Z5848⟩,⟨⟨(R u85 (R u65 Z862 65) 85),(R (R Z7789 u55 55) u119 119),(R u85 (R u65 Z862 65) 85),(R u85 (R u65 Z862 65) 85)⟩,(R (R (R Z2037 u8 8) u36 36) u38 38),Z3376,Z6584⟩,⟨(R (R u85 (R Z1091 u69 69) 85) u117 117),(R u44 Z2454 44),Z3745,(R (R Z6883 u55 55) u119 119)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p16165 ok16165)
