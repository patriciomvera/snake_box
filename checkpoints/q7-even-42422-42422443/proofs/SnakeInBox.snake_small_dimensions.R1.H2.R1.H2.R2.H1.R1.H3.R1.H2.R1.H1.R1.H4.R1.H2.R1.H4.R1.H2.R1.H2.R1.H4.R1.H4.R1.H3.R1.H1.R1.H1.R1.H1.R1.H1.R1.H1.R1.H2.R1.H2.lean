import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1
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
private def s24568 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3457381) (lf 57349) (lf 57349)) (node (lf 99517413499043) (lf 9298276000423524368428) (lf 99517413499043) (lf 99517413499043)) (node (lf 1695883) (lf 9445471644047699640352) (lf 1695883) (lf 1695883)) (lf 1639378441399468076)) (node (node (lf 1188972293469052934) (lf 16913031292) (lf 1188972293469052934) (lf 1188972293469052934)) (node (lf 1433647) (lf 129751499767816) (lf 1433647) (lf 1433647)) (node (lf 122060220809366) (lf 129753378816036) (lf 122060220809366) (lf 122060220809366)) (lf 16980549845)) (node (node (lf 1253401) (lf 1144030866671910996) (lf 1253401) (lf 1253401)) (node (lf 1126004373065261210) (lf 127552744914956) (lf 1126004373065261210) (lf 1126004373065261210)) (node (lf 140202699579551) (lf 140753058660456) (lf 140202699579551) (lf 140202699579551)) (lf 70927023611969)) (node (node (lf 34636831121423) (lf 15034024032) (lf 34636831121423) (lf 34636831121423)) (node (lf 106115557171361) (lf 9445732842930482954254) (lf 106115557171361) (lf 106115557171361)) (node (lf 9003074085041039229124) (lf 130856648556636) (lf 9003074085041039229124) (lf 9003074085041039229124)) (lf 3457321))) (node (node (node (lf 1335431) (lf 3285391) (lf 1335431) (lf 1335431)) (node (lf 6912598055) (lf 9371981940512506298464) (lf 6912598055) (lf 6912598055)) (node (lf 7449731087) (lf 108862389141536) (lf 7449731087) (lf 7449731087)) (lf 16040943791)) (node (node (lf 1155085) (lf 963877533915988008) (lf 1155085) (lf 1155085)) (node (lf 1581229) (lf 8117261023746805940236) (lf 1581229) (lf 1581229)) (node (lf 14832853147) (lf 108864268189756) (lf 14832853147) (lf 14832853147)) (lf 8389615675)) (node (node (lf 87421711769747) (lf 1144052856904466556) (lf 87421711769747) (lf 87421711769747)) (node (lf 68723839311925) (lf 84671925010446) (lf 68723839311925) (lf 68723839311925)) (node (lf 70925010313249) (lf 8560289152679581302844) (lf 70925010313249) (lf 70925010313249)) (lf 17249018049)) (node (node (lf 105014032031887) (lf 138555109113976) (lf 105014032031887) (lf 105014032031887)) (node (lf 1613893) (lf 9445471640749164757018) (lf 1613893) (lf 1613893)) (node (lf 128108608413863) (lf 8781713149551467921500) (lf 128108608413863) (lf 128108608413863)) (lf 3326269))) (node (node (node (lf 303109) (lf 3187075) (lf 303109) (lf 303109)) (node (lf 10920940888539839889416) (lf 87970057289736) (lf 10920940888539839889416) (lf 10920940888539839889416)) (node (lf 22549364817) (lf 103365099356196) (lf 22549364817) (lf 22549364817)) (lf 1958097)) (node (node (lf 81605370723245044522893318) (lf 1135014320159031342) (lf 81605370723245044522893318) (lf 81605370723245044522893318)) (node (lf 134153036538020) (lf 8707601870102859120652) (lf 134153036538020) (lf 134153036538020)) (node (lf 12839492374438441811996) (lf 114362497499206) (lf 12839492374438441811996) (lf 12839492374438441811996)) (lf 70926889361469)) (node (node (lf 6241361947) (lf 13423050780) (lf 6241361947) (lf 6241361947)) (node (lf 139100905971885) (lf 8707601871202370748430) (lf 139100905971885) (lf 139100905971885)) (node (lf 7181492323) (lf 8560289157077627813956) (lf 7181492323) (lf 7181492323)) (lf 3244301)) (node (node (lf 10625612834976808796184) (lf 900818891990007836) (lf 10625612834976808796184) (lf 10625612834976808796184)) (node (lf 12027736546106338197510) (lf 8117450182627737239578) (lf 12027736546106338197510) (lf 12027736546106338197510)) (lf 16712016103) (lf 3162443))) (node (node (node (lf 2617368583) (lf 13087752250) (lf 2617368583) (lf 2617368583)) (node (lf 1417261) (lf 129751499767816) (lf 1417261) (lf 1417261)) (node (lf 6241820741) (lf 8191237164420267802660) (lf 6241820741) (lf 6241820741)) (lf 2056403)) (node (node (lf 5704687645) (lf 954870336271843392) (lf 5704687645) (lf 5704687645)) (node (lf 8120639529) (lf 7305793435686459179020) (lf 8120639529) (lf 8120639529)) (node (lf 69825498701911) (lf 1818718) (lf 69825498701911) (lf 69825498701911)) (lf 9445872510601273245884)) (node (node (lf 103914386186381) (lf 138550008840236) (lf 103914386186381) (lf 103914386186381)) (node (lf 12953575583) (lf 8560172033800502018062) (lf 12953575583) (lf 12953575583)) (node (lf 64328477483077) (lf 8781641079862801956934) (lf 64328477483077) (lf 64328477483077)) (lf 3195163)) (node (node (lf 1008911880453062808) (lf 9298185926231953539112) (lf 1008911880453062808) (lf 1008911880453062808)) (node (lf 128106595131529) (lf 8560280126788628873242) (lf 128106595131529) (lf 128106595131529)) (lf 7315742819) (lf 3473751)))) (node (node (node (node (lf 155655) (lf 3457383) (lf 155655) (lf 155655)) (node (lf 99517413499013) (lf 9297996781644673400884) (lf 99517413499013) (lf 99517413499013)) (node (lf 1925259) (lf 1310752) (lf 1925259) (lf 1925259)) (lf 16980484325)) (node (node (lf 756688309476966532) (lf 1116999920173121560) (lf 756688309476966532) (lf 756688309476966532)) (node (lf 11745419407) (lf 8707863076682223829000) (lf 11745419407) (lf 11745419407)) (node (lf 1794139) (lf 8560280132286187012132) (lf 1794139) (lf 1794139)) (lf 16443416757)) (node (node (lf 101715631349897) (lf 1117015865977405536) (lf 101715631349897) (lf 101715631349897)) (node (lf 35738222026805) (lf 8191345237617185357836) (lf 35738222026805) (lf 35738222026805)) (node (lf 9371954918371161129118) (lf 107764756545596) (lf 9371954918371161129118) (lf 9371954918371161129118)) (lf 70926620958785)) (node (node (lf 52231030431759) (lf 17047289982) (lf 52231030431759) (lf 52231030431759)) (node (lf 12953526433) (lf 9445804900524521013262) (lf 12953526433) (lf 12953526433)) (node (lf 9003074083391570215076) (lf 130856782774366) (lf 9003074083391570215076) (lf 9003074083391570215076)) (lf 3457327))) (node (node (node (lf 1335443) (lf 3359091) (lf 1335443) (lf 1335443)) (node (lf 11745419399) (lf 76974940848136) (lf 11745419399) (lf 11745419399)) (node (lf 14966972615) (lf 122056528871456) (lf 14966972615) (lf 14966972615)) (lf 16040714415)) (node (node (lf 9887652997285959254020) (lf 1135014319756378152) (lf 9887652997285959254020) (lf 9887652997285959254020)) (node (lf 3825639461) (lf 9445426597056309575692) (lf 3825639461) (lf 3825639461)) (node (lf 14698569883) (lf 127555966140476) (lf 14698569883) (lf 14698569883)) (lf 16980599019)) (node (node (lf 6862900449933387776138) (lf 102264782405656) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 33538661785629) (lf 87970459942926) (lf 33538661785629) (lf 33538661785629)) (node (lf 123710025212065) (lf 8560181070686570725444) (lf 123710025212065) (lf 123710025212065)) (lf 3227907)) (node (node (lf 8191075032088930599054) (lf 900814493674995736) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 11953940565910645915652) (lf 114359544709146) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 1071984270166769830) (lf 9445804944504986124382) (lf 1071984270166769830) (lf 1071984270166769830)) (lf 3522881))) (node (node (node (lf 11074084997) (lf 3359103) (lf 11074084997) (lf 11074084997)) (node (lf 92919941079177) (lf 8117306057544056471560) (lf 92919941079177) (lf 92919941079177)) (node (lf 6107603027) (lf 1343524) (lf 6107603027) (lf 6107603027)) (lf 1941713)) (node (node (lf 927837190347636870) (lf 1008913530995081268) (lf 927837190347636870) (lf 927837190347636870)) (node (lf 1564857) (lf 107761535320076) (lf 1564857) (lf 1564857)) (node (lf 121510733455517) (lf 127556637229126) (lf 121510733455517) (lf 121510733455517)) (lf 139105067049149)) (node (node (lf 4093911069) (lf 13423067166) (lf 4093911069) (lf 4093911069)) (node (lf 9298023808194401697964) (lf 108861181181966) (lf 9298023808194401697964) (lf 9298023808194401697964)) (node (lf 15772459235) (lf 9445795923012080205892) (lf 15772459235) (lf 15772459235)) (lf 3162383)) (node (node (lf 88521357631641) (lf 8412553052910864777244) (lf 88521357631641) (lf 88521357631641)) (node (lf 7896134315035445444742) (lf 108861986488346) (lf 7896134315035445444742) (lf 7896134315035445444742)) (lf 16712016101) (lf 3342667))) (node (node (node (lf 10134560903) (lf 1638539) (lf 10134560903) (lf 10134560903)) (node (lf 59927477723149) (lf 8560136001704948105224) (lf 59927477723149) (lf 59927477723149)) (node (lf 121510330785989) (lf 8117459195324550135844) (lf 121510330785989) (lf 121510330785989)) (lf 8389599349)) (node (node (lf 10182981059645284696068) (lf 1035935129564659776) (lf 10182981059645284696068) (lf 10182981059645284696068)) (node (lf 16711622837) (lf 8560172032700990390284) (lf 16711622837) (lf 16711622837)) (node (lf 69825364451359) (lf 2097280) (lf 69825364451359) (lf 69825364451359)) (lf 141304358887647)) (node (node (lf 121506840682637) (lf 13423247412) (lf 121506840682637) (lf 121506840682637)) (node (lf 17114325179) (lf 114358739402766) (lf 17114325179) (lf 17114325179)) (node (lf 107598678058756990325784612) (lf 9445795924111591833670) (lf 107598678058756990325784612) (lf 107598678058756990325784612)) (lf 3490079)) (node (node (lf 11208532131) (lf 7084387488397454164012) (lf 11208532131) (lf 11208532131)) (node (lf 8560226109437932765320) (lf 8707863086577828479002) (lf 8560226109437932765320) (lf 8560226109437932765320)) (lf 16846266603) (lf 3195229)))) (node (node (node (node (lf 548883) (lf 3195245) (lf 548883) (lf 548883)) (node (lf 8412490009117514285188) (lf 1008916280579457088) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 6376005711) (lf 129753110380576) (lf 6376005711) (lf 6376005711)) (lf 1957999)) (node (node (lf 900812294652502150) (lf 878300893987373086) (lf 900812294652502150) (lf 900812294652502150)) (node (lf 131404458745999) (lf 78074720927756) (lf 131404458745999) (lf 131404458745999)) (node (lf 6241869851) (lf 8560289139485441769508) (lf 6241869851) (lf 6241869851)) (lf 1693419988130267192)) (node (node (lf 828750302635278472) (lf 1144037463741677664) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 33539064504365) (lf 8560289126291302236172) (lf 33539064504365) (lf 33539064504365)) (node (lf 53332690051153) (lf 108864268189756) (lf 53332690051153) (lf 53332690051153)) (lf 17249067261)) (node (node (lf 105014166282395) (lf 125359358771296) (lf 105014166282395) (lf 105014166282395)) (node (lf 1597507) (lf 90170288537626) (lf 1597507) (lf 1597507)) (node (lf 61029942616135) (lf 140753058660456) (lf 61029942616135) (lf 61029942616135)) (lf 3473717))) (node (node (node (lf 1089541) (lf 3539315) (lf 1089541) (lf 1089541)) (node (lf 1384489) (lf 78074452492296) (lf 1384489) (lf 1384489)) (node (lf 14966972559) (lf 140748226822176) (lf 14966972559) (lf 14966972559)) (lf 140203773452463)) (node (node (lf 94567463469188) (lf 1008913530458210348) (lf 94567463469188) (lf 94567463469188)) (node (lf 103916265447589) (lf 87970325725196) (lf 103916265447589) (lf 103916265447589)) (node (lf 68725987057755) (lf 114362363281476) (lf 68725987057755) (lf 68725987057755)) (lf 17114816731)) (node (node (lf 8043618172539877081226) (lf 125354526933016) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 106115557187765) (lf 8781370833098833657870) (lf 106115557187765) (lf 106115557187765)) (node (lf 141302345474209) (lf 129755526299716) (lf 141302345474209) (lf 141302345474209)) (lf 3383707)) (node (node (lf 8191210140077751713934) (lf 9371657643955939688476) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 1026937276696404162) (lf 129752707727386) (lf 1026937276696404162) (lf 1026937276696404162)) (lf 57731273498665) (lf 3227973))) (node (node (node (lf 13221798021) (lf 10470121500) (lf 13221798021) (lf 13221798021)) (node (lf 11342749833) (lf 103363220307976) (lf 11342749833) (lf 11342749833)) (node (lf 14295916691) (lf 129753378816036) (lf 14295916691) (lf 14295916691)) (lf 2105553)) (node (node (lf 221203) (lf 1135014320561684532) (lf 221203) (lf 221203)) (node (lf 1368215) (lf 127552744914956) (lf 1368215) (lf 1368215)) (node (lf 139103322218653) (lf 1704016) (lf 139103322218653) (lf 139103322218653)) (lf 141304224522429)) (node (node (lf 51131384602653) (lf 125355600674856) (lf 51131384602653) (lf 51131384602653)) (node (lf 4362592315) (lf 122055320911886) (lf 4362592315) (lf 4362592315)) (node (lf 8634112179769926238370) (lf 120959567364166) (lf 8634112179769926238370) (lf 8634112179769926238370)) (lf 3326223)) (node (node (lf 123705863954585) (lf 8265105201110486532124) (lf 123705863954585) (lf 123705863954585)) (node (lf 114912455614661) (lf 9445624763136495632410) (lf 114912455614661) (lf 114912455614661)) (lf 136904835899561) (lf 3260753))) (node (node (node (lf 11208351879) (lf 15033171979) (lf 11208351879) (lf 11208351879)) (node (lf 15906218149) (lf 8707745983091911983112) (lf 15906218149) (lf 15906218149)) (node (lf 134155184283858) (lf 9445624768634053771300) (lf 134155184283858) (lf 134155184283858)) (lf 8389566565)) (node (node (lf 5838725143) (lf 116561655914580) (lf 5838725143) (lf 5838725143)) (node (lf 16711622825) (lf 8117459182130410602508) (lf 16711622825) (lf 16711622825)) (node (lf 105785658228184424664121374) (lf 130856648556636) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (lf 1153061708313116862)) (node (node (lf 990879889489084556) (lf 138550948364346) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 1581121) (lf 129751902421006) (lf 1581121) (lf 1581121)) (node (lf 125909316706469) (lf 127557308317776) (lf 125909316706469) (lf 125909316706469)) (lf 3326241)) (node (node (lf 29140078370853) (lf 9150449846254446313516) (lf 29140078370853) (lf 29140078370853)) (node (lf 745551) (lf 9445795899922336022554) (lf 745551) (lf 745551)) (lf 1941613) (lf 3342685)))) (node (node (node (node (lf 1204357) (lf 3342701) (lf 1204357) (lf 1204357)) (node (lf 1368103) (lf 1117018065336205412) (lf 1368103) (lf 1368103)) (node (lf 7449731143) (lf 8117414157129253093408) (lf 7449731143) (lf 7449731143)) (lf 13503584176538450182222)) (node (node (lf 221195) (lf 878300894658461736) (lf 221195) (lf 221195)) (node (lf 1433773) (lf 6936669403027247153164) (lf 1433773) (lf 1433773)) (node (lf 104576584825608357357961242) (lf 8781695104366632828964) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (lf 136905574121656)) (node (node (lf 50029859676187) (lf 1117019164512288870) (lf 50029859676187) (lf 50029859676187)) (node (lf 68723570860077) (lf 8707908114877520871436) (lf 68723570860077) (lf 68723570860077)) (node (lf 53332689952801) (lf 127555966140476) (lf 53332689952801) (lf 53332689952801)) (lf 17249050873)) (node (node (lf 105014166282383) (lf 139653010145376) (lf 105014166282383) (lf 105014166282383)) (node (lf 1614019) (lf 90170288537626) (lf 1614019) (lf 1614019)) (node (lf 13208364209916567371814) (lf 8781650099156684619868) (lf 13208364209916567371814) (lf 13208364209916567371814)) (lf 3473719))) (node (node (node (lf 4630585349) (lf 3424633) (lf 4630585349) (lf 4630585349)) (node (lf 57728185999397) (lf 7231817306008113594376) (lf 57728185999397) (lf 57728185999397)) (node (lf 184724396580942) (lf 8781650066171335786528) (lf 184724396580942) (lf 184724396580942)) (lf 16040927441)) (node (node (lf 9961448981879698046982) (lf 1144021519279570988) (lf 9961448981879698046982) (lf 9961448981879698046982)) (node (lf 103366442524836) (lf 7305649320498383061004) (lf 103366442524836) (lf 103366442524836)) (node (lf 12839492374438441861204) (lf 127556503011396) (lf 12839492374438441861204) (lf 12839492374438441861204)) (lf 2072701)) (node (node (lf 33537319477275) (lf 94568469331996) (lf 33537319477275) (lf 33537319477275)) (node (lf 139100906021021) (lf 7674584203072756809742) (lf 139100906021021) (lf 139100906021021)) (node (lf 1153045214564843680) (lf 8560280149878373056580) (lf 1153045214564843680) (lf 1153045214564843680)) (lf 3260681)) (node (node (lf 53328528793625) (lf 7084324429206577840156) (lf 53328528793625) (lf 53328528793625)) (node (lf 1026937276495052932) (lf 103364428267546) (lf 1026937276495052932) (lf 1026937276495052932)) (lf 1621361843598295080) (lf 3162439))) (node (node (node (lf 1543577607) (lf 13087604776) (lf 1543577607) (lf 1543577607)) (node (lf 12416524425) (lf 1114120) (lf 12416524425) (lf 12416524425)) (node (lf 1744981) (lf 103365099356196) (lf 1744981) (lf 1744981)) (lf 2056437)) (node (node (lf 1946361875) (lf 1008913531397734458) (lf 1946361875) (lf 1946361875)) (node (lf 8120639541) (lf 103363488743436) (lf 8120639541) (lf 8120639541)) (node (lf 1135030266232520860) (lf 129756331606096) (lf 1135030266232520860) (lf 1135030266232520860)) (lf 9445872513900345131228)) (node (node (lf 51131384569869) (lf 105564659515436) (lf 51131384569869) (lf 51131384569869)) (node (lf 4228341791) (lf 7231970431693979353102) (lf 4228341791) (lf 4228341791)) (node (lf 59930162520101) (lf 140750776959046) (lf 59930162520101) (lf 59930162520101)) (lf 3277077)) (node (node (lf 1008894837821505688) (lf 9298185919634883772444) (lf 1008894837821505688) (lf 1008894837821505688)) (node (lf 114912455614601) (lf 127553684439066) (lf 114912455614601) (lf 114912455614601)) (lf 136904835670185) (lf 3391829))) (node (node (node (lf 1122313) (lf 15302418532) (lf 1122313) (lf 1122313)) (node (lf 103915460010125) (lf 114358336749576) (lf 103915460010125) (lf 103915460010125)) (node (lf 52232641470535) (lf 9445669804630327558180) (lf 52232641470535) (lf 52232641470535)) (lf 16712114405)) (node (node (lf 14429659287) (lf 126457260564582) (lf 14429659287) (lf 14429659287)) (node (lf 105016045559963) (lf 9445624755439914237964) (lf 105016045559963) (lf 105016045559963)) (node (lf 123710025162911) (lf 130856782774366) (lf 123710025162911) (lf 123710025162911)) (lf 70927023841377)) (node (node (lf 1302559) (lf 136352327729216) (lf 1302559) (lf 1302559)) (node (lf 11806492703664705568800) (lf 8707854072781503954958) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 134706081079493) (lf 8781650092559614853200) (lf 134706081079493) (lf 134706081079493)) (lf 3309861)) (node (node (lf 88255274414894044227608610) (lf 1117002670294368300) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 12175328519692063621130) (lf 90170691190816) (lf 12175328519692063621130) (lf 12175328519692063621130)) (lf 1639378441399517284) (lf 3318163))))) (node (node (node (node (node (lf 155653) (lf 3539301) (lf 155653) (lf 155653)) (node (lf 125905692565667) (lf 9372062976718496792620) (lf 125905692565667) (lf 125905692565667)) (node (lf 1794243) (lf 103364830920736) (lf 1794243) (lf 1794243)) (lf 15906726117)) (node (node (lf 1188972293469052932) (lf 17047249022) (lf 1188972293469052932) (lf 1188972293469052932)) (node (lf 61026049777679) (lf 130851011411976) (lf 61026049777679) (lf 61026049777679)) (node (lf 118211594469526) (lf 130852890460196) (lf 118211594469526) (lf 118211594469526)) (lf 16980549813)) (node (node (lf 2214797321) (lf 1026943873429831776) (lf 2214797321) (lf 2214797321)) (node (lf 137451571470490) (lf 129751768203276) (lf 137451571470490) (lf 137451571470490)) (node (lf 9371954918371161194702) (lf 130857722298476) (lf 9371954918371161194702) (lf 9371954918371161194702)) (lf 70926889590881)) (node (node (lf 52229017165839) (lf 15302459492) (lf 52229017165839) (lf 52229017165839)) (node (lf 12953559201) (lf 8707908115977032499214) (lf 12953559201) (lf 12953559201)) (node (lf 9003074085041039229092) (lf 140752253354076) (lf 9003074085041039229092) (lf 9003074085041039229092)) (lf 3522857))) (node (node (node (lf 1597575) (lf 3309935) (lf 1597575) (lf 1597575)) (node (lf 15503532199) (lf 9372081019704308629600) (lf 15503532199) (lf 15503532199)) (node (lf 14027448519) (lf 8781541979780278698016) (lf 14027448519) (lf 14027448519)) (lf 17114718439)) (node (node (lf 1206980094170578948) (lf 1008913530189774888) (lf 1206980094170578948) (lf 1206980094170578948)) (node (lf 1581225) (lf 8191048000041778364428) (lf 1581225) (lf 1581225)) (node (lf 14967070931) (lf 1540156) (lf 14967070931) (lf 14967070931)) (lf 8523833435)) (node (node (lf 102815008792731) (lf 85772107743256) (lf 102815008792731) (lf 102815008792731)) (node (lf 35738221912093) (lf 7305604285601620901902) (lf 35738221912093) (lf 35738221912093)) (node (lf 70925010214945) (lf 8707908141265799938108) (lf 70925010214945) (lf 70925010214945)) (lf 9482770506747171569856)) (node (node (lf 122606218076303) (lf 139654620758136) (lf 122606218076303) (lf 122606218076303)) (node (lf 1459221260487139394) (lf 103364428267546) (lf 1459221260487139394) (lf 1459221260487139394)) (node (lf 1071984270166999238) (lf 8781695136252470034526) (lf 1071984270166999238) (lf 1071984270166999238)) (lf 3350935))) (node (node (node (lf 565253) (lf 3219847) (lf 565253) (lf 565253)) (node (lf 10920940896786378440712) (lf 90169080578056) (lf 10920940896786378440712) (lf 10920940896786378440712)) (node (lf 15101206729) (lf 107763145932836) (lf 15101206729) (lf 15101206729)) (lf 15906709713)) (node (node (lf 96217938911367) (lf 878304193998700596) (lf 96217938911367) (lf 96217938911367)) (node (lf 516153) (lf 8781388846397831544844) (lf 516153) (lf 516153)) (node (lf 123709890978005) (lf 1622086) (lf 123709890978005) (lf 123709890978005)) (lf 68726792364093)) (node (node (lf 33537051025421) (lf 123155772080156) (lf 33537051025421) (lf 33537051025421)) (node (lf 139100905971869) (lf 8781388847497343172622) (lf 139100905971869) (lf 139100905971869)) (node (lf 6913024035) (lf 8707863109667572662340) (lf 6913024035) (lf 6913024035)) (lf 3260685)) (node (node (lf 10625756950164884652056) (lf 8412526031313100505116) (lf 10625756950164884652056) (lf 10625756950164884652056)) (node (lf 127007486189767) (lf 8707745992987516633114) (lf 127007486189767) (lf 127007486189767)) (lf 15638257865) (lf 3195211))) (node (node (node (lf 4764852231) (lf 12885450816) (lf 4764852231) (lf 4764852231)) (node (lf 33538124849165) (lf 130851011411976) (lf 33538124849165) (lf 33538124849165)) (node (lf 7852499029) (lf 8707745998485074772004) (lf 7852499029) (lf 7852499029)) (lf 1859795)) (node (node (lf 10182836931263069306884) (lf 963877535526600768) (lf 10182836931263069306884) (lf 10182836931263069306884)) (node (lf 12953526453) (lf 107761535320076) (lf 12953526453) (lf 12953526453)) (node (lf 53332690001951) (lf 1900648) (lf 53332690001951) (lf 53332690001951)) (lf 2089087)) (node (node (lf 121506572230797) (lf 13423198254) (lf 121506572230797) (lf 121506572230797)) (node (lf 17114341567) (lf 8707745986390446866446) (lf 17114341567) (lf 17114341567)) (node (lf 57731139018789) (lf 8707863110767084290118) (lf 57731139018789) (lf 57731139018789)) (lf 3277083)) (node (node (lf 1335331) (lf 6862999537914772619308) (lf 1335331) (lf 1335331)) (node (lf 128107132035209) (lf 8781641055673546145818) (lf 128107132035209) (lf 128107132035209)) (lf 8255299691) (lf 3539287)))) (node (node (node (node (lf 286727) (lf 3539303) (lf 286727) (lf 286727)) (node (lf 125906229502117) (lf 9298023803242437673012) (lf 125906229502117) (lf 125906229502117)) (node (lf 1053962173398139018) (lf 120957017227296) (lf 1053962173398139018) (lf 1053962173398139018)) (lf 15906676909)) (node (node (lf 900803497552822404) (lf 1135014318682636312) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 12819226767) (lf 8781695088973470040072) (lf 12819226767) (lf 12819226767)) (node (lf 6376104027) (lf 8707854084876131860516) (lf 6376104027) (lf 6376104027)) (lf 2039929)) (node (node (lf 87971199107208) (lf 1135030264486920288) (lf 87971199107208) (lf 87971199107208)) (node (lf 35738222026797) (lf 8560280119092047478796) (lf 35738222026797) (lf 35738222026797)) (node (lf 9371954918370892693662) (lf 8117450201319434911804) (lf 9371954918370892693662) (lf 9371954918370892693662)) (lf 14167680482238421467232)) (node (node (lf 86441664369572614550798358) (lf 123159530176596) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 141300197695649) (lf 87971265249306) (lf 141300197695649) (lf 141300197695649)) (node (lf 9003074085041038983332) (lf 140752387571806) (lf 9003074085041038983332) (lf 9003074085041038983332)) (lf 3506479))) (node (node (node (lf 1597587) (lf 3391859) (lf 1597587) (lf 1597587)) (node (lf 15503581351) (lf 8190984947447971807240) (lf 15503581351) (lf 15503581351)) (node (lf 16040714439) (lf 127554087092256) (lf 16040714439) (lf 16040714439)) (lf 140203773485287)) (node (node (lf 95118293049477) (lf 1144021519011135528) (lf 95118293049477) (lf 95118293049477)) (node (lf 7852204085) (lf 87970325725196) (lf 7852204085) (lf 7852204085)) (node (lf 16846119067) (lf 129754989428796) (lf 16846119067) (lf 16846119067)) (lf 16980599003)) (node (node (lf 8043492070650799079562) (lf 13423018008) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 68723570810925) (lf 6936696425724523053070) (lf 68723570810925) (lf 68723570810925)) (node (lf 141302345490641) (lf 120959433146436) (lf 141302345490641) (lf 141302345490641)) (lf 3252619)) (node (node (lf 8191210140627843104918) (lf 1135017067461705752) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 125908377215173) (lf 1261594) (lf 125908377215173) (lf 125908377215173)) (lf 1071983720075411622) (lf 3547567))) (node (node (node (lf 13221568645) (lf 3383707) (lf 13221568645) (lf 13221568645)) (node (lf 11342766217) (lf 8560027915313891016712) (lf 11342766217) (lf 11342766217)) (node (lf 6107619411) (lf 120957285662756) (lf 6107619411) (lf 6107619411)) (lf 17248886993)) (node (node (lf 927837191354310794) (lf 1026927929504596020) (lf 927837191354310794) (lf 927837191354310794)) (node (lf 1515687) (lf 108861046964236) (lf 1515687) (lf 1515687)) (node (lf 139103053766813) (lf 129755660517446) (lf 139103053766813) (lf 139103053766813)) (lf 141304224719069)) (node (node (lf 6241394717) (lf 123155906297886) (lf 6241394717) (lf 6241394717)) (node (lf 9298023808194401697948) (lf 114358739402766) (lf 9298023808194401697948) (lf 9298023808194401697948)) (node (lf 15369789603) (lf 9445804930211334963268) (lf 15369789603) (lf 15369789603)) (lf 3211535)) (node (node (lf 106113677910173) (lf 8265006121918684200988) (lf 106113677910173) (lf 106113677910173)) (node (lf 8486430125394151096454) (lf 8117459189826991996954) (lf 8486430125394151096454) (lf 8486430125394151096454)) (lf 15638241481) (lf 3178833))) (node (node (node (lf 11208302727) (lf 1638467) (lf 11208302727) (lf 11208302727)) (node (lf 1351139265865949220) (lf 8781496930589865377800) (lf 1351139265865949220) (lf 1351139265865949220)) (node (lf 134705007206597) (lf 8191246171619522560036) (lf 134705007206597) (lf 134705007206597)) (lf 8121131109)) (node (node (lf 10182981059645553131524) (lf 1116999922857476160) (lf 10182981059645553131524) (lf 10182981059645553131524)) (node (lf 12953526425) (lf 8781532961585907662860) (lf 12953526425) (lf 12953526425)) (node (lf 69825364418591) (lf 122060555403356) (lf 69825364418591) (lf 69825364418591)) (lf 1153061709118554334)) (node (node (lf 121508719763613) (lf 138550545711156) (lf 121508719763613) (lf 121508719763613)) (node (lf 12819226783) (lf 120955809267726) (lf 12819226783) (lf 12819226783)) (node (lf 128108474425541) (lf 9445804931310846591046) (lf 128108474425541) (lf 128108474425541)) (lf 3178785)) (node (node (lf 15235063971) (lf 9297996777246626889772) (lf 15235063971) (lf 15235063971)) (node (lf 1044945627757707400) (lf 8781650062872800903194) (lf 1044945627757707400) (lf 1044945627757707400)) (lf 16040943843) (lf 3244381)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3244397) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 8412526037914533249156) (lf 1026937276695609428) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 7449747535) (lf 130852622024736) (lf 7449747535) (lf 7449747535)) (lf 61030076833839)) (node (node (lf 900812294652502148) (lf 878307491057238046) (lf 900812294652502148) (lf 900812294652502148)) (node (lf 1071961176664227982) (lf 8559928838321111941132) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 6376087635) (lf 8707863092075386617892) (lf 6376087635) (lf 6376087635)) (lf 140754200461544)) (node (node (lf 101165808427144) (lf 1117018065000661092) (lf 101165808427144) (lf 101165808427144)) (node (lf 33539064504349) (lf 8707863078881247084556) (lf 33539064504349) (lf 33539064504349)) (node (lf 70925010329693) (lf 114361826410556) (lf 70925010329693) (lf 70925010329693)) (lf 141304359002337)) (node (node (lf 122606352326811) (lf 126458870415456) (lf 122606352326811) (lf 122606352326811)) (node (lf 565315) (lf 7231862351899992031258) (lf 565315) (lf 565315)) (node (lf 57731273252903) (lf 130857722298476) (lf 57731273252903) (lf 57731273252903)) (lf 3522869))) (node (node (node (lf 872488965) (lf 3252619) (lf 872488965) (lf 872488965)) (node (lf 22542605918217) (lf 8707502788712033533960) (lf 22542605918217) (lf 22542605918217)) (node (lf 16040714383) (lf 8191345248612301635616) (lf 16040714383) (lf 16040714383)) (lf 9372022478413690945710)) (node (node (lf 94568470126730) (lf 1026927928967725100) (lf 94568470126730) (lf 94568470126730)) (node (lf 134702859493557) (lf 8117288045344570212364) (lf 134702859493557) (lf 134702859493557)) (node (lf 68725718605909) (lf 1605700) (lf 68725718605909) (lf 68725718605909)) (lf 17114816699)) (node (node (lf 1286173) (lf 136349643374616) (lf 1286173) (lf 1286173)) (node (lf 103916399665309) (lf 90169483231246) (lf 103916399665309) (lf 103916399665309)) (node (lf 1153045214564942032) (lf 130855037943876) (lf 1153045214564942032) (lf 1153045214564942032)) (lf 3178761)) (node (node (lf 1318945) (lf 6641584557038233780252) (lf 1318945) (lf 1318945)) (node (lf 954873085387358340) (lf 130852219371546) (lf 954873085387358340) (lf 954873085387358340)) (lf 66527500754985) (lf 3260741))) (node (node (node (lf 882795696314450053) (lf 10469531676) (lf 882795696314450053) (lf 882795696314450053)) (node (lf 15637749925) (lf 107761266884616) (lf 15637749925) (lf 15637749925)) (node (lf 14698602707) (lf 130852890460196) (lf 14698602707) (lf 14698602707)) (lf 1153052362330144976)) (node (node (lf 10403111059) (lf 1144021519816441908) (lf 10403111059) (lf 10403111059)) (node (lf 104465954029718) (lf 130851279847436) (lf 104465954029718) (lf 104465954029718)) (node (lf 139103053717661) (lf 120960238452816) (lf 139103053717661) (lf 139103053717661)) (lf 139104664527069)) (node (node (lf 4093878285) (lf 126455112319016) (lf 4093878285) (lf 4093878285)) (node (lf 4362592287) (lf 127552879132686) (lf 4362592287) (lf 4362592287)) (node (lf 1876069) (lf 122059079008326) (lf 1876069) (lf 1876069)) (lf 3178773)) (node (node (lf 123708011454623) (lf 9371909845535072895004) (lf 123708011454623) (lf 123708011454623)) (node (lf 128106595147973) (lf 114359544709146) (lf 128106595147973) (lf 128106595147973)) (lf 16712016073) (lf 3293521))) (node (node (node (lf 13355835527) (lf 15033524320) (lf 13355835527) (lf 13355835527)) (node (lf 12684992653) (lf 8781532959386884407304) (lf 12684992653) (lf 12684992653)) (node (lf 134154714497220) (lf 114360215797796) (lf 134154714497220) (lf 134154714497220)) (lf 8389566517)) (node (node (lf 10268893331) (lf 117661167542358) (lf 10268893331) (lf 10268893331)) (node (lf 16711622809) (lf 8191246158425383026700) (lf 16711622809) (lf 16711622809)) (node (lf 105785658228184424395685918) (lf 140752253354076) (lf 105785658228184424395685918) (lf 105785658228184424395685918)) (lf 1148555359906676926)) (node (node (lf 990895282853224602) (lf 13423345728) (lf 990895282853224602) (lf 990895282853224602)) (node (lf 70922862567457) (lf 130851414065166) (lf 70922862567457) (lf 70922862567457)) (node (lf 130307766132933) (lf 129756331606096) (lf 130307766132933) (lf 130307766132933)) (lf 3457315)) (node (node (lf 55528357437477) (lf 9298023798844391161900) (lf 55528357437477) (lf 55528357437477)) (node (lf 876623) (lf 90170691190816) (lf 876623) (lf 876623)) (lf 59930565189677) (lf 3162463)))) (node (node (node (node (lf 1335429) (lf 3162479) (lf 1335429) (lf 1335429)) (node (lf 3154452519) (lf 1117019164847833190) (lf 3154452519) (lf 3154452519)) (node (lf 5302181903) (lf 8707709967489032486944) (lf 5302181903) (lf 5302181903)) (lf 13503516619794991923246)) (node (node (lf 1155211) (lf 878307491728326696) (lf 1155211) (lf 1155211)) (node (lf 1433769) (lf 7231817308207136849932) (lf 1433769) (lf 1433769)) (node (lf 14967087323) (lf 9445777891021384646692) (lf 14967087323) (lf 14967087323)) (lf 140754200363192)) (node (node (lf 50031738740763) (lf 1135033563021803622) (lf 50031738740763) (lf 50031738740763)) (node (lf 68723570860061) (lf 8781695091172493295628) (lf 68723570860061) (lf 68723570860061)) (node (lf 70925010329633) (lf 129754989428796) (lf 70925010329633) (lf 70925010329633)) (lf 141304224751809)) (node (node (lf 122606352326799) (lf 136354743648356) (lf 122606352326799) (lf 122606352326799)) (node (lf 1630403) (lf 8191093043734633545754) (lf 1630403) (lf 1630403)) (node (lf 13208337187768711561254) (lf 9445732885811436437596) (lf 13208337187768711561254) (lf 13208337187768711561254)) (lf 3522871))) (node (node (node (lf 106501) (lf 3449251) (lf 106501) (lf 106501)) (node (lf 57727112224777) (lf 84671522357256) (lf 57727112224777) (lf 57727112224777)) (node (lf 184724396580942) (lf 8707908125872637149216) (lf 184724396580942) (lf 184724396580942)) (lf 1958121)) (node (node (lf 9961593097067773902854) (lf 878307492130979886) (lf 9961593097067773902854) (lf 9961593097067773902854)) (node (lf 1098981675520925860) (lf 90169349013516) (lf 1098981675520925860) (lf 1098981675520925860)) (node (lf 12839366271999406669852) (lf 129755526299716) (lf 12839366271999406669852) (lf 12839366271999406669852)) (lf 70926889607277)) (node (node (lf 51129505521691) (lf 98966515908636) (lf 51129505521691) (lf 51129505521691)) (node (lf 139101174472885) (lf 90169483231246) (lf 139101174472885) (lf 139101174472885)) (node (lf 1153045214430625952) (lf 8707854102468317904964) (lf 1153045214430625952) (lf 1153045214430625952)) (lf 3326217)) (node (node (lf 53330676293663) (lf 7822194192156302082076) (lf 53330676293663) (lf 53330676293663)) (node (lf 1630279) (lf 8117414153830718210074) (lf 1630279) (lf 1630279)) (lf 15638257893) (lf 3211591))) (node (node (node (lf 2617319431) (lf 13087637548) (lf 2617319431) (lf 2617319431)) (node (lf 15637749897) (lf 120955406614536) (lf 15637749897) (lf 15637749897)) (node (lf 51132995625029) (lf 8560136017098110894116) (lf 51132995625029) (lf 51132995625029)) (lf 2007267)) (node (node (lf 3557007385) (lf 1116999922454822970) (lf 3557007385) (lf 3557007385)) (node (lf 4362543145) (lf 8117414146134136815628) (lf 4362543145) (lf 4362543145)) (node (lf 1135028616763703452) (lf 130855843250256) (lf 1135028616763703452) (lf 1135028616763703452)) (lf 9445872513900345131196)) (node (node (lf 88521223397517) (lf 13423181868) (lf 88521223397517) (lf 88521223397517)) (node (lf 8523341883) (lf 103363622961166) (lf 8523341883) (lf 8523341883)) (node (lf 55531981545509) (lf 8191345269503022563398) (lf 55531981545509) (lf 55531981545509)) (lf 3293461)) (node (node (lf 8265006124671624773784) (lf 1026930677478359080) (lf 8265006124671624773784) (lf 8265006124671624773784)) (node (lf 128106595147913) (lf 129752707727386) (lf 128106595147913) (lf 128106595147913)) (lf 9150634525732254580904) (lf 3539285))) (node (node (node (lf 1188963496369373188) (lf 15436636262) (lf 1188963496369373188) (lf 1188963496369373188)) (node (lf 130304812884133) (lf 120955406614536) (lf 130304812884133) (lf 130304812884133)) (node (lf 1540282755446358038) (lf 120957285662756) (lf 1540282755446358038) (lf 1540282755446358038)) (lf 16712114389)) (node (node (lf 10671546515) (lf 138551888470140) (lf 10671546515) (lf 10671546515)) (node (lf 138001394393243) (lf 114358605185036) (lf 138001394393243) (lf 138001394393243)) (node (lf 140202833862815) (lf 140752387571806) (lf 140202833862815) (lf 140202833862815)) (lf 70927023841345)) (node (node (lf 18144022454287) (lf 138551351017536) (lf 18144022454287) (lf 18144022454287)) (node (lf 11806492703664571351072) (lf 8781641049076476379150) (lf 11806492703664571351072) (lf 11806492703664571351072)) (node (lf 134706081079461) (lf 122060555403356) (lf 134706081079461) (lf 134706081079461)) (lf 3326245)) (node (node (lf 88255274378863047984037892) (lf 1144024268058640428) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 1695939) (lf 8191093047033168429088) (lf 1695939) (lf 1695939)) (lf 1639370194860933164) (lf 3514795))))) (node (node (node (node (node (lf 286725) (lf 3408231) (lf 286725) (lf 286725)) (node (lf 99517413531813) (lf 9372080991117006307372) (lf 99517413531813) (lf 99517413531813)) (node (lf 1925315) (lf 108862389141536) (lf 1925315) (lf 1925315)) (lf 16980484331)) (node (node (lf 110512261111941) (lf 878307490654584856) (lf 110512261111941) (lf 110512261111941)) (node (lf 61027123585039) (lf 8560280116893024223240) (lf 61027123585039) (lf 61027123585039)) (node (lf 122060220711062) (lf 140748495257636) (lf 122060220711062) (lf 122060220711062)) (lf 16443547861)) (node (node (lf 3825475609) (lf 1035951066443415563) (lf 3825475609) (lf 3825475609)) (node (lf 137451705688218) (lf 130851279847436) (lf 137451705688218) (lf 137451705688218)) (node (lf 8265145767599913156766) (lf 140753327095916) (lf 8265145767599913156766) (lf 8265145767599913156766)) (lf 70926889590849)) (node (node (lf 52228882915343) (lf 15436677222) (lf 52228882915343) (lf 52228882915343)) (node (lf 17248559293) (lf 8781695092272004923406) (lf 17248559293) (lf 17248559293)) (node (lf 8707908163813707907236) (lf 127558247841886) (lf 8707908163813707907236) (lf 8707908163813707907236)) (lf 3440941))) (node (node (node (lf 1204363) (lf 3342703) (lf 1204363) (lf 1204363)) (node (lf 11745419427) (lf 76974940848136) (lf 11745419427) (lf 11745419427)) (node (lf 14966989007) (lf 114359947362336) (lf 14966989007) (lf 14966989007)) (lf 16040911023)) (node (node (lf 1206988890263601156) (lf 1026927928699289640) (lf 1206988890263601156) (lf 1206988890263601156)) (node (lf 105564794618024) (lf 8559982881516640485388) (lf 105564794618024) (lf 105564794618024)) (node (lf 16846151899) (lf 120958896275516) (lf 16846151899) (lf 16846151899)) (lf 8523833403)) (node (node (lf 120407194837147) (lf 92369177608216) (lf 120407194837147) (lf 120407194837147)) (node (lf 68723839311917) (lf 84671925010446) (lf 68723839311917) (lf 68723839311917)) (node (lf 123710025212113) (lf 108864805060676) (lf 123710025212113) (lf 123710025212113)) (lf 3162371)) (node (node (lf 122606218043535) (lf 139654889193596) (lf 122606218043535) (lf 122606218043535)) (node (lf 1459212463387459588) (lf 107762474844186) (lf 1459212463387459588) (lf 1459212463387459588)) (node (lf 1071984270166999206) (lf 9445777922907221852254) (lf 1071984270166999206) (lf 1071984270166999206)) (lf 3375425))) (node (node (node (lf 4630814725) (lf 3375485) (lf 4630814725) (lf 4630814725)) (node (lf 10920940896786378424328) (lf 7231862342004387381256) (lf 10920940896786378424328) (lf 10920940896786378424328)) (node (lf 123159329751240) (lf 108862657576996) (lf 123159329751240) (lf 123159329751240)) (lf 1941737)) (node (node (lf 783713206178758790) (lf 878307492533633076) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 466983) (lf 9445471633052583362572) (lf 466983) (lf 466983)) (node (lf 139103322218715) (lf 120959567364166) (lf 139103322218715) (lf 139103322218715)) (lf 114852675792889672658288700)) (node (node (lf 51129237069837) (lf 125354795368476) (lf 51129237069837) (lf 51129237069837)) (node (lf 139100905906333) (lf 103363622961166) (lf 139100905906333) (lf 139100905906333)) (node (lf 106993846205060452603936802) (lf 8781650085962545086532) (lf 106993846205060452603936802) (lf 106993846205060452603936802)) (lf 3293453)) (node (node (lf 10625756967207516225560) (lf 9150395794262824747036) (lf 10625756967207516225560) (lf 10625756967207516225560)) (node (lf 127008023060679) (lf 8781532969282489057306) (lf 127008023060679) (lf 127008023060679)) (lf 15638257833) (lf 3244363))) (node (node (node (lf 4764917767) (lf 13087801408) (lf 4764917767) (lf 4764917767)) (node (lf 59927477723173) (lf 140746616209416) (lf 59927477723173) (lf 59927477723173)) (node (lf 7852433477) (lf 8781532974780047196196) (lf 7852433477) (lf 7852433477)) (lf 137455329886418)) (node (node (lf 10182981046451145162756) (lf 1008913531800387648) (lf 10182981046451145162756) (lf 10182981046451145162756)) (node (lf 12416622761) (lf 8117450174931155845132) (lf 12416622761) (lf 12416622761)) (node (lf 69825498701855) (lf 1933420) (lf 69825498701855) (lf 69825498701855)) (lf 70927023726687)) (node (node (lf 121508719730843) (lf 102266661453876) (lf 121508719730843) (lf 121508719730843)) (node (lf 12819325103) (lf 8781532962685419290638) (lf 12819325103) (lf 12819325103)) (node (lf 64328745918533) (lf 8781650087062056714310) (lf 64328745918533) (lf 64328745918533)) (lf 3326235)) (node (node (lf 2617548835) (lf 7084360466799689891884) (lf 2617548835) (lf 2617548835)) (node (lf 1044949476249747652) (lf 9445723842328297963546) (lf 1044949476249747652) (lf 1044949476249747652)) (lf 16040960235) (lf 3391835)))) (node (node (node (node (lf 548871) (lf 3309929) (lf 548871) (lf 548871)) (node (lf 6641602578041397330052) (lf 1026930678283665460) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 1695823) (lf 122056528871456) (lf 1695823) (lf 1695823)) (lf 16980484269)) (node (node (lf 900812293645844612) (lf 1144021517937393688) (lf 900812293645844612) (lf 900812293645844612)) (node (lf 16040452239) (lf 8781713103371979554824) (lf 16040452239) (lf 16040452239)) (node (lf 6241869907) (lf 8781641061171104284708) (lf 6241869907) (lf 6241869907)) (lf 1693423836756607080)) (node (node (lf 101165808427158) (lf 1144037459110920203) (lf 101165808427158) (lf 101165808427158)) (node (lf 35738222026781) (lf 8781641047976964751372) (lf 35738222026781) (lf 35738222026781)) (node (lf 9371950412022486253726) (lf 8781532987974186729532) (lf 9371950412022486253726) (lf 9371950412022486253726)) (lf 14167680482238421270592)) (node (node (lf 88521357615255) (lf 125358553464916) (lf 88521357615255) (lf 88521357615255)) (node (lf 17248559265) (lf 6936696432321592819738) (lf 17248559265) (lf 17248559265)) (node (lf 1892455) (lf 129757942218856) (lf 1892455) (lf 1892455)) (lf 3375413))) (node (node (node (lf 1597603) (lf 3424627) (lf 1597603) (lf 1597603)) (node (lf 15503515783) (lf 78074452492296) (lf 15503515783) (lf 15503515783)) (node (lf 13893165199) (lf 129753110380576) (lf 13893165199) (lf 13893165199)) (lf 131407411994799)) (node (node (lf 774704907278172292) (lf 878297596391964716) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 4094074917) (lf 6936696424625011425292) (lf 4094074917) (lf 4094074917)) (node (lf 9224371956933029675162) (lf 130854501072956) (lf 9224371956933029675162) (lf 9224371956933029675162)) (lf 16980598971)) (node (node (lf 8043618172539944263818) (lf 116558433779736) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 68723570745373) (lf 87970459942926) (lf 68723570745373) (lf 68723570745373)) (node (lf 123710025113761) (lf 122058944790596) (lf 123710025113761) (lf 123710025113761)) (lf 3318163)) (node (node (lf 8191210140627843104910) (lf 7895918118056491204636) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 117111478853765) (lf 122056126218266) (lf 117111478853765) (lf 117111478853765)) (lf 1908841) (lf 3178821))) (node (node (node (lf 11074117765) (lf 3178881) (lf 11074117765) (lf 11074117765)) (node (lf 128104447402121) (lf 8707601867903835865096) (lf 128104447402121) (lf 128104447402121)) (node (lf 14430150867) (lf 122056797306916) (lf 14430150867) (lf 14430150867)) (lf 2105577)) (node (node (lf 7600842271574514024582) (lf 1116999922052169780) (lf 7600842271574514024582) (lf 7600842271574514024582)) (node (lf 1515671) (lf 1146892) (lf 1515671) (lf 1515671)) (node (lf 139103322218709) (lf 130855172161606) (lf 139103322218709) (lf 139103322218709)) (lf 141304224653533)) (node (node (lf 33537319477261) (lf 94569274638376) (lf 33537319477261) (lf 33537319477261)) (node (lf 9298023808194401632412) (lf 1163278) (lf 9298023808194401632412) (lf 9298023808194401632412)) (node (lf 15772475619) (lf 8191291226307494019142) (lf 15772475619) (lf 15772475619)) (lf 3244303)) (node (node (lf 123705863954589) (lf 1026930676673052700) (lf 123705863954589) (lf 123705863954589)) (node (lf 8486466154191170060422) (lf 8191246166121964421146) (lf 8486466154191170060422) (lf 8486466154191170060422)) (lf 15638241449) (lf 3211601))) (node (node (node (lf 13355786375) (lf 1638595) (lf 13355786375) (lf 13355786375)) (node (lf 12684992677) (lf 107761266884616) (lf 12684992677) (lf 12684992677)) (node (lf 1098999269653364932) (lf 8560181053094384680996) (lf 1098999269653364932) (lf 1098999269653364932)) (lf 8121131093)) (node (node (lf 10182981059645553180676) (lf 1135014321366990912) (lf 10182981059645553180676) (lf 10182981059645553180676)) (node (lf 16711688377) (lf 9445615748240659480588) (lf 16711688377) (lf 16711688377)) (node (lf 105785658228184424664186958) (lf 127558113624156) (lf 105785658228184424664186958) (lf 105785658228184424664186958)) (lf 1153061709118554302)) (node (node (lf 121508719730829) (lf 105565599039546) (lf 121508719730829) (lf 121508719730829)) (node (lf 17114325167) (lf 122055320911886) (lf 17114325167) (lf 17114325167)) (node (lf 130307497681093) (lf 120960238452816) (lf 130307497681093) (lf 130307497681093)) (lf 3211553)) (node (node (lf 124255955353763) (lf 900825490133614636) (lf 124255955353763) (lf 124255955353763)) (node (lf 1044949476249747592) (lf 8707908122574102265882) (lf 1044949476249747592) (lf 1044949476249747592)) (lf 16846282987) (lf 3277149)))) (node (node (node (node (lf 1106053) (lf 3260781) (lf 1106053) (lf 1106053)) (node (lf 8412526040113556504708) (lf 1117015866312949856) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 5436465167) (lf 140748226822176) (lf 5436465167) (lf 5436465167)) (lf 69826438324271)) (node (node (lf 106507) (lf 954870333990141982) (lf 106507) (lf 106507)) (node (lf 11745468585) (lf 5903651734897633214476) (lf 11745468585) (lf 11745468585)) (node (lf 8255168603) (lf 8781650068370359042084) (lf 8255168603) (lf 8255168603)) (lf 1153058410180968632)) (node (node (lf 1269787) (lf 1135032463510175844) (lf 1269787) (lf 1269787)) (node (lf 68723570860085) (lf 8781650055176219508748) (lf 68723570860085) (lf 68723570860085)) (node (lf 53332690051105) (lf 120958896275516) (lf 53332690051105) (lf 53332690051105)) (lf 141304359002305)) (node (node (lf 88521357582479) (lf 136354475212896) (lf 88521357582479) (lf 88521357582479)) (node (lf 581699) (lf 7305649328194964455450) (lf 581699) (lf 581699)) (node (lf 61029808365639) (lf 140753327095916) (lf 61029808365639) (lf 61029808365639)) (lf 3359031))) (node (node (node (lf 73733) (lf 3375481) (lf 73733) (lf 73733)) (node (lf 57727112241161) (lf 6051225685288554807304) (lf 57727112241161) (lf 57727112241161)) (node (lf 8781650092566125265038) (lf 8781641058972081029152) (lf 8781650092566125265038) (lf 8781650092566125265038)) (lf 16040960233)) (node (node (lf 774704907278172292) (lf 1116999921515298860) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 134702591025317) (lf 6936714439023520940044) (lf 134702591025317) (lf 134702591025317)) (node (lf 51133398294557) (lf 120959433146436) (lf 51133398294557) (lf 51133398294557)) (lf 16846250171)) (node (node (lf 2214830107) (lf 138548666662936) (lf 2214830107) (lf 2214830107)) (node (lf 139100906021045) (lf 6936714440123032567822) (lf 139100906021045) (lf 139100906021045)) (node (lf 1013431976714698912) (lf 140750642741316) (lf 1013431976714698912) (lf 1013431976714698912)) (lf 3211529)) (node (node (lf 18144022470681) (lf 6641602571436743295004) (lf 18144022470681) (lf 18144022470681)) (node (lf 1026930679425286276) (lf 140747824168986) (lf 1026930679425286276) (lf 1026930679425286276)) (lf 66527500738601) (lf 3293509))) (node (node (node (lf 1105927) (lf 13087506460) (lf 1105927) (lf 1105927)) (node (lf 101716168319113) (lf 108860778528776) (lf 101716168319113) (lf 101716168319113)) (node (lf 14430134419) (lf 140748495257636) (lf 14430134419) (lf 14430134419)) (lf 811091)) (node (node (lf 14161240211) (lf 878307492936286266) (lf 14161240211) (lf 14161240211)) (node (lf 4362543157) (lf 7231970430594467725324) (lf 4362543157) (lf 4362543157)) (node (lf 1135030266232520916) (lf 122059750096976) (lf 1135030266232520916) (lf 1135030266232520916)) (lf 139104664395965)) (node (node (lf 6241361933) (lf 136350717116456) (lf 6241361933) (lf 6241361933)) (node (lf 8523358271) (lf 129751902421006) (lf 8523358271) (lf 8523358271)) (node (lf 57731139264581) (lf 129755660517446) (lf 57731139264581) (lf 57731139264581)) (lf 3195157)) (node (node (lf 123705863938201) (lf 9298167905236374257692) (lf 123705863938201) (lf 123705863938201)) (node (lf 110514274869385) (lf 120956614574106) (lf 110514274869385) (lf 110514274869385)) (lf 16712016041) (lf 3342673))) (node (node (node (lf 13355901063) (lf 15033172035) (lf 13355901063) (lf 13355901063)) (node (lf 15906349229) (lf 108860778528776) (lf 15906349229) (lf 15906349229)) (node (lf 134155184283844) (lf 8191291207615796346916) (lf 134155184283844) (lf 134155184283844)) (lf 7852564533)) (node (node (lf 10671562903) (lf 123158725681248) (lf 10671562903) (lf 10671562903)) (node (lf 9150449853405299277976) (lf 8560181039900245147660) (lf 9150449853405299277976) (lf 9150449853405299277976)) (node (lf 123710025195679) (lf 127558247841886) (lf 123710025195679) (lf 123710025195679)) (lf 2105473)) (node (node (lf 990895282651873420) (lf 123158187999296) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 11806492703664705601592) (lf 140747018862606) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 134705812644037) (lf 130855843250256) (lf 134705812644037) (lf 134705812644037)) (lf 3195173)) (node (node (lf 55528894308389) (lf 9371810775139363586092) (lf 55528894308389) (lf 55528894308389)) (node (lf 647179) (lf 6936714450018637217824) (lf 647179) (lf 647179)) (lf 68726792478765) (lf 3211615)))) (node (node (node (node (lf 1597573) (lf 3211631) (lf 1597573) (lf 1597573)) (node (lf 6912548903) (lf 9298185950421209350228) (lf 6912548903) (lf 6912548903)) (node (lf 7449862223) (lf 107762877497376) (lf 7449862223) (lf 7449862223)) (lf 13503584176538449985582)) (node (node (lf 1171595) (lf 109964250382376) (lf 1171595) (lf 1171595)) (node (lf 1581231) (lf 7305604284502109274124) (lf 1581231) (lf 1581231)) (node (lf 14832853203) (lf 9445804912619148918820) (lf 14832853203) (lf 14832853203)) (lf 8523849851)) (node (node (lf 85232590831888008332066826) (lf 1135043458626453624) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 35738221977645) (lf 9445777877827245113356) (lf 35738221977645) (lf 35738221977645)) (node (lf 70925010313297) (lf 140750105870396) (lf 70925010313297) (lf 70925010313297)) (lf 17249050849)) (node (node (lf 122608365609119) (lf 138553766936676) (lf 122608365609119) (lf 122608365609119)) (node (lf 1728707) (lf 8560027925209495666714) (lf 1728707) (lf 1728707)) (node (lf 128108608643271) (lf 8707908158857985982556) (lf 128108608643271) (lf 128108608643271)) (lf 3359035))) (node (node (node (lf 2483134469) (lf 3473785) (lf 2483134469) (lf 2483134469)) (node (lf 57728185999369) (lf 8781343808202534502408) (lf 57728185999369) (lf 57728185999369)) (node (lf 22549241934) (lf 8781695102167609573408) (lf 22549241934) (lf 22549241934)) (lf 17248936145)) (node (node (lf 9961593105863866925062) (lf 1008913530592428078) (lf 9961593105863866925062) (lf 9961593105863866925062)) (node (lf 134153036562613) (lf 8191093036038052151308) (lf 134153036562613) (lf 134153036562613)) (node (lf 12839492374438441861148) (lf 130855037943876) (lf 12839492374438441861148) (lf 12839492374438441861148)) (lf 70926889492573)) (node (node (lf 1946378253) (lf 102265050841116) (lf 1946378253) (lf 1946378253)) (node (lf 106115557073053) (lf 8117306060842591354894) (lf 106115557073053) (lf 106115557073053)) (node (lf 6913040483) (lf 8781641078763290329156) (lf 6913040483) (lf 6913040483)) (lf 3178765)) (node (node (lf 53328528777241) (lf 6862999529118679597084) (lf 53328528777241) (lf 53328528777241)) (node (lf 12027736550504854511682) (lf 8560136011600552755226) (lf 12027736550504854511682) (lf 12027736550504854511682)) (lf 128108608659657) (lf 3227975))) (node (node (node (lf 4764803079) (lf 13087653934) (lf 4764803079) (lf 4764803079)) (node (lf 128105521160329) (lf 122054918258696) (lf 128105521160329) (lf 128105521160329)) (node (lf 5704933445) (lf 7305793448880598712356) (lf 5704933445) (lf 5704933445)) (lf 2007251)) (node (node (lf 5704491033) (lf 1144021520219095098) (lf 5704491033) (lf 5704491033)) (node (lf 8120705081) (lf 8560136003903971360780) (lf 8120705081) (lf 8120705081)) (node (lf 1135030266232471708) (lf 140751448047696) (lf 1135030266232471708) (lf 1135030266232471708)) (lf 9445872513899808129212)) (node (node (lf 103914654638235) (lf 126455380754476) (lf 103914654638235) (lf 103914654638235)) (node (lf 4228243487) (lf 8560136005003482988558) (lf 4228243487) (lf 4228243487)) (node (lf 59930430971973) (lf 8560280150977884684358) (lf 59930430971973) (lf 59930430971973)) (lf 3326229)) (node (node (lf 1008911880453079196) (lf 1035937876733116456) (lf 1008911880453079196) (lf 1008911880453079196)) (node (lf 128107132035269) (lf 130852219371546) (lf 128107132035269) (lf 128107132035269)) (lf 1925227) (lf 3408215))) (node (node (node (lf 1188972292462395396) (lf 16643981379) (lf 1188972292462395396) (lf 1188972292462395396)) (node (lf 130303739076749) (lf 122054918258696) (lf 130303739076749) (lf 130303739076749)) (node (lf 122609976631495) (lf 122056797306916) (lf 122609976631495) (lf 122609976631495)) (lf 16712114357)) (node (node (lf 14429642899) (lf 1117009268907638868) (lf 14429642899) (lf 14429642899)) (node (lf 104466222637210) (lf 120955675049996) (lf 104466222637210) (lf 104466222637210)) (node (lf 122610245099679) (lf 129757942218856) (lf 122610245099679) (lf 122610245099679)) (lf 70927023808609)) (node (node (lf 52229017165851) (lf 139650862661696) (lf 52229017165851) (lf 52229017165851)) (node (lf 12953575585) (lf 9445723835731228196878) (lf 12953575585) (lf 12953575585)) (node (lf 130307497435301) (lf 127558113624156) (lf 130307497435301) (lf 130307497435301)) (lf 3375401)) (node (node (lf 88255274414891845003001860) (lf 9150611975841031946284) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 1794255) (lf 8707601881097975398432) (lf 1794255) (lf 1794255)) (lf 1639378441399517228) (lf 3162467))))) (node (node (node (node (node (lf 90119) (lf 3424615) (lf 90119) (lf 90119)) (node (lf 125905692598437) (lf 7084387492795500675124) (lf 125905692598437) (lf 125905692598437)) (node (lf 1925339) (lf 114359947362336) (lf 1925339) (lf 1925339)) (lf 139104127639781)) (node (node (lf 110512261243017) (lf 109964250251288) (lf 110512261243017) (lf 110512261243017)) (node (lf 1360147564766552102) (lf 8781641045777941495816) (lf 1360147564766552102) (lf 1360147564766552102)) (node (lf 999917328870719638) (lf 8191345250811324891172) (lf 999917328870719638) (lf 999917328870719638)) (lf 16443547829)) (node (node (lf 88520954929289) (lf 1035951072684589152) (lf 88520954929289) (lf 88520954929289)) (node (lf 1548349) (lf 140746884644876) (lf 1548349) (lf 1548349)) (node (lf 9371954918371161194654) (lf 140753461313646) (lf 9371954918371161194654) (lf 9371954918371161194654)) (lf 70926889394241)) (node (node (lf 52228882882575) (lf 16644636792) (lf 52228882882575) (lf 52228882882575)) (node (lf 141300197728417) (lf 8781713106670514438158) (lf 141300197728417) (lf 141300197728417)) (node (lf 9003056068993060733092) (lf 129757271130206) (lf 9003056068993060733092) (lf 9003056068993060733092)) (lf 3440943))) (node (node (node (lf 1335435) (lf 3482023) (lf 1335435) (lf 1335435)) (node (lf 15503515811) (lf 6936606350433440595976) (lf 15503515811) (lf 15503515811)) (node (lf 14027448463) (lf 120957017227296) (lf 14027448463) (lf 14027448463)) (lf 17114718383)) (node (node (lf 1206988891270258698) (lf 1116999921246863400) (lf 1206988891270258698) (lf 1206988891270258698)) (node (lf 1482805) (lf 8781343810401557757964) (lf 1482805) (lf 1482805)) (node (lf 14967070875) (lf 122058407919676) (lf 14967070875) (lf 14967070875)) (lf 17114833147)) (node (node (lf 120409073901723) (lf 98966247473176) (lf 120409073901723) (lf 120409073901723)) (node (lf 68723839311901) (lf 6051252710184853962766) (lf 68723839311901) (lf 68723839311901)) (node (lf 141302345490653) (lf 8117459212916736180292) (lf 141302345490653) (lf 141302345490653)) (lf 3195139)) (node (node (lf 122608365592719) (lf 6641530511643681980440) (lf 122608365592719) (lf 122608365592719)) (node (lf 1459221259480481796) (lf 108861986488346) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 1044962122311188646) (lf 8781713150650979549278) (lf 1044962122311188646) (lf 1044962122311188646)) (lf 3440961))) (node (node (node (lf 9463472261) (lf 3416479) (lf 9463472261) (lf 9463472261)) (node (lf 11342766245) (lf 90169080578056) (lf 11342766245) (lf 11342766245)) (node (lf 5839167571) (lf 114360215797796) (lf 5839167571) (lf 5839167571)) (lf 2105581)) (node (node (lf 927828394254614662) (lf 109964250480692) (lf 927828394254614662) (lf 927828394254614662)) (node (lf 1396149973103722518) (lf 103363488743436) (lf 1396149973103722518) (lf 1396149973103722518)) (node (lf 139103053766869) (lf 122059079008326) (lf 139103053766869) (lf 139103053766869)) (lf 139105067180253)) (node (node (lf 2214830093) (lf 138548935098396) (lf 2214830093) (lf 2214830093)) (node (lf 7084401006900703232156) (lf 107761669537806) (lf 7084401006900703232156) (lf 7084401006900703232156)) (node (lf 15504023779) (lf 8781713136357328388164) (lf 15504023779) (lf 15504023779)) (lf 3326221)) (node (node (lf 10625756967207516209176) (lf 7084387479601361141788) (lf 10625756967207516209176) (lf 10625756967207516209176)) (node (lf 8486466157489772093634) (lf 9445615755937240875034) (lf 8486466157489772093634) (lf 8486466157489772093634)) (lf 128108608430249) (lf 3260747))) (node (node (node (lf 9597689991) (lf 1638411) (lf 9597689991) (lf 9597689991)) (node (lf 59926403915789) (lf 103363220307976) (lf 59926403915789) (lf 59926403915789)) (node (lf 12544308438262509879364) (lf 108862657576996) (lf 12544308438262509879364) (lf 12544308438262509879364)) (lf 2007157)) (node (node (lf 10182981059645553180690) (lf 1026927930309902400) (lf 10182981059645553180690) (lf 10182981059645553180690)) (node (lf 12416622745) (lf 8191237151226128269324) (lf 12416622745) (lf 12416622745)) (node (lf 69825364451415) (lf 1949806) (lf 69825364451415) (lf 69825364451415)) (lf 14093889002893577273406)) (node (node (lf 103914654638221) (lf 105565196386356) (lf 103914654638221) (lf 103914654638221)) (node (lf 12819325087) (lf 108861181181966) (lf 12819325087) (lf 12819325087)) (node (lf 59930162274341) (lf 9445732873716808532038) (lf 59930162274341) (lf 59930162274341)) (lf 3440927)) (node (node (lf 1306097770557636643) (lf 9297969755648862617644) (lf 1306097770557636643) (lf 1306097770557636643)) (node (lf 936859236700815496) (lf 8560289133987883630618) (lf 936859236700815496) (lf 936859236700815496)) (lf 15906726115) (lf 3178845)))) (node (node (node (node (lf 286739) (lf 3178861) (lf 286739) (lf 286739)) (node (lf 8412526040113757855906) (lf 9298023806540972556346) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 5436465223) (lf 127554087092256) (lf 5436465223) (lf 5436465223)) (lf 1135037413930598572)) (node (node (lf 7379454317793297612932) (lf 878307490923020316) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 131403384938639) (lf 9445795890026731372552) (lf 131403384938639) (lf 131403384938639)) (node (lf 8255152219) (lf 9445723847825856102436) (lf 8255152219) (lf 8255152219)) (lf 1693423836756607032)) (node (node (lf 101165338640520) (lf 1144037459110920259) (lf 101165338640520) (lf 101165338640520)) (node (lf 68723839311931) (lf 9445723834631716569100) (lf 68723839311931) (lf 68723839311931)) (node (lf 1843297) (lf 9445615774628938547260) (lf 1843297) (lf 1843297)) (lf 141304359002361)) (node (node (lf 88521357615247) (lf 126458199326806) (lf 88521357615247) (lf 88521357615247)) (node (lf 9445602264933595545760) (lf 87971265249306) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 61029942616163) (lf 130857453863016) (lf 61029942616163) (lf 61029942616163)) (lf 3391797))) (node (node (node (lf 7158066364012550996100) (lf 3473779) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 8486285992611741450374) (lf 7231763262812585050120) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 16040845519) (lf 130852622024736) (lf 16040845519) (lf 16040845519)) (lf 140203773485231)) (node (node (lf 85771370446980) (lf 878300894926897196) (lf 85771370446980) (lf 85771370446980)) (node (lf 11363716799950966136868) (lf 7231844329804901122060) (lf 11363716799950966136868) (lf 11363716799950966136868)) (node (lf 1810525) (lf 108864805060676) (lf 1810525) (lf 1810525)) (lf 17114816747)) (node (node (lf 8043618171440365453450) (lf 123155503644696) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 95509714830349899516968988) (lf 8560009904213916385294) (lf 95509714830349899516968988) (lf 95509714830349899516968988)) (node (lf 123709890896033) (lf 127556503011396) (lf 123709890896033) (lf 123709890896033)) (lf 3547567)) (node (node (lf 8191210140627843072142) (lf 8264852999531353325596) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 125907571875973) (lf 127553684439066) (lf 125907571875973) (lf 125907571875973)) (lf 66527500755045) (lf 3195205))) (node (node (node (lf 13221601413) (lf 3309953) (lf 13221601413) (lf 13221601413)) (node (lf 12416524453) (lf 9445471630853560107016) (lf 12416524453) (lf 12416524453)) (node (lf 14698586323) (lf 127554355527716) (lf 14698586323) (lf 14698586323)) (lf 1908945)) (node (node (lf 1204243) (lf 1135006070465912884) (lf 1204243) (lf 1204243)) (node (lf 1564823) (lf 120955675049996) (lf 1564823) (lf 1564823)) (node (lf 123709890928797) (lf 140750776959046) (lf 123709890928797) (lf 123709890928797)) (lf 141304224653501)) (node (node (lf 51129505521677) (lf 13423149096) (lf 51129505521677) (lf 51129505521677)) (node (lf 9298023808193998979228) (lf 120955809267726) (lf 9298023808193998979228) (lf 9298023808193998979228)) (node (lf 15504007331) (lf 8781587036667273412678) (lf 15504007331) (lf 15504007331)) (lf 3260687)) (node (node (lf 106113677910169) (lf 8265096193911231774748) (lf 106113677910169) (lf 106113677910169)) (node (lf 8486466157489704943750) (lf 8560181047596826542106) (lf 8486466157489704943750) (lf 8486466157489704943750)) (lf 136904835899593) (lf 3244369))) (node (node (node (lf 10134610055) (lf 14228676692) (lf 10134610055) (lf 10134610055)) (node (lf 11611185293) (lf 8117450172732132589576) (lf 11611185293) (lf 11611185293)) (node (lf 120960574963908) (lf 8781541981979301953572) (lf 120960574963908) (lf 120960574963908)) (lf 8121131061)) (node (node (lf 2080579607) (lf 1144021520621748288) (lf 2080579607) (lf 2080579607)) (node (lf 12416524441) (lf 108861046964236) (lf 12416524441) (lf 12416524441)) (node (lf 105784551419033653416149022) (lf 129757136912476) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (lf 1153061709118423230)) (node (node (lf 846764701413228684) (lf 13423296570) (lf 846764701413228684) (lf 846764701413228684)) (node (lf 17114325151) (lf 127552879132686) (lf 17114325151) (lf 17114325151)) (node (lf 130307497681061) (lf 122059750096976) (lf 130307497681061) (lf 130307497681061)) (lf 3277089)) (node (node (lf 1351717) (lf 8412580083304722071596) (lf 1351717) (lf 1351717)) (node (lf 1044949476249731208) (lf 8781713113267584204826) (lf 1044949476249731208) (lf 1044949476249731208)) (lf 1126030764565946594) (lf 3293533)))) (node (node (node (node (lf 1138821) (lf 3309933) (lf 1138821) (lf 1138821)) (node (lf 8412526040113757855876) (lf 1035953272043389028) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 6375989319) (lf 103364830920736) (lf 6375989319) (lf 6375989319)) (lf 69826438291503)) (node (node (lf 122891) (lf 878296496611885096) (lf 122891) (lf 122891)) (node (lf 12953444525) (lf 84671790792716) (lf 12953444525) (lf 12953444525)) (node (lf 6376087579) (lf 9445732855025110859812) (lf 6376087579) (lf 6376087579)) (lf 140754200461496)) (node (node (lf 32437673631771) (lf 1144039662764933220) (lf 32437673631771) (lf 32437673631771)) (node (lf 33539064438813) (lf 9445732841830971326476) (lf 33539064438813) (lf 33539064438813)) (node (lf 70925010329681) (lf 122058407919676) (lf 70925010329681) (lf 70925010329681)) (lf 17249067201)) (node (node (lf 122606352326807) (lf 138553498501216) (lf 122606352326807) (lf 122606352326807)) (node (lf 811075) (lf 7674584209669826576410) (lf 811075) (lf 811075)) (node (lf 61029808136231) (lf 140753461313646) (lf 61029808136231) (lf 61029808136231)) (lf 3424567))) (node (node (node (lf 2483101701) (lf 3408249) (lf 2483101701) (lf 2483101701)) (node (lf 31338833158153) (lf 84671522357256) (lf 31338833158153) (lf 31338833158153)) (node (lf 1712209) (lf 9445723845626832846880) (lf 1712209) (lf 1712209)) (lf 1958125)) (node (node (lf 1171471) (lf 1135014320024813612) (lf 1171471) (lf 1171471)) (node (lf 134702859460773) (lf 7231862344203410636812) (lf 134702859460773) (lf 134702859460773)) (node (lf 68725987057693) (lf 122058944790596) (lf 68725987057693) (lf 68725987057693)) (lf 16846119099)) (node (node (lf 18143888236557) (lf 139648178307096) (lf 18143888236557) (lf 18143888236557)) (node (lf 139100906021037) (lf 7231862345302922264590) (lf 139100906021037) (lf 139100906021037)) (node (lf 1153045214564941984) (lf 8191345268403510935620) (lf 1153045214564941984) (lf 1153045214564941984)) (lf 3227913)) (node (node (lf 53328528793629) (lf 6862963500321660567580) (lf 53328528793629) (lf 53328528793629)) (node (lf 8412670170696942895236) (lf 7231970438291049119770) (lf 8412670170696942895236) (lf 8412670170696942895236)) (lf 1621353597059760168) (lf 3342661))) (node (node (node (lf 1006706695) (lf 13087522846) (lf 1006706695) (lf 1006706695)) (node (lf 128104447385737) (lf 114358336749576) (lf 128104447385737) (lf 128104447385737)) (node (lf 8043744303020015894674) (lf 7231970443788607258660) (lf 8043744303020015894674) (lf 8043744303020015894674)) (lf 1666398940121808978)) (node (node (lf 115459056910483) (lf 954870335869190202) (lf 115459056910483) (lf 115459056910483)) (node (lf 3825639465) (lf 7305757406889440149516) (lf 3825639465) (lf 3825639465)) (node (lf 1008927827197329564) (lf 127557308317776) (lf 1008927827197329564) (lf 1008927827197329564)) (lf 139104127525053)) (node (node (lf 6241624093) (lf 102266124582956) (lf 6241624093) (lf 6241624093)) (node (lf 4228341807) (lf 130851414065166) (lf 4228341807) (lf 4228341807)) (node (lf 59930162520133) (lf 130855172161606) (lf 59930162520133) (lf 59930162520133)) (lf 3227925)) (node (node (lf 864779649745649816) (lf 9371954881531346681884) (lf 864779649745649816) (lf 864779649745649816)) (node (lf 128107132035271) (lf 122056126218266) (lf 128107132035271) (lf 128107132035271)) (lf 15638012073) (lf 3375445))) (node (node (node (lf 13356032135) (lf 15033983072) (lf 13356032135) (lf 13356032135)) (node (lf 15906218125) (lf 8191246156226359771144) (lf 15906218125) (lf 15906218125)) (node (lf 1761367) (lf 8560226089090658467876) (lf 1761367) (lf 1761367)) (lf 16980582645)) (node (node (lf 10268893319) (lf 125357748936804) (lf 10268893319) (lf 10268893319)) (node (lf 1414197357364871227) (lf 8781541968785162420236) (lf 1414197357364871227) (lf 1414197357364871227)) (node (lf 140202833862871) (lf 129757271130206) (lf 140202833862871) (lf 140202833862871)) (lf 70927023841401)) (node (node (lf 990895282853224588) (lf 125357211287616) (lf 990895282853224588) (lf 990895282853224588)) (node (lf 11806492703664705601568) (lf 8560280120191559106574) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 128108474179749) (lf 140751448047696) (lf 128108474179749) (lf 128108474179749)) (lf 3260709)) (node (node (lf 55528894341157) (lf 1026930677746794540) (lf 55528894341157) (lf 55528894341157)) (node (lf 876635) (lf 7231862355198526914592) (lf 876635) (lf 876635)) (lf 68726792429613) (lf 3277151)))) (node (node (node (node (lf 1204359) (lf 3260783) (lf 1204359) (lf 1204359)) (node (lf 6912532515) (lf 9371972933313251541088) (lf 6912532515) (lf 6912532515)) (node (lf 6375989263) (lf 8117450185926272122912) (lf 6375989263) (lf 6375989263)) (lf 13503584176538181550126)) (node (node (lf 1269899) (lf 954870334661230632) (lf 1269899) (lf 1269899)) (node (lf 1417385) (lf 84671790792716) (lf 1417385) (lf 1417385)) (node (lf 16846135515) (lf 107764756545596) (lf 16846135515) (lf 16846135515)) (lf 8389615707)) (node (node (lf 85232590957988797898440714) (lf 1144050657881211000) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (node (lf 35738221977629) (lf 9445804899425009385484) (lf 35738221977629) (lf 35738221977629)) (node (lf 53332555735073) (lf 8781641074365243818044) (lf 53332555735073) (lf 53332555735073)) (lf 17249050817)) (node (node (lf 87421577519247) (lf 136354877866086) (lf 87421577519247) (lf 87421577519247)) (node (lf 1859779) (lf 8781388854094412939290) (lf 1859779) (lf 1859779)) (node (lf 131407277777095) (lf 8781695135152958406748) (lf 131407277777095) (lf 131407277777095)) (lf 3309885))) (node (node (node (lf 4630618117) (lf 3539321) (lf 4630618117) (lf 4630618117)) (node (lf 10920940896786378440740) (lf 87970057289736) (lf 10920940896786378440740) (lf 10920940896786378440740)) (node (lf 184724396580942) (lf 9445804910420125663264) (lf 184724396580942) (lf 184724396580942)) (lf 2105583)) (node (node (lf 9961593105864873598986) (lf 1116999921649516590) (lf 9961593105864873598986) (lf 9961593105864873598986)) (node (lf 134152768102564) (lf 8560027917512914272268) (lf 134152768102564) (lf 134152768102564)) (node (lf 12839492372788973043740) (lf 140750642741316) (lf 12839492372788973043740) (lf 12839492372788973043740)) (lf 70926889492541)) (node (node (lf 4093878299) (lf 105563585773596) (lf 4093878299) (lf 4093878299)) (node (lf 103915996946589) (lf 8560027918612425900046) (lf 103915996946589) (lf 103915996946589)) (node (lf 6778806307) (lf 9445723865418042146884) (lf 6778806307) (lf 6778806307)) (lf 3195149)) (node (node (lf 53330676293661) (lf 7084360458003596869660) (lf 53330676293661) (lf 53330676293661)) (node (lf 12027664488512300269574) (lf 107762474844186) (lf 12027664488512300269574) (lf 12027664488512300269574)) (lf 128108608659625) (lf 3293511))) (node (node (node (lf 1543626759) (lf 13087703092) (lf 1543626759) (lf 1543626759)) (node (lf 8560118005452542083208) (lf 127552476479496) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 64327672045637) (lf 107763145932836) (lf 64327672045637) (lf 64327672045637)) (lf 2056419)) (node (node (lf 5704687641) (lf 109964250579008) (lf 5704687641) (lf 5704687641)) (node (lf 3825541145) (lf 8781496932788888633356) (lf 3825541145) (lf 3825541145)) (node (lf 1826911) (lf 1802332) (lf 1826911) (lf 1826911)) (lf 9335178535360133824700)) (node (node (lf 121506840682651) (lf 136350985551916) (lf 121506840682651) (lf 121506840682651)) (node (lf 8523341871) (lf 107761669537806) (lf 8523341871) (lf 8523341871)) (node (lf 59930430971941) (lf 8707854103567829532742) (lf 59930430971941) (lf 59930430971941)) (lf 3162395)) (node (node (lf 1008911880453079192) (lf 1117002670025932840) (lf 1008911880453079192) (lf 1008911880453079192)) (node (lf 114912455598217) (lf 140747824168986) (lf 114912455598217) (lf 114912455598217)) (lf 7449976939) (lf 3424599))) (node (node (node (lf 9740061028098481635332) (lf 16644595832) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 130304812884109) (lf 127552476479496) (lf 130304812884109) (lf 130304812884109)) (node (lf 122060220809414) (lf 127554355527716) (lf 122060220809414) (lf 122060220809414)) (lf 16980549861)) (node (node (lf 14429708439) (lf 1135023667417153620) (lf 14429708439) (lf 14429708439)) (node (lf 137451705696443) (lf 122055186694156) (lf 137451705696443) (lf 137451705696443)) (node (lf 140202699612319) (lf 130857453863016) (lf 140202699612319) (lf 140202699612319)) (lf 70927023808577)) (node (node (lf 18144022421519) (lf 14228717652) (lf 18144022421519) (lf 18144022421519)) (node (lf 12953559225) (lf 8781650056275731136526) (lf 12953559225) (lf 12953559225)) (node (lf 134705543946405) (lf 129757136912476) (lf 134705543946405) (lf 134705543946405)) (lf 3424553)) (node (node (lf 88255274414894044227608580) (lf 9298185928430976794668) (lf 88255274414894044227608580) (lf 88255274414894044227608580)) (node (lf 1925327) (lf 8781388857392947822624) (lf 1925327) (lf 1925327)) (lf 13429788191944845590572) (lf 3391845))))))
set_option maxRecDepth 524288 in
private def p24568 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x35e277bc3fd09ad3bd61448e129de70a2416948238ff2208a778c56b0aea1992777c39907da0ed230ec6e50c3938d6218849b0a5238d2776c3891dcd3bae01f82670ace1caa774c0970e6a1d2c03d80bb020205e40ec4ee780d23b9a76fc0951dbd3b9e03582d29d0f026c7434ee58bbe1872771ce7f00f6374e16f8dd29dc338042fd4ea3813605a47514edd807e3b7276fc0331db91cee3d1873a9dbb3b7421e4e098136382276ec7cd0e7e028a76dc2671881024e12d809181220054049428f8d8612f210bc05d1cfd083e10b801b041d032604e8071051e032276cc19f05a535e624e86649a9b353420b84191af1097612e82d29daf0ab4075479b858e1eac3cd476190861d821d9c39907651fee04e84a703461fea76ac7350e7f210c39f4ed3873201441da4d0f9a161af46874ed191ca23bc37e88ea8fdb1fb441087b29d9f126c26b47fb8ff604aa766c6b10ddd3b2e1b383009d931b046774ec792fa25d437e8978900f20ec4034ec5889a1992415c82b0cad3b0e01082108ff7007c06347698ff61da2760c03f0aba1caa734c0f51cd13afe3f487cc9023204442187cc8eab1cd4041c8430ea90206041800101013ad61cc8eb509a93af623584691a9d3ad623584691d693aee28180ff09051d5e41987568ebf1d7c42087ac8fbf20ec3ef476b8ebe21043b54e578936395a75cc067008e023275bc1c70faa1dc63d187709d6b102c6a7c5ed0bd61992065c09d019535367598d4f083a3532759c41308223592758c0d101c53abe24d8e931c521422756c52f08893aae015840a9d530d9c753c6ad05fd3a961cf86649d47011c0574e438a2612f21fac3f507e2390a750c0671be53a7e35a82fe8e8f1e8c3a3481787ea0fc409b88168edf20843b74e9d8a46333a3f4c8430fd11e5e3cb82c69d37104c6ab4e89813a3a2400a80c69d33378c25e4e9789361422749c49b0dd23a4a74ac49b1d27149c2844e918d021b6a747c15109793a361cc804f0aee0ed2745c09d00ce031a744c09d1d0f05a40574e8580660292741c3f31cf5203640683a69d0305ac0f04e7f806601f23b1c8210ec539f603683d5079538fe2af8c5e902f203c40b88410ff21d7c3a28e3e9cf739d40524e7984da0a9273bc5fd0fdf142c3f74e759b8217f2739cd7b0a3e30a2738c4131b1139be2cf83d3079539b628e8d349c6b066c28240b5807e38d2012c025003202d2735c0950076051c0514e69811a022c177810c9ccf06540cc82d29ccb08746d54e638a3e1102730c03b015237042fd450b8ff2205a283c50b07fa141a72fc3ff080e141272ec0fd090138861b48e209cb70b9c15e47498e9221043994e59859a0b240d84e578a5213623e4c7c907f139563d787cc9ca700fc728c0a51c9f10ec726c7470f461f52725c36705f91cde419873690930bb42e9869a906b20d44244e4990862042723c5d505e21a52722c497030a0472721c0d10239390671980a49c7f028c001811c8f5f210c3d74e3d823a38ee6e2873c9c6b38d405145d98bb211d271cc0ff1c6f11342414e35874a38ce3a387a30f6d212e3de88330e991e76425879c8b8b173471342238b8a088c2d34e318ba21a52717c2f10cee175434a4dd3847e0b1c6e9877c9c57055c550479386d238aa397c72f0f2538b635386ea8fb3211c3ec4835909620d2121c2e104851e0641387809c57027c35983049073183436e47a78f4e20ec41c4e298d4e1b6a121c24305c71a443c08827107906b617182bc835306a416781ac952b050454a476d83861cfc421876c9c4f19fc30485811c4b197c36c47a98e5e1ea2404c827101120a633e82e90d291cc639888290cad388e2a385a68f1f211c3c74e218d661bba3cac7310f2a0b1a3bfc7a710761dfa70fc22b0c4a16a270ec6770d29386e35986648d430d5c35082f69b6f1acc6db4e1983e608fa70bc6a70dd9384670880e49c2b03cc0874e1383d208ba708c7b30eb320843ac4e0f889a11ca370c4a102551b7637086590db9383607c8e0b889a12022c5c65f0b05153e34086de844f089c2a785a48b0b196433084708227161432d858a8217044c166810a9c1305a402780ae9c0f01346f4411182220674169480d8f6a16dc396c72d101902c604d827d009a02c2702cde51c07379c700c8130f6320cc3d84dff85da1a6a6fec04f07690f2e1cd83ca9bf7026c02780b088eb0bc434d446f88de197423a4df984de02c23c4c8270f1137de11185a89beb0bcc34d4df3813a03226f8c22b1bdf151c2d24ded8cf21a4a6f5c09d018e0324046808b01fe0dac1778db89bd3026c0584de78726157401c83a68e5702943a0872b0f620e9a6f2c55d0bf5378e41087ec9bc30e4c2b38045074d377e01b823b00f91de63da87f90ef1377636986649bb7129c20540a5812a02926ecc05d00f902f604b80bc9baf096c0464dd588f6195c3ee884710551ee642087b89ba7212c3ca4dd184a202326e7c0630179373612b808c8e270dbc35387129b971cf46e4c8410e91371e08382d29b8b21043af4dc38ec2210c3a54dc1902e1fe43a24dbf884e03226dec55f0bf536ee223847a8e2713ec38986ee9b73088c1694db786d20c121a9c3690d660c020ddc35303760de2318c6311b6b08ac2d54db3844616926d8c2d503ee0c741574daf80ea0f3a6d6c2d506120dd26d5c53d0b31) (q (ReplayFast.packedGroup 6 0x10a47064fd988520f2a7ebc3ed10410c06356830083f71de40fd4fd58fe23f4e0d280c69fa301142b383a89f9f018c20d80ba8f331ef43cc4ea9825e3aa40954841885a01b41e5884107913f360b180ae9f5f11847a887ed1f5d3eb67d686e09f971f143f34fc79f8e03927e4c4d909ae1a0435486649f8f002403d4fc588b20e927d1c0d11f453d460218f509f8709dc6f44fc18b0a17ba74fc3990136068c25380c70196102c00f828b1d3e04c22bcc56d0af219927dfc05d006a3bb47998f8a87eb015c1fa4fbd806a015c7c587350e661d846e483f49eb31d847ac4e699cd2022a7ddc74701513ee607f848484bb177c2fd424d849a09727dbc73f1cd53bce20e87268fe3031c7798df28ebb1d743f84fb580ce3b8a7d9c1a5034e0b4a779c36b1de53ec602480671ba13ebe28a8f409f5b06842058e9f025d3eae24d84d49f531cd439f8eb29f4f11f422b4fa5859206aa7d1c17d092e047276ac1471daa3e2a776c4191dd93b660d08ed89f431e6c3f1847b1b76123425d476b8ed6070a3a7c49102f61d3c08e46e98a1a1414374853a9f3f1e6c3f14f9d80ee0b4a7ccc41f1f310fd60bd83f501753e6e06880e49f33060c05d4f9780c6106c0bd81371f2b02ec6e580a29bb7179404f8dda9f27136c754812e9f2308ec6ec4f8f80ae01ea7c6c03f0aba3df67be80a29f17040c03d4dad885636b27c4c047015d3e1e13e804d01593e1613b80b29f0738cc77f4f818eb21d0a2d0c5a107993da633e8f6884af012412b4f7f883e061405f4e8b833610c47454eaf88663aba1dec4190b220ef27bece33074d3dee2f485e70cc93de634382c09eef034409e88269eeb0834108857b05793dce025857d04e209441dc820f04221a24010808902120af26eec40b09b217a46ee4f719af219942f4840a9edf0e642054f6d8b4a3dae33184809e73106479c4f5b883e3d6a7b4c2e90d2d3d9e01482109ecb15f47694f6384c202927b0c4a90cc93d7e09e8f209dab3b540514f5d82aa118405a4f5b830a02ea7acc7f509dd3d5e23080e49e57012c7954f5580ce07240cc81951ea735340444f5188c20e927a7c2771bf53d3639e80a89e930b7c7a44f4b80a215f41dc46b386d21acc3794f4990120b1a7a3c0c700de0b4a7a2c76307f13d0e32283e49e83122c25d4dc78212371a79fc7b70e8e028a79cc5631e713cf63dc87ac9e77158c1d34f39874e16443d687b907813cde3dd873f01453cd622c80e49e671ee43994f318c1e134c1dc4f179e2e3c92797c04d04de02b212bc25701113c1e0218f069e5b114406b4f2b87aa3ca6036808a9e4f1ba42814f2581a2050408e4ecb8d6e3b2a791cdc901751d3e3b1874f01753c86068811c9e3f06440978f1d85fe3a9c3308f1b8cb23c6623984da8beb118402185f50be612fc3f68efe9e2f1d7c77f4f158b3e0f1a789c7ad09221c9a6edc42f1bb53c461d98f0f8d0a160a786cdc301813c2e77d83a69e133b9c0444f078bf6380477f4f058eba2062781c04f015d3c060aa80a6897b0fdc25e457f8ae215fc3324eff88c20ea277ec1071a99047e24880d1023d3bb62c883c09dd7186c41187be9dc7012412880889d830df47764eb38066028a757c28d1be53a4e24b88329cdf015c05d4e61851a10cc0654e5d80ae02f2722c42d00e6033271ec6b306d20bfa6fcc185104e37ae00480ba9b5b167c1e547c380e61f0a6a6c24b04b20b4a427c42d00e6031a423c0331dc520361c9880c908710bc757411181ea0442420c0671bd502d604a80b490770254730472b807e1caa419c03b1c7920c62078ede905f103c21e482d87263b02415c3931dd5209e04c8e4490371a242394801813637e21d2c39307490ea61c983a887470e4c1d143a787260e9a08fc099023d0ef61ca83bc87830e541e0411d8132047205fc097017d02e604b80b88183025c06040bb812e02ea1dfc395077d0d461a88dac8147025405140a7812a029a054c09501511ffe3ff8d4c8ff710c43fd47ff881e3aca3e1c42b1cdd1eae2178e928f071eac3c147a390761f0a3cbc83b0f2d1e863d187a08ef71e8c3bd47658f461d923aec7a30eb91d463d187508ee7210c3b940139086004a3bac8430ee9079e41381e68ffb209c40047f9908e20aa24cc84709311fce42387fe8fcb1fe4427479f8ff21e7a394c8330e511ef641987bc8a8b21042a2472790821c9a392c8410e491f1e420881a8f8b21043f946579062195a3e1c82d0cad1f0641786568a8b1ff42a244998fca12621fcc7c707f11e663e283f88ee71f0c1fc47278f820fe2163c799058d079e3b981e680271c9c00947298e52004a392c725002538c60ad80ae9b9f106c04b8dce9093012c1da47218e4221226d8c4551cb90bc61788e308dc3027c370412d813e04b2094c09f025104be04f812e8263027c09843cf87360f3a1e3c39b078d031604e80c4819b02740664daf873636ba095c09f0255115e1ce84568167026c05940ad813602b233ac6751b610f361cd83cc87930e6c1e44551873e15421d8c39907610ee61cc83b8876f0e641db43b587320ed2063c09d018d36fe04e8dbe815f026c0574ef987323be2064c433019138be2138e8a9bfb1c647174821873237f240fc45909ad1fde40f88210fed38f604a813d01a238f40544efb8f5e1cd277cc05108d615fc1dc4d79893e) (ReplayFast.packedGroup 6 0x3acc05d807b026644760bc810103b5446e0648fe6a2331b944c4511785e63872761c0151d854456010822707953e4601b8f90a227106486d4eeb88323bac86d40bd884202f2888c42307b201b41e5510f8a8e168a03fc07f0eaa038a886c1010a1e077a885c41500ae10f4884cffd00f9441e21e8ffd1cfd085e4178ffd042d441600a8de8a207019c6df4f33808e37a26ecc05d1bb23ccc776424b80ce09641258e6701893a061c18e80a203059c13980ac831b058c7c440d381a6063409550ff85ca0ae287ec167015915ee12481e9041915be2bd856f0cc9187e7279044819b10b43e987cb10461f1427884ed02f211dc06683cf0502163430f50fb839a213a87cc511082210fa1dbc04b076d43de1f7842307d543d636185df1ce943ce2098f511caa40ba878c2e7021d166e29e859aa1df06047374fe180721f343e587cf0f5e1ee439b8fe1074d43b6209843e9d57027c25582fb1d55416e20d905aa1d7422c84950e984fe02ca873c0671cd238ba872c49102760472147c1510a2a122c14750e3902217ea870c0390749437e01f83a4a0f30f84424505b8f723724031905b017611dc83c50dd880e181426d50db80ba0f0286cc5250889207e099881ea1af379c2ae90d58f6a142c2fc50d381fe1202868c3d10765433e0cd884ea19b09846f44ff98936149c7fc50cb81e236ea347c2d90d1d3e7601990c08b4301dc2d0407580ea3e72726c03b0146393441750c982c64092863c0571da9306e0a98147183543160a18df8a187013c1dc50c180ae105480ed01d00f542fe0bd8bdaa17b016c3ca50bb88320efa171c2e3047d3d8e39f8f62a173393c05150b7855a269a3a4c057082a39bc3a4909ca16b01cc21683c89e2b10ac78a438f85d60e3a859c0f909053aae755812e933f16d42d8899ea16300a410950af8a3210ea856c04b077142ae20d905a8e4b017439250a9882a10ea853c1851cdd42960a980a28d971b4c3658d94a14705a40594fd9899a1a0436c4b8389f60dbc3784b3f97062cdc59f855d16812e0e7ec85630ace2e0a7eccb630abe2d824f5c16d015927962418fd90901021e04385d707d926e62bf89b780a20ee2194c32306520c5c50349b5936e0c4c4da830913710c4e4db830d062627924f4c26913d5278e1348ca8936f26dc4f1831f13d142860b5834c93d7098c62849e7a14227cc4f3830913d5428685089e9062a2792850c30f0642278a785c0391e164272079c0f701e600ba84fce550875427601c807aa137105405e509982d61b4426e4df99b8a372420f8df8a12f1cfc84ac7cd0879424e2ae83a68ef30e9c3bc81fe9efb00fc7be509180c640ea847c2130cb60af258cc689057d2afe07d802e93b32afc2b38b188173015c05c49c989c236ea060c063083603024e1c9d913860c544e4508d882a10f2845ce550879422621e80432081390601f8e410749421e02b807c814f050c053508580ea0f2a841c057207542066e18826a0ff20b46b8507d8bbe104c3934f2380ae3c8c39e507b82f211dc279507982f2141283bd00320eb1f34839c7af1ea141c624584110ee541be7268752a0db018c1e04fbd826a3ef2835c03f203d41a66f184c0a0cf011c7e15065884e1112831c6e509e141860b6905f84e602ca412c747104939d673a80a8a0bb057c370505b80c60efa82cc04b07aa210282bc11f01d60c5425f50558d8612fa792c4911e49414e3f684bea0a30f64222504f874a41363f684baa097063c71750498512371a78fcf1f0255411e019884780ae397405d8e7f00f60d74077821b108d411601d81550145410e02e83bea08339541d24753807e028a1fac103026a034407287531b9237141fa47c18f021f023bfc20d0422172441446258c4a1aae11585a4844b00bc11282d286f31dfc1bc46a98d521aac205503f802a008410a4291852237060cc80ca9b5b0f6c0368dac943705a426b4a19807a157c6e0472b87261caa4efc66f0d212776039842d1be51c46388836d0c4e385a3d3c66d0dfe1e9c34749db9432277c4ee85af13b5286650c85b50b66285a50cca1b0b62286281ec7cf087940ee20a843d0ea202f2721c48b1c8540e624d842f08153bbe0288eeea06f104c21e4799872a1e6281ac05d206740c477645b78b6e1cb43df50319fee20ba817c51d087140b635c84d4896312c42fc502b89ae137424486b90e4e203c2fe4801809a2002403c8070fbe166432a847aa0530ffc72f850306de1bb27c9cf930255409e0af90258942135a3d3c7a706e9408e2938f269f1700d47c55021a042393480150218066407e0a780a2a03b3ff421d501b82d23e12793c42f1e4d40667918732a023057c80850178862066c06350158cc617ba809c38d2023064c0ee500f8bd2179c235900d88d21992805c415200e10ea3a8c7510fa9402639387caa00f1f2c6e48e6ea00b05ec05d50038a3e10ea3bdc77b10311e6677685df0f3140063e584389fff00dc7c8882f1ffb1cec3ea4fe19fc20f027fdc05d1dab00cc76a4ff98d9a1352777c57d1ddd3fde3de87ce9feb39340514ff38a161f4c21e4dc18bf637040524ff180663fbe4178fed9c9a02927f5c4910ee53fa60cd8e609fcf39841468e670712093c1524fe5807602927f1c0351fc316c46ec4fdf8736152c2a3802f079a0f2c2148db09fbb107c0c180be9fb7))) (q (q (ReplayFast.packedGroup 6 0x1044875523188c2309a917cc270d86305a909cc4d18a62e442089212a45b07ac2a8522580ba4892915c02d03d6102c35485eea43f026490f52298bbe17f2913c8091079489641792238f9e1cdc7c552218bbe336a90fc49120f948763da82578a161802045c08b04ae0f9284fd09f1bc1486e2c88c04a433159c90752179ea231ea126c24d0111485602190ea9cab20bc72a8f5ca427177c8ee52118f723bb2907c5df1dc1483628c8e729eaf04ec01c810301a23d5a7b0c43103463d84098520b9b6200ba790c1351e411e863d08818a41341f43e55207a3ba1f2a902c50b0bfd39de14786c31ced480e250812ca3bb02648ee52019f92102a8ffc1e3042147f687190aea3f7019c03983ea9ecf00647b351f9980e33540948cd2a3ef02741cd8073109e27742058df109fa0f3a6dacdb507ae16928fac263188d3f4e0378fd2a3e70e6c1f4886ca3e30e0c1a751ef85a201c43f851ed8516032a86ec073109e06543f8504da1ba183a60cc15502a6306278dc461209a3d42753c18f0942057c370812d003e03548f582ff1d4e3c6a719c0a91c660e926dccdb918a547ae1458199018947a60428090a3cf3d443af8f249fdb104c2088d9899e733cc28b8cea9e030e0c1c68d1c9b73098c6564a77881e104453b4c3f9e023d4261cc03f18473fb421e4abf8826103c6114841987e145c61c42599ea2309a042c9dd0516213c216806704b2210404283cb079203fc6dc484184b2096c4ee828b0512213c216839b22c6019c42091af079e089c55f51e587ca02328f1cc150a2e30328f0c40f1fc301747f051dfa33642ba8eec4970e4d40fe107903f053637ca8edc1031f16002407151d980ba3bb28dfc24f237d3f5621880671fa9475e28f851919d54756063819f0fe1474e21881a3018d47460af818f0dc23d8600f80c684ab095404444ab89563d828e7c3a5239b395422051cb880e183a8e4c7cd21f1471e1f783caa38b10c40cd80caa387164477551c1803a00b410651bf8562083a8decf7b0c1d46ee1ff860ea3731b9c22051b78cb2197c2c351b580e6213c8d783ce9e8f399c7a351b3a35e0f3c1f551b18bce16928d7c0ff05a546b61a48123069d46ae2b19196a3531b5c0b58e56a34f1f1c3e5461d883a187255fc067013a35340428abea2bf00fc8cd882ea1eb03d408641fb808a07ea852c26921e91e9e16e87a68e9f04ec3a74f1780863c5a194ce2d22bd0c4e1948312a133103c8014a1984ce2862817c413205d3ce60228f389d3f10c474f45f587ee17d26ebc3e31bad41b602190a487eb00d41fa40a784d2029a76dc2691db53d760228f3a9dff00dc79d454587263d721cbc3970a890e3e0218efe86c30d841c7457b809215ea352c41b20d90d6e1ad86a4a0a3108c82849df8a62426216cc2d913bd0a462198290823f050408f4e658b623992770cee1074d469602783b296330b9c58c42f18cf20bc28d1c3a7134b3954846497d934625f438289a4a343466c21e4dcd809237328cfc39b0815467603683d91ba1466e72a83a6a33312840af84d89dfb1b5c77e5197874e465672a903689df122c27751938bbe186a254c4a90901185630a84f0a0c7144c83151538092454a8c8c42307b23ab22dfc5470b7e36ca86fc49b0a52135a7c1c03f1f06411240fd0df103e1d4a8c7c393016946362308fd0a317013c056518987aa21228c3c3df1091436e24f8578a13b017484e4faf881e436a77ec4a102ca136a094c14b1f5d01ae0ae82f9032204a2034c06901163bf4046406980d601a46e38d4d012146160c984a72307057409551818b22186a6e8c0491ba13c067198f008d2f0bcc34b517f8f5e20728bec591101945ee02583e11bad45e621183c8a2ef10a4205517582560ff40634ee980ae3ba28b9c4c5081542be20890ae908b015c7cc46c58e6221143624ea5873a3a927d6c019003a3eb27d1c1351f4509f613e860e9f3704d47cd51718cf61a4a8b7c5771da545b602583d5076545ae11d80372215401e20a900720053b2e0938eca83f707ec1d35169882a400a8b3c41f017545960338e2f00960f7c83281d101153bce2458ef2a2c7019c757512f884a44ba1c7c1cf071d458607c810ca2bf1bc47108363069945763448e5aa2b7099c67251598baa11d215dc6830575455e1338c468d1f19bc3475155804e005c8a9c2510421454633b8692a29f0d941824f239e463aca7dbc6d109b11b9e7db87cc8d4b1a94373514d83062f5a7d4c03300ae3ea403e514b8d12383a34cc67d0d310de616d8379047d1a661748698a2930ba433e82baa28f1e5c3c38286835b1a240d65143a28645165c78145184d450e09b814f17a945060a68b8ea27f04f40a38b8ea27b04f45d5513b8cc21bb289cd139165a05f45b65139830a05ec61450b387360e74859487390ee21cc017513780920ac412a820ca26b058c05646d58daa199285ec49b084a44d202cc059217944d62928508a14f107c8534eb782063ada899c04d04f237a2898cffd0881442602e9108a25f14b42225109a21220ba744c43103363a22896c2e70571033603987d3019a208c1fb8618a25701b4046512980c63bb2893c0671f12072406251258cc219642395123880a00ba890c28d13b94026804843880bf017c0bf80baa033406403d511f80ae00cc21e87cd0f961f3c39f8dc90e6e) (ReplayFast.packedGroup 6 0x14bc26c44b780c2076c94184b71685266e35c89ef23e21c1441489fc92ef180435c86bd027a33c4297927b176512de25b83831db512de25b8eda8d4704cc7c644b7896e1a8c13389770c82311a4bbcf7d026617c41d08113130600fc1d387b50a1637444bb8c9d0a8a04f42ef8c8f174217e429786b924f525de6e88977088626440f087070e12267488b899a9ba317c432940b980ae3e3c73f81010462075c05c82a49b9b015c80c4b438e5617d62b385f48da3110c32946a384ce17d62ae8c4e8be717d42fc459b8bbe17e224cc50f03c1112604a8293a41240da08cc335025d02f628790a880c3193c6e88267169a02f45a1826700c2311c84687cd0f5e485a030c25b04d2099c13085ad007e02541c984af18b20e0c152863b0502311c20a908d017e40ec3e687d300c2018c39f87af1046028c1d383a50be61dcc22481191906464c772859b100a1a8c2748498817b02f436840bf882a42343a880be817b076c674863b017a339c66890f319bd02f61298dd104c22d348aa8383054a0a0402492870c7617c401f82930aa6172c1d38dcd0f5a1ec402a8dc90f9e423405e8d74a2ab09a4651502b9bc231ca6e9c285050603bc6e94dd18c9e37427e2c6bd1949204e01f80950726177c2fe8e75102604cc3d88fc520550a4e1368383054a05ac8a99155041e07ac0f482b705260dac1b28d7903ba0d3429484352455488624d905a9ba337445a6521d8bbe2d2a6e8c03f1ba139767b482129ba31c8c6684c8984d22d125c2c567243a37825a5c6bf02a639d25a1cc4704ce2d0c52146d18da22d346688a591687105413385ad17092cf601f87229673159c3954b198d7e09b468946d18da23342534c38304da397414082a493bf1afc0a18e748f271f3472492288da300fc391863b24c62dca258c06d1ba1076e328864d0c7e076c25886d104ce09a4623803f012a0e4c20a908d21d61f343e58c5b19321cfc3d7907d01460e9422c84b513be3222368c03f096e13769348b4a8963076c31f864d0be200fc04a83a107262cfc1d387b50f5a1ec428587cf14d20984133826916862ce459a85df096243b42fc8b3d0a1e1ae4740816b09ba2c648f841db8c7e076c32686d10f263344128838d04c20a94140803f012a0e4c20a908d21d61f343e5873f0f5e372405183a7074a02fc09985f302f21dcc0ee84b50a6233b23c9c03f0e461e4c2ae8b4ba4423b823c9c03f1ae21c8e20a8c228da329a41308269169619340ed8251071a0a945a9855d009218fc01f809507420e4c84987b50f5a1ec428587cf168a4a3c1c685311d0205ac4ef86d1020e04240ee91f1069a1a6440d836b0e460e742288ee70f260892940c55d241d29a631f803f14d2157494244b7807e1054875882b18fd076e5a684b70c9a194466b8a57007e15741d387b70e761eb46e4805700f63e3408081330a8a015c31f8651071a076c2988d6c83b7076c0bc928101752d760f080f503b92a2e2ef8e0494d319345b74847905a2dba25bc64d007e12dc20a90eb108e29a4133928d149529a625b864d10562d72423c4b70c9a07bc31f884704d200fc20a90eb012a0e4c9468a8b14d2177c84687cd0e7e1ebc3b980a3074a12d422c89df15094a3601f841521d62e1684687cb0f9e372439b9046908f193425b863f03de00fc20a90eb014a1d0439b873d1b92105493b884715152d7601f80a50e821cdc39e8dc9082a43ac4238a5e896f193401f84b70c7e2e14134929321260e945ae845913bd12de326803f251a1ed43db87b10a161d1c3e780a316a62d3c2ae90eb08820fcc25b85f8a52746545ab52918f9e40da947d28f16ae12c62ef90ed096241f2947d03716f52e16416803f24ee2e12946c03f21262dba945c82b18914a262558130a083410421e528787b644aa942d20f16ad42960ac90a4a50720ac59d52818842336a8d3d0370826469a05cc179050202e293fc73f0f5e207a93ec073079138ce01f84d509b211640998e32a4f712840b284d89f5714947d55279827a028a93bc41318453d3609e92571e99491e033825500923a2c92352758a523a5a939cd8d0ac63202938c6d10a710a9e11882a7041d49be2ef8de4a40715748bec03f22f92ea666a9257175141560af9202843f1184245905483cf087c0f3526da4d21caa20bc41723b949ae1cf81eb005d49a62b3855d18ed12562f184950e4d499e33f8588a4cb104c8c952618e6e4982931c4131871498606e909ca4bf05ac26e525d8822369a7b1c03f22be20bc2a987cd1ec608425f6cbef0b222fb292dc523088149662b38f1789223c5a87ec04d21f945d692b87ac9c6345d47185257883a47723f7c7ef0c014956230897ea4a73d443f69250a2eb005400c818f02b645d2927cde10ace09949275251892211840a084baa0eb41d487c424d9b8e093287ec27921f9493e361921ca49b125c3b9881ca34f469c772524b8a3a110238ac7151c2d49260c7905ca48f02741cd842d13ba213c0cc8e67044a08ac6d883ce8117019c12a804901160224216884f049206647a342558092042412a524590221802921c4970f313ac609c8103055a3ac2920c3a71c0217fa91fc50f219148f62ef84190e4d37562ef84190ee5117e22f845b1ba948ee8458de0a47300e48754e638f9a398a91bcf5108c2052c834d0690f6548d635a8302a467)) (q (ReplayFast.packedGroup 6 0x6642ae83a70f6a142c30086bf174e1afc144828b195a3d1c1c1826d05622e720ccc24d19fd030e2ed81d300c2022c213824d007e177c907855d018627748e280cb031e066413681df0d7e42944ef8bcf17c2106440941df807e483c2ae85df07262ef20ccc06103a6176c061808b084e032c0cc8dbf00e200fc907855319223b0a061c03f241e15742a980610116109c126839303be0a641408c9d018e063c06186bf17cd327614d8ec28187177c0c7819501862ef48df87f083bf0a2c144842703be32461278f46977b34847a68bbc97cf177c9148e75101e1f1c30e813d17cd176e2ed8ce6974f36fc0658071195a32747334b9d8d721af41a7816b19e1176e5ce826903a601840458427007e0e4c2ef8c910aba0e9c2ed87b50f5a1ae435e88230f72329c6df91c5019601540c78eed174e495c6634ca7850218746538cc723b22972653d01700aa3bb46508cc5093605ac4ce4c9184d201840458427049a32446df80cb00e206646548f47193b093c4fc4c9184d20984030808b084e0934144828b19523d1c1c191bf0562154c2ed86b90d7a0d3c0b58cec973b018412690cf109e05e40c78b9d193a33fc67c8bb31bce125c3d68dc51ebd2e7603089dd0502213c0c790cf04d20984045824d007e02541d083930bbe2e742ae83a70bb61ed435c86bd104618746538ceb0a5e497c0b584d9089e206c8f84b9d99ea2ebc4bbc41d249a18720e9c1d3049a022c01f8b9d096e0e9c3da87b70a161d1c30080a90d7e25dc656499b8d7e1bd4656838313352e7601f8b198bea483a4cdc2991335137601f83930bbe483c2b3855d19223d345ce41d383a6099c01f84dd0aba0e9c3d684490f72290c8ec8c4489bb099c1268c4e83a7099c1268061219e27742248a43189a313c14085df0c3a45fc6f3408b9ba2074c126806107422c648b1808b007e137258cc24d03a637446ba806124da335c52b855d0192379c3da850b0c022c647f34dd183a6018413082671aea03247f38c469aeb093437a8dd098eb1f3c5d44a77a19e27741468cff246633e20e9c24d0dea01842f88d7500c209340e98e0118ea00fc541828d13ba471453b8c229c0300fc1d0807918720fbc74180a512b60a8439f89730f9a1c1c22041d380c2093463a86f50be2098413381d31aeb458c32941d387420fbc0e98a6301923f9c5214c9d93ba0a3453141d38dea194c1468e611d5e27748e28055193a145c2088981220e074c652c2310549327667a8cc7193347844174c8f885a47a408490dc98eb1bd412685f10c22194a045cfb101160f940839246972f1afc9144b398aba08c48be4a7d84da46fa171c2e105c527f641189ed8fa640da224c26718a50a5e1188216849b193c31d8ce7049a112403086bd0726176c2a98c7519c20a5c66845db807e0e9c700859a8893093403080b9089218ec2ed46a38ace49022edc6bd170a320a224c6bd007e02541c985df241e48a42b38e75101e142c09981451de61f4c53e902f0ff62e5a14bc48b0891093631d864f0499077e2139017033614b48e28fd3002a00840388ec30516084c169829705ce077a126c5db0dea018401f824d074e483c77087b107e61f3c3518b391b111a8e86786a2849b27f41298061074227b40338fb1011601248f581070b863bd41264b4b9c26371a4fdc06723d641224f6c06113fa154c63a85db191e1ffc4f68c391ae927b603089fd04a6176c2a983a118ea323c1f389ed13f21ffc01f85df18722d2a4fcc3831cf127b637a829905160a7410786f113da3da44fd86ff13f1323e030803f085a213c4ee819905320a247a391bf19ce177c93b8b4b9696344a63ac253202e471414c8ec293fb193c31d89fc96732ea46ba49fd8bb62ce401f920f0ace27f2351c6a319e12ce659c8c5294fb498c63a49fda4ee311a2edc64f0c76018413080b904a609a41d085db01160124083806723d6328c1c1824d05120a922edcce70172337c2ef825304d2098437a8061007e27f435187ff0bb60e9c3da87b110461f3c53e861d05020a941c18d131753145c21c4a7d887a35ba2edc26104d2094c4fe80610dea1a8c3ff83a107ce154c1078ec31ed247ac2ed86f10b1a44646b78d5314fa10f47fb8fae8d4714a435149fd8bbe018401f8393085a433c8e889fd0aa62d0e1d387ad0f624a445d449fd885a083c86e82b11945278e24b84488d47405c71a819b093610c48e2806f09061424145913a8be7108420f8d88896f159c2ae8c9887f31a1c72d43cd87f2378c25f41db812a125c7a28f76836301b41e640c18cc21b6205cc26718910186030882d13f902d661f8cec80c301840ed803f012a0e4c1348b4d017234744f1855d074e1ed43d687b10a161f3c8468d130be632942978641195a177c210859b0e4e1ae424484d5133a116409980b4817327f435181db096e2d344fe8b43007e15741d387b70e761eb43dc8dc90f6a208c285838304c202e406081b104a2467415286410502323c66791291a0d323e2ae8c8f0be633c2647c5df0842166c30d86bd0b2233120d8c55d14ca17cc52d40c1870614bc0d881dd0d7205e42cd864114c609448ce82a5199a0a040604b43807e15741d387b10f9e423466849fd80c2338a4f7cf131ea117ce35e81550be506c61c1852f03ba0d3493d83670a5e2d740ee8e570361204e2978812933b) (ReplayFast.packedGroup 6 0x2a02395c5251d9d1a660bd90e48b4f0ccc67244999816147460a41bda39a0e9a0dbc1b7037a37321f1c6d70c1d0e1e36b904c86670ccc1f1897286670f8c199803f04d20e1c24c87b70e8e39aa24cd09319510f8e3278498870f0ccc0308c0286671cb439583a10be201844cd838704da169c1998b431f6a3ec42a991bf07c643d471743e387420f921c3c72d0e5617d4199c72d007e0e1c199855310550cce4cd85a70d3209b4326825b00923ec41f18fb5070e019c3968061014246fc108820f1ece04340f582b701ea3f54063853907fa211c1a183331c664a240b84847828e24e2415c3a70f6e1d1c0a380a88d33193c34c83870e5a00fc415482d86fe43d2415c14701521d043d8902a8d330e1c4cd85a722c61cb401f882b014a49dc39f87cd24b61a647d883db0c9a3fbc6b54699a2c6320a2d3c72d133601e4945804904a209b4525882d0e56154c2b28211041e07a40f5884720fe46744a685a712ba1a6410e824312bd211e3968b3d14961cb44234a4ba51609b44cd825100921cb45a6872b0aa63b0c6eb8cd1167a1cb64cd80610be20e841308a4b0e5a3ec47da8a65220638bc1f18b3894cb266c52583a10be209843968a6500c23ec41f28b439f6a213c4ee8b3981ea0a2c086913705620dfc8df854b0b02196433f91ad060a0d22532c0611812299453bc1471ef929964cd826114961cb40308c091f620f6c8b180950aa646fc7ea87ff028e3b74668472d84ce01845f98a650c9e1cb2532c2671336292c8b18c5300c22fcc1bc8c469497018401f8a4b0aba0e9c3db87471cd6302252bc3d92255292e5258a558c9e338a527c64f189d292e1c38b4d19a2051c01f80a3147f1cfc3e6908c93372964126c99b0499278e3208c1293bf099c5f9499b9bce1edc3a38e6b070d1f062a6840a849b338c327824c865f1f0411f424d865e295c4cd8de70f6e1d1c1978e6b0499266e19784991ae10a9e08182a6865f12641978061007e297c84987b70e8e39ac51f432f89320cbc4b9c82d19c5204e73785b9837242a2197c49904c20cbc2dc8813007e051c0818e6b1efa1d042a987370eae0a9e04082a723b5204e030803f181e15746f390eb22be1eb41f88415082230146e28b29181a39140bc81a31ebe2e2a2dcc061007e0a04841881312e60a342dc837919fd25ce2dc8b529027303c594855d051a465c609432f89320cbc396c82b189e16e60a38f8c8b2f09b40b28f670dc1126624c8cd089bb0a3460944b78f9a1cfc759803f0f5e0e9493087ce89330e1c31d837919cd124e8ef8cf8870f018460443798dce40da197c82b00c22fca14bc4150f9a1f2c3e7873f1b921cdc7598e6f036a3e3a126c061180d077e35f8373065d074e3718ec70dfe1c044ca408b885a4372030c0610742093403381d30116277488181df04a201248f241df83be01841268067011603140c781792206074c8b1803f070e12dc1d38ee10f5a0fdc6e28f5f1765077e030824d00ce022c06281952206074c8f591630be209846a682a5071a194a045c061049a019c8f5828903be022c030824d22c6074c14b838d0512019c8f5803f053619441bc8387096e0e9c77087b70f620fcc3a387cf19b602a421c8dc7026612621bcce8b00ce00fc04a839304ce112476d8c4f188e177c8498dc708261eb4044872724260064244818f23050a5e01f8d07052e4a04680429784ce3152126c24d0c82093431f8061049a0a344ee808b052e29946678ff119b90a5e064826104ce3f9c62a424d852e1944126808b1a0d0a5e1268297011609343268d06849b00fc126928106f2338a1c3c72b007e49dc93443798c9e09349318cd0849b09341bc429794c60a5c66d43798116298c683864d052e194466d429799fe379c3d887cf00c200fc4178a7719990936134826704c2022c030803f012a0e4c2ef824d13ba47142cb8297084e36fc0658055031e0e1c3288d1d13f208c41bc855d24060e9c5e891751acd0e1e3288c9b192e31c45d0841d24850a5e030808b04c2099c134824d13ba165c1c3829709ba294452a8b3913f10a5e1348ca914be332466b829713f10e1e030824d13ba47143ff808b04c2099c13485970bbe17c401f809507260e1c2ae83a7189a1ed43d686530a161cb477984950e4e0e342cd8493054a08c440685b90b1e19a4362438798b631dc5258c6d19360e1c65291088b2f3c04152864d0c9e08c41298a4f18f2085c638424d8bbe022c030803f0502074c126859706f215741d387b51046204c20c918090271944667459780c2022c14081d3049a177c01f8393109e063c1bc855d074e1eb42cb841d23ba176e3288bb48b2f433c3288cfa86f31944680424d807e0e8412683e906f215741d387b51046137452a8a570b22499226ec03f0aba0e9c3d887cf0f5a1ee481b91d919810de62ef826904ce06cc6548a5f1a02335c6648387234e085c77589730b2e0d541bc424d8bbe00fc1c990cf109e063c126855d1685093666b8cf513c62eba0e9c08b01871934674408b81860184045806723d6440c14481d303bf371c7da41d38116018406191030502412c8b18e8b049a17c401f83a10726044c0e984dd096e0e9c3da87b70a161d1c0548133133618020e9c09504ce11246268b910bbe25da061c08b0c82030a0ccc3891e8d030e030808b084e00fc0e985db0186)))) (q (q (ReplayFast.packedGroup 6 0x197c7b843db99c23a4c5d542598996183a117c38d0a6207820fdc153027a2ee2084c6e5133102162d38085021209841d0822f003609443228fb505160a240339163013a0f94216884f01ea0b4c173820f1be2180c1e789bb23ee114c2404177807e1cfc3d780a3074e0e940998b3c810b05dc0fd80670862031c0d18085228600fc05187410f62191467184dd242d05de0fd80670862031c0d1810904c20214117828b0512006c1d09163013a0964322817683f707ec8fc81fb010a006c8b1920d07b6338c249880c87b70f6c3ff83858dce10ea0fdc38502120984117801b07421914145828922c60f940fd86470a710e16084808522c609666dc8379149504261c280670862031c0d18085045e126413a825902111266050814702de0a6449c4385810a00fc8b18cd1014a1cfc3e690af1ce2308a084c0a1228605c449c408580360e8404281090c8a0e14218825104c23ed48b18fd507ca0b9c107860323ed0e160848085074208bc00d826104a219147da828b0512019c8b1809d07ca0e6c216884f01ea06ac16982e7041e37c430183cf0952102a084c085180e2704130822f05160a2400d80a10742019c8b186470c8a042421880c703460e1424c914502e20e8429d846f2462273a1c2c0670862031c0d19163013a05de36b849b07ca0e6c20585e70bd2169418283cf09f211f426a84730d1246bc1bf83488213301c4e08261074205dc29c81fb093204220fdc84f085a31d40d582cd236a37c42d2854d07c505de6038abf1819042623792311315021600d83a1021202140fd410980360e8403381091f6a09c41c2864502ee207c1f2842d109e47548df82b105d618248d6417781420e8460c817708de1f021c2c3a1021219141388fb5003602741c284311fa6126c4ddc3e5021a0e6c173840b0c06083a1c2c1090c8a3ed4117828b00360e8404e83e5073610b442780f50356191c250853914ed04261c2810904b209d40338431018e068c40fc0a1074211bc8a181710f8348c44dd425980ce10c4063822f0512006c1d09163013a126c36b8e3309f219141f2839b079e46c42054109870a019c21880c7034608bc144801b007e02841d09163013a191412c816f0212126c1d2845909ae13e41f283cf07361f042d24385845e0a2c144801b22c6191440f82750c8e0e841f28539070a213c21686d718ea38cc0d58407059a0f8c6f891b4903f019c00d822f051619141d0881f018e05e412c80a1013a0f941cd89d5053a191c29c8a7709123b2c25081ab02de0b3415c89b510662e3253bc40b0c0a38ca4eac299045d207e1d0842d07c90e1661f8c0a84b300fc60c80a90e821ec412c422f80360e844ee81fb045e29dc13080671be610c41fe840d018a0ccc1528c11070a3ed417590f4870b0ccc04a89e913aa0e1421e8edd0f9a053c29c873f0f5e207c6774c0d980e303c6068bf29673208c30c4a77845e019c6f98431081a0ccc6168d731ca614646c3422f93ba006c1d08f4283f7096c1f241098f6e1d1c054813d02a62e3200dc1fb0036042414d822e941b31546238c5321e6312a4fdcf5d0f661ec46f187cf0872334c66a84611e81258e67f8d0121e633b2117c1fb0036092c084c26100ce47ac0489049016b019c06281cf0549006e0fd801b0536092a00dc1fb012227ec0fd8b39191e0244033808d003604248f58fb122c637cc06283fd03a2072405a8963045e371a4b1c3a1221e168c331865b057e11cc26b8c3f105a158c625482d941a27340708a12816b371c1d0822f0b46198c32d847309ae02d20fdcb391f62458c0fd8ce319a21374406ce6b0e7e1f3481b8c8289bb158c53b41fb967207ec7d88c07181e2fe401f91ab09b90d860fa8c7e83f72ce47d88333007e019c8b18df313ba10c40fd8261193a33441b082311bee20344b1898519c6124c64191970c2e154c4c486471c5a46ea249c03f2356158c249436180ce031404882a5105a191c1b0482d80ce0314048882d054907ee0338df308620ff42068ca503f631cc7208e5308b2143c28c8523241a13543668d8a98e7277459c8fb122c631cc118880d982600fc615880d17f131ce6528067018a277459c9163012203d408682cb05d60bcc2d482a50c16276c61541fb93ba2ce47d89163194e08c46398d710ac63d740fd87ad00161ee46608eed19b5329e6528067018a277459c9163012203d408682cb05d60bcc2d482a50c16276c6b84ca596723ec41998c9d8742044c9398982901b158c90d880c98eb1b5c93d4c0d9eba1ec460a8c751819326e1c286529923099c2ef883a8dab1b2436a4c799996099c62249d5a2ae33624e5c9cb13aa1bec4eb4c778cb617ba638c3fd1dee3a4426c49e99db627a2303c60709a931b602b8f8a93d327a46554c5b88c235fa602c0631e712f9e0c9852d03b92f3e42385250e7a1eb440f4119841e3d9c08c4bbd8596043a17cc24f048e0b4a0c8c19105f241525d3c17b1bd643925cec26319512e467a887b31bc61d6423091e701a249440bc910d01c92e2e59c8ce296ff01b41ec917896870e9c1d28b3d8aa611648264b398c8a169a532c54519bd292e8fa8d129383300c1318bf293370ab44e04229881e10ea112c22504520b4a4b9cb4504c62cca4afc1451bf1253687b919f07d50e1e13a8386908f109429292209057104c5bf472d8666) (q (ReplayFast.packedGroup 6 0x4a42fd87a1104a272450649f793ee37ea50bd0712391272602291ab105b006c52f47a1939220b43d0803700ba18447c58a170e6a1ccc83080830f723ebc65c8f031bf6058c13b8bed1d62348a416c3a1020620b24e4d03518fd1e4e1398dfa8bf7006c4cd8cd1139604a42fd92251392289420c8a5314b637ec13082730f262942512d06114be29442af826513db097428589ec93f71f3481b49c9a44a20922fdd22513f504a6668899b0bf627240948a17141b006c506801b13ed285e02e84191f161cdc3e7900319de3d3c65a4129942e33444e4899b0036289428f812924a6298452e8a3704ee44148e94a258bf6285c00d8a5a942f334402e84191f161cdc81e4a0d9bf629b24e4c99b19a217ec00d8a17244a28349128419072a006c512827302c237ec53789c90a3e4002512d2250bbe006c0b98a531bf63a7c1308a5b14a239dc52e47938a3e1b0c3c98438942f1064912907714b527de13b8a808bf717ec4fb801b0c8a2a022fdc9f71336272c668801b13f617ec506cf0314d917ee4cd8cd1139627dc4fd85df20c2006c0998163206e1f347248083148e010451d80d114a637ec13085fb0aa6430c65184591dad27ee00d90370f9a1ebc6f08a4693ef489466849cb9002266a4e4ca6f243e28e226ec2531d8613744e4432f85ae0cba4e4ca7d1db2165a4e2c6d702ed270e77c80510772154c2b885f91af240b24ddc3bb1ddd266e4cd89629367127486d499b98123fec56647f582fa3e8c24b87f48497052415682650d7e092a4b1c01b14b120ce2b983b08f4300dc3d0482d8776042c1f3892a904b006c523481986662b32071c33301c51fc602e879988321e623d0c23b1bb11b9e7dd88188c1b006c53645b79bce3cf48ec45838d7a166a1f1c09d1f9a12840b18fac877b164411d855f0b6e444a14ac27302c202ca125c1df0f42180210cc6c30981038e00d8a24816b1a0c160406781c6362200dca0d016a086400d8fb5020e491c033825523d60944024916322f6371c77a828903d2443c2d189f9211d086605a801b1f6a041c923806704aa47ac12880491b8e1fc4525842723c902d605a801b03f7200456640e59ef60f8a05acc0906f202d2071c6e7215d02d659e8cd122ca3272032c4971eb23d7a00dca0d00ce160c8f5801b008e0a5453b401b8b06019400d91651965019665280650b063a2c00d806718be012c4fd80e31be6031412581791eaa022408080b503a2098455d803b01ca2e6c068813d106602a42488741190e1d5c79a8ef681cb3a4c5cc40e380ce160c8f5896280cb20b40258ca7159a019c2c191eb13760104033858323d62e344fd859108323a2c8b18179032a3d546a68f530202371c0e781d104320a241528261133626cc0fd8bd701a204f4419882501520fdc3a2873d0e821cfc41187b90eae1f3430c83bd1dda0394071843906be01944e482a91f3d07ee1308e9317b6191c13a860d0de22f7c0fd8517139526ce04a859108320e542ef855f0bf63244407813d0f721f1c91e83bd0c32139c5eb499b9336336432382750c1a182c6fa82fd225a344c0a982ad138626cc2da89c49337157c648813d17a520b65c6858307760f94653801b00ce20b457189f7133603124fbc06723d60a246e3829b0121266e033858323d6006c0ca8d4d0122371c0e781c9051234c41528275225a327c0a9899a905b16441dd801b00ce458c2f88c710abe044c4fb8a17053e0a642d485a30122031416586630cb6072423982bf105927ee03391eb031e26ee06289638512371c14d80888b0732ac4fd8b3d20b2160c661495d844e07b47b583ce8b0732ac5c689631bf6329c4ae843105323a822a4c5490bde19642c1495d8b220eec6fd804700ce02744ae80c513760a7c044495d9bf609848b182890b5225724ddcf030732011c87a80f505960b240d5818d024200bc0f686630cb6152c23883b892c70eec6558b8d008e019c1f289631cd226ea655ccab003632746594cab99562b32660c523087d32ae6558ca5803632946594cab99a23024373882e994f2e346714ca5a0b2330a412c833027a0fdc412495d8532257264ec04b07be439a647c03d184531ce6218c7184ce2b22412c0a9104a186a627c8af03ea22ca61fc6610db530360208149055a038a603c7a103bd2eee1338c42973b00ec0208ab6971b019c8bd8b3d803632ca408c81104b92afe25983a2852b011c14a824a94ef02248249126949709447d8806709bb170c77a401b8036200426e8c48852b0a546f444dd89ba28368b18ce693f73ccc14c910293ab05cc29281aa939f10c47e949c1808a46aa4ddc04700ce213c1f28de9052a02324b1c06713ba03141f28e6889bb137400d8047219a203226ec4dd19c9207e8ca8de0901b011490c47f58ec21fd427847778eb21dda3e0cf5115f9006e00d8acc89bb006c254d0671599126609e8bba87b71924672401b8b4e192400d42b398e2449477b401b8036169a042cb9d189d006e66880850742006c32283e5085a458c0338e8b109e065486e838907b6191c8f589dd0512371c923818f02f212641598e8103c204cc2548bb323ce33c2254c413141a258c4fd8cf321e633a224ccca30927098c62443db810a0e8400d864507ca3a2c427818f02f20f6a159c275085a43741c4839b013a43ec29986d7214247c418282b30cc2) (ReplayFast.packedGroup 6 0x133c222452b880e143472f862f06da14ac3764e798d7a390a303d00f0c0e430a73bc6e51a3938060318e011dd9372e6e58f98979f126c5e74e75817637243e591689ce310543d687b11b921ee43e78fcf2156138c21d42bb993e0ccc5634205840a0aea733c6af0dd51b3624d86cd1ff2136422c8133231d394e15680049c8315fc4dc86650d12085271fc3d114e91b9e01f86e724dd2e460a08b90890b10540bd843d0ea23f3a0ffc84f018e01bc24241f9a2722e3c8a68b24800b07fc00281f89c77124404c87f09c7338fc697458b8cb2162a2a5c54b03d938ce331865f095912f63f48e49097938be290851b1af51a8e6f086a30f660fdc74c46a3808a1a8a712c39b0846102a70cc6510db91a6e328864f0d352e9e20a8ba722d114b62078507812a3b72282c4250a5a066c4e780cb0a0a141c2414e1380663cdc3524e0b80c61daa700cff72119370e7bb8dc3214d204640890ec9ad701746b54df99a9e11526dac6811c1d25a687f896894133d242cc45bda10e1cd43d78efe8a0f19842518cdd0a1114162828507094a3372172c21b1c310aee17282ba86f70b9416943778b7a37ba161c37b05860dda503ca071f8a346a503c6bf1d910cae1958319140d0c761858325063a2822046c06d07aa012c795808d1c1a16fc0d84cd9809633623b5cf990ea242ba047c04b07aa01b4047417d82fa1daa50dc2471de9105e1ca8416845708ac6da45438a52286a0f3c54303cd37c600a8fcc819b1074066407f806a01fa6f5c0351f8d37662038fc89baf1abc2054dd1831e213a50dc49b143535de20f80971b921c9c0068f988ed73e8c28c813502061daa6bac395247935be01f8fee974f1f345d387ca9adb10f47fe8f8e9ad7103c80e44e99092012c2a983b30bfe11642744d4d8cc6196c2384d2388460f447564d21a10a382a67dc1d903ba0bac0874cf3884e474255fc55d0bbe0e4c72487af0ee62afc2cd4b9180862e4230dc5910bbe106430d4cdd8c4e0db43764bbb8cfe38942c44ac18bea49ca3d3cae3177634c21aac3550f4d276656089d8875300fc79f83a899b72b04698855f156d2b062ae85631581189685a8073084e0f2c4278dbf01fe3dac312462d8c5a08ac1264cd9a3120f540368fdf15a1335e01d8f5f1c7649e23b6c1470eda39aa66ac1631e05334e0b182772315333e2a990c2843f055c10f4ccd84d232ae0a9883a994f129c04f839b22ed329613f89ea974f1d846e48ba6993b403c7b74c91885201b41e585bf01192fb61ef912e80ef005403b8def07692f4e1ef8bbc8ff705843fd4bbd884a43625c6c19320b92cf60b3905e9673026c8d28ad99d7a1152568d1891e1e45b254fc84f20ca13e485a49c7828a3aca4dfc033015126f60bd8fce897b12f42ff49b58b9237b2189c9b50626271c4de830b137d271e18e8311138d03de2898afc81eb03d407b80c695332b6c0a08a9894bf297c6c185111aed25ee37b897a94ef074c4cc4a5f8a26145c6b64a5d9b1635bc28e8d7a9497179c2a8412185a22ef207dc0fb02423cb251dcefb1eb928a624d8f271c721eaa22ac39920710dae6f9836b018d03f622a80fd01ad26ae02b9166935340c47d744b187aa12c24b3c03d04ce28641f98c22906701cc21683ca823b1d8408e47c182ce43a22f2c5e520711e960ad8f888ae715cc1e983b48d3f0fc480145658a3e010c83b846107e2413a2abc40f20ed0c564b3896d062a25ea274c3f7097d13760198c22836f10540198297147e10ec0db8eb286eb09cc0b9435f87a620ca16dc4a71ec10866039842d0736027410c42a78476020210cd27d222a482a071c1510431001e094800719a20de4577400799a2006c00383791451016e1e9916e80b307147b7400799a2016c1bc800700b20a9c071814b026a213c0d18aa0854f147c57e405986f2016420985df05b60a9a0e1c1c301ad0b6e01a81030a1e2c04427843d03461f343e78a9f1c92020c39b813501023f1c11d845913862aea02cc059054f038c09a884f03462a7a02cc5230c9a2c1a003ccd100b60de4153884f21da1f3c39b87cb085a027402c8f8b1ede001c006848920f90166039842d0be2184402c83cf01fe071624086612029016615390ed0f9e1cdc08180810faa1dc40bc81c505b61f2c7c58007001a41f43e988230b1a016457f40e3a1da1f543b8810301c50cbe2a985f8854f146457f424d8a9a16920e1c6610bdd038e51d81c280b7006c668805b01c629b4209801b008643ac53f40e381c60a9c66840598a32040c20985df24ca18641af84e90dca01640e181c50f4a05241ba40e399a2016c209801b007209348758b0080b7006c02d80e314d9016e668805b054f0de4571411982962b9202dc039082610f43e687af074e155c2b290e10f9e1cdc3e5881f003609341c985df1f16117400387270f822aec24487cf0e6e040c04082310aa61f34041801b00b609842fb82a70266052409a8ad902162a7c26e81191355016e08185df0f9e1cdc3e680831c9216b400d85fd0d3e016c0a4813515b209b40858a9f09ba26a202dcf8b00b6040c040832f23b528ee0bc884e944b17f4506c6c31945272e90f87ca93934a0493780012422203a4cdc01b14c1209613392768f7f2ce43df47a18c8a2b422fdc1631f9a128400c812b025e0d9c78e41299812272c668899b0036))) (q (q (ReplayFast.packedGroup 6 0x17544144ba9805a00745d44c4f8cf2162245bc5d1116e246c52f45d190aa246c36e8343068a00b400e86770ba208541cc8a5f1bfa313c44b4a5f873200746f487a68ba30e7c1cc85810b1217448e0477f8daa1c3a3bec2df1de50d5e3408472867b00b400e867f1dfd0cee19e8a5e8663007405742b79e16246c15b877f073234c42d682a1053a0a8c42d887f10b221742758c7318e20b8410d8307238208fc19d83310efa22041ab88608eff246c1cc8d31056e00b400e85d51e160a843bf833c9e1700741508de8867b31cc42d42b792360e646988dff1e9a0cf4016801d05420a8c15b8f0b042231cc45a88970b6a22ca7a9c4fb1c413d361cc801d054237a448d84eb10b53cb61cf839b1e592b262d9887a89d72b242758c9e94bf0e6465d42b7873e0e64016801d0226160415b820c93e727cc52f4f49a3ca47ca627c1f11885232e2e9886c858b03c4163424583ea310a120c117176d07ce12282c5048107c662781f103e6232a7a2c21d0485242e7a289210e02242a7a2c7070df6244279acf35123a1c244854aaf8d022aba7a1c91f0df624727a0c36f1c2d3cfe67488ed11d61bdc38188ef1706239279ec70510fd3ce604483e69e6f1c0c4724f358e0a1c1c4844f2d8c46168a27bc8a90df622aa23fc4f708fd3cae3538ea49e3b23ac2d788e68ce70b543394f198dee21fa789c88110fe1c1443248bb917e22ea48dc91b0c8a18dc7894f15923222a22d9c5b310b13c4e7858399073632bc2c88cbc923719241cd8645073e18dc2d1891a9e1f0e7c1cc802d003a1dfc33c858692370e641cd83e511f123a6474891a9e170e6465c491991361c1445348e992321c144744f0591921c044694f0183063e522d9c5b310fd3bfe34182129df700746f44ef58d120b0219ec01d1bd20cf40574ef384361e563ca877d047d141e20d85069b971184844488f873247ca2dec13f0b791d661cf839d0da916f602187588637223c46a831b11d9082611d85bc84030804104802e987f197461f4ba985e21dfa2b7c0d50add2ab62088ba8918323040a48aac98331184834838e8e37164470942ed8e360bb256dcdcb1cd52ace1e98f148e1f1a9c33b870f0db50b962da82e4918330645568157156522fe4608705117d2ab6556814702962b6a556cc19155920b64168b6e9337266c5b84eeb8cda1a422a7cd4d1e1d0c06269854e8247048c1b38300840b0d041024ee589361362770c04520813b7622185cb07c9336e1398f32814b00f413180a4935b336c4d649f580960eca4f8c9f113e909ee13d80e4893f127c35484da9c3f10547284dc58a623eda116c5a91c3e08b46df49b38dca10743dfc5910f7e47622a8cd79240112764d991ca8797127424f8ef1076211ac1fe84071af216742a880210795281688e80ba9407198432c86b71e3128066bc84691a9e3dba4f9c13d02aa2f520d7c2cd059206ba4f8ca0113e61bdc4f84a018dfe1bec50049f5940a27d43828a0281d70994156804104ba3c14075446d8d0211b225fc7b31bc61ed428581570d8612fc2fcc3f70bf11d66068849108c23d443d687b31b8a1d646f190569db30584139918a9d231aa474844fd89fa434a30bc2210c2e36aa76bc21b047d0316924818f003e031273ac4151ce93b3e13b80ac9d97144424590089d933a1c8518ebd802a3a8614c8df29d3f129c09547ef8d7a1fbc73c462587a2189250cc5df1431398e39f8e62811b012c04647519f9e1d444174aab907a2aaa74cd081214d04768538185092e034408e874a9d271eb43d8905b0f9e143c1144e8b8b22264a741c4250946102a366c5270d9904361b581aa81e703cc0864e81899e13242698eb486eb37ec1ba8f0295a3461c2a38ad09c9708ec5fe469587de42d2312ca9f0c490bb617686948ce719cc19082ae8d2f19ec34b49e58246392a33ec67d05d20afa19cc44d13c90c0619c83009c5730ac11d8bf89adb1b0c914427d9f0e15f47a5900f09a609f260fc25b250d2d8622c8cce955f13342364aa18bbe10843e44a9984ca203254bc58d24c92a56039842d238d2a4e218852903363a5a1b0c5b106c125462af895093b30f44410495591061bfc43f495392aa254c2d7895092e3059c781496b92d60c244b844878a020dbc07f86ef0cc2121a3cac35d01de1e5241ac0571e151a860aa883486af1e7435042f786ae0bda08cc9d902322aba52ed14314ba2a8409a8ab294bf2a6c0a08ae4849301241244a5d82962a524efc047015927660aa8147183d0d6e01d835a907b277c6084835828e302a3ecc83d106e1ff43ec85690caa119a346c4151ad91026204912289cb128424e80d68493092427241db883e076a1adc155208a3e0407641438cda1bf40a142e585c20b920a1c68d106a0d6a09cc9d90272050c55549d9a2822a5a4ebd1d7184d274e68e8d170a2e344a4e8ca5f14b926c600d8a9317162d82272c1e90421126627289b102aa12624d8c4e5153126be10d82e2863324e449e8319128d25864d78971062e25824d7c32d0636255a4d6c9d915d11b060d883c90856089a351c6a31a1e346a351c6c10d7e34ea275c269197513960a9813f1c55138e0a882650d861a8a270c4e109c6274427589d689c7139427189d289c326bc4d684e11361397e35583ce992320bc7fb90aa811b3244046429780660a5a317c3d121a2) (ReplayFast.packedGroup 6 0x23a4472811711263cfc1b7848709f6184431388e30dde22ec32c82210b02239c78e853d1b5634a46a0880508f21fe2106c2b711d6082c795868306d1082e01580a90266100c056812f0732082c4f982b7041a085446288eb19d223bc37b835711d9085667482b7041a082c47588ef0dee119c476420b841602a2106cce9015202b41cc8223041a1bfc46e830d042a1d646844215805602a40998403015a04bc19e420d99d2088c15b82e1041a02a2056c0a9056e246c67480ad05c20cc411186ad05ee3f641208214866333a415b80ad05c202a448d88eb11de1bdc47686ad05ee3f641a988c485c30e4476840ad856e33a41cf839d1c36388417080ad1e6a23ac79b88ec815b02a4099891b08060e6400e802b0d02135c36e8337015a27cc8c2811885c302a409982e11b6d045e46a813308060e641ce8117176e2f041a5881b09b508166748205056e3c4a170c403005604bc7a9812a84473d0c38286ff124108162d680a90266246c6748403073200ac11183690d060bdc0978f2b040a1bfc1c8820b13e60cd4266888d01ba2402105c133066108163418f2b015204cc15b891b19d2007447786fd11ca119c05682050682226c36e82c105c212bc26681ef041623844738eeb0cda1f62233c2b719d21a0c79588ef0dfa239401580a90266100c48d82f7025e0e644f98335099a221406e88e086d302a415b8399073a0904462835701c211b4470435799d20adc054835711de1bf447284cd06a50d5e3538ea50d020d4e07088e0848333a41cc839d0dfe0d5c054813312360e6400e82410dba0b8c19f80af02310cfe0548133080600ac19e812f230a388219ec399026600741574241815204cc20184d70eb204cc201839900560b8c389812b06a60cf412088c301c2235a120c30d04810cf644880e111290b8e48080e111a5088e05482b719d223ac111820d85c6133447e820d19d202a415b88eb0446133447e833501ba222219ac683073e0e7436a8e5a85ef1a0c35683350db50b8e1cc839d08da02a417b86ad05c50bde47e891b01521b64341820c85c70e640998403003a00ac09782af815e27ca111c3910d4e3a943408683042b23f4106c0e1119902a615b8ce910aa083412280a9067e0abc10a822309a20e443538ea504a60cf2111c5ad03de00b400e8f35099e088c78a82130b7623a410e887f0e0a23fc33682e2844716b41cf839b0b9a088c47482f710061fcc397883706d22334339891c86d31c1416c88d085ef0bdc38288ff122a14f4336856885ef244c48e867108fd0856157833f015207bc122820d10aa246c674839f073208542c086590cfe34c423388cd123a3d0c35f86bb0ce633743c688bf0f3a0bdc46d8e3d06d20594182446792360e646748215073e160433f85ce842b02a400e82af005a084c14f8214855f0914157833f8152246c016801d22b2397416ac39f073219e42e48580815302a433e80a9048a0abe1068855123633a443f8705110233a426883430d0638a41c840a9848a083442a82b7123633a41cc866f01520abc79a8d3105aa24744668f430bee1afc45a833f08ce315c0fa829f1e29119e1cc839b02d605940b68b9d053e24640fa8c5d17ee2e4c55b8f97166d0b562e882af99d209140548855041a1344269866f073e0e7436a82d50e12233423381f503ee0abc14f88b488cf0e441cc8c5706e60c245fb88db204e0d4a16acce907221a9c75286670e22232448488bd05aa228c0fa85b5135d0b563538ea50cce0e7c1cd8223120e16bc16a8691106e1e3c33a829f11610e461c889110dfe24221c8c7090e02247a157c8a30e12229a054c245041a215448d8ce90152134433b82af07221c3c72388a30e0222aa1c8c75904190abe0548855041a13443378245123633a433b839f07320e7436a8ea50e1e1ab478281f518ae0c2446c870111b902a633780a911a223ec15785d911510abe10681f5055e174c63f42af880616b48b888ad09a902a63378245041a215448d8ce908060e6438382af1a6217dc35f81f309aa232405485ad22e107ce456886c815319c41cc8391073607d462e8c570ce605940b6879117262e7455b87fd0f02026406880a90ad207cc39e853f0e490abe3378671048a33a4383820d095e215448d83991a621aec8ac8899114613dc26782af113e228422384670fae1f6c398872f0ab219ca337c245041a215448d8ce90efe19ba457c5cd02251dfe1cf839909a21dfc93389030e12244a3bfc39f073a313c48187010efe245a337c66f10f122b61cc839b0ba6110c1f2466f9236313c43f85d199d2173e12285c58e0a220223fc53d0ad108361068245856e2192106c24504190cee79e8ce8855f0e741cd847e848b33a448d83991a621af465a420d90aa246c1cc802d003a220436e8343068a083412285c50429091648d86dd068a0e6419d891b0dba0d1477d420d9102215448d86dd068a00b41a18307048a33a41cc801d041a2eec157802d003a083452f42af916a22bc44b88b305ba1bfc33781f10b6a22e415787110f2222b43c08ed6867f008c1fd80c71be6189c5c1424590aa174445b85cf048a0cfc8a442458b9e2ea4468891b189e24541cc82451151313e1cf8399189d173e48d839f073231c433c85810b9e23ea638c02d003a3da41098ba98bb223ea45bc02d003a22dc5d482150422)) (q (ReplayFast.packedGroup 6 0x3f3c1df80f1066a062a00ec01d0401111e00e849e881700742a84405803a3a42201c01d22e503ce00e80f287f700746ed43f3803a17921e3c01d1ee10f0600e86a88747007481c439f803a37721cec01d081500be00e802e85b313fc16c439b8dae0e661cc82611add0e660bb87cd105d0e4678181331bf6098412d83e1234a024422c810100061d6c3ab850b0fd613a21b7d053074503ae1f09079234a154c22c80ea86db42047ad432f9c920cba1b4c9cb206d0d8e235857521850d86417855f24890d5e207923a86a7118425d43518d6e0c0a1a5c05d09361eac2938f2702f211dc05d884b20850d1613989ea86831914616411d827e047219fc097006e017420783950f9a1f2c3e78dc90f721cdc6e78fcf1f5e410c03e822106ba03c411b87970f361d9c40585990a821dcc838849103150cf61f68b3886770fb48d2433793520884884868d05be1e5219ac7670fbe11ea198c49b204508ce02b8415006e442c346843d207608cc11b87cb1b9202ec0f9c0ef03e50cae0bc81a31e4a2e3a193c15f09b507ae108820f03d61a24332431f94da0c6e00d8b5e85d73c444244145830a107c0a28f9485cb1a1476242e196fe44448c3820d0b7e383404740ed8d7a03b422c82e10bfa0fcc1fb843f1d7e12e2170c8150a16378c3e9869f097103b68618553248a496a073c6fb0dfe2682001c0ed0006039a16ecff524b5089600e836d04490b6600e8ecd1bae1bba0ddc40f037620ba161d1870a9e0832121c41b00be3f3c6e78181228d088e1409090843b01cc4ee842d05022a5c1e7407788460f441e48077078d07ce1ae9146829f053c78041bf881e08a40ddcff70781048e01c868c810f36746af85911b4100b6540802b820630b2011cc2b0a3235c200ec01d03e600ac011886c80570b6400e402387320e6c00e844307ca0f9c03c85d70b5a21fc437802310b219b410e824280470c6c011895519d1008e00e871d010d0076043801d0cee0b9438c8ce8803b00b4015801d004621cc1118865010e0e7c1cc887f0e1233a4091885f0d06191c326858110f20bac33582e08247088c432887f05ba1c24043868f107e1ea40dd835110ae21840918855037e0c7c1614325868a20e2172c2e510ed0c6e111886485cb088c43280870e023cac44142d9810e0e641ce8aae84470c6c0438223040a184404386a704620e7c1ce86230cca21ec33f86770d0616cc43c887f10be399491382d88447220c043839f0732088c33f86090b02172c4364223864a088c43b81f310fe0c6c1cc839b10f221b42da8443053a2174172861710f6170c1f242e5853a21740f9887f063621e4405878305ca0a8442d422399d2021c37e887f1196088a192c71f010d0c6e151885885ef36e456942f180362cea176d13302e50b8e24180ff0a11021e1718881010e0bae1cc801d0c9a191c328829f111e216c6f482510f4e22bc43c85a713590b8e1cc801d00460e6c44080870c9a19447a442e18d1621641cf839b0c7e19442d1888f10f62b2403c8f44843b0e7c1cd821b043a2174318887a85af101c81442d582d6371215bc39d1d050abe03686c0848b006c533424187be38fa11fc3250655045e01d811680e301c450d42238cee0bb2106c3df13e9082e22984fc840b0d8c38a40878d72021a0fbc1cd13a907c62938a28825f052c2b24119807a2092003c1b3000d045e134921c81c3107424a40db806e3ac2054c3951ba9021e6748117010e00b400e8023005621fc3818872810f038415080e1025e0bac436839b0886021c016839907ca3c2c2d68edd01b602a400e821111060d8c31d8b8b0dda196415f8118825f21b422180e107320074011839b05463ce208ccabb03e2229444c81f7112d045e070872110d90386070886481bf13e40d540db81b6220478c8ce881b7046439088fb01b633a437c80df120622b447b40df82321c8406f811711e1037e08c8dff0b5a17042ea88f9113a3da4463812f11e642cc06f8886825f07d416b821d0ce21a74223812f0f0608fa097c53d0cad046637180e119d2081445688de81c30384440411787320e7410540e1867633a438380e11216456409781191206036e06d8116825f174c47a41198aa6228c016801d10523cb410988c906c2241a08bc2f10b923c3a070c1f30675036e30582d4815b1da43c540a9873202a409980ad0232045c097820d01b611bc17140db99d204bc12280a9022e1bec46880e101b6222a070c0ad025e045c46880a90d2e0382102c90b11de23b437c88e4825f08140568677015204cc201839f073200741ce802b015e3a9436a86ad025e085689e8ad5027e2a6a102c0ad0cee02a4099891b080a0e6400e83fb0dba1b6475582ae8233045c15b82050232231447680ad015204cc48d8ce9073e0e641ce820d0d460d2c70d867b06a5081605686771e55046605680a90266246c2018399040a1a5c26d81190152045c05682050d2e2344070c0e111fd081610280a9026602b4106891b0732046608c8d30841b100c1cc839d09b6082e33d8472823302a4193811702660adc1cc8d0f067e0d3c1398118840b02a408b888b01b6234208bcf69015b21fc056820b022e09043418f2a822f02b42e28ce8815b082c01580a90266100c056812f040a0adc48d8ce9073e0e641cd88eb041a23b418d8d311e5a19a435d86bd0e06) (ReplayFast.packedGroup 6 0x340c67b8d0508ee0cc219dc1bf058a16b40f281b300fa10dc1dd8359067611e40be8c991f7e369c5c38d47097a20042a48fd6867701f40f282c5037e16b420784370776298402e8f8b067a3264399873708b21ee43e7904324b611dc19d8d49066215021acc13501a226f47de836d0e9a372454487bd0f9644a4855925b151a11dc1988a8e837f3d3c0689067058a07940d9807d086e121431b8359100204a48308a6300ba3e2c64c81030e6a13fc0df4359890a0d6464c8fbf16c90d66833848514610b160f283bb0366028440081a883cb01f46048e0903c9079e01c820883cb302403e81e520c2406c68d41e5981204fc03e81691d4610dc1dd811f87ce2502078cea3146d01f666f84fb06ea13ec27b8bab00fa33946fd82611002013c88080f1141a0d8462440f19002013c8808ca318921b0c156839119c501f604c8dfb04c220040279101081e0e54672807d105e1f343e587cf0ec21ee40688f25023e0d64078805d006a3ffc88489a920861ca411a823d03ce0b12078ca430b8a294203ec801189229641ca83690b6601f487c849516a633fc7f48cf480fb00d402e80d1072a0da404c840f0f9a1f2c3e7876104b6004c3dc87371e4a047c2f081e520863ebc03e807b01e20d6450445b3881e29641ca836903660cfc21e44fb8b6632ca27bc5b309ee3d3c5d244f784ee37ec40090670b66103c21b84fb0b9a30248018ba70f9e1cdc31b81bf1f2213dc51745cd886e419c1dd85ad07d209dc3e0895b086e0eec2d683e914a6173408f8c430476327c4a7831112d113ee2d984fa8b9b103c3b187d10879172e28f8c088b931a1c86145c58d860d822e1c173015d17065bb801b150908867e78dcf0d4a42ac1ae822101e2062c403876686db018c1b645b399be103c6e545a388c23b822ccca2f1ffe2cda2b4c82f0f9a39243f4851f0ad116067ff8a5a8ad3038c65145659caa322a2adc2870f121f8225cc42f09711566252839c8aa3177c512449f893e312a19ec05d006a040c19e8f8a8a8329c45e1817d1a8514fe21784a70dd114f601c910a8a13006c5b544b9894a17b41ce433d8eaa3e6a071c33d16c2038a19ac0630aae0cd45394487816235fa225c03923bd0fce02e833483f707ec0d4433d8d8617e425c4335a44642620d4c0eb159903b62918519162d03ae0768c0901d60cf429f81a883f33ef40818149055a2f5c0b189a68353302419a833d18920fcc225801b16da2dbc28c83e1234a3e240c684cf035207e44a5444b94b2302401b848719c10fce31d8d2e867b0cd460485410a121544659804f068a0cf429e8a58867b026c1d185ed085e0fcc24d840f086e01e4225834b067a42a41b1850f0db63ad229ec53d19c5154663f8c5f0a7a153e9128a428a830cd421b854f063e1504416853d1461150600d85408a9f10dc03c8cb30a8318ec19e453d87c22ce219acc09066a14f429fc0630ed6338229ec50906ae3122284c09b07e633921f2c09b07e6320219ac3350c7617c41d084370bea0f940898982866b3024284853d0a7e20b419a85191b0914fe29f8635133514fe19a85190c6a361a29ecc0901360fcc912899a8a1331fc31a8c8089d337c47574487820614646b542378eaa036a075c0ed181213a42848ce7046e31242438cb314b206348308f8919c62eac651813301a203aa11bcc090a12489429e853f105a41e41f08237169914fe604922514b114f66049225063d13fe27f8d0c8a13142440f8c48866f207c01c83368a130d5c64144ff8106303227ecfbd17b113ee3228d2e89d3339413b84e889ef04a453944e989823ccc52c44c1a44a302225ec09b08bf126c218839c877f148c28c8da884ff1b5c13f8ca502da00c45a143b78a46146464b41bf98ca04a459b415184ca1b0c0a884bc81db0edc5668ce3181203b466f8ce5037e31241ba8ed920f2154c28f8dfb04c2204431d8cad0d860ab41c841bf99ca302466f80ed077e302462481bf19650efe178801b168e159c1df41c78f9a1f543f480830ee213040018321038d114e139816113bd06fe20790030f96372402f8dcf0f72018c3b580970a3e0e541df8045037e473c855855b044236ec22f87e1091e2024229900889a3155c6a344cd8aae318a24fc467196908de2e68eb881db08dc24f8c7f181242643e68e490f5e33f46f08cb901da12ec3c98d1881db147c67f8dfb0c7e09840768d00893f08dc6be447f874217d408983e9130508de604847f093e296462481b5a1321f2c6e48dcf0f723ebc110840f20861f3c39b87cd0fd2401c0bf818100c61dac28f8037210e3e3c11b81b51f4112ee1328d6c89731b0c747449f886e12540948b4c892b18ec673447f981211fc63d8a7b1afe121e417844b80c61dac01b8097081e1f2c3e78dc90f721cdc6e7805f21de3ebc8219087044208dc3cd880b0fc611ec32a844b1aea166223fcb6b086e04a431d8cf088f328cc0948a8c866f018c81b87cb2076372419b8fce88cf207c67844538bc616621dbc3b720ce1e821dbccdf1812191463f83b714fd0efe84c804523350ede28f8335806e040c6b5425b81323faa109c04b04a207ae1388f4b0afa11a4807860f0d8e07aa05ac947016a24ea100c3e104b6012c2bb8211076e084c136915c8153177c0318097081e0e5481b836920763b2c3e687cb050a02a46e487b9091a))))) (q (q (q (ReplayFast.packedGroup 6 0x4be001816300f904a6050840f0776047c0d4921501c70eec050811f03520364071807d00063e2421b859909d204a45398fff18c9038e00180e300f9047e00180d900fa03c6743801920c203ae2508f1e81d3000c1f28c9281c712843a88179025600647e640d98006335403e40039002000a054c12f1811010606c80128007000c0208509008202a42c0800300fa02841dd81fb1c6201045a740a998f60106001807d081e010405480e90b5a038c604851f20061f343e787af0e6e3d747c8860d145e419c2298b3f16c605445ac40e381d216b40548041000601f4718815b01c63e1403c845302262cfc1108337128903a60548041000601f405083bb03f6056c7c480e380fa056c7c28e3101c62d8c5198f510f6e1ec439d87cf213a08a487c81010a1e147407440e386ae038a074c1d903c2064c1c68b8081c701f47188b4681530104001807d081e02a460490030f9a1ebc074801b01c502a671880a881d33d4459b40e387e6155c52240a99b962cda020c00300fa103c02080a901c6003c60490030f9e1cdc7c880e920ce266a074c40f00fa003c60490030f9e1cdc7c889f681c702a4027800300fa038c60480e920ce006c5a040e99f860fcc52640e39c623d3c5a040a98082000c03e882f0f9a1fa4724800f1812147c07180a91ffe3b641228b448153000c178807d001e153c604404180fa02841dd81fb001f056c781400380fa02841dd80a9181207ec0748003001e03c40209067023e03ac7df89c114dd03ae69e8c99150d010605083bb015207ec07480031812003c075804081e3159469d40eb80c601f472a8d3b07f61dac69b4041877602a460480a103f603a4001800f00fa322c0bf83fb190d003e0319033001e0cd483384d0801f103c80187cd0f5e018c3b5807d001e3d7407583fb196d003e20790030f9a1ebc031876b00fa13341fd8f5118c1000e07480a1077602a40fd8c0900c601f402780f1030206d46778ed920ce3b3c099800320662a1a001c04100c63efc63681030476347c39a82ad01061dd403f8003001e116466781fc836b03c4074807d02fe33bc1fd8cea830303c407480a1077602a40fd8c0900fa322c0bf8c8707f632347df9067149105fe0548e0b1811047e031876b2066321c1fd8c8c81e303a405083bb015207ec604806300fa103c73a90030ed640cc3e587b90d4a42ac2c980f1036a3b640bf811f1a36419c535417f9db20eec60480a103f6018c819811f1a2e0fec68d411f8f9637246e78181023e156c86541358f120a1a08fc7cb0296372428f81c7020a090a078c0632066314c62883fb189903a605083bb015207ec60480f100c606ec2c9882f0f9a1dd4041875102fe0604648903b0f9640cc3b580e9081e04d2078c0a1077602a40fd80630376164c6488477105e1f343ba808318121d440bf818102f240ec3e590330ed601f421b80f101d2323429f8c8681e301f476c8568815301f40ad8f850152018c08f8f03055203c472a82c4866f055c68d42c580fa1e9452642a9a2d63264631411f80fa056c7818f850b5a044c0dd811f044301f40ad8f031f0a16b4089840f0442485465a422180fa103c90a8f031886157c4a28a5302ae0b1208fc82f0f9e1cdc2d68437077601e41f48fe3130502a603e815b1f0a02a4677807d02b63c0c7c2840f1976168c64040f182b63c0c7c28d30815302a4110807d02b63c0c24f40a9844201f40d98115023e02a4154881f01e10aa603e815b1e060aa481b87cd1c9212ec52982c588a6327a154c07d02b63c0c69940a9844206cc0548c82823f01f40ad8f030366045408f82a9066e03c2154c07d02b63c0c0d980a90366103c19f924b087643e46a5850f2026351208fc2a9066e047a154c0a918c908861108611036601f408a80f100fa08e60ad8f03196503c66f087ad1ce203c2110cc7b00fa18440d98115023e056c7818c5e826b4854621411f9ea241d43d680f19b921ee411040eb905e1f343d78c511eba32ea03ec80101d604d408f807d01e21304704823917322ecc40f8bbe84733a1c00a8eaf164103c608f80eb146e006c59240eb9002047c03e840f01d603c44178fff1fc22e4c91281e59c123022078c0eb026a047c03e80a1077606a470480f1174a0cdc5d940f1877602840d4807d1c12418407581350be2047c20781e517322efc6f08e71175903ae0318135023e01f405083bb01e208e460480eb0ed620bc81987510f9a1f2c81d8c9103762e7c1ae817f01061dd42c980e884733a8c7048a351472207c51e40f180c604d408f807d01420eec30880f1181203ac3b5882f0ea21f343e5903b192206ec1ae817f01061dd42c98b9901d33724020855f050e090c3c38105055208e43ef81fd001e36ec0744135900204d408f807d058a2ec480d82770c6e30246fd833a858b047c03e80a107760b140d4433b99323efc5e242c5a0362ec209ac13520ce047c5ed4135946e047e09a9225023d04d609a811f058a200419d833d80362d3219dc1b307760284075882f0f9a1d847248437145a0cec0948a62867739847578179002a3c846f48a4307ee09846de42c5890a047e03e83bb181241847048169086e3a8c651813f023d07960b4809b0a8610bc1a581bf880a395a09ac07d03ca0b140df80d1026a0cec03c899b137a0db43a68dc90f7a1f2c89490ab24b6) (q (ReplayFast.packedGroup 6 0xf960a68eb2819b1f2c11080cd0f8a0a042c68e4520f60f3a1f0c6371979088621680730a2e107437287d30f96033441187c50b1a18741e783f704410cb60008cae86470cb4191870c879718dc67343198632345a16ccd990b7a2faa0f1c00103c50aa615482fd013e0e720adc3fd05b103c60ad80f0877710643df432b83360caa1ccc09907310ee61df8840864337b4190432789420c9a1d8c4a31f4d03a60f780e8808b01143bc439b880e181a1ccc39313dd0e4637a86a286df0f4c1e5408d875602321b6c09715410d86568911086b30ffc29543578bea38e21a5d0cf0a090cfe50a8a110dfe26220fec6c703f90cee8a584d4866f03b45584335a4623072190c82908ea083a18ecec703a629dc38489a286332eb467585bd196d0c364b0831886170c2c1868323062e25b2186c957061a2562185c93d12720c2c49f407580ea00ba18dc0fd005d039e4be80e712f625e218ac66109010c461638d1d03a625f2163c31512d60b16187832112c908fe16289e7047e282c1888a0e858b0dc418e89e6857700547e142a98d6e0bfa143c103186509b6739851113ad092602b8144848b44f485c424380ae2a42114c1ab01fe1a52111c0330e45088623b84ec8437398c835410d821a031a10bc5230a32359a109c04523bd071e62281c7159508261c787ed06a508062b191a083c7145c6a941c784c632820ddc58505c906a6289813589163c6a075c66101ad03160af80ea812712841da83b10032134c7544089a36e38cc256865d0b0d021e719839c80fb316c698404195fa1184571402188c20dba000c08901d201040008093026a4232000c021010e024c02e800100fa3b5460485f1086e20c40a9913d094206ec65140878126017403e8ed5181220c489e80c5169900860d48cde8003103c04981c70002022402080e88003008400083bb012601f47fd8c09035210dc41889a902a644f40438d1b094206ee16a86528003022400081bb01d1008604480e9004201062bb807d012600cc02e80e90112014404a840f072a085c418843d184608c43e687cf04c2084439b81e3008100860498089000201f407481bb1ff63024418913d00422dc4062c28d018906ee21b89ba804306a4049807d004206ec5bc41c7826a10f20d4c093038e01f203dc6451ddd0106020807a826b01f4019805d01d207bc20787cb0f9e372439b8dcf1f9e39fc03d821b01de0d7482382df058e40d409a4089996602240d4820100021cb403e420189f601f4000839b0a5a054c52841c782aa000a0ddc07d01d240d47f88da104c2446a0d4c00114d9024e0008a58811301f420784b70879000e418807c800300040748093000500060008063041203a403e882f212206ec3e682810b1a1cfc0a38c091fca09440248261054a0e241be8f091dce2d2a000c07d0112000441787cd0e7e3f9400d8c8881130224104807d01d242441408223032709444fc408981d208240018251000217c403c807d086e0eec0d48155227a051c2e0809f094204b46048ef905aa064c0448652835303a41048003000201f441787d31046006c1288147181227e4140861b16ae055489e86210c522d3c04f84a11edd000e03e80010006071c10482010352054c15d42018412088c03e41a9835203a20e3c07d00020ccc18d41b59af2136a000c00119c900860aa8d9c800300840748437077606d432281c7077603a4308864504e2006c128804900fa10dc0008147227a302404f84a123ca007c7618b8d086a180c1ce4001800208020dac1b500fa055466f42018c8a01f400189b10a0e32e20dac07d0076028c39f87cd206e0082000c07d206640dc0008ff4811327e431482008043339410480e904a20084138857d1d8609247b3804900fa051c6048f730112371c035913c804303a40108645042618dc138801b00fa08845b281b50447051c604422181d219141388251009201f421b83bb073247943048ec28043084c31b80e904a2012403e84370776088c32291e500420882111c1551a790886074825100923d8c03e42138c6e01f410985071a65084e00d807d0a5a2d92104ce4d00f905962a28cf0825b1284028826d02ca165c370812d0ae200a406a82fb1c81080625081651ede17ac6a78a0101aa115c7dc812a83fb3be402883b9245a4032049d17b07c20084100809283f711a47a541c784263bba0dac0e9086e0eec024825123ca3b0411182a48353094411189f8831700648584181a0e61eea097c5e90ab103a603e8c4901d204bc11d8216825f03a409781810c6e06a2056c287015a062a0d4ce0119cd06064b38ce482ff127426d4151893602747f48431139e38d4549839d09061abc80a40e980fa03a4624412f92c62d32074cce30c8a456c074412984c62d1208fd0370f9a1cfc82240e9881e323a011c0231b09038e2ee839c81b3145c70f407d959a000e4008437025e3e2408f8129000601f406c8f8508f1036607183bb014204bc08f8c99035101f600180e307760284097811f03523e24031903319322a0a001c0d9000604bc03e84e9025218dc5aa40d981c6000c1dd80a1025e047c0d4807d094230240948f8900c61dac06c83450c6e00c407482091eba2a242178e9281b30eec050812f023e06a460480e300c61dac21b8f8901b216b41f481290c6e346c08980e90ac605244e640e381c6) (ReplayFast.packedGroup 6 0x3be42be8f7b1e61098e3238336848b1b5c13a86470a720c3a0fec6d704ea13341c1816b21422b34019830f0a1e42e4072d13d1dfa0bec23584690af20392049cacf04ea133421b843d0f9a1f2c39f8dc91d6604cc049853504da191c194899903fa042c49782870dca051c61a41fd9b3630dc4228b7c812710dc32389d1012504e635983290d9e0d32049c3830c8e0c2a042cce5159a337c0428093099a10dc0fe864713a610f43e6873f02723aca0fec4cd025102163228093099a10dc042864713a610f43e6873f07ca478a0c4c4370312098c4e940858942027c01984cd217210fc3e6873f1d0a098404281fb1df23d942be81fd2379024e32284cd086e024c094864713a610f43e6873f02a63aca09fd097027d04a601982448127057c25080930942027c01984cd217210fc3e6873f1d0a09840428f650afa04a40fec6051ede0f0c0fe4129864e11ac23491bc810b021417b815302510c8e1918ca28127143c813919908d21b1c75480290af2024c234846b0942027c80786651ede0f0c525432b893a1352187c49d09b10c2e26684370a662dac02b8a051f39090e6e18d86827f44f4759407f81a204fc156807e8373128c6c34189876e300428b8bfa810b00cc20a8e1f217202140a9916b1881047e22087cf0e6e2c041218ddf157503ae1b280ea803b033492d400394b232cc0018495023e0074086cdfb05322772032c84f085a01cc04e810c803b32cc001811f092a019400e41718d6a06e2032c437092a047c03282a90312047c24a830b0a3e10dc24a811f0312019408584af02e10c2e42790370f9a1d84195417180e6474c52e81711286248c29d864700550c2613083468553001c6044189892a047c03282a9086e001c4278179031230a2154c437092a047c03284af0a6a09b42168073013a1844427810b125e00ac3228309021b0aa40864309895e10dc032826d0a6a10b403991d506fe25d4427819f13ba0dac183809d0c22191481b87cd06120f3c35586470cb635343788693131626641aa8994861312bc13684370a6a21d443884130c221204105865d0cc211347b786f3131617744cc877306aa12cc4ca89970e321a4a043c34705ce0782032d0cf095e18446e889dd010e213c0bc806503123382043c42d00e602740434065a19e37444278179082611dc184830b1b0e2f6c2888064861712bc86784370c8e274430f4309a19e184403991eb01160b3424086610de61134331865d109e082c6d884af13ba0b2c1c1842d013a10dc58186451e963dbc355895d0bba20cc20483af0c8e2744299869310e2264c43a899513220c7450b85af1b49021e85a83cf07a61aac3168086831343e43e987cb10461f1410e84770311007600e9037095e23043e6873f1d662b3215ac1030ed90aa616880ff079e1694126808681d70bfc35a82a8816b0b34165895c803b374403991eb05fa022c1c4809d095e12640ba8ca3127e24f4166830b06120c3c49d80b5128e0ad400e827101d61b7a08fc11f1699101e081853e80eb01d4651411f823e101c4b8841309de3022203c495023e101c6fd8261206e1f347248550880f101c2098f4f182213be80184b98f9e1cdc6364407809e026c257800f12e237ec7a7826f1a36101c1e98821234a15d42b580758582161417284710dbe0c0c2d08451058e152c1be838900e904a62098b350252137208fc11f1599101e67e916b18a1000e67380032242125211ed12104790d767258c3a847b000425c418988221444277400399662d340018ce6830f09a465640ad8c6e3392001c407000606cc05680ef8c76338a056c03300ae10548469083015a1f2c8858dc9046a08f405d8189030e451a056c03300ae105484690830f9a1f2c346910b0e7e372411a89c701760d7407780ac8007000c566440780062d342038a3f2089155e3268c30880f2ac401a851f02064302001cf03026637ec1378b4d19ce000c66184070a9f338c8b58c4889770ab425d44b98c6e3552203c3d3104215ac8d2809b1566101c25c82e48a8309dc0b980b28a7f40dc7fe82a68a5b122c6bb452ba3b23fdc876426384c613721c7d0a5194508266e8914f13b906e635b839c827703440218491027608241c78f17037238421fbc6c30ace3f4428e87b507ee481228ed0531fa10ce61ea806d03620ce48b642eb9b5a0baa28cd0f919ed14262088d88899b104426645079d462b32282c4151b9513fe81b8b72808b159c02244fb80022ae20dec55d0379103e207909e88db43541c740218aba0082060c46d0d02030218dc3c9222a0c6a27bc491175913b60008d5089d312442458bcc826b144409a44db80022bda268c0011aad133620a882a898341bc81b438b82aa054c68542eba3120f540258cd905d610042a38e7c83b314c40af818f249207640ee838b1c2912fe021813f01a2424c3af88268977001430040a7a18a1cf4053421f843e1fb47a844b780022b82256c0011aa9128e28c8c2c893f31ec2af8d7c892b0004661448580022bba0ffcfb903fd11e602591a51a9a0baa23ac62d079d115e0a490b6886b040c53c441988c212fc7a842d586de0b52002c77b0009101e1e9859f0856348455943ff86de0d7c2168c9c811b4624046916c87f7053401f82dc86a704ec1a9875d1ead0fce73386eb0d620e72066c42d00e61b9420885170199))) (q (q (ReplayFast.packedGroup 6 0x1b42042c4b9206d01ee03d808196e6363c8b58c8280f717740278345206e1f343e78e490e6e31b403acb6f19462cec1328dbc800b01d45938b2b165e0ab41328dbd0abe08ec0024075806a38ac88540719bf60984137807116f608cc6464071a06e1f34724849f04b9008e214804f01360f4c7468821234a154c0118cdf068a126c2348f6f1de21abc66a8ca300ce01c41328c4880e3104c214825d1022203c28785231b923a5c0bc8e6f0c9a2dd2033cbdd1f7a2dca011c1e5001f302c00783d3104215d42b591a51d1a17c4027809b12e201d2003c02300023494003912100e1008e24a8007015a001c0388003159a019c03d8085004610446704023851a39140bc87c30866027421b80810046259c26e843d04d21f3439f8e491d6604cc73584a11ede17ac2ee8bf318063be450081b524e2270a011c4371856008c15a408584da11043e6873f0d423aca03dc28d1c8a05e404e81a319be115456c85dd00f6259c04083f1010a2eac09b88171d661cfc3e684410a1e270c624408599ae2e3a040c43d0f9a1cfc89f8eb280f71f0c6714067886e448431d83ed1d5e0054064863b224213b41d983b508d611a47118d4f00cd01c60038acd01de2d340198611082a420c846868d22161f2c16f82351b9207cc7374067852239841468433013a3dbc319863f02b5016e2168073013a126c23e812f073a179c3168f7b1b66391436981a309f2019c19d839f01f60b940b7840900a609d4107405987de005e0458833216a0b341658f6c800f32cc0018017000e13b42428059181200041bc8d5680b310dc02c807b0002355c00090370f9a1cfc7428eb304c2071c09986d7070603941a640598002355c21b8059206e1f3439f8eb3227a0764329405980b615dc12989b700b2020202dc151000231e4742873f0f9a43b40f1864d1ab10166250815f2492063c0698597031643c40d681d6800f005c0018cdf000e016c0388acd00b202d404285090126191c1dc4085886e027421680850172104c049850f0c8e062413a86d70655024e21b809d085a021405c81290c8e14e40499024817311ac234900f078e3dbc2b684a10986132426382450c8e46f4160835107e645c41508310816b10b4042803300e6022c6e8884f059a02d40bc80b90186020417b8c2307e2104466b8bea8103104c09f4059806602ec088842d00e602740dc843b1ca21f343e782610e7e1cdc7598133005603f460d808100a208c410c913f094204b47b7819f00b20f3c113854d042217bc1d5844681fb04440dc843b0f9a1cfc0198e511cd620f205dc111085a01cc04e808b0176277442782cd071201641e78c230c5a1aac7b7865f041203f2088c41324b903f613089e902d642842628086810b3be40fd82710afa021481f827b0579030e13a86d702d605fa05cc073013a11a406b8481005e0eb485a408580a2093c0f5407180b602140388d9306f2433c608408580e22c0a033c49b00cd01c6216809d09363dbc80785e7093610b4039809d13ba213c31683cf00cf11f427c83c70da6135202dc09d07fe0214581864d006630b46ca814705b9001e66f85f100b62b340388007017602e40338c12817317c405d84370551001e03880fd000e11240618e850e7e1f3485780b881fb17c4216809d0116213c166805901b2112405c841109b903664fe821c8173368c4b38c9480e317c42168073013a126c7b780d900a2213c0d281a3063601c41e782270a9a070c017407183463be4028849b219e10b4039809d08fa13e41e280fd017201c493583ab1f66102c53e816e81b3433c0038d8f12ce320a003c5f1086e104c0038aab09b9030e5ff8967187902ee028842d00e6027404589dd109e0b3402c83cf044e18b401784e51edd01661058058817326e41e084d4814f44c4153405b8be20214216809d06de3dbc2ee83d31066163402d80a719ce00cc2f884370826001c5558e7b1d0a1d1439f88230f9a186487686f90aad029e5828437000e2ac2042c3d310661674216809d06de3dbc85a90cf01160b3418a85ee802f12540428003159a02e40538b6b16e6005c24d80330852104c5b88c2304c202ec0288ef90afa07ec7bd8f6f194e3cc489e8850817725cc8d48b2d1676101c5b74017893610a400b8b70814f000c04280b9159a337c24d8057085202ec2a780a71daa3022053c0a719c902ee00b8ce481732d345668cdf0172016c673842900ae10542f88033086e40dc93b910b20761f2c13082310502372415280bb0ca605e438b8e94817302e467380c300ae17c40198437206e49dc08c910b20760a5c130826904620a041528c9b17e9030e0198c09028e0b7406140b98a52105408f8383223d005e2b9835f002e3272053c52900a209c47a5857d03d6403c79882a3048e093c0ee811103c1021624a8003010a2d345668cdf19c2029c02b876b1811029e26680a70172029c01981fd00b60b546cb80d9190502e62668033030e308a053c0330bbe029c0fe805b05aa370c05c8e1f1cf6143c28b86b924f62f7a06cc26701b107f61c185f1086e194c298911e814f177c01981fd194609a40538e1f1cf6143c28b86b923322f7a0fec5df006614c46518269014e39ec35c91991755047e01991551845024e0998e4f1d6502160428ce50126133421b81fd048a04cc76f864504ea098c08f805103f6) (ReplayFast.packedGroup 6 0x1960328ce48047406c83081690a8614a40598e5708b2098435c90e10f6a1ebc285807100462d5c9148b54804705a472b8543013610bc202802303e101c601c84151dd1019e002800300ce01c4566407b87de14e44c040718b4e18dc2668071187210f413087cd0fa61cfc0bb87e50ea61b5c03d85a70c6e2dcc2d386470dae2dd428b86e5064501ee8368d1680e3169c31b84cd0072423409190410f9a1cfc06e8752808b08ec13282ad0089019e0028003159a169c5c586370d9a019c038807b16622e2429191b880f716b436684370c6e126c01c83a10826465c81b8c390f9a098493f817722a20fbc4c388690c0a16d42d78403129e26142148df680e318dc24d852924fe1f3427f40679716169c36680390742079c111826100ce26941d3841500ae16b421b81b7220e16d45f983ef0642261a033c415093614a493f909480cb104c81b87cb1b9200e4875881f00ae14f4091903b1ba639ba002c07b00ce08f4033800500f6000c03280a90006001403d806700ca01c47188085000213a42568f850266331c2888f1a810b001403d84370006019c03883a1016a019c672406580e2000405c80651abe30246ad80b1089631a42b1808480cb02e403880ad1afe43a40b0864500c902b64ee8289085a213c05c809b074210dc0568cef04ee02cc092839d0c8a093454a40b98002331403883a1086e33bc05ac64500b101c61d0843700e202a4867901707ce11bc00a897f1f8601f2042c6451ab901c62438001010a01c46d08c35191a19140818d9f14760a9a038cd7f0c8a01c2056c5411afd021686790170576357a033c001000a01ec001843700ce44840568085224218ec049826f223502b689084ec810b172c042863b1991024e2f8847e80cf000c00280930152019a053c0011812359463785670895019e40080668127001403d80031c62024c05380b521fa0e0c83a80ad17222faa056c393015902d6001800500f6024c0538e31016a3cbc099813507420c6205ac003000a01ec04980a71c62000c05a821f194502d61c98d1705b202b61b4881f1735029e01c8fed21d638c4000839319d6029c5f18bcb206e03345f2864d17c1029e04c8497052633c2049ce3107420e4c21b90cf238a066c80b83e70516252400a886722020bf44b7809308de4952049c0011ac22f2c08d829280f701ec5a64085807206f2041c4150ace378441a87ad0f6237243e788128103105401c87b10f5e1f3c05e8ee880f7000c2828cde80cf119c62540058006001456686370b4d0016033805b00062b3466f807b000a086c604407f874210dc02c40058002330c322800480f701ec66f4005874210dc002407b9b26104c8108c2d000235548678dd10a321f3439f89c717b501c667689c11895005e1f78aef219e005a033cce70826016c001803907262b3404a8b8b206e27048cb85550ac21f3461c90410e7e1d4c033815908b612d43b985e304d61e8c3c24067a06e1f3439f8753082600e48208b6b01ba048a02dc8190005008e04d83a30bd610ac0b485430a52395c6ec840508fa0cc2007c16b21bd001e54a83ef044e016c85a4005a19e0162001ca590006001c0028067065a18dc256800f09da200421b863b1fae154c7048c090002013c1a2809b00462d242198eaf1cc237ec02a8f0302f2279413081331946040c7c587350e7239243b781c106e20b1416385ff0996038a007c4ed1c12302402783450002042c00781631e5e008c0818c6708ae3442033c007000a000c659804f19be019c7e6807122422d32038ce09082a01c403d84b9087901ee7978ef9082a3824215809b171e10f43e58dc91cde01ec0bc8455093637e4740847d0762143400f862b079d01c620a843d0f9e1cdc6368bf880cf013c1a28e090c7644840338b2902063f345a982a7168a08dc5904067a2d6338a002c0050929008e160846b0b9100160038005021a32ca002c0070006001465984ed00022d9c7048c09009e3f34007c0011f7a2f22002c007000632cc002800f0046019c038827d16e101c60278e8716e22cb408180710a46191c5ba40719666029c5a940678c8a2dc2011c0231002013c0338cd3020601c403acfbd173101c620a80371b9a05ec5d540679d0e00ac01a8f8f0e6a020c20a8dcd02f20d1468d806702c61b840678c0d18a1019e20a90bf1b99008e0278e870046019c0278e8702c604cc1a28801171e015c038807501a23a64614407580ae026c214849b073a0e6c607850f08821f3c39b8ddf17e501c668d802b06ba01fc5fe4067809e3a1c1a040239d9e3042007cf4f19dd00160278023001e01c40028075010209bc89a806680eb013c03a826f226a02145b6817d164901d62ef8345012640dc3e68e4900e9024e02b876b1b0a45ac63e4005809e3a1c617804f1d0e0d142ef800504de44d45c790370f963724596807ba14e30a2038c04f068a3a1c1e98e8d06c60b0408581e500e2013c1a28ca300ce320c0b1810308ad01c6410855306c6013c1a28e8d0582177c0388ca316762db413291fc80e3015c3b58d1703f231f2007c02300e2003c6c08b6b23ae43b43e58dc9108a35ea011c04f013610a4011807109363dbc0f2807b04de44d4033804f0852126c13791351e5e04cc0f2809b1ede17742f890370f9a1f3c72480830e6e040c7c58deb00aa116418d89c30a4e)) (q (ReplayFast.packedGroup 6 0x19460f800709d9020e230813a80ff2e9c0008b9480cb01c40038cdf004a044c2fa846f08c2263202cc0251cd900e60128c42800f00e403f800300ca026c0238801074637a42ee826100e2302402c8415092a36b431f85f5000e34048718cc080e3009465940658006006c5488039000612146d68b01082a48540324039800600e45668047068900e6001801b00722b340238c1f1bd22004130807101062d5c20a921519fd020e0128cbc80e300940418e3913d900e601c8801090900e601c808109a2000c0238de904c200044068c44807300e403884fb04ca203426d40838bea27b2040c025065901fe283800280f707a48a983f90af501c601284b680cf14a48084065804a2b8a02cc33d00050136178800280732ad40748ad6804b000c01284b109290096012863700060bac24a402b9ef20b0423590ac80470f54025802b0046458407c82cb0b4a0ce2011c06d03620f246f78401004500ae88a8fdb055d00960008cc3011a000a011c2cb01e500762c284710bde113c1ce4017894e0e72001c00314b1004e2a28cc4800f3fcc6f24005a4fe27ea001c003074210dc0028013000e005c011901b0039008e00180050026001c00b9061004a00ac0268c090002085c0118d1b1ad2358c0a483731d6e42ba011d061100210dc04980230c76029a011c0390826008c82084a102c63f3422c80191f2501366728437002e009474380151d5e1ffc7648e87002a3abc85182611c6205a4830880107420acc287804d194610e43e687cb1c922e5c0338064809b01c4683402b886e000c0028013000e005c1d0802b0039008e00083930826008c81b85df18d6481c5ca402b800600140098007002e20047438169214614c41c68015045e2d741308eaf1d420ff477b84d90d021ae421b83a107ce0484087847305de0bcc33185ab0b1219344ed8c7f170a3632012c017074210dc744801d803a3022011c001103e332a00ec3e70216040c4954017a0c202741d08437224201cc21689dd109e0dac1f18289003a09dc80d80b3002e06ac07f8daf216a0ddc322862d04b20e7200bc9dd097a191400b401da0c210b41f19121100200740d9802b004a10b4039836b109e06ac16682b901fe008a015c1b30216339c216807306d60bf4672841309be213c01c881f01b248e4820810309f2140463f892b125224bc49b85d3028624ca012cbb302fa3622011c0d913ba0a24427842d00e60dac0d580ff1b5e42d41bb80f5074210dc026802b0b8e24c4492892703ea314200ec80120c2448421683e3003a0164039836b109e008c4ee828120c210b41f191211002428c13080251a0e364c038c0710f621f3c5568cf8804b01ec0328025175901ee03d80251a2e361c209839315322e5c2ef880f23ba31f203dcd1d1a0a2a6462a406788260e4c54c85df23ba325a032cbf11a3a2a645d040599d12328c6098c2d15322fe200ed061085a0f8c039836b109e44841d08437003a1934026c0590451008e0d580ff182202a43da8823043a304a00ec9dd097a193400bc62d1529001e0098005000610dc0118637000e005c000801d0ffe191c10b843b0f9a1cfc7358484803b005c0038637009a191c00e83bf0a1210ec3e6873f028e1d4a00ec065003a0fec92d8d170f9a09d44e24065807227ec39f87af0ea60e941d38133029a11642a983871a39013600b81b3000e10dc1d086450c8e03b403d4017800e10dc31b83a1009a302400b80010c8a0fa46ab84370c6e1ffc32383a1087a30e43e682610e7e05dc3a986d70d8e38b47538303131225bc18b8e771a2d005e31b804d09b618dc0038c090c8a191c1d08437160e2bfc28b8b010a56005a02dc28b1b81013600386370c8a01fc6098637000e0134322864700fe10dc1d0853907de42d481b884f0f9a082c93f404d800e191421b83a1156218dc02c4007809a001c02d86cd000218dc74e838500023a6a02dc001000e2bba026c49b0c6e001c6048e35152614a48e289cf1c6e13541458ff91c2d001e21b86370742433c3228006804b088481b402380b63392009cb4d0026019c0028003004602d413b804d004a09fc63a87b10a1e1f3c854404da0361054026908b04fd01365c78c29023a305a011c01300ce00140018023009a09bc032404d80ae1dac032804d226a3ef45eb406580ae1dac01c810318da3ef486087350a1e1ebc1d2845921922fa40418b9a8047004c03380050046000a012c4a102c644d400c812b1d5205e426c850f2015008e012827304de302401c83a102d2020407883a7194601942b380231b0d019663e811d173100968518c08804704745ed4013969a000c00280670026008c13b8c0900ca058c0128e9f02f2040c3a440659f7a2eaa009c003000a019c009826f004602b401581228027000c002806700ca008c00284150936000c01c8085002600ac8608f8f1b9a143c39a81790f5e0e9422c84d709aa05b44218c2d0a461b2a009c005082a000c01c90eb015a013489a80130c7613f2009c1ef082a00e48758057171e004c39a874b1f1e421c737877d2135004e20a803921d6015c04b83930f5e0e9c2a980d11856004c12991fe815b02b405ac103024502b620a908b015337845fc4085807202141d28459185e040c7de90c1247e2f72042c4150f5a1edc3d88dc90e761f3c7378f8f0b7230ba038cde11905) (ReplayFast.packedGroup 6 0x1b2410684690afe461a048d1711bda430a023c0471f1202440ea9050815348d41a8839c814f0f7c756400f801e078204dc295171d024e04f84a1073902461ec8f2880631cac6da803080f7149424d8ebb2179014666a8050809f200403d402580fa24b200bc09b1002013c0578de904e605cc00b8025218646941ee8548804b35347e0401d841a461c34283df1f123ccc027809b004a35342c2847104f2080c1038451003a05cc048842501e60b240d782ff2511005e2128016811f12ac712408d9ef20b0434490c2810f159c2c1408184b61d2c802407ba0ce193c0124077830a076c7bb800d1e1901d60698cfa80db0e04043406584ca0fda022c49106a5010e16591ee807f177c569403d87821b6201bd1711bda26da015ca2b15e60ef458940278c9e0b0a007c10102f200cc6e6400380960f7c034400180062b34000864f00510006400800f0c923d3c83381b302160fbc000892a801f00ac01e8b3b004e41845188b5f16e22d6c5b78037001d009e59d803d004e28c45b88b6f007e0ef45b3403d8c2201e40238de904c2009c026803d063e266c41689c916cd00ae0158045022601440218ce30366042c032855f14b2040c498406597b63ef45404051a0c217ea022c029009e00fc7e6804319c6339452c83bd1985010e03a8a468057011c6f48261005201340158ce519c632cc4e48cc28057011c1a28ca31bd23f347c4820d230e00ac269858b06060a84163403d808e37a47e683451f122f4c1ef820d230e00ac00384d30b160c0c32882a1136a00f201cc42307a23b4c028807721a215c4226848105a2169484240318a4a3b92007c2652501000e66f80031811001e8d284cf1e0500168c385bb2221000e0038003159a003c321861102d20014704852f02d2418401c80f100f60aca007d01b1d0e00c40b48f2f1c12418403680450086003c032407b82d20e3411781dd16ba396408740058102126c325864300f60012040c42307ae3ab203dc52f133a3d0410281dc80e3466481386d308e611440624001800210d2036c0011a2501960008d72808b000465840438002311a013c00116d1003e2b38265241d000e3278002800f003c613800f0052009c57e8d7d0c22001c0248044800f010c4008f4f1aa2001c6bf4027801e35f4014806d001e18440328cc520ce3ccc1308027139233ba036cafd001f003c604403d8dd60c42011d11122da46242df85470046023a007c029159a382480d803d001d019604d8423008e01b41ec87a5063501160268c27008719246be8d2b1002010c53d8d7f18f64a0402282611a2a01660b380b2809b011c799829f14ad01264ec8077009e43446a681ba807f108c027862f1e0500f62119191007314bc0b490a31c12026c830901b0ca203c415081e103ba2d740878e59037e150a014c00119a1003e75183eb001d009e4008cb5004b0f7c23c400f9d5a05a4704852f20c21944159400794b60ef462540058a4a109424d90bd0a06065c71b8483001e30fc7d5400380022bec7518c248003000c00d8b4d000e18dc673808d00e200040a384c08003302401e80010a8a00040038647082a016430f4001800200fc0038003000a09c412886470c6e1914024841506422e2c8d085530422089c4cf8952800300940008d2b206e1f343e5873f00ca37240128003000a001c31b864504e209443238321010201b412a802703260e0c0b586d702720a0485080e7017e3dfc5018179178e00e482e4027800e0014012800304e2094405080491eea00a406282150076028a000c0251a56001424d85290002000c03684291dc6041c013403d800e00140588acc804f000c771800704e20944024825523523dd403d8029004e371c1be819d054a089493a40398ade165a017c1ed005d0016038808d007201c4046803f000a1054054803d028e42e201ec5231909001660480050c8a001a01cc03f082a08045c54005811a001c31b8005211a1f343d78039004a0f840034039807e2e2c79d8c82800b023420a8005012600e401f8b8b1382029a01cc093082a01340548039007a387c85c8261026610dc299804d004a001c31b838b070604e40f089991bea074c65f404d804a013469540a98c8e001a049c0710126105401f8007232e40dc82084c10aa61f3422c81330e7e0e1c8368c58800b02340028071015227045c540a980e200fc20a80a7a082118463d40939382338a002c08d093614a400280708003009400080051a49023600184a9000f3394003833300e1021662f8a191a5d001e0018acd000e011c60f8494800f001c0388acd10020214046809318fe17d41098c0e81273614046c085011a024c02190930f621f3c85790f9184e000c02383451945024e04680850006006c021821f21261ec43e790af1816010c84987b10f9e42bc001818d171e12fc594408d8aba000c00d804323462d42042c0850006011c8808ea31946087c66f408599ea157400180472202345c751841919d501fe13284ba80cb0094696404d8a2234b2003cacd1002000c566804700ca307c0388007010a302404685cb009a138c6f087b10f9e45a43d98de30006494403f8453194501fe0018047183e006c2078b22809b000c0498ca308a601fc02640938d8648da046c003008e307c276408580062b34023807122020214651924f189102160018acd008e)))) (q (q (ReplayFast.packedGroup 6 0x15742368f070d86098402c8d10808f00a403280470be212bc4008b3d1946194436e807100d6493c5364071895e11bc2f885ad00ca200408983570d8628742308c5f04ca08ec4ff829f13c101a6024800f00ca12bc0058c1d0842177c2ae846d245e0e6404d404980ca02c42d68029095e0124661400f801e01a4672806300e2034c65940719e9e0192034c05500d101ae523804718cd01a630885ad00ca00a42578d55185a0124237807d1a62200459e865102262b0436e8d95140e2872006ce03001900463938773109a2074008406580062b3202fc5df0c39004630c85af0e1500362ae859a8013002400684210022002624885df084202041b680090eca1a6202bc28f0a5a1f9a008c0110e9d00ee23085bd02ae2fbc0328b9e804744a400ccabf0f75004e2d38cb2801f0f2c67240059f960012005c0b1185d001624590628007000c52c90c70025000e05880290c9e0014014800f07b22ef402a8013004639ac39e8dc90e8a208c28583930052003c8888005095e051c01d858d0006025c56083a908ca1174673842100ae31fc63e8c81018a1b9c07085df0b36002c134861900321b9436240579cd61d043d88de119c9015632480288047003c01482e11a6600a4324800f00520b8401d80851a6100160078029004629940028cb28047339c01d802300aa338c05a8c4880ab00ec0148c7b1afa28643248d7e804700a40078ce70076000c02b8055004634ba02bc02318bd015601d800f0052286432483611a61012e04f808e8077003c8ce8028801f003c009c0031811003e01480030026003c02b803b00aa018c1208d5314ea060c0258e691291015e02b803b801e02ea01bcd8d1f7e3552007d0c70052004c0078bd314b1003e66f800f09be033c661803b203e1cf46e48dcf050a0a0c3dc842100c6025c1ca805f0e8e42ec35286130b2a1f24246848f08f61f743f187f9006e1e6a007c0cf007601a4035901f0e7a354c3e28dc90842003a035cd5100d3033c031806915b635ea034c03b00c610840a78ce0807319046734013802632ca01bc10508c60aac1ad4013802639ac39e87b9016200a4661806315b62e2c7768bcf1b11004e01b8e6b0e7a1ee400980631dda2e2a01bc0b102c900662c78396801f145424581830a5a18547ee400380520f6c0588019001e194466f8155208a1d0c6f180031b2e39e48978d888007006400183db0ca2337c82287431bc633a40aa81171cf2328c0ae838317ce3382001c019001e000c324912f007200dc1218bda80732f546e18d7a806f003c8978037091613da01bc00300d2003c320912f00ee00ec89e80a30e7a1d0c6f187470ca2006402b80790142025c1b68d7510a605d41c188630c9e030c50c80c9006e00e443e8d53017e1c146ac40698162192489e8019001e00ec051874700d234c46998bbf1a561244435836c80d3018462d918e8033003c001852f00d201ac03a80b1003205e4053874b0e7e01c40528bda80e3000c035800f016200640bc80a70e961cfc29780ad18ea01c47b28ca302a6124c4df40718a5e02b463a8070815b01ac03a800f0162364c00c852f000605e4053874d0f7a11142118d5523b2193c6c6401980ea01ac034800f003219245ed40a5a27a26fc13080a50ea62ee45df816b0dae0c3a052d06d014a2efc7b28b98803314bc8cc815f204e415482e86810d661ab400c80d51b6211cc1da80ad0af2361a056c6ad09c2054c0568c7519c902b62bc8d1a814f39bc4d584211b1101d629780a72332057c058806b001e000c03c86510c9e3ab403a8e2d22a210340bc8f2302a6328c1c1831d19d1029e058806b00d2000c01d913d00ee028c39e87b900c2193c5df8d2317b247645e4406b801e44ba034c03b027a028c0018dc3022a003c39e87410f721ec43278069016244bc03b406980d24764035912f0c92361a035cde7225e34b46918d5280d344bc6c2400f801e01a4033c3dd19c5003e221800e804f177c4d9400f80ce1924001803b001e1904035802707a2328c05380ad0e363542056d0a50e363552053cd811b26355c361904504d202b2013c0270c9200ec6998d31071e34aa035c641001e009c324800300d6029c2108d311a5628648228fa918be1cf41188dc914d1029e0138d3280d7190400783d119ce01ac0014077814e3622007c0030266055489e815319460e0c0078be70842107c0588d9880cf000c03b8133227a054c3208ca30706003c03385f280ef01dc01386411a661904001803b07a2355c20d80a30e7a1cfc4238ee91b12057c053cdc317b901de001806907a201ae38d8cc280d332cc013c6490b4d000e01486490052033c67280d114b2000c1ef8cb2800732cc2ef8421230e2fb4106804b0aa61a14001802708e21144034806b199a328a035c19300d60a0467080771755000e10691870d0a154c2978ccd1946029c001837d05920afc06c816b0322077489e8367061220ea06ccca31db632aa069c1811dd9034603083db0051033e0588ce6819b10b403990cf13ba213c719820b1cbd032663e8145173103165fc8f9918f9030e53f8d8517b209246be40bf92be390c5e8400f801e077205ec49102821af428e40218d7a008205dcadb19c102e62b38082816b158c7c140b18c8200a2056cfa91c261d142d8825680eb14bc2508074814f029c1fe816b133a) (q (ReplayFast.packedGroup 6 0x2964008818f1ba229540658281003a36546cb8d590047177c8e1401d8002192452a8dd1003a006c52c8ce119ca330c0138ce68023000403c802d0c9e007421380310c920044039884f13ba0a7414c804509020f3c85a822b0c5a196c034803d024a01d41a6830d19450046000801d005a14dc3278649084e010c00d8a590b5200446c58d911b2a365c6188d831ab21454245805d0b2224143cc40118002193c21380430b5200740168537002230a46c48d851aa638bc7454011803a00b429b864f00461bc40088c2b1b1e38bc08440118002193c21380430b520074016853700461bc43248011185a364c6aa8e2f009d0046000801d0c9e00b429b80230de2006c52c80491aae354403080108093000421380310086008c00d8a590c92007432782d3005a14dc37880271b02144c35e89970dba45441bf831c808b197433086630bde012a01bc00100e607141e7402d8002193c2138043012609342ee805119e6008c00e86f10c920134036802d006e01140248b01066634ba024c00100362964013807d06662ac40248aee80fb000400d8c1d1a4a012628d8049106500b66c38c2d1b261b94016406d8002192400e864f00a2109c04985dd00860934026801b14b218940368d8d1b0e364c4d98d5480db000400e84270c9e18943248cf300a2024c2ee8043049a013401186f10036296403680611852354c7df8d8480db000400d8a59160a355c7fd8c2e80cb009c57740618dca01840168c2a80c300043728625004e3084016c51b005901360008427003629646c58d911b2a365c5838333012a34d431281ff1ab216441dd87f109ce263a022caff066634b201bcb05066634ca018c00100de067c0634005883a001472140238002109c14581a10195002e0308cb28007149403c80010ca200dc4e78431009a010c00e80590936002c0238023000601c403689dd05a600c4707829d053605bc7d5834305e900de03c8001139e10c40268043003a200432880190046002c8308047010201c44ee82d305820a7417a40218476254200cc05906ea006431e805519be00dc02c8021171e2fe46168c31183a0cd405e4021803218f402a8cdf006e01646598045004233a2022cbdb010618e4560402180fa02e462440198c9e194402c837500aa337c00c8b8f185630b46188c1d092205040104019800200dc02c837500aa006c0858a590ca210c40218cdf0032213c54f817900ca01142908103125d006608983eb00320d5c4c14037806e3cba03fc07f00010206000829b053e44146df407f815e3af405940378002016401b82ec80fb1af45c78bbf173214840a58567183101166c18c851b2a2f7c92c8d34803f1484022401d8052000403e84310346032c1468649000201e40d184a7003e04c40378073086201a40b8801d09060d6203ed1d30001007603c8661003901ee13985c280f3027400040778226180c044839c80eb0d9c09381aa80e3196463b406d87a22a7a024c6e5083a109c04e8073109e27743278179050201243fb805e80d705c418240478ca21494320804680d30274213839c809f1b940274067884e3b22032c431013a01cc312884f09f213d41e7824d1299016602c8000808f109424d8003008e0074241807b059e1bb2031c16b00d90166014834b0ca200a202bc073109e42d41b580ff01bd013e2c88a2080231b942ef841d095e122c28986bd121a243c51180111c4e287a026c1a723d9012627884f3091211dc23a894c806f109c0d182db0ff603ac065402d9332110c4c4402595ba289c68d8adf15ae16dc56a4023a2e245447d5400b813a117a000c00116990026372841d0a361fd2001c00b073900060048cdf0162002400180b70002339a00bc6bf00fd003e1328e5280170b5c01b8502801302c4673800b03660194257800f022a00247c48cdb02e50026007800b001201542578065001e045400581b306ea01f41fa8a80801f0154007800b036601942578049002e320414a8ca3055a008c016810b124e023423780248047003c6408065005212bc026804f0c9e35546988c051b19005e210800f00ca00a42578097002e0a5465186c300ae0134027864f18ce317c0118c7e80af003c014800b036612bc523810b0206386449a40178bbe002c03282951946005c02b8ce0802f002c0148065029618440d984af002e194413286c3249e0ab469a8c0724510126007800b0366019401484af17322f6c1ba8bbf231a1ed428580870bb5011e33084a5006e0b8c2814037894a1abc1ce401d8cc617bc15b40199b2600dc540400f90020192005c00f0016339432180288017002c671400f819e0194014800b001e2004527400f80ca302402c8c09001e07bc2ef842100ca00a42f8800b095e025c18386c30032007422c846f0b0a3c0c04683010266011c1e6849109162f645eb83dd225d011e15688ce803b0194014800b003a193c697401d80ce469200cc23900c9003e007924f1945003e59e8064801700a403284af012e003c2f880b1008e106c03180490016006460e801d0916005c614401d801e011c02480970836018c2f8800b0032307405885ad00ca00a425780b70fe200745204049819e01940318eed0f76392402486c300b32cf465140498bbe16b42cd85fd04c237ec7038356803300647764047801e02c4032804900d2011c6ab8d250bbe) (ReplayFast.packedGroup 5 0x19c59e807f006a0c940fb8133007601342fa8b1919e21fbc67c404d800217c400d8a59072232dc4cb8513009900ee000801b14b2200401a80111a3a32fc2f88b19007633c2025c00113ba000400d8a590052000c328864100b2193c0188ad315162c02024c0290006193c328864100b201245854037800200a421380cb13ba36fc0018059005e190432886f10c9e010c00d8a5903a207240e7807f1e8e0bcc8fd8ead1312005c19f80f70df20082017c001084e016a007c0010c8201642138011003647ec1f58dbf019a003c01b8068805b01e4330865f01ae00ba011c02d163900865738b15001a2c4200fc0010022006c52c8a9d154e008c55240198002004400d8a590032007c54e8027154d007e20b925715ed00665888aa5082e2bd2001c0031599005e00080290c82193c3288011003629645548b1f163a2c3c71d8af88013000401486410c9e1944008801b14b22a8c6c58b151612026424886bd0fe20034579862515cd001e55e8ac318fe2b140138ab88007000403c85f10052109c02180110036200400186510c9e190403f804518fe007c8328057045a001c00c8375001205cc03b804b002a02ac12f8dbf06d6276c14e806b002d001e000864f0c820044213906500ae08b402288010086006c29280070096044c12f869b13b5007e000807910020114213807f0c8219442f88011003e09cc1508ca3015205cc010804f058d007e0008079008a109c03f86410c9e194440080111bd200546df836b053a01ac00f8ca302e6008411f804f85723bd47d5804a804301e400084270782132c36d807100d1007e0008427002237a400a836b1b7e37ec021801b20c20064007804b2365005e33e8e1d0691003e000822b0a9a38cc0344009802201ec6f44003800201e40148801084e010c008801b14b219443278045000600641ba804b00ee097c01080010022006c52c8d0119da303c5d7801f1971000e000842700fe04cc32786510022006c52c906100a2000c6808c0f1952099402740038002006c52c823b0abe41843288003182a005c601400380020044328864f0c82418402885f1003629640078d1d195a002468b810b0005003e11d855f01b61ddc0074051971e2ed45d78ba30abe092a027c0db055a1d6c3cf81de80970b347d24011802200a2024c00100362964024804b06662c342db8af08097012c693403195d22b9c0188aec809b349c69c804b9a6e009c69e402d805a2bb2024cd3f06662c3a022c001084e031c0658015053237a201ec55d183100c6570802715d500b657c85b7163d00ae0068ad280231944008401d962a00ac58840118c82000432484270036))) (q (q (ReplayFast.packedGroup 4 0x5c09980090006005404580050052190401f82810036296400f801d001a05ac57581a91619005e00080090006005404580050052190401f82810036296400b8019003e003486b8aea801b000400d8a59001a017c639881d065e29f200fce050bfa2bac40787c700bd00660008017000600540458029005e001414c829d00b217c432086510de2004400d8a5905fa006418982e905ce0784297801d0dba27c200ec5f1005613aa00ccad5001a2b7a00bc001000600a400a884f032a022c039800505320a7421380430d721afc56380010022006c8f8834d0562453c029802c8013000403c8003002a022c014802f000a0a64327864100b2109c008801b14b2008400486bf0a5e345c0358062802b000400280290006190401f82810c9e194402c801b14b200c400f83930046001c6f387b50f5a208c00c8af30c362c52003c099163625dc5884005800200a4001802f0c9e19442f8864100b2109c021801b14b236fc4ee80cb002a01bc0bc8037007600d414f8de90062012c17c837b115e001c4d6801d04ca0094020813302d6005c02486bd0a26001401e8b1a808307841a784430a5e03040208a12807700040148427000600bc0218198806b00040148dbf00de109c06589dd0006016401786410ca2193c008801b14b20a94130804b1002) (ReplayFast.packedGroup 3 0x4014801b14b2000c02c8641000a193c31280070ca20024006802900060014003864f1601003657f8065160900260148003000a2c1c003c64f10022cf43288f031bf6024404682990002109c01780430196072c0e4808105ea3d1a002c0010052000c2f884270c9e0014033807f008a07340ca800f0889001600080290006193c328864100b2004400d8a59007e00145768b1f15522c5c58e839322ea379a002c0050052000c320803f0502193c02c801100122ba45528393000d00260008005050200a40018641003629640048017001a1af435f801500be20743d78de715aa05ac572401595be05ac586400d8002)) (q (ReplayFast.packedGroup 2 0x296400180950fe200446708497004e2f7a003c00100f2000c67280950022006c52c80070c9e00140048b8f001a30ac61087f10922125c6138047185100364f180098072001c0028cc300222eac000801b14b2000c3278033026e028c39e87b923b2338a003c01300050016000864f0c49000e014864919ca) (ReplayFast.packedGroup 1 0x154014800119ca001c00580028003190467380051986193c671800700b2194467280010036))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok24568 : (runProg 6 (evenMask 217) (s24568,get4 s24568 0) p24568).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.H2 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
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
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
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
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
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
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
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
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z732 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z733 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z744 := (m.upC 14 0 [6, 30, 46] (by decide))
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
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z770 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z802 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z833 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z852 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z878 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z909 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z914 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z916 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z935 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z951 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z973 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z977 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1004 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1009 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1012 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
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
  have Z1148 := (m.sepC 22 (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1168 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1346 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.pinC 26 0 (by decide))
  have Z1361 := (m.pinC 26 1 (by decide))
  have Z1363 := (m.upC 26 0 [27, 30] (by decide))
  have Z1364 := (m.upC 26 0 [27, 18] (by decide))
  have Z1377 := (m.lowC 26 0 [27, 24, 30, 18, 10, 58] (by decide))
  have Z1379 := (m.upC 26 1 [27, 30] (by decide))
  have Z1380 := (m.upC 26 1 [27, 18] (by decide))
  have Z1381 := (m.upC 26 1 [27, 10] (by decide))
  have Z1388 := (m.upC 26 1 [30, 10] (by decide))
  have Z1390 := (m.upC 26 1 [18, 10] (by decide))
  have Z1393 := (m.lowC 26 1 [27, 24, 30, 18, 10, 58] (by decide))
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
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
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
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1881 := (m.upC 36 0 [38, 4] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 32] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1897 := (m.upC 36 1 [38, 4] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1899 := (m.upC 36 1 [32, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1903 := (m.upC 36 1 [52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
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
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2032 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2037 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2136 := (m.upC 41 0 [45, 57, 9] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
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
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2350 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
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
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2403 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2407 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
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
  have Z2438 := (m.upC 47 0 [46, 45, 63] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2443 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2445 := (m.upC 47 0 [46, 63, 15] (by decide))
  have Z2449 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2451 := (m.upC 47 0 [45, 63, 15] (by decide))
  have Z2455 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2555 := (m.upC 49 0 [51, 57, 33] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2558 := (m.upC 49 0 [53, 57, 33] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2581 := (m.upC 49 1 [51, 57, 33] (by decide))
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
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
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
  have Z2714 := (m.upC 52 0 [54, 60, 36] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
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
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2831 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2842 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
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
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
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
  have Z3158 := (m.sepC 61 (by decide))
  have Z3160 := (m.upC 61 0 [60, 63, 53] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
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
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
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
  have Z3288 := (m.lowC 63 0 [62, 61, 55, 47, 31] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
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
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3483 := (m.bitC 16 3 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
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
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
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
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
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
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3887 := (m.bitC 63 0 (by decide))
  have Z3891 := (m.bitC 63 4 (by decide))
  have Z3978 := (m.poolC true [7, 13] [4] 1 0 (by decide))
  have Z3979 := (m.poolC true [7, 13] [32] 0 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z4000 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4009 := (m.poolC true [7, 35] [4] 0 0 (by decide))
  have Z4010 := (m.poolC true [7, 35] [4] 1 0 (by decide))
  have Z4011 := (m.poolC true [7, 35] [32] 0 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4021 := (m.poolC true [7, 47] [4] 0 0 (by decide))
  have Z4022 := (m.poolC true [7, 47] [4] 1 0 (by decide))
  have Z4023 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4024 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 49] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 50] [32] 0 1 (by decide))
  have Z4039 := (m.poolC true [7, 59] [32] 0 0 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4264 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4284 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [19, 49] [32] 0 1 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [21, 49] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4424 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [25, 49] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4463 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4504 := (m.poolC true [28, 59] [32] 0 1 (by decide))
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
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [47, 49] [32] 0 1 (by decide))
  have Z4653 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4656 := (m.poolC true [47, 50] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4669 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [32] 0 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [49, 59] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [49, 61] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [49, 62] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [50, 59] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 61] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 49] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 49] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 50] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 50] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 49] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 50] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 41, 49] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 42, 50] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 47, 50] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 49, 59] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 49, 61] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 50, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 49, 61] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 49, 61] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 49, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [41, 49, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z6421 := (m.poolC false [20, 43] [24] 0 0 (by decide))
  have Z6422 := (m.poolC false [20, 43] [24] 1 0 (by decide))
  have Z6423 := (m.poolC false [20, 43] [58] 0 0 (by decide))
  have Z6424 := (m.poolC false [20, 43] [58] 0 1 (by decide))
  have Z6718 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 20] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 45] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 20, 46] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 20, 63] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 45] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 45, 54] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 46, 53] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 43] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 20, 45] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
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
  have Z6999 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 45, 54] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 46, 51] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 46, 53] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 12, 20] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 12, 43] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 15, 20] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 45] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 20, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 20, 39] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 20, 43] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 20, 45] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 20, 46] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 20, 51] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 20, 53] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 20, 54] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 29, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 45] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 43, 46] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 43, 53] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 43, 54] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 45, 51] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 45, 53] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 45, 54] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 46, 54] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [12, 17, 39] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [12, 17, 43] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [12, 17, 46] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 51] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [12, 17, 54] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [12, 17, 63] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [12, 20, 29] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 20, 33] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [12, 20, 43] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [12, 20, 46] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 20, 51] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [12, 20, 53] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [12, 20, 63] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 29, 33] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [12, 29, 43] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 29, 51] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 33, 43] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 33, 45] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 33, 53] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 33, 54] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 33, 63] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [12, 34, 43] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 34, 45] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 34, 63] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 43, 45] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [12, 43, 53] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [12, 43, 54] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [12, 43, 63] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 45, 51] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 45, 54] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 46, 51] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 46, 53] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 46, 54] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 51, 53] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [12, 53, 54] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 53, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 20, 29] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 20, 34] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 20, 39] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 20, 43] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 20, 45] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 20, 46] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 20, 53] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 20, 54] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 20, 63] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 29, 43] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 43, 45] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 43, 53] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 45, 54] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 46, 54] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 20, 45] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 20, 46] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 20, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 45, 46] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 45, 54] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 45, 63] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 46, 51] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 46, 53] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 46, 54] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 46, 63] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [20, 29, 34] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [20, 29, 43] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [20, 29, 45] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [20, 29, 46] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [20, 29, 54] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [20, 33, 45] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [20, 33, 46] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [20, 33, 54] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [20, 33, 63] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [20, 34, 43] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 34, 45] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 34, 46] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [20, 34, 63] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [20, 39, 43] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [20, 39, 45] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [20, 39, 46] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [20, 39, 54] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [20, 39, 63] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [20, 43, 45] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [20, 43, 46] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [20, 43, 53] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [20, 43, 54] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [20, 43, 63] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [20, 45, 46] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [20, 45, 51] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [20, 45, 53] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [20, 45, 54] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [20, 45, 63] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [20, 46, 51] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [20, 46, 53] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [20, 46, 54] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [20, 46, 63] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [20, 51, 54] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [20, 51, 63] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [20, 53, 54] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [20, 53, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [20, 54, 63] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [29, 43, 46] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 43, 53] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [29, 45, 54] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [29, 46, 51] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 45, 54] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 46, 53] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 46, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 45, 54] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 46, 53] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 54, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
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
  have Z7835 := (m.poolC false [45, 46, 54] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [45, 51, 54] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [45, 53, 54] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [46, 51, 63] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [46, 53, 54] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [46, 54, 63] [] 0 0 (by decide))
  intro h8 h21 h36 h38 h44 h72 h74 h85 h88 h102 h108 h120
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u21 := negOk (f:=f) (i:=21) (fun eq => h21 ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u1 := Z1
  have u65 := Z2
  have u24 := (R u88 Z1201 88)
  have u27 := Z1360
  have u91 := Z1361
  have u37 := Z1871
  have u101 := Z1872
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u25 := (R (R (R (R Z6421 u21 21) u44 44) u85 85) u108 108)
  have u89 := (R (R (R (R Z6422 u21 21) u44 44) u85 85) u108 108)
  have u59 := (R (R (R (R Z6423 u21 21) u44 44) u85 85) u108 108)
  have u123 := (R (R (R (R Z6424 u21 21) u44 44) u85 85) u108 108)
  have u10 := (R (R (R (R (R Z7220 u21 21) u44 44) u74 74) u85 85) u108 108)
  have good : Claims4 f s24568 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3780,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z914,Z5506,Z914,Z914⟩,⟨(R u101 Z1897 101),Z7410,(R u101 Z1897 101),(R u101 Z1897 101)⟩,(R (R Z2779 u38 38) u56 56)⟩,⟨⟨(R (R Z166 u8 8) u36 36),(R (R Z4044 u8 8) u72 72),(R (R Z166 u8 8) u36 36),(R (R Z166 u8 8) u36 36)⟩,⟨Z1148,(R (R Z6866 u44 44) u108 108),Z1148,Z1148⟩,⟨(R (R Z2219 u108 108) u123 123),(R (R Z7549 u44 44) u108 108),(R (R Z2219 u108 108) u123 123),(R (R Z2219 u108 108) u123 123)⟩,(R u121 Z2978 121)⟩,⟨⟨Z565,Z4620,Z565,Z565⟩,⟨(R Z1496 u89 89),(R (R Z7018 u44 44) u108 108),(R Z1496 u89 89),(R Z1496 u89 89)⟩,⟨Z2427,(R (R Z7629 u21 21) u85 85),Z2427,Z2427⟩,Z3274⟩,⟨⟨Z732,(R (R (R Z4861 u8 8) u36 36) u72 72),Z732,Z732⟩,⟨Z1644,Z7166,Z1644,Z1644⟩,⟨Z2588,(R (R Z7821 u44 44) u108 108),Z2588,Z2588⟩,Z3512⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3823,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u27 Z954 27),Z5846,(R u27 Z954 27),(R u27 Z954 27)⟩,⟨(R u37 Z1974 37),(R (R Z7454 u44 44) u108 108),(R u37 Z1974 37),(R u37 Z1974 37)⟩,(R u120 Z2836 120)⟩,⟨⟨Z247,Z4284,Z247,Z247⟩,⟨(R u120 (R u88 Z1242 88) 120),Z6926,(R u120 (R u88 Z1242 88) 120),(R u120 (R u88 Z1242 88) 120)⟩,⟨(R u101 Z2311 101),(R (R Z7579 u21 21) u85 85),(R u101 Z2311 101),(R u101 Z2311 101)⟩,(R u57 Z3112 57)⟩,⟨⟨Z645,Z4732,Z645,Z645⟩,⟨Z1513,(R (R Z7055 u21 21) u85 85),Z1513,Z1513⟩,⟨Z2451,Z7723,Z2451,Z2451⟩,(R u120 Z3308 120)⟩,⟨⟨Z764,(R (R Z4901 u8 8) u72 72),Z764,Z764⟩,⟨Z1712,Z7319,Z1712,Z1712⟩,⟨Z2630,Z7840,Z2630,Z2630⟩,Z3604⟩⟩,⟨⟨⟨(R u10 (R u1 Z43 1) 10),Z3866,(R u10 (R u1 Z43 1) 10),(R u10 (R u1 Z43 1) 10)⟩,⟨(R Z1012 u24 24),(R (R Z6786 u44 44) u108 108),(R Z1012 u24 24),(R Z1012 u24 24)⟩,⟨(R (R (R (R Z2037 u8 8) u36 36) u38 38) u56 56),(R (R Z7490 u21 21) u85 85),(R (R (R (R Z2037 u8 8) u36 36) u38 38) u56 56),(R (R (R (R Z2037 u8 8) u36 36) u38 38) u56 56)⟩,(R u120 (R u88 Z2895 88) 120)⟩,⟨⟨Z326,Z4416,Z326,Z326⟩,⟨(R (R Z1358 u74 74) u89 89),Z6956,(R (R Z1358 u74 74) u89 89),(R (R Z1358 u74 74) u89 89)⟩,⟨(R Z2355 u38 38),(R (R Z7597 u21 21) u85 85),(R Z2355 u38 38),(R Z2355 u38 38)⟩,Z3174⟩,⟨⟨(R u10 Z678 10),(R (R (R Z4758 u8 8) u36 36) u72 72),(R u10 Z678 10),(R u10 Z678 10)⟩,⟨Z1544,Z7092,Z1544,Z1544⟩,⟨(R u57 Z2499 57),Z7759,(R u57 Z2499 57),(R u57 Z2499 57)⟩,Z3375⟩,⟨⟨(R Z798 u8 8),(R Z5117 u36 36),(R Z798 u8 8),(R Z798 u8 8)⟩,⟨(R Z1788 u36 36),Z7356,(R Z1788 u36 36),(R Z1788 u36 36)⟩,(R u120 Z2678 120),Z3661⟩⟩,⟨⟨⟨(R u1 Z100 1),(R (R Z4004 u8 8) u72 72),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1095,(R (R Z6815 u21 21) u85 85),Z1095,Z1095⟩,⟨(R u10 Z2135 10),Z7526,(R u10 Z2135 10),(R u10 Z2135 10)⟩,(R u121 Z2940 121)⟩,⟨⟨(R u10 Z478 10),Z4520,(R u10 Z478 10),(R u10 Z478 10)⟩,⟨(R u27 Z1403 27),Z6992,(R u27 Z1403 27),(R u27 Z1403 27)⟩,⟨Z2388,(R (R (R (R Z7613 u21 21) u44 44) u85 85) u108 108),Z2388,Z2388⟩,Z3210⟩,⟨⟨Z705,(R (R Z4811 u8 8) u72 72),Z705,Z705⟩,⟨(R u91 Z1585 91),Z7133,(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨Z2555,Z7785,Z2555,Z2555⟩,Z3443⟩,⟨⟨(R Z829 u72 72),Z5406,(R Z829 u72 72),(R Z829 u72 72)⟩,⟨Z1860,Z7384,Z1860,Z1860⟩,(R u37 Z2706 37),Z3721⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3789,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z926,Z5596,Z926,Z926⟩,⟨(R u101 Z1903 101),(R (R (R (R Z7416 u21 21) u44 44) u85 85) u108 108),(R u101 Z1903 101),(R u101 Z1903 101)⟩,(R u120 Z2790 120)⟩,⟨⟨(R Z188 u72 72),Z4112,(R Z188 u72 72),(R Z188 u72 72)⟩,⟨(R u88 Z1180 88),Z6875,(R u88 Z1180 88),(R u88 Z1180 88)⟩,⟨Z2276,Z7553,Z2276,Z2276⟩,(R u121 Z2982 121)⟩,⟨⟨Z608,Z4664,Z608,Z608⟩,⟨Z1501,Z7022,Z1501,Z1501⟩,⟨Z2432,(R (R Z7690 u44 44) u108 108),Z2432,Z2432⟩,Z3283⟩,⟨⟨Z744,(R (R (R Z4867 u8 8) u36 36) u72 72),Z744,Z744⟩,⟨(R u88 Z1649 88),Z7172,(R u88 Z1649 88),(R u88 Z1649 88)⟩,⟨Z2592,(R (R Z7825 u44 44) u108 108),Z2592,Z2592⟩,Z3540⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3833,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u91 Z979 91),(R (R Z6724 u44 44) u108 108),(R u91 Z979 91),(R u91 Z979 91)⟩,⟨(R u101 Z1995 101),(R (R Z7469 u44 44) u108 108),(R u101 Z1995 101),(R u101 Z1995 101)⟩,(R u120 Z2842 120)⟩,⟨⟨(R Z272 u38 38),Z4308,(R Z272 u38 38),(R Z272 u38 38)⟩,⟨(R u10 Z1321 10),Z6931,(R u10 Z1321 10),(R u10 Z1321 10)⟩,⟨(R u101 Z2320 101),(R (R Z7584 u21 21) u85 85),(R u101 Z2320 101),(R u101 Z2320 101)⟩,(R u121 Z3136 121)⟩,⟨⟨Z665,(R (R Z4739 u8 8) u72 72),Z665,Z665⟩,⟨Z1517,(R (R Z7069 u21 21) u85 85),Z1517,Z1517⟩,⟨Z2465,Z7737,Z2465,Z2465⟩,Z3321⟩,⟨⟨Z772,(R Z4956 u36 36),Z772,Z772⟩,⟨(R Z1737 u38 38),(R (R Z7324 u21 21) u85 85),(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨(R Z2645 u123 123),Z7848,(R Z2645 u123 123),(R Z2645 u123 123)⟩,Z3619⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3880,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1018,Z6800,Z1018,Z1018⟩,⟨(R u57 Z2070 57),(R (R (R (R Z7494 u21 21) u44 44) u85 85) u108 108),(R u57 Z2070 57),(R u57 Z2070 57)⟩,(R u120 (R u88 Z2901 88) 120)⟩,⟨⟨(R Z349 u72 72),Z4444,(R Z349 u72 72),(R Z349 u72 72)⟩,⟨(R u91 Z1379 91),(R (R Z6961 u21 21) u85 85),(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨Z2362,(R (R Z7601 u21 21) u85 85),Z2362,Z2362⟩,Z3194⟩,⟨⟨(R u10 Z683 10),(R (R (R Z4774 u8 8) u36 36) u72 72),(R u10 Z683 10),(R u10 Z683 10)⟩,⟨Z1548,(R (R Z7098 u21 21) u85 85),Z1548,Z1548⟩,⟨(R u121 Z2519 121),Z7767,(R u121 Z2519 121),(R u121 Z2519 121)⟩,Z3382⟩,⟨⟨Z804,Z5132,Z804,Z804⟩,⟨Z1813,(R (R Z7363 u44 44) u108 108),Z1813,Z1813⟩,(R u120 Z2684 120),Z3670⟩⟩,⟨⟨⟨(R u65 Z116 65),(R (R (R Z4010 u8 8) u36 36) u72 72),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1115,Z6835,Z1115,Z1115⟩,⟨Z2148,Z7533,Z2148,Z2148⟩,(R u57 Z2947 57)⟩,⟨⟨(R u10 Z483 10),Z4536,(R u10 Z483 10),(R u10 Z483 10)⟩,⟨(R u91 Z1424 91),Z6997,(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨Z2398,(R (R (R (R Z7617 u21 21) u44 44) u85 85) u108 108),Z2398,Z2398⟩,Z3245⟩,⟨⟨Z712,(R (R (R Z4828 u8 8) u36 36) u72 72),Z712,Z712⟩,⟨(R u91 Z1592 91),(R (R Z7145 u44 44) u108 108),(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨Z2565,Z7795,Z2565,Z2565⟩,Z3465⟩,⟨⟨(R u65 Z859 65),Z5443,(R u65 Z859 65),(R u65 Z859 65)⟩,⟨Z1867,Z7389,Z1867,Z1867⟩,(R u101 Z2734 101),Z3743⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3811,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z932,(R Z5710 u36 36),Z932,Z932⟩,⟨(R u37 Z1960 37),(R (R Z7420 u21 21) u85 85),(R u37 Z1960 37),(R u37 Z1960 37)⟩,Z2806⟩,⟨⟨(R Z192 u72 72),Z4204,(R Z192 u72 72),(R Z192 u72 72)⟩,⟨Z1194,(R (R Z6894 u44 44) u108 108),Z1194,Z1194⟩,⟨(R u37 Z2285 37),Z7557,(R u37 Z2285 37),(R u37 Z2285 37)⟩,(R (R Z3076 u44 44) u59 59)⟩,⟨⟨(R Z616 u108 108),Z4672,(R Z616 u108 108),(R Z616 u108 108)⟩,⟨Z1505,Z7027,Z1505,Z1505⟩,⟨Z2437,(R (R Z7698 u44 44) u108 108),Z2437,Z2437⟩,(R u120 Z3292 120)⟩,⟨⟨Z753,(R (R Z4883 u8 8) u72 72),Z753,Z753⟩,⟨Z1659,(R (R Z7307 u21 21) u85 85),Z1659,Z1659⟩,⟨Z2600,(R (R Z7829 u44 44) u108 108),Z2600,Z2600⟩,Z3568⟩⟩,⟨⟨⟨Z35,Z3841,Z35,Z35⟩,⟨Z989,(R (R Z6741 u44 44) u108 108),Z989,Z989⟩,⟨(R u101 Z1999 101),(R (R Z7473 u44 44) u108 108),(R u101 Z1999 101),(R u101 Z1999 101)⟩,Z2850⟩,⟨⟨(R (R Z296 u72 72) u102 102),Z4344,(R (R Z296 u72 72) u102 102),(R (R Z296 u72 72) u102 102)⟩,⟨Z1344,(R (R Z6939 u44 44) u108 108),Z1344,Z1344⟩,⟨Z2332,(R (R Z7589 u21 21) u85 85),Z2332,Z2332⟩,(R u121 Z3143 121)⟩,⟨⟨Z670,(R (R Z4745 u8 8) u72 72),Z670,Z670⟩,⟨Z1527,Z7080,Z1527,Z1527⟩,⟨Z2477,(R (R Z7751 u44 44) u108 108),Z2477,Z2477⟩,Z3341⟩,⟨⟨Z776,Z5072,Z776,Z776⟩,⟨(R Z1759 u102 102),(R (R Z7329 u21 21) u85 85),(R Z1759 u102 102),(R Z1759 u102 102)⟩,Z2651,Z3635⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z3978 u8 8) u72 72),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u88 Z1027 88),(R (R Z6807 u21 21) u85 85),(R u88 Z1027 88),(R u88 Z1027 88)⟩,⟨(R u121 Z2100 121),(R (R Z7498 u21 21) u85 85),(R u121 Z2100 121),(R u121 Z2100 121)⟩,(R u120 (R u88 Z2905 88) 120)⟩,⟨⟨(R u10 (R u1 Z411 1) 10),Z4464,(R u10 (R u1 Z411 1) 10),(R u10 (R u1 Z411 1) 10)⟩,⟨(R u91 Z1390 91),(R (R Z6967 u21 21) u85 85),(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨Z2371,(R (R (R (R Z7605 u21 21) u44 44) u85 85) u108 108),Z2371,Z2371⟩,Z3200⟩,⟨⟨Z687,(R (R Z4793 u8 8) u72 72),Z687,Z687⟩,⟨(R u27 Z1554 27),(R (R Z7102 u21 21) u85 85),(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨Z2537,(R (R Z7776 u44 44) u108 108),Z2537,Z2537⟩,Z3390⟩,⟨⟨Z810,Z5165,Z810,Z810⟩,⟨Z1845,Z7369,Z1845,Z1845⟩,Z2688,Z3692⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R Z4021 u8 8) u72 72),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u88 Z1134 88),Z6845,(R u88 Z1134 88),(R u88 Z1134 88)⟩,⟨(R (R Z2166 u74 74) u108 108),Z7538,(R (R Z2166 u74 74) u108 108),(R (R Z2166 u74 74) u108 108)⟩,(R u57 Z2951 57)⟩,⟨⟨(R u27 Z531 27),(R Z4556 u36 36),(R u27 Z531 27),(R u27 Z531 27)⟩,⟨(R u91 Z1429 91),Z7003,(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨Z2406,(R (R Z7621 u21 21) u85 85),Z2406,Z2406⟩,(R Z3262 u123 123)⟩,⟨⟨(R Z719 u74 74),(R (R Z4847 u8 8) u72 72),(R Z719 u74 74),(R Z719 u74 74)⟩,⟨Z1606,(R (R Z7155 u44 44) u108 108),Z1606,Z1606⟩,⟨Z2577,(R (R Z7799 u44 44) u108 108),Z2577,Z2577⟩,Z3475⟩,⟨⟨Z894,Z5461,Z894,Z894⟩,⟨(R u37 Z1879 37),Z7396,(R u37 Z1879 37),(R u37 Z1879 37)⟩,Z2753,Z3749⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3817,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z936,(R Z5776 u36 36),Z936,Z936⟩,⟨(R u37 Z1970 37),Z7438,(R u37 Z1970 37),(R u37 Z1970 37)⟩,(R Z2827 u56 56)⟩,⟨⟨(R u37 (R u1 Z212 1) 37),Z4264,(R u37 (R u1 Z212 1) 37),(R u37 (R u1 Z212 1) 37)⟩,⟨(R u120 (R u88 Z1231 88) 120),Z6921,(R u120 (R u88 Z1231 88) 120),(R u120 (R u88 Z1231 88) 120)⟩,⟨Z2299,Z7562,Z2299,Z2299⟩,(R (R Z3102 u108 108) u123 123)⟩,⟨⟨Z622,Z4700,Z622,Z622⟩,⟨Z1509,Z7031,Z1509,Z1509⟩,⟨Z2444,(R (R Z7714 u44 44) u108 108),Z2444,Z2444⟩,(R u120 Z3301 120)⟩,⟨⟨Z758,(R (R Z4888 u8 8) u72 72),Z758,Z758⟩,⟨(R u101 (R u65 Z1692 65) 101),(R (R Z7313 u44 44) u108 108),(R u101 (R u65 Z1692 65) 101),(R u101 (R u65 Z1692 65) 101)⟩,⟨(R Z2616 u59 59),Z7835,(R Z2616 u59 59),(R Z2616 u59 59)⟩,Z3577⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3860,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1004,Z6769,Z1004,Z1004⟩,⟨(R (R (R Z2032 u36 36) u38 38) u56 56),Z7481,(R (R (R Z2032 u36 36) u38 38) u56 56),(R (R (R Z2032 u36 36) u38 38) u56 56)⟩,(R u120 Z2891 120)⟩,⟨⟨(R Z321 u8 8),Z4368,(R Z321 u8 8),(R Z321 u8 8)⟩,⟨(R (R Z1354 u74 74) u89 89),Z6950,(R (R Z1354 u74 74) u89 89),(R (R Z1354 u74 74) u89 89)⟩,⟨(R Z2350 u38 38),(R (R Z7593 u21 21) u85 85),(R Z2350 u38 38),(R Z2350 u38 38)⟩,Z3158⟩,⟨⟨Z674,(R (R Z4753 u8 8) u72 72),Z674,Z674⟩,⟨Z1536,Z7087,Z1536,Z1536⟩,⟨(R Z2486 u108 108),Z7755,(R Z2486 u108 108),(R Z2486 u108 108)⟩,Z3355⟩,⟨⟨Z784,Z5091,Z784,Z784⟩,⟨(R Z1763 u102 102),(R (R Z7346 u44 44) u108 108),(R Z1763 u102 102),(R Z1763 u102 102)⟩,(R (R Z2673 u36 36) u56 56),Z3642⟩⟩,⟨⟨⟨(R u1 Z90 1),(R (R Z3988 u8 8) u72 72),(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R u88 Z1032 88),(R (R (R (R Z6811 u21 21) u44 44) u85 85) u108 108),(R u88 Z1032 88),(R u88 Z1032 88)⟩,⟨Z2117,(R (R Z7515 u44 44) u108 108),Z2117,Z2117⟩,(R u121 Z2931 121)⟩,⟨⟨(R u10 Z460 10),Z4488,(R u10 Z460 10),(R u10 Z460 10)⟩,⟨(R u27 Z1398 27),(R (R Z6985 u44 44) u108 108),(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨(R Z2379 u102 102),(R (R Z7609 u21 21) u85 85),(R Z2379 u102 102),(R Z2379 u102 102)⟩,Z3205⟩,⟨⟨Z691,(R (R Z4802 u8 8) u72 72),Z691,Z691⟩,⟨(R u27 Z1565 27),Z7118,(R u27 Z1565 27),(R u27 Z1565 27)⟩,⟨Z2548,(R (R Z7781 u44 44) u108 108),Z2548,Z2548⟩,Z3417⟩,⟨⟨(R Z825 u72 72),Z5181,(R Z825 u72 72),(R Z825 u72 72)⟩,⟨Z1851,(R (R Z7379 u44 44) u108 108),Z1851,Z1851⟩,Z2693,Z3708⟩⟩,⟨⟨⟨Z141,(R (R Z4028 u8 8) u72 72),Z141,Z141⟩,⟨Z1138,(R (R Z6856 u44 44) u108 108),Z1138,Z1138⟩,⟨Z2181,Z7545,Z2181,Z2181⟩,(R u121 Z2974 121)⟩,⟨⟨(R u91 Z548 91),(R Z4572 u36 36),(R u91 Z548 91),(R u91 Z548 91)⟩,⟨Z1476,Z7008,Z1476,Z1476⟩,⟨Z2415,(R (R Z7625 u21 21) u85 85),Z2415,Z2415⟩,Z3267⟩,⟨⟨Z724,(R (R Z4856 u8 8) u72 72),Z724,Z724⟩,⟨(R Z1631 u24 24),Z7160,(R Z1631 u24 24),(R Z1631 u24 24)⟩,⟨Z2584,Z7810,Z2584,Z2584⟩,Z3495⟩,⟨⟨Z905,(R Z5470 u36 36),Z905,Z905⟩,⟨(R (R u37 Z1888 37) u38 38),(R (R Z7404 u44 44) u108 108),(R (R u37 Z1888 37) u38 38),(R (R u37 Z1888 37) u38 38)⟩,(R (R Z2774 u38 38) u56 56),Z3756⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3783,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z916,Z5507,Z916,Z916⟩,⟨(R u101 Z1898 101),(R (R Z7412 u21 21) u85 85),(R u101 Z1898 101),(R u101 Z1898 101)⟩,(R u120 Z2780 120)⟩,⟨⟨(R (R Z167 u8 8) u36 36),(R (R Z4048 u8 8) u72 72),(R (R Z167 u8 8) u36 36),(R (R Z167 u8 8) u36 36)⟩,⟨Z1167,(R (R Z6867 u44 44) u108 108),Z1167,Z1167⟩,⟨(R (R Z2220 u108 108) u123 123),(R (R Z7550 u44 44) u108 108),(R (R Z2220 u108 108) u123 123),(R (R Z2220 u108 108) u123 123)⟩,(R u121 Z2979 121)⟩,⟨⟨(R u10 Z576 10),Z4652,(R u10 Z576 10),(R u10 Z576 10)⟩,⟨(R (R Z1498 u85 85) u89 89),(R (R Z7019 u44 44) u108 108),(R (R Z1498 u85 85) u89 89),(R (R Z1498 u85 85) u89 89)⟩,⟨Z2429,(R (R Z7630 u21 21) u85 85),Z2429,Z2429⟩,Z3276⟩,⟨⟨Z733,(R (R (R Z4862 u8 8) u36 36) u72 72),Z733,Z733⟩,⟨(R u88 Z1646 88),Z7167,(R u88 Z1646 88),(R u88 Z1646 88)⟩,⟨Z2589,(R (R Z7822 u44 44) u108 108),Z2589,Z2589⟩,Z3515⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3824,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u91 Z971 91),Z5852,(R u91 Z971 91),(R u91 Z971 91)⟩,⟨(R u101 Z1985 101),Z7459,(R u101 Z1985 101),(R u101 Z1985 101)⟩,(R u120 Z2837 120)⟩,⟨⟨(R (R Z269 u8 8) u38 38),Z4288,(R (R Z269 u8 8) u38 38),(R (R Z269 u8 8) u38 38)⟩,⟨(R u120 (R u88 Z1245 88) 120),Z6927,(R u120 (R u88 Z1245 88) 120),(R u120 (R u88 Z1245 88) 120)⟩,⟨(R u101 Z2313 101),(R (R (R (R Z7581 u21 21) u44 44) u85 85) u108 108),(R u101 Z2313 101),(R u101 Z2313 101)⟩,(R u57 Z3117 57)⟩,⟨⟨Z647,(R (R Z4733 u8 8) u72 72),Z647,Z647⟩,⟨Z1514,Z7059,Z1514,Z1514⟩,⟨Z2455,Z7727,Z2455,Z2455⟩,Z3313⟩,⟨⟨Z765,(R (R Z4902 u8 8) u72 72),Z765,Z765⟩,⟨(R (R Z1733 u36 36) u38 38),(R (R Z7321 u21 21) u85 85),(R (R Z1733 u36 36) u38 38),(R (R Z1733 u36 36) u38 38)⟩,⟨(R Z2641 u123 123),Z7844,(R Z2641 u123 123),(R Z2641 u123 123)⟩,Z3613⟩⟩,⟨⟨⟨(R u10 (R u1 Z44 1) 10),Z3868,(R u10 (R u1 Z44 1) 10),(R u10 (R u1 Z44 1) 10)⟩,⟨(R Z1014 u24 24),(R (R Z6793 u21 21) u85 85),(R Z1014 u24 24),(R Z1014 u24 24)⟩,⟨(R u120 Z2054 120),(R (R Z7491 u21 21) u85 85),(R u120 Z2054 120),(R u120 Z2054 120)⟩,(R u120 Z2897 120)⟩,⟨⟨Z343,Z4424,Z343,Z343⟩,⟨(R u27 Z1363 27),Z6957,(R u27 Z1363 27),(R u27 Z1363 27)⟩,⟨Z2356,(R (R (R (R Z7598 u21 21) u44 44) u85 85) u108 108),Z2356,Z2356⟩,Z3178⟩,⟨⟨Z679,(R (R Z4761 u8 8) u72 72),Z679,Z679⟩,⟨Z1545,Z7093,Z1545,Z1545⟩,⟨(R u57 Z2503 57),Z7760,(R u57 Z2503 57),(R u57 Z2503 57)⟩,Z3376⟩,⟨⟨(R Z799 u8 8),Z5121,(R Z799 u8 8),(R Z799 u8 8)⟩,⟨Z1797,Z7359,Z1797,Z1797⟩,(R u120 Z2679 120),Z3663⟩⟩,⟨⟨⟨(R u1 Z101 1),(R (R Z4007 u8 8) u72 72),(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z1112,(R (R Z6816 u21 21) u85 85),Z1112,Z1112⟩,⟨(R u10 Z2136 10),Z7528,(R u10 Z2136 10),(R u10 Z2136 10)⟩,(R u121 Z2942 121)⟩,⟨⟨(R u10 Z480 10),Z4524,(R u10 Z480 10),(R u10 Z480 10)⟩,⟨(R u91 Z1421 91),(R (R Z6994 u44 44) u108 108),(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨Z2389,(R (R (R (R Z7614 u21 21) u44 44) u85 85) u108 108),Z2389,Z2389⟩,Z3211⟩,⟨⟨Z706,(R (R (R Z4816 u8 8) u36 36) u72 72),Z706,Z706⟩,⟨(R u91 Z1586 91),Z7134,(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨Z2557,Z7788,Z2557,Z2557⟩,Z3446⟩,⟨⟨Z830,Z5431,Z830,Z830⟩,⟨Z1863,Z7386,Z1863,Z1863⟩,(R u37 Z2714 37),Z3724⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3792,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z927,Z5606,Z927,Z927⟩,⟨(R (R u101 Z1904 101) u102 102),(R (R Z7417 u21 21) u85 85),(R (R u101 Z1904 101) u102 102),(R (R u101 Z1904 101) u102 102)⟩,(R u120 Z2792 120)⟩,⟨⟨(R Z189 u72 72),Z4116,(R Z189 u72 72),(R Z189 u72 72)⟩,⟨(R u88 Z1182 88),Z6879,(R u88 Z1182 88),(R u88 Z1182 88)⟩,⟨(R u37 Z2278 37),Z7554,(R u37 Z2278 37),(R u37 Z2278 37)⟩,Z3052⟩,⟨⟨(R (R Z613 u74 74) u108 108),Z4668,(R (R Z613 u74 74) u108 108),(R (R Z613 u74 74) u108 108)⟩,⟨Z1502,Z7023,Z1502,Z1502⟩,⟨Z2433,Z7691,Z2433,Z2433⟩,(R Z3285 u56 56)⟩,⟨⟨Z747,(R (R Z4869 u8 8) u72 72),Z747,Z747⟩,⟨Z1651,(R (R Z7294 u21 21) u85 85),Z1651,Z1651⟩,⟨Z2593,(R (R Z7826 u44 44) u108 108),Z2593,Z2593⟩,Z3542⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3835,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u91 Z980 91),Z6726,(R u91 Z980 91),(R u91 Z980 91)⟩,⟨(R u101 Z1996 101),(R (R Z7470 u44 44) u108 108),(R u101 Z1996 101),(R u101 Z1996 101)⟩,Z2843⟩,⟨⟨Z290,Z4312,Z290,Z290⟩,⟨(R u10 Z1323 10),(R (R Z6933 u21 21) u85 85),(R u10 Z1323 10),(R u10 Z1323 10)⟩,⟨(R u101 Z2322 101),(R (R Z7585 u21 21) u85 85),(R u101 Z2322 101),(R u101 Z2322 101)⟩,(R u121 Z3137 121)⟩,⟨⟨Z666,(R (R (R Z4741 u8 8) u36 36) u72 72),Z666,Z666⟩,⟨Z1518,Z7071,Z1518,Z1518⟩,⟨Z2469,(R (R Z7748 u44 44) u108 108),Z2469,Z2469⟩,Z3322⟩,⟨⟨Z773,(R Z5019 u36 36),Z773,Z773⟩,⟨Z1752,(R (R (R (R Z7325 u21 21) u44 44) u85 85) u108 108),Z1752,Z1752⟩,(R Z2646 u123 123),Z3620⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3881,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u88 Z1021 88),Z6802,(R u88 Z1021 88),(R u88 Z1021 88)⟩,⟨(R u57 Z2076 57),(R (R Z7495 u21 21) u85 85),(R u57 Z2076 57),(R u57 Z2076 57)⟩,(R u120 Z2902 120)⟩,⟨⟨(R Z350 u72 72),Z4448,(R Z350 u72 72),(R Z350 u72 72)⟩,⟨(R u91 Z1380 91),(R (R Z6962 u21 21) u85 85),(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨Z2365,(R (R Z7602 u21 21) u85 85),Z2365,Z2365⟩,Z3196⟩,⟨⟨(R u10 Z684 10),(R (R Z4777 u8 8) u72 72),(R u10 Z684 10),(R u10 Z684 10)⟩,⟨Z1549,(R (R Z7099 u21 21) u85 85),Z1549,Z1549⟩,⟨(R u121 Z2523 121),Z7768,(R u121 Z2523 121),(R u121 Z2523 121)⟩,Z3384⟩,⟨⟨Z806,Z5141,Z806,Z806⟩,⟨Z1814,Z7364,Z1814,Z1814⟩,(R u120 Z2685 120),Z3689⟩⟩,⟨⟨⟨(R u65 Z117 65),(R (R (R Z4011 u8 8) u36 36) u72 72),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R (R Z1117 u21 21) u24 24),Z6837,(R (R Z1117 u21 21) u24 24),(R (R Z1117 u21 21) u24 24)⟩,⟨Z2160,Z7534,Z2160,Z2160⟩,(R u57 Z2948 57)⟩,⟨⟨(R u10 Z484 10),Z4544,(R u10 Z484 10),(R u10 Z484 10)⟩,⟨(R u91 Z1426 91),Z6999,(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨Z2401,(R (R Z7618 u21 21) u85 85),Z2401,Z2401⟩,(R Z3258 u123 123)⟩,⟨⟨Z713,(R (R Z4836 u8 8) u72 72),Z713,Z713⟩,⟨(R u91 Z1596 91),(R (R Z7152 u44 44) u108 108),(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨Z2570,Z7796,Z2570,Z2570⟩,Z3469⟩,⟨⟨(R u65 Z866 65),Z5452,(R u65 Z866 65),(R u65 Z866 65)⟩,⟨(R Z1868 u108 108),Z7390,(R Z1868 u108 108),(R Z1868 u108 108)⟩,(R u101 Z2738 101),Z3745⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3813,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z933,(R Z5755 u36 36),Z933,Z933⟩,⟨(R u37 Z1961 37),(R (R Z7421 u21 21) u85 85),(R u37 Z1961 37),(R u37 Z1961 37)⟩,Z2819⟩,⟨⟨(R Z193 u72 72),Z4212,(R Z193 u72 72),(R Z193 u72 72)⟩,⟨(R Z1200 u85 85),Z6897,(R Z1200 u85 85),(R Z1200 u85 85)⟩,⟨(R u37 Z2287 37),Z7558,(R u37 Z2287 37),(R u37 Z2287 37)⟩,(R (R Z3099 u108 108) u123 123)⟩,⟨⟨(R (R Z617 u74 74) u108 108),Z4684,(R (R Z617 u74 74) u108 108),(R (R Z617 u74 74) u108 108)⟩,⟨Z1506,Z7028,Z1506,Z1506⟩,⟨Z2438,(R (R Z7705 u44 44) u108 108),Z2438,Z2438⟩,Z3293⟩,⟨⟨Z754,(R (R Z4884 u8 8) u72 72),Z754,Z754⟩,⟨(R u37 (R u1 Z1666 1) 37),Z7310,(R u37 (R u1 Z1666 1) 37),(R u37 (R u1 Z1666 1) 37)⟩,⟨Z2604,(R (R Z7830 u44 44) u108 108),Z2604,Z2604⟩,Z3570⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3854,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z992,Z6745,Z992,Z992⟩,⟨(R u101 Z2000 101),Z7474,(R u101 Z2000 101),(R u101 Z2000 101)⟩,Z2858⟩,⟨⟨(R (R Z297 u72 72) u102 102),Z4348,(R (R Z297 u72 72) u102 102),(R (R Z297 u72 72) u102 102)⟩,⟨Z1346,Z6940,Z1346,Z1346⟩,⟨Z2335,(R (R (R (R Z7590 u21 21) u44 44) u85 85) u108 108),Z2335,Z2335⟩,(R u121 Z3144 121)⟩,⟨⟨Z671,(R (R Z4748 u8 8) u72 72),Z671,Z671⟩,⟨Z1532,(R (R Z7082 u21 21) u85 85),Z1532,Z1532⟩,⟨(R Z2482 u108 108),(R (R Z7752 u44 44) u108 108),(R Z2482 u108 108),(R Z2482 u108 108)⟩,Z3351⟩,⟨⟨Z777,Z5075,Z777,Z777⟩,⟨(R Z1760 u102 102),(R (R Z7330 u21 21) u85 85),(R Z1760 u102 102),(R Z1760 u102 102)⟩,Z2656,Z3637⟩⟩,⟨⟨⟨(R Z87 u74 74),(R (R Z3979 u8 8) u72 72),(R Z87 u74 74),(R Z87 u74 74)⟩,⟨(R u88 Z1028 88),(R (R Z6808 u21 21) u85 85),(R u88 Z1028 88),(R u88 Z1028 88)⟩,⟨(R u121 Z2102 121),(R (R Z7499 u21 21) u85 85),(R u121 Z2102 121),(R u121 Z2102 121)⟩,(R u120 Z2906 120)⟩,⟨⟨(R u65 Z443 65),Z4468,(R u65 Z443 65),(R u65 Z443 65)⟩,⟨(R (R u91 (R Z1393 u89 89) 91) u123 123),(R (R Z6969 u21 21) u85 85),(R (R u91 (R Z1393 u89 89) 91) u123 123),(R (R u91 (R Z1393 u89 89) 91) u123 123)⟩,⟨Z2374,(R (R Z7606 u21 21) u85 85),Z2374,Z2374⟩,Z3201⟩,⟨⟨(R u10 Z688 10),(R (R Z4794 u8 8) u72 72),(R u10 Z688 10),(R u10 Z688 10)⟩,⟨(R u27 Z1559 27),(R (R Z7103 u21 21) u85 85),(R u27 Z1559 27),(R u27 Z1559 27)⟩,⟨Z2541,(R (R Z7777 u44 44) u108 108),Z2541,Z2541⟩,Z3412⟩,⟨⟨Z813,Z5171,Z813,Z813⟩,⟨Z1847,(R (R Z7370 u44 44) u108 108),Z1847,Z1847⟩,(R u120 Z2690 120),Z3694⟩⟩,⟨⟨⟨(R u65 Z127 65),(R (R Z4022 u8 8) u72 72),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u88 Z1135 88),Z6846,(R u88 Z1135 88),(R u88 Z1135 88)⟩,⟨(R (R Z2167 u74 74) u108 108),(R (R Z7539 u44 44) u108 108),(R (R Z2167 u74 74) u108 108),(R (R Z2167 u74 74) u108 108)⟩,(R u57 Z2953 57)⟩,⟨⟨(R u91 Z541 91),(R Z4560 u36 36),(R u91 Z541 91),(R u91 Z541 91)⟩,⟨(R u91 Z1430 91),Z7004,(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨Z2407,(R (R Z7622 u21 21) u85 85),Z2407,Z2407⟩,(R Z3263 u123 123)⟩,⟨⟨(R Z720 u74 74),(R (R (R Z4849 u8 8) u36 36) u72 72),(R Z720 u74 74),(R Z720 u74 74)⟩,⟨Z1622,(R (R Z7156 u44 44) u108 108),Z1622,Z1622⟩,⟨Z2579,(R (R Z7800 u44 44) u108 108),Z2579,Z2579⟩,Z3483⟩,⟨⟨Z896,Z5462,Z896,Z896⟩,⟨(R u37 Z1880 37),(R (R Z7398 u21 21) u85 85),(R u37 Z1880 37),(R u37 Z1880 37)⟩,Z2760,Z3750⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3818,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u27 Z941 27),(R Z5780 u36 36),(R u27 Z941 27),(R u27 Z941 27)⟩,⟨(R u37 Z1971 37),Z7441,(R u37 Z1971 37),(R u37 Z1971 37)⟩,(R Z2829 u56 56)⟩,⟨⟨(R u101 (R u65 Z227 65) 101),Z4272,(R u101 (R u65 Z227 65) 101),(R u101 (R u65 Z227 65) 101)⟩,⟨(R u120 (R u88 Z1234 88) 120),Z6922,(R u120 (R u88 Z1234 88) 120),(R u120 (R u88 Z1234 88) 120)⟩,⟨(R u101 Z2304 101),Z7563,(R u101 Z2304 101),(R u101 Z2304 101)⟩,(R (R Z3103 u108 108) u123 123)⟩,⟨⟨Z634,Z4704,Z634,Z634⟩,⟨Z1510,Z7032,Z1510,Z1510⟩,⟨Z2445,(R (R Z7715 u44 44) u108 108),Z2445,Z2445⟩,Z3303⟩,⟨⟨Z759,(R (R Z4891 u8 8) u72 72),Z759,Z759⟩,⟨(R u101 (R u65 Z1698 65) 101),Z7315,(R u101 (R u65 Z1698 65) 101),(R u101 (R u65 Z1698 65) 101)⟩,⟨(R Z2618 u59 59),Z7836,(R Z2618 u59 59),(R Z2618 u59 59)⟩,Z3579⟩⟩,⟨⟨⟨(R u10 (R u1 Z40 1) 10),Z3861,(R u10 (R u1 Z40 1) 10),(R u10 (R u1 Z40 1) 10)⟩,⟨Z1005,(R (R Z6772 u44 44) u108 108),Z1005,Z1005⟩,⟨(R (R (R Z2033 u8 8) u36 36) u38 38),Z7483,(R (R (R Z2033 u8 8) u36 36) u38 38),(R (R (R Z2033 u8 8) u36 36) u38 38)⟩,(R u120 (R u88 Z2892 88) 120)⟩,⟨⟨(R Z322 u8 8),Z4380,(R Z322 u8 8),(R Z322 u8 8)⟩,⟨(R Z1355 u89 89),(R (R Z6952 u44 44) u108 108),(R Z1355 u89 89),(R Z1355 u89 89)⟩,⟨(R Z2351 u38 38),(R (R Z7594 u21 21) u85 85),(R Z2351 u38 38),(R Z2351 u38 38)⟩,Z3160⟩,⟨⟨Z675,(R (R Z4755 u8 8) u72 72),Z675,Z675⟩,⟨Z1539,(R (R Z7088 u44 44) u108 108),Z1539,Z1539⟩,⟨(R Z2487 u108 108),Z7756,(R Z2487 u108 108),(R Z2487 u108 108)⟩,Z3359⟩,⟨⟨Z787,Z5093,Z787,Z787⟩,⟨Z1765,Z7347,Z1765,Z1765⟩,(R u120 Z2674 120),Z3644⟩⟩,⟨⟨⟨(R u1 Z91 1),(R (R Z3992 u8 8) u72 72),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u88 Z1034 88),(R (R Z6812 u21 21) u85 85),(R u88 Z1034 88),(R u88 Z1034 88)⟩,⟨Z2122,Z7518,Z2122,Z2122⟩,(R u121 Z2932 121)⟩,⟨⟨(R u10 Z471 10),Z4504,(R u10 Z471 10),(R u10 Z471 10)⟩,⟨(R u27 Z1399 27),Z6986,(R u27 Z1399 27),(R u27 Z1399 27)⟩,⟨(R Z2380 u102 102),(R (R Z7610 u21 21) u85 85),(R Z2380 u102 102),(R Z2380 u102 102)⟩,Z3206⟩,⟨⟨Z699,(R (R (R Z4803 u8 8) u36 36) u72 72),Z699,Z699⟩,⟨(R u27 Z1566 27),(R (R Z7121 u44 44) u108 108),(R u27 Z1566 27),(R u27 Z1566 27)⟩,⟨Z2551,Z7782,Z2551,Z2551⟩,Z3418⟩,⟨⟨Z826,(R Z5376 u36 36),Z826,Z826⟩,⟨Z1854,(R (R Z7380 u44 44) u108 108),Z1854,Z1854⟩,Z2697,Z3715⟩⟩,⟨⟨⟨(R (R Z163 u8 8) u36 36),(R (R Z4032 u8 8) u72 72),(R (R Z163 u8 8) u36 36),(R (R Z163 u8 8) u36 36)⟩,⟨Z1139,(R (R Z6863 u44 44) u108 108),Z1139,Z1139⟩,⟨(R (R Z2193 u44 44) u59 59),(R (R Z7546 u44 44) u108 108),(R (R Z2193 u44 44) u59 59),(R (R Z2193 u44 44) u59 59)⟩,(R u121 Z2975 121)⟩,⟨⟨(R u91 Z550 91),(R Z4584 u36 36),(R u91 Z550 91),(R u91 Z550 91)⟩,⟨Z1483,(R (R Z7009 u44 44) u108 108),Z1483,Z1483⟩,⟨Z2418,(R (R Z7626 u21 21) u85 85),Z2418,Z2418⟩,Z3268⟩,⟨⟨Z726,(R (R Z4857 u8 8) u72 72),Z726,Z726⟩,⟨(R Z1632 u24 24),Z7161,(R Z1632 u24 24),(R Z1632 u24 24)⟩,⟨Z2585,(R (R Z7818 u44 44) u108 108),Z2585,Z2585⟩,Z3496⟩,⟨⟨Z906,(R Z5472 u36 36),Z906,Z906⟩,⟨(R u101 Z1894 101),Z7406,(R u101 Z1894 101),(R u101 Z1894 101)⟩,(R (R Z2776 u38 38) u56 56),Z3763⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3786,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z920,Z5508,Z920,Z920⟩,⟨(R u101 Z1899 101),(R (R Z7414 u21 21) u85 85),(R u101 Z1899 101),(R u101 Z1899 101)⟩,(R u120 Z2781 120)⟩,⟨⟨Z183,Z4080,Z183,Z183⟩,⟨Z1168,Z6870,Z1168,Z1168⟩,⟨(R (R Z2221 u108 108) u123 123),(R (R Z7551 u44 44) u108 108),(R (R Z2221 u108 108) u123 123),(R (R Z2221 u108 108) u123 123)⟩,(R u121 Z2980 121)⟩,⟨⟨(R u10 Z577 10),Z4653,(R u10 Z577 10),(R u10 Z577 10)⟩,⟨(R (R Z1499 u85 85) u89 89),(R (R Z7020 u44 44) u108 108),(R (R Z1499 u85 85) u89 89),(R (R Z1499 u85 85) u89 89)⟩,⟨Z2430,(R (R Z7631 u21 21) u85 85),Z2430,Z2430⟩,Z3277⟩,⟨⟨Z739,(R (R (R Z4863 u8 8) u36 36) u72 72),Z739,Z739⟩,⟨(R u88 Z1647 88),Z7168,(R u88 Z1647 88),(R u88 Z1647 88)⟩,⟨Z2590,(R (R Z7823 u44 44) u108 108),Z2590,Z2590⟩,Z3530⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3825,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u91 Z973 91),(R (R Z6718 u21 21) u85 85),(R u91 Z973 91),(R u91 Z973 91)⟩,⟨(R u101 Z1986 101),(R (R Z7461 u44 44) u108 108),(R u101 Z1986 101),(R u101 Z1986 101)⟩,(R u120 Z2839 120)⟩,⟨⟨(R (R Z270 u8 8) u38 38),Z4292,(R (R Z270 u8 8) u38 38),(R (R Z270 u8 8) u38 38)⟩,⟨(R u88 (R Z1248 u72 72) 88),Z6928,(R u88 (R Z1248 u72 72) 88),(R u88 (R Z1248 u72 72) 88)⟩,⟨(R u101 Z2316 101),(R (R Z7582 u21 21) u85 85),(R u101 Z2316 101),(R u101 Z2316 101)⟩,(R u57 Z3118 57)⟩,⟨⟨Z648,(R (R Z4735 u8 8) u72 72),Z648,Z648⟩,⟨Z1515,(R (R Z7061 u44 44) u108 108),Z1515,Z1515⟩,⟨Z2463,(R (R Z7734 u44 44) u108 108),Z2463,Z2463⟩,Z3317⟩,⟨⟨Z768,(R (R Z4903 u8 8) u72 72),Z768,Z768⟩,⟨(R (R Z1734 u36 36) u38 38),(R (R Z7322 u21 21) u85 85),(R (R Z1734 u36 36) u38 38),(R (R Z1734 u36 36) u38 38)⟩,⟨(R Z2642 u123 123),Z7845,(R Z2642 u123 123),(R Z2642 u123 123)⟩,Z3614⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3873,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R Z1015 u24 24),Z6796,(R Z1015 u24 24),(R Z1015 u24 24)⟩,⟨(R (R Z2059 u72 72) u102 102),(R (R Z7492 u21 21) u85 85),(R (R Z2059 u72 72) u102 102),(R (R Z2059 u72 72) u102 102)⟩,(R u120 (R u88 Z2898 88) 120)⟩,⟨⟨(R Z347 u72 72),Z4428,(R Z347 u72 72),(R Z347 u72 72)⟩,⟨(R u27 Z1364 27),Z6958,(R u27 Z1364 27),(R u27 Z1364 27)⟩,⟨Z2358,(R (R Z7599 u21 21) u85 85),Z2358,Z2358⟩,Z3181⟩,⟨⟨Z680,(R (R Z4762 u8 8) u72 72),Z680,Z680⟩,⟨Z1546,(R (R Z7096 u21 21) u85 85),Z1546,Z1546⟩,⟨Z2511,Z7761,Z2511,Z2511⟩,Z3378⟩,⟨⟨(R Z802 u8 8),Z5124,(R Z802 u8 8),(R Z802 u8 8)⟩,⟨Z1799,Z7360,Z1799,Z1799⟩,(R u120 Z2680 120),Z3665⟩⟩,⟨⟨⟨(R u1 Z103 1),(R (R Z4008 u8 8) u72 72),(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z1113,(R (R Z6817 u21 21) u85 85),Z1113,Z1113⟩,⟨(R u10 Z2137 10),Z7529,(R u10 Z2137 10),(R u10 Z2137 10)⟩,(R (R u121 (R Z2945 u89 89) 121) u123 123)⟩,⟨⟨(R u10 Z481 10),Z4528,(R u10 Z481 10),(R u10 Z481 10)⟩,⟨(R u91 Z1422 91),Z6995,(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨Z2392,(R (R (R (R Z7615 u21 21) u44 44) u85 85) u108 108),Z2392,Z2392⟩,Z3219⟩,⟨⟨Z707,(R (R Z4826 u8 8) u72 72),Z707,Z707⟩,⟨(R u91 Z1590 91),Z7135,(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨Z2558,Z7789,Z2558,Z2558⟩,Z3449⟩,⟨⟨(R u1 Z833 1),Z5432,(R u1 Z833 1),(R u1 Z833 1)⟩,⟨(R Z1865 u108 108),Z7387,(R Z1865 u108 108),(R Z1865 u108 108)⟩,(R u101 Z2729 101),Z3735⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3799,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z930,(R Z5611 u36 36),Z930,Z930⟩,⟨Z1958,(R (R Z7418 u21 21) u85 85),Z1958,Z1958⟩,(R u120 Z2794 120)⟩,⟨⟨(R Z190 u72 72),Z4120,(R Z190 u72 72),(R Z190 u72 72)⟩,⟨(R u88 Z1184 88),Z6881,(R u88 Z1184 88),(R u88 Z1184 88)⟩,⟨(R u37 Z2281 37),Z7555,(R u37 Z2281 37),(R u37 Z2281 37)⟩,(R (R Z3073 u44 44) u59 59)⟩,⟨⟨(R (R Z614 u74 74) u108 108),Z4669,(R (R Z614 u74 74) u108 108),(R (R Z614 u74 74) u108 108)⟩,⟨Z1503,Z7025,Z1503,Z1503⟩,⟨Z2434,Z7695,Z2434,Z2434⟩,(R Z3288 u56 56)⟩,⟨⟨Z751,(R (R Z4870 u8 8) u72 72),Z751,Z751⟩,⟨(R u88 Z1652 88),Z7296,(R u88 Z1652 88),(R u88 Z1652 88)⟩,⟨Z2594,(R (R Z7827 u44 44) u108 108),Z2594,Z2594⟩,Z3563⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3837,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u91 Z982 91),(R (R Z6735 u21 21) u85 85),(R u91 Z982 91),(R u91 Z982 91)⟩,⟨(R u101 Z1997 101),(R (R Z7471 u44 44) u108 108),(R u101 Z1997 101),(R u101 Z1997 101)⟩,Z2845⟩,⟨⟨(R Z294 u72 72),Z4316,(R Z294 u72 72),(R Z294 u72 72)⟩,⟨(R u10 Z1324 10),Z6935,(R u10 Z1324 10),(R u10 Z1324 10)⟩,⟨Z2325,(R (R Z7586 u21 21) u85 85),Z2325,Z2325⟩,(R u121 Z3138 121)⟩,⟨⟨Z668,(R (R Z4742 u8 8) u72 72),Z668,Z668⟩,⟨Z1520,(R (R Z7075 u44 44) u108 108),Z1520,Z1520⟩,⟨Z2470,(R (R Z7749 u44 44) u108 108),Z2470,Z2470⟩,Z3326⟩,⟨⟨Z774,Z5065,Z774,Z774⟩,⟨Z1753,(R (R Z7327 u21 21) u85 85),Z1753,Z1753⟩,Z2647,Z3632⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3887,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1025,Z6803,Z1025,Z1025⟩,⟨(R u121 Z2093 121),(R (R Z7496 u21 21) u85 85),(R u121 Z2093 121),(R u121 Z2093 121)⟩,(R u120 (R u88 Z2903 88) 120)⟩,⟨⟨Z352,Z4460,Z352,Z352⟩,⟨(R u91 Z1381 91),(R (R (R (R Z6964 u21 21) u44 44) u85 85) u108 108),(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨Z2367,(R (R Z7603 u21 21) u85 85),Z2367,Z2367⟩,Z3198⟩,⟨⟨Z685,(R (R Z4784 u8 8) u72 72),Z685,Z685⟩,⟨Z1550,(R (R (R (R Z7100 u21 21) u44 44) u85 85) u108 108),Z1550,Z1550⟩,⟨(R u121 Z2525 121),Z7771,(R u121 Z2525 121),(R u121 Z2525 121)⟩,Z3385⟩,⟨⟨Z807,(R Z5151 u36 36),Z807,Z807⟩,⟨Z1815,Z7365,Z1815,Z1815⟩,(R u120 Z2686 120),Z3690⟩⟩,⟨⟨⟨(R u65 Z118 65),(R (R (R Z4012 u8 8) u36 36) u72 72),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u88 Z1132 88),(R (R Z6841 u44 44) u108 108),(R u88 Z1132 88),(R u88 Z1132 88)⟩,⟨(R Z2164 u108 108),Z7535,(R Z2164 u108 108),(R Z2164 u108 108)⟩,(R u57 Z2949 57)⟩,⟨⟨(R u10 Z485 10),Z4548,(R u10 Z485 10),(R u10 Z485 10)⟩,⟨(R u91 Z1427 91),Z7000,(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨Z2403,(R (R Z7619 u21 21) u85 85),Z2403,Z2403⟩,(R Z3259 u123 123)⟩,⟨⟨Z717,(R (R Z4838 u8 8) u72 72),Z717,Z717⟩,⟨(R u91 Z1597 91),(R (R Z7153 u44 44) u108 108),(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨Z2573,(R (R Z7797 u44 44) u108 108),Z2573,Z2573⟩,Z3470⟩,⟨⟨(R (R Z878 u85 85) u89 89),(R Z5454 u36 36),(R (R Z878 u85 85) u89 89),(R (R Z878 u85 85) u89 89)⟩,⟨(R Z1869 u108 108),Z7392,(R Z1869 u108 108),(R Z1869 u108 108)⟩,(R u101 Z2740 101),Z3746⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3814,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z934,(R Z5771 u36 36),Z934,Z934⟩,⟨(R u37 Z1962 37),(R (R Z7422 u21 21) u85 85),(R u37 Z1962 37),(R u37 Z1962 37)⟩,Z2821⟩,⟨⟨(R u37 (R u1 Z201 1) 37),Z4220,(R u37 (R u1 Z201 1) 37),(R u37 (R u1 Z201 1) 37)⟩,⟨(R u88 Z1228 88),Z6917,(R u88 Z1228 88),(R u88 Z1228 88)⟩,⟨(R u37 Z2290 37),Z7559,(R u37 Z2290 37),(R u37 Z2290 37)⟩,(R Z3100 u123 123)⟩,⟨⟨Z618,Z4688,Z618,Z618⟩,⟨Z1507,Z7029,Z1507,Z1507⟩,⟨Z2439,(R (R Z7712 u44 44) u108 108),Z2439,Z2439⟩,Z3294⟩,⟨⟨Z755,(R (R Z4886 u8 8) u72 72),Z755,Z755⟩,⟨(R u37 (R u1 Z1672 1) 37),Z7311,(R u37 (R u1 Z1672 1) 37),(R u37 (R u1 Z1672 1) 37)⟩,⟨Z2606,(R (R Z7831 u44 44) u108 108),Z2606,Z2606⟩,Z3572⟩⟩,⟨⟨⟨(R u10 (R u1 Z37 1) 10),Z3858,(R u10 (R u1 Z37 1) 10),(R u10 (R u1 Z37 1) 10)⟩,⟨Z999,Z6765,Z999,Z999⟩,⟨Z2009,Z7477,Z2009,Z2009⟩,(R u120 Z2886 120)⟩,⟨⟨(R Z298 u102 102),Z4360,(R Z298 u102 102),(R Z298 u102 102)⟩,⟨Z1348,Z6948,Z1348,Z1348⟩,⟨Z2336,(R (R Z7591 u21 21) u85 85),Z2336,Z2336⟩,(R u121 Z3149 121)⟩,⟨⟨(R u10 Z672 10),(R (R Z4749 u8 8) u72 72),(R u10 Z672 10),(R u10 Z672 10)⟩,⟨Z1533,Z7084,Z1533,Z1533⟩,⟨(R Z2483 u108 108),(R (R Z7753 u44 44) u108 108),(R Z2483 u108 108),(R Z2483 u108 108)⟩,Z3352⟩,⟨⟨Z778,Z5089,Z778,Z778⟩,⟨(R Z1761 u102 102),(R (R Z7331 u21 21) u85 85),(R Z1761 u102 102),(R Z1761 u102 102)⟩,Z2662,Z3639⟩⟩,⟨⟨⟨Z88,(R (R Z3980 u8 8) u72 72),Z88,Z88⟩,⟨Z1029,(R (R Z6809 u21 21) u85 85),Z1029,Z1029⟩,⟨(R u121 Z2106 121),(R (R Z7500 u21 21) u85 85),(R u121 Z2106 121),(R u121 Z2106 121)⟩,(R u57 Z2926 57)⟩,⟨⟨(R u65 Z450 65),Z4472,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R u27 Z1395 27),Z6982,(R u27 Z1395 27),(R u27 Z1395 27)⟩,⟨(R Z2376 u102 102),(R (R Z7607 u21 21) u85 85),(R Z2376 u102 102),(R Z2376 u102 102)⟩,Z3203⟩,⟨⟨(R u10 Z689 10),(R (R Z4796 u8 8) u72 72),(R u10 Z689 10),(R u10 Z689 10)⟩,⟨(R u27 Z1560 27),(R (R Z7104 u21 21) u85 85),(R u27 Z1560 27),(R u27 Z1560 27)⟩,⟨Z2544,(R (R Z7779 u44 44) u108 108),Z2544,Z2544⟩,Z3413⟩,⟨⟨Z816,Z5176,Z816,Z816⟩,⟨Z1848,(R (R Z7377 u44 44) u108 108),Z1848,Z1848⟩,(R u120 Z2691 120),Z3696⟩⟩,⟨⟨⟨(R u65 Z129 65),(R (R Z4023 u8 8) u72 72),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u88 Z1136 88),(R (R Z6849 u44 44) u108 108),(R u88 Z1136 88),(R u88 Z1136 88)⟩,⟨(R (R Z2169 u74 74) u108 108),Z7541,(R (R Z2169 u74 74) u108 108),(R (R Z2169 u74 74) u108 108)⟩,(R u57 Z2955 57)⟩,⟨⟨(R u91 Z544 91),(R Z4564 u36 36),(R u91 Z544 91),(R u91 Z544 91)⟩,⟨Z1446,Z7005,Z1446,Z1446⟩,⟨Z2412,(R (R Z7623 u21 21) u85 85),Z2412,Z2412⟩,Z3264⟩,⟨⟨(R Z722 u74 74),(R (R Z4852 u8 8) u72 72),(R Z722 u74 74),(R Z722 u74 74)⟩,⟨(R Z1628 u24 24),(R (R Z7157 u44 44) u108 108),(R Z1628 u24 24),(R Z1628 u24 24)⟩,⟨Z2581,(R (R Z7801 u44 44) u108 108),Z2581,Z2581⟩,Z3489⟩,⟨⟨Z898,Z5463,Z898,Z898⟩,⟨(R u37 Z1881 37),Z7400,(R u37 Z1881 37),(R u37 Z1881 37)⟩,Z2762,Z3752⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3820,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u27 Z945 27),Z5805,(R u27 Z945 27),(R u27 Z945 27)⟩,⟨(R u37 Z1972 37),(R (R Z7446 u44 44) u108 108),(R u37 Z1972 37),(R u37 Z1972 37)⟩,(R Z2830 u56 56)⟩,⟨⟨(R u101 (R u65 Z233 65) 101),(R Z4276 u36 36),(R u101 (R u65 Z233 65) 101),(R u101 (R u65 Z233 65) 101)⟩,⟨(R u120 (R u88 Z1236 88) 120),Z6923,(R u120 (R u88 Z1236 88) 120),(R u120 (R u88 Z1236 88) 120)⟩,⟨(R u101 Z2307 101),Z7566,(R u101 Z2307 101),(R u101 Z2307 101)⟩,(R u57 Z3106 57)⟩,⟨⟨Z640,Z4724,Z640,Z640⟩,⟨Z1511,Z7033,Z1511,Z1511⟩,⟨Z2449,(R (R Z7717 u44 44) u108 108),Z2449,Z2449⟩,(R u120 Z3304 120)⟩,⟨⟨Z760,(R (R Z4892 u8 8) u72 72),Z760,Z760⟩,⟨(R u101 (R u65 Z1703 65) 101),Z7316,(R u101 (R u65 Z1703 65) 101),(R u101 (R u65 Z1703 65) 101)⟩,⟨Z2623,Z7837,Z2623,Z2623⟩,Z3589⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3862,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1009,Z6777,Z1009,Z1009⟩,⟨(R (R (R (R Z2034 u8 8) u36 36) u38 38) u56 56),Z7484,(R (R (R (R Z2034 u8 8) u36 36) u38 38) u56 56),(R (R (R (R Z2034 u8 8) u36 36) u38 38) u56 56)⟩,(R u120 Z2893 120)⟩,⟨⟨(R Z323 u8 8),Z4396,(R Z323 u8 8),(R Z323 u8 8)⟩,⟨(R (R Z1356 u74 74) u89 89),Z6954,(R (R Z1356 u74 74) u89 89),(R (R Z1356 u74 74) u89 89)⟩,⟨(R Z2353 u38 38),(R (R Z7595 u21 21) u85 85),(R Z2353 u38 38),(R Z2353 u38 38)⟩,Z3172⟩,⟨⟨(R u10 Z676 10),(R (R Z4756 u8 8) u72 72),(R u10 Z676 10),(R u10 Z676 10)⟩,⟨Z1540,Z7089,Z1540,Z1540⟩,⟨(R u57 Z2490 57),Z7757,(R u57 Z2490 57),(R u57 Z2490 57)⟩,Z3372⟩,⟨⟨Z790,Z5115,Z790,Z790⟩,⟨(R Z1786 u36 36),Z7349,(R Z1786 u36 36),(R Z1786 u36 36)⟩,Z2676,Z3645⟩⟩,⟨⟨⟨(R u1 Z92 1),(R (R Z3996 u8 8) u72 72),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1035,(R (R Z6813 u21 21) u85 85),Z1035,Z1035⟩,⟨(R u10 Z2126 10),Z7522,(R u10 Z2126 10),(R u10 Z2126 10)⟩,(R u121 Z2933 121)⟩,⟨⟨(R u10 Z472 10),Z4512,(R u10 Z472 10),(R u10 Z472 10)⟩,⟨(R u27 Z1401 27),Z6988,(R u27 Z1401 27),(R u27 Z1401 27)⟩,⟨(R Z2381 u102 102),(R (R Z7611 u21 21) u85 85),(R Z2381 u102 102),(R Z2381 u102 102)⟩,Z3208⟩,⟨⟨Z700,(R (R Z4808 u8 8) u72 72),Z700,Z700⟩,⟨(R u27 Z1570 27),Z7124,(R u27 Z1570 27),(R u27 Z1570 27)⟩,⟨Z2553,Z7783,Z2553,Z2553⟩,Z3420⟩,⟨⟨(R Z827 u72 72),(R Z5377 u36 36),(R Z827 u72 72),(R Z827 u72 72)⟩,⟨Z1856,(R (R Z7381 u44 44) u108 108),Z1856,Z1856⟩,Z2700,Z3718⟩⟩,⟨⟨⟨(R (R Z164 u8 8) u36 36),(R (R Z4039 u8 8) u72 72),(R (R Z164 u8 8) u36 36),(R (R Z164 u8 8) u36 36)⟩,⟨Z1140,(R (R Z6864 u44 44) u108 108),Z1140,Z1140⟩,⟨Z2207,(R (R Z7547 u44 44) u108 108),Z2207,Z2207⟩,(R u121 Z2976 121)⟩,⟨⟨(R u91 Z554 91),Z4612,(R u91 Z554 91),(R u91 Z554 91)⟩,⟨(R (R Z1494 u85 85) u89 89),(R (R Z7016 u44 44) u108 108),(R (R Z1494 u85 85) u89 89),(R (R Z1494 u85 85) u89 89)⟩,⟨Z2421,(R (R Z7627 u21 21) u85 85),Z2421,Z2421⟩,Z3270⟩,⟨⟨Z728,(R (R Z4858 u8 8) u72 72),Z728,Z728⟩,⟨(R u88 Z1640 88),Z7162,(R u88 Z1640 88),(R u88 Z1640 88)⟩,⟨Z2586,(R (R Z7819 u44 44) u108 108),Z2586,Z2586⟩,Z3508⟩,⟨⟨Z907,Z5496,Z907,Z907⟩,⟨(R u101 Z1895 101),Z7408,(R u101 Z1895 101),(R u101 Z1895 101)⟩,(R (R Z2777 u38 38) u56 56),Z3765⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3787,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z922,Z5587,Z922,Z922⟩,⟨(R u101 Z1901 101),(R (R Z7415 u21 21) u85 85),(R u101 Z1901 101),(R u101 Z1901 101)⟩,Z2784⟩,⟨⟨Z187,(R Z4084 u36 36),Z187,Z187⟩,⟨(R (R Z1170 u21 21) u24 24),Z6872,(R (R Z1170 u21 21) u24 24),(R (R Z1170 u21 21) u24 24)⟩,⟨(R Z2222 u123 123),Z7552,(R Z2222 u123 123),(R Z2222 u123 123)⟩,(R u121 Z2981 121)⟩,⟨⟨Z596,Z4656,Z596,Z596⟩,⟨Z1500,(R (R Z7021 u44 44) u108 108),Z1500,Z1500⟩,⟨Z2431,(R (R Z7632 u21 21) u85 85),Z2431,Z2431⟩,Z3280⟩,⟨⟨Z742,(R (R (R Z4865 u8 8) u36 36) u72 72),Z742,Z742⟩,⟨Z1648,Z7170,Z1648,Z1648⟩,⟨Z2591,(R (R Z7824 u44 44) u108 108),Z2591,Z2591⟩,Z3539⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3830,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u91 Z977 91),Z6720,(R u91 Z977 91),(R u91 Z977 91)⟩,⟨(R u101 Z1988 101),(R (R Z7468 u44 44) u108 108),(R u101 Z1988 101),(R u101 Z1988 101)⟩,(R u120 Z2841 120)⟩,⟨⟨(R (R Z271 u8 8) u38 38),Z4304,(R (R Z271 u8 8) u38 38),(R (R Z271 u8 8) u38 38)⟩,⟨Z1307,Z6930,Z1307,Z1307⟩,⟨(R u101 Z2317 101),(R (R Z7583 u21 21) u85 85),(R u101 Z2317 101),(R u101 Z2317 101)⟩,(R u121 Z3132 121)⟩,⟨⟨Z660,(R (R Z4738 u8 8) u72 72),Z660,Z660⟩,⟨Z1516,Z7068,Z1516,Z1516⟩,⟨Z2464,Z7735,Z2464,Z2464⟩,Z3319⟩,⟨⟨Z770,Z4908,Z770,Z770⟩,⟨(R (R Z1735 u36 36) u38 38),(R (R Z7323 u21 21) u85 85),(R (R Z1735 u36 36) u38 38),(R (R Z1735 u36 36) u38 38)⟩,⟨(R Z2644 u123 123),Z7846,(R Z2644 u123 123),(R Z2644 u123 123)⟩,Z3616⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3875,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u88 Z1016 88),(R (R Z6799 u44 44) u108 108),(R u88 Z1016 88),(R u88 Z1016 88)⟩,⟨(R u57 Z2067 57),(R (R Z7493 u21 21) u85 85),(R u57 Z2067 57),(R u57 Z2067 57)⟩,(R u120 (R u88 Z2900 88) 120)⟩,⟨⟨(R Z348 u72 72),(R Z4432 u36 36),(R Z348 u72 72),(R Z348 u72 72)⟩,⟨(R (R u27 (R Z1377 u25 25) 27) u59 59),(R (R Z6960 u21 21) u85 85),(R (R u27 (R Z1377 u25 25) 27) u59 59),(R (R u27 (R Z1377 u25 25) 27) u59 59)⟩,⟨Z2361,(R (R Z7600 u21 21) u85 85),Z2361,Z2361⟩,Z3192⟩,⟨⟨(R u10 Z682 10),(R (R Z4766 u8 8) u72 72),(R u10 Z682 10),(R u10 Z682 10)⟩,⟨Z1547,(R (R Z7097 u21 21) u85 85),Z1547,Z1547⟩,⟨(R u121 Z2516 121),Z7766,(R u121 Z2516 121),(R u121 Z2516 121)⟩,Z3380⟩,⟨⟨(R Z803 u8 8),Z5127,(R Z803 u8 8),(R Z803 u8 8)⟩,⟨Z1812,Z7361,Z1812,Z1812⟩,Z2683,Z3666⟩⟩,⟨⟨⟨(R u65 Z115 65),(R (R (R Z4009 u8 8) u36 36) u72 72),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1114,(R (R Z6832 u44 44) u108 108),Z1114,Z1114⟩,⟨(R Z2138 u44 44),(R (R Z7532 u44 44) u108 108),(R Z2138 u44 44),(R Z2138 u44 44)⟩,Z2946⟩,⟨⟨(R u10 Z482 10),Z4532,(R u10 Z482 10),(R u10 Z482 10)⟩,⟨(R u91 Z1423 91),Z6996,(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨Z2394,(R (R (R (R Z7616 u21 21) u44 44) u85 85) u108 108),Z2394,Z2394⟩,(R Z3234 u59 59)⟩,⟨⟨Z711,(R (R Z4827 u8 8) u72 72),Z711,Z711⟩,⟨(R u91 Z1591 91),(R (R Z7138 u44 44) u108 108),(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨Z2560,Z7790,Z2560,Z2560⟩,Z3463⟩,⟨⟨(R (R Z852 u21 21) u25 25),Z5441,(R (R Z852 u21 21) u25 25),(R (R Z852 u21 21) u25 25)⟩,⟨(R Z1866 u108 108),Z7388,(R Z1866 u108 108),(R Z1866 u108 108)⟩,(R u101 Z2732 101),Z3742⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3810,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z931,Z5661,Z931,Z931⟩,⟨(R u37 Z1959 37),(R (R Z7419 u21 21) u85 85),(R u37 Z1959 37),(R u37 Z1959 37)⟩,(R Z2804 u102 102)⟩,⟨⟨Z191,Z4148,Z191,Z191⟩,⟨Z1193,Z6882,Z1193,Z1193⟩,⟨(R u37 Z2284 37),Z7556,(R u37 Z2284 37),(R u37 Z2284 37)⟩,(R (R Z3075 u44 44) u59 59)⟩,⟨⟨(R (R Z615 u74 74) u108 108),Z4671,(R (R Z615 u74 74) u108 108),(R (R Z615 u74 74) u108 108)⟩,⟨Z1504,Z7026,Z1504,Z1504⟩,⟨Z2435,Z7696,Z2435,Z2435⟩,Z3291⟩,⟨⟨Z752,(R (R Z4878 u8 8) u72 72),Z752,Z752⟩,⟨Z1655,(R (R Z7300 u44 44) u108 108),Z1655,Z1655⟩,⟨Z2595,(R (R Z7828 u44 44) u108 108),Z2595,Z2595⟩,Z3564⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3839,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z985,Z6738,Z985,Z985⟩,⟨(R u101 Z1998 101),(R (R Z7472 u44 44) u108 108),(R u101 Z1998 101),(R u101 Z1998 101)⟩,Z2847⟩,⟨⟨(R (R Z295 u72 72) u102 102),Z4320,(R (R Z295 u72 72) u102 102),(R (R Z295 u72 72) u102 102)⟩,⟨(R Z1329 u25 25),Z6936,(R Z1329 u25 25),(R Z1329 u25 25)⟩,⟨Z2329,(R (R Z7588 u21 21) u85 85),Z2329,Z2329⟩,(R u121 Z3142 121)⟩,⟨⟨Z669,(R (R Z4744 u8 8) u72 72),Z669,Z669⟩,⟨Z1526,Z7078,Z1526,Z1526⟩,⟨Z2476,(R (R Z7750 u44 44) u108 108),Z2476,Z2476⟩,Z3339⟩,⟨⟨Z775,Z5066,Z775,Z775⟩,⟨Z1754,(R (R Z7328 u21 21) u85 85),Z1754,Z1754⟩,Z2649,Z3633⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3891,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u88 Z1026 88),Z6805,(R u88 Z1026 88),(R u88 Z1026 88)⟩,⟨(R u121 Z2096 121),(R (R Z7497 u21 21) u85 85),(R u121 Z2096 121),(R u121 Z2096 121)⟩,(R u120 (R u88 Z2904 88) 120)⟩,⟨⟨Z406,Z4463,Z406,Z406⟩,⟨(R u91 Z1388 91),(R (R Z6965 u21 21) u85 85),(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨Z2368,(R (R Z7604 u21 21) u85 85),Z2368,Z2368⟩,Z3199⟩,⟨⟨Z686,(R (R (R Z4789 u8 8) u36 36) u72 72),Z686,Z686⟩,⟨Z1552,(R (R Z7101 u21 21) u85 85),Z1552,Z1552⟩,⟨(R u121 Z2529 121),Z7774,(R u121 Z2529 121),(R u121 Z2529 121)⟩,Z3386⟩,⟨⟨Z809,Z5158,Z809,Z809⟩,⟨Z1817,Z7366,Z1817,Z1817⟩,Z2687,Z3691⟩⟩,⟨⟨⟨(R u65 Z125 65),(R (R Z4016 u8 8) u72 72),(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R u88 Z1133 88),Z6842,(R u88 Z1133 88),(R u88 Z1133 88)⟩,⟨(R (R Z2165 u74 74) u108 108),Z7537,(R (R Z2165 u74 74) u108 108),(R (R Z2165 u74 74) u108 108)⟩,(R u57 Z2950 57)⟩,⟨⟨(R u27 Z518 27),Z4552,(R u27 Z518 27),(R u27 Z518 27)⟩,⟨(R u91 Z1428 91),(R (R Z7002 u44 44) u108 108),(R u91 Z1428 91),(R u91 Z1428 91)⟩,⟨Z2404,(R (R Z7620 u21 21) u85 85),Z2404,Z2404⟩,(R Z3260 u123 123)⟩,⟨⟨(R Z718 u74 74),(R (R (R Z4839 u8 8) u36 36) u72 72),(R Z718 u74 74),(R Z718 u74 74)⟩,⟨(R u91 Z1598 91),(R (R Z7154 u44 44) u108 108),(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨Z2574,(R (R Z7798 u44 44) u108 108),Z2574,Z2574⟩,Z3472⟩,⟨⟨Z883,Z5458,Z883,Z883⟩,⟨(R Z1870 u108 108),Z7395,(R Z1870 u108 108),(R Z1870 u108 108)⟩,(R Z2748 u85 85),Z3747⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3816,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z935,(R Z5774 u36 36),Z935,Z935⟩,⟨(R u37 Z1969 37),(R (R Z7437 u44 44) u108 108),(R u37 Z1969 37),(R u37 Z1969 37)⟩,Z2824⟩,⟨⟨(R u37 (R u1 Z207 1) 37),Z4256,(R u37 (R u1 Z207 1) 37),(R u37 (R u1 Z207 1) 37)⟩,⟨(R u88 Z1229 88),(R (R Z6919 u21 21) u85 85),(R u88 Z1229 88),(R u88 Z1229 88)⟩,⟨(R u37 Z2291 37),Z7560,(R u37 Z2291 37),(R u37 Z2291 37)⟩,(R (R Z3101 u108 108) u123 123)⟩,⟨⟨Z621,Z4692,Z621,Z621⟩,⟨Z1508,Z7030,Z1508,Z1508⟩,⟨Z2443,(R (R Z7713 u44 44) u108 108),Z2443,Z2443⟩,(R u120 Z3299 120)⟩,⟨⟨Z757,(R (R Z4887 u8 8) u72 72),Z757,Z757⟩,⟨(R u37 (R u1 Z1678 1) 37),Z7312,(R u37 (R u1 Z1678 1) 37),(R u37 (R u1 Z1678 1) 37)⟩,⟨Z2613,(R (R Z7832 u44 44) u108 108),Z2613,Z2613⟩,Z3575⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3859,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1003,(R (R Z6766 u21 21) u85 85),Z1003,Z1003⟩,⟨Z2011,Z7478,Z2011,Z2011⟩,(R u120 (R u88 Z2889 88) 120)⟩,⟨⟨Z300,Z4364,Z300,Z300⟩,⟨Z1351,Z6949,Z1351,Z1351⟩,⟨Z2345,(R (R Z7592 u21 21) u85 85),Z2345,Z2345⟩,(R u121 Z3150 121)⟩,⟨⟨Z673,(R (R Z4750 u8 8) u72 72),Z673,Z673⟩,⟨Z1535,Z7085,Z1535,Z1535⟩,⟨(R Z2484 u108 108),Z7754,(R Z2484 u108 108),(R Z2484 u108 108)⟩,Z3353⟩,⟨⟨Z781,Z5090,Z781,Z781⟩,⟨Z1762,Z7343,Z1762,Z1762⟩,(R (R Z2670 u36 36) u56 56),Z3641⟩⟩,⟨⟨⟨(R u1 Z89 1),(R (R Z3984 u8 8) u72 72),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1031,(R (R Z6810 u21 21) u85 85),Z1031,Z1031⟩,⟨Z2112,Z7512,Z2112,Z2112⟩,(R (R u57 (R Z2929 u25 25) 57) u59 59)⟩,⟨⟨(R (R Z455 u74 74) u89 89),Z4480,(R (R Z455 u74 74) u89 89),(R (R Z455 u74 74) u89 89)⟩,⟨(R u27 Z1396 27),Z6983,(R u27 Z1396 27),(R u27 Z1396 27)⟩,⟨(R Z2377 u102 102),(R (R Z7608 u21 21) u85 85),(R Z2377 u102 102),(R Z2377 u102 102)⟩,Z3204⟩,⟨⟨(R u10 Z690 10),(R (R Z4801 u8 8) u72 72),(R u10 Z690 10),(R u10 Z690 10)⟩,⟨(R u27 Z1564 27),(R (R Z7105 u21 21) u85 85),(R u27 Z1564 27),(R u27 Z1564 27)⟩,⟨Z2547,(R (R Z7780 u44 44) u108 108),Z2547,Z2547⟩,Z3415⟩,⟨⟨(R Z824 u72 72),Z5177,(R Z824 u72 72),(R Z824 u72 72)⟩,⟨Z1850,(R (R Z7378 u44 44) u108 108),Z1850,Z1850⟩,(R u120 Z2692 120),Z3707⟩⟩,⟨⟨⟨(R u65 Z130 65),(R (R Z4024 u8 8) u72 72),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u88 Z1137 88),Z6851,(R u88 Z1137 88),(R u88 Z1137 88)⟩,⟨Z2170,Z7542,Z2170,Z2170⟩,(R u121 Z2973 121)⟩,⟨⟨(R u91 Z546 91),(R Z4568 u36 36),(R u91 Z546 91),(R u91 Z546 91)⟩,⟨(R (R Z1469 u21 21) u25 25),Z7007,(R (R Z1469 u21 21) u25 25),(R (R Z1469 u21 21) u25 25)⟩,⟨Z2414,(R (R Z7624 u21 21) u85 85),Z2414,Z2414⟩,Z3265⟩,⟨⟨(R Z723 u74 74),(R (R Z4853 u8 8) u72 72),(R Z723 u74 74),(R Z723 u74 74)⟩,⟨(R Z1630 u24 24),Z7159,(R Z1630 u24 24),(R Z1630 u24 24)⟩,⟨Z2583,(R (R Z7802 u44 44) u108 108),Z2583,Z2583⟩,Z3493⟩,⟨⟨Z901,(R Z5467 u36 36),Z901,Z901⟩,⟨(R u37 Z1885 37),Z7401,(R u37 Z1885 37),(R u37 Z1885 37)⟩,Z2771,Z3754⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3822,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u27 Z951 27),Z5842,(R u27 Z951 27),(R u27 Z951 27)⟩,⟨(R u37 Z1973 37),Z7447,(R u37 Z1973 37),(R u37 Z1973 37)⟩,(R Z2831 u56 56)⟩,⟨⟨(R u101 (R u65 Z238 65) 101),Z4280,(R u101 (R u65 Z238 65) 101),(R u101 (R u65 Z238 65) 101)⟩,⟨(R u120 (R u88 Z1240 88) 120),(R (R Z6925 u44 44) u108 108),(R u120 (R u88 Z1240 88) 120),(R u120 (R u88 Z1240 88) 120)⟩,⟨(R u101 Z2310 101),(R (R Z7578 u21 21) u85 85),(R u101 Z2310 101),(R u101 Z2310 101)⟩,(R u57 Z3111 57)⟩,⟨⟨Z643,Z4728,Z643,Z643⟩,⟨Z1512,Z7036,Z1512,Z1512⟩,⟨Z2450,Z7721,Z2450,Z2450⟩,(R u120 Z3305 120)⟩,⟨⟨Z761,(R (R Z4895 u8 8) u72 72),Z761,Z761⟩,⟨(R u101 (R u65 Z1704 65) 101),Z7318,(R u101 (R u65 Z1704 65) 101),(R u101 (R u65 Z1704 65) 101)⟩,⟨Z2626,Z7838,Z2626,Z2626⟩,Z3603⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3864,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R Z1011 u24 24),(R (R Z6780 u21 21) u85 85),(R Z1011 u24 24),(R Z1011 u24 24)⟩,⟨(R (R (R Z2035 u8 8) u38 38) u56 56),Z7488,(R (R (R Z2035 u8 8) u38 38) u56 56),(R (R (R Z2035 u8 8) u38 38) u56 56)⟩,(R u120 (R u88 Z2894 88) 120)⟩,⟨⟨(R Z324 u8 8),Z4412,(R Z324 u8 8),(R Z324 u8 8)⟩,⟨(R (R Z1357 u74 74) u89 89),Z6955,(R (R Z1357 u74 74) u89 89),(R (R Z1357 u74 74) u89 89)⟩,⟨(R Z2354 u38 38),(R (R Z7596 u21 21) u85 85),(R Z2354 u38 38),(R Z2354 u38 38)⟩,Z3173⟩,⟨⟨(R u10 Z677 10),(R (R Z4757 u8 8) u72 72),(R u10 Z677 10),(R u10 Z677 10)⟩,⟨Z1543,Z7091,Z1543,Z1543⟩,⟨(R u57 Z2497 57),Z7758,(R u57 Z2497 57),(R u57 Z2497 57)⟩,Z3373⟩,⟨⟨Z793,Z5116,Z793,Z793⟩,⟨(R Z1787 u36 36),(R (R Z7355 u44 44) u108 108),(R Z1787 u36 36),(R Z1787 u36 36)⟩,Z2677,Z3649⟩⟩,⟨⟨⟨(R u1 Z99 1),(R (R Z4000 u8 8) u72 72),(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z1039,(R (R Z6814 u21 21) u85 85),Z1039,Z1039⟩,⟨Z2134,(R (R Z7524 u44 44) u108 108),Z2134,Z2134⟩,(R u121 Z2939 121)⟩,⟨⟨(R u10 Z475 10),(R Z4516 u36 36),(R u10 Z475 10),(R u10 Z475 10)⟩,⟨(R u27 Z1402 27),Z6990,(R u27 Z1402 27),(R u27 Z1402 27)⟩,⟨Z2382,(R (R (R (R Z7612 u21 21) u44 44) u85 85) u108 108),Z2382,Z2382⟩,Z3209⟩,⟨⟨Z701,(R (R Z4810 u8 8) u72 72),Z701,Z701⟩,⟨(R u27 Z1571 27),(R (R Z7130 u44 44) u108 108),(R u27 Z1571 27),(R u27 Z1571 27)⟩,⟨Z2554,Z7784,Z2554,Z2554⟩,Z3441⟩,⟨⟨(R Z828 u72 72),(R Z5379 u36 36),(R Z828 u72 72),(R Z828 u72 72)⟩,⟨Z1857,(R (R Z7382 u44 44) u108 108),Z1857,Z1857⟩,(R u37 Z2703 37),Z3719⟩⟩,⟨⟨⟨(R Z165 u36 36),(R (R Z4040 u8 8) u72 72),(R Z165 u36 36),(R Z165 u36 36)⟩,⟨Z1141,(R (R Z6865 u44 44) u108 108),Z1141,Z1141⟩,⟨(R (R Z2217 u108 108) u123 123),(R (R Z7548 u44 44) u108 108),(R (R Z2217 u108 108) u123 123),(R (R Z2217 u108 108) u123 123)⟩,(R u121 Z2977 121)⟩,⟨⟨(R u91 Z557 91),Z4616,(R u91 Z557 91),(R u91 Z557 91)⟩,⟨(R (R Z1495 u85 85) u89 89),(R (R Z7017 u44 44) u108 108),(R (R Z1495 u85 85) u89 89),(R (R Z1495 u85 85) u89 89)⟩,⟨Z2424,(R (R Z7628 u21 21) u85 85),Z2424,Z2424⟩,Z3271⟩,⟨⟨Z729,(R (R (R Z4859 u8 8) u36 36) u72 72),Z729,Z729⟩,⟨(R u88 Z1643 88),Z7165,(R u88 Z1643 88),(R u88 Z1643 88)⟩,⟨Z2587,(R (R Z7820 u44 44) u108 108),Z2587,Z2587⟩,Z3510⟩,⟨⟨Z909,Z5497,Z909,Z909⟩,⟨(R u101 Z1896 101),Z7409,(R u101 Z1896 101),(R u101 Z1896 101)⟩,(R Z2778 u38 38),Z3776⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p24568 ok24568)
