import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1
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
private def s18329 : Store4 := (node (node (node (node (node (node (lf 155655) (lf 14764703764) (lf 155655) (lf 155655)) (lf 12175328519692063703106) (lf 132507192107185) (lf 12012650508)) (node (node (lf 51129237020685) (lf 1153009474127298592) (lf 51129237020685) (lf 51129237020685)) (lf 6510256201) (lf 141304358887647) (lf 990869989521211404)) (node (node (lf 26941055082509) (lf 108863462883376) (lf 26941055082509) (lf 26941055082509)) (lf 70925010313297) (lf 3227973) (lf 1071953475719790604)) (node (node (lf 137451705688242) (lf 1071977664975962192) (lf 137451705688242) (lf 137451705688242)) (lf 8255299691) (lf 9150548914451132366872) (lf 1071934784022020110))) (node (node (node (lf 9961593105864873598982) (lf 129749620490260) (lf 9961593105864873598982) (lf 9961593105864873598982)) (lf 6241755149) (lf 2056439) (lf 130853897093132)) (node (node (lf 122608365609119) (lf 891800691847757856) (lf 122608365609119) (lf 122608365609119)) (lf 8255168603) (lf 3162371) (lf 127550328307724)) (node (node (lf 105015240155279) (lf 8781641067768174051376) (lf 105015240155279) (lf 105015240155279)) (lf 1876069) (lf 3211601) (lf 130849266237452)) (node (lf 96718788228421268019740704) (lf 139104127639725) (lf 8412616103305648078876) (lf 78070694838286))) (node (node (node (lf 29139004465171) (lf 990876586591158298) (lf 29139004465171) (lf 29139004465171)) (lf 16040714439) (lf 16980549845) (lf 135801497583652)) (node (node (lf 1008894837821505688) (lf 8781713116566119088160) (lf 1008894837821505688) (lf 1008894837821505688)) (lf 8265136760400524181660) (lf 3244303) (lf 1153006175592333324)) (node (node (lf 434227) (lf 15570108496) (lf 434227) (lf 434227)) (lf 128108608413863) (lf 3309923) (lf 1044956066809085964)) (node (lf 11953868503918762827842) (lf 110621361578709332567834702) (lf 8412724198492798189612) (lf 792718200033984532))) (node (node (node (lf 50029859676187) (lf 990876586591518746) (lf 50029859676187) (lf 50029859676187)) (lf 14765695186) (lf 1153058410315186360) (lf 16577839214)) (node (node (lf 15436464295) (lf 122052099473444) (lf 15436464295) (lf 15436464295)) (lf 8265145767599913156766) (lf 3522857) (lf 108856349065228)) (node (node (lf 1466519) (lf 120952453726276) (lf 1466519) (lf 1466519)) (lf 66528037642281) (lf 3449251) (lf 9529622542)) (node (lf 57729259987013) (lf 62129856913489) (lf 8855473093253559795784) (lf 4563697684)))) (node (node (node (node (lf 548883) (lf 15972810772) (lf 548883) (lf 548883)) (lf 1794255) (lf 132507057856689) (lf 98418102239244)) (node (node (lf 14765260957) (lf 8560081971703559094304) (lf 14765260957) (lf 14765260957)) (lf 6510157849) (lf 9445881518900173848766) (lf 1071934784021839884)) (node (node (lf 1441965) (lf 127555160834096) (lf 1441965) (lf 1441965)) (lf 70925010214945) (lf 3162439) (lf 14764703756)) (node (node (lf 8523341883) (lf 1071984262045827152) (lf 8523341883) (lf 8523341883)) (lf 16846266603) (lf 954848888546983964) (lf 8117360104038119899150))) (node (node (node (lf 13825851535) (lf 1071978764487606292) (lf 13825851535) (lf 13825851535)) (lf 1695823) (lf 2056419) (lf 12013649934)) (node (node (lf 8191210140627843104918) (lf 1062937480237973536) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 16846135515) (lf 3326211) (lf 720660604922314764)) (node (node (lf 1071961176731410598) (lf 14898937924) (lf 1071961176731410598) (lf 1071961176731410598)) (lf 59930162274341) (lf 3342673) (lf 999907975236206604)) (node (lf 106115288670369) (lf 130307497500845) (lf 8855392004271011168284) (lf 891790796914212878))) (node (node (node (lf 10182981059645553156114) (lf 8707655920994969059354) (lf 10182981059645553156114) (lf 10182981059645553156114)) (lf 16040714383) (lf 974951) (lf 12013928496)) (node (node (lf 303139) (lf 96762392346660) (lf 303139) (lf 303139)) (lf 9298167940976408625308) (lf 3162395) (lf 87965493886988)) (node (node (lf 31339638464533) (lf 127558113624156) (lf 31339638464533) (lf 31339638464533)) (lf 9076870068535266164902) (lf 3244397) (lf 1062971565098647564)) (node (lf 1630279) (lf 132507192090799) (lf 8412616116499787612212) (lf 1062934181702746132))) (node (node (node (lf 102265185861787) (lf 8781713113267584204826) (lf 102265185861787) (lf 102265185861787)) (lf 6376054855) (lf 17114816699) (lf 1112516666208354398)) (node (node (lf 10920940896786848227366) (lf 127550328799268) (lf 10920940896786848227366) (lf 10920940896786848227366)) (lf 1843297) (lf 3260715) (lf 127550328438796)) (node (node (lf 3825639465) (lf 140746078945348) (lf 3825639465) (lf 3825639465)) (lf 108807751488355205353373736) (lf 3416479) (lf 1152999578522517518)) (node (lf 5436416069) (lf 62129856716849) (lf 9150548947436481200212) (lf 122052099211284)))) (node (node (node (node (lf 4764917767) (lf 120952453627924) (lf 4764917767) (lf 4764917767)) (lf 1679437) (lf 1153054011731804336) (lf 12013043724)) (node (node (lf 52231030431759) (lf 108862389141536) (lf 52231030431759) (lf 52231030431759)) (lf 12691792315561036808216) (lf 141304358772929) (lf 2416082956)) (node (node (lf 15839133869) (lf 990888681219326000) (lf 15839133869) (lf 15839133869)) (lf 141302345474209) (lf 3293511) (lf 15972810764)) (node (node (lf 17114341567) (lf 8781695135152958406748) (lf 17114341567) (lf 17114341567)) (lf 110016824881924623630630988) (lf 8486285986010308657180) (lf 108861181181966))) (node (node (node (lf 5435940877) (lf 1153052355081388052) (lf 5435940877) (lf 5435940877)) (lf 5436465167) (lf 1859763) (lf 98417028366356)) (node (node (lf 88521357631641) (lf 1044923081460154400) (lf 88521357631641) (lf 88521357631641)) (lf 51133398294557) (lf 3178765) (lf 84666958954508)) (node (node (lf 3288719401) (lf 17180917828) (lf 3288719401) (lf 3288719401)) (lf 134155989721314) (lf 3178845) (lf 1153030364848504844)) (node (lf 1153027620231119024) (lf 9298240007368015970476) (lf 8264916051025648255006) (lf 1044913185855504398))) (node (node (node (lf 14429659287) (lf 120956614574106) (lf 14429659287) (lf 14429659287)) (lf 101553901350691461298487368) (lf 2023655) (lf 2023492)) (node (node (lf 55528357437477) (lf 557092) (lf 55528357437477) (lf 55528357437477)) (lf 69825364451359) (lf 3293467) (lf 999887084514967564)) (node (node (lf 16376045746) (lf 130856782774366) (lf 16376045746) (lf 16376045746)) (lf 57731273498665) (lf 3211631) (lf 1071984262045827084)) (node (lf 1035945575865450695) (lf 8855513644349823500462) (lf 9371900862525073948744) (lf 891800691847462932))) (node (node (node (lf 119859250970779) (lf 10737713184) (lf 119859250970779) (lf 119859250970779)) (lf 1108003719927611542) (lf 70926889492573) (lf 78066667864076)) (node (node (lf 1342130966965370914) (lf 999920069864292388) (lf 1342130966965370914) (lf 1342130966965370914)) (lf 53332690051105) (lf 3408183) (lf 11811553292)) (node (node (lf 16711688377) (lf 1062977062656868420) (lf 16711688377) (lf 16711688377)) (lf 1117024664621465828) (lf 1080950779504255006) (lf 87970459942926)) (node (lf 15638012103) (lf 70926084186193) (lf 9150593984532266614870) (lf 96761587040276)))) (node (node (node (node (lf 3020136461) (lf 1062958370958917652) (lf 3020136461) (lf 3020136461)) (lf 5436448781) (lf 2056437) (lf 7986610188)) (node (node (lf 88521357582479) (lf 127554087092256) (lf 88521357582479) (lf 88521357582479)) (lf 6376104027) (lf 9482770506747171700928) (lf 108856348934156)) (node (node (lf 7449600047) (lf 999895880608383024) (lf 7449600047) (lf 7449600047)) (lf 6913040483) (lf 3260747) (lf 120952453627916)) (node (lf 17114325167) (lf 110016824868412175078228012) (lf 7379562406379015110684) (lf 127552879132686))) (node (node (node (lf 5436088333) (lf 792718200034066458) (lf 5436088333) (lf 5436088333)) (lf 7449862223) (lf 8389566565) (lf 135805256138772)) (node (node (lf 123708011454623) (lf 8781641058972081029152) (lf 123708011454623) (lf 123708011454623)) (lf 139103322218715) (lf 3293453) (lf 999883785980035084)) (node (node (lf 105564995961004) (lf 130855172161606) (lf 105564995961004) (lf 105564995961004)) (lf 61029942616135) (lf 3162463) (lf 129749620490252)) (node (lf 680003) (lf 62129856929895) (lf 1080973869248479272) (lf 8191345238716696985614))) (node (node (node (lf 2214797333) (lf 84667764604954) (lf 2214797333) (lf 2214797333)) (lf 6241820741) (lf 113643749955258445950943288) (lf 2023504)) (node (node (lf 3154452519) (lf 15972810788) (lf 3154452519) (lf 3154452519)) (lf 105785658228184424395685918) (lf 3309861) (lf 1153009474127265804)) (node (node (lf 1515687) (lf 140753461313646) (lf 1515687) (lf 1515687)) (lf 66527500754985) (lf 3342703) (lf 1153052355081388044)) (node (lf 126458200178887) (lf 70926084202605) (lf 8412724213885960978504) (lf 1062937480237678612))) (node (node (node (lf 51129237069845) (lf 999887084515000352) (lf 51129237069845) (lf 51129237069845)) (lf 5839167513) (lf 1153060609606910172) (lf 9529573388)) (node (node (lf 7315267629) (lf 1071984262045827108) (lf 7315267629) (lf 7315267629)) (lf 70925010329681) (lf 3522881) (lf 990888681219162124)) (node (node (lf 4228341787) (lf 1044943972181082182) (lf 4228341787) (lf 4228341787)) (lf 1117024664621449416) (lf 7896161310237346398232) (lf 9529753614)) (node (lf 876621) (lf 62129454063665) (lf 9372026976508780085344) (lf 1062946276330831892))))) (node (node (node (node (node (lf 286727) (lf 14898937876) (lf 286727) (lf 286727)) (lf 1695949) (lf 132507192074417) (lf 16576053260)) (node (node (lf 121506840682651) (lf 96767761055776) (lf 121506840682651) (lf 121506840682651)) (lf 8120967253) (lf 140203773386943) (lf 999877188910170124)) (node (node (lf 59926672416805) (lf 11811815472) (lf 59926672416805) (lf 59926672416805)) (lf 53332555735073) (lf 3260741) (lf 557068)) (node (node (lf 4362592303) (lf 1062971565098647632) (lf 4362592303) (lf 4362592303)) (lf 909419) (lf 9150593950447406153752) (lf 96766553096206))) (node (node (node (lf 113811198828687) (lf 130849266335764) (lf 113811198828687) (lf 113811198828687)) (lf 7315496973) (lf 2023651) (lf 135805658841100)) (node (node (lf 87421577519247) (lf 87966299488288) (lf 87421577519247) (lf 87421577519247)) (lf 6376087579) (lf 3227907) (lf 129749619998732)) (node (node (lf 131404458762415) (lf 13288128580) (lf 131404458762415) (lf 131404458762415)) (lf 59930430971973) (lf 3244369) (lf 140746078846988)) (node (lf 106115691323553) (lf 139104396091621) (lf 9150485866255372320796) (lf 999877188910612494))) (node (node (node (lf 29139004497941) (lf 999883785980117018) (lf 29139004497941) (lf 29139004497941)) (lf 13893165199) (lf 16980549813) (lf 12013142052)) (node (node (lf 1008911880453079196) (lf 11811553316) (lf 1008911880453079196) (lf 1008911880453079196)) (lf 9298167940976811344028) (lf 3178773) (lf 87963346403340)) (node (node (lf 483379) (lf 15838576720) (lf 483379) (lf 483379)) (lf 131407143526599) (lf 3309929) (lf 1071977664975962124)) (node (lf 11953940561512800755778) (lf 110620845065368920025317422) (lf 8855446056262632734764) (lf 10334978068))) (node (node (node (lf 50031738740763) (lf 1062934181703188506) (lf 50031738740763) (lf 50031738740763)) (lf 16376307922) (lf 17114833147) (lf 1062958375723958342)) (node (node (lf 57727112241189) (lf 127550328700964) (lf 57727112241189) (lf 57727112241189)) (lf 9371954918371161194654) (lf 3162411) (lf 5369004044)) (node (node (lf 1564823) (lf 122052099571780) (lf 1564823) (lf 1564823)) (lf 62129453998121) (lf 3539321) (lf 78070694445070)) (node (lf 5436416071) (lf 62129856913457) (lf 9150620998433449492552) (lf 108856349065236)))) (node (node (node (node (lf 548899) (lf 17180917780) (lf 548899) (lf 548899)) (lf 1925327) (lf 141303419347121) (lf 135801497583628)) (node (node (lf 1302559) (lf 8707655924293503942688) (lf 1302559) (lf 1302559)) (lf 8120967193) (lf 9408965512754617893054) (lf 1152999578522468364)) (node (node (lf 15839133869) (lf 140749300564016) (lf 15839133869) (lf 15839133869)) (lf 141302345490653) (lf 3211591) (lf 14898937868)) (node (node (lf 8523341871) (lf 1153049056546455632) (lf 8523341871) (lf 8523341871)) (lf 1941613) (lf 7822194192156302082076) (lf 8707655914397899292686))) (node (node (node (lf 113261375897743) (lf 1062977062656868372) (lf 113261375897743) (lf 113261375897743)) (lf 5436465223) (lf 2056403) (lf 16577052686)) (node (node (lf 8191210140077751713934) (lf 8707755003485306273824) (lf 8191210140077751713934) (lf 8191210140077751713934)) (lf 14832853147) (lf 3547567) (lf 84664811470860)) (node (node (lf 1071961176664227982) (lf 15570108484) (lf 1071961176664227982) (lf 1071961176664227982)) (lf 130307766132963) (lf 3211609) (lf 1044943972181000204)) (node (lf 141300197695665) (lf 9298240007368016167116) (lf 8855446047466539712540) (lf 8781541969884674048014))) (node (node (node (lf 10182981059645553180693) (lf 8781442897289941483546) (lf 10182981059645553180693) (lf 10182981059645553180693)) (lf 7583965263) (lf 974935) (lf 98418102501424)) (node (node (lf 811043) (lf 990888681219162148) (lf 811043) (lf 811043)) (lf 53332690034775) (lf 3195163) (lf 891800691847462924)) (node (node (lf 64324987297813) (lf 129757136912476) (lf 64324987297813) (lf 64324987297813)) (lf 9076870067985174806694) (lf 3309933) (lf 1071978764487606284)) (node (lf 98531217821735768226848834) (lf 132507192058031) (lf 7896161336625625464904) (lf 87963346403348))) (node (node (node (lf 119857371906203) (lf 9445795899922336022554) (lf 119857371906203) (lf 119857371906203)) (lf 6376054807) (lf 16846250171) (lf 1062971569863491678)) (node (node (lf 1342130966160048162) (lf 129749620490276) (lf 1342130966160048162) (lf 1342130966160048162)) (lf 6510338141) (lf 3309867) (lf 129749620129804)) (node (node (lf 8120639541) (lf 1044956066809086020) (lf 8120639541) (lf 8120639541)) (lf 128108608659657) (lf 3383707) (lf 84671925010446)) (node (lf 57729796874309) (lf 70926084186217) (lf 9150593983432754987092) (lf 130849265975316)))) (node (node (node (node (lf 9666409167489918418951) (lf 122052099473428) (lf 9666409167489918418951) (lf 9666409167489918418951)) (lf 5436448837) (lf 1153054011597586608) (lf 16576446476)) (node (node (lf 88521357615247) (lf 10738073632) (lf 88521357615247) (lf 88521357615247)) (lf 12691900407449786056728) (lf 141304224751809) (lf 96760244633612)) (node (node (lf 1433647) (lf 891809488611885104) (lf 1433647) (lf 1433647)) (lf 140752589668572) (lf 3162443) (lf 17180917772)) (node (node (lf 12819325103) (lf 9445804944504986124382) (lf 12819325103) (lf 12819325103)) (lf 110016824881924623630630956) (lf 7379508363183486566428) (lf 9530114062))) (node (node (node (lf 5436088335) (lf 720660605190799386) (lf 5436088335) (lf 5436088335)) (lf 6375989319) (lf 1728691) (lf 12013142036)) (node (node (lf 106113677910173) (lf 1062937480238071840) (lf 106113677910173) (lf 106113677910173)) (lf 105181121531399715726983244) (lf 3195149) (lf 891797393312530444)) (node (node (lf 7583703081) (lf 13288210502) (lf 7583703081) (lf 7583703081)) (lf 134156258156770) (lf 3195229) (lf 120952453726220)) (node (lf 1153027620231119008) (lf 9298226494919463764140) (lf 9150485867354883948574) (lf 1062927584633421838))) (node (node (node (lf 14429708439) (lf 130852219371546) (lf 14429708439) (lf 14429708439)) (lf 14430150867) (lf 2023639) (lf 655411)) (node (node (lf 55528894308389) (lf 655396) (lf 55528894308389) (lf 55528894308389)) (lf 105785658228184424664186958) (lf 3326235) (lf 1044923081459761164)) (node (node (lf 93696104730989123072213014) (lf 140752387571806) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (lf 66528037642343) (lf 3260783) (lf 1153049056546455564)) (node (lf 117661570236615) (lf 9372026984762097385646) (lf 8265105225299742343240) (lf 87966299193364))) (node (node (node (lf 1286173) (lf 87965493919776) (lf 1286173) (lf 1286173)) (lf 1108007568553853078) (lf 68727329366109) (lf 720654007852449804)) (node (node (lf 1417261) (lf 1071977664975962148) (lf 1417261) (lf 1417261)) (lf 6510338129) (lf 3522875) (lf 96761587040268)) (node (node (lf 16711622809) (lf 1071984262045827140) (lf 16711622809) (lf 16711622809)) (lf 1080992019110461640) (lf 1080969471201927232) (lf 720654010268516366)) (node (lf 15570903238) (lf 70926084186161) (lf 9371954913417183887446) (lf 891809487940616212)))) (node (node (node (node (lf 1207006484530167821) (lf 1071965570347876372) (lf 1207006484530167821) (lf 1207006484530167821)) (lf 6241755205) (lf 2007267) (lf 16576544780)) (node (node (lf 122606352326807) (lf 129753110380576) (lf 122606352326807) (lf 122606352326807)) (lf 6241869907) (lf 9482770506746634698944) (lf 5368872972)) (node (node (lf 7449468943) (lf 1044931877553176624) (lf 7449468943) (lf 7449468943)) (lf 106993846205060452603936802) (lf 3293515) (lf 122052099473420)) (node (lf 17114325151) (lf 110016824881924623227781164) (lf 7822320292945868685340) (lf 129751902421006))) (node (node (node (lf 5436219405) (lf 10335059994) (lf 5436219405) (lf 5436219405)) (lf 6375989263) (lf 16980582645) (lf 129754385448980)) (node (node (lf 106113677893785) (lf 8707863089876363362336) (lf 106113677893785) (lf 106113677893785)) (lf 139103053766869) (lf 3326221) (lf 1044919782924828684)) (node (node (lf 131953275027628) (lf 140750776959046) (lf 131953275027628) (lf 131953275027628)) (lf 131407277777123) (lf 3211615) (lf 130849266335756)) (node (lf 811075) (lf 69826572574827) (lf 1117002666804314152) (lf 8560289127390813863950))) (node (node (node (lf 10805780631) (lf 999883785980379162) (lf 10805780631) (lf 10805780631)) (lf 6241820693) (lf 141303956185273) (lf 14765416540)) (node (node (lf 2751782919) (lf 17180917796) (lf 2751782919) (lf 2751782919)) (lf 123710025162911) (lf 3326245) (lf 96760244764684)) (node (node (lf 1515671) (lf 108857020432452) (lf 1515671) (lf 1515671)) (lf 62129454227529) (lf 3391859) (lf 720654007852498958)) (node (lf 1646665) (lf 62129856946257) (lf 8855446071655795523656) (lf 1071944679626637332))) (node (node (node (lf 51129237069837) (lf 1044923081459793952) (lf 51129237069837) (lf 51129237069837)) (lf 8120967255) (lf 1153060609204256988) (lf 78069889089548)) (node (node (lf 3020201997) (lf 1153049056546455588) (lf 3020201997) (lf 3020201997)) (lf 53332689952801) (lf 3547567) (lf 999895880608120844)) (node (node (lf 11585104751532957909018) (lf 1071965570347958342) (lf 11585104751532957909018) (lf 11585104751532957909018)) (lf 1925227) (lf 8265096191712208519192) (lf 78070694576142)) (node (lf 745551) (lf 70926083956785) (lf 9372063014101892137072) (lf 1071953475719790612))))) (node (node (node (node (node (lf 548871) (lf 15570108436) (lf 548871) (lf 548871)) (lf 1794253) (lf 141303419363505) (lf 98417028366348)) (node (node (lf 10738704538) (lf 792721499911225376) (lf 10738704538) (lf 10738704538)) (lf 6510256153) (lf 9445881521099734106334) (lf 1044913185854963724)) (node (node (lf 59926672416781) (lf 120958090969136) (lf 59926672416781) (lf 59926672416781)) (lf 8657838161) (lf 3293509) (lf 13288128524)) (node (node (lf 4362592287) (lf 1071978764487606352) (lf 4362592287) (lf 4362592287)) (lf 16040960235) (lf 774704900767809564) (lf 7305703364793423233038))) (node (node (node (lf 11678236815) (lf 1062970465587003412) (lf 11678236815) (lf 11678236815)) (lf 15906611405) (lf 2023635) (lf 806241099852414990)) (node (node (lf 122606218076303) (lf 999887084515262496) (lf 122606218076303) (lf 122606218076303)) (lf 14967087323) (lf 3293443) (lf 130849265844236)) (node (node (lf 131403519221903) (lf 655428) (lf 131403519221903) (lf 131403519221903)) (lf 59930430971941) (lf 3260753) (lf 108857020432396)) (node (lf 141300197744817) (lf 132507057823917) (lf 7896161312436369653788) (lf 1044913185855406094))) (node (node (node (lf 46732801187861) (lf 96767358402586) (lf 46732801187861) (lf 46732801187861)) (lf 16040845519) (lf 16443547829) (lf 127555362160676)) (node (node (lf 1008911880453079192) (lf 96761587040292) (lf 1008911880453079192) (lf 1008911880453079192)) (lf 9298167940976811278492) (lf 3227925) (lf 792721498568917004)) (node (node (lf 1482931) (lf 15972810832) (lf 1482931) (lf 1482931)) (lf 9076870068535266394310) (lf 3178861) (lf 1153042459476590604)) (node (lf 11953940565910847266882) (lf 110621361578709332567638062) (lf 8855464070661142249516) (lf 84666958954516))) (node (node (node (lf 50031738707987) (lf 8781650062872800903194) (lf 50031738707987) (lf 50031738707987)) (lf 16376365269) (lf 16980598971) (lf 120958292295760)) (node (node (lf 57727649128485) (lf 108857020432420) (lf 57727649128485) (lf 57727649128485)) (lf 9371954918371161129118) (lf 3195179) (lf 120952453365772)) (node (node (lf 1368215) (lf 127550328799300) (lf 1368215) (lf 1368215)) (lf 108807751488355205487820872) (lf 3187075) (lf 999877188910219278)) (node (lf 57729796874311) (lf 70926084202577) (lf 9150666034429723279432) (lf 5369004052)))) (node (node (node (node (lf 1161964990027153414) (lf 108856349327380) (lf 1161964990027153414) (lf 1161964990027153414)) (lf 1925339) (lf 141303419314353) (lf 1466380)) (node (node (lf 52229017165851) (lf 8781442900588476366880) (lf 52229017165851) (lf 52229017165851)) (lf 8120770585) (lf 2105473) (lf 84664140333068)) (node (node (lf 15839133869) (lf 891809487940780080) (lf 15839133869) (lf 15839133869)) (lf 123710025212065) (lf 3227975) (lf 15570108428)) (node (node (lf 12953575611) (lf 1071986461069115472) (lf 12953575611) (lf 12953575611)) (lf 68726792478821) (lf 8855211860285916020764) (lf 8781442890692871716878))) (node (node (node (lf 2214715405) (lf 1071986461069115412) (lf 2214715405) (lf 2214715405)) (lf 6376005711) (lf 2056371) (lf 98415820800014)) (node (node (lf 1318945) (lf 990879885126402080) (lf 1318945) (lf 1318945)) (lf 14967070875) (lf 3358983) (lf 792718200033984524)) (node (node (lf 1450033) (lf 15838576708) (lf 1450033) (lf 1450033)) (lf 134706081112293) (lf 3227993) (lf 1062958370958917644)) (node (lf 141300197695649) (lf 9298240007368016167084) (lf 9150593952646429409308) (lf 990869989521752078))) (node (node (node (lf 1237015) (lf 10335322138) (lf 1237015) (lf 1237015)) (lf 7583965257) (lf 2040055) (lf 135801497845808)) (node (node (lf 29140078338083) (lf 999895880608120868) (lf 29140078338083) (lf 29140078338083)) (lf 69825498701915) (lf 3244315) (lf 87966299193356)) (node (node (lf 12349513906) (lf 130856648556636) (lf 12349513906) (lf 12349513906)) (lf 1908841) (lf 3342701) (lf 1153043558988234764)) (node (lf 98530627489893313900199942) (lf 140203773452463) (lf 8412670170690432434248) (lf 10737680404))) (node (node (node (lf 981886983952629915) (lf 9445804907121590779930) (lf 981886983952629915) (lf 981886983952629915)) (lf 1108007568553951430) (lf 2072701) (lf 1071984266676387944)) (node (node (lf 1342130966965370924) (lf 130849266335780) (lf 1342130966965370924) (lf 1342130966965370924)) (lf 53332690051153) (lf 3326251) (lf 130849265975308)) (node (node (lf 4362543145) (lf 1044957166320730180) (lf 4362543145) (lf 4362543145)) (lf 136904835915977) (lf 711654507528044572) (lf 693632413309550606)) (node (lf 7047028805) (lf 62129722695761) (lf 9298239993616737894484) (lf 140746078584852)))) (node (node (node (node (lf 1646745) (lf 127550328700948) (lf 1646745) (lf 1646745)) (lf 6241787981) (lf 111830139851395718072385586) (lf 5369126924)) (node (node (lf 105014166282395) (lf 120957017227296) (lf 105014166282395) (lf 105014166282395)) (lf 12691900407449651839000) (lf 141304224555201) (lf 163852)) (node (node (lf 3288719375) (lf 8191246178216592326704) (lf 3288719375) (lf 3288719375)) (lf 123709958095008) (lf 3195211) (lf 108856349327372)) (node (lf 17114325179) (lf 110016382146554406048989228) (lf 7822230220953321111580) (lf 120955809267726))) (node (node (node (lf 5436219407) (lf 87971265249306) (lf 5436219407) (lf 5436219407)) (lf 7449731143) (lf 9224480056518695862450) (lf 120958292295700)) (node (node (lf 106113677910169) (lf 1071944679627030560) (lf 106113677910169) (lf 106113677910169)) (lf 105180088500219139439820828) (lf 3244301) (lf 84667764260876)) (node (node (lf 106114751783085) (lf 122059079008326) (lf 106114751783085) (lf 106114751783085)) (lf 134156258181349) (lf 3277149) (lf 122052099571724)) (node (lf 565315) (lf 9298240007367613317292) (lf 1026930672914726952) (lf 1071934784022380558))) (node (node (node (lf 117658348617879) (lf 140747824168986) (lf 117658348617879) (lf 117658348617879)) (lf 14698602707) (lf 2039929) (lf 1466448)) (node (node (lf 10773348923201055662114) (lf 15570108452) (lf 10773348923201055662114) (lf 10773348923201055662114)) (lf 105784551419033653416149022) (lf 3277089) (lf 1062937480237678604)) (node (node (lf 1515699) (lf 130857453863016) (lf 1515699) (lf 1515699)) (lf 62129454243913) (lf 3285391) (lf 1071986461069115404)) (node (lf 126457663258823) (lf 1974385) (lf 8412679177889687191624) (lf 999887084514967572))) (node (node (node (lf 18143888236565) (lf 87966299226144) (lf 18143888236565) (lf 18143888236565)) (lf 6510272597) (lf 141304224653533) (lf 78067741605900)) (node (node (lf 3288703013) (lf 1071978764487606308) (lf 3288703013) (lf 3288703013)) (lf 8657838175) (lf 3350935) (lf 891809487940616204)) (node (node (lf 1116998273120764056) (lf 990900775847329862) (lf 1116998273120764056) (lf 1116998273120764056)) (lf 1117020816129425608) (lf 1080980466318344259) (lf 720654011073822734)) (node (lf 647245) (lf 62129722499121) (lf 9150621006130030886998) (lf 96762392346644)))) (node (node (node (node (lf 1171471) (lf 122052099571732) (lf 1171471) (lf 1171471)) (lf 7315497029) (lf 2007251) (lf 122057803939852)) (node (node (lf 105014166282383) (lf 130852622024736) (lf 105014166282383) (lf 105014166282383)) (lf 6241869851) (lf 9482770504547611443392) (lf 120952453234700)) (node (node (lf 97318524477583) (lf 1062946276331094064) (lf 97318524477583) (lf 97318524477583)) (lf 15504023779) (lf 3342667) (lf 127550328700940)) (node (lf 1581121) (lf 139104396091627) (lf 7896107269240841109532) (lf 130851414065166))) (node (node (node (lf 5436219425) (lf 84666959036442) (lf 5436219425) (lf 5436219425)) (lf 7449731087) (lf 16712114405) (lf 1044933530176258074)) (node (node (lf 123705863938201) (lf 8707908125872637149216) (lf 123705863938201) (lf 123705863938201)) (lf 139103322218653) (lf 3162383) (lf 1062934181702746124)) (node (node (lf 131954281685166) (lf 14764703824) (lf 131954281685166) (lf 131954281685166)) (lf 131407277777095) (lf 3277151) (lf 140746078945292)) (node (lf 55531042054213) (lf 69826572574823) (lf 1117019159478976552) (lf 8781650056275731136526))) (node (node (node (lf 12416458905) (lf 1044919782925172762) (lf 12416458905) (lf 12416458905)) (lf 5704818709) (lf 1153058410315284664) (lf 16577691740)) (node (node (lf 6912548903) (lf 108856349327396) (lf 6912548903) (lf 6912548903)) (lf 122610245099679) (lf 3375401) (lf 294924)) (node (node (lf 2023609) (lf 999907975236206660) (lf 2023609) (lf 2023609)) (lf 66527500738601) (lf 3539315) (lf 78067741655054)) (node (lf 44535120453701) (lf 62129856946225) (lf 8486529204579442917448) (lf 96760244764692))) (node (node (node (lf 18143888187405) (lf 1062937480237711392) (lf 18143888187405) (lf 18143888187405)) (lf 6510272537) (lf 2089087) (lf 891790796242665484)) (node (node (lf 7315234853) (lf 1153052355081388068) (lf 7315234853) (lf 7315234853)) (lf 6510321745) (lf 3178821) (lf 1044931877552914444)) (node (node (lf 138001528610971) (lf 8781650087062056714310) (lf 138001528610971) (lf 138001528610971)) (lf 7449976939) (lf 9150539907251877609496) (lf 990869989521391630)) (node (lf 876623) (lf 132507192107241) (lf 98415820259340) (lf 557076))))) (node (node (node (node (node (lf 286739) (lf 15838576660) (lf 286739) (lf 286739)) (lf 1925325) (lf 141303419347177) (lf 135800423710732)) (node (node (lf 14765236378) (lf 792721500716531744) (lf 14765236378) (lf 14765236378)) (lf 8120868889) (lf 9445881521099734106302) (lf 1062927584632881164)) (node (node (lf 59926403915789) (lf 122057602613296) (lf 59926403915789) (lf 59926403915789)) (lf 6510223393) (lf 3342661) (lf 655372)) (node (node (lf 4228341807) (lf 1062977062656868432) (lf 4228341807) (lf 4228341807)) (lf 15906726115) (lf 900805692213231644) (lf 792711605111881742))) (node (node (node (lf 13825720463) (lf 1062971565098647572) (lf 13825720463) (lf 13825720463)) (lf 15839494349) (lf 2023603) (lf 1112485874513608718)) (node (node (lf 122606218043535) (lf 1044923081460056096) (lf 122606218043535) (lf 122606218043535)) (lf 14832853203) (lf 3318163) (lf 140746078453772)) (node (node (lf 131403384938639) (lf 14764703812) (lf 131403384938639) (lf 131403384938639)) (lf 57731139018789) (lf 3293521) (lf 990900775847247884)) (node (lf 141300197744801) (lf 139104127590573) (lf 8412670146501176623132) (lf 1071934784022282254))) (node (node (node (lf 10182981046451145187346) (lf 7305703371390492999706) (lf 10182981046451145187346) (lf 10182981046451145187346)) (lf 14966972559) (lf 991351) (lf 135805256138788)) (node (node (lf 1008911880453062808) (lf 891809487940616228) (lf 1008911880453062808) (lf 1008911880453062808)) (lf 9298154428528259072156) (lf 3277077) (lf 10737680396)) (node (node (lf 1532083) (lf 17180917840) (lf 1532083) (lf 1532083)) (lf 9076870068535266394278) (lf 3195245) (lf 1044957166320730124)) (node (lf 11953940565911115702338) (lf 110621361574202983892762670) (lf 9298185928430976794668) (lf 84667764260884))) (node (node (node (lf 10404368998033204142098) (lf 8707908122574102265882) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 1761367) (lf 17114816747) (lf 1044957171353976926)) (node (node (lf 57728185999397) (lf 122052099571748) (lf 57728185999397) (lf 57728185999397)) (lf 9371950412022486253726) (lf 3244331) (lf 122052099211276)) (node (node (lf 9076653869361316282518) (lf 129749620490308) (lf 9076653869361316282518) (lf 9076653869361316282518)) (lf 108807456308923179341512744) (lf 3219847) (lf 1071934784021889038)) (node (lf 7047028807) (lf 70926084202545) (lf 8265105231896812109908) (lf 120952453365780)))) (node (node (node (node (lf 4764852231) (lf 5369266196) (lf 4764852231) (lf 4764852231)) (lf 128657491869900) (lf 1085498367919587504) (lf 2023436)) (node (node (lf 52228882915343) (lf 10737975328) (lf 52228882915343) (lf 52228882915343)) (lf 12691900407449786155080) (lf 70927023841401) (lf 87963077869580)) (node (node (lf 1933485) (lf 96762392510512) (lf 1933485) (lf 1933485)) (lf 141302345490593) (lf 3260743) (lf 15838576652)) (node (node (lf 12953575583) (lf 9445732885811436437596) (lf 12953575583) (lf 12953575583)) (lf 68727060930661) (lf 7379481341585722294300) (lf 9530015758))) (node (node (node (lf 3288457229) (lf 1153051255569743892) (lf 3288457229) (lf 3288457229)) (lf 7449747535) (lf 1859795) (lf 135799216144398)) (node (node (lf 87046201075363972919820312) (lf 999887084515360800) (lf 87046201075363972919820312) (lf 87046201075363972919820312)) (lf 1810525) (lf 3383707) (lf 10334978060)) (node (node (lf 35737416622121) (lf 15972810820) (lf 35737416622121) (lf 35737416622121)) (lf 129757943210210) (lf 3277145) (lf 1071965570347876364)) (node (lf 141300197630113) (lf 8855504637150434525356) (lf 9298167905236374257692) (lf 999877188910710798))) (node (node (node (lf 10671562903) (lf 10335420442) (lf 10671562903) (lf 10671562903)) (lf 7584096337) (lf 2089207) (lf 1466436)) (node (node (lf 29140078370853) (lf 1062946276330831908) (lf 29140078370853) (lf 29140078370853)) (lf 69825364451415) (lf 3277083) (lf 990879885126008844)) (node (node (lf 134152768102578) (lf 129757271130206) (lf 134152768102578) (lf 134152768102578)) (lf 66527500755045) (lf 3162479) (lf 1062977062656868364)) (node (lf 98531217785703672605851654) (lf 9372026984762366017742) (lf 8486457146985404858440) (lf 87965493886996))) (node (node (node (lf 119859250954395) (lf 792721498568949792) (lf 119859250954395) (lf 119859250954395)) (lf 1108007568553951382) (lf 68727732019293) (lf 1112519965414375528)) (node (node (lf 1342130966965354530) (lf 140746078945316) (lf 1342130966965354530) (lf 1342130966965354530)) (lf 70925010329693) (lf 3359031) (lf 140746078584844)) (node (node (lf 12953526425) (lf 1071978764487606340) (lf 12953526425) (lf 12953526425)) (lf 136904835899593) (lf 864776894858919964) (lf 6493974567954688507918)) (node (lf 7047094345) (lf 62129722695729) (lf 8855446079352376918102) (lf 11811553300)))) (node (node (node (node (lf 1638552) (lf 108857020432404) (lf 1638552) (lf 1638552)) (lf 7315529805) (lf 2023669) (lf 12013142028)) (node (node (lf 122606352326811) (lf 122056528871456) (lf 122606352326811) (lf 122606352326811)) (lf 1794139) (lf 9482770506747171700960) (lf 4563566604)) (node (node (lf 7449485359) (lf 990888681219424304) (lf 7449485359) (lf 7449485359)) (lf 140752589668512) (lf 3244363) (lf 5369266188)) (node (lf 12819226783) (lf 110016824881924623630434348) (lf 9150422815860589019164) (lf 122055320911886))) (node (node (node (lf 3288604685) (lf 720660607338283034) (lf 3288604685) (lf 3288604685)) (lf 5302181903) (lf 8121131061) (lf 127555362160660)) (node (node (lf 123705863954585) (lf 8191345248612301635616) (lf 123705863954585) (lf 123705863954585)) (lf 105181121531399715324264476) (lf 3260685) (lf 990876586591076364)) (node (node (lf 132503030849709) (lf 127556637229126) (lf 132503030849709) (lf 132503030849709)) (lf 1892455) (lf 3342685) (lf 127550328799244)) (node (lf 581699) (lf 1957999) (lf 1035937872303685672) (lf 1152999578523009038))) (node (node (node (lf 1253401) (lf 891797393312874522) (lf 1253401) (lf 1253401)) (lf 1744981) (lf 8658034793) (lf 974928)) (node (node (lf 10773348927599370608674) (lf 15838576676) (lf 10773348927599370608674) (lf 10773348927599370608674)) (lf 105785658228184424664121374) (lf 3227941) (lf 1071944679626637324)) (node (node (lf 1564857) (lf 130857722298476) (lf 1564857) (lf 1564857)) (lf 62129454243881) (lf 3309935) (lf 1153051255569743884)) (node (lf 126458200129735) (lf 62129856946281) (lf 8486466154184659615816) (lf 1044923081459761172))) (node (node (node (lf 15944730714125) (lf 990879885126041632) (lf 15944730714125) (lf 15944730714125)) (lf 8120885333) (lf 139104664527069) (lf 792711602964119564)) (node (node (lf 3288702989) (lf 1153043558988234788) (lf 3288702989) (lf 3288702989)) (lf 6510338081) (lf 3440961) (lf 96762392346636)) (node (node (lf 1531963) (lf 999907975236288582) (lf 1531963) (lf 1531963)) (lf 1117024664621465800) (lf 9371783742546483036184) (lf 792711602964299790)) (node (lf 745549) (lf 70926084153425) (lf 9372026971011221946454) (lf 990888681219162132)))) (node (node (node (node (lf 3154370575) (lf 127550328799252) (lf 3154370575) (lf 3154370575)) (lf 5167947789) (lf 2007219) (lf 135804584968204)) (node (node (lf 122606352326799) (lf 140748226822176) (lf 122606352326799) (lf 122606352326799)) (lf 6376087635) (lf 9482761497348356702400) (lf 122052099080204)) (node (node (lf 131403519221927) (lf 8707854091473201627184) (lf 131403519221927) (lf 131403519221927)) (lf 15772475619) (lf 3178833) (lf 129749620391948)) (node (lf 11806492703664705503264) (lf 130307900350637) (lf 8265042150715703230492) (lf 140747018862606))) (node (node (node (lf 1812111379) (lf 84667764342810) (lf 1812111379) (lf 1812111379)) (lf 14966972615) (lf 16712114389) (lf 1112516661644951578)) (node (node (lf 864779649745649816) (lf 8781695102167609573408) (lf 864779649745649816) (lf 864779649745649816)) (lf 9298167940976811344076) (lf 3211535) (lf 1071941381091704844)) (node (node (lf 131954281685164) (lf 14898937936) (lf 131954281685164) (lf 131954281685164)) (lf 131407277777063) (lf 3318163) (lf 999920069864292364)) (node (lf 97926681115943860034904130) (lf 69826438324327) (lf 1144046255204073512) (lf 84664811470868))) (node (node (node (lf 101165808427158) (lf 891797393983979546) (lf 101165808427158) (lf 101165808427158)) (lf 51132995510293) (lf 1121531563521933496) (lf 15973376110)) (node (node (lf 15503581351) (lf 5369266212) (lf 15503581351) (lf 15503581351)) (lf 9371954918371161194702) (lf 3424553) (lf 4563697676)) (node (node (lf 1466535) (lf 1044943972181000260) (lf 1466535) (lf 1466535)) (lf 66528037642313) (lf 3252619) (lf 792711602964168718)) (node (lf 4899528773) (lf 70926084202601) (lf 9150611991234194735176) (lf 294932))) (node (node (node (lf 51129505521685) (lf 1071944679626670112) (lf 51129505521685) (lf 51129505521685)) (lf 8120885273) (lf 70927023726687) (lf 78070694395916)) (node (node (lf 7315234829) (lf 11811717168) (lf 7315234829) (lf 7315234829)) (lf 8657838173) (lf 3195205) (lf 1062946276330831884)) (node (node (lf 104466155454618) (lf 999920069864292432) (lf 104466155454618) (lf 104466155454618)) (lf 893035) (lf 8265105198911463276568) (lf 999877188910350350)) (node (lf 876635) (lf 141303419363565) (lf 135799215603724) (lf 655380))))))
set_option maxRecDepth 524288 in
private def p18329 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x27c44a2808b09ea24fc11d855f804e1e4a172c22903f60f54041884f0ffe088c481855f0f2608f411b823b128a24cc49f82e5011602cc2b083cd81e604fa172c2a5061a13d41e682e48abf213c11189bb01fe150a1e3c5010ffe020c0398943044603fc00d84b1078e0fcc1ee8947128a26bc2af49bf867a07524d7c84f0446150c27a893f12fb0a8c1bf855d895206d449243c780e6250c11187ff01fe006c2588083109e157448180731286088c3ff850101fe006c25a84c5096214244ca84bd097213ac2ab83d50106213c01f8583127e0dfc1e3808b016604f4089856b81d6000c01043c7854a0c343ff8083109e00fc03989430ad625f4172826708fa15fc49983c7128a13d41e6c9bf128e0f341f589af03a90f1e1bf811b07ae0f1c4a08337138b07c40ea49bf87aa13d44a383eb027a250405d81f1002d26be0f8894092fb15ac170457f801e27940e6456b928609144a283d9128e06bc062892500ae159e12e80468acb090c013455f805e1e4a2aec7930a86009c1238249048624fc4a2893305460df42aac1b70951153e01789028a87022c04f85610a830a8c49f453f81fe250a0a3c14713a114e610f89ae890706d42a141ad848a06b222cc24509050a2e07a857e85070a2c14141c1836a07020e2c1b50389071e0da81c6837f06d40df41c3836a070a223c44708b1072e0db81ca839f06dc0e741cd836e0732297c147138913ee4e4822b12f913d612289be89e713ec27944e189f61382006c4f5001913b627a84ec89b713d426d44d389ea134a289c5670a25004e2b58012863714fc18d452d8aaa14ba251c55f0945146e2af852c8a1b157c28644a98aca12a2250c565094114662b2854e8a2f159429c44158aba105218dc5410635080628c82008a2b145c10045138a2a0802256c51b040112a62898200802712b4009400d89520032252c4a50019128e251800c8943128400649b3843a276a0bdc44d02f509962268264891711444d94485889e1212244c44f0915117e226845e8897113c244442788a2112a1a5c45106950d162288344868f11441a3434988a20d22028c45300a109b6229826c84df114c137427388a609ca093c249024d057e213815e8893111c22445018a021c1a2a9c05d018d0b5e1e282d70aa614f62aa853c8ac301dc2b049f180e61ffc2b0c03f0ac2006a280c94304461ffc4698107124a06d412e8329038e14042af854913350da622b836893df09041074435855210d24f6c20304120b024f5c0930af127a608e81668aaf14fc2ab49e788fe0f124f2c1df1249278e10e81c313c30ca446949df80e619641338269127e0a940a882e3909e01dc3ff4151812e030c17082e300da068c122815093bb068c091813c93b7070c4ecc52b0729156e07f801a89e309743ff415382a610542ad84f0824f049c0144435854e10d24e4c9c9046608d44c244d189d61342265c5670995275e1bc8377063a0d2a32ec2ad014a01aa259c5670965196e32d865d02cd272e155820e8a6b14d42aa850289c7272c27149d1938a0b120c0c147030126f64de8237046608ac11489d10f2624fc04f802684e3114c13841b1818603040b781b093ab044c07549d382ce116c24c49d1937a08ac44980370e0d273e33f80370ee9273615a85330a4113162af84c4899313244e5c56509f926d615289b4939325f44bd823912ed25f6117822d12f926f64de8932938f1c9401787a8835b0c3c0d6448389060b924e2c4650301270e4d88544897713d425d49bd84621e444de822d1386027c49a49c3807a224226ac55509a914ce2b3853293830a9417249bf854a120418582e4937b08c43c889bb8452009a0afc15f08620d1a2a1c5430385133e2aa84ce835b120417241a7834e06b40b345f58bea0e5a45bc2fd060e22da4dcc099013a059a4dbc223003617d41ca454b8a7e152a4dac30d0589147628e8200900313fc290445d889a1172230c44d08c1151e2b385468877113421d417b82e610ea0a1c14302f51f1633b80390f0d160e151808f00cd160601f806689ff159c27f456180ce265425844f9897613d428344f780f61f12231c44f08c61212243c6cb0d920774366415188d2121a0a2c14502a113be3e1807b100112ae25584f8895f12bc277815289bf13dc2b084de885b10b40b3414f828a053a2bfc0fb01fa1bfa2bec503098f1554263457b84a6098a2bcc2ab00d511ee0a381810842059a0a6c145029911e623d841908f105fe0a3817e866b11342bc432f865e106c19a4577835606940b345438a0a0d9c253c4a70a8514ae2a4841d8abe1402132c17108c1062e27f85670a55061e0c3818b0aed0986130841d04c909de13b857d0b0209d42c1457982e6117a13bc2830afe09dc2bd428384f60a0c2bc49b381be0c741a349b18aca138a4d7c1b5096213f40e08257003601cc16349ad843a0c8c1ca49ab896e26a62aa8534934f06d410e8329038513ae25384ea934b0e1410749a3836a070c06b89a18a0a136629f84d889cb159c27244bf897e13924cfc383022e03aa21dc43b08b915a6072832701a9156e2b4855a8a131594284499d87ba0e524cdc37f072926662718565096112f62b284bc932f016c0b349958aca132225fc567097d17d62a5853f0971135e2af84d687a709141e9444b81be0d2a028c05104dd1126224844b0be9) (ReplayFast.packedGroup 6 0x7f41118237047624cc49f8097109e01ec00d819f0a9d0a6e11c823d127e027c3c941ad824e24f44a1822301fe12ac4a18009012208a4093893d0abe0a6c4a2822903fa08dc11d8933127e06b40cf8902835b0f541f983ef128e250424081ad067a0ade10683ce833f12e42a580ff07aa088c0cf839906420adc4a0833d03e20dca15bc32312490a6e11e89bb0f250246093893d1286088c07f84ab05ca02420d3c489093102464a18127127a03fc1118091095506260d780be8123250c1bf8090828706bc0624091896e26a425880911286049c49e82230aba088c0d3894708e21ffc04082ff056d02464a18127127a03fc11184ab128625141be80ff0972152c11180910732278449240919286049c49e8009071e12d420e8223124a09640e3400b823603aa004c127127a250c11180910f2603fc00481fb03fa08a400580078126213c03d801b0126213c04584b9096213ac4ca8067000e2754014400b801208a4048855e8013250c048879301fe049c49e82230016022c049884f00f60024076c4b100350026093893d00f6250c111837f0011002e0488793024e24f44a182230016240c08284ab1286049c49e80910f2603b44fa894481db12c43c9822306fa009c1238243127e24cc14c85548017088c015894501fe12ac1be86530cae12e425d854b0aae13ac1cb839508de11cc0128113078a0f0c18c80eb01da002c0c4851d0536105414e84f302850246093893d128602440fe823d0476251449f854f01fe088c0cf83970a9a12ec255419f88e2067c18789468123250c07f822301220b94093855a85cb049c4a184b1127a088c2b5807b109e0dfc172456b84460dfc2b5456d835e101409e40919286049c048822301fe156e49e84ab8ffe10e6040801a812302442a743dd855a06b20c2c25f038d02460488127127a250c11180ff06fe06120dcc1af128d067e2368471128e06bc20284810935061609684b90a9612ec05686530cae0e541cb843908e211bc4a381af080a069c28e81bb037215c42b98415030a12ac0cf41a7852e0a640d6893e8123049c49e8943128a02440d383dd0ab515ae045800905ca213a1eec08b06fa088c25882e5109e01ec00442e5812e24fc14c855c8013265414e800900cd02462a78943128a049c49e82e507ba02440d3855b8446156a048c12d06fa088c05686530cae12e4258854b01fe0e541cb843908e211bc4a381af061e24fc14c84a9037606e420a84ab034e15b42b78091033d140612d82b48013002425442b784b60ada1eec943044601cc1ee855a89830ce40e743dd80e60ba44a1894506fa049c49e8223097212dc2a589a90a7e0e5c2388947061e24fc14c82b504b61ffa172c127127a250c1728943044601cc2ad8073128a250c1be8127127a088c25c84b1096a152c27584c50a7e0e5c2388947035e031402b87ff010e096c0238007001212a414b807102ee03ba172c0c3035e1ffc4a38479010211c417f85ae834f02043ff41279286049c11481a705ca240c1f783dd128225144de833d13890b961728127045213043c9809f127e08e42a9894489830b94045812703f6250c111823b127e03fc26042e5834e049c172894313761e4c11d893f061a27920d3c943044614fc0d3850113b61e4a2a9c1250051140629f89430446049c0fd81a7011608ec49f84c1812e213c0e8c5610ffd069e09382290abe153c093823b127e08dc499823d128a14fc0fe82e51286088c17182a5061a088c25c84b50a9610741ca8397064211b41618257124a26b40e0894103b6100c19e8372824f250c28083d503a2049c18880b9128e0f641f989451206069c3c981250279069e4a18501024e0c444a383f312060fac4a0830d127e074405c80b701160f540d384c10a1a005c0f8893304d215fa0d3c13d002e044c0f88021001e24ca093c1d10a020b944a186550cb215ac48183f307ba251c4a2802f0f26026409389b9034e154a2b5c1d11286088c2b587930126213c07f89d08ad715ac0e8850107aa0b944a1822313f603fc4f189f709fa02d40d78509128e0fac4a0801703e224cc00d89df0afd27ee28083d5128625141ec894713f306bc4bec10f027d15ae0e8850105ca250c11184b1096a10742b5894513f21e4c04f8093127e25f442749f98a9e278e1ea822301fe27dc05a81af128e0fac4a0801703b607c44998925036e278a4fbc6550cb2031c027805d0ffe27e44f9c08b0142025449f884f13e30a8c2b0456b897213ac25883d504460f641be83dd128e240c0d7856b0f2627ac04f884f127e0a8c09e813f0952044c079800b01d515ae25884bd097213ac045813d027e044c079856a83a30b944a1822303a203fc171c57905c6006a4f2c9e5128a27dc2a789e5128a195432c80c10186017402d81a3035e059c4a3811f07d60f1c4a049e587b20f744a389e51205074628082e5128612c428b89f10622251c1f583d907e625044a2890313e60c3449f82e903a227224fcc167023e04f20e8c08f05460b5413382691266090419e81f103a127de3c989f58492009a4f9c79300570494124802a93e30b944e484b5098a030402b87ff00ee00fc023825d124927960d780c293b7024c42789d18a861ffa4e4c579109d26be1bf80ec878f0cfc07042e59286088c041884f0a020f1c0fd822905ca0fcc08283dd128e)) (q (ReplayFast.packedGroup 6 0x1ffc4928707043e007c4698049028e05444274147855615e403780b7012a051a0a8c07701f6006a024c1b9126600640248007033e102402587ff124a097402e8707043e007c32a8659096212d44ca84c5083a05440e3884f064215e41b98095068207ea00cc04b00ba053446987ff0092249412e8707043e070427c80188373001c112804b0e0e067c0248925043e007c11b800f09e2077c27e8509039a073c1348337127e26d423a817b06ee0e8c1ba4151807e001c492825d044a1c1c00f80770b06011c49f8289051a26d418685ad018311d421d404b802e01260cf8707003e001c0ed81f1124a24cc10f80490f26271449f823304d2012c02b84f10ffe13f4281825d0a12131c2968291039a0ba417582f5000224f44a38047044a11d403b89430589012e02589030e0e01243c988d30202249410f81db003e1ffc12e80c105fe070449e84f905c5012e0cf81f1126601243c989c5127e09a41198707124a087c0ed801f0aa61ffc4a2825d0182070449e84fd132a145c2a082e90622251c23f82d305b20a8c25140498e0e067c492821f03e224cc0ed801f046e003c0178903009213c43ff84fd0a06141c12e8509098e12ec0e688d302a224f41308081009610e2024c7ff033e234c0f88933001e08dc3838925043e06d40ed801f04ba070427e85030a0e142426389a9097607340a8893d010210e40dc8049056a00fc14b839900d6213a0a8c19f03e224cc134893f04ce1c1c492821f03b609740e085070976140c26384fd036a007c0038659044a26d418682a508ea277c0a8801b0ae201222c9c2690b4d150e13483390bad0bfe0498543109d067e17f89410e0e007c49281ed033e24943ff825d127a0984040859a833f24944a088d3033e01740a68707043e07b43ff825d0382141c25d82ff0033001c11287ff0e0e007c00c801b05c601dc05b89f3109e0aac0a3806e803300642c980cf0b0d067e17f80168183007c0cf82210102097c0e084fd0a0626544d482b505d20304045809307e6213a4e2c09f048e009a2b3c9b9004d111615185ae85ff1c1c492821f05fe240c0ed894111a6040419381c30a0a1364064856886cb0c4416242ff9282111417f8553128a007c46987070ffe076c4a08925043e0c9c0e1850509fa140c2538995098e14b41b289eb0a82213c02b803f00ee159a1b2c92503b6250418881f3128e0974121845707be27141b28267066e07622a0c01f13d60304427808b013e15042d745538492154a2d3c2350672072a20ac4f903850bfe0ed89c9082a24f20dcc01f05d20bfc0dc80c6888b249449e825903b61c1c10f88d3064e070c28384bb003e1ffc13080810872169c2c480cf0b2a11140a2404b80ae012c0678588882b2494383821f1282234c19381c30a0e12ec3ff8925043e105421c49c98f261c1c492821f03e6076c00387ff04ba0704282850709d612ec4ea88d3139627244a24583807e01dc2c149cb844a249410f8385082a006c03b89cb109d2756383821f03b609740e0850509d609044a289c911a5274613481cc939303ec005c3830192002a4e2c2e906220a3c22b8946937b0c840e149bb8a2614ea4cbc3830a25250e155884e895b0d1c217826e8947022c4e4429b8486001c32a86590812154c2b28029128a027c0498113023a0a6c1c1893f109e26e415181a9095a04fc27580f30945195e4dc81a90279194e11283ab08ef11dc21a820e8327064c29745af80ee16022b9c21b0b5d1556121802889e31ffc0ef81d184ba0702093c1e10afd02ee0458126803f1c1c2aa801f0f2602ec2b2808b013e024c49f884f0546249410f81d08177007c3c987070aaa01cc4998925043e006c25c84bb09d602ec4a2824913b6009a05dc1b70aaa0e0c11a851d0176044c25140bb805200941238093127e0a8c427401f8e0e007c49980bb0a9d0cf623a83aa8177155403980070caa19642b98401124a087c00d84b5083a277405d811f03f6005c0ed84f1038102ee003892511a610041208385027a0f4405d833d002e25040ed857f864e070a2b9c55500e625141c1811b124a087c00d84b909d6128e07580c911a5007e383855500e6001c32a8659005e240c492821f003612d420e84a3128a1004469801f127a27742bf813d023e07ec2b945af84be07022bfc0bb0ae7005c0ed81c104be1ffa251c57f11a5007e064800f036e155403980830ffe213c01f84a1094612c4266801b03ee07e4033801f0ae515fe00781b70706046c2b9c55500e6032407584e71362128c258801b044224f404187ff0ae300fc427456f8406082c1d7456b84a609ba2afc38508020eba2aec4cf0401156e20481f28aab105438344f385320ad20fdc05d132d033614c81fa8093012406684a089570c9c0f084aa897f142427e44ab83860ce427e8509039d11ce16a846f8a7a143a20ac0fb11a50036006850685bf120416f43f3807e01e403340d7865200fc10e81b506fe0324100851d0a2a133c26d841d00ce035c02281c687330a7414c884f012e24fa1c7c09500de0604297842b0832098c1634319804212fc07542e5819203aa0fdc2eb056906b62548544833f0a7414c884f0cba24fa093c1130049001e003870681230a64004c0eb09da1472003c9430446049c49e8009012207ec0fe8229035a03fc0cf80070f25067e14d894501fe) (ReplayFast.packedGroup 6 0x24ea4f1c22f07c209424f0c38305c5277e07d88e893b703ec3f249d5845a274615184a885b30a641c182d888d7091c23545bb845e16ea4c7c2fb0612263a4e5c02701460a224e4c321075526fe12380a5004d26ce04189ea934300ec003452989da14a21d9c20304160eca4cfc41908520cc24cec56512de07624ccc125027525be229805302cd0616228818492b3146428f49538472279a21bc4eb086d251e12181f28fff09741d64659809e017a2bec2170ffd0c6e112857c819f01d40674197843a065a13fc2370cb109f613e827e828f08740a341bb83760c6a261c18f0985073e11b81ce868709041a14609843e1822223c21d088d10e6110843887bb025c1ee4941843a27640e1493b84160ec2077c38301dd24c615580830589242e05b87068c4b09640ef862491b702540d180c2828f040c0a3489f842608bc1f0812710ab200412842eb80fe0baa405c1fb002d1e7e058859c8e270bdc134823305a913362d7825d099a1074312419784ba111a094c197025103ae4a389410e2608644b7889f007600c4485879f0aa627144ac8953045e24c40da899912760bcc1348855004a044c1c188db101603ec064825d01d6138c31248558aa62564045809310aa0a8c16a84a30a7526664e289530e261594045809310aa202c15188db01f615824cbc339090525be01c8712928b07744d349438ad2135c273419580ea0652252c4a5038525060f48930927f094c136493d85320b62140c1b50501130e05a84c2926b08cc4e8449380621e0a21dc49302e210ea499c077106924963ab80fd0ddd240e0cc844a91a7103409f4893831e06ca448c031000d213e06489a28a2b107428a482982ca04a23d9c0c9133d1e2e121856503a6022c13382d4859308541644767860e0942325c11f03f518be1e1855989da156218ec31d06890b5e01380290116044c16b462d845e08b44b74589840a1622312c21f038116ee2dd88228c37014c137409f813e15922ddc6a504621d9c11685bb138a00e43ed45bb903a08bc41445b78486074a261c16f0365073611b81cc84e309c4261826e86a709bc13b427f84fe16ec1a985b68c13087410987388bff09bc0ec439b81921b721c9c39303f20e6a2f1c5e30bfe00d430d45e3805e00ec31745bd8b7a178a2fec329064a1c722f8c0350ce917ae1ff86548bd313e400d45e78e1e00c43cd45e38c96189401886088b7b16f4017803b0c5916f630b80350bf910de25c801a86bf0cac21a4343868607621abc671006a1a6a1aac2870dfe1a1c01a8738850f0a1c48e80310f150a1e01d802f0f650a1637483290e9d060e01a86fc82db05b439b82130e3905b610f821912c904be0c1812f01b205b2010c00f046e0082141c22d05e609420b5c43702d509fe1b083570bc509f61aa835f06c616f213cc451089e0f3a13bc27704fe0a0c13e82790bd50a0e2f482850be109fe143828304fe179a3ffc37d045e12a2164c299045a144a0e7c00f039d0b0e161820505911e4e25d85588beb088c2fa801a8e0f020c2bc465984d2073600781cc85c30ab404b82e08bbb08e41c189e687e70a741f940cd84b6033229bc4d30a6d16d60e0853505690ed61cc8520871f0e3c03543ad842607020d0c37f01dd05b60b681a0840f0eb410383b489bf0f2c06f8346884b0ab403641a181d2137c0d0404b83e2012a1aec417084a098a1a8c3510b7616dc1a785b486a30d441ae83590bb90d462f183510bbd19561c283b08baf0a94122820e8b5b0bb4128436786720d9a1e9c48107a50d9e1b384a70a21066e0cd84888b2b0f9412844f385da13ca2c4c20d075d160e18582df848a0b7a100c20113520aca0c2c44d06e1011e0e6818504fa011a2bec47506220b1410683aa8a9b06bc09f44db89b615322b8c0fb0fbd00ae118802a8a9f032406a45418a1a148a015c22b045a08bc448893912021e4449a809f005513c601c8006898b0c2c16244c3847e0752260c551078506b6081837d035a051a252c9a101a9128e11a899688d70a24053c0a7004d11a61bf80f9035a0e52223c329038d0e661bf851285d7086c12f85730a6a06e20b5c16b088d0a0619189b2819f00fc067829b098607dc4ca806684eb08740e04195807e06520c2c28104ea07320a3c3290731001e383800711261ffc03e81470f260bac121818485d71c1c003889305d601f43ff43a384ae10740e042ff80a609ca175c707000e224c17f8185924a087c0c282ea87330df44ce418591a6032438388d3028e1e4c01480fb003626640c242ff828e1e4c123893f0ffe24cc38380071126249410f82f183be0a4602c825d05ee09a40c5c1c103160a42175c03712050b8e15182d9847212a2144c027051200a214dc25d019e15f40e0428d882a006a144c19713d106e617884f2833f083c037846b0301065604682a300cd06160898125128a05461c180ea829b08d426041478e0e001c016889281a706542348180819f097402c8046809709044df401f89d6129200cc38513dd001e02580070f261ffc3838925043e007c46980191206040417f856505c624cc25a841d09e1006600387930e0e067c492821f036a0a6c00c81df1265001e003804b924a012c00f87070ffe24f4040826104ba01742c487ff0102087c469814d0b2a033c069801b009313e40c240078e0e153c00382250096))) (q (q (ReplayFast.packedGroup 6 0xfaa236c02b138a13ec10f88cf07b20ca43f4846d07d6001a236c47f119e0ca41ec837d0056087c0da85210a4e147c259854709fe144c2ab82e300360acc13a8297078a01cc2368257022600a4012820301260b1c42047e991ce1fa44ecc9fd133720040e8498b8ff623b21f5c2f904a10e46194832311f5012610f804908710dd6194832311f106f611c81bc8057001c0f4802a8667077c4bd42ef87ae0f644c54201865223520f6c33306e906f6238837d043e06d41778299127a08042a281bd072100ae0f6821f01fe00ac19181c30a0a152c191821f07d603aa015c02b11221e621c8c37d07b20e424c4c1c30a0a152c467898907d70fac4cd49bb86520c8c46a476d8eda01dc3b149af872a07f4128402b912200aa1c9c3290726269a4c0c329149900ae0f6821f13021074291802b0096001c07589fd0f3900ae0f6821f015a00aa4c0c9a703a21d72015c12d0ec2001c07581d1060a0fc4015885492f30fc4312491f860a0fc412842b387b20aca474c76113d61e52467c3d9144d2126087813a893b107429189fc83db2124467849d020e07b40f488e8893b233c424849d123e07ac003491f92f210141ea821f123e00c44748989103e0df44ec819692f307b401888e9103e065c28284eb035e1f02490c1e91239247e0f48a54923b07b40ef8978893b212446781ed03d21ec2227c44d089e1272467c89101fe247420283d51092233c3d887b50646289a48ec891000e06bc09f80f3119f212452c87988ff326043fc882313d2111a445c98113d6208a425c1af081a1fea312c22b03d2087c17e88550c4921260d7840d071625f21cbc37d07b60e5a40ec37d07b60e523d4c1e903be1ea23fdc9a70a0a13ac3e047f984b226023e0ca3102790a2e02b8455052906ee15f82c504ae01cc4fb40cb819606ea06bc9bb0f82233c14587c11376035c10f891d0ff207a43ff8507097600e444589eb0036247c03b89b310911f7640089e28dff0a8c37f47c19376035c00380ff103a07a410f89c50ff6092401380290126044c52887c10ffe141428384eb0976006c03b8a2b10711f060da87dd0f82269c1bf8a4e8ff720744e281e9043e1fec3ff89eb0a0a141c20e84eb0976148c00d807300ee287c490884b01260aac500802502ee044c4d747fb8fba28d43fd4a1f87b6287a437c03910dd20760f4803910de0ca44d3850509d6296c40e888c94b70f6c5134a5986fe0a0220ac01b06421052076c07705c603b24ddca59000d26b61be83d71359207612489ba8f8f207417187c6941f020c50749d1810211c42fa42338466274252ac329064623a21c0ca2b0fc90a861c082a10951219e1178a54905720ac03b8866894b0c9c252428187da0a0252cc03b01ad217e0ef885e8253090c0ea80df8aaa037c0944a57849214de049802681af035c0034459861a0a9422c42b5856a14dc1f94a5586fa0f0a51ac3db1469294e17685358ae614d415a4a51945a2332527c9d509f929361bf894094970dfc4ea42b5853a097c03c82b4946720041d64a2f822628b2512ca2905050ed61da85ac93cb0a8c234470f822e1bfe1c180c90011145619380f513c9035e0f480d6813b090c0ea85650682027440540d78e1e1bfc51789c50df608b428a86f9037e0a641ed87010492009c04580930db61ab4349828b01ad14563878a2f138a1bec11686ff0426271437d81b513661ab436d837f054614544d341bf84b20bf410981b5050614840df82c88b5b08b42d64a238a460a0a387c70f07ea28bc4e28213144a0924014811314461074291828314221b9a512c3f5042628cc5128282949310ac2444a478c3e18744dc4a338dce28cc3a541918322112a522c3db06fa0ca407e8940948713ac5188554947b09a451e4a4184ce28f2299c45b06e1131615284c4871b141427582e485670df41cb41bf83fe13fc29981bf071a0aca51fc9a70a0a13ac12389bb946200a22aec2a31376157251ec059031501d601f8075053528be5178006811b02340674a1394260942519c37d146528ee28f82829053058c4144a3985e628e21c9c5050a960e4a51cc269031528de240830b093928d61948a2694670ca40818940831709740c54a31822628aa517c6f1007a1b1a516c9a70a0a13ac515c37f01fa0b92514c801134d289e1be8940944b148427f8a238ffe269c3484a21850620043ff4a1f8506241a45bc2fb116d287611682fb04a1286e1218452943303e44cd458180ea160250bc117078928560ef87249423040c1bf8a10835b06d40d64a138afa147a508ca111419051e08b80f9028d28464e182e48abb023415182d483730a8c2ae819480ff01fc12f81b8941f0aac036414782a2270c0a34a0d8652040c1ca41298aca04a42aa4a0b807a1b0a504c1ed0e6d281e39b81e10e49281612e88228c8703ec3214205840a08341d84a038aca0264144445388a2114c0ec4a01812601b24ffc85300f6253244ac89501021f324fec22f07ca27ee182825093ef006c27cc4f90381264607d88d88993048404e8024813f15cc26483f280a31554090811d013e090c0f881d503a6005c2288051086607ea479c8f3064e26424fac1af01d527ce0d4813e8c6b096412e8634933310044cc488190fe0f9444049eb8ae627a627c843893cf0c9c4f2c0c9094922e643b88b902a303240a8493b8406) (ReplayFast.packedGroup 6 0x6ea05ec21f00fa006c25a841d007223ac2bf898680d309f420a821f0aa6005c22a89c50992014402e805b09f604bc08e8421091207b4204818106ea275c0fd8433083e10c4131845d084e06bc1b9813f06420e9c0e1849b083a0ba418880b7017a148c216863500d2166c12885d10b9e0ef44ff41ed80b609cc0f681fb0866107c31d86630cd6098c12e82690b9504be22a89c500a2005c02d8273099202b41a6827d082a154c0128661012602d405b80b1089604e409e80f3081204bc410882d1032209c417826905e617ca097c21f036a18ac29f80770b0e167c2cc8305025e163a29fc86913b221aa276c59d0b4609ec2cf4455802e09f420a85530c86044c08e84ed08120dd41bc824313ae144c07984f108a9144e09f843b127511562048375023a090c4eb8455048e044c02b853f0fa61f6c3e887cb0faa054413482f309ce146c149437988120dd400b8553004e013c1bc805f03a6144a29fc9eb08120dd408e8113043e080c104820b0486008c4eb81730a7e006c039807700d620d229fc4b9096a13ac20e88b9038603044e444ed89da1d6c01c853e8eb71d6c01c88208eb7087c332c07d0fd513b610f887d0fb22304276865d82a2138c0e84643802e00942f2804f0812017c0b783a88c67208401c87d88c5726344c1886308a30e0c076443f820e0df41eb89b682f705cc18b817a885b190c31541ed889a114420b842303d90c0e181898e8843108421640db81fe036a1d4c10f027105ee0bd845d087e0afa1bcc04f0812017c0b78173027e0de41cf83a9041e095416e826e8c57199402486328bcb009409e85e1809e16e60b7805e84fb07a4003426b84fa17942f083590b71052612e82591049036e07d88d6802722440098798812b03ec4f540139122004c2d788e88027157c10f80950642070c28384bb00261d6c32e85af0035004e2af821f012a0c840e185070976141426c84fd065a0cac11281b5025a1d842d7801b00e601dc3bc86290c561dac21a87bf0082010c0a4854f0192128406d80e909ba1fb4174830d03161e5c135826900251fb610f81bb11b614bc0374095812a1d6c10f85af0cba1fae00d84b5083a07423adc76300721d6a04ac4090ec216bc112821f03a2141c25d801b00e601dc3b582ab01291fa607d88708cbb01f43b8412b82b204aa2afc8910cb90ebe2048207075e157c09f813b070e10ec21383708257055c09547c181d60c2417c88968f7f213c3bc409580d601bc04a879b830214bc1c483aa8be711fc2f9465f88ea0c4424d465d882a1e6a2f4c11305c916be07d87788a8f07c40e944ed81f621f2266c4090add105620a80070006154c07f8039043e1f3444e83db0ffe141c20e84bb0a46006c141807300ee225c32e8834882b001c0018333807200c43b8411f823e0cca1c8c21f0ffe141c20e84bb0a46006c141807300ee21e432e8832871b01cc20a4381860a21521bac451089a0dda199c12302cd0c7e44a85e885df0c7c10742b393d621da158c07300dd080620e89bc8057044c0a840038056000c1008555124200ac10080250126000c0ed8553043e06d400b80ff06660ac405a82af027a0acc1ea837d127a15142588395003610e4194807b0f7d08060158201000609d60ed83d91241080601581250226000c10f81b5138a014417a84fb01fe0ccc157829905660df449e851d096213b421c81e90701000e015838d0aa603fc00181af04ea151c1ba837f0ff60a0447c400381fe00ac10080250126022c1c68553138a000c10f839105de070c4c9886d09fa0a8c4ca85af106108060158113071a154c00184cd035e09d4100837581fe0e3401585530a8e262a100c02b01fe154c1c68113043e151c1ba81c30a0a13ac52c820084eb00ac2a9838d07aa03fc2a38274899b087c1c881c30a0a13ac32f80ff0a9213321c6c003071a03ac330c1af081a04f21c6c02b00061f0407f81130aa627141c589f90cc20dfc3f4838d134d1fa647e83db11dd1f0601589c500060f5420680ff0cc3087c1bf8941065223bc47b8a210fd9197e51588fc8beb198432f89b8899b133447d454986fa0c8c1eb89408a8f0df4001821f05de06bc4dd81c3128214141ea83d709d61f0446a42ef86fa0e4452d82ef1281144e0b989d6899b269c247c4e302a111b619c886687270a8c2664201945623e2001c003005608041c981db123a0f6626485530486286c2aa801703aa04740af81fa872703fc10080030056154c10f8a55131108060f4820101fe00ac2a983f1000609d61ba8a4c8403000c1be80ff119e0a0410041bd85460022001c27500060abc01582b1037a0ace015855303d203fc3fc88ec856301444e282f484eb000c01589c50aa6014427d80ff13d609d44118979103509d6238821f036a0df41ec82b30bea15142a484a9083a0ac413a40038056154c00180ff066700ac4e2805105ea0e4c0f4833287270df40ef81e9043e06d440b897501da26cc42f42f583d2077c4bb428f827a02d401240038056154c07f802b043e271402884fb08da144c19489a70a0a13f4283841d0a96142425d85230036151c14783f112f6208c134893505ea062c001804313450a3e4d3841d0a46140c29684fd0a2e0ca410f839312820fac0ff897b140a09a417a828f091e0b4a2a3c98507e20c144d7451391da23d43f583f11336)) (q (ReplayFast.packedGroup 6 0x9f410f855303a2141428384eb0976006c0398077017206a405f809310a6054441d40b9843e09f40e885070976006c03b807313d6154c05c80eb13b217d44a6857910a502e626481af0312031c04c83110cb501a62a98045138a00040f884fb0812132413e80250cc204f404c81a9017209cc034814f02ce038419b836d033e087c13b82570382107429189f513fa20220cfc21f03a203ac27e89d90a1224e44a882690395053e219841f04c6117413b4069889a0d7413b404589e201a413e804480d313c43f4814f048e009c0528069023a044c000827d043e154c0cf8201010a09ec11282a50382095c16082db03e607641778346833f01a4089827d0aa6080400081f1029e091c01380a500d209f42a9819e825f0a94112821f061604ba0cfc2a5044a044c10f808504f6070c0e0832104ae0ebc16381618742083a0aec4e30afd053e2a9827d000201a40a78947004e022c0898201043e05740f984c302c2067c2058317040a0a5c15587cd0ac220d2102c225043e083c1ce81ba833f154c10f827d0226130c0138201044a048408e813f033e0aac2c480a90916014c0ec419f9436009c13e821f0aa6083c1c3834703b2014c13780a90866067c2bb8073003612d420e857f0f9622041c84161800207cc01382250aa6087c13e806902260574090811d026e081410682ab0152056c0b08053133a122c1d582b901820aec0278276840b089410f820f05660e1c1d082e9068e0764029856b058e01cc00d84b509661074290857f13c621fa0aec45511610556104802300e1053e204800103e201a4090811d022609f410f85530402053c112802705520ebc09f832106560cb40e184fd0a0e12ec00d8073044a0814449815b02ba05540548435033d081611281ab08ea08141d8837b05610aa60a780270aa609f403481130402102409081350552013c054805f055605740aa8173057a0c5c15942bd844a087c23a8499091210ac20c84290712098c329838d058d0aa6034814f004e154c13e81130402000420481f102420aa418b82b3041a0aac15380a9010a09b40ad82bd0576030413b42bd844a0eac161832d04c50ace112821f041e0e840dd42a9826a009c2a9827d02260804112840903e211d4159820d05520eac0cd836f09310ace2a9827d0226080423a8027044a1024090811d043e083c29c837b070e0e7c213818506e2116c158801b096a10740e08257058e02144e581d10c610ac64d8807300de24cc17287ca829f154c13e80690226048400080230562044c0a78201843e2254100801b097212d4275841d117215cc2c742b18412102410f84cd12760c8429781c300e209ea0a7c20904061024089821f026a053c18b81bb032601c404289ed04ae070413dc5050a0e13ac25d801b1266163c3e5414f84160824101814f08ea0eac163832d06de098c524849880d309ec03480f30aaa00042ad813a84f709f420a84f1113501a62aa800100d207ca100c2b30f9501a613e806909e200040128029040608241058247081204f409d85e5029a155413e85530402056c0d58171062e09ec1b8834b085e106c131835284f70824101821f06420e9c0e181bb063d08060c7824704160824101821f0366053c03780a900a608041d583210386141c25d801b12661f32100c43b08ea1254130827680df028c23d806e829f082c101821f00e6022400d8475096a08041d5414d831e05940ac80e1015206cc1b583ab0a5e11d4044806e80d31054319821f0cca011620a889a800309f40348001016a011205ec2bd010d02d607983d90992154c00b80b1023a0d240a780bd03f603ec32240b1804a02d409c404580d200041ec84c904fa087c0da8553002e011408e8349029e132402d805d023a10844e285530162009c10480b7029a161a05bc18100e102c64e285530126008c0a684ed0511011600089c500d20f6400b805b04e60174264827d0aa600a401282030412024c05a80b7016204f41ea8423008a03840a7c41703f6107c21883350661011618e8345085e106c19a814f04c60b04158827b13d6011422888f284f709ec19387e30c4a1f9a13dc5d50bb209ec2ef4451843e06d44f58045064e23c42288840808b17242d080450b990ac610f81b50562222c4f5838310c203b44bf442380b609cc10f81b5029a108c2c3c1fb09db19a431f866f08a218e2211c415043e03841a2841b066a13b4415840b000e20144aa829b93b203aa0a6c63d0c6e19b42288666817b03ec32340018b0e02f408e806904fa154c00b85990072108c10f89db00ea01f40e8829b09fa000428480fb11da20fc0a688e5048615940e981d5009e029425644238072277a20bc4170846113419845998fd2161e00380bd00d200e4089827d043e154c261858710fe1f2c1f083908b0f044c10f857f0a0a13ac2c3458f82a21f6a2c3c1511139130e45f887b0cba1f5a22ac8b510ea123c2bf433186620d4205ec0bd000e00e43f4442d804a005c09d81390816130a05ec007007202f4012855500d209f42a98017009e179402f815902de05cc1a48139074a0d4444c437389fa14242d340bd8052091c2aa806904fa10542a98373017a18ca1b9c8bd116621f446088bb11560bcc44f42b1843e06d440f87e5104615fc06483830a0a13f428387c709d612ec077801b03db05dc158412f88ea) (ReplayFast.packedGroup 6 0x39c114802500be022c0b9814080db154c0008243048e039c1058209040608a420480dd00de0094089814d02c60224036852f07560c8406c414d836a03241c18009053a0a8c39f406f881203742a980010486091c073820b0412080c11482610116008c2f2813d002e02240a6817302c6028c037827302e209da0b9c1730d3e033c3684173870606d415182e30a3a13f426980cb032a1a52026c04d02c3084c00340e3864e097413483730389013602680010aa6038c36186ed0d221b8c09c8027014a1b9c17d81530dd205564cd89e282a700a408e80010d860de40f88a3d0dc104e600086910d86090c12386e101df055c37340e3809a0aac112800101de00a40138113014a028c071813882970f943a941398232141427582e506f6083a08cc1c10afe097435040e38aa60004014811d06f207c40ac80e70226054406c84e70642107407140e782721b5a071c0010382095c07181d10c01038e1128029023a0de40f883af081206142a9816105120eac15f8387062e109c29940cb83a21a3a008c0c9036a185434d873b0c321c9439a8737070612ac2bf832713ce0ce407180110a0a13f44d180e7019613ac15084a90296054414f811902a503be000824301de091c026815900be048411281550a5e06044cf879b026e0eca02fc0250146017a0acc1870d99017e0f980010aa610b400b805f02e617940ac840b074a0d241a886a10ea227643a940ef809a102406e82250002154c077811301b20c843cd8154818f1b5c063868e81df0094051808b081204f4105824704860aac11280010aa6179400b814d02fe03bc0c3c69b0e4a0a4439a40ef82fe03bc09cc6a50e96055c39740ef84e603bc34c869f0c06180417d857704d20c5c35383e50bdd03be06482ab030e0744282850309d6135407781ed0271061e30f861d0aee27643a64139833a0bec09c417f8dae1a3c36686070c0a15dc063c9d90db10136000804d004e022c06380e98d861aac0678690818f009c04580290226000406381f703f2084c35a86cd0d36160426882e4818f154c00080290226009c06380e902ba022c09a857f0a0a13ac0bcc15102ce1b5a074c2a500520474000855306f207c42048113044a021406c8321075e03a40b083aa81d308941bd83a105ca0b1c1d184e6818f022c09081130002154c054804f018e03a20bac22f045a1d2a0b5c14907ee1d62074c5530002044c074415d8d76057406040c7836a005c0f8808d09f6058c06480c702ce0e0c0a8800909ce0a8c20e816983a21a7a0b3c0cf0d49031e36b80c70da1058e35986a90d1a1ae40abc307147905261288149143a0c243a641498db20fac36841418d661aec35486bf0d721ad4070c2fb113d0136026824303e603840b1815700be005a09ac6a100ea1b4a070c001048e02341098553048601340f980e1022602e4074c0d9064e1c3206cc0d90385038601280a9009e005a026c40901ba091c000808d009a084c05c40dd824200940c7813c81731b0c35580750d2101360008247011a084c1218553009a047401180b8811b1ad4366869b011a1cd2060c1510d7d02e608980850172030418b89ed04ae070406cc50509d60382060c40904160824112847512760eac1638135065a0d74131842b086612244e940b988120824112815b017227b4162844108ea030413181b3085e04fc21383a706e102e6204820b04120894174831708ea24ec1d582c7026a0c8419682570af6070c1318503085614b4244805505161262026c20b081205fc042834d048e090c10482250002154c09680250bca04f404580a9002e0674026815b00a606cc246847507560b1c162832106de0dac12b82e9092211240e2850509fa140c26c84eb0a2e135405c81f704261b3439287130e6902e604280b9029203242a789a301d2037406c859081d305040b480e909ba1384257856302f205ac2cb41498d521a3409cc059015d02e6064854f134602e4070c1510e2102e60a0816901b203a426e84af030e046402186a480d301dc4284045835e234a000c27d082a01a4000804501b6087c00d814909f101164038081129500060348045138a000413e84150aa6001c05c81f31436090c2b2855501b6043c4d980990226057c50181a9027e0f540708806817301a406d80451366154c4e2800103e213ec034827d082a255c20a821f036a043c05c8139027e044c206816711ae0e0c06480090546253a05cc415043e02e440341678a7e1f2205fc3f707d502f610180bd0add01a600380bf0ae20114000806903e6286c1218553138a159404c815f140606a405f80f3027e102c13e8991043e0a6a05fc007008a000403481f3002a02fa0afc43302be17fa070c21f03a21414283841d09d612ec291801b050601dc421815110c902fe2b285550226024c4e2821f036a154c05f85bb01c102fe05f855480d3011413e821f0aa6102403480f30ae22644003813f017327644fa4069800e000400a8553008a271400081f109f6087c0da8069022602e40708145823a10240f884c9138a024c01382030412082c0aa80b70a5e10ac20c83b1075609b40a2813506de01540ba8420829f116c0ba81450832110c0d340e18fbe1f0c40186ff1011031e1c181bc818b06bc18880c6817301a408e81130172011205fc113023a02e205ec3ab026a02fc05e80c48173)))) (q (q (q (ReplayFast.packedGroup 6 0x84c51c40118486005402681f3002e00040bc8229138a06d42a98023023a009414780b10126102c07981610232004427e8383017a031c4ea869e8047090c00a804d138a07cc00b805b04e601740008179041213242a98349084201ac0118093016d008e0008243009a05e408c850509d6155c27e801503e6005c02d805d045227140da80c900460094089806d070602a407884a908c2024403182a30b661d1c22b874c819f057405480bc80470004121804d02f2046427e801503e6005c02e8229138a06d42a98023148e0a3c058840b01e600441c189d5017901361218015099227140008553081201340b2811d04e60094330828f0126112c00b81db02c21c441c18007017a031c34c869f0d4e09a41f2847f0bed031e0da87ff13b213f4171874c817b1b044ec868c809b102400a84c9000201340ed801706ea07ec0f48616809b00042a9860f0e22005410480bd02c2013205ec4c90126029c02e805b084202da053c093004a02960a28016809b00043068409002a13240fd804d0046195a026c409002a082c4e28001036a009405e8321038613f41c1870b05c61aba00ac001009a0054027c1e90dc5005600a8027009e0294026808b000203a2027c04d0002029c060804e814f013400080898aa61bb2027c04f009a000434886e30dd21b0c1838154809f013400a80010d221b8c36186e705f6054a026c00101c202240268213002a009c02780a501160004366869b019e1ad202ac1350d75013600a8027009e0294000804d0d9a1a6c03a86b4809b00042a987110002013400a8029023a038402780a7004e0294054808b0aa608bc02a8119018e107409c852306120942054c40b01e604fc307860d0aed013e0b0804f000d024635d86c10d720f7c4a9405f836a0b8c34f80750da1013e07080150052044c0008553009e07a40ba805f0ea205ac400857e80bf015402f405383e6178400b404f802a00a408e8027009a03cc0008553081604fc307860d0aee013c00b871103b60134079840b027e06ac00080150c1e1c2c07080290242009c2a9811909fa196400b81f300a6028c0af89ca80a7022c0da80a900a60764245820708ea0242070c161000e0054014811d009a0004070814b01de005401380a5014e00a408e804d01e600042a980e30116102409f817f027205040b386be82830c24117814907ca21540a0414b81e6102409f81ab0c1e18342354149845e08941d7832103861074291808502720c242ca41398d4e033c3604085844a11d404284c481c30054014811d01c203be0f8837881c30054014811d01c2038e0ed837881c300042a980e70002154c07080e302ea031c0a08303083a148c0a483e50d4e1d3451e873081c7013407980010aa608940ba80c7075e0c840e1841d0a4605241f286a70e9a055c39840e180020384385814109fa06d416c870881230b6404840e18aa60054013804d01e61024112847507620e240cd820700520474000837906de125c17486950e161b1c51e870481bb0c9c4cb405587c2052a00ac00100aa0054060c2130dc500560008243002a05e4123815900aa0004121801502f2091c34886e101de1b0a02ac0150aa6090c0008179048e0154109816d0d361cec39280e30e6901560008243002a05e412381590002154c02a871080bf0524290852709fe155c2bf87470bba1d4a02ac001009a03cc1218247002a01540908553023a0d240bc822903e6046400b841d0a46017c1ea840b0291017e49d813f0a2605bc13580e10d42017c3a34055802a0134079824303e610b200ac243009a03cc00085530812133409d832b084e015400a86e3042604e202ac40903b6144c1bb4015809a03cc204813b0046047406e8247048600042a9816102b2039c07984cd0642070c28284eb09fa102409d832b084e24ec10482290a260ddc0ac80f30276044c09f81b50706032425480f102ee0054139817f00aa098418a85b904ed015623a86950e161c143e08a3c802b056c0708015018222dc0da805500e2099c0b1855d053a1cfa070c4750365030636882990d9d01ae0f9821302da1cd42a18724809b01340ed800100d600a408e8379011307a4504406b80020384037804d03b606d42a982290412090c123848705ea24840a6817102e603041c180c90226008c00481b905321adc044806a82f3281c0ee81eb0e550386112804d03b6154c0708247054a00a408e8379041e24841c3834703a9038602681db0aa603840148027023a0de4490801703a6075402784ac81c3089402681db0002154c104820b0486248420483750182005c089811d13ae05ec23a83ab064205340b8817301c2084c50a417383d21cea0b8c6e303ba1b820a6c69b03ba1a62070c15109ce107412e81c6818310242f2801681231b3c34e80cf0d6d01b6247811880bf017c17582ed0da6227c365405f8d9e1c9c0708740809b0004026806f0aa6017c01480270226024405c80a500d90246045806f012202940a0850509d605e406041418382074406cc2590d39024603780d9012208bc11c873481b31b5c352874305d61d2a048c1b50cba1a7434f80c90706024202fc001009a01bc123805f00d901be109821b0e6501b636186910dca0bac373405f8aa60004121824702b2039c026831500da046428284eb005600040268247062a090c0ac806d0aa6) (ReplayFast.packedGroup 6 0xa4123871b0e2a0ce40f281b707c21b24117809f0a42149c28f85570a12169c1c184a3059e0f02029c113005613941c184c080a301f40008051009e024404680a7004a022c0148247043200040f280390f9e22a445289f1106e028c45281f304e6014c09e82f304d2102c18b85d2811b000404640918226023404880a780722282048c3e1045e0ce4042c3830c5e054203ec00100a2013c2a989670e2e228c407807d010a090c2b285550116044c08e815109d213ac267853d097210e400d896103ea07dc108858110b226fc1558963041e0e1c1a381d904ce0bdc16a408580021c5c451880f009e01444b3895b010a0004014824712c60094045896500fa079c04880a583ee09a4389846f0b4d02460008965003612c42848592810b00044b2895b067208d4407871702260e0c0a884e709d6139426b850d0972154421c83c312c20f7c4b480910b4e09a44b189bf010902461ad83630a9d01d62868a2280a30004028806d81fa03fc36f40638e3a041c47140518002013c0288063011a029410b837d064a20742a289b100d9018e000804f00a20f6c10b8091048e00a40898075011a0c9440e85451362146423680628123085c0468091103a0c94052c05f0dbd02461ed8217045e15142a585090a4e024404f88a1036e07942be89e306720b2c0e5409f943a079401c871481231c6c01c88a4811b1c7401c88a680eb0df447186df10e61f8446e83d7044601f411a833900361e4c1e1405192ca1c5c45188df101e0c9403e843e809f0004381804f01fe0142039c07300ea078c42b408990b6054403b843680eb01cc033883c80e701dc076801b036e12e4275806280cf0544294828280a3019c027838b00e600040038051138a1ff41ed822306fa03ac4e889291246249c0db89b301da2132039c1af081a25f2033c06700d501b62f4855480d700043814067802a001a02fc03910e5013e000804f125a0004381800700a2132402f811d03f6029c10c800100ce271402a87fc80cf03ec468405592522134491838300a9017e20489c50002009409d808b012603cc3fe8219125227c4426404f8002013c4b388a900721c7a027c04f00be0864003405f80be013e000804f0e2d017e027805e80c7054446e405f8812000445188df101e03ec03e8059003612e425b84eb09aa05440898029004a04f4123808b033a258c17b80ae80ab06dc076404f80021c0c00ac0390002223a008c0fd0a9d00062a980150002004446c40018002013a008c055002a000434886e3138a000437380110dd608741ed8a2080ab001c008860900aa005400086c30d22017c37389bf0171017e1ed899b14390156008801500021baa026c21314a5005600a804d0002154c39d81730aa600044e2874b00221d5410e81b5134e13f451780250126292c35f404d8002154c00a873b03d2154c00080150dae00443aa821d134e1074291804d0ea20fb450e8a3f0e9501362a9800100221d5410e86d70d4a0164183807503161afc13389bf01ce090c2a340158022182402f804d002a0004522873701fa152200ac04d002a271400880010e721d243a780630afd013600a8001009a212c19480fd146a233c39e404d802a004400087390d461ffc4ec85050eae13ac33081af081a044c09f80f302a10056008800100be013412389bf00520054089811900aa10742918a2d0e721b5418389e2809b017c0088001009a0464282854b00ce1cdc39c80fd1359019e0008119083a148c008855302ea01ac033868f0d3e1a8435183d7143901ae2aa811300d628b417989e30e9d017e008800103d21a6c39c819703be14145218724809b000402686cd0e6a1a6c0ac82f700bd01360088001009a1a7c35183db1449019e3ff8067083a1d24368852307b61d9a026c553000205d400887ff009a1074089852300d60bcc141806707b6090c0f881d314821b52035ca2d0e91019e3ff841d0a460bcc14183db0daa28f4396404d8ffe1074291804d0506094418386d0809b0f544244015802200042a98015048e00a40898067145a0132033ca2d0d7900560468175002a1a343548163060e017e12181f11482074a00ac01506fa013635180750da900560da805f09fa269c065816903721a8a008c0010022022406080148047008c0134015809a004400a89c5000201ac34886e70dd21b8c3ff806385e61f72026c011002a271400081b500a205c437186910dc21b9c1c187ff13b20bcc13484fd0dde062c119866100ae02943554011802a00440138093011600a408e84c9138a00042a9804d00d6018c352873b0c4618843a587510d7e00fc04f821302ea07ec151857f0e8613f420e89950a46019c05f8073018a1d62031c04d00d60054008802701260264014811d02262714000855302c2018a035c2750029018e0da811909fa018c39a89e10d69018e08c84fd036a033c1c1806d05c602a4063869e809b00042a9871102c20054204801100520474000806303b6005c1ba805d0099018e2a98015138a014427d84090022009c0498029023a044c2648001036a183c026805d00c627cc07983830192054400484e7083a05a415180bd0d69018e0d7814e809b18342b340238416082410184c90126009403880b7133e11941d98137075500461218015138a00042a9804d02f207cc00b805700221a9439d874b0e5e)) (q (ReplayFast.packedGroup 6 0x7a40df416f8ffa01dc381416d82da1c7a034c06902dd070601d86de816b02d438141bd80621e9a0ddc02f0f6d06e610f81ba83671824031892c82cb1ccc3678165007a000437c40cb81960a0a083c8d5020e1c320d5c2ab003103c614e807901e106a611683ea817f08b405f41a787ee03aa034c06909ee2042053c22f014d068600087708337267c0cd419f86fe03f4140419780b204fa063c0c7080e065a03bc00700ee067400080310ed5067601d8056832f016418d418f8aa2254a06ec0e501b906361bf80fd0729021607a808483170b7430d41898f8a1dba0c3c215139a09420c2c339010b045c042416381ae058a0c0c25304e1017e13481ff03f207f40f182f300be14f416983bb077e0a0c2a081ca80bf078c13481f903fa143c292805e82ff08c41178688827312fc09c417b83d228d20bbc08d000d019603281a082e705cc37280f50df105ce07b80fb119505be358871900f21a5a0b6c03b12cd05ae06b835482d3222448d80390df9059e0bc871c82cb1b3c39980330d01058e01c803b00621dba0b0c00702bf015c01e8057000e00d43b8415d829a1cca0acc03500ad028e000868501721e92040c0a309de01a6040806882af00040aac007028b0ccc0a24153819a1c7204fc0ef013e001a0a8c18d0301053637c80350d01029e10b8a1280af001c37881531106015c4e2849280af1bc40038493014e240402b88ff03b603a437881531106159404580930fde0e4c422405782a2242437880a71202001c10c80e9002e015c3f788ff05e607bc0a641518de2029c4808007043203a40f8801700ae1fbc47f82f303d205360c5803104ce0532053c0e90de2001c01887830fde23fc0a7890502a2029c03b8844829f0a64176814e82a7001c01c86f0814f26cc053415191fe077410c81d10a0e12ec00d80fb1185053e040821903ba097c2da414d8b6e1e0a02ac00700aa052e3818001029300c43c74055800e01541f681ef06460e2c1bf80db1281051636380330cf10156495893700aa1c320a0c467090904fe12489a4827709fc25f89a68023004426d8a188273077c13f40db81de036c07e86dc826f086c15a40c7844a031a011c221004502a60f480a8826b085c1cb4125843614d2090c1b70945047607a87b280d7086403541198142116207fc1e90ffd03be00380ef125903c610a82fd0a0102de04782a305e602da021c043052903be03a85e681db0cdc133848105be091415b40e9800e1c2c0748907000200c43cb40e9800e00ec38540e789960fca071c0e504361452070c47101d5036606a871904b61a5a06ac25d01b1034e38a800f0cf503360668284819f033449683250dbd033619183270dd501fe10d807e8197150413f40c788ea0d92060c99f075502f604b8706817703d438740b98002004a05bc23b04d211cc0e640b591fe040446840b191fe02be381802f0f1d02a61098a20814f00e444140a5800e00d437840a38e121a5403c86ae813f0fc40754091844a11d42f5408d8c1a00c431480010c1a00ec324408981ca145203ec385044a175a03ac00101ad01ce0f4855e8033089400c40718732142a037c12504920e1420083d080d7088410f896080c70874031406785fa094202cc32d06bd01560ee841480a7087c037404f842a0b2429085ac802b01c406982e68003005400086508047020421c89ab0199005600a8553000224ba00ac0150002193a00ac05300460054000804f101e1f8434b82190002203c4e283e1101a204c2aa81ef050603ec089852109ca0542027c05300460054000804f11be0f8436f82190002237c4e288dd11c215940f782830116024c290883d09961112027c0530046005400383e1009e07dc0fc82170432085411789c500021c6c38a871f0e32090c1798a0305ae06a423e847f0e46102c32f404f8046014c003806b002a2714000804f0aaa0094045809312ba215c07d89f0809f0f840898015138a013c00080550aca07cc4ae838301f601640394055899204740fd8113138a0004049801703b603ec033808880a7008c00a89c5009e000402a81f703f201d410c8053101d01d619c82350e361c5c1f082f304d200ac288850f0aae14f41e180bb05a9014e0e481f300b2079c4e280010432014c4b18859004a01dc13482ff0f3e005a031c223042e1c5a02ac04f002a07240f980590046079c00089c500c6015440780511025014e264805280ab00544e2804f000202d402a40638e36014438b40598992024c0128053823a202a011c053009e000402c871d12e2000402789650432238c00a89c5004620544b6895f10ba159407d808b13e10166027805911a9017e0e583b9050501660db8053002a271402780010e3a05b440a897112da0e0c07d80ed10ba008e049802280a70df400a89c5009e000438e896502da20544b6806307b6014c2b2808b012627c442e4053938a00044b6896512be06dc0f180ed0506217429089b3059225aa00ac0010e06000400a88df0002017a00ac0fb002901460f283e100ea00ae0f38592802b000400a86df10e600e446f40158002013c03e822f00a2090c2aa80150d2e1c74364802b07c20324273805309ae146c19b81d503b2076c133830700b20a4c1a7835901a9014603e822f009e0004028871d0d921c541f081e50672014c0148025048e022c38d80a50002) (ReplayFast.packedGroup 6 0x19d433d821303d615fc20e8523008606ac03e808101d602fc34140878136010c0438091009602c401881e90306069c1098231006a1b6c07583810439021e04d804300fa012c118803103f61c3404d804b03d2010c0d58081010e048c37340878426087420e852301d60fdc4fd40818802088c1888475035e020424f815b087a117a040c40104460c4423a81af016a127c055843d066a050a021c043010200c40ce80b7010e1e5205bc1e90171021e0f585af13d61d82040c1490087010c10a809b0096090404380b10dba020433c4087842a0e141ff80b1010e03a424083cf066e1b740f481590d0a19dc19380e507f2120a043c22d03d2056434286770d020fe4033408183d2060c118857f006a107437c80eb0a46021a021c7030136010c11886788087010c05b81e901021c2410686ae816f012c0f480e907ba1c3438480b701d5010e025804301e6047c08c412391aa1bbc34883f70151047e200854c82331c3438480eb04fa02de1fb80668087085438687090dba1a541cd827d064e15fc176829904b202a425289a30a06079c1b0852d0085026e003800d0e0a00340188790802b00544e38912802b005433e80350de9005601d81fe801b001c05b8119001a086c01c803d002a05a436d86f30426049c27e89950136026403e86ad0df60654349409b801a086c01c8119007a1bcc36d801502d2084c09384fd132a079405b8249004e022c0b280e305d60fcc37d89bf0135046600080b7801a055205ac123034a04f2052c801017d026e0ce86ac801b001c006801500ae00ec36e803b04da1c0c04ac70d04260222006c001001901060bc8716801b003400a80370082001c08c86790ef207943c7876101f627ac114879480830054020811903ca19e403bc077012a1de203bc0770ec1025607d80950f1d010633f876d0f421ec43bd80fb013500360078237002a00dc20081b7001a0294003803104da1c341cd86dd0d2a1c0c1938213043a08a427e841d0e1212842918087008203ac4d181af0799029611b8015000e00c4136870d0dba1a543818213024e140c20e89a90a4608a4384808701d60f7412f84f301d100360078015036e001c018811f0e1a0e6c36e87030d5e084c01f800d024d026e0f08095864e087c146408786020fdc1284037800e067405286788047067400340158046055c0118177000200543c783fd00ba076c000834d002619e2011c087012a295c4df80990046086c01e80390de61be434986fb03ba0baa011c087012a02644df8a570046221c464890f0dee245c3fa891901f610e44d5807e8047021c04a8a57016a021c04a809900a626fc52b80230d9a1cd4178869a804726fc01b80f7115e22b401187d281330894155813e812b00540588099013602dc33b87770f121d7c0ee8094816f026c00a8232813702c404c81c9002a19fc3bd87870f5a04043d489eb0ec5026600a809b016216f40fb8087010601f406380070132067433b40998076026434180a90ce102d645180370e2d021e0438007043600f402b409b8312273c01e821a813300ec04d408787fa08240438081013202d408480b6813308240408087000e00541fe81c903ba04cc12489c5004e042404c8273016e09840b9814f0272097c09285a504d21ae20a7c03b0ae203ec0a78254846700ec33c4209800e00541198133833a19e205bc2610b1a16142c581330411005600380310e0602dc00380330062086c0ee8229049e1c242b984fd0a120734133827f002a03a2127c1dd0d3a09641d684fd0a12073413f82670d3e005612282ad012e0052114c225010608a205bc007016e07ee0188702816f001c0ee803107fa02dc043808104c204e43578031001e06dc01f812503f61b92092c25f024a093c2d441398d3a083434640b7800e07740188385044a047c2eb813904ea02dc37341398d7204e407f4275807e003c0db81fb8192128427e80fe823f00c434a405d802e27741ba805b00ba07ec08f83c681c71a4c34b80e30d21082e37980f50dbd046600080a303ba1e9204dc3fb0d1501be08c81af089e082c27a8a370136116c08f896f067e01ba111c22507fe088a136c1c904d909c61828744842b084c10a871884db07940b3426b83a61a7a131c383142d095e33d89c50e35095646689990efd091e000879c812304240484235927e09b415382be8467023402c422985560e3a037c40507a50166124838507fa01bc13c805884470e1419e422189fe03fa10ec1eb0afd01661fe8225027e016408485888437055c10d406784b228cc033421b833a1b1a09ac00b138604d208ac115038908460f180b6824b077409240f18a6203c2033c21500cd083614e81e784b20bf40f341978a42139408e406f870a1024124806f04f20cec0cb420b854a160a0cbc385049208940cb865280cb08741bf80c9134e141427e84eb0952019425042098412244412e87f68413096412d87f082c707a4128402d805a058c01d802f1146035c3ba4163805a221c0b18884805b00b401c80370f0e01d448742058d9a1b24362803500ea19ca100c077003507fe0188784838f111c29581c683f311940a841f78bc6189c30580310c9907d606b86f283db046c08b8786833f07ac0cf41d383d2074a0c5c2550315079e10d85b4835b08740d641d3842627620e3c21d1419071610e8a10837f))) (q (q (ReplayFast.packedGroup 6 0x1c00983d5016a00ec34e80a90e7d02d601b89c501ae003400389a102ea004c1ea8066810f11fc043404988260034208402781ae003405b402383c20372009c0270046012400940b3861a020c04b8a0f018606c40be8150816308c41168682804f009c02b40ab842e08ac0ee88551289023610b8a5714961ac2013c02700f32684381402780ea009c00340698a0a152c0c6405f8a12073c07681cc809f0bf412d829d00f2061a011c0230093271401b401b8202006a011c05700d2008c024800d000e0234027822500be1c8c390871b062211d41f482f30162027438a8269046a17ba02fc0e9042606d4046871107d207a405482830c061a9c28f80c70622020c05a868d03e2275402f8698809f008c024800d000e05d40468069009e1c8438d871905e602c404e871504d2078c02f80be809f008c024800d000e05d406881b5004601240068007011a01a4055809d03d21c441f480a90d3a1a6402f804e81570034060406980ae008c024800d000e032c05c87230e361c7417981ef016201a4112831108ea176c498816f03e616ac2b280b30156066c24d40698e3a07bc38d82f30e4205d400c871901b2014414c8715030e090c29b80688197001c0118049001a03a40f4821301960fa405482830d42148427f857f0d2103463a5873f07d2019a065c6a50ea20fe405440c181820fa40548356818300d434440bf836e0a6402782c90a1614ec0e583bd05a502760f88a1b013902e61f483f912e502de0ed81291241012602b80b7009205b2012c0830556024c29b8a01004a080c0c989308093001c1fa80b7009203a405c803d00760814391831102220bcc2e140b98206041436f40b782d6001c06b815f000e012407480eb07ea0c4417980b8816b0bcc05a4049809203ba045ca290121018e0ef813a8093001c1fa804900c603a4045803b0e321c540db8299045a078c1da408b800e0fd407480d7007602da024c0e900920fd401d808b01ae02de0df814c811700ec01e820507ea08b4058871905da1b7c081808b03e20cbc2fe810b0b89022e12185370d62159404582990f1614ec07386968093018c07480b7017e035c02486e30cfe0574194823b053206b439d804b0e6e0fbc0728010809300bc3bd8329009102fe0318717016200b412185650a6e022c42c89f1101d02e607c810d0b8500ae1b3802a816f040c08286e2816b07a42ed40ab8212081a053c67900161b72052c67b00661b22009c01301d1021e08b805280d70f9c1c181170242063a009c007010e084c009806b07ca11fc0f481a90a4e155c11c8262810f004c01d870280d7001c009800d125e0fec01d80a90d49004e03e8013000d014e1c180a70239004e009800d00a601ac043803b006a19ec10981e9032e27f2043c01300ad01ae009806b0eee00ec33a406b802600d401886da80a7014c3c6803b0d11014e01880350e01004e0038013001a014c381806b04d61d2a035c00d091a1c441f2847f014a16fc13e806b03a619c2035c3e5042606a429084e509fe070c068800a80a71b74009c00700a605241a6827d0025014e0068053015601ac05a80b7010e00c43dd4087843207ac24e8086816f00c43de40b580621dfa035c21900d602d401881d30eb902d60188780815702ac01887a28157123411280b5037a0f9423f8031015502d60a0848508c60302055c7a5091a115c2fd826508c204ac09e40a78ab20f12029c007001a014c0ba80a70e961c6c39f83e500cd029e029848d001a0be438883e508fe0c4c2fc80a58322240c09e4053801a00c402987a30f7a1ee41f2822f00cd014e0188019001a091c0a480530efa01ae035809b83d2004a035c1eb014a021a029c3e5045a019a00cc06b00a6006438b40998e7600bc3da409583c6032a048c21302c5022607e813480cf07a4033407f81ea01fa043c213043901fe1f1818480f70f6c053404d842e247a021c1bb0e79009e01a82328033086410a400d800e010c03f800d011a286c0258001003100360268043001a01ec0e0808700761b943558a0b0492271401386e701160bb409b8690810f00ec52b8a0a80ff0034021804d00f600ec370407b811a000446386db0096235403f88c503d601ec000804b0c8200661248027003200a203dc001118a20e4465807b041901fe0008a5710dd016601e807c803300640c58058809b0134021803b00f9013602680430e06012c03e81e9012901f6000805680b308941c2834303b211dc26f81090ca901360068043009a024410d404d80fe010c000800d00fa021c109804d00760924013808b138a000448a884713e21fca026c00d008601fc0438213138a023400087290dea1acc04480590e4e1a640f4804c81131cac0bc8088810f000438a803b121901fe02189bf0156021c0218099013601fc01e804b14ae00040b4407f8426087428189a9007a000403f80390df101fe01c81eb00021bec03f80e28137021c04d80428157021c0218001007a00e4379409b801a024601e800100721bd2043c04314ae086a040c1eb0111010e021815480fb03ec07a86f480ef00bc3bd40498f5a01243b14043800e01f40ce807d010e026c02181ab009601dc05b87a480ef07bc03b407d810e010c04d804b0d0a19d433d81eb064e084c2bf8505094e01f404886770d16069c072836880fb026c02580870d0a) (ReplayFast.packedGroup 6 0x241ea83db07e227d409e81130036005c009401b80961c42009c1e90025005e0f4827f00c6142c1108690802728b4370400983d20bcc054808b0d21001600a800b0e360014364801f0036001600480050e320a6400880010cf608b4308821707aa0f6c390804b00ba1c540ed81b700e209fa004c6df000a1c6414c8011000219ec1168217012a1c54025872101b209841be806d0192046c044800908e201842ba40058026001438a40138022000433d86110c26085c04a821107aa0f6c1f886b10e421c8c041856d13ba192c06240058dbe0044000867b045a1844309821700961c8400986b10546023c002401383e2005c02d8083009e004c46d83411015005600a8703019a01d400580b1005e07a410b82f304a2148427f81c2802b1c0c0058747033e1b9a005c015007a002c02b40158016003e008821a8017003c0058703004200540258709021e011c066832f08f2038406d85c6802b0054010870300160154201810f008211e407080d504c2027c2f64021800205fc38180150e220f6c03340158e12002e00580150042035c0b040218d92007e0af803d03e9006e00080a4802b002c007c0010289002e007800b00960044186832f008e1c0c06680db021e00a42e0400f8022002c11f845302ee0c3400781f103aa0d0440581a3014227040cc83a8801f003c38e81e9007e2352005c0ad055e002a007c6dd033e1c0a005c1770436271400583d507b60fb41f8824d0496006c00787190d021c9c3728745134e0c3c011400f848a0fc41f683db07aa2714008830d002a008400f806f036e1c8c34589a7001e13f428481cd04ce0b8449280650d81008600880470069006e00887210ea21bb442587588017086c00881770016006c37280211292100c02e80fd03b62604493402380be13f2010c01b033e249a00dc011061a012400a801b080601bc02e81db0e060ca44d3841d0a46036c4a081fd009a03aa00dc21702a61c740b38022802b00441db89c511aa1a4436f8675080605c411880150035002e10d80510016004438c87430e821c9c37280ab03ba28d402180f30089002e008802100a6002c34b86a50d3202ac0f480268017271407e800b0e2a05ec015400b81fa02f44e281b703c6002a030c40d0e45014e38e8167007f1d440838a34804f28d418280f3008a1a9a005c98101a619ec390800b0d61009638880250e0500864e2817f00221bb446a86910dbe19d437081b503d2003c0e980ff0dde13f433080bd097a15f408986ab004200fc030802680a3086c024c34d00aa0042023c10f0081010e17e8270808310142a6403587da0fc43a9402f87da1c32015c7ab00621cba014c30501d5002e01f800a804f084c0e884fd0a06107428484c70a46011c048402583a603aa011c069134d007e186872f00de1cc200dc30d0dda01bc377401981060c3404b8425136a07e4061400b819203f400f800a800b0df408d80fd0192002400283188023004402b401581fe2004026401383aa075c0c089ec802301e400a80190026006c00880230be2004c00d802307aa009401381f102fe00a43448383022e051c08e80850d0e139419b84070aa207543458953047e1a0a014c013003600d401140278be2084c01a80810d090096006804b0be200d4342819f0d0d008e1ea86e30cfe032407a81150e72003439d823d00160214273833709ae15a439b81f1080e075411f80228037004c0bb89c501ae155404e82430aca003411288290092037c188847503b209bc0c58253057d004601d80150032004c0bb80f70022035c04e82430aca0034112804901be0c4423a802703b2062c0dc40118032004c0088029004a101c0218077043e004c1ea809903da0e0c017811d09d6139425c85510036254c3d780b30ed9009607b807701920264017811d12861ec2008c01307aa003403b8011050d005600c801307aa005401289a104161c5c36f8715036e08ac057803504ae00ac390811700a611fc3918407062206cc08580bb05460b4416686b1012616c2015c717036e0f5400681b3125a078c0468a3a804b005400983d5134200dc4e280d7001a101c27d8023042607a402880250706045c135895312b206a2012c0410d49008e37187350e76021c39e4011843e071419481310021005600c801300920c441ea801513421c5c36f87150e3a06dc115807f015e00d4390802504ae003435881b3125a033c4f2401580260f544d08015138a035c006802b0426008a00ac007002a00d400686850d0e067c33a404181521d2a011c70d0e0a1c4401186dc80571cd438b86e30e761c940208737064e039401540518e9a02a43534015842600d400a86750d0a008c344404f9216005a014c01307aa0264143802f06fa1dec0e3825d0ec5006600380b5003200ec38c4019816a00dc4e28007002605dc1ea80190aaa027412185650a6e00a4006862d00761c7434b86b103de013a014c243044e103c1e583c903b2062c4f74019816a00dc00e8019000e004c014803b04ae1c5414c8051001a101c390806b0e4501460db801d04ae0a641768697125a014439081e300f5014600e825714ae023407886b0805302d401b801d0032001c00980291342095c390871500a21c72014c01d00320f540068249044e24b401483c9041e0a5c01d82570e2a1c7411681b7019e11a205ac037138a)) (q (ReplayFast.packedGroup 3 0xc002800103d2028c1f0821300261d742bf841d0a4627f414187690eca16bc0974013800608941f08213000200140e880a90a0e12ec2d78201003203a2005c005000219e2004c78f000b00cc01886c70006003438887030d2a000c00881e9003a003412e800501e60094205854c800b0eb428284eb014d000e07780050012000c0168005001201d4039400380060042004c00900760012004c0050072002c00980090021004e44280010ee5002e0188004801300043c74005800a01d401b800500ea19e4019821b001603a400a800b000a01d405880090cea07a4179808b07e2212c3454009802a002c00280750162) (q (ReplayFast.packedGroup 2 0x1dba000c00b0026005c00080390022000c006803b1119005e0018005001600343ce40138026005c01e800f8002003a00bc07d0027002c0028003001a1a22005c00b025a00f4007400b80ae004c01c800a802b001433c4013801e052c0098005000207a405183e1045e019c3ca4013802600140d040138016) (ReplayFast.packedGroup 1 0x1c0028039001e001401c8009000a00040018004800300041a6809a800700ec0014005800a016400a4005801e0052001c0050022))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok18329 : (runProg 6 (evenMask 217) (s18329,get4 s18329 0) p18329).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1.H3 := by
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
  have Z35 := (m.sepC 1 (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z113 := (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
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
  have Z362 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z367 := (m.upC 7 0 [5, 15, 23] (by decide))
  have Z368 := (m.upC 7 0 [5, 15, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z373 := (m.upC 7 0 [15, 23, 39] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z578 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z672 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z744 := (m.upC 14 0 [6, 30, 46] (by decide))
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
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z800 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z888 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1004 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1066 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1163 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1220 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1258 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.pinC 26 0 (by decide))
  have Z1361 := (m.pinC 26 1 (by decide))
  have Z1377 := (m.lowC 26 0 [27, 24, 30, 18, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [27, 24] (by decide))
  have Z1379 := (m.upC 26 1 [27, 30] (by decide))
  have Z1380 := (m.upC 26 1 [27, 18] (by decide))
  have Z1381 := (m.upC 26 1 [27, 10] (by decide))
  have Z1382 := (m.upC 26 1 [27, 58] (by decide))
  have Z1384 := (m.upC 26 1 [24, 18] (by decide))
  have Z1385 := (m.upC 26 1 [24, 10] (by decide))
  have Z1388 := (m.upC 26 1 [30, 10] (by decide))
  have Z1390 := (m.upC 26 1 [18, 10] (by decide))
  have Z1393 := (m.lowC 26 1 [27, 24, 30, 18, 10, 58] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1489 := (m.upC 28 1 [30, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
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
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1876 := (m.upC 36 0 [37, 52] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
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
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2032 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2130 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2177 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2234 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2244 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2245 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2248 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2249 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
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
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2350 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2403 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2407 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2436 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2438 := (m.upC 47 0 [46, 45, 63] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2441 := (m.upC 47 0 [46, 43, 63] (by decide))
  have Z2442 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2443 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2447 := (m.upC 47 0 [45, 43, 63] (by decide))
  have Z2449 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2452 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2455 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2578 := (m.upC 49 1 [51, 53, 57] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2714 := (m.upC 52 0 [54, 60, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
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
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2879 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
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
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3069 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3340 := (m.bitC 2 0 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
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
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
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
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4239 := (m.poolC true [14, 55] [32] 0 0 (by decide))
  have Z4539 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4607 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 50] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 49, 61] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [24] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [58] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 9] [24] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [58] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 15] [24] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [58] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [24] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [58] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 29] [24] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 29] [58] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [24] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [58] 0 1 (by decide))
  have Z6069 := (m.poolC false [5, 39] [24] 0 0 (by decide))
  have Z6070 := (m.poolC false [5, 39] [24] 1 0 (by decide))
  have Z6071 := (m.poolC false [5, 39] [58] 0 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [58] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 46] [24] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 46] [58] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 54] [24] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 54] [58] 0 1 (by decide))
  have Z6122 := (m.poolC false [6, 23] [24] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 23] [58] 0 1 (by decide))
  have Z6126 := (m.poolC false [6, 29] [24] 1 0 (by decide))
  have Z6128 := (m.poolC false [6, 29] [58] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 39] [24] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 39] [58] 0 1 (by decide))
  have Z6174 := (m.poolC false [9, 15] [24] 1 0 (by decide))
  have Z6202 := (m.poolC false [9, 39] [24] 1 0 (by decide))
  have Z6210 := (m.poolC false [9, 45] [24] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 51] [24] 1 0 (by decide))
  have Z6220 := (m.poolC false [9, 51] [58] 0 1 (by decide))
  have Z6222 := (m.poolC false [9, 53] [24] 1 0 (by decide))
  have Z6278 := (m.poolC false [12, 51] [24] 1 0 (by decide))
  have Z6280 := (m.poolC false [12, 51] [58] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 23] [58] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 39] [24] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 51] [24] 1 0 (by decide))
  have Z6388 := (m.poolC false [17, 51] [58] 0 1 (by decide))
  have Z6450 := (m.poolC false [23, 29] [24] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 39] [24] 1 0 (by decide))
  have Z6464 := (m.poolC false [23, 39] [58] 0 1 (by decide))
  have Z6494 := (m.poolC false [29, 33] [24] 1 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [58] 0 1 (by decide))
  have Z6501 := (m.poolC false [29, 39] [24] 0 0 (by decide))
  have Z6502 := (m.poolC false [29, 39] [24] 1 0 (by decide))
  have Z6503 := (m.poolC false [29, 39] [58] 0 0 (by decide))
  have Z6504 := (m.poolC false [29, 39] [58] 0 1 (by decide))
  have Z6510 := (m.poolC false [29, 45] [24] 1 0 (by decide))
  have Z6512 := (m.poolC false [29, 45] [58] 0 1 (by decide))
  have Z6526 := (m.poolC false [29, 54] [24] 1 0 (by decide))
  have Z6528 := (m.poolC false [29, 54] [58] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 53] [24] 1 0 (by decide))
  have Z6606 := (m.poolC false [39, 45] [24] 1 0 (by decide))
  have Z6674 := (m.poolC false [46, 51] [24] 1 0 (by decide))
  have Z6676 := (m.poolC false [46, 51] [58] 0 1 (by decide))
  have Z6678 := (m.poolC false [46, 53] [24] 1 0 (by decide))
  have Z6694 := (m.poolC false [51, 54] [24] 1 0 (by decide))
  have Z6696 := (m.poolC false [51, 54] [58] 0 1 (by decide))
  have Z6884 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 53] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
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
  have Z7034 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [6, 9, 54] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 12, 29] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 45] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 46] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 29, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 39, 46] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 46, 51] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 46, 54] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 12, 53] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 29, 46] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 29, 54] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 46, 53] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 46, 54] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 53, 54] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 54, 63] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 29] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [12, 17, 39] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 45] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [12, 17, 46] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 53] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 23, 54] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 29, 33] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [12, 29, 39] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [12, 29, 54] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 33, 46] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [12, 39, 53] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 46, 54] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 51, 53] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [12, 53, 54] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 53, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 54, 63] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 29, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 29, 54] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 34, 53] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 45, 54] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 46, 53] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 45, 46] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 45, 54] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 46, 54] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 46, 63] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 45, 54] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 46] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 46] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 54] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [29, 39, 46] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 39, 54] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [29, 45, 54] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 46, 53] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [29, 46, 54] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 46, 63] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 51, 54] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 53, 54] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 54, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 46, 54] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 45, 54] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 46, 53] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [45, 51, 54] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [46, 54, 63] [] 0 0 (by decide))
  intro h8 h21 h30 h44 h66 h68 h84 h85 h94 h98 h104 h108
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u21 := posOk (f:=f) (i:=21) ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mpr h21)
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u66 := posOk (f:=f) (i:=66) ((cell (p:=z) (x:=1) (s:=1) (by decide) (by decide)).mpr h66)
  have u68 := posOk (f:=f) (i:=68) ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mpr h68)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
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
  have u27 := Z1360
  have u91 := Z1361
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u5 := (R u37 (R u21 (R u1 Z213 1) 21) 37)
  have good : Claims4 f s18329 := ⟨⟨⟨⟨⟨⟨(R u1 Z9 1),(R (R (R Z7242 u30 30) u74 74) u94 94),(R u1 Z9 1),(R u1 Z9 1)⟩,(R u37 (R Z1888 u5 5) 37),Z2889,(R (R Z6034 u70 70) u74 74)⟩,⟨⟨Z689,(R Z7410 u82 82),Z689,Z689⟩,(R u44 Z2234 44),Z3245,(R Z6895 u70 70)⟩,⟨⟨Z1107,(R (R Z7634 u30 30) u94 94),Z1107,Z1107⟩,Z2449,Z3635,(R Z6980 u70 70)⟩,⟨⟨(R (R Z1495 u85 85) u94 94),(R Z7806 u104 104),(R (R Z1495 u85 85) u94 94),(R (R Z1495 u85 85) u94 94)⟩,(R u37 Z2714 37),Z5033,(R Z7093 u82 82)⟩⟩,⟨⟨⟨(R Z326 u5 5),(R (R Z7269 u74 74) u104 104),(R Z326 u5 5),(R Z326 u5 5)⟩,(R u37 Z1914 37),(R u121 Z2935 121),(R Z6094 u70 70)⟩,⟨⟨Z760,(R Z7444 u98 98),Z760,Z760⟩,(R u37 Z2290 37),Z3317,(R (R Z6913 u70 70) u74 74)⟩,⟨⟨Z1182,Z7676,Z1182,Z1182⟩,Z2541,Z3690,(R (R Z6999 u70 70) u98 98)⟩,⟨Z1631,Z2788,Z5151,(R (R Z7129 u98 98) u104 104)⟩⟩,⟨⟨⟨Z465,(R Z7314 u82 82),Z465,Z465⟩,(R u101 Z1996 101),(R u121 Z2978 121),(R Z6356 u82 82)⟩,⟨⟨(R Z825 u72 72),Z7486,(R Z825 u72 72),(R Z825 u72 72)⟩,Z2377,Z3385,(R Z6931 u70 70)⟩,⟨⟨(R u57 (R u27 Z1258 27) 57),(R (R (R Z7708 u30 30) u94 94) u104 104),(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,Z2630,Z3773,(R Z7023 u70 70)⟩,⟨(R Z1734 u2 2),Z2827,Z5488,(R Z7176 u74 74)⟩⟩,⟨⟨⟨Z622,(R Z7371 u104 104),Z622,Z622⟩,(R (R (R Z2165 u74 74) u98 98) u108 108),(R Z3103 u108 108),(R (R Z6528 u30 30) u94 94)⟩,⟨⟨(R (R (R Z985 u67 67) u81 81) u84 84),(R (R Z7526 u82 82) u98 98),(R (R (R Z985 u67 67) u81 81) u84 84),(R (R (R Z985 u67 67) u81 81) u84 84)⟩,Z2430,Z3515,(R (R Z6950 u70 70) u82 82)⟩,⟨⟨(R u91 Z1385 91),(R (R Z7742 u98 98) u104 104),(R u91 Z1385 91),(R u91 Z1385 91)⟩,Z2665,Z3861,(R (R (R Z7042 u30 30) u74 74) u94 94)⟩,⟨Z1821,Z2865,Z5779,(R (R (R Z7205 u74 74) u82 82) u98 98)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R (R (R Z7246 u30 30) u74 74) u94 94),(R u1 Z16 1),(R u1 Z16 1)⟩,(R u101 Z1895 101),Z2898,(R Z6054 u70 70)⟩,⟨⟨(R (R (R Z723 u70 70) u74 74) u94 94),Z7430,(R (R (R Z723 u70 70) u74 74) u94 94),(R (R (R Z723 u70 70) u74 74) u94 94)⟩,(R u44 Z2241 44),Z3262,(R Z6899 u70 70)⟩,⟨⟨(R (R (R (R Z1142 u70 70) u82 82) u85 85) u94 94),(R (R Z7639 u30 30) u94 94),(R (R (R (R Z1142 u70 70) u82 82) u85 85) u94 94),(R (R (R (R Z1142 u70 70) u82 82) u85 85) u94 94)⟩,Z2455,Z3642,(R (R (R Z6986 u30 30) u70 70) u94 94)⟩,⟨⟨(R u27 Z1566 27),(R Z7813 u104 104),(R u27 Z1566 27),(R u27 Z1566 27)⟩,(R u101 Z2734 101),(R Z5079 u84 84),Z7112⟩⟩,⟨⟨⟨(R (R (R Z349 u67 67) u69 69) u72 72),(R Z7285 u74 74),(R (R (R Z349 u67 67) u69 69) u72 72),(R (R (R Z349 u67 67) u69 69) u72 72)⟩,Z1958,(R u121 Z2939 121),(R (R Z6126 u30 30) u94 94)⟩,⟨⟨Z773,(R Z7450 u98 98),Z773,Z773⟩,(R u101 Z2310 101),Z3327,(R Z6917 u70 70)⟩,⟨⟨(R Z1196 u85 85),(R (R (R Z7692 u30 30) u94 94) u98 98),(R Z1196 u85 85),(R Z1196 u85 85)⟩,Z2560,Z3696,(R Z7004 u70 70)⟩,⟨Z1649,Z2798,Z5161,(R Z7137 u104 104)⟩⟩,⟨⟨⟨(R Z484 u2 2),Z7340,(R Z484 u2 2),(R Z484 u2 2)⟩,(R u101 Z2000 101),(R u57 (R u27 Z3014 27) 57),(R (R Z6450 u30 30) u94 94)⟩,⟨⟨(R u21 (R u1 Z836 1) 21),(R (R Z7504 u82 82) u104 104),(R u21 (R u1 Z836 1) 21),(R u21 (R u1 Z836 1) 21)⟩,Z2381,Z3441,(R (R Z6936 u70 70) u98 98)⟩,⟨⟨Z1321,(R (R Z7719 u30 30) u94 94),Z1321,Z1321⟩,Z2645,Z3813,(R Z7028 u70 70)⟩,⟨Z1765,Z2836,Z5611,(R Z7185 u74 74)⟩⟩,⟨⟨⟨(R (R Z665 u69 69) u73 73),Z7395,(R (R Z665 u69 69) u73 73),(R (R Z665 u69 69) u73 73)⟩,(R u44 Z2175 44),(R u121 Z3144 121),Z6676⟩,⟨⟨(R Z1014 u4 4),(R (R Z7542 u82 82) u104 104),(R Z1014 u4 4),(R Z1014 u4 4)⟩,Z2435,Z3522,(R (R Z6955 u70 70) u82 82)⟩,⟨⟨(R u27 Z1396 27),(R (R Z7747 u98 98) u104 104),(R u27 Z1396 27),(R u27 Z1396 27)⟩,Z2673,Z3875,(R Z7052 u74 74)⟩,⟨(R u44 Z1829 44),Z2869,Z5793,(R (R Z7210 u74 74) u82 82)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z103 1),(R (R Z7251 u74 74) u98 98),(R u1 Z103 1),(R u1 Z103 1)⟩,Z1905,(R Z2910 u104 104),(R (R Z6062 u70 70) u98 98)⟩,⟨⟨Z744,(R (R Z7435 u30 30) u94 94),Z744,Z744⟩,(R u44 Z2245 44),Z3300,(R (R (R Z6903 u70 70) u74 74) u82 82)⟩,⟨⟨(R (R (R Z1147 u70 70) u82 82) u94 94),(R Z7646 u98 98),(R (R (R Z1147 u70 70) u82 82) u94 94),(R (R (R Z1147 u70 70) u82 82) u94 94)⟩,Z2477,Z3649,(R (R (R Z6990 u30 30) u70 70) u94 94)⟩,⟨⟨(R u91 Z1586 91),Z7838,(R u91 Z1586 91),(R u91 Z1586 91)⟩,Z2774,Z5110,(R (R Z7119 u30 30) u94 94)⟩⟩,⟨⟨⟨(R u8 Z357 8),(R Z7292 u74 74),(R u8 Z357 8),(R u8 Z357 8)⟩,(R u37 Z1962 37),(R u121 Z2943 121),(R Z6174 u74 74)⟩,⟨⟨Z804,(R Z7464 u104 104),Z804,Z804⟩,Z2336,Z3372,(R (R Z6922 u70 70) u98 98)⟩,⟨⟨(R u8 Z1207 8),(R (R (R Z7696 u30 30) u94 94) u98 98),(R u8 Z1207 8),(R u8 Z1207 8)⟩,(R (R Z2591 u82 82) u98 98),Z3742,(R Z7008 u70 70)⟩,⟨(R Z1654 u94 94),Z2803,Z5215,(R Z7148 u104 104)⟩⟩,⟨⟨⟨(R u91 Z548 91),(R (R Z7347 u30 30) u94 94),(R u91 Z548 91),(R u91 Z548 91)⟩,Z2032,(R u121 (R u91 Z3040 91) 121),(R (R (R Z6496 u30 30) u94 94) u98 98)⟩,⟨⟨Z896,(R (R (R (R Z7512 u30 30) u82 82) u94 94) u98 98),Z896,Z896⟩,Z2398,Z3447,(R Z6941 u70 70)⟩,⟨⟨(R (R (R Z1358 u74 74) u82 82) u94 94),(R (R Z7725 u30 30) u94 94),(R (R (R Z1358 u74 74) u82 82) u94 94),(R (R (R Z1358 u74 74) u82 82) u94 94)⟩,Z2651,Z3820,(R Z7032 u70 70)⟩,⟨(R Z1812 u97 97),Z2855,Z5760,(R Z7193 u74 74)⟩⟩,⟨⟨⟨(R (R Z670 u69 69) u73 73),(R (R (R Z7400 u30 30) u82 82) u94 94),(R (R Z670 u69 69) u73 73),(R (R Z670 u69 69) u73 73)⟩,(R Z2220 u108 108),Z3172,(R (R Z6884 u70 70) u74 74)⟩,⟨⟨(R u21 (R Z1068 u5 5) 21),(R Z7552 u82 82),(R u21 (R Z1068 u5 5) 21),(R u21 (R Z1068 u5 5) 21)⟩,Z2439,Z3574,(R (R (R Z6971 u30 30) u70 70) u94 94)⟩,⟨⟨(R u91 Z1427 91),(R Z7763 u98 98),(R u91 Z1427 91),(R u91 Z1427 91)⟩,(R Z2695 u84 84),Z4239,(R (R Z7071 u30 30) u94 94)⟩,⟨(R u68 Z1854 68),Z2873,Z5820,(R (R Z7228 u74 74) u98 98)⟩⟩⟩,⟨⟨⟨⟨(R u8 Z261 8),(R Z7262 u74 74),(R u8 Z261 8),(R u8 Z261 8)⟩,(R u37 Z1909 37),(R u121 Z2931 121),(R (R Z6071 u70 70) u104 104)⟩,⟨⟨Z755,(R (R Z7440 u30 30) u94 94),Z755,Z755⟩,(R u37 Z2278 37),Z3312,(R (R Z6908 u70 70) u74 74)⟩,⟨⟨(R u21 Z1163 21),(R Z7662 u104 104),(R u21 Z1163 21),(R u21 Z1163 21)⟩,(R u57 Z2490 57),Z3666,(R (R Z6995 u70 70) u98 98)⟩,⟨(R u91 Z1597 91),Z2778,Z5138,(R (R Z7124 u30 30) u94 94)⟩⟩,⟨⟨⟨(R u8 Z368 8),(R Z7308 u82 82),(R u8 Z368 8),(R u8 Z368 8)⟩,(R u37 Z1972 37),(R u57 Z2951 57),(R Z6220 u74 74)⟩,⟨⟨Z813,Z7477,Z813,Z813⟩,Z2358,Z3378,(R Z6927 u70 70)⟩,⟨⟨(R (R Z1248 u72 72) u84 84),(R (R Z7703 u30 30) u94 94),(R (R Z1248 u72 72) u84 84),(R (R Z1248 u72 72) u84 84)⟩,Z2600,Z3750,(R (R Z7013 u70 70) u104 104)⟩,⟨(R u37 (R u1 Z1677 1) 37),Z2807,(R Z5378 u84 84),Z7158⟩⟩,⟨⟨⟨(R u44 Z578 44),(R (R Z7354 u98 98) u104 104),(R u44 Z578 44),(R u44 Z578 44)⟩,(R u44 Z2128 44),Z3074,(R (R (R Z6504 u30 30) u94 94) u104 104)⟩,⟨⟨(R u27 Z941 27),(R (R (R Z7520 u30 30) u82 82) u94 94),(R u27 Z941 27),(R u27 Z941 27)⟩,Z2407,Z3495,(R Z6945 u70 70)⟩,⟨⟨(R u91 Z1380 91),(R (R Z7732 u30 30) u94 94),(R u91 Z1380 91),(R u91 Z1380 91)⟩,Z2656,Z3825,(R Z7036 u70 70)⟩,⟨(R (R Z1817 u67 67) u97 97),Z2861,Z5768,(R Z7199 u74 74)⟩⟩,⟨⟨⟨Z678,(R Z7406 u82 82),Z678,Z678⟩,(R u44 Z2227 44),(R Z3208 u94 94),(R (R (R Z6890 u30 30) u70 70) u94 94)⟩,⟨⟨(R u21 Z1099 21),(R Z7562 u82 82),(R u21 Z1099 21),(R u21 Z1099 21)⟩,Z2443,Z3619,(R Z6976 u70 70)⟩,⟨⟨(R u21 Z1461 21),(R Z7772 u104 104),(R u21 Z1461 21),(R u21 Z1461 21)⟩,(R Z2699 u84 84),Z5021,(R (R (R Z7084 u30 30) u82 82) u94 94)⟩,⟨(R u37 Z1876 37),Z2878,Z5849,(R Z7235 u74 74)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),(R (R (R Z7243 u30 30) u74 74) u94 94),(R u1 Z10 1),(R u1 Z10 1)⟩,(R u101 Z1889 101),Z2892,(R (R Z6036 u70 70) u74 74)⟩,⟨⟨Z701,(R (R Z7423 u30 30) u94 94),Z701,Z701⟩,(R u44 Z2235 44),Z3257,(R Z6896 u70 70)⟩,⟨⟨Z1108,(R (R (R Z7635 u30 30) u94 94) u104 104),Z1108,Z1108⟩,Z2450,Z3637,(R (R (R (R Z6982 u30 30) u70 70) u94 94) u98 98)⟩,⟨⟨(R u27 Z1558 27),(R Z7809 u104 104),(R u27 Z1558 27),(R u27 Z1558 27)⟩,(R u37 (R u21 Z2716 21) 37),Z5039,(R (R Z7107 u30 30) u94 94)⟩⟩,⟨⟨⟨Z346,(R (R Z7270 u74 74) u104 104),Z346,Z346⟩,(R u37 Z1915 37),(R u121 Z2936 121),(R Z6096 u70 70)⟩,⟨⟨Z761,(R (R Z7445 u98 98) u104 104),Z761,Z761⟩,(R u37 Z2291 37),Z3321,(R (R Z6914 u70 70) u74 74)⟩,⟨⟨Z1183,(R (R (R Z7688 u30 30) u94 94) u98 98),Z1183,Z1183⟩,Z2553,Z3691,(R (R Z7000 u70 70) u98 98)⟩,⟨Z1640,Z2790,Z5154,(R Z7132 u98 98)⟩⟩,⟨⟨⟨Z471,(R Z7315 u82 82),Z471,Z471⟩,(R u101 Z1997 101),(R u121 Z2979 121),(R (R Z6370 u82 82) u104 104)⟩,⟨⟨(R Z827 u72 72),(R (R (R Z7501 u30 30) u82 82) u94 94),(R Z827 u72 72),(R Z827 u72 72)⟩,Z2378,Z3412,(R (R Z6932 u70 70) u82 82)⟩,⟨⟨(R u57 (R u27 Z1267 27) 57),(R (R (R Z7709 u30 30) u94 94) u104 104),(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,Z2632,Z3799,(R Z7025 u70 70)⟩,⟨(R Z1735 u2 2),Z2829,Z5490,(R (R (R Z7177 u30 30) u74 74) u94 94)⟩⟩,⟨⟨⟨Z634,(R Z7374 u104 104),Z634,Z634⟩,(R (R (R Z2167 u74 74) u98 98) u108 108),(R u121 Z3132 121),Z6590⟩,⟨⟨Z993,(R (R Z7527 u82 82) u98 98),Z993,Z993⟩,Z2431,Z3517,(R (R (R Z6951 u70 70) u82 82) u104 104)⟩,⟨⟨(R u91 Z1388 91),(R (R Z7743 u98 98) u104 104),(R u91 Z1388 91),(R u91 Z1388 91)⟩,Z2666,Z3864,(R (R Z7045 u74 74) u104 104)⟩,⟨(R u44 Z1823 44),Z2866,Z5780,(R (R Z7206 u74 74) u82 82)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R (R (R Z7247 u30 30) u74 74) u94 94),(R u1 Z17 1),(R u1 Z17 1)⟩,(R u101 Z1896 101),Z2900,(R Z6056 u70 70)⟩,⟨⟨Z724,Z7431,Z724,Z724⟩,(R u44 Z2242 44),Z3263,(R Z6900 u70 70)⟩,⟨⟨(R (R (R Z1144 u70 70) u82 82) u85 85),(R (R Z7642 u30 30) u94 94),(R (R (R Z1144 u70 70) u82 82) u85 85),(R (R (R Z1144 u70 70) u82 82) u85 85)⟩,Z2464,Z3644,(R (R (R Z6987 u30 30) u70 70) u94 94)⟩,⟨⟨(R u27 Z1571 27),(R Z7814 u104 104),(R u27 Z1571 27),(R u27 Z1571 27)⟩,Z2753,Z5093,Z7115⟩⟩,⟨⟨⟨(R (R Z350 u69 69) u72 72),(R Z7287 u74 74),(R (R Z350 u69 69) u72 72),(R (R Z350 u69 69) u72 72)⟩,(R u37 Z1959 37),(R u121 Z2940 121),(R (R Z6128 u30 30) u94 94)⟩,⟨⟨Z776,Z7458,Z776,Z776⟩,(R u101 Z2311 101),Z3339,(R (R Z6918 u70 70) u82 82)⟩,⟨⟨(R Z1200 u85 85),(R (R (R Z7693 u30 30) u94 94) u98 98),(R Z1200 u85 85),(R Z1200 u85 85)⟩,Z2568,Z3726,(R Z7005 u70 70)⟩,⟨Z1650,Z2800,Z5174,Z7143⟩⟩,⟨⟨⟨(R Z485 u2 2),Z7341,(R Z485 u2 2),(R Z485 u2 2)⟩,(R u8 Z2021 8),(R u57 (R u27 Z3015 27) 57),(R Z6462 u104 104)⟩,⟨⟨(R u21 (R u1 Z849 1) 21),(R Z7506 u82 82),(R u21 (R u1 Z849 1) 21),(R u21 (R u1 Z849 1) 21)⟩,Z2383,Z3443,(R Z6937 u70 70)⟩,⟨⟨Z1327,(R (R Z7720 u30 30) u94 94),Z1327,Z1327⟩,Z2646,Z3816,(R Z7029 u70 70)⟩,⟨Z1786,Z2839,Z5753,(R (R Z7188 u74 74) u82 82)⟩⟩,⟨⟨⟨(R (R Z666 u69 69) u73 73),Z7396,(R (R Z666 u69 69) u73 73),(R (R Z666 u69 69) u73 73)⟩,(R u44 Z2177 44),(R u121 Z3149 121),Z6678⟩,⟨⟨(R u21 (R Z1065 u5 5) 21),(R (R Z7543 u82 82) u104 104),(R u21 (R Z1065 u5 5) 21),(R u21 (R Z1065 u5 5) 21)⟩,(R u44 Z2436 44),Z3524,(R (R Z6956 u70 70) u82 82)⟩,⟨⟨(R u27 Z1398 27),(R Z7755 u98 98),(R u27 Z1398 27),(R u27 Z1398 27)⟩,Z2676,Z3881,(R (R Z7057 u30 30) u94 94)⟩,⟨Z1830,Z2870,Z5799,(R (R Z7213 u74 74) u82 82)⟩⟩⟩,⟨⟨⟨⟨(R Z113 u4 4),(R (R Z7252 u74 74) u98 98),(R Z113 u4 4),(R Z113 u4 4)⟩,(R u37 Z1906 37),(R Z2911 u104 104),(R (R Z6064 u70 70) u98 98)⟩,⟨⟨Z752,(R (R (R Z7436 u30 30) u94 94) u104 104),Z752,Z752⟩,(R u44 Z2248 44),Z3303,(R (R Z6905 u70 70) u74 74)⟩,⟨⟨Z1148,(R Z7652 u104 104),Z1148,Z1148⟩,(R (R Z2482 u104 104) u108 108),Z3661,(R (R (R Z6991 u30 30) u70 70) u94 94)⟩,⟨⟨(R u91 Z1590 91),Z7848,(R u91 Z1590 91),(R u91 Z1590 91)⟩,Z2775,Z5117,(R (R (R Z7120 u30 30) u94 94) u104 104)⟩⟩,⟨⟨⟨(R u8 Z362 8),(R Z7293 u82 82),(R u8 Z362 8),(R u8 Z362 8)⟩,(R u37 Z1969 37),(R u121 Z2944 121),(R (R Z6202 u74 74) u104 104)⟩,⟨⟨Z806,(R Z7465 u104 104),Z806,Z806⟩,Z2350,Z3373,(R Z6923 u70 70)⟩,⟨⟨(R u8 Z1220 8),(R (R (R Z7697 u30 30) u94 94) u104 104),(R u8 Z1220 8),(R u8 Z1220 8)⟩,(R (R Z2592 u82 82) u98 98),Z3743,(R (R Z7010 u70 70) u104 104)⟩,⟨(R Z1655 u94 94),Z2804,Z5274,(R Z7149 u104 104)⟩⟩,⟨⟨⟨(R u91 Z557 91),(R (R Z7351 u30 30) u94 94),(R u91 Z557 91),(R u91 Z557 91)⟩,(R u121 Z2093 121),(R u121 (R u91 Z3041 91) 121),(R (R (R Z6501 u30 30) u94 94) u104 104)⟩,⟨⟨Z898,(R (R (R (R Z7514 u30 30) u82 82) u94 94) u104 104),Z898,Z898⟩,Z2403,Z3449,(R Z6942 u70 70)⟩,⟨⟨(R u27 Z1377 27),(R (R Z7726 u30 30) u94 94),(R u27 Z1377 27),(R u27 Z1377 27)⟩,Z2652,Z3822,(R Z7033 u70 70)⟩,⟨(R (R Z1813 u67 67) u97 97),Z2857,Z5761,(R (R Z7194 u74 74) u104 104)⟩⟩,⟨⟨⟨Z671,(R (R Z7401 u82 82) u98 98),Z671,Z671⟩,(R Z2221 u108 108),Z3175,(R Z6886 u70 70)⟩,⟨⟨Z1095,(R Z7555 u82 82),Z1095,Z1095⟩,(R u44 Z2440 44),Z3596,(R (R Z6972 u70 70) u98 98)⟩,⟨⟨(R u91 Z1430 91),(R Z7764 u98 98),(R u91 Z1430 91),(R u91 Z1430 91)⟩,(R Z2696 u84 84),Z4539,(R Z7072 u98 98)⟩,⟨(R (R (R Z1865 u98 98) u104 104) u108 108),Z2874,Z5822,(R Z7229 u74 74)⟩⟩⟩,⟨⟨⟨⟨(R (R Z272 u2 2) u5 5),(R Z7263 u74 74),(R (R Z272 u2 2) u5 5),(R (R Z272 u2 2) u5 5)⟩,(R u37 Z1910 37),(R u121 Z2932 121),(R (R Z6072 u70 70) u104 104)⟩,⟨⟨Z757,(R (R Z7441 u30 30) u94 94),Z757,Z757⟩,(R u37 Z2281 37),Z3314,(R (R (R Z6909 u70 70) u74 74) u104 104)⟩,⟨⟨(R u21 Z1164 21),(R Z7663 u104 104),(R u21 Z1164 21),(R u21 Z1164 21)⟩,Z2511,Z3668,(R (R Z6996 u70 70) u98 98)⟩,⟨(R u91 Z1598 91),Z2779,Z5148,(R (R Z7125 u30 30) u94 94)⟩⟩,⟨⟨⟨(R u8 Z369 8),(R (R (R Z7309 u30 30) u82 82) u94 94),(R u8 Z369 8),(R u8 Z369 8)⟩,(R u37 Z1973 37),(R u121 Z2973 121),(R Z6222 u74 74)⟩,⟨⟨Z815,Z7480,Z815,Z815⟩,Z2361,Z3380,(R Z6928 u70 70)⟩,⟨⟨(R (R Z1250 u72 72) u84 84),(R (R Z7704 u30 30) u94 94),(R (R Z1250 u72 72) u84 84),(R (R Z1250 u72 72) u84 84)⟩,Z2621,Z3752,(R (R Z7014 u70 70) u104 104)⟩,⟨(R u37 (R u1 Z1678 1) 37),Z2808,(R Z5379 u84 84),Z7163⟩⟩,⟨⟨⟨(R u68 Z596 68),(R Z7357 u98 98),(R u68 Z596 68),(R u68 Z596 68)⟩,(R u44 Z2130 44),Z3096,(R (R Z6510 u30 30) u94 94)⟩,⟨⟨(R u27 Z944 27),(R (R (R Z7521 u30 30) u82 82) u94 94),(R u27 Z944 27),(R u27 Z944 27)⟩,Z2415,Z3496,(R (R Z6947 u70 70) u82 82)⟩,⟨⟨(R u91 Z1381 91),(R (R Z7733 u98 98) u104 104),(R u91 Z1381 91),(R u91 Z1381 91)⟩,Z2659,Z3835,(R Z7038 u74 74)⟩,⟨Z1818,Z2862,Z5770,(R Z7200 u74 74)⟩⟩,⟨⟨⟨Z680,(R Z7407 u82 82),Z680,Z680⟩,(R u44 Z2229 44),(R Z3210 u94 94),(R (R Z6891 u70 70) u98 98)⟩,⟨⟨(R u21 Z1101 21),(R Z7563 u82 82),(R u21 Z1101 21),(R u21 Z1101 21)⟩,Z2444,Z3620,(R Z6977 u70 70)⟩,⟨⟨(R Z1470 u30 30),(R Z7774 u104 104),(R Z1470 u30 30),(R Z1470 u30 30)⟩,Z2700,Z5022,(R (R Z7087 u82 82) u104 104)⟩,⟨(R u37 Z1879 37),Z2879,Z5870,(R Z7236 u74 74)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),(R (R (R Z7244 u30 30) u74 74) u94 94),(R u1 Z11 1),(R u1 Z11 1)⟩,(R u101 Z1891 101),Z2894,(R Z6042 u70 70)⟩,⟨⟨(R (R (R Z718 u70 70) u74 74) u94 94),(R Z7424 u98 98),(R (R (R Z718 u70 70) u74 74) u94 94),(R (R (R Z718 u70 70) u74 74) u94 94)⟩,(R u44 Z2236 44),Z3258,(R Z6897 u70 70)⟩,⟨⟨Z1111,(R (R Z7637 u30 30) u94 94),Z1111,Z1111⟩,(R u44 Z2452 44),Z3639,(R (R (R Z6983 u30 30) u70 70) u94 94)⟩,⟨⟨(R u27 Z1559 27),(R Z7810 u104 104),(R u27 Z1559 27),(R u27 Z1559 27)⟩,(R u101 Z2729 101),(R Z5073 u84 84),Z7109⟩⟩,⟨⟨⟨(R (R (R Z347 u67 67) u69 69) u72 72),(R Z7280 u74 74),(R (R (R Z347 u67 67) u69 69) u72 72),(R (R (R Z347 u67 67) u69 69) u72 72)⟩,(R u101 Z1939 101),(R u121 Z2937 121),Z6122⟩,⟨⟨Z765,(R Z7448 u98 98),Z765,Z765⟩,(R u101 Z2304 101),Z3325,(R (R Z6915 u70 70) u74 74)⟩,⟨⟨Z1184,(R (R (R (R Z7689 u30 30) u94 94) u98 98) u104 104),Z1184,Z1184⟩,Z2554,Z3692,(R (R Z7001 u70 70) u104 104)⟩,⟨Z1641,Z2792,Z5157,(R Z7133 u98 98)⟩⟩,⟨⟨⟨Z478,(R (R Z7332 u30 30) u94 94),Z478,Z478⟩,(R u101 Z1998 101),(R u121 Z2981 121),(R Z6386 u82 82)⟩,⟨⟨(R Z828 u72 72),(R (R Z7502 u82 82) u98 98),(R Z828 u72 72),(R Z828 u72 72)⟩,Z2379,Z3415,(R Z6934 u70 70)⟩,⟨⟨(R u121 (R u91 Z1284 91) 121),(R (R (R Z7710 u30 30) u94 94) u104 104),(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,Z2641,Z3810,(R Z7026 u70 70)⟩,⟨(R Z1736 u2 2),Z2830,Z5495,(R (R Z7178 u74 74) u98 98)⟩⟩,⟨⟨⟨Z637,Z7390,Z637,Z637⟩,(R (R (R Z2169 u74 74) u98 98) u108 108),(R u121 Z3138 121),(R Z6606 u104 104)⟩,⟨⟨Z1002,(R (R Z7531 u82 82) u104 104),Z1002,Z1002⟩,Z2432,Z3519,(R (R Z6953 u70 70) u82 82)⟩,⟨⟨(R u91 Z1390 91),(R (R Z7744 u98 98) u104 104),(R u91 Z1390 91),(R u91 Z1390 91)⟩,Z2668,Z3866,(R Z7048 u74 74)⟩,⟨Z1824,Z2867,Z5783,(R (R (R Z7207 u74 74) u82 82) u104 104)⟩⟩⟩,⟨⟨⟨⟨(R (R (R u1 Z18 1) u2 2) u5 5),(R (R Z7248 u74 74) u98 98),(R (R (R u1 Z18 1) u2 2) u5 5),(R (R (R u1 Z18 1) u2 2) u5 5)⟩,(R u101 Z1901 101),Z2903,(R (R (R Z6058 u30 30) u70 70) u94 94)⟩,⟨⟨Z728,Z7432,Z728,Z728⟩,(R u44 Z2243 44),Z3264,(R (R Z6901 u70 70) u74 74)⟩,⟨⟨(R (R (R Z1145 u70 70) u85 85) u94 94),(R Z7643 u98 98),(R (R (R Z1145 u70 70) u85 85) u94 94),(R (R (R Z1145 u70 70) u85 85) u94 94)⟩,Z2465,Z3645,(R (R (R Z6988 u30 30) u70 70) u94 94)⟩,⟨⟨(R u91 Z1580 91),(R Z7815 u104 104),(R u91 Z1580 91),(R u91 Z1580 91)⟩,Z2758,Z5098,Z7116⟩⟩,⟨⟨⟨(R u8 Z355 8),(R Z7290 u74 74),(R u8 Z355 8),(R u8 Z355 8)⟩,(R u37 Z1960 37),(R u121 Z2941 121),(R Z6138 u104 104)⟩,⟨⟨Z777,(R Z7462 u104 104),Z777,Z777⟩,(R u101 Z2317 101),Z3340,(R Z6920 u70 70)⟩,⟨⟨Z1201,(R (R (R Z7694 u30 30) u94 94) u98 98),Z1201,Z1201⟩,Z2578,Z3727,(R Z7006 u70 70)⟩,⟨Z1651,Z2801,Z5175,(R Z7146 u104 104)⟩⟩,⟨⟨⟨Z512,(R (R (R Z7343 u30 30) u94 94) u98 98),Z512,Z512⟩,(R u8 Z2030 8),(R u121 (R u91 Z3029 91) 121),(R Z6464 u104 104)⟩,⟨⟨Z888,(R Z7507 u82 82),Z888,Z888⟩,Z2385,Z3445,(R (R Z6938 u70 70) u104 104)⟩,⟨⟨(R (R (R Z1354 u74 74) u82 82) u94 94),(R (R Z7721 u30 30) u94 94),(R (R (R Z1354 u74 74) u82 82) u94 94),(R (R (R Z1354 u74 74) u82 82) u94 94)⟩,Z2647,Z3817,(R Z7030 u70 70)⟩,⟨Z1787,Z2850,Z5755,(R (R (R Z7191 u30 30) u74 74) u94 94)⟩⟩,⟨⟨⟨(R Z668 u69 69),Z7397,(R Z668 u69 69),(R Z668 u69 69)⟩,(R Z2217 u108 108),Z3158,Z6694⟩,⟨⟨(R u21 (R Z1066 u5 5) 21),(R (R Z7544 u82 82) u104 104),(R u21 (R Z1066 u5 5) 21),(R u21 (R Z1066 u5 5) 21)⟩,Z2437,Z3525,(R (R Z6957 u70 70) u82 82)⟩,⟨⟨(R u27 Z1399 27),(R Z7759 u98 98),(R u27 Z1399 27),(R u27 Z1399 27)⟩,Z2681,Z4123,(R Z7060 u104 104)⟩,⟨(R u44 Z1832 44),Z2871,Z5812,(R (R Z7214 u74 74) u82 82)⟩⟩⟩,⟨⟨⟨⟨(R u68 (R u66 Z182 66) 68),(R (R Z7253 u74 74) u98 98),(R u68 (R u66 Z182 66) 68),(R u68 (R u66 Z182 66) 68)⟩,(R u37 Z1907 37),(R u57 Z2929 57),(R (R Z6069 u70 70) u104 104)⟩,⟨⟨Z753,(R (R Z7438 u30 30) u94 94),Z753,Z753⟩,(R u44 Z2249 44),Z3306,(R (R (R (R Z6906 u30 30) u70 70) u74 74) u94 94)⟩,⟨⟨(R u21 Z1151 21),Z7655,(R u21 Z1151 21),(R u21 Z1151 21)⟩,(R (R Z2483 u104 104) u108 108),Z3663,(R (R Z6992 u70 70) u98 98)⟩,⟨(R u91 Z1592 91),Z2776,Z5118,(R (R Z7122 u30 30) u94 94)⟩⟩,⟨⟨⟨(R u8 Z363 8),(R (R Z7296 u30 30) u94 94),(R u8 Z363 8),(R u8 Z363 8)⟩,(R u37 Z1970 37),(R u121 Z2945 121),(R Z6210 u74 74)⟩,⟨⟨Z809,(R Z7466 u104 104),Z809,Z809⟩,Z2351,Z3375,(R (R Z6924 u70 70) u104 104)⟩,⟨⟨Z1229,(R (R Z7700 u30 30) u94 94),Z1229,Z1229⟩,(R (R Z2593 u82 82) u98 98),Z3746,(R (R Z7011 u70 70) u104 104)⟩,⟨(R u37 (R u1 Z1666 1) 37),Z2805,(R Z5376 u84 84),(R Z7150 u104 104)⟩⟩,⟨⟨⟨(R (R Z560 u67 67) u73 73),(R (R Z7352 u30 30) u94 94),(R (R Z560 u67 67) u73 73),(R (R Z560 u67 67) u73 73)⟩,(R u121 Z2102 121),Z3052,(R (R (R Z6502 u30 30) u94 94) u104 104)⟩,⟨⟨(R Z906 u2 2),(R (R (R Z7518 u30 30) u82 82) u94 94),(R Z906 u2 2),(R Z906 u2 2)⟩,Z2404,Z3472,(R Z6943 u70 70)⟩,⟨⟨(R u91 Z1378 91),(R (R Z7728 u30 30) u94 94),(R u91 Z1378 91),(R u91 Z1378 91)⟩,Z2653,Z3823,(R Z7034 u70 70)⟩,⟨(R (R Z1814 u67 67) u97 97),Z2859,Z5762,(R Z7197 u74 74)⟩⟩,⟨⟨⟨Z672,(R (R Z7403 u82 82) u104 104),Z672,Z672⟩,(R u44 Z2224 44),Z3198,(R (R Z6887 u70 70) u82 82)⟩,⟨⟨(R u21 Z1096 21),(R Z7559 u82 82),(R u21 Z1096 21),(R u21 Z1096 21)⟩,(R u44 Z2441 44),Z3613,(R Z6973 u70 70)⟩,⟨⟨(R Z1446 u84 84),(R Z7770 u104 104),(R Z1446 u84 84),(R Z1446 u84 84)⟩,(R Z2697 u84 84),Z4607,(R Z7074 u104 104)⟩,⟨(R u37 Z1873 37),Z2875,Z5829,(R (R Z7230 u74 74) u104 104)⟩⟩⟩,⟨⟨⟨⟨Z300,(R (R Z7267 u74 74) u104 104),Z300,Z300⟩,(R u37 Z1911 37),(R u121 Z2933 121),(R Z6082 u70 70)⟩,⟨⟨Z758,(R (R Z7442 u30 30) u94 94),Z758,Z758⟩,(R u37 Z2285 37),Z3315,(R (R Z6911 u70 70) u74 74)⟩,⟨⟨Z1180,(R Z7664 u104 104),Z1180,Z1180⟩,(R u121 Z2516 121),Z3670,(R (R Z6997 u70 70) u98 98)⟩,⟨Z1606,Z2781,Z5149,(R (R Z7126 u30 30) u94 94)⟩⟩,⟨⟨⟨(R u8 Z373 8),(R (R Z7310 u82 82) u98 98),(R u8 Z373 8),(R u8 Z373 8)⟩,(R u37 Z1974 37),(R u121 Z2974 121),Z6278⟩,⟨⟨Z816,Z7483,Z816,Z816⟩,Z2371,Z3382,(R Z6929 u70 70)⟩,⟨⟨(R (R Z1252 u72 72) u84 84),(R (R (R Z7706 u30 30) u94 94) u104 104),(R (R Z1252 u72 72) u84 84),(R (R Z1252 u72 72) u84 84)⟩,Z2626,Z3754,(R (R Z7015 u70 70) u104 104)⟩,⟨Z1726,Z2811,(R Z5409 u84 84),Z7165⟩⟩,⟨⟨⟨(R u68 Z608 68),(R Z7358 u98 98),(R u68 Z608 68),(R u68 Z608 68)⟩,(R u44 Z2132 44),(R Z3101 u108 108),(R (R Z6512 u30 30) u94 94)⟩,⟨⟨(R u27 Z945 27),(R (R Z7522 u82 82) u98 98),(R u27 Z945 27),(R u27 Z945 27)⟩,Z2421,Z3508,(R (R (R (R Z6948 u30 30) u70 70) u82 82) u94 94)⟩,⟨⟨(R u91 Z1382 91),(R Z7736 u98 98),(R u91 Z1382 91),(R u91 Z1382 91)⟩,Z2662,Z3841,(R (R Z7039 u74 74) u82 82)⟩,⟨Z1819,Z2863,Z5774,(R (R Z7203 u74 74) u82 82)⟩⟩,⟨⟨⟨Z682,(R Z7408 u82 82),Z682,Z682⟩,(R u44 Z2230 44),Z3211,(R Z6892 u70 70)⟩,⟨⟨(R u21 Z1102 21),(R Z7566 u82 82),(R u21 Z1102 21),(R u21 Z1102 21)⟩,(R u44 Z2446 44),Z3632,(R Z6978 u70 70)⟩,⟨⟨Z1489,Z7789,Z1489,Z1489⟩,(R u37 Z2703 37),Z5026,(R Z7089 u82 82)⟩,⟨(R u37 Z1880 37),Z2886,(R Z6030 u70 70),(R (R (R (R Z7238 u30 30) u74 74) u94 94) u98 98)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),(R (R (R Z7245 u30 30) u74 74) u94 94),(R u1 Z15 1),(R u1 Z15 1)⟩,(R u101 Z1892 101),Z2896,(R Z6044 u70 70)⟩,⟨⟨(R (R (R Z722 u70 70) u74 74) u94 94),(R Z7426 u104 104),(R (R (R Z722 u70 70) u74 74) u94 94),(R (R (R Z722 u70 70) u74 74) u94 94)⟩,(R u44 Z2239 44),Z3259,(R Z6898 u70 70)⟩,⟨⟨Z1114,(R (R Z7638 u30 30) u94 94),Z1114,Z1114⟩,(R u44 Z2453 44),Z3641,(R (R (R (R Z6984 u30 30) u70 70) u94 94) u104 104)⟩,⟨⟨(R u27 Z1564 27),(R Z7812 u104 104),(R u27 Z1564 27),(R u27 Z1564 27)⟩,(R u101 Z2732 101),(R Z5078 u84 84),(R Z7110 u104 104)⟩⟩,⟨⟨⟨(R (R (R Z348 u67 67) u69 69) u72 72),(R Z7284 u74 74),(R (R (R Z348 u67 67) u69 69) u72 72),(R (R (R Z348 u67 67) u69 69) u72 72)⟩,(R (R (R Z1957 u70 70) u98 98) u104 104),(R u121 Z2938 121),Z6124⟩,⟨⟨Z768,(R Z7449 u98 98),Z768,Z768⟩,(R u101 Z2307 101),Z3326,(R (R Z6916 u70 70) u74 74)⟩,⟨⟨Z1193,(R (R (R Z7691 u30 30) u94 94) u98 98),Z1193,Z1193⟩,Z2557,Z3694,(R Z7003 u70 70)⟩,⟨Z1642,Z2797,Z5159,(R Z7135 u98 98)⟩⟩,⟨⟨⟨(R Z481 u2 2),Z7334,(R Z481 u2 2),(R Z481 u2 2)⟩,(R u101 Z1999 101),(R u57 (R u27 Z3003 27) 57),(R Z6388 u82 82)⟩,⟨⟨(R Z829 u72 72),(R Z7503 u82 82),(R Z829 u72 72),(R Z829 u72 72)⟩,Z2380,Z3417,(R (R (R Z6935 u30 30) u70 70) u94 94)⟩,⟨⟨(R u121 (R u91 Z1293 91) 121),(R (R (R Z7711 u30 30) u94 94) u104 104),(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,Z2642,Z3811,(R Z7027 u70 70)⟩,⟨(R Z1737 u2 2),Z2832,Z5497,(R (R Z7180 u74 74) u104 104)⟩⟩,⟨⟨⟨(R Z640 u5 5),Z7392,(R Z640 u5 5),(R Z640 u5 5)⟩,Z2170,(R u121 Z3142 121),Z6674⟩,⟨⟨Z1004,(R (R Z7541 u82 82) u104 104),Z1004,Z1004⟩,Z2434,Z3521,(R (R Z6954 u70 70) u82 82)⟩,⟨⟨(R u91 Z1393 91),(R (R Z7745 u98 98) u104 104),(R u91 Z1393 91),(R u91 Z1393 91)⟩,Z2670,Z3868,(R Z7051 u74 74)⟩,⟨(R u44 Z1826 44),Z2868,Z5789,(R (R Z7209 u74 74) u82 82)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z101 1),(R (R (R Z7249 u74 74) u98 98) u104 104),(R u1 Z101 1),(R u1 Z101 1)⟩,(R u101 (R (R Z1904 u69 69) u97 97) 101),(R Z2908 u104 104),(R (R (R Z6060 u30 30) u70 70) u94 94)⟩,⟨⟨Z739,(R (R (R Z7434 u30 30) u94 94) u98 98),Z739,Z739⟩,(R u44 Z2244 44),Z3265,(R (R Z6902 u70 70) u74 74)⟩,⟨⟨(R (R (R (R Z1146 u70 70) u82 82) u85 85) u94 94),(R (R Z7644 u98 98) u104 104),(R (R (R (R Z1146 u70 70) u82 82) u85 85) u94 94),(R (R (R (R Z1146 u70 70) u82 82) u85 85) u94 94)⟩,Z2471,Z3647,(R (R (R Z6989 u30 30) u70 70) u94 94)⟩,⟨⟨(R u91 Z1585 91),Z7836,(R u91 Z1585 91),(R u91 Z1585 91)⟩,Z2764,Z5105,(R (R (R Z7118 u30 30) u94 94) u98 98)⟩⟩,⟨⟨⟨(R u8 Z356 8),(R Z7291 u74 74),(R u8 Z356 8),(R u8 Z356 8)⟩,(R u37 Z1961 37),(R u121 Z2942 121),(R Z6140 u104 104)⟩,⟨⟨Z800,(R Z7463 u104 104),Z800,Z800⟩,Z2329,Z3341,(R (R (R Z6921 u30 30) u70 70) u94 94)⟩,⟨⟨Z1206,(R (R (R Z7695 u30 30) u94 94) u98 98),Z1206,Z1206⟩,(R (R Z2590 u82 82) u98 98),Z3729,(R Z7007 u70 70)⟩,⟨Z1652,Z2802,Z5176,(R Z7147 u104 104)⟩⟩,⟨⟨⟨(R u91 Z544 91),(R (R (R Z7345 u30 30) u94 94) u104 104),(R u91 Z544 91),(R u91 Z544 91)⟩,(R u8 Z2031 8),(R u121 (R u91 Z3038 91) 121),(R (R (R Z6494 u30 30) u94 94) u98 98)⟩,⟨⟨Z894,(R Z7509 u82 82),Z894,Z894⟩,Z2394,Z3446,(R Z6940 u70 70)⟩,⟨⟨(R (R Z1357 u74 74) u82 82),(R (R Z7724 u30 30) u94 94),(R (R Z1357 u74 74) u82 82),(R (R Z1357 u74 74) u82 82)⟩,Z2649,Z3818,(R Z7031 u70 70)⟩,⟨Z1788,Z2853,Z5756,(R (R Z7192 u74 74) u98 98)⟩⟩,⟨⟨⟨(R (R Z669 u69 69) u73 73),(R Z7399 u82 82),(R (R Z669 u69 69) u73 73),(R (R Z669 u69 69) u73 73)⟩,(R Z2219 u108 108),Z3166,Z6696⟩,⟨⟨(R u21 (R Z1067 u5 5) 21),(R (R Z7545 u82 82) u104 104),(R u21 (R Z1067 u5 5) 21),(R u21 (R Z1067 u5 5) 21)⟩,Z2438,Z3572,(R (R Z6958 u70 70) u82 82)⟩,⟨⟨(R u91 Z1426 91),(R Z7761 u98 98),(R u91 Z1426 91),(R u91 Z1426 91)⟩,Z2687,Z4147,Z7070⟩,⟨(R u44 Z1835 44),Z2872,Z5819,(R (R (R Z7227 u30 30) u74 74) u94 94)⟩⟩⟩,⟨⟨⟨⟨(R (R (R u68 (R Z192 u67 67) 68) u72 72) u84 84),(R (R Z7257 u74 74) u104 104),(R (R (R u68 (R Z192 u67 67) 68) u72 72) u84 84),(R (R (R u68 (R Z192 u67 67) 68) u72 72) u84 84)⟩,(R u37 Z1908 37),(R u121 Z2930 121),(R (R Z6070 u70 70) u104 104)⟩,⟨⟨Z754,(R (R Z7439 u30 30) u94 94),Z754,Z754⟩,Z2276,Z3311,(R (R (R Z6907 u70 70) u74 74) u98 98)⟩,⟨⟨(R u21 Z1152 21),(R Z7661 u104 104),(R u21 Z1152 21),(R u21 Z1152 21)⟩,(R (R Z2486 u104 104) u108 108),Z3665,(R (R (R Z6993 u70 70) u98 98) u104 104)⟩,⟨(R u91 Z1596 91),Z2777,Z5135,(R (R Z7123 u30 30) u94 94)⟩⟩,⟨⟨⟨(R u8 Z367 8),(R Z7297 u98 98),(R u8 Z367 8),(R u8 Z367 8)⟩,(R u37 Z1971 37),(R u57 Z2950 57),(R Z6218 u74 74)⟩,⟨⟨Z810,Z7474,Z810,Z810⟩,Z2355,Z3376,(R Z6926 u70 70)⟩,⟨⟨Z1231,(R (R Z7701 u30 30) u94 94),Z1231,Z1231⟩,Z2594,Z3749,(R (R Z7012 u70 70) u104 104)⟩,⟨(R u37 (R u1 Z1672 1) 37),Z2806,(R Z5377 u84 84),(R Z7151 u104 104)⟩⟩,⟨⟨⟨Z565,(R Z7353 u98 98),Z565,Z565⟩,Z2117,(R u44 Z3069 44),(R (R (R Z6503 u30 30) u94 94) u104 104)⟩,⟨⟨(R Z908 u2 2),(R (R (R Z7519 u30 30) u82 82) u94 94),(R Z908 u2 2),(R Z908 u2 2)⟩,Z2406,Z3491,(R Z6944 u70 70)⟩,⟨⟨(R u91 Z1379 91),(R (R Z7730 u30 30) u94 94),(R u91 Z1379 91),(R u91 Z1379 91)⟩,Z2654,Z3824,(R Z7035 u70 70)⟩,⟨(R (R Z1815 u67 67) u97 97),Z2860,Z5763,(R Z7198 u74 74)⟩⟩,⟨⟨⟨Z676,(R Z7405 u82 82),Z676,Z676⟩,(R u44 Z2226 44),Z3201,(R Z6889 u70 70)⟩,⟨⟨(R u21 Z1098 21),(R Z7560 u82 82),(R u21 Z1098 21),(R u21 Z1098 21)⟩,(R u44 Z2442 44),Z3616,(R (R Z6974 u70 70) u104 104)⟩,⟨⟨Z1447,(R Z7771 u104 104),Z1447,Z1447⟩,(R Z2698 u84 84),Z5001,(R Z7083 u82 82)⟩,⟨(R u37 Z1875 37),Z2876,Z5834,(R Z7232 u74 74)⟩⟩⟩,⟨⟨⟨⟨(R u8 Z308 8),(R (R Z7268 u74 74) u104 104),(R u8 Z308 8),(R u8 Z308 8)⟩,(R u37 Z1912 37),(R u121 Z2934 121),(R Z6084 u70 70)⟩,⟨⟨Z759,(R (R Z7443 u30 30) u94 94),Z759,Z759⟩,(R u37 Z2287 37),Z3316,(R (R Z6912 u70 70) u74 74)⟩,⟨⟨Z1181,Z7675,Z1181,Z1181⟩,(R u121 Z2525 121),Z3689,(R (R Z6998 u70 70) u98 98)⟩,⟨(R Z1630 u30 30),Z2786,Z5150,(R (R Z7127 u30 30) u94 94)⟩⟩,⟨⟨⟨(R u1 Z411 1),(R (R Z7312 u82 82) u104 104),(R u1 Z411 1),(R u1 Z411 1)⟩,(R u101 Z1995 101),(R u121 Z2975 121),Z6280⟩,⟨⟨(R Z824 u72 72),Z7484,(R Z824 u72 72),(R Z824 u72 72)⟩,Z2376,Z3384,(R Z6930 u70 70)⟩,⟨⟨(R (R Z1253 u72 72) u84 84),(R (R (R Z7707 u30 30) u94 94) u104 104),(R (R Z1253 u72 72) u84 84),(R (R Z1253 u72 72) u84 84)⟩,Z2627,Z3756,(R Z7022 u70 70)⟩,⟨Z1733,Z2817,(R Z5414 u84 84),(R (R Z7174 u74 74) u82 82)⟩⟩,⟨⟨⟨(R (R Z614 u74 74) u108 108),(R Z7362 u104 104),(R (R Z614 u74 74) u108 108),(R (R Z614 u74 74) u108 108)⟩,Z2135,(R Z3102 u108 108),(R (R Z6526 u30 30) u94 94)⟩,⟨⟨(R u91 Z980 91),(R (R (R Z7523 u82 82) u98 98) u104 104),(R u91 Z980 91),(R u91 Z980 91)⟩,Z2429,Z3510,(R (R (R Z6949 u70 70) u82 82) u98 98)⟩,⟨⟨(R u91 Z1384 91),(R Z7737 u98 98),(R u91 Z1384 91),(R u91 Z1384 91)⟩,Z2664,Z3854,(R Z7041 u74 74)⟩,⟨(R u44 Z1820 44),Z2864,Z5776,(R (R (R (R Z7204 u30 30) u74 74) u82 82) u94 94)⟩⟩,⟨⟨⟨Z684,(R Z7409 u82 82),Z684,Z684⟩,(R u44 Z2233 44),Z3219,(R (R Z6893 u70 70) u104 104)⟩,⟨⟨(R u21 Z1105 21),(R (R (R Z7633 u30 30) u94 94) u98 98),(R u21 Z1105 21),(R u21 Z1105 21)⟩,(R u44 Z2447 44),Z3633,(R Z6979 u70 70)⟩,⟨⟨(R (R Z1494 u85 85) u94 94),(R Z7803 u104 104),(R (R Z1494 u85 85) u94 94),(R (R Z1494 u85 85) u94 94)⟩,(R u37 (R u21 Z2710 21) 37),Z5029,(R Z7090 u82 82)⟩,⟨(R u37 Z1885 37),Z2887,(R Z6032 u70 70),(R (R (R (R Z7240 u30 30) u74 74) u94 94) u104 104)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p18329 ok18329)
