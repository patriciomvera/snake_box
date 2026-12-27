import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H3_R1_H3_R1_H4_R1_H2_R1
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
private def s41308 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3326245) (lf 9445732872617296904260) (lf 57349)) (node (lf 7449600047) (lf 1117018065000661092) (lf 7449600047) (lf 7449600047)) (node (lf 7852499029) (lf 16576307208) (lf 7852499029) (lf 7852499029)) (node (lf 62129856897071) (lf 891816085010481160) (lf 62129856897071) (lf 62129856897071))) (node (node (lf 1269907) (lf 3375461) (lf 1269907) (lf 1269907)) (node (lf 8120705081) (lf 900825489059872796) (lf 8120705081) (lf 8120705081)) (node (lf 139103322218709) (lf 127555362160652) (lf 139103322218709) (lf 139103322218709)) (node (lf 8121131109) (lf 882808885621522444) (lf 8121131109) (lf 8121131109))) (node (node (lf 1810589) (lf 963877532842246168) (lf 1810589) (lf 1810589)) (node (lf 139100905971885) (lf 8855401018067335692328) (lf 139100905971885) (lf 139100905971885)) (node (lf 64328745918533) (lf 990890335318802468) (lf 64328745918533) (lf 64328745918533)) (node (lf 70926889361469) (lf 990899676335603726) (lf 70926889361469) (lf 70926889361469))) (node (node (lf 8412526040113757855906) (lf 878307492533633076) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 12027736550504384708614) (lf 9371900858127027437632) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 132506789404873) (lf 1062970470351863900) (lf 132506789404873) (lf 132506789404873)) (node (lf 70926621089857) (lf 8117450188125295378468) (lf 70926621089857) (lf 70926621089857)))) (node (node (node (lf 1597573) (lf 3506487) (lf 8707908146763358076998) (lf 1597573)) (node (lf 1369155863667130408) (lf 8855148807692109463576) (lf 1369155863667130408) (lf 1369155863667130408)) (node (lf 122609976533143) (lf 98417296834568) (lf 122609976533143) (lf 122609976533143)) (node (lf 9372026984762366017710) (lf 1044943972181000200) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 954862087519273106) (lf 3244397) (lf 954862087519273106) (lf 954862087519273106)) (node (lf 11585104751533025091634) (lf 9150620974244193681436) (lf 11585104751533025091634) (lf 11585104751533025091634)) (node (lf 69825364418591) (lf 135800692178958) (lf 69825364418591) (lf 69825364418591)) (node (lf 16443547861) (lf 999907975236206604) (lf 16443547861) (lf 16443547861))) (node (node (lf 999903581552459926) (lf 1080971123422527516) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 4228243487) (lf 900815594528817196) (lf 4228243487) (lf 4228243487)) (node (lf 134705812644037) (lf 891816085010481203) (lf 134705812644037) (lf 134705812644037)) (node (lf 141304224719069) (lf 1153042459476590606) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 15503581351) (lf 1080971125435793466) (lf 15503581351) (lf 15503581351)) (node (lf 745551) (lf 1144031966519083094) (lf 745551) (lf 745551)) (node (lf 9150666052579048063144) (lf 1071986461069115443) (lf 9150666052579048063144) (lf 9150666052579048063144)) (node (lf 141304224751809) (lf 8560289139485441769508) (lf 141304224751809) (lf 141304224751809)))) (node (node (node (lf 1613957) (lf 3227973) (lf 9445777922907221852254) (lf 1613957)) (node (lf 12685090997) (lf 8265096191712208519192) (lf 12685090997) (lf 12685090997)) (node (lf 1549304248956272724) (lf 135804450734088) (lf 1549304248956272724) (lf 1549304248956272724)) (node (lf 13577380161132323242088) (lf 1071986461069115400) (lf 13577380161132323242088) (lf 13577380161132323242088))) (node (node (lf 1253401) (lf 3506547) (lf 1253401) (lf 1253401)) (node (lf 33539064504365) (lf 9150666011339979096094) (lf 33539064504365) (lf 33539064504365)) (node (lf 8265145767599913156766) (lf 122053777408014) (lf 8265145767599913156766) (lf 8265145767599913156766)) (node (lf 113643749955258445950943288) (lf 1153049056546455564) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 1843393) (lf 878307491728326696) (lf 1843393) (lf 1843393)) (node (lf 11806492703664705601592) (lf 1008916279371497518) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 108203214755541699262988326) (lf 891820490371940420) (lf 108203214755541699262988326) (lf 108203214755541699262988326)) (node (lf 70927023726687) (lf 7231970438291049119770) (lf 70927023726687) (lf 70927023726687))) (node (node (lf 1044936279962468516) (lf 123158725681248) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 7449862223) (lf 8855446078252865290324) (lf 7449862223) (lf 7449862223)) (node (lf 16040943843) (lf 140746078388232) (lf 16040943843) (lf 16040943843)) (node (lf 3326211) (lf 8560181066288524214332) (lf 3326211) (lf 3326211)))) (node (node (node (lf 1188972292462395396) (lf 3162451) (lf 1188972292462395396) (lf 1188972292462395396)) (node (lf 1466535) (lf 8412471988117571960860) (lf 1466535) (lf 1466535)) (node (lf 9224371956933029675162) (lf 140749501890568) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 2056437) (lf 882790193923571724) (lf 2056437) (lf 2056437))) (node (node (lf 981886983818403986) (lf 3359103) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 95509714830349899516968988) (lf 8855274917277769089064) (lf 95509714830349899516968988) (lf 95509714830349899516968988)) (node (lf 1843421) (lf 738675004706947098) (lf 1843421) (lf 1843421)) (node (lf 8523833403) (lf 891802890870751246) (lf 8523833403) (lf 8523833403))) (node (node (lf 88255274414894044227608610) (lf 954870334929666092) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 1459221260487139394) (lf 9298239976024551850036) (lf 1459221260487139394) (lf 1459221260487139394)) (node (lf 57731273498665) (lf 1112519962998456388) (lf 57731273498665) (lf 57731273498665)) (node (lf 70927023841393) (lf 8781641055673546145818) (lf 70927023841393) (lf 70927023841393))) (node (node (lf 7315234853) (lf 1035945575126450262) (lf 7315234853) (lf 7315234853)) (node (lf 1974473) (lf 8855464099248444571744) (lf 1974473) (lf 1974473)) (node (lf 13429788193594314358828) (lf 990876586591076360) (lf 13429788193594314358828) (lf 13429788193594314358828)) (node (lf 3244303) (lf 9445795918614033694780) (lf 3244303) (lf 3244303))))) (node (node (node (node (lf 548869) (lf 3260721) (lf 8781713136357328388164) (lf 548869)) (node (lf 130854635823270) (lf 1117019164512288870) (lf 130854635823270) (lf 130854635823270)) (node (lf 14295916741) (lf 3422650376) (lf 14295916741) (lf 14295916741)) (node (lf 69826438291503) (lf 1062952873400696840) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 12147957907) (lf 3539301) (lf 12147957907) (lf 12147957907)) (node (lf 12953526453) (lf 9150449837458353291292) (lf 12953526453) (lf 12953526453)) (node (lf 1135030266232520916) (lf 129754385448972) (lf 1135030266232520916) (lf 1135030266232520916)) (node (lf 8389566549) (lf 1044938474622779404) (lf 8389566549) (lf 8389566549))) (node (node (lf 17044242358287) (lf 1080971123154092056) (lf 17044242358287) (lf 17044242358287)) (node (lf 9298023808194401697948) (lf 8486511172588747358248) (lf 9298023808194401697948) (lf 9298023808194401697948)) (node (lf 107598382910851810972958756) (lf 999889285216452644) (lf 107598382910851810972958756) (lf 107598382910851810972958756)) (node (lf 114852675792889672658419804) (lf 1071964470836232206) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 8412526040113757855876) (lf 1008913530995081268) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 127008023044231) (lf 9371954901322555981888) (lf 127008023044231) (lf 127008023044231)) (node (lf 128108608430249) (lf 1112519964609069148) (lf 128108608430249) (lf 128108608430249)) (node (lf 116061638501487749844697152) (lf 8781532974780047196196) (lf 116061638501487749844697152) (lf 116061638501487749844697152)))) (node (node (node (lf 1335443) (lf 3440955) (lf 9445795924111591833670) (lf 1335443)) (node (lf 483379) (lf 8486258962213521129496) (lf 483379) (lf 483379)) (node (lf 1108007568553853078) (lf 103366105989128) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 9372022478413690945710) (lf 999920069864292360) (lf 9372022478413690945710) (lf 9372022478413690945710))) (node (node (lf 1237015) (lf 3162479) (lf 1237015) (lf 1237015)) (node (lf 105016045559963) (lf 9298275991627431346204) (lf 105016045559963) (lf 105016045559963)) (node (lf 105785658223678075989245982) (lf 107756703342606) (lf 105785658223678075989245982) (lf 105785658223678075989245982)) (node (lf 991351) (lf 1153030364848504844) (lf 991351) (lf 991351))) (node (node (lf 15100797081) (lf 878294296917508126) (lf 15100797081) (lf 15100797081)) (node (lf 12953575599) (lf 1008916279237279788) (lf 12953575599) (lf 12953575599)) (node (lf 134706081079461) (lf 999902479355985980) (lf 134706081079461) (lf 134706081079461)) (node (lf 141304224522429) (lf 1153043558988234766) (lf 141304224522429) (lf 141304224522429))) (node (node (lf 2751782921) (lf 109964250579008) (lf 2751782921) (lf 2751782921)) (node (lf 12175328519692063621130) (lf 1144037464077221984) (lf 12175328519692063621130) (lf 12175328519692063621130)) (node (lf 9150666052578913616040) (lf 1153052358504087662) (lf 9150666052578913616040) (lf 9150666052578913616040)) (node (lf 141303956119745) (lf 8781695104366632828964) (lf 141303956119745) (lf 141303956119745)))) (node (node (node (lf 1543577607) (lf 3162439) (lf 8781713156148537688168) (lf 1543577607)) (node (lf 134702859460773) (lf 8855446045267516456984) (lf 134702859460773) (lf 134702859460773)) (node (lf 6376104027) (lf 135804584968200) (lf 6376104027) (lf 6376104027)) (node (lf 141303419363561) (lf 90162369511436) (lf 141303419363561) (lf 141303419363561))) (node (node (lf 1515673) (lf 3408249) (lf 1515673) (lf 1515673)) (node (lf 68723570860061) (lf 8412490009113151242280) (lf 68723570860061) (lf 68723570860061)) (node (lf 1843297) (lf 127551335628814) (lf 1843297) (lf 1843297)) (node (lf 141303956185273) (lf 738675003700232206) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 6644080675) (lf 1008913530189774888) (lf 6644080675) (lf 6644080675)) (node (lf 17248559293) (lf 1117002670428586030) (lf 17248559293) (lf 17248559293)) (node (lf 131407277777063) (lf 1112511166905303108) (lf 131407277777063) (lf 131407277777063)) (node (lf 141304358985951) (lf 9445579727140221845530) (lf 141304358985951) (lf 141304358985951))) (node (node (lf 11745468579) (lf 136352865214584) (lf 11745468579) (lf 11745468579)) (node (lf 1827023) (lf 9372026969911710318676) (lf 1827023) (lf 1827023)) (node (lf 2056427) (lf 107756703039496) (lf 2056427) (lf 2056427)) (node (lf 3211529) (lf 8560280145480326545468) (lf 3211529) (lf 3211529)))) (node (node (node (lf 122891) (lf 3178845) (lf 122891) (lf 122891)) (node (lf 2023615) (lf 9297915703657241051164) (lf 2023615) (lf 2023615)) (node (lf 68725718605853) (lf 98417296834572) (lf 68725718605853) (lf 68725718605853)) (node (lf 2056439) (lf 1062934181702746124) (lf 2056439) (lf 2056439))) (node (node (lf 51129237069837) (lf 3473791) (lf 51129237069837) (lf 51129237069837)) (node (lf 139101174472891) (lf 1008916278968844328) (lf 139101174472891) (lf 139101174472891)) (node (lf 6913040483) (lf 1044933530176258074) (lf 6913040483) (lf 6913040483)) (node (lf 16980598971) (lf 1062939679260966926) (lf 16980598971) (lf 16980598971))) (node (node (lf 88255274414894044227608580) (lf 1080971124496269356) (lf 88255274414894044227608580) (lf 88255274414894044227608580)) (node (lf 125908377215173) (lf 8855446063959214129210) (lf 125908377215173) (lf 125908377215173)) (node (lf 66528037642341) (lf 1044943972181000243) (lf 66528037642341) (lf 66528037642341)) (node (lf 70927023808609) (lf 8781695098869074690074) (lf 70927023808609) (lf 70927023808609))) (node (node (lf 33538124849165) (lf 1144031966183538774) (lf 33538124849165) (lf 33538124849165)) (node (lf 102157552558725185994768402) (lf 9298240000213807661152) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 130307900350637) (lf 1071941381091704840) (lf 130307900350637) (lf 130307900350637)) (node (lf 3162395) (lf 8560181070686570725444) (lf 3162395) (lf 3162395))))) (node (node (node (node (lf 548871) (lf 3391797) (lf 8560280150977884684358) (lf 548871)) (node (lf 7583686697) (lf 1135039060579942512) (lf 7583686697) (lf 7583686697)) (node (lf 16443416773) (lf 3422666760) (lf 16443416773) (lf 16443416773)) (node (lf 110621361578709332299202606) (lf 990899676335603720) (lf 110621361578709332299202606) (lf 110621361578709332299202606))) (node (node (lf 14295474329) (lf 3457383) (lf 14295474329) (lf 14295474329)) (node (lf 12953526441) (lf 1144024266984898588) (lf 12953526441) (lf 12953526441)) (node (lf 1135030266232471708) (lf 130849870561292) (lf 1135030266232471708) (lf 1135030266232471708)) (node (lf 7852433461) (lf 891820483057057804) (lf 7852433461) (lf 7852433461))) (node (node (lf 52231030431759) (lf 878300893853155356) (lf 52231030431759) (lf 52231030431759)) (node (lf 1564735) (lf 9371954888128416448552) (lf 1564735) (lf 1564735)) (node (lf 128108474425541) (lf 1112516662316040228) (lf 128108474425541) (lf 128108474425541)) (node (lf 114852675792886373586534460) (lf 1044943972181000206) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 6912598055) (lf 1116999922052169780) (lf 6912598055) (lf 6912598055)) (node (lf 8486466154191170060422) (lf 9298276011418640646208) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 136904835899593) (lf 1071978764487606323) (lf 136904835899593) (lf 136904835899593)) (node (lf 141304359002305) (lf 8560181053094384680996) (lf 141304359002305) (lf 141304359002305)))) (node (node (node (lf 1089541) (lf 3350935) (lf 8707908158857985982556) (lf 1089541)) (node (lf 1532083) (lf 8855274908481676066840) (lf 1532083) (lf 1532083)) (node (lf 5839167513) (lf 135802839924744) (lf 5839167513) (lf 5839167513)) (node (lf 7584211053) (lf 1153042459476590600) (lf 7584211053) (lf 7584211053))) (node (node (lf 10268893319) (lf 3408241) (lf 10268893319) (lf 10268893319)) (node (lf 12819325083) (lf 8855193846986918133790) (lf 12819325083) (lf 12819325083)) (node (lf 140202833862871) (lf 108856349188110) (lf 140202833862871) (lf 140202833862871)) (node (lf 2040055) (lf 1071977664975962124) (lf 2040055) (lf 2040055))) (node (node (lf 1286297) (lf 1008913529518686238) (lf 1286297) (lf 1286297)) (node (lf 12819325087) (lf 9298167914032467279916) (lf 12819325087) (lf 12819325087)) (node (lf 9003074085041039229092) (lf 1062952878165819452) (lf 9003074085041039229092) (lf 9003074085041039229092)) (node (lf 139104127525053) (lf 1071986461069115406) (lf 139104127525053) (lf 139104127525053))) (node (node (lf 7046766629) (lf 1026927930309902400) (lf 7046766629) (lf 7046766629)) (node (lf 1794243) (lf 1117024662405972080) (lf 1794243) (lf 1794243)) (node (lf 8255283307) (lf 103358119641096) (lf 8255283307) (lf 8255283307)) (node (lf 9482770506746634698944) (lf 7305793462074738245692) (lf 9482770506746634698944) (lf 9482770506746634698944)))) (node (node (node (lf 4764852231) (lf 3293511) (lf 4764852231) (lf 4764852231)) (node (lf 417831) (lf 9150296715071022415900) (lf 417831) (lf 417831)) (node (lf 14832853203) (lf 135805256138760) (lf 14832853203) (lf 14832853203)) (node (lf 16175177961) (lf 120952453185548) (lf 16175177961) (lf 16175177961))) (node (node (lf 85232590831888008332066826) (lf 3187075) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 68723839311917) (lf 9371720700947792756776) (lf 68723839311917) (lf 68723839311917)) (node (lf 8657838173) (lf 129750358917134) (lf 8657838173) (lf 8657838173)) (node (lf 1121531563521933496) (lf 990876586591076366) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 1368227) (lf 1116999921246863400) (lf 1368227) (lf 1368227)) (node (lf 581699) (lf 8855274923874838855732) (lf 581699) (lf 581699)) (node (lf 9076870068535266394310) (lf 1112516664463523908) (lf 9076870068535266394310) (lf 9076870068535266394310)) (node (lf 140203773386943) (lf 8781532969282489057306) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 102266259734690) (lf 1008922877850550356) (lf 102266259734690) (lf 102266259734690)) (node (lf 16040845519) (lf 9150593984532266614870) (lf 16040845519) (lf 16040845519)) (node (lf 68727060930661) (lf 127550328258568) (lf 68727060930661) (lf 68727060930661)) (node (lf 3178765) (lf 8560289152679581302844) (lf 3178765) (lf 3178765)))) (node (node (node (lf 1206988891270258698) (lf 3293533) (lf 1206988891270258698) (lf 1206988891270258698)) (node (lf 9076653869361316282518) (lf 9150359765465805717532) (lf 9076653869361316282518) (lf 9076653869361316282518)) (node (lf 68725718556701) (lf 135802974158860) (lf 68725718556701) (lf 68725718556701)) (node (lf 2056403) (lf 882795691481792524) (lf 2056403) (lf 2056403))) (node (node (lf 1279072875734867994) (lf 3309953) (lf 1279072875734867994) (lf 1279072875734867994)) (node (lf 103916399599773) (lf 1135017068535447592) (lf 103916399599773) (lf 103916399599773)) (node (lf 15369789603) (lf 846766893926080548) (lf 15369789603) (lf 15369789603)) (node (lf 16846250171) (lf 891816085010481166) (lf 16846250171) (lf 16846250171))) (node (node (lf 95119098552453) (lf 878307492130979886) (lf 95119098552453) (lf 95119098552453)) (node (lf 954873085387358340) (lf 9150666026733141884986) (lf 954873085387358340) (lf 954873085387358340)) (node (lf 13282160193960349040680) (lf 1062958375723958342) (lf 13282160193960349040680) (lf 13282160193960349040680)) (node (lf 70927023611969) (lf 9445804907121590779930) (lf 70927023611969) (lf 70927023611969))) (node (node (lf 15906218149) (lf 1080987068958376032) (lf 15906218149) (lf 15906218149)) (node (lf 14698602707) (lf 9372081019704308629600) (lf 14698602707) (lf 14698602707)) (node (lf 139104127590573) (lf 891802890870751240) (lf 139104127590573) (lf 139104127590573)) (node (lf 3490077) (lf 8191345268403510935620) (lf 3490077) (lf 3490077))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3359031) (lf 8560289158177139441734) (lf 77978150488493595035746308)) (node (lf 7583834157) (lf 1144052856904466556) (lf 7583834157) (lf 7583834157)) (node (lf 6376054855) (lf 84665818103816) (lf 6376054855) (lf 6376054855)) (node (lf 140203907735759) (lf 1071964470836232200) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 14295670941) (lf 3309929) (lf 14295670941) (lf 14295670941)) (node (lf 16711622825) (lf 9150593952646429409308) (lf 16711622825) (lf 16711622825)) (node (lf 69825498701911) (lf 84665818103822) (lf 69825498701911) (lf 69825498701911)) (node (lf 16712114357) (lf 1062957271447273484) (lf 16712114357) (lf 16712114357))) (node (node (lf 12819095707) (lf 954870333855924252) (lf 12819095707) (lf 12819095707)) (node (lf 8523358271) (lf 9372026945722454507560) (lf 8523358271) (lf 8523358271)) (node (lf 125909316706469) (lf 1071946878650048548) (lf 125909316706469) (lf 125909316706469)) (node (lf 139105067180253) (lf 999920069864292366) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 15503532199) (lf 109964250529850) (lf 15503532199) (lf 15503532199)) (node (lf 15638012103) (lf 1080980472224153684) (lf 15638012103) (lf 15638012103)) (node (lf 136905372803241) (lf 1071984262045827123) (lf 136905372803241) (lf 136905372803241)) (node (lf 141304358904001) (lf 8560280132286187012132) (lf 141304358904001) (lf 141304358904001)))) (node (node (node (lf 2483134469) (lf 3522881) (lf 9445795936206219739228) (lf 2483134469)) (node (lf 93091568025198314593337380) (lf 1080973871933161496) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 8120967253) (lf 135802974158856) (lf 8120967253) (lf 8120967253)) (node (lf 70926084186217) (lf 1153043558988234760) (lf 70926084186217) (lf 70926084186217))) (node (node (lf 10671546503) (lf 3359091) (lf 10671546503) (lf 10671546503)) (node (lf 35738222026805) (lf 8855446048566051340318) (lf 35738222026805) (lf 35738222026805)) (node (lf 122610245099679) (lf 120952453488654) (lf 122610245099679) (lf 122610245099679)) (node (lf 2039929) (lf 1071978764487606284) (lf 2039929) (lf 2039929))) (node (node (lf 15101075613) (lf 1144021518340046878) (lf 15101075613) (lf 15101075613)) (node (lf 17114325151) (lf 9298276000423524368428) (lf 17114325151) (lf 17114325151)) (node (lf 9003074085041038983332) (lf 1153024867290284083) (lf 9003074085041038983332) (lf 9003074085041038983332)) (node (lf 9445872513899808129212) (lf 7305649328194964455450) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 7046766601) (lf 1135014321366990912) (lf 7046766601) (lf 7046766601)) (node (lf 1695823) (lf 1144050658216755320) (lf 1695823) (lf 1695823)) (node (lf 16040960235) (lf 122052099014664) (lf 16040960235) (lf 16040960235)) (node (lf 3195139) (lf 8707746011679214305340) (lf 3195139) (lf 3195139)))) (node (node (node (lf 13356032135) (lf 3244363) (lf 13356032135) (lf 13356032135)) (node (lf 1515687) (lf 900812294920142876) (lf 1515687) (lf 1515687)) (node (lf 16846151899) (lf 130853897093128) (lf 16846151899) (lf 16846151899)) (node (lf 958563) (lf 130849265795084) (lf 958563) (lf 958563))) (node (node (lf 120409073901723) (lf 3416479) (lf 120409073901723) (lf 120409073901723)) (node (lf 68723570745373) (lf 9150395800859894513704) (lf 68723570745373) (lf 68723570745373)) (node (lf 17248821471) (lf 140746078707726) (lf 17248821471) (lf 17248821471)) (node (lf 8389615723) (lf 1071941381091704846) (lf 8389615723) (lf 8389615723))) (node (node (lf 55528357437477) (lf 878300894926897196) (lf 55528357437477) (lf 55528357437477)) (node (lf 1630403) (lf 1144024268595511348) (lf 1630403) (lf 1630403)) (node (lf 9076870067985174806694) (lf 1112518863486812228) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 9445881518900173848766) (lf 8707755000186771390490) (lf 9445881518900173848766) (lf 9445881518900173848766))) (node (node (lf 128655344124066) (lf 1117009268907638868) (lf 128655344124066) (lf 128655344124066)) (node (lf 1843407) (lf 8855473100950141190230) (lf 1843407) (lf 1843407)) (node (lf 13429788193594314408036) (lf 738675003700232200) (lf 13429788193594314408036) (lf 13429788193594314408036)) (node (lf 3293453) (lf 8707908141265799938108) (lf 3293453) (lf 3293453)))) (node (node (node (lf 9961593105863866925062) (lf 3277151) (lf 9961593105863866925062) (lf 9961593105863866925062)) (node (lf 3825639449) (lf 9150395794262824747036) (lf 3825639449) (lf 3825639449)) (node (lf 12839492372788973043740) (lf 135804450734092) (lf 12839492372788973043740) (lf 12839492372788973043740)) (node (lf 1728691) (lf 1044925280483049484) (lf 1728691) (lf 1728691))) (node (node (lf 12684861595) (lf 878300893584719896) (lf 12684861595) (lf 12684861595)) (node (lf 139101174472885) (lf 8855392010868080934952) (lf 139101174472885) (lf 139101174472885)) (node (lf 59930162520133) (lf 882795694904606756) (lf 59930162520133) (lf 59930162520133)) (node (lf 70926889607277) (lf 1062952873400696846) (lf 70926889607277) (lf 70926889607277))) (node (node (lf 125906229502117) (lf 1116999921649516590) (lf 125906229502117) (lf 125906229502117)) (node (lf 1630279) (lf 1008916280579457088) (lf 1630279) (lf 1630279)) (node (lf 136904835916005) (lf 1153030368271532102) (lf 136904835916005) (lf 136904835916005)) (node (lf 70926889525345) (lf 8707709969688055742500) (lf 70926889525345) (lf 70926889525345))) (node (node (lf 1433647) (lf 1144037459110920259) (lf 1433647) (lf 1433647)) (node (lf 1744981) (lf 9298276037806919712880) (lf 1744981) (lf 1744981)) (node (lf 1135037413930598572) (lf 1062939679260966920) (lf 1135037413930598572) (lf 1135037413930598572)) (node (lf 3178789) (lf 9445723865418042146884) (lf 3178789) (lf 3178789)))))) (node (node (node (node (node (lf 90117) (lf 3178801) (lf 8707908145663846449220) (lf 90117)) (node (lf 7449468943) (lf 1135032463510175844) (lf 7449468943) (lf 7449468943)) (node (lf 7852433477) (lf 16576307214) (lf 7852433477) (lf 7852433477)) (node (lf 69826572574767) (lf 990895278289027080) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 1728659) (lf 3391845) (lf 1728659) (lf 1728659)) (node (lf 3825541145) (lf 7822284264148849655836) (lf 3825541145) (lf 3825541145)) (node (lf 123709890928797) (lf 127551335628812) (lf 123709890928797) (lf 123709890928797)) (node (lf 8121131093) (lf 891816085010481164) (lf 8121131093) (lf 8121131093))) (node (node (lf 14832607389) (lf 1008913529116033048) (lf 14832607389) (lf 14832607389)) (node (lf 139100905906333) (lf 9150548923247225389096) (lf 139100905906333) (lf 139100905906333)) (node (lf 59930162274341) (lf 990882085961695268) (lf 59930162274341) (lf 59930162274341)) (node (lf 68727329366109) (lf 999906875724562446) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 8412490009117514285188) (lf 109964250480692) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 98531217821735768159698950) (lf 8855446067257749012544) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 132506789404841) (lf 1112518865097424988) (lf 132506789404841) (lf 132506789404841)) (node (lf 70926620958785) (lf 8191237164420267802660) (lf 70926620958785) (lf 70926620958785)))) (node (node (node (lf 1204359) (lf 3522871) (lf 8781695123058330501190) (lf 1204359)) (node (lf 1369155863667114024) (lf 9150296712871999160344) (lf 1369155863667114024) (lf 1369155863667114024)) (node (lf 1108007568553951430) (lf 90167939727368) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 8855513644349823500462) (lf 1062958370958917640) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 954862087250788484) (lf 3260781) (lf 954862087250788484) (lf 954862087250788484)) (node (lf 94905178124558541550665754) (lf 9150666010240467468316) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 105785658228184424664186958) (lf 103358119960590) (lf 105785658228184424664186958) (lf 105785658228184424664186958)) (node (lf 16443547829) (lf 1044943972181000204) (lf 16443547829) (lf 16443547829))) (node (node (lf 1302685) (lf 1116999920441557020) (lf 1302685) (lf 1302685)) (node (lf 8523341871) (lf 8265006130714777223212) (lf 8523341871) (lf 8523341871)) (node (lf 134705812644005) (lf 990895278289027123) (lf 134705812644005) (lf 134705812644005)) (node (lf 141304224719037) (lf 1044957166320730126) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 15503515783) (lf 1116999922454822970) (lf 15503515783) (lf 15503515783)) (node (lf 876623) (lf 1080987069293920352) (lf 876623) (lf 876623)) (node (lf 8855486620552901755048) (lf 1071986465699643500) (lf 8855486620552901755048) (lf 8855486620552901755048)) (node (lf 141304224686273) (lf 8707863092075386617892) (lf 141304224686273) (lf 141304224686273)))) (node (node (node (lf 13221798021) (lf 3260741) (lf 8781713150650979549278) (lf 13221798021)) (node (lf 12416622757) (lf 9150539907251877609496) (lf 12416622757) (lf 12416622757)) (node (lf 1549291054145634328) (lf 122052099334152) (lf 1549291054145634328) (lf 1549291054145634328)) (node (lf 132507192107241) (lf 1153051255569743880) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 1677910025) (lf 3539315) (lf 1677910025) (lf 1677910025)) (node (lf 33539064504349) (lf 9298275992726942973982) (lf 33539064504349) (lf 33539064504349)) (node (lf 9371954918371161194654) (lf 135804584968206) (lf 9371954918371161194654) (lf 9371954918371161194654)) (node (lf 141303956283625) (lf 1071986461069115404) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 1008911880251736216) (lf 109964250382376) (lf 1008911880251736216) (lf 1008911880251736216)) (node (lf 12953575613) (lf 1026930677881012270) (lf 12953575613) (lf 12953575613)) (node (lf 131407277777123) (lf 1112497972765573188) (lf 131407277777123) (lf 131407277777123)) (node (lf 115457138711704186634747966) (lf 8560136011600552755226) (lf 115457138711704186634747966) (lf 115457138711704186634747966))) (node (node (lf 127554691580068) (lf 125357748936804) (lf 127554691580068) (lf 127554691580068)) (node (lf 6375989263) (lf 9150593983432754987092) (lf 6375989263) (lf 6375989263)) (node (lf 16846282987) (lf 84664140283912) (lf 16846282987) (lf 16846282987)) (node (lf 3547567) (lf 8707755018878469062716) (lf 3547567) (lf 3547567)))) (node (node (node (lf 1188972293469052934) (lf 3195219) (lf 1188972293469052934) (lf 1188972293469052934)) (node (lf 1466519) (lf 8486258964412544385052) (lf 1466519) (lf 1466519)) (node (lf 1810525) (lf 140754065293320) (lf 1810525) (lf 1810525)) (node (lf 2007267) (lf 891797393312530444) (lf 2007267) (lf 2007267))) (node (node (lf 981886983952621714) (lf 3383707) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 106115557187765) (lf 9150422822457658785832) (lf 106115557187765) (lf 106115557187765)) (node (lf 17248821469) (lf 846761396367941658) (lf 17248821469) (lf 17248821469)) (node (lf 17114833147) (lf 990882084149297166) (lf 17114833147) (lf 17114833147))) (node (node (lf 88255274378863047984037892) (lf 1008913530458210348) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 1459212463387459588) (lf 8265006138411358617658) (lf 1459212463387459588) (lf 1459212463387459588)) (node (lf 66528037642343) (lf 1153029268759904324) (lf 66528037642343) (lf 66528037642343)) (node (lf 70927023841377) (lf 9445723842328297963546) (lf 70927023841377) (lf 70927023841377))) (node (node (lf 4094009357) (lf 1080981571400237142) (lf 4094009357) (lf 4094009357)) (node (lf 1974497) (lf 9150612004428334268512) (lf 1974497) (lf 1974497)) (node (lf 132507057873125) (lf 999883785980035080) (lf 132507057873125) (lf 132507057873125)) (node (lf 3260687) (lf 9445804925813288452156) (lf 3260687) (lf 3260687))))) (node (node (node (node (lf 90119) (lf 3309873) (lf 9445795923012080205892) (lf 90119)) (node (lf 3154485289) (lf 1135033563021803622) (lf 3154485289) (lf 3154485289)) (node (lf 134705007206597) (lf 12012584968) (lf 134705007206597) (lf 134705007206597)) (node (lf 110621361578709332567834702) (lf 1071960072789655560) (lf 110621361578709332567834702) (lf 110621361578709332567834702))) (node (node (lf 14295441555) (lf 3359079) (lf 14295441555) (lf 14295441555)) (node (lf 12416622761) (lf 963880281889751068) (lf 12416622761) (lf 12416622761)) (node (lf 1008927827197329564) (lf 129750358917132) (lf 1008927827197329564) (lf 1008927827197329564)) (node (lf 8389566517) (lf 1062952873400696844) (lf 8389566517) (lf 8389566517))) (node (node (lf 34636696870927) (lf 1116999920173121560) (lf 34636696870927) (lf 34636696870927)) (node (lf 9298023808194401632412) (lf 8855446054063609479208) (lf 9298023808194401632412) (lf 9298023808194401632412)) (node (lf 107598678058756990325784612) (lf 1044925280483172388) (lf 107598678058756990325784612) (lf 107598678058756990325784612)) (node (lf 114852675792889672658419772) (lf 1153029265336860686) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 1368103) (lf 1026927929504596020) (lf 1368103) (lf 1368103)) (node (lf 8486466157489772093634) (lf 9150666030031676768320) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 136905372803301) (lf 1044957171353976926) (lf 136905372803301) (lf 136905372803301)) (node (lf 141304359002361) (lf 9445615761434799013924) (lf 141304359002361) (lf 141304359002361)))) (node (node (node (lf 1597587) (lf 3506491) (lf 8560289170271767347292) (lf 1597587)) (node (lf 417827) (lf 8855193843688383250456) (lf 417827) (lf 417827)) (node (lf 9076798001593970114710) (lf 107756703342600) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 1974385) (lf 1044956066809085960) (lf 1974385) (lf 1974385))) (node (node (lf 2080579607) (lf 3260783) (lf 2080579607) (lf 2080579607)) (node (lf 12685107355) (lf 9372062967922403770396) (lf 12685107355) (lf 12685107355)) (node (lf 123710025195735) (lf 107764152565774) (lf 123710025195735) (lf 123710025195735)) (node (lf 1040503) (lf 999920069864292364) (lf 1040503) (lf 1040503))) (node (node (lf 1581215) (lf 878307491057238046) (lf 1581215) (lf 1581215)) (node (lf 12953575583) (lf 1144024268058640428) (lf 12953575583) (lf 12953575583)) (node (lf 130307497435301) (lf 1112511166368432188) (lf 130307497435301) (lf 130307497435301)) (node (lf 139104664527069) (lf 1062977062656868366) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 57727112241161) (lf 954870336271843392) (lf 57727112241161) (lf 57727112241161)) (node (lf 1695939) (lf 1080989268317175908) (lf 1695939) (lf 1695939)) (node (lf 1925227) (lf 939622408) (lf 1925227) (lf 1925227)) (node (lf 9482770506747171700960) (lf 9445777891021384646692) (lf 9482770506747171700960) (lf 9482770506747171700960)))) (node (node (node (lf 2617319431) (lf 3211591) (lf 9445795942803289505896) (lf 2617319431)) (node (lf 16443220149) (lf 9150593950447406153752) (lf 16443220149) (lf 16443220149)) (node (lf 6241869851) (lf 127550328561672) (lf 6241869851) (lf 6241869851)) (node (lf 16175194345) (lf 103358119657484) (lf 16175194345) (lf 16175194345))) (node (node (lf 1269787) (lf 3424633) (lf 1269787) (lf 1269787)) (node (lf 35738221977645) (lf 8855211866882985787432) (lf 35738221977645) (lf 35738221977645)) (node (lf 6510338141) (lf 135805256138766) (lf 6510338141) (lf 6510338141)) (node (lf 1153058410315284712) (lf 846761396367736846) (lf 1153058410315284712) (lf 1153058410315284712))) (node (node (lf 11208532131) (lf 1026927928699289640) (lf 11208532131) (lf 11208532131)) (node (lf 17248559289) (lf 1144024268192858158) (lf 17248559289) (lf 17248559289)) (node (lf 128108608413863) (lf 1044942872669356083) (lf 128108608413863) (lf 128108608413863)) (node (lf 141304358887647) (lf 7305793443383040573466) (lf 141304358887647) (lf 141304358887647))) (node (node (lf 12550791341) (lf 138551888470140) (lf 12550791341) (lf 12550791341)) (node (lf 1958095) (lf 9372081013107238862932) (lf 1958095) (lf 1958095)) (node (lf 1941613) (lf 108856348885000) (lf 1941613) (lf 1941613)) (node (lf 3227913) (lf 8707854098070271393852) (lf 3227913) (lf 3227913)))) (node (node (node (lf 221195) (lf 3195229) (lf 221195) (lf 221195)) (node (lf 1368215) (lf 9371702679952213475356) (lf 1368215) (lf 1368215)) (node (lf 68725987057749) (lf 107764152565772) (lf 68725987057749) (lf 68725987057749)) (node (lf 2023651) (lf 1071941381091704844) (lf 2023651) (lf 2023651))) (node (node (lf 51131384569883) (lf 3539327) (lf 51131384569883) (lf 51131384569883)) (node (lf 103916399665325) (lf 1026930677478359080) (lf 103916399665325) (lf 103916399665325)) (node (lf 7181475939) (lf 1071941381091909658) (lf 7181475939) (lf 7181475939)) (node (lf 17114816747) (lf 1071946878649925646) (lf 17114816747) (lf 17114816747))) (node (node (lf 95119098552483) (lf 1116999921515298860) (lf 95119098552483) (lf 95119098552483)) (node (lf 117111478853765) (lf 9298167921729048674362) (lf 117111478853765) (lf 117111478853765)) (node (lf 62129454227497) (lf 1044943977214443590) (lf 62129454227497) (lf 62129454227497)) (node (lf 70927023808577) (lf 9445777885523826507802) (lf 70927023808577) (lf 70927023808577))) (node (node (lf 59926403915789) (lf 1026943873429831776) (lf 59926403915789) (lf 59926403915789)) (node (lf 14430150867) (lf 9372026976508780085344) (lf 14430150867) (lf 14430150867)) (node (lf 139104396091621) (lf 1153006175592333320) (lf 139104396091621) (lf 139104396091621)) (node (lf 3195163) (lf 8707755023276515573828) (lf 3195163) (lf 3195163))))) (node (node (node (node (lf 286739) (lf 3424565) (lf 8707854103567829532742) (lf 286739)) (node (lf 7583834159) (lf 1144046259834699888) (lf 7583834159) (lf 7583834159)) (node (lf 1098999269653364932) (lf 12012601352) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 140203907735787) (lf 999906875724562440) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 12147957893) (lf 3539303) (lf 12147957893) (lf 12147957893)) (node (lf 12953526425) (lf 8855392004271011168284) (lf 12953526425) (lf 12953526425)) (node (lf 1826911) (lf 135805658841100) (lf 1826911) (lf 1826911)) (node (lf 16980582645) (lf 990899676335603724) (lf 16980582645) (lf 16980582645))) (node (node (lf 10551960982613777399830) (lf 878304192388087836) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 4362592315) (lf 8855464068462118993960) (lf 4362592315) (lf 4362592315)) (node (lf 128108474425509) (lf 1062939679261089828) (lf 128108474425509) (lf 128108474425509)) (node (lf 141304224768237) (lf 1062958370958917646) (lf 141304224768237) (lf 141304224768237))) (node (node (lf 11342766243) (lf 1135014320561684532) (lf 11342766243) (lf 11342766243)) (node (lf 8486466157489704943750) (lf 9372062987713613070400) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 136904835899561) (lf 1071978769118249054) (lf 136904835899561) (lf 136904835899561)) (node (lf 141304358969585) (lf 8707755005684329529380) (lf 141304358969585) (lf 141304358969585)))) (node (node (node (lf 872488965) (lf 3375425) (lf 8781695135152958406748) (lf 872488965)) (node (lf 1466531) (lf 9150422813661565763608) (lf 1466531) (lf 1466531)) (node (lf 8120967255) (lf 108856349188104) (lf 8120967255) (lf 8120967255)) (node (lf 70926084202601) (lf 1044957166320730120) (lf 70926084202601) (lf 70926084202601))) (node (node (lf 14429659287) (lf 3441009) (lf 14429659287) (lf 14429659287)) (node (lf 16845856923) (lf 9150341752166807830558) (lf 16845856923) (lf 16845856923)) (node (lf 123710025162911) (lf 108863664209934) (lf 123710025162911) (lf 123710025162911)) (node (lf 2089207) (lf 1153042459476590604) (lf 2089207) (lf 2089207))) (node (node (lf 12953297049) (lf 1080971123556745246) (lf 12953297049) (lf 12953297049)) (node (lf 17114325179) (lf 9371954890327439704108) (lf 17114325179) (lf 17114325179)) (node (lf 8707908163813707907236) (lf 1112518862949941308) (lf 8707908163813707907236) (lf 8707908163813707907236)) (node (lf 9445872513900345131228) (lf 1153051255569743886) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 57727112224777) (lf 1035935129564659776) (lf 57727112224777) (lf 57727112224777)) (node (lf 1925315) (lf 1135039060915486832) (lf 1925315) (lf 1925315)) (node (lf 7449960547) (lf 107756703023112) (lf 7449960547) (lf 7449960547)) (node (lf 9482770504547611443392) (lf 8117450201319434911804) (lf 9482770504547611443392) (lf 9482770504547611443392)))) (node (node (node (lf 4764917767) (lf 3342663) (lf 4764917767) (lf 4764917767)) (node (lf 93696104730989123072213014) (lf 6420223628153316507676) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (node (lf 16846135515) (lf 129754385448968) (lf 16846135515) (lf 16846135515)) (node (lf 17248952557) (lf 122052099031052) (lf 17248952557) (lf 17248952557))) (node (node (lf 85232590957989897477251082) (lf 3219847) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 68723839311901) (lf 8264925063722461151272) (lf 68723839311901) (lf 68723839311901)) (node (lf 15101321437) (lf 135805524606990) (lf 15101321437) (lf 15101321437)) (node (lf 1153058410315186360) (lf 999883785980035086) (lf 1153058410315186360) (lf 1153058410315186360))) (node (node (lf 1859747) (lf 1135014319756378152) (lf 1859747) (lf 1859747)) (node (lf 680003) (lf 9150422829054728552500) (lf 680003) (lf 680003)) (node (lf 9076870068535266394278) (lf 1062957271447273523) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 9445881521099734106334) (lf 9445615755937240875034) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 128654538801314) (lf 1026937276360065108) (lf 128654538801314) (lf 128654538801314)) (node (lf 16174932169) (lf 9298167937122211463254) (lf 16174932169) (lf 16174932169)) (node (lf 62129722662957) (lf 129749619949576) (lf 62129722662957) (lf 62129722662957)) (node (lf 3195149) (lf 8707863105269526151228) (lf 3195149) (lf 3195149)))) (node (node (node (lf 9887652997285959254020) (lf 3342685) (lf 9887652997285959254020) (lf 9887652997285959254020)) (node (lf 1515577) (lf 9371720694350722990108) (lf 1515577) (lf 1515577)) (node (lf 12839492374438441861204) (lf 120952453488652) (lf 12839492374438441861204) (lf 12839492374438441861204)) (node (lf 2056371) (lf 891802890870751244) (lf 2056371) (lf 2056371))) (node (node (lf 1286299) (lf 878287699444989976) (lf 1286299) (lf 1286299)) (node (lf 139100906021037) (lf 1144024267790204968) (lf 139100906021037) (lf 139100906021037)) (node (lf 15504007331) (lf 846775147242684452) (lf 15504007331) (lf 15504007331)) (node (lf 16846119099) (lf 990895278289027086) (lf 16846119099) (lf 16846119099))) (node (node (lf 125905692598437) (lf 109964250431534) (lf 125905692598437) (lf 125905692598437)) (node (lf 1026930679425286276) (lf 9298239979323086733370) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 13282196226605860044840) (lf 1071965570347876403) (lf 13282196226605860044840) (lf 13282196226605860044840)) (node (lf 70926889590897) (lf 7231970443788607258660) (lf 70926889590897) (lf 70926889590897))) (node (node (lf 15906349229) (lf 1117015865977405536) (lf 15906349229) (lf 15906349229)) (node (lf 14430134419) (lf 9150666049822886068324) (lf 14430134419) (lf 14430134419)) (node (lf 1135039063399416036) (lf 990882084149297160) (lf 1135039063399416036) (lf 1135039063399416036)) (node (lf 3359007) (lf 8560280149878373056580) (lf 3359007) (lf 3359007))))) (node (node (node (node (lf 1106053) (lf 3408183) (lf 8707863110767084290118) (lf 1106053)) (node (lf 7583834153) (lf 5829873772398985314328) (lf 7583834153) (lf 7583834153)) (node (lf 5839052823) (lf 98416625664008) (lf 5839052823) (lf 5839052823)) (node (lf 140203907735727) (lf 1153029265336860680) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 14295670917) (lf 3457387) (lf 14295670917) (lf 14295670917)) (node (lf 16711622809) (lf 8486529180390187106332) (lf 16711622809) (lf 16711622809)) (node (lf 53332690001951) (lf 98416625664014) (lf 53332690001951) (lf 53332690001951)) (node (lf 16980549861) (lf 1071964470836232204) (lf 16980549861) (lf 16980549861))) (node (node (lf 14966579355) (lf 963877533110681628) (lf 14966579355) (lf 14966579355)) (node (lf 4228341807) (lf 9298275998224501112872) (lf 4228341807) (lf 4228341807)) (node (lf 134706081112293) (lf 1071955128611618852) (lf 134706081112293) (lf 134706081112293)) (node (lf 139105067180221) (lf 1044956066809085966) (lf 139105067180221) (lf 139105067180221))) (node (node (lf 11745419427) (lf 1008913531397734458) (lf 11745419427) (lf 11745419427)) (node (lf 15638012101) (lf 1144030867007455316) (lf 15638012101) (lf 15638012101)) (node (lf 132506789159081) (lf 1071984266676387944) (lf 132506789159081) (lf 132506789159081)) (node (lf 141304358772929) (lf 8707854084876131860516) (lf 141304358772929) (lf 141304358772929)))) (node (node (node (lf 4630618117) (lf 3547567) (lf 9445804943405474496604) (lf 4630618117)) (node (lf 11363716799950966136882) (lf 1117002668952191000) (lf 11363716799950966136882) (lf 11363716799950966136882)) (node (lf 6510256153) (lf 120952453488648) (lf 6510256153) (lf 6510256153)) (node (lf 7584194665) (lf 1062977062656868360) (lf 7584194665) (lf 7584194665))) (node (node (lf 14429708439) (lf 3391859) (lf 14429708439) (lf 14429708439)) (node (lf 35738222026797) (lf 9150593953745941037086) (lf 35738222026797) (lf 35738222026797)) (node (lf 140202699612319) (lf 120958292295694) (lf 140202699612319) (lf 140202699612319)) (node (lf 8121131113) (lf 1153043558988234764) (lf 8121131113) (lf 8121131113))) (node (node (lf 1581209) (lf 878296496611885096) (lf 1581209) (lf 1581209)) (node (lf 1581121) (lf 9372062976718496792620) (lf 1581121) (lf 1581121)) (node (lf 1892455) (lf 1153024870713393212) (lf 1892455) (lf 1892455)) (node (lf 9335178535360133824700) (lf 8560027925209495666714) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 128104447402149) (lf 1144021520621748288) (lf 128104447402149) (lf 128104447402149)) (node (lf 6375989319) (lf 8265105231896812109908) (lf 6375989319) (lf 6375989319)) (node (lf 15906726115) (lf 127550328242184) (lf 15906726115) (lf 15906726115)) (node (lf 3227907) (lf 8781532987974186729532) (lf 3227907) (lf 3227907)))) (node (node (node (lf 108862792450183) (lf 3260747) (lf 108862792450183) (lf 108862792450183)) (node (lf 1515671) (lf 7822176177757792567324) (lf 1515671) (lf 1515671)) (node (lf 14967070875) (lf 130849870561288) (lf 14967070875) (lf 14967070875)) (node (lf 1007715) (lf 140746078404620) (lf 1007715) (lf 1007715))) (node (node (lf 837756402579759250) (lf 3441021) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 95509714830349899919687724) (lf 9297969753449839362088) (lf 95509714830349899919687724) (lf 95509714830349899919687724)) (node (lf 1843423) (lf 140749501890574) (lf 1843423) (lf 1843423)) (node (lf 8389615675) (lf 1153006175592333326) (lf 8389615675) (lf 8389615675))) (node (node (lf 55528894308389) (lf 878304193461829676) (lf 55528894308389) (lf 55528894308389)) (node (lf 1728707) (lf 9298167918430513791028) (lf 1728707) (lf 1728707)) (node (lf 1908841) (lf 1071964470836232243) (lf 1908841) (lf 1908841)) (node (lf 9408965512754617893054) (lf 8781541976481743814682) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 1417261) (lf 1135023667417153620) (lf 1417261) (lf 1417261)) (node (lf 1974479) (lf 9150666042126304673878) (lf 1974479) (lf 1974479)) (node (lf 13429734148749317144620) (lf 846761396367736840) (lf 13429734148749317144620) (lf 13429734148749317144620)) (node (lf 3326221) (lf 8781695117560772362300) (lf 3326221) (lf 3326221)))) (node (node (node (lf 9961593105864873598986) (lf 3318163) (lf 9961593105864873598986) (lf 9961593105864873598986)) (node (lf 8120639541) (lf 9297969746852769595420) (lf 8120639541) (lf 8120639541)) (node (lf 139103322218715) (lf 122057803939852) (lf 139103322218715) (lf 139103322218715)) (node (lf 9224480056518695862450) (lf 1062939679260966924) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 14832345243) (lf 878307490654584856) (lf 14832345243) (lf 14832345243)) (node (lf 106115557073053) (lf 9150539916047970631720) (lf 106115557073053) (lf 106115557073053)) (node (lf 59930430971973) (lf 1112496871106445348) (lf 59930430971973) (lf 59930430971973)) (node (lf 68727732019293) (lf 1071960072789655566) (lf 68727732019293) (lf 68727732019293))) (node (node (lf 125905692565637) (lf 1135014320159031342) (lf 125905692565637) (lf 125905692565637)) (node (lf 12027736550504854511682) (lf 1144024269400817728) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 128108608659657) (lf 1044956066809086003) (lf 128108608659657) (lf 128108608659657)) (node (lf 70926889525313) (lf 8781496945983028166692) (lf 70926889525313) (lf 70926889525313))) (node (node (lf 3154436111) (lf 1144037463741677664) (lf 3154436111) (lf 3154436111)) (node (lf 6241820755) (lf 9372063014101892137072) (lf 6241820755) (lf 6241820755)) (node (lf 1135039063399366828) (lf 1071946878649925640) (lf 1135039063399366828) (lf 1135039063399366828)) (node (lf 3195173) (lf 8560289157077627813956) (lf 3195173) (lf 3195173)))))) (node (node (node (node (node (lf 155653) (lf 3211569) (lf 8781695121958818873412) (lf 155653)) (node (lf 16040452263) (lf 1144039662764933220) (lf 16040452263) (lf 16040452263)) (node (lf 121510330785989) (lf 135802302988339) (lf 121510330785989) (lf 121510330785989)) (node (lf 69826438324327) (lf 999902477677985800) (lf 69826438324327) (lf 69826438324327))) (node (node (lf 10403111059) (lf 3424613) (lf 10403111059) (lf 10403111059)) (node (lf 8120639529) (lf 8265006121918684200988) (lf 8120639529) (lf 8120639529)) (node (lf 139103322218653) (lf 135805256138764) (lf 139103322218653) (lf 139103322218653)) (node (lf 8121131061) (lf 990895278289027084) (lf 8121131061) (lf 8121131061))) (node (node (lf 14832607389) (lf 1026927927625547800) (lf 14832607389) (lf 14832607389)) (node (lf 7084401006900703232156) (lf 9298122875837170237480) (lf 7084401006900703232156) (lf 7084401006900703232156)) (node (lf 107598678076773038304280644) (lf 1112510065246175268) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 68727329366077) (lf 1044942872669356046) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 8412526037914533249156) (lf 954870335466537012) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 127008023060679) (lf 9150593972437638709312) (lf 127008023060679) (lf 127008023060679)) (node (lf 136904835915977) (lf 1071977664975962163) (lf 136904835915977) (lf 136904835915977)) (node (lf 70926084087873) (lf 8560172045895129923620) (lf 70926084087873) (lf 70926084087873)))) (node (node (node (lf 1335431) (lf 3359035) (lf 9445777909713082318918) (lf 1335431)) (node (lf 1466419) (lf 6346436649659320827928) (lf 1466419) (lf 1466419)) (node (lf 1108007568553951382) (lf 135800692178952) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 9372026984762365821102) (lf 1071965570347876360) (lf 9372026984762365821102) (lf 9372026984762365821102))) (node (node (lf 954862087519223940) (lf 3309933) (lf 954862087519223940) (lf 954862087519223940)) (node (lf 11585104750433446281242) (lf 9298239962830412316700) (lf 11585104750433446281242) (lf 11585104750433446281242)) (node (lf 105784551419033653416149022) (lf 103366105989134) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 16443416757) (lf 1062958370958917644) (lf 16443416757) (lf 16443416757))) (node (node (lf 1302681) (lf 1135014318951071772) (lf 1302681) (lf 1302681)) (node (lf 8523341855) (lf 9371810775139363586092) (lf 8523341855) (lf 8523341855)) (node (lf 128108474179749) (lf 999902477677985843) (lf 128108474179749) (lf 128108474179749)) (node (lf 141304224653533) (lf 1062971565098647566) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 1384489) (lf 1135014320964337722) (lf 1384489) (lf 1384489)) (node (lf 876611) (lf 1117015866312949856) (lf 876611) (lf 876611)) (node (lf 9150634525732254580904) (lf 1071986461673111660) (lf 9150634525732254580904) (lf 9150634525732254580904)) (node (lf 141304224555201) (lf 8781650068370359042084) (lf 141304224555201) (lf 141304224555201)))) (node (node (node (lf 1105927) (lf 3293509) (lf 9445795937305731367006) (lf 1105927)) (node (lf 134702591025317) (lf 8265105198911463276568) (lf 134702591025317) (lf 134702591025317)) (node (lf 1549304248285167640) (lf 122057803939848) (lf 1549304248285167640) (lf 1549304248285167640)) (node (lf 141303419363565) (lf 1153052355081388040) (lf 141303419363565) (lf 141303419363565))) (node (node (lf 3825410057) (lf 3252619) (lf 3825410057) (lf 3825410057)) (node (lf 68723570860085) (lf 900814494748737576) (lf 68723570860085) (lf 68723570860085)) (node (lf 9371954918371161129118) (lf 127550328561678) (lf 9371954918371161129118) (lf 9371954918371161129118)) (node (lf 141303956283577) (lf 1153051255569743884) (lf 141303956283577) (lf 141303956283577))) (node (node (lf 1335331) (lf 954870334661230632) (lf 1335331) (lf 1335331)) (node (lf 17248559295) (lf 1035937877135769646) (lf 17248559295) (lf 17248559295)) (node (lf 128108608643271) (lf 990899682174271556) (lf 128108608643271) (lf 128108608643271)) (node (lf 115457138711704186634616894) (lf 8707709964190497603610) (lf 115457138711704186634616894) (lf 115457138711704186634616894))) (node (node (lf 127555698237606) (lf 126457260564582) (lf 127555698237606) (lf 127555698237606)) (node (lf 7449731087) (lf 9298167936022699835476) (lf 7449731087) (lf 7449731087)) (node (lf 1958123) (lf 90162369511432) (lf 1958123) (lf 1958123)) (node (lf 3383707) (lf 9445624781828193304636) (lf 3383707) (lf 3383707)))) (node (node (node (lf 1188972293469052932) (lf 3227993) (lf 1188972293469052932) (lf 1188972293469052932)) (node (lf 1564839) (lf 8855193845887406506012) (lf 1564839) (lf 1564839)) (node (lf 68725987057755) (lf 12012601356) (lf 68725987057755) (lf 68725987057755)) (node (lf 2007251) (lf 990876586591076364) (lf 2007251) (lf 2007251))) (node (node (lf 1286173) (lf 3408255) (lf 1286173) (lf 1286173)) (node (lf 106115557187757) (lf 8265006128515753967656) (lf 106115557187757) (lf 106115557187757)) (node (lf 2105569) (lf 846761400327438362) (lf 2105569) (lf 2105569)) (node (lf 16980599019) (lf 999889283538255886) (lf 16980599019) (lf 16980599019))) (node (node (lf 88255274414891845003001860) (lf 1026927928967725100) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 1459221259480481796) (lf 8855301948771138011194) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 62129454243881) (lf 1153057307447263300) (lf 62129454243881) (lf 62129454243881)) (node (lf 70927023841345) (lf 8707863086577828479002) (lf 70927023841345) (lf 70927023841345))) (node (node (lf 7315365933) (lf 1117010368419266646) (lf 7315365933) (lf 7315365933)) (node (lf 131956429406408) (lf 9371972933313251541088) (lf 131956429406408) (lf 131956429406408)) (node (lf 139104396091627) (lf 1044919782924828680) (lf 139104396091627) (lf 139104396091627)) (node (lf 3293455) (lf 8117459212916736180292) (lf 3293455) (lf 3293455))))) (node (node (node (node (lf 155655) (lf 3326257) (lf 9445804930211334963268) (lf 155655)) (node (lf 7583686701) (lf 1144040762276560998) (lf 7583686701) (lf 7583686701)) (node (lf 14832804037) (lf 7986053128) (lf 14832804037) (lf 14832804037)) (node (lf 110620845065368920025317422) (lf 1153024867290284040) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 14295670931) (lf 3408231) (lf 14295670931) (lf 14295670931)) (node (lf 12416622745) (lf 1080973872201596956) (lf 12416622745) (lf 12416622745)) (node (lf 1135030266232520860) (lf 130849266098188) (lf 1135030266232520860) (lf 1135030266232520860)) (node (lf 7852564565) (lf 1071960072789655564) (lf 7852564565) (lf 7852564565))) (node (node (lf 52228882915343) (lf 1135014318682636312) (lf 52228882915343) (lf 52228882915343)) (node (lf 9298010295745849426076) (lf 9150593959243499175976) (lf 9298010295745849426076) (lf 9298010295745849426076)) (node (lf 107598678076773038304034852) (lf 1044933530847346724) (lf 107598678076773038304034852) (lf 107598678076773038304034852)) (node (lf 114852675792889672658288700) (lf 990900775847247886) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 3154452519) (lf 1035935128759353396) (lf 3154452519) (lf 3154452519)) (node (lf 7896134315035445444742) (lf 9298239982621621616704) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 132506789388489) (lf 1062971565098647603) (lf 132506789388489) (lf 132506789388489)) (node (lf 141304359002353) (lf 8117459195324550135844) (lf 141304359002353) (lf 141304359002353)))) (node (node (node (lf 1597603) (lf 3522875) (lf 8707863122861712195676) (lf 1597603)) (node (lf 417811) (lf 9150395792063801491480) (lf 417811) (lf 417811)) (node (lf 6510272597) (lf 107764152565768) (lf 6510272597) (lf 6510272597)) (node (lf 62129856946281) (lf 1062970465587003400) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 5838675991) (lf 3285391) (lf 5838675991) (lf 5838675991)) (node (lf 16845873339) (lf 900812295054360606) (lf 16845873339) (lf 16845873339)) (node (lf 140202833862875) (lf 107760126033934) (lf 140202833862875) (lf 140202833862875)) (node (lf 974951) (lf 1044956066809085964) (lf 974951) (lf 974951))) (node (node (lf 1843359) (lf 109964250300446) (lf 1843359) (lf 1843359)) (node (lf 17114341567) (lf 8855446056262632734764) (lf 17114341567) (lf 17114341567)) (node (lf 134705543946405) (lf 1044938474622779443) (lf 134705543946405) (lf 134705543946405)) (node (lf 139104664527037) (lf 1071984262045827086) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 3825541157) (lf 963877535526600768) (lf 3825541157) (lf 3825541157)) (node (lf 1794255) (lf 1117018065336205412) (lf 1794255) (lf 1794255)) (node (lf 7449976939) (lf 84664140267528) (lf 7449976939) (lf 7449976939)) (node (lf 9482770506747171700928) (lf 8781713118765142343716) (lf 9482770506747171700928) (lf 9482770506747171700928)))) (node (node (node (lf 4764803079) (lf 3227975) (lf 9445804952201567518828) (lf 4764803079)) (node (lf 16443154597) (lf 9298275989428408090648) (lf 16443154597) (lf 16443154597)) (node (lf 6376087579) (lf 127555362160648) (lf 6376087579) (lf 6376087579)) (node (lf 17248952559) (lf 107756703039500) (lf 17248952559) (lf 17248952559))) (node (node (lf 17044376608787) (lf 3449251) (lf 17044376608787) (lf 17044376608787)) (node (lf 35738221977629) (lf 9150359772062875484200) (lf 35738221977629) (lf 35738221977629)) (node (lf 70925010329693) (lf 129749620252686) (lf 70925010329693) (lf 70925010329693)) (node (lf 9445854497302812360888) (lf 882790193923571726) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 1351843) (lf 1035935127954047016) (lf 1351843) (lf 1351843)) (node (lf 1153027620231151800) (lf 8855446057362144362542) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 131407143526599) (lf 1044942877702815812) (lf 131407143526599) (lf 131407143526599)) (node (lf 141304358887615) (lf 8560172040397571784730) (lf 141304358887615) (lf 141304358887615))) (node (node (lf 15772016813) (lf 139651400097918) (lf 15772016813) (lf 15772016813)) (node (lf 14966972615) (lf 8412724221582542372950) (lf 14966972615) (lf 14966972615)) (node (lf 68727060930667) (lf 120952453185544) (lf 68727060930667) (lf 68727060930667)) (node (lf 3293449) (lf 8781641074365243818044) (lf 3293449) (lf 3293449)))) (node (node (node (lf 1206980094170578948) (lf 3244381) (lf 1206980094170578948) (lf 1206980094170578948)) (node (lf 2023591) (lf 900814493943431196) (lf 2023591) (lf 2023591)) (node (lf 53332555767837) (lf 135802839924748) (lf 53332555767837) (lf 53332555767837)) (node (lf 2023603) (lf 1153006175592333324) (lf 2023603) (lf 2023603))) (node (node (lf 51131384569869) (lf 3178881) (lf 51131384569869) (lf 51131384569869)) (node (lf 103916399665309) (lf 1080973873006903336) (lf 103916399665309) (lf 103916399665309)) (node (lf 7181492323) (lf 1153019921233346586) (lf 7181492323) (lf 7181492323)) (node (lf 17114816731) (lf 1153011673150554126) (lf 17114816731) (lf 17114816731))) (node (node (lf 125906229436579) (lf 1135014320024813612) (lf 125906229436579) (lf 125906229436579)) (node (lf 125907571875973) (lf 8855473085556978401338) (lf 125907571875973) (lf 125907571875973)) (node (lf 66527500738601) (lf 1112516664597741638) (lf 66527500738601) (lf 66527500738601)) (node (lf 70927023743073) (lf 8781713113267584204826) (lf 70927023743073) (lf 70927023743073))) (node (node (lf 59927477723149) (lf 1035951072684589152) (lf 59927477723149) (lf 59927477723149)) (node (lf 14698586323) (lf 9298276029010826690656) (lf 14698586323) (lf 14698586323)) (node (lf 132507057823917) (lf 846766893925957640) (lf 132507057823917) (lf 132507057823917)) (node (lf 3244315) (lf 8781541999571487998020) (lf 3244315) (lf 3244315))))) (node (node (node (node (lf 548883) (lf 3473717) (lf 8781641079862801956934) (lf 548883)) (node (lf 4362444841) (lf 1135043458626453624) (lf 4362444841) (lf 4362444841)) (node (lf 1761367) (lf 7986069512) (lf 1761367) (lf 1761367)) (node (lf 140203907735783) (lf 1044942872669356040) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 14295441541) (lf 3211625) (lf 14295441541) (lf 14295441541)) (node (lf 16711688377) (lf 8265105201110486532124) (lf 16711688377) (lf 16711688377)) (node (lf 53332690034775) (lf 140749501890572) (lf 53332690034775) (lf 53332690034775)) (node (lf 16712114405) (lf 999906875724562444) (lf 16712114405) (lf 16712114405))) (node (node (lf 10551960982613777367054) (lf 878307490923020316) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 4362592303) (lf 9150666016837537234984) (lf 4362592303) (lf 4362592303)) (node (lf 130307497681093) (lf 1062947929356861476) (lf 130307497681093) (lf 130307497681093)) (node (lf 141304224768221) (lf 1071965570347876366) (lf 141304224768221) (lf 141304224768221))) (node (node (lf 11745435815) (lf 1144021519816441908) (lf 11745435815) (lf 11745435815)) (node (lf 13490512069) (lf 9372081002112122585152) (lf 13490512069) (lf 13490512069)) (node (lf 128108474212521) (lf 1062977062656868403) (lf 128108474212521) (lf 128108474212521)) (node (lf 141304358969569) (lf 8781541981979301953572) (lf 141304358969569) (lf 141304358969569)))) (node (node (node (lf 2483101701) (lf 3408193) (lf 9445777921807710224476) (lf 2483101701)) (node (lf 1466515) (lf 963880281621315608) (lf 1466515) (lf 1466515)) (node (lf 6510272537) (lf 108863664209928) (lf 6510272537) (lf 6510272537)) (node (lf 7584211049) (lf 1062971565098647560) (lf 7584211049) (lf 7584211049))) (node (node (lf 10671546515) (lf 3457393) (lf 10671546515) (lf 10671546515)) (node (lf 9224227824150620029082) (lf 9150395795362336374814) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 140202833862815) (lf 108859637678094) (lf 140202833862815) (lf 140202833862815)) (node (lf 2023655) (lf 1044957166320730124) (lf 2023655) (lf 2023655))) (node (node (lf 1581213) (lf 1116999920575774750) (lf 1581213) (lf 1581213)) (node (lf 12819226783) (lf 9150666019036560490540) (lf 12819226783) (lf 12819226783)) (node (lf 9003056068993060733092) (lf 1071960072789655603) (lf 9003056068993060733092) (lf 9003056068993060733092)) (node (lf 9445872513900345131196) (lf 1153052355081388046) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 3825541129) (lf 1080971125838446656) (lf 3825541129) (lf 3825541129)) (node (lf 1925339) (lf 1144046260170244208) (lf 1925339) (lf 1925339)) (node (lf 8255299691) (lf 108856348868616) (lf 8255299691) (lf 8255299691)) (node (lf 9482761497348356702400) (lf 8191237177614407335996) (lf 9482761497348356702400) (lf 9482761497348356702400)))) (node (node (node (lf 4765048839) (lf 3162443) (lf 4765048839) (lf 4765048839)) (node (lf 1515699) (lf 6862945485923151052828) (lf 1515699) (lf 1515699)) (node (lf 14832853147) (lf 135805524606984) (lf 14832853147) (lf 14832853147)) (node (lf 17248952553) (lf 127550328258572) (lf 17248952553) (lf 17248952553))) (node (node (lf 85232590957988797898440714) (lf 3375485) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (node (lf 68723570810925) (lf 6862999535715749363752) (lf 68723570810925) (lf 68723570810925)) (node (lf 141302345490653) (lf 130853897093134) (lf 141302345490653) (lf 141302345490653)) (node (lf 2056315) (lf 1044919782924828686) (lf 2056315) (lf 2056315))) (node (node (lf 1351717) (lf 1144021519011135528) (lf 1351717) (lf 1351717)) (node (lf 811075) (lf 8265006135112823734324) (lf 811075) (lf 811075)) (node (lf 9076843046387410583718) (lf 1062957276212330564) (lf 9076843046387410583718) (lf 9076843046387410583718)) (node (lf 9445881521099734106302) (lf 8117459189826991996954) (lf 9445881521099734106302) (lf 9445881521099734106302))) (node (node (lf 128655344124076) (lf 1035944475614822484) (lf 128655344124076) (lf 128655344124076)) (node (lf 1695945) (lf 9371954913417183887446) (lf 1695945) (lf 1695945)) (node (lf 68727060930605) (lf 130849265795080) (lf 68727060930605) (lf 68727060930605)) (node (lf 3244301) (lf 8781650081564498575420) (lf 3244301) (lf 3244301)))) (node (node (node (lf 9961448981879698046982) (lf 3162463) (lf 9961448981879698046982) (lf 9961448981879698046982)) (node (lf 4362543157) (lf 7084333436405832597532) (lf 4362543157) (lf 4362543157)) (node (lf 12839366271999406669852) (lf 120958292295692) (lf 12839366271999406669852) (lf 12839366271999406669852)) (node (lf 1859795) (lf 990882084149297164) (lf 1859795) (lf 1859795))) (node (node (lf 12684861595) (lf 878294296514854936) (lf 12684861595) (lf 12684861595)) (node (lf 139100906021021) (lf 7896161319033439420456) (lf 139100906021021) (lf 139100906021021)) (node (lf 8634112179769926238370) (lf 882795691481915428) (lf 8634112179769926238370) (lf 8634112179769926238370)) (node (lf 9372081034554964132026) (lf 999902477677985806) (lf 9372081034554964132026) (lf 9372081034554964132026))) (node (node (lf 125906229469349) (lf 1008913530592428078) (lf 125906229469349) (lf 125906229469349)) (node (lf 8412670170696942895236) (lf 9298276008120105762874) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 13282196226605860028456) (lf 1071965574978715718) (lf 13282196226605860028456) (lf 13282196226605860028456)) (node (lf 70926889590881) (lf 8191201135623248773156) (lf 70926889590881) (lf 70926889590881))) (node (node (lf 130304812884133) (lf 1135030259721961539) (lf 130304812884133) (lf 130304812884133)) (node (lf 14698569875) (lf 9372081021903331885156) (lf 14698569875) (lf 14698569875)) (node (lf 1080994218402152620) (lf 999889283538255880) (lf 1080994218402152620) (lf 1080994218402152620)) (node (lf 3440927) (lf 8707854102468317904964) (lf 3440927) (lf 3440927))))) (node (node (node (node (lf 1204357) (lf 3424567) (lf 8781650087062056714310) (lf 1204357)) (node (lf 1369155862459154472) (lf 6198808653873847435288) (lf 1369155862459154472) (lf 1369155862459154472)) (node (lf 52232641470535) (lf 135800021008392) (lf 52232641470535) (lf 52232641470535)) (node (lf 140203773452463) (lf 990900775847247880) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 810733705035399300) (lf 3178861) (lf 810733705035399300) (lf 810733705035399300)) (node (lf 9150449853405299277976) (lf 9150611967044938924060) (lf 9150449853405299277976) (lf 9150449853405299277976)) (node (lf 69825498701855) (lf 90163376324622) (lf 69825498701855) (lf 69825498701855)) (node (lf 16980549845) (lf 1153029265336860684) (lf 16980549845) (lf 16980549845))) (node (node (lf 14966579351) (lf 1008913529384468508) (lf 14966579351) (lf 14966579351)) (node (lf 4228341791) (lf 9372062974519473537064) (lf 4228341791) (lf 4228341791)) (node (lf 130307766132933) (lf 882808893070671932) (lf 130307766132933) (lf 130307766132933)) (node (lf 139105067049149) (lf 1062970465587003406) (lf 139105067049149) (lf 139105067049149))) (node (node (lf 15503515811) (lf 1026927929907249210) (lf 15503515811) (lf 15503515811)) (node (lf 127556839325892) (lf 1008923977697722454) (lf 127556839325892) (lf 127556839325892)) (node (lf 136904835670185) (lf 1112519965414375528) (lf 136904835670185) (lf 136904835670185)) (node (lf 141304224751857) (lf 8781641061171104284708) (lf 141304224751857) (lf 141304224751857)))) (node (node (node (lf 4630814725) (lf 3178821) (lf 8707908159957497610334) (lf 4630814725)) (node (lf 11363716797751741530148) (lf 1144024266716463128) (lf 11363716797751741530148) (lf 11363716797751741530148)) (node (lf 8120868889) (lf 120958292295688) (lf 8120868889) (lf 8120868889)) (node (lf 8657969261) (lf 1071984262045827080) (lf 8657969261) (lf 8657969261))) (node (node (lf 14429642887) (lf 3424627) (lf 14429642887) (lf 14429642887)) (node (lf 35738222026781) (lf 8855473070163815612446) (lf 35738222026781) (lf 35738222026781)) (node (lf 140202699579551) (lf 135804450734094) (lf 140202699579551) (lf 140202699579551)) (node (lf 8658034793) (lf 1062977062656868364) (lf 8658034793) (lf 8658034793))) (node (node (lf 1843353) (lf 878300894658461736) (lf 1843353) (lf 1843353)) (node (lf 8657575999) (lf 900825490267832366) (lf 8657575999) (lf 8657575999)) (node (lf 61029942616135) (lf 1153024867290767420) (lf 61029942616135) (lf 61029942616135)) (node (lf 9445872510601273245884) (lf 8707601877799440515098) (lf 9445872510601273245884) (lf 9445872510601273245884))) (node (node (lf 128105521160357) (lf 116561655914580) (lf 128105521160357) (lf 128105521160357)) (node (lf 7449731143) (lf 9150548947436481200212) (lf 7449731143) (lf 7449731143)) (node (lf 16846266603) (lf 129749619933192) (lf 16846266603) (lf 16846266603)) (node (lf 3252619) (lf 9445615774628938547260) (lf 3252619) (lf 3252619)))) (node (node (node (lf 9740061028098481635332) (lf 3293515) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 2023609) (lf 7895963154052764991516) (lf 2023609) (lf 2023609)) (node (lf 14698569883) (lf 135805658841096) (lf 14698569883) (lf 14698569883)) (node (lf 111830139851395718072385586) (lf 738675003700232204) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 981871590655615122) (lf 3473789) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 95509714830349899919622172) (lf 900822191330246696) (lf 95509714830349899919622172) (lf 95509714830349899919622172)) (node (lf 17248821471) (lf 140746079264782) (lf 17248821471) (lf 17248821471)) (node (lf 8523833451) (lf 846766893925957646) (lf 8523833451) (lf 8523833451))) (node (node (lf 55528894341157) (lf 878307491996762156) (lf 55528894341157) (lf 55528894341157)) (node (lf 1859779) (lf 9150620987438333214772) (lf 1859779) (lf 1859779)) (node (lf 62129454243941) (lf 1071964475467087940) (lf 62129454243941) (lf 62129454243941)) (node (lf 2105473) (lf 8560280126788628873242) (lf 2105473) (lf 2105473))) (node (node (lf 4094009381) (lf 1008923977362178134) (lf 4094009381) (lf 4094009381)) (node (lf 16175079625) (lf 9298239994716249522262) (lf 16175079625) (lf 16175079625)) (node (lf 13429788193594314407980) (lf 882790193923571720) (lf 13429788193594314407980) (lf 13429788193594314407980)) (node (lf 3162383) (lf 9445777904215524180028) (lf 3162383) (lf 3162383)))) (node (node (node (lf 1204243) (lf 3342687) (lf 1204243) (lf 1204243)) (node (lf 4362543145) (lf 8855274910680699322396) (lf 4362543145) (lf 4362543145)) (node (lf 139103053766869) (lf 135804584968204) (lf 139103053766869) (lf 139103053766869)) (node (lf 2007157) (lf 1071946878649925644) (lf 2007157) (lf 2007157))) (node (node (lf 121508719730843) (lf 109964250251288) (lf 121508719730843) (lf 121508719730843)) (node (lf 139101174472877) (lf 9298113868637915480104) (lf 139101174472877) (lf 139101174472877)) (node (lf 59930430971941) (lf 891802890870874148) (lf 59930430971941) (lf 59930430971941)) (node (lf 70926889492573) (lf 1153024867290284046) (lf 70926889492573) (lf 70926889492573))) (node (node (lf 125906229436549) (lf 1144021519413788718) (lf 125906229436549) (lf 125906229436549)) (node (lf 12027664488512300269574) (lf 8855392024062220468288) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 128108608659625) (lf 1044956071842349148) (lf 128108608659625) (lf 128108608659625)) (node (lf 70926889394241) (lf 9445579732637779984420) (lf 70926889394241) (lf 70926889394241))) (node (node (lf 7449468967) (lf 1035953271707844708) (lf 7449468967) (lf 7449468967)) (node (lf 5704933445) (lf 9372081028500401651824) (lf 5704933445) (lf 5704933445)) (node (lf 1957999) (lf 1153011673150554120) (lf 1957999) (lf 1957999)) (node (lf 3227941) (lf 8707863109667572662340) (lf 3227941) (lf 3227941)))))) (node (node (node (node (node (lf 286725) (lf 3244337) (lf 9445777908613570691140) (lf 286725)) (node (lf 16040583343) (lf 1080990367493259366) (lf 16040583343) (lf 16040583343)) (node (lf 14832804051) (lf 135805658841139) (lf 14832804051) (lf 14832804051)) (node (lf 61030076833839) (lf 1044938474622779400) (lf 61030076833839) (lf 61030076833839))) (node (node (lf 14161240211) (lf 3457381) (lf 14161240211) (lf 14161240211)) (node (lf 8120639513) (lf 8855301932278463594524) (lf 8120639513) (lf 8120639513)) (node (lf 139103053717661) (lf 129749620252684) (lf 139103053717661) (lf 139103053717661)) (node (lf 8389566565) (lf 999902477677985804) (lf 8389566565) (lf 8389566565))) (node (node (lf 1302559) (lf 1035935126880305176) (lf 1302559) (lf 1302559)) (node (lf 9298023808194401697964) (lf 8412724196293774934056) (lf 9298023808194401697964) (lf 9298023808194401697964)) (node (lf 107598678076773038304280612) (lf 999889283538378788) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 68726792364093) (lf 1062957271447273486) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 8412526040113556504708) (lf 963877534721294388) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 127007083520135) (lf 9298167925027583557696) (lf 127007083520135) (lf 127007083520135)) (node (lf 136904835915945) (lf 1071977669606621276) (lf 136904835915945) (lf 136904835915945)) (node (lf 116061638510494949099438144) (lf 8707745998485074772004) (lf 116061638510494949099438144) (lf 116061638510494949099438144)))) (node (node (node (lf 1597575) (lf 3391803) (lf 8781713137456840015942) (lf 1597575)) (node (lf 434227) (lf 900812294651707416) (lf 434227) (lf 434227)) (node (lf 1108003719927611542) (lf 103358119960584) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 9372026984762097385646) (lf 1153030364848504840) (lf 9372026984762097385646) (lf 9372026984762097385646))) (node (node (lf 954862087519273092) (lf 3342701) (lf 954862087519273092) (lf 954862087519273092)) (node (lf 12819341499) (lf 9372026939125384740892) (lf 12819341499) (lf 12819341499)) (node (lf 105785658228184424664121374) (lf 135802302988302) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 9298276040562678857908) (lf 1071965570347876364) (lf 9298276040562678857908) (lf 9298276040562678857908))) (node (node (lf 12953313433) (lf 1144021518205829148) (lf 12953313433) (lf 12953313433)) (node (lf 12953575611) (lf 954873083708735532) (lf 12953575611) (lf 12953575611)) (node (lf 134706081079493) (lf 999902483382517820) (lf 134706081079493) (lf 134706081079493)) (node (lf 141304224653501) (lf 1071978764487606286) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 2751782949) (lf 1144021520219095098) (lf 2751782949) (lf 2751782949)) (node (lf 876635) (lf 1135030264822464608) (lf 876635) (lf 876635)) (node (lf 9150666052579047833768) (lf 1112519965682810988) (lf 9150666052579047833768) (lf 9150666052579047833768)) (node (lf 141303956250817) (lf 8707908128071660404772) (lf 141303956250817) (lf 141303956250817)))) (node (node (node (lf 1006706695) (lf 3342661) (lf 9445804944504986124382) (lf 1006706695)) (node (lf 12685058213) (lf 9150548914451132366872) (lf 12685058213) (lf 12685058213)) (node (lf 1794139) (lf 122053777408008) (lf 1794139) (lf 1794139)) (node (lf 16175194349) (lf 84664140283916) (lf 16175194349) (lf 16175194349))) (node (node (lf 1253527) (lf 3375481) (lf 1253527) (lf 1253527)) (node (lf 68723570860077) (lf 8264916056523206393896) (lf 68723570860077) (lf 68723570860077)) (node (lf 9371954918370892693662) (lf 127555362160654) (lf 9371954918370892693662) (lf 9371954918370892693662)) (node (lf 136905641238713) (lf 1153052355081388044) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 2617548835) (lf 963877533915988008) (lf 2617548835) (lf 2617548835)) (node (lf 12953559225) (lf 1080973873409556526) (lf 12953559225) (lf 12953559225)) (node (lf 131407277777095) (lf 999906881429028932) (lf 131407277777095) (lf 131407277777095)) (node (lf 141304358985967) (lf 8781496940485470027802) (lf 141304358985967) (lf 141304358985967))) (node (node (lf 127555698237604) (lf 131954818703472) (lf 127555698237604) (lf 127555698237604)) (node (lf 1695943) (lf 9298239993616737894484) (lf 1695943) (lf 1695943)) (node (lf 1925347) (lf 103358119657480) (lf 1925347) (lf 1925347)) (node (lf 3178761) (lf 8191345264005464424508) (lf 3178761) (lf 3178761)))) (node (node (node (lf 106507) (lf 3277145) (lf 106507) (lf 106507)) (node (lf 1564823) (lf 9150341751067296202780) (lf 1564823) (lf 1564823)) (node (lf 53332555816989) (lf 16576004108) (lf 53332555816989) (lf 53332555816989)) (node (lf 2007219) (lf 1044919782924828684) (lf 2007219) (lf 2007219))) (node (node (lf 33537051025421) (lf 3441023) (lf 33537051025421) (lf 33537051025421)) (node (lf 106115557187741) (lf 963880282695057448) (lf 106115557187741) (lf 106115557187741)) (node (lf 1859683) (lf 891811142845382682) (lf 1859683) (lf 1859683)) (node (lf 16980599003) (lf 1044925280483049486) (lf 16980599003) (lf 16980599003))) (node (node (lf 88255274414894044026257412) (lf 1035935128222482476) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 11953940565910645915652) (lf 1144024268998164538) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 66527500754985) (lf 990900781685899334) (lf 66527500754985) (lf 66527500754985)) (node (lf 70927023808625) (lf 8707908122574102265882) (lf 70927023808625) (lf 70927023808625))) (node (node (lf 7315234829) (lf 1135024766928781398) (lf 7315234829) (lf 7315234829)) (node (lf 5839167571) (lf 9150666047623862812768) (lf 5839167571) (lf 5839167571)) (node (lf 139104127639781) (lf 1062934181702746120) (lf 139104127639781) (lf 139104127639781)) (node (lf 3326223) (lf 8191246189211708604484) (lf 3326223) (lf 3326223))))) (node (node (node (node (lf 286727) (lf 3375413) (lf 8191345269503022563398) (lf 286727)) (node (lf 4362461225) (lf 1117024662070427760) (lf 4362461225) (lf 4362461225)) (node (lf 16443482325) (lf 16575987720) (lf 16443482325) (lf 16443482325)) (node (lf 110621361578709332567638062) (lf 891820483057057800) (lf 110621361578709332567638062) (lf 110621361578709332567638062))) (node (node (lf 12147990681) (lf 3424615) (lf 12147990681) (lf 12147990681)) (node (lf 16711622837) (lf 1117002669220626460) (lf 16711622837) (lf 16711622837)) (node (lf 1135028616763703452) (lf 130853897093132) (lf 1135028616763703452) (lf 1135028616763703452)) (node (lf 7852564533) (lf 1153024867290284044) (lf 7852564533) (lf 7852564533))) (node (node (lf 52228882882575) (lf 878294296783290396) (lf 52228882882575) (lf 52228882882575)) (node (lf 9298023808193998979228) (lf 9298167911833444024360) (lf 9298023808193998979228) (lf 9298023808193998979228)) (node (lf 130307766132963) (lf 1044925281490239524) (lf 130307766132963) (lf 130307766132963)) (node (lf 114852565098911132447113276) (lf 999907975236206606) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 6912548903) (lf 1080971125033140276) (lf 6912548903) (lf 6912548903)) (node (lf 8486430125394151096454) (lf 9372026958916594040896) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 132506789388457) (lf 1062971569863491678) (lf 132506789388457) (lf 132506789388457)) (node (lf 141304359002337) (lf 8191246171619522560036) (lf 141304359002337) (lf 141304359002337)))) (node (node (node (lf 873787397950718084) (lf 3309885) (lf 8781650099156684619868) (lf 873787397950718084)) (node (lf 1482931) (lf 9297969744653746339864) (lf 1482931) (lf 1482931)) (node (lf 8120885333) (lf 107760126033928) (lf 8120885333) (lf 8120885333)) (node (lf 70926084202605) (lf 1071977664975962120) (lf 70926084202605) (lf 70926084202605))) (node (node (lf 5838725143) (lf 3309935) (lf 5838725143) (lf 5838725143)) (node (lf 138001394393243) (lf 8486258965512056012830) (lf 138001394393243) (lf 138001394393243)) (node (lf 123710025195679) (lf 135802839924750) (lf 123710025195679) (lf 123710025195679)) (node (lf 974935) (lf 1062970465587003404) (lf 974935) (lf 974935))) (node (node (lf 15101075615) (lf 963877533244899358) (lf 15101075615) (lf 15101075615)) (node (lf 12819325103) (lf 9150593961442522431532) (lf 12819325103) (lf 12819325103)) (node (lf 9003074085041039229124) (lf 1044938479656304700) (lf 9003074085041039229124) (lf 9003074085041039229124)) (node (lf 139104664395965) (lf 1153049056546455566) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 2751766537) (lf 1008913531800387648) (lf 2751766537) (lf 2751766537)) (node (lf 1925327) (lf 1080990367828803686) (lf 1925327) (lf 1925327)) (node (lf 7315742819) (lf 90162369495048) (lf 7315742819) (lf 7315742819)) (node (lf 9482770506747171569856) (lf 9445795905419894161444) (lf 9482770506747171569856) (lf 9482770506747171569856)))) (node (node (node (lf 1543626759) (lf 3260743) (lf 1543626759) (lf 1543626759)) (node (lf 9002857885867424759972) (lf 7822131141761518780444) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 14967087323) (lf 127551335628808) (lf 14967087323) (lf 14967087323)) (node (lf 141303419347177) (lf 108856348885004) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 32437673631771) (lf 3473785) (lf 32437673631771) (lf 32437673631771)) (node (lf 68723839311925) (lf 9297933724652820332584) (lf 68723839311925) (lf 68723839311925)) (node (lf 8657838175) (lf 129754385448974) (lf 8657838175) (lf 8657838175)) (node (lf 1153058410315284664) (lf 891797393312530446) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 15235063971) (lf 1080971124227833896) (lf 15235063971) (lf 15235063971)) (node (lf 565315) (lf 8264979113515059462196) (lf 565315) (lf 565315)) (node (lf 131407143297191) (lf 1044942873676283972) (lf 131407143297191) (lf 131407143297191)) (node (lf 140204578824415) (lf 8707745992987516633114) (lf 140204578824415) (lf 140204578824415))) (node (node (lf 12550774947) (lf 963886881576763476) (lf 12550774947) (lf 12550774947)) (node (lf 16040714439) (lf 8855446079352376918102) (lf 16040714439) (lf 16040714439)) (node (lf 68726792478821) (lf 122052099031048) (lf 68726792478821) (lf 68726792478821)) (node (lf 3326217) (lf 9445723861019995635772) (lf 3326217) (lf 3326217)))) (node (node (node (lf 1206988890263601156) (lf 3277149) (lf 1206988890263601156) (lf 1206988890263601156)) (node (lf 2023575) (lf 7895981168451274506268) (lf 2023575) (lf 2023575)) (node (lf 68725987057693) (lf 108863664209932) (lf 68725987057693) (lf 68725987057693)) (node (lf 2056419) (lf 846766893925957644) (lf 2056419) (lf 2056419))) (node (node (lf 1279055281468424204) (lf 3277185) (lf 1279055281468424204) (lf 1279055281468424204)) (node (lf 139100906021045) (lf 1117002670025932840) (lf 139100906021045) (lf 139100906021045)) (node (lf 15504023779) (lf 1153057304628690970) (lf 15504023779) (lf 15504023779)) (node (lf 17114816699) (lf 882808885621522446) (lf 17114816699) (lf 17114816699))) (node (node (lf 99517413531813) (lf 1144021519279570988) (lf 99517413531813) (lf 99517413531813)) (node (lf 1026937276696404162) (lf 9150620990736868098106) (lf 1026937276696404162) (lf 1026937276696404162)) (node (lf 66528037642281) (lf 1062958370958917683) (lf 66528037642281) (lf 66528037642281)) (node (lf 70927023743041) (lf 9445795899922336022554) (lf 70927023743041) (lf 70927023743041))) (node (node (lf 12684992677) (lf 1080987063388209219) (lf 12684992677) (lf 12684992677)) (node (lf 14295916691) (lf 9372063005305799114848) (lf 14295916691) (lf 14295916691)) (node (lf 139104396091565) (lf 882795691481792520) (lf 139104396091565) (lf 139104396091565)) (node (lf 3440925) (lf 9445624786226239815748) (lf 3440925) (lf 3440925))))) (node (node (node (node (lf 548899) (lf 3522869) (lf 9445723866517553774662) (lf 548899)) (node (lf 7583670313) (lf 1144050657881211000) (lf 7583670313) (lf 7583670313)) (node (lf 5839151175) (lf 16576004104) (lf 5839151175) (lf 5839151175)) (node (lf 132507192058031) (lf 1062957271447273480) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 14295670937) (lf 3228009) (lf 14295670937) (lf 14295670937)) (node (lf 12416524441) (lf 8855446047466539712540) (lf 12416524441) (lf 12416524441)) (node (lf 53332690034719) (lf 140754065293324) (lf 53332690034719) (lf 53332690034719)) (node (lf 16712114389) (lf 1044942872669356044) (lf 16712114389) (lf 16712114389))) (node (node (lf 10671579287) (lf 109964250284060) (lf 10671579287) (lf 10671579287)) (node (lf 4362592287) (lf 9298239969427482083368) (lf 4362592287) (lf 4362592287)) (node (lf 130307497681061) (lf 1112518861339328548) (lf 130307497681061) (lf 130307497681061)) (node (lf 141304224768189) (lf 1153030364848504846) (lf 141304224768189) (lf 141304224768189))) (node (node (lf 11342766215) (lf 878307492936286266) (lf 11342766215) (lf 11342766215)) (node (lf 128106595147973) (lf 1008922878186094676) (lf 128106595147973) (lf 128106595147973)) (node (lf 136905372803273) (lf 1062977067421630568) (lf 136905372803273) (lf 136905372803273)) (node (lf 141304358969537) (lf 8191345250811324891172) (lf 141304358969537) (lf 141304358969537)))) (node (node (node (lf 4630585349) (lf 3440961) (lf 8781713149551467921500) (lf 4630585349)) (node (lf 1482805) (lf 1008916277895102488) (lf 1482805) (lf 1482805)) (node (lf 8120885273) (lf 108859637678088) (lf 8120885273) (lf 8120885273)) (node (lf 8657969263) (lf 1071978764487606280) (lf 8657969263) (lf 8657969263))) (node (node (lf 14429642899) (lf 3482023) (lf 14429642899) (lf 14429642899)) (node (lf 1548349) (lf 1008916278297755678) (lf 1548349) (lf 1548349)) (node (lf 140202699612375) (lf 135802974158862) (lf 140202699612375) (lf 140202699612375)) (node (lf 2023639) (lf 1062971565098647564) (lf 2023639) (lf 2023639))) (node (node (lf 1843357) (lf 1135014319085289502) (lf 1843357) (lf 1843357)) (node (lf 17114325167) (lf 9372026947921477763116) (lf 17114325167) (lf 17114325167)) (node (lf 9003074083391570215076) (lf 1071960077420576828) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 9445872513900345000124) (lf 7231862351899992031258) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 7046897705) (lf 1116999922857476160) (lf 7046897705) (lf 7046897705)) (node (lf 128657491869890) (lf 1135043458961997944) (lf 128657491869890) (lf 128657491869890)) (node (lf 13355992209000642732130) (lf 120952453169160) (lf 13355992209000642732130) (lf 13355992209000642732130)) (node (lf 3162371) (lf 8560172059089269456956) (lf 3162371) (lf 3162371)))) (node (node (node (lf 13355901063) (lf 3195211) (lf 13355901063) (lf 13355901063)) (node (lf 1564857) (lf 7084306414808068325404) (lf 1564857) (lf 1564857)) (node (lf 14967070931) (lf 130849266098184) (lf 14967070931) (lf 14967070931)) (node (lf 1153054011731837160) (lf 129749619949580) (lf 1153054011731837160) (lf 1153054011731837160))) (node (node (lf 85232590957989897410068490) (lf 3391869) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 68723570810909) (lf 8855247895680004816936) (lf 68723570810909) (lf 68723570810909)) (node (lf 15101321437) (lf 135805658841102) (lf 15101321437) (lf 15101321437)) (node (lf 8523849851) (lf 1062934181702746126) (lf 8523849851) (lf 8523849851))) (node (node (lf 29140078370853) (lf 878297596391964716) (lf 29140078370853) (lf 29140078370853)) (node (lf 1614019) (lf 8855301945472603127860) (lf 1614019) (lf 1614019)) (node (lf 9076870068535266164902) (lf 1062957272185798724) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 9445881521099733975230) (lf 8560181047596826542106) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 128655344107682) (lf 1080980471888609364) (lf 128655344107682) (lf 128655344107682)) (node (lf 16175079631) (lf 8855464093750886432854) (lf 16175079631) (lf 16175079631)) (node (lf 68726792429613) (lf 140746078404616) (lf 68726792429613) (lf 68726792429613)) (node (lf 3260685) (lf 9445732868219250393148) (lf 3260685) (lf 3260685)))) (node (node (node (lf 9961593097067773902854) (lf 3211615) (lf 9961593097067773902854) (lf 9961593097067773902854)) (node (lf 3825639465) (lf 8855220867485170778140) (lf 3825639465) (lf 3825639465)) (node (lf 12839492374438441861148) (lf 120954265763852) (lf 12839492374438441861148) (lf 12839492374438441861148)) (node (lf 1859763) (lf 999889283538255884) (lf 1859763) (lf 1859763))) (node (node (lf 14832345243) (lf 878296495538143256) (lf 14832345243) (lf 14832345243)) (node (lf 106115557138605) (lf 8265096200508301541416) (lf 106115557138605) (lf 106115557138605)) (node (lf 1876069) (lf 882803944261713956) (lf 1876069) (lf 1876069)) (node (lf 2072701) (lf 1044938474622779406) (lf 2072701) (lf 2072701))) (node (node (lf 125905424130181) (lf 1080971124630487086) (lf 125905424130181) (lf 125905424130181)) (node (lf 1026937276495052932) (lf 954873085050912832) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 132506789404901) (lf 1112519963132674118) (lf 132506789404901) (lf 132506789404901)) (node (lf 70926889590849) (lf 8560136017098110894116) (lf 70926889590849) (lf 70926889590849))) (node (node (lf 129754989961380) (lf 1135030264486920288) (lf 129754989961380) (lf 129754989961380)) (node (lf 8043744303020015894674) (lf 9298276032309361573990) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 1135039063399415980) (lf 1044925280483049480) (lf 1135039063399415980) (lf 1135039063399415980)) (node (lf 3490079) (lf 8781641078763290329156) (lf 3490079) (lf 3490079))))) (node (node (node (node (lf 1335429) (lf 3473719) (lf 9445732873716808532038) (lf 1335429)) (node (lf 1369155863667130412) (lf 8855139800492854706200) (lf 1369155863667130412) (lf 1369155863667130412)) (node (lf 122609976631495) (lf 90163376324616) (lf 122609976631495) (lf 122609976631495)) (node (lf 9372026984762366017742) (lf 999907975236206600) (lf 9372026984762366017742) (lf 9372026984762366017742))) (node (node (lf 954848893111255172) (lf 3195245) (lf 954848893111255172) (lf 954848893111255172)) (node (lf 1531963) (lf 8855473069064303984668) (lf 1531963) (lf 1531963)) (node (lf 69825364451359) (lf 98417296834574) (lf 69825364451359) (lf 69825364451359)) (node (lf 16980549813) (lf 990900775847247884) (lf 16980549813) (lf 16980549813))) (node (node (lf 14966841503) (lf 1026927927893983260) (lf 14966841503) (lf 14966841503)) (node (lf 8523341883) (lf 9372080988917983051816) (lf 8523341883) (lf 8523341883)) (node (lf 130307766132901) (lf 1112496872717058108) (lf 130307766132901) (lf 130307766132901)) (node (lf 141304224719085) (lf 1071977664975962126) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 11745419399) (lf 1035935129162006586) (lf 11745419399) (lf 11745419399)) (node (lf 647235) (lf 1117010368754810966) (lf 647235) (lf 647235)) (node (lf 9150666052579048063176) (lf 1153049059969204328) (lf 9150666052579048063176) (lf 9150666052579048063176)) (node (lf 141304224751841) (lf 9445723847825856102436) (lf 141304224751841) (lf 141304224751841)))) (node (node (node (lf 1351813) (lf 3195205) (lf 8781695136252470034526) (lf 1351813)) (node (lf 103916265447589) (lf 7896161310237346398232) (lf 103916265447589) (lf 103916265447589)) (node (lf 8120967193) (lf 120954265763848) (lf 8120967193) (lf 8120967193)) (node (lf 8657969257) (lf 1153049056546455560) (lf 8657969257) (lf 8657969257))) (node (node (lf 7895918115861830975622) (lf 3473779) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 68723839311931) (lf 9150620975343705309214) (lf 68723839311931) (lf 68723839311931)) (node (lf 9371954918371161194702) (lf 122057803939854) (lf 9371954918371161194702) (lf 9371954918371161194702)) (node (lf 8121032761) (lf 1071984262045827084) (lf 8121032761) (lf 8121032761))) (node (node (lf 15101075609) (lf 878304193193394216) (lf 15101075609) (lf 15101075609)) (node (lf 8657575997) (lf 9298023799943902789678) (lf 8657575997) (lf 8657575997)) (node (lf 108203214782563847118798886) (lf 1153057306910392380) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 2089087) (lf 8781388854094412939290) (lf 2089087) (lf 2089087))) (node (node (lf 101166412513444) (lf 117661167542358) (lf 101166412513444) (lf 101166412513444)) (node (lf 5302181903) (lf 8486511196778003169364) (lf 5302181903) (lf 5302181903)) (node (lf 1941739) (lf 130849265778696) (lf 1941739) (lf 1941739)) (node (lf 3318163) (lf 8191246184813662093372) (lf 3318163) (lf 3318163)))) (node (node (node (lf 1188963496369373188) (lf 3342667) (lf 1188963496369373188) (lf 1188963496369373188)) (node (lf 1564851) (lf 8264898035527627112476) (lf 1564851) (lf 1564851)) (node (lf 16846119067) (lf 140746078707720) (lf 16846119067) (lf 16846119067)) (node (lf 2023669) (lf 846761396367736844) (lf 2023669) (lf 2023669))) (node (node (lf 981886983952629915) (lf 3539325) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 95509714816837451367415836) (lf 8486340035802906968104) (lf 95509714816837451367415836) (lf 95509714816837451367415836)) (node (lf 17248821469) (lf 140754065293326) (lf 17248821469) (lf 17248821469)) (node (lf 8523833435) (lf 882795691481792526) (lf 8523833435) (lf 8523833435))) (node (node (lf 88253503491431971867082756) (lf 109964250415148) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 1613893) (lf 9150666023434607001652) (lf 1613893) (lf 1613893)) (node (lf 66527500755045) (lf 1071964471440556100) (lf 66527500755045) (lf 66527500755045)) (node (lf 70927023841401) (lf 8707854079378573721626) (lf 70927023841401) (lf 70927023841401))) (node (node (lf 3020201997) (lf 1026938375871692886) (lf 3020201997) (lf 3020201997)) (node (lf 1843401) (lf 9298276023513268551766) (lf 1843401) (lf 1843401)) (node (lf 13429788191944845590572) (lf 891797393312530440) (lf 13429788191944845590572) (lf 13429788191944845590572)) (node (lf 3211535) (lf 8781713131959281877052) (lf 3211535) (lf 3211535)))) (node (node (node (lf 1237139) (lf 3514795) (lf 1237139) (lf 1237139)) (node (lf 4362543129) (lf 9150422815860589019164) (lf 4362543129) (lf 4362543129)) (node (lf 139103053766813) (lf 127550328561676) (lf 139103053766813) (lf 139103053766813)) (node (lf 8389599349) (lf 1153011673150554124) (lf 8389599349) (lf 8389599349))) (node (node (lf 1548445) (lf 954870333587488792) (lf 1548445) (lf 1548445)) (node (lf 103915996946589) (lf 8265105207707556298792) (lf 103915996946589) (lf 103915996946589)) (node (lf 57731139018789) (lf 990882084149420068) (lf 57731139018789) (lf 57731139018789)) (node (lf 70926889492541) (lf 891820483057057806) (lf 70926889492541) (lf 70926889492541))) (node (node (lf 6641602578041397330052) (lf 878304193998700596) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 12027736546106338197510) (lf 9298113881832055013440) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 136905372803303) (lf 1112516666074136668) (lf 136905372803303) (lf 136905372803303)) (node (lf 70926621089889) (lf 7305793448880598712356) (lf 70926621089889) (lf 70926621089889))) (node (node (lf 4228243471) (lf 1080989267981631588) (lf 4228243471) (lf 4228243471)) (node (lf 6241820741) (lf 9372081032898448162936) (lf 6241820741) (lf 6241820741)) (node (lf 69826572574823) (lf 882808885621522440) (lf 69826572574823) (lf 69826572574823)) (node (lf 3309861) (lf 8781650085962545086532) (lf 3309861) (lf 3309861)))))))
set_option maxRecDepth 524288 in
private def p41308 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1fda44fc89f11a6465a8f2c40723c7473c33d51e189ee176a8efc03b09f61ef28cfc35706ed1f2e3d8919f0c49019646287cb00c701940008062a3bb0e6c8e351db87fe44a28ecc40b080a470a8ebc40d23ab0d5c0208376a24f1adc89351d38c960f928e8c14d0309473e1ae85c7076d47362e491c8a397054c01751c98b8e19ea8e3c65507c945262279148a38b470c1db51258d6e44928e1c5c30b8219ea8e0d16704e21b243da51bf89a211ca8dec101091541ee83d889ea37706e403051b988b6037a8dbc15303b145ce26e9172a36b198c337873aa36719348d8c74b0c4946be26b90d2a35b0d7433d51ab889e464a8d4c0290139469e060805ca34b05340e851a3829a05fa8a8c40f22a146862668476a33f07e419d821ea33b07940f18ea48fb720c43ed519b87f2027c060805ea33308dc060809ca32f201410f51798b8a07648bc81d490d7234c43551958b8a076401683b6a32717141db5191889e13128c7c44f0e961354262518d8b8a439a8c5c0810e7946260199180a30f17140ec518588b603728c1c03300dd46061d1916aa2ff1adc35984bea2fb098433b8552913322641b247e980da1f443e988d111a61fa43e480d1001a0182363c6c70cf545ee0198060a2f305340fb517782363b428bac14d03b145ce3a584c48e471c5c391867aa2e306c485a516f83de05340c1516d83ce45ae8b1806ea2d31c1c0f680ed0bba41940385167868a0d2c1385165846a08cc0175163a0ca17728b0c1af02bd42ce01981b92165457e2a38397071d45763da861b0f5d202e43d880aa2b701042068370914b063c82844c790f62292261c4c7075a130a8acc3af076a13028abc6190c260eda8aac0b7084943d6359833321e91d5e3598756a2a70bcc8a8c6e90e69453e14c81c4a29b017c3eec7dd11a21f1a8a5c25b04ae04828a4c4d70919217e42f83a8a28f0a3c04e514585ee027285dc6b12175450e3ea8061228323143e546d38d620a542cb86d2a27f1ac4369513d91a6227a841c6b1210544ee14d9082a26f166489b42a38452033c151513984520a8a470c8e311c144de35882990d9944d6226810d01a144ce890806ea2631f7c41fc8d3107d44be424889ca25b1cc4246512ba0d21f42894c34f224700ec891806ca177167485d5127817644961f58426a2470d8c890c7db1062211a88fc84d118a1f82409c8cd102520964718824a1fb163c87e511d8516071288dc1990aa94466287867aa22f43fc11d50f38d620a6487951158d62164c36651138d6243ca888c229063a033c35482870156205a887c69b0bd61cca886c6710e6d442e19b8622a213163c0c350bf85220cb41a6481782261fd612990bf0fe91f0e3e188168477089c11d51078d661b8c3a951058bde1ce2465c8cd1195440e7bb81e31cf1440634d8736a1ff204446450fd8d3617ac297866f0e6543ee34f873690731f0c41c4891916e224287cc6b10d2a43dc12c86cc91731ac434c828f0d991f163e288b90cb943de27785549023236440850f58dde1d5a0d5c277044e06cc0d59075047920663e2881904a5222e471888aa1e71a4c36648b5916e22d2878c6e30cf543be11886b30dde19ea127c22f049d0c6e18d90ed8db60a8611482a0a1d71b8c3aa50e98b7e439e0a681d28e7b115406e47398e7a198439c50e58d6e02cc1f58424a1c71ac434a8a42a1c31a6c39d90df8cde14c286dc6b121b5437634e873a95eb1ac457a45398d6a067427985528a6714cc3318538a1b70a6434b86d0a1b32e245f5878117dd435e5c58bf90eca2fea86ace531e3203b477a50d38202103424550d18236433e04080dca19b1a8429750cb852e071244cc8450ae21efe3df8898a19342ac85690c7914221064628840a18b0a440e290c384ca0d32860c2950da542fe466881c871f0d641c750bd8d6242ee14c86d2948f291c133875896071adc30983b707e212dc376842504ce1d5a57fc6610ce2104a525c74b09b218941da84be948f1acc21286710ea5071e0cc85568387070c12c81c694870a643684a419482290c523842d14952bee14d86d295eb0a6c3684a45948a2c0c586842d15f529165228aff085e2bda522c43308722bd2520ca3f148a10bc5204a3f886610e451f50b989b6131a85bc6950d9542d601c81df216701bc858c21d215f1f4c4698804a15b0d3c27d803706c91ef603787d50f7a21041b250ab89f6176a854c7d7214f22b443750a5869e140c01e8364a14706740cd8622a14300d40d98060a13f16fc1db509d82ce426e42287ff90f61ffa84cc4570cf50aa6154811901b5425e0768476a12b191c2dc85f4a1270144848c20300f1423e2bb85310c8e154a846c45b076d418e01c906300df019c037508b8ca217d2844c03d210f06bc842c04d00c1420e34986ce80f301a403c5081853206fa83fc8d9117521264688848a0fb1fec83dc8d30f9141e631885daa0ef1c1c567507584a6203c4718818a0e700b40128547071d41c6016801f06e541be0288078a0db1f44835c8d10fb941a646887e8a0cf1fac46987dea0cb229443d87d8a0c7058c3ea87fd918a1ff2386c46b0d121c32830c6b5033209c282fc3330dde0ad282ec6b30c3a416e0d08558a0b315742748506a0af09d4113815d059608e282ac0b30849414e02b8392a0a313a429f504f876605ae0b58171005d) (q (ReplayFast.packedGroup 6 0x1bdc23c52cd87d6109293ec3c524f94b2e2dc86430be94b260dc8061258f490c1b152c580fa0352961c44b01a94a262249288a5831f6c03652bf8fa201b295ec37d25770d8c95cc84910794ade27f8364a56b13dc1b252b38faa450484252b183f243a2957c32f23e54ab62528879109d4aae425921100d94aa62fc92a78d3a1cda952c8490f8d4a8e01b92a1908249c294fc5db114221041b2529d8e9612fa15ac6f305694a6e1389299816a02e40175297a0d601da94ac6fd0c7a1782949c6750a6d4a462a3838aa11b0f44846528fa3e646da946c4f706e54a2e3508530a513132c23a528787f2467a8f0d1e106e54a161da88c0a5071bf431e85dca50300d40d78060a4ff10643e3884906f949f60239090a3b7053c8ed527b915a223293cc0f3219d209e1a08827106949de31484c30a7610541c152758892217a939c03b24e30ffc1b1526f829600ba936c0f3248949ae204867a905b20b44755269874e11da8afc0f322bd499e28c852d0cf5499622d88c0a4c71d2c3d852618a760e0a922c03f2489497e457860ca4bb0fe423a525b81d20056834844b01aa005440f52598a7a0dfa92bc37f0c1a49564578850a4a700cc036525180760d8a927c39722b549362e2924b879e151c3115249808e01da8f2c1e72305477e06380c904e1476e289854309e946ce45a881ca31f011c02f5173808e01e28afc081013d44d622884530a3219ea894c051224710641be50b9840641ba847c10d117e003403b5051a352461a581c5ad0406183a525c547071d291e028837c947f011c3e8906b00f123c611891e491330d3c44c48ef8c322c0a471c06722452366277908e91af019c8ed48d3869e477a468c1e7231123360339128918b0f4452547bd869e1ef2461c3d1236523061e89172917f01ac89a48a58d5a229245ec3c9217122ee3598a46916f10fc51f48858d5a41422a0c6ad0a8114fe356853e86c70d3c1b14367869e0d9a1b0c34f06c10d961a783648d831aa436047458d561d123a1c6ab0e850e0e1a88382854b08a415240d780d6035a06ac06b01a9034e03580d286f70d441bd438186a20e021bfc35106fd034603580d080f701a403d4239844e08e211ec227047901d6034807480ef01a403b437d86a20df2036c06700d901c6033807080e7019c039487f879e457a41dc3d1231d20b641d882c90bb233442e481b919a206a418c8cd11091f0641887c0900320c440047e790621f9a1f4c8d307d1215646988548033234c00c47fb91a61fea3f8c87f0fe116de45b85b6910f22dc44348ad91b222ea454c8d911ad220e46c8882904f236441347f391c61fca43dc87b11e120be43d882e913722b44774867915a219a3ddc8c50f75225e462889690cb2314432484d918a213242cc8d110b1207e468881e8f6f23443db487591a222a2431c8d110e91976461865c90c3230432e485d917a197242dc8bf0cb916de44d85b687d3218c1f4485990c20fa21d4c85b0751215e42c83a890ab215c1d4482190ba0ea240fc8550751094e4108252903b207c129481b903a094a3dcc81b04a500663dc80188f831f0400c47bb8f7600623dbc7b7003141be1df806920dd44ee358913a8da71e9c369511b8d6a446a8aac3f322a943ae35990eaa22b0a6488a50f98af243e287bc6b521ed42fe3cc90be95f71ac457d50b78d6242da860c6b12181290e3588a42838f1ad40e3439386b20e4a1c5c3590715414e1ac90528ea71acc3a9475b8d661d6a3aac6b30ea90fde1ad83f68da31ac436846cd8d621b32365c6b10d951d6635987588d9f1ac436745558d6a155282dc6b520b5156635a85588aa31ad42a850578d1e415a2a9c6b50aa5155e35a855687230d641c8438d86b20e3227ac35d09e90dbe1ab836e86eb0d5c1ba437386ae0dca839c3cf20e5415635b905488471adc211442b8d6e10aa212c6b7084910a635b842886ef0d5c1bb517d8cda45f2874c1f121d1438e2c990e2a48f0fe424548ab915621e64568878a48b09c406482430139490e41f87c8a3ef01bc3e9c7d311a647da1bbc043081614b41bb5241879e0eda91fc74117f54876229921ca47b10641d4837d10ae234c425523b875a122a457c87b115d48e628885210cf548de3a0860ea46b00fc0c147bd807607ac28187bca4671ba40eb523186ca431c2ed522f8862017a8adc35722b548b602f87cf90621f3a915c6bd174948a634d8734a44f1c1c23b5225809a45ea83fc2530cba41fc40d4189837a09c20c0c189003e0602911c69b0e75488614482930139487e1f68460a43b114433d521b80761ef290cd1c30c3d208e129883b1045485e01f91d08fd7234c3f551b78b8e46da1b8c35706e148560dc8062a4271f24908c8d30fa5483e0b981c2a41b0d6c1db520b86ae010c1b952098066465a903cfb30dfa3ef282fc23120bd48164d789bb0ed226da437c86f115a210a901c43b08f148063768756a3ff1c1c2ee51fda1ea18928fdc033037201bc85782228fd300cc3f44b1f96362c3c3b48b1ea3f342bc10f51f78f92017a8f2c48d09161ba434e91e4a3eb1af475a42b584620cc415a51f384620ad28f8c6ff0e0e3c82213c6b7084d47be2e4867aa3db05340eb488f919a223a8f5c5c503a92036418880ca3d30fac33d51e789ee15d28cbc1b9210945d62e29174917722ec32e47f790fe) (ReplayFast.packedGroup 6 0x51ce2c286d0a8e3150c368546fa6ba51b683388bea8d7461c8db8233243951a630e86170f552ef60a183b5075a11f439087a10f221e8c30f94691483290445b8bbb977610d42188bc297772ef421d8bd0916f10f445b843717754f462bd90f6817f0ec40148025003e02fc3734bad807e028404f822f27a12eaea358bad175615b45d84bad8ad615bc5d6546b95da2bbc2b48aeaa8d31ad4228844f084a098c90e854d0845519e7f59465a412385aa31c7d100dd51869ae8de4a8bf0f2c32683e4a8bb011c94bd2970fa1516e0f386310bb9516608384c0a8af03fc1a48142a5434a843ea545581d2112c0685453a15211d2a28c05106fd513ea1d9182a89b0ed406c81d8a8970ac41598754a8931d042535163a2c601caa23c45b02361302a22c70708f1510e2df81d6a88321bc23c543f87fe50f61b1886f08e950ee0239173041645ea120c241013950e607094378052075aa1ac3ff08e550ce026837ca86303a4a17c03b00d950b6040942b85560382a14c17f0306162c45c4a438b3a290a373c02f22ca066c13846e58dca1b9c1db432386461d0aa13c01b004a061aa12c7b30f621a4c52153e5807213f49f2521b869e486aa11c32723e5508636b8742a83f0b3c11d541d8f1a0cdc30d90eaa8371a7c37491f304ae0cbc874824ea8331d9418c8340a82f198433284b1084a099c3ab54158c2a1d628abd1570ea9504e2dc85f6a8231b8c3ab540f878e0e641b783710aee006c1c7540d8ca20f928d0c44923414f4e034810d089a4f4c03b540b889e0f441db5409807207ac037540789fa418aa02c5710f7e2142a01c48b0922111c37b93ab903e22742ee5159875e456425f83390ea9433e9d590cea8030ed42fa53ff81ee115424553fd876a122a9fdc4d5253949ae208926aa53b0f4494e53f9a52e1f1a9fbc0e9089611d29fac3a927e7429c23950d181e643429f8c6b10b414d262fd85f50dca4d229f7c7bb0fa94e96944844927494fb639284e3091a0ed42f953eb820e1312400c801114d4fa689e85daa7cf00cc9f2c5db27c7419403753e1889621529efd35b0cf54f7610e807b27b741ac401439186b213c4277802f07220e3c1e69154a38b0d648e253d9879a0e3a918c34f09f618ec91853d7806e49c29eac5b90c494f4e3f3885ea7731a8c9dc53c983664f229e8c07f04e1497e92f8820a79f0d9442288470ffe1f3c9e6c1632797003c0305089806e42229e3c1e1278d4f2601a84fd26e641f683e8162a78f16b49e1939aa137426c0b153bb8f9e0182844d3bb21114e8e22c93a2a78b116422b93a6a787131c41053c1807a140c1b353bf80a20efc03b53bd909a215a8cdc03723360d8a9ddc7c90a0620fc1b253b982f2093a8e2c3cf23894ede101807aa1230f1484853b584f61b029d9c48d09161a74372867aa7631f044238364a75f122c1fc8362a75b1bbc1998754a7570cc407053a988be11749d3c5150a4e19ea9d2d0a707514e8e2e483b6a743183445787e4a73f0e2c20f867aa73b10b41be539b8a0641e29ccc41909494e5e05d8428a0f316b483c53958d3614c29c9c44f213d4e461e0881ea71f101c9a55315829a4c521f9c3f3084d4e3607d808101c149fe1dd927ea717113c24453898f924844929538781060fde20f83f682db05b40175385889a03429c1c53907254e06021845f08ba499c8cf5259877a49629bfd34b076d4d7e1a8935ea6fb470c846532186b24c829bdc05904e14de603b906d00d94dde395840f091d4dd62dc908ca6e706cc8425371a69e01b29b7c5c521194db60e981d7032a4dae197820894970f3c5255369899a11ca9b3c5470b454d963ee80608a97152c1c8536383be01ba9b0c15309e94c9634c9324a69b4d34837535388324d4a9afc3ff11c54d761e1810d00f54d6e04e86a5013d4d6655185ed14e14d5e20c928926764d4a9aac4e309194d4e1de853d06f54d1e01d81df268d4d46037934fa2420d929a6c7df242201ba9a5c5bd269316ec33d523f8d7a48fa9a3d133256d4d1604e809f0d4a093a9a1c1530a694d0635e86330ae94cfe1bf81f90a76188a99ec6f708e54cee426886ca6731efc2ba533788be433a99ad21d0cf616f41db53178c8616e428f9316a66714748eb487790aa21da998c357076d4cbe22f82b301c14cb61e19172a6570ffc964532980820dca976c3c325d94c9e0a7854509e94c9614786cea64700a40c153218b724902958d2b100f14c7e295920aa5df4bbc912531da56241ba98dc37f223e41ba98cc03303be06bc8c187d90faa1ffc8a0884122f6018c1b1800f01820fe4053c15f046e0286053801d01414c5e8ed92f8a62b07c40c1531383be4c460d7930fa3064c36909917aa617003c831530983b617d2983c1db00dd4c1601981b3256e490c8bd53038a2a149c1b4921d091e4c062f383b6a5ff117433d52fda42601ba97dc88d1106141a97cc5f325ef1cac906c719243a483433d528780824a1a97ad2ef24114bce909806ca5e3077c84492efa426460a976c10d00ed4bae2df85f4a5d314ac8eb52e788322b9a972d21100e54b8e1f884b708494b860238060a5bf1f4403952dd808614ac8cf52db8dc61d6a96cc3330dde1d6a88cc51b22314b5e31a90b2a5ab13bc2a9485b8a0e221c42d52d38f161cda448c89110394b460e981f90439450e8a18072a59f))) (q (ReplayFast.packedGroup 6 0x2920b5c667046208cc1da81d70cee098453e80b502d62a7c324945f073204eca3e87b502f61c9429b4ab5806e017a0d5c03b00dd05ae1188233076a075c130825504c608d453e80b5076206ac86581bf0c9205ac02d85470732167a0d5c22f242e06aa559c047229a01e20d5c0b514fa08cc1da823103ae06ac326813b0f6a1ca40fb4a7d816a114422783b1075a1ac414d8a7d11aa040406386d120aa19245598491012a022c0178ab500b60e649484ab5876a0eb42a482050c452ace32483b5075a1e2c30f858528bd2ac6102820704e12abe081872909212aa60d88b12953f14bc0f8853494ff144453f41ab8e4a06aa53fc54326c129f6390869714f70404248417183ce05c205ac101016929e628184fd1d2d29567838ffd1e9e2936834906b0786423a51dd05f28461eba51ac645282528ce27b8a1e9463143c90e4a2fa6ba51bc3ef800525c928b602380511b6928a69219084943f00ec9b84a1d816e00ba46ac23302a648720e7c1cf28d5232e20c8b9c866315341c941cf876a0eb405fc6b50d6618a205ac455017e02d40e782b506921ca41878a1d143d073e05a844f08aa02fc8a583b503ae00a400f814d143e4d120b8c1e303be3de205cc7111d16077473d40b58172113c22a80bf039e05c405a8721145a124409581ab0d4a1a5c184915d22f105c62278455017e02e40e7914b003e05c48c38205037d073e8a582b5066207bc090826b037d02e605f8455089e0ec44658a2901720cc40e79299024102e651488cb017e02d43908a2f092102d622a844f07622354090826f017202d4a3581c9005d28be05f847d02561a5c32687b49453232c05f8455089e0ed450f82b503ae07541198153040e0484137921d0e42124434b812b22b9287e22a844f07620d24394830f0616124411786a50662048413780b9016a472c90e48cb88aa02fc1da801f1196075c15a83490e52287418748cb919602fc2278455003e288c090914b143e0d24394849104de098c1da945f0c9a1ed434b947326c2487250fc8cb145202fc2278455003e288c09080bb04de098c1da83ad056a19348c393ed0c3a07dc82993610086487439084910d2e16841ce8a1e919702fc2278455003e288c090826f04c60ed41d6817b145a487427788cb0c92143c31181cb03ee0d243948309143b026c24848cb889e02fc22a801f144604841378263145a48741d680bb119611442298a1d274e0e74a2f4a1d943a517a514c44f017e115400f8a23024209bc13183b5075a28a4516921d09de193430f4a2d8e421a842484a29817e113c22a801f14460484137826b04c6452c32693ed145211f43948bad03ed01d6023807494530ed41d6861f089e11548a584910f561a5ca38921c94470cd4198918694431a5c3684a1f943e288451b84331475288621b84351749287e5ce8a35087e2e7a50ec17b06da14ca46ac269066a51aa465c54d20a502fe5de8491081e02fa459c1e3290d22c60dc81b11bf11c460f381e103ca39ba152c1e7290d06ae1da86450be502fe5de814308aa114c1a49423068a0d2c05f8645282607c4a40946b040a517c0d5947328ed06ae0df83b50c8a17cc248945f06d25204127941303b6172c1fc84550eba17f423194690356287438882a50c8222cc45888cb1152235446f8ad515b61b6c164867f0e15237e34293b491ab2c6c56c8ae30d160b5c36d870a8e23287c3888a4d144628cc51682d7019e2352388c71105062d7c5ae8ab516a61904356818f063a02ac11491b28e230a0c113871117f22fdc5618b750c821ab40c7831d015646ca388c68b05ae08ec38887c311bd287e1428a1f0d8219fc3428b5b087e28ba50fc8cf116a190450f8a29146210fc5b44a1f944210fc55c4a1d8b96287453e8a5514fe190453d88cb116528762e58a1f0c8222cc45888cb115229e453d8a5f087e287253cca7915520b1436d868b0e1529ee14286c10cfe1a1453d4a1fa6b2287c21f8a96835706fc1da85f309220da412785cb07f21154231855b0a6a19dc13880a903560a945578ab114524d642b38a9e95632af42b38ac0955f2dc42b38b6c9453033c46a82c905862d8246acf41290e397a152cb171562299456b8ae10db61a2c16480cf054906ae22a846311aa15bc2b28abf15422d745fb8b6f019e0c7416b868b19ca06ac6ed48d595be2abc46a8a630ac6299a46ac0cf14522c6c56c86db0d160b24152c70f054a209446a4a298ac62c2421f8a28955f2acc2b18aae95bf2b8c2b18adea90f00ec8998362a9030ed41d6947f8d6a1acc30f40bf8c9a02faa3dc0e700e151d602b838e817f050ca3a9477177a1154229834928460d141a583b5075a1eac31186b3040a51ec05f81d728fe520427a921d046a08bca42c03f013952060a1947706960d143d586b328fe05ec0bc948104e2520e03f809ca59300dc9645481846a0272a3fc143069207daa3ec3b104c6016c8b2547ba8ee1eac359845508a60d24a118451089e0ed41d8947b0856098c05e80b7243a054c0eb84f5005e05ec0fb547ba8ee1eac359849108aa114c1a4942308a2113c1da83b1075a51ec8aa842504c602f490e838f02a6075c27a802f06d205ec299547b88a2113c1da842504c648740a991db28f307dc0eb5477876a0eb43cb87a70c3d51d60a1834b177a1154229834928461ad4a35946928be) (q (ReplayFast.packedGroup 6 0x74c0eb946900ba0a9c0608209028609ac1ed8121089e537a6abc64b20123c1c10194b10c5608846ab821ea1fb35546ac873f0e823ff4269844f079212fc8e7848d09161cbc38e91e8a0a7113c1e494da9aaf3a640f18fb903b6469a536c1af03be088a069ce9901a63ee40f191830fa241ac536900924fa3c1a536ce9901a63ee40f1862b0c961934801900b14ab0cfc8fd44ab8556036a069cff50956034c0d781ef1f0d034e74c94b103b618ac10e8223062a07e48c187d522821f4483487d90ffe07bc7c38a6d14aa354c7a780e90896034c8c3900929563c1a6a9c0f92859295615b80331aae354c52a4a6d83de3e1c0ed82b70066355c6a983b5088e034c0ec8a558052051400f906302be08dc13a868f0476203c52a805d009301248294a55818203fc04e40d38676076c019829f05560bac1788f4f01d2034c06a8107001a017406080a107f2050c264915c89573a647fa80330c5629b41d883b5088e469c2558feb009a295487e90b5003600947c3824728d205fca138f4f0b1e03a4801806d2426519a52ace99234e00cc0fc90e703a652947c38029028a007c3ec87d503be1ffc8a0815f00ba03fc8cc44ab9d32469c22383b507620eb4a5880330c5653640fc90e703a65234a528f071f0e0f840128f4f0fa21f5402381df071a03a452a9141044612e4255805d067603fca6254d99d32469c31590fd216a008c00d802500b23e1c123817f284e163c86591b381fe52128d3c1a5035e3e1c123803f234543f674c80330c5642d47c3803f029a51a40eb802f1e9e0a7c03e80e923660352536ce991fea43f47c383e103be03fca168f4f01d229b287ec0ff007e0534123817f034a061c74c8ff5006650b47a780e9089601b43e887d520d2450487e829f01aa01f400691a7013943f6182830d0f4643f2a58ce990066201490894d929c23fd4037806d03b6078c07280e91f723d3ca589468a9c35384a6c8e9900662014908814d00de078c7dc81db100e4504123803f030e05fc2c7900328ce538ca72c3590cae0f1c8c954e38e525282a70c80320d6113c22a8ffd1e9e2d4c78354df891a122c1db872f0e3a101c8d654dd847e06f40bf54db89a61312a6cc80524223a6401993631f0d535e93e820327b55356a59918696a70f0c5a953dba7b60872a69c3b30c514b1614f92c4a9a323c407042dd867e0b72a67c1950389533622783d1281651641ac8feaa997076c87354bba97601e2a64c05124b1531e1d9802ea7f34fe402f54c58182050aa61c48101495306040927908ba1cf49ad8413013d52fe123830ea97b1af42688ba4a9771f94457860e8a73009429c838ea6e700d49b954b9877a508aa5bc5510aae19bc8db91cf04ca116c8f954b589de1542a59d0f50c5152c61558081076a0382a57c6bd0ae552b60269085254a4962a55c203295342c403842dd8e020b72042c085022e0372a53c24702fd5296a5281db03be439c7c354a580de01c401c80ed1f0e3ee4a51c1ef21cd528607f8349061d034607480d0a93f42a4038549d83ea16fca34549b8a52145c33d549985de0602a4bc27b047952561e3839ca9271c1c2d69162a923063ca48414b807e091c0c280290466052c922549189d21502a47c2fd0e71523615581d4a8b30efca2c548b8e62138408185f9091a14a428b921ca91307c48f645b58b5a16d442d533f80a241ac424933f00f151e60c18181029e092433d5477809a1064956837ca8e300dc1b1546f872a0dbaa35d27b11095166424906b00a2291c03b841528b14c160239304a8d3053415581d6a8a70ed42f2848ea84701341bf53d983ce01ba9dad21d0911491e0729246a303079c8c0486f86c621bc239537b908a131c2ec5371817610929acc39506e14b9623b92c1a58221ca948c4d90ca60f92920d45300e5485e07488d6a3ef0e5c2928372a23b060c0c381992239472e4208360a36744ac036515da8a601c22a5c0590a95453602b937a951304942604a8395062a24542508f81ce2932544c4391511414e02588189cdf00a400f80a29cbf05340c34ce5a3a207da5fbc35924812ef6274907e973f0f3c9484b758166109a5b8c88311912b060238ac096df00fc0518b6d805206125b4c41516bf0efc5234b5d80ca1f525a9c10d24912c6e0f48072962f1cc4397852e961304140504ae389021a743994ae1896a0ce43ac4adf95be3b7c77384fb1dd12b7e56f84ff0a063caa56fcf0709fa3c1256dc42727b2109256cc6a9050e02ac40d4abf884a290253ed2670a63010c8cf430b808e4fe403040b982e202e20b5c103061502d629887290e4205ac53e80b508aa1934a40813b0f661d3482f8abe95af06e45224ac1806647da51dd05f0c4914c6560853102d629f41da8a3b06921ed43d7915d0c8a19243598615081e487446a936103a607bc2994abf94fe51aa51dca7d08aa114c51d80b502762afa56acf11021a3d5a298c40d0a622b0253fc20523bd14c60b5872114fe1c94557845108a611541da83ad15aa467c29892670c9a520253fc3b50c9229fca40921c95ab1c942298455076a007c0218ad503ee074a56ac20703ee47cc0eb45318a62054c2778ad50c3e417ca3c4ad58f1a07dc3148ac383ae081c8f94ac1955e29f405a845308aa124451d8133157f1ed48ae864522f105ae11a822f02d62af6080840d0082) (ReplayFast.packedGroup 6 0x61c0c281db034a2d7403755519fc213c4aa68fbcaa9f13c47de84e11f9e55361ff82a491c713c47de834f285e238caa684e12a9d55363e884f11f7a5534aa7c3ff1f9d55361fc81010916113c22a8fd71e92293477e4089811200ba23dc47b076d4a8e95187d4aa970fe4a4352b589e23ef401b85bf256955260f388d2aa8f0edc8d6c35b2359474e1e591d2aa8b06e49dd90acaa8702048cd551f8d2e1b2a84dc35723251d0e27b920a89e33a3c019909b1fc24f643ea914109e23f141ca8efd008e1d0ca8f917aaa8313dc83c44f1a1363f84747803303ce4f64a9d87d91fba131c1cd953d1efa13c47f190792a7f13dc994553d87361494905553b8066482490993d8aa730d4422483bb103d54de25a8756aa6b13dc1b7553188b64342a93c73f0c3d426e74795271f9e426c7e295311fae54d442987cf272248247ee5535a1363f14a99c04d224554c6a938fcf06ae54be22783c9213d54b61cd940caa4f0104a968fd72a523f74a9795271fc554be019909b1f8a0d5c2dc908d1e9203a403687d522824822a96d09b1f8a013402095291fba448ca95c8530f9e4822a94c39b0a3a0dcaa93c03321363f14a91c1b929594aa602687d11092448a84dd09b078e548c95483570b7e17d42fb85270dca1cda954d523072a0f1c84d83571a7e34ec32886470a7216fc0eb83b703a60cbc37991f308ba4e9c954836eaa4b16fc0e95523872a4c7c7be81af03b600d4747806f0faa45049708efcaa430fe4a2ec04126b1426e8eb909b1a7e34ec2938515269648741e39330a1370d5c2288d3d878e427a15ac39507c9036606c82b49a73426c1b247ef9f7a00dc3f787c9107e49c23f7c4490786011c03c81f900ee043c1908107092651747de8037069e01a469c8d3d00c2017c141818d10361fbc9eb883d1086211c40f90a70fb616ac0608f491f7a03cc1ff94c12512007c077806f03b6074aa8fc1b91fb951767eb945d2a3b0f0c03b5519835e00dc02380610f921f1c41f906b214a49f47f08fe30b72190ca8c81db2569546601b81af008e01843e4921123063a3a95ad2b50be94eee9dd88468e874e447e78e8f1c1a1d0c019804700de1f44835886321223f8c1e5864b07ca132426d8fd7078611248b981f90b8a1894311873f0a8e128c20c8fc4a7230e6c8ad52d187d6108a959c44927212b0e2d6862d0bb529fe3ea9141279520b6959806e89e307ac0aa85cb03ee13c41cd8e0d03863f740d7863b07c22b2a278d51915863f3c0aa85cb03ee0f2c0f5803906ae34fc69d882d01ca03a47a4804106e20dcc350840923860edc22f867b09e214447ee81b114fe1ffc3ec936294ff020469f8d3b02d208dc0eb81d3013a0ac453f482daa322b0c7e781550b9607dc1e581eb00720d5c03987d90fae131c40587ff214e20b4a8e8fdd036218ec0b185db028a16ac968551d8796192c1f284c908ea0fe4a8dc04106e1546627b84fd1fba541e1cd9328958705542e581f7079607ac01c83571c1a06bc8c187d90ffe2b0c27b91d69587058c0a291930b8a11542298ac303a520b683c8fe3088e464a3a1c1e703be3f8498f8f7c8c4f077c039431f863e1b84150882d0e85188631383af0c4143fea8390ff11bd545e04080daa4df0d6402c926ea2470eec89155158d0e1b6c2e8870aaa271a3c11d551183221804442550f8d0215b414286c0aa1b4194038550b8d1608eaa84c5992179541e3428238aa0b0a24a81c69f049d54063d08295210553fe35e8ebca9fb040ca7754fb8d261b2aa7cc6db227153de19b8758a9eb1d943a2c6d70e89517677e810d1fad494ea2e9252a9770f14a5d54f3a7de01ba068c44b01a244ac03854f1891e13dc1fc8366a9df1ca424653898066011c9c48060a9db0e6452554eb8d320a3c36854e9851e1a6412754e7877e4cfaa72c3a100ed538e39385f6a9c3138424554db8e6217da896c103225953664208856a99b0d641ad8b74a97f1e2c84140d381a6385aa58c3b51aa552ae34b8af4a8cf0684104542da23e4962455c6111156128a43ec7e710f94e662249398a857087413e821ea34f3ee40f18e989aaf078c076807095e300e49b14a4788aa50aa0e7c7290692040ca5f40d3a9623a643158d57200606e40698fb903c60874111833f28ce402a069ce990066355c80181b901a60f2c1e39009295a3faa069d1a703f2355c80180d31d323564a558f8707c2070c0ef83e315e21cbc39486570b8a3c1c52394e511aa073c17981d2948f06e40198feb28c60efc4248ae9299a0c2c523849b1ff92bc6a5583e30c563a64a588f8714da355c0e183e1200606e4019942d1fd652b45748af120121df4326900aa85b034ca6c8359076e11547a7844f1ffa3a646ab9003037200cca168f06a8cf1934a3354d99aae034c1da85c50cae137ca62c105091952ae8d381f9029a07bc0e985c528cf40241018f06a34f3c1c74c94b11aae400c0dc862b043a077c7c3814d03b6034c6aa8d59234e40241e585c503ae51a41568f4f0206519c7fe844f281645248e7835b294b1cbc33d5467837200cca16c3c326cb043418551a7808e3a646ab9003233306e401990fda6ca49f26abc6552016355c19f8fb901a6040c270833b0c964024783927d0fc245043ef9211078a080c0238e99006618ac6aa8d5921fa52ec2d5936300de3e1c0ed8215029a)))) (q (q (ReplayFast.packedGroup 6 0x506a670c11b24c922962b088a498bf0be4a824c278b7e5222603c5c726c130160599124980317048ed47c18d6e455226bc6952229059e1d785f681ab0354603803b069e08942df81f302ce1f0439885f90bee13dc0b284d7180a0d6432383c70032427c69a845108a63004a4d8c1e8f830d3c034822d045635ec3e08c3a82cf03540f985bf02ce03540f985bf180e00ec1a78069045a08ac61d80471a6a1edc00c87d10f8e190c9b18cff00c2147ca4481a5293217ea60cc6470bed1fb633d8249030d059e39886510bed035e83380d682cb00ec6cc40d582ce059461387ed01aa00ec1a78069045a08ac602835903c601bc60c87d0980b0d3c034822d045630cc3e08d6882cf309c3f680d500760d3c034822d045605940b381db03e201bc60287d106b230663db80471832115469e41678b7e059c28f90e9029a5224965832f041206ec91a416782ca16fc61387ed01aa00ec1a78069045a08ac60281e300de1f643e8880b0ffe1edc0238c19183e11540b3932109ee00642fa82030c56193c10f833f18bd05960b28c278fda301c01d834f00d208b411581e300de1f443db804718751eee1ac83b682cb1fb406a803b069e01a4116822b00a20efc3db87bb02ca1f443f080e500de41bc03b81e903f2041c8c590e919c1301601d834f00d208b41158c3319fa011c0f494f28fdb301c69180d519c6115460287ed1a5a00ec1a78069045a08ac02887bb268e1f8498e8cf0980b35cc69047ed980a00ec1a78069045a08ac3db87ed0fa24c1a3f6c03b069e01a4116822b0f6e33ac3e8801926c64b2c28f8cf089af0d3c034822d0456368206ac03b069e01a411682290456035407384d71a4a043422680d70fda1eec602c047184d135e60380d501ce348c60280e5044a113c26b914926ee122c38c84070cf60d74a9740d5869e01a4116822902ca50bc02387d120d2293406a844722c2310c1ac83cd213d4586034834f02ca011c0288c32a2570f341ac9392a2171c942464fdd88aa03dc2464fcf865208226d0c051276136669b181df0fb21ffc0b34d918b7e17da603d273108e1f6ca1780ed01ca0d3c01d8069045a08ac41e87b7008e01448348c07044a30646198c01184e02041548c8d26c6307a6c2c449094935ce1ac8d3c99d701a4116822b19d5356e155943701b534d6034822d0456011c93e8d198f761f82675c7bb0fc24242646c03f22c1315e08384aa980f03a41cf47f98d4614ba3e0c0470f6e1f1c8dd473d81d250c4895839f845a08a49614165845a08ac01d93ef285d045e885861e80333234034822d045600646ad834f00760594a1787d1022e1eda0b2cc8d0032356c01d834f00d208b411581170f761f840b28ceb073e041c03b83c3023636421cfc16519d6020464680e50e7a545c6c280ed055634d20b2cc8d0032356c01d834f00d208b411581170f761fb43f087b7107a1f44a188d8509c205940868d91089e44720b2c22d0452539406b4117808e315a00ccc57008232349388d850066011c034822d045600641cf83bf07861edc6b98d910fa21fe49ac839500da1024208837301d2045c675845921a1006602092711b0a3234019804700d208b4114822b00321f643e887ff0f6e3f741d28351020e35cc9ac8395081210441b9811724b633ac0799336822f13dc60382250456089c33d92670a2234646cc81b302c900660208c8d24e236140198c07044a01b407280e901da33ac69a80811f9e0aa46c8844900320d446b983c726b20e5420484ab022e10941c68059229a09068ef8240895702042554019991a00cc0238da100d208b411580190f82217c3ef85ab22e607e4a465271991a00cc0238069045a08ac206804122b64d641cd8d731b320d443db87c72411491e22791f789ae122a8ccc03f294d4586123926f23be52120b3c22b044e00e40b3511da4a2491ca1750b58b7e3f8e32985f681f703ec8c54da183b601a46468c57008e36843ec91829b4300cc0ed87ff212634640f88da11fc64f641a783510faa356c6b99141008645ec0dc91f71b31424e115822722c13f8e116822b27de4f627f0c79f22753f76034822d045641ac3db839f00ed2ad60268ab49faf07849cd42a981ea0aa27e7c11b08b603d406e4e0d8b7e0a9c0ea44f189e238327e2c051077e50b48494fbd8a3e060a7bec20321693d2614d86ce9dfb14f444c4e8f805a074a69fc3cd076d34ee419834091c748bc1be44f189e23a3a3f7c3ff251113c62788fbd006e238c27084db1f9e3f5c938883d20d61fbc77e48e391c613c47de80371a763f3c77e8d3f1e920f247eb87ef0fbe484441f806f03b64ad27a4cd3b1f9e3bf469f84f11f7a00dc1f28f491fba0e647e283ff24e20efca43883d108e41ac3e7943a9e9334ec7e78efd008e13c47de8037265534fe02388e30ca2191c7ee91991fc534ee77e81011a763df42788fbd260a54647ee4d3b91c613c47de80371a7e34ec7f0849109161c6439583b5089e114422a921d29363f5c7a4814f09ea4474a0081db1dfa01bc8368b52a23b00fc32885ef22393f862788fbd07f2494477e88470f9e20f483588e309e23ef401b8d3f1a76011c030927d03723f8c7ee83cb262d238e2788fbd006e3f843de8f7d11c60394aa795511f9e554caaac3f90549554e01f84910916114c39a869b0d3e028405280c10052) (q (ReplayFast.packedGroup 6 0x10c45af55fd9aa60204997940108ba4462afdd4f50f9151261e2844d021a5122af8d06b2be157e62168b5eabef0cb431255f58d6a1ac42d355f3845e08cc0bf55f181f6041c9df4add854e2b72523c0fd148d57be84186cf0d2e123aaf6c7cf231d57ae1cc83e4abd321243e855e79aa60ed4a4655e58f3e4c92af1c23104660762922c0f32489578608195c6ab4356849eb55adab5a1782aefc547173e51d430f8117084a19c43ab55dd8786207aaedc6fd29c957663ed9182a7c74f8c2f043a98752429c23c55d78a26573aaeac7412975574e34d8732aba30bbc0eb55cf8a8a301aa3bd47706c957366288c4d04e1572e37b95c6ab9316b431785d8ab8f138424655c58b5a18b42ec53f9808e4fe2ae1c6b30c4155461239550ab8300a400f80a4ab7f1f243ef943a860b08bc1188304ab7b0e9c239536787324d9a922c08124895546aa89198ab77113ca2c52a1a54201caadcc50328ee4292a72c62f29c9046622a8085023156de9928b6e8233040401f845524f2020408c55b586c60fe48af535189ee4d42ad9c385148156c635886b30f6556be08d80f5055646e2ad6c03b27c556ae2d6862d219156a639f87b0ab4f1f8442690668cd703b433555a58a461a7c0c055a387fe521aad0d55d1079567e908883f2239567626f945eab370ffc718430d8076122424683f901ca0c3251bca3907c628da305c6ab0d5a182a9e9c24727a5238e02688e2a3df137c8e351b783b246dc8f7538b89a64e2a053c00f014d566631f90b2ab2b1f44aca87d4ab2f4c945d2414b81fe052aacac8492282564a5aec1af16ba2bc2ac9c2df009a48baac8c1e7243555ceab98424ab1f16cc16e558d8b5a18b4855558b914e56263ed93d88aaf06842ab55878d3614da858d0b127b1561629d860cab07040c2485581a68e38ea2dac1df1f2516ce2d985b489531cfc254557f846208cc8c3544187fe5102abec3ff089603ac3839441a8824f5aabdcaff21b90b761e082dcaaef4f5c2259576aaf3020c2095577aa9e20f2abaccf10556037e07a83b501bd28a601b90ad037228a292fc5ad24bd55ce1f5809eaae3090c050556f8d6e1acc261556d83ca1c1c2f0556b83b64aba363c27103121b1c2d055698e0e03ac23b556781ea12aaab2c30f03960c22ab1c19503815586194834caabf540c050555d909254caaadc5ad2565556637b8490aaaf041c07d55538d42104aaa8c0292909553e2d683bd103d54be2d683bd10a94f2e01b90a50a0607840d788471a721f3c9e5551983ca1c1c9d55511865a1d62a82cc070cf552662a78392a8e35264a3854f5907e4f5aa79c14f09e953962d685dca983061401480a4a96302940148186a94f432c04e52fb89d24bec29f5499a86610c455a549789ee397aa49c8ad111a229211fc14d03de08fc0c35491a96233c2a44c5ad0c624a7aa3ec2ff030951ee2d6929ea8ef2114a39c4c70bc14a7e01e850303c24a7aa34c22f04660612a29c235045e028aa28c22f0466199c33b852f030950de20c837aa4f70ff493d542d81f20382a0dc14d03de466272fc1ef1cbd2c261238b08a3ff07948ff53f190ea182a9d5c5ad0c624eaa9e3c34f278d4fbe00f9186a7cb05349f24189837606229f2c2ab03de07429e9c08101f25212252c87909490b7603582dca76b148c33d53b18a0607842ed538da7660eda991c875113905f622a938c82db05f40b65121803a4c8a85ac22f0466061a84ed05b0732154a7a3c03b01d232e466cd0a900e532e622580e908ed328e1da85f6993b327407380ed1ec132767a380e91f99300e2fd94530bf11cf61f58412861b01cc890836285bf0ef4a1942dd889a207a16dc22f04620c320b2c2350462038206ac0d502ca0b6c0f88c9c85b705940ed803b00de1f643ff80d521263042112c5bf0be5059606a82dd1972138439e8ca303c6300c112803b0b7e01bc3ec87d5105e210416d85f909ee05941b38c9d07f214a428b93b485b708a411386f70e4a0b6c19f8cd885bb035439e8ca303c608a4113803b01da01cc3ec882f05ba0b7c66c86f721691cf606a8c03044a08ac113803b0e7a32e4398810309c2123424883b507f2522c2fc8c9d09ee077c84e83668e7b0354116822b00760d3c033873d193203cc9d8808100de0aa43ec87d10ffe1edc6088c03044a01348498cb1191a32729d8c1df293a32729cdc14d255d4d8e3eb90a70fdd4d8629e94b8a68711546a9533788be4bfa957c1d7255e074a995c18719c617e26adc5bf1ab54c7601480daa62f16fc2fc5305876a17e272fc03f048e397a08cc11924de491295bc021005a05fa95ac6a3049d4a46330866f0a6949c635b80bb04e1499635a93f0a4b717d429a869b0bed48de2df81d7184e4d0a8edc7312377040c8a4518b878248da69cc03d1a7145a607994c08cd707b4a4943918cd60e428b0c3c327a50056035801481a303a40685155877651da894c1eb27c92c0e3188b02a22b019c8b448d98d6a2362849c035212543fe13d90fea0cf0efc8944e0d83da51ea45bc0c1116d3686130947c816b138c05a4d99807a4ada6bdc035256d0fa61a983e890b30d4c42c48c58c9a23126b4c1f31c1934f62ae95109a6b0c64a7a4d2d877e5142691c56129213486342949699fb0f249484cf183de51a2198c3cf066133ae34b9472955f138c5574ce385de) (ReplayFast.packedGroup 6 0x4cfc7d0804106e2132c77383f908120dcc6fb96951a22343436e8fa91a164a2407280e91e76020493e87df24224f647d3932f274d342e7738df72d4621a236ed33f1f4213ac7cc844907961b741f284730c8e21ccac48fa68dbb0f2ca2f83e51f56191c37e8fa689d75a5477388d11bee011c2758077020e4cfc7d08b532d3d13ae6fb93491f0a0d3c2708ee700ce4cfc7d088d11a16343c3ef87e10fc61f9c908883f228221e4acf9251231e111c1fe84310876217c25193d90dba13aa9a4d15b1dce4cfc7d088d11bee011c9a48f85072a3e4489188530fce01dc5a981072d3d4d266fb83df1dce4cfc7d088d12692567c3ef95bf16a6521c79d83f92c394d266fb83e11dce4cfc7d08d111a1a114422a8f3b16a61f7c908883f23064f641b281db1f4e13dc9a456ab88aa567ab4fc0fb1e75459e0ca9166855f117c15744eb86c60d9420184eb10b54d563929354ad2f0fe499e54bb8a9a4a2a5b4d4bb0fc21cfc4268b69097d4cfe99f8e78abf313bc314533f9bee4cfc7d381e723061f5442095f91f0a4f5ca4396251f3157e61ab933f1f4e079c8c187d7214e1f44424906b0fb2131c46883c91dce49f48b98fa903f2464c9b785c5088e113c79d88c31f323eac07492950dfa13dc23c969707f257e4a378f90a67f2344b4f87d120d621241e4933f1f0a136c7738df722e649f40fc8fa90b72191c31183e50a760e546968f90a67f3b9c6fb96ab1f52191c2dc83c92d3e1f5442087d111a24cfc7c883592cd24f5c7cc56abad3e37dcb528ee69a7f116c1ac8d3ead3f5a7cb4a8e78a35f113c8d7569fad3e39e2b54d06b21215a7e03680e52d525a7c7cc56a987923444686844f09a6122c246869d0e3246b49c956a78036016496a8372ad4b1f44b51d06b24f95a862d6863123fd1ebe57a87aead3f03a4a988f3aa4c7137493151ab86ae0f448d551d9a3b259eab4dc727146949763eb8041214e49749ac48d19cf23b9c1e18fa1078a3ea4b4d969d1f560ee426d83e50c56191c6fb8fa711a21bdc37e86ff1f3246ec7bb569d89b2517ab4dce791dce0efc7c883951f0a0f0c7d095311e765a6c90b8f98ad373b9c1df8f9106b20f147d483c31f420ee48d55699a78a4cc2b4bccb910e61f6cb3c9695806637dab49c4f703e617eab48c03300e513ce0ce84f30aa9177e03887d90fae131c85392690bbd4ab61e18419255a2d7ab47c7a70b161b32b46c19d005d5a2e14a86950f521b3ab44c27904795a1e2c590b6a9271ab42749492ad0b078c0ef8f72ad0719e43338412ad035a04b418b850ede2fbab41c76d0f0a2e4ab40c7810efe1d9c5c4567f807e16ee123818689eb16ec27a567d89e216b40f386fd22d557c601d80f709160fe41b195f1107920ee227929d224e20eab3dc35728151b8637082a0acf303a4036567781ce078c039551d808e5472b3ac6970d9d59ce3338679045e08d4b38c413014959be1e891b0acdb1cc4ac1566b846608bc01f818496ab03dc5aa56698b72502ab33c0e9143d597e0fc82032cbd599628e839706e5598e2df95e2aaff07e4abf56618412578ab2fc2330462461c6d1475b8eb61eaab2ec51d0be5596e0ed944296d7010c0fa8b6aacb307cca21c2330462510a0e8c26104be08cc11881d103ae17141044d1598a606bc68a4d1b98b206bc68d4b51859e0afc5a85657874e11e216dc10505b52dae119822f0a56061a5b1c1f9230d2d6e020802e85b71cc416d40fd81fa2d5622a8164969f08c41178b55169e2dac15c8b5a969f08c411782bf059e2d3a5aac231045e2d545b182c5170d0a3604f828d01494d269a4872b0bf558c6b188e76acab1af43c4542d89ee0fe41ba42af81020abca1656538dee45aab28c6a30cf5091612285230301593ea0d8dfe9463146c518564d810602928d4c033048e00fc026922500be069406091a9233148b69168846ac6758cc3ea564b8b7e4cc2b24c3bd083254cc3a09647909e21e425154ad806a52b2b22c081285952b60d994aca77b0d4422493bd2a65572637e95c8a80b14f431681b309fa5014a5c5643aa663aea97ec1eb25f9590635e841917a1200640085daac7f039c58dc039163558f635e8be6ac7725640ad8964ac7319c439a563788322f3ab1ac0b30851496e1ae83b324b53bf627f8efcac6721041b356318e8239fab17cda31b4e09c2886c6652219300e01d9211107e01b41b2836301ca300aa52c71d294958b62038083013d52c6123803f296158ae35084130cea14d2b14d62901ce03b47af56299e8a03a47e5562786c658961fc91f68233040408c562385fe028a9f5c73f27d54476add84d30fa220f488e54b186ca0d8c27b83f929615816b0285f4ac430d941b18c0389ee0fe4601561f810e0382373c6e7033e09c2b0ec0f70915586e07688d6946717ec6518a3309194726af4906682d7115408182ab02d6038438e872f0052021c8e481d6ac0b16fcb02561981d22932b0bd02b20ce4042a4ad233255d1eeea4a87bb073956ee1e484d32b7558561df88e2ac271a4c39b4e6f8052007c7379611826202928fbc44f020247da66cc03b01da3364b07c7012341583620c8bd5899e1d045ea560b996632dc33d5609876a123a0a8c15103b1581e014801f013928ce0728a32ac0b0aac2fb872d246d580e04080f3013958061df83c31f7d57eeafd92e0abff))) (q (ReplayFast.packedGroup 6 0x3f2c2708ef91c1200dc080931b07f247dc9ff848b05063d1422383c3021a2d4c9fc87e3087610c4252531b9f7e3f2c2708ef91c12011c92892c9107a3f64835931b21223f0c86a8fde9f7f3be4704846307fe4f5c41e884720d61f6c3e78e8b290e3efca1d83c305054c6e42495bb20ce0a0a979c409247149b63a3861ea10b1154020840d01f6434c094915ea0fb41bc85c81f9231a3f7a7eac49b05053f4e028874b07a23f46312861f03f214ec98d4fbf9f7e50ba7e3c3512a9d3efea9896289f6b0f442dc864728fe053461381f1282617d434d86e9292a46b48464f75a9d62afa77ac14f0a9a13d2743c08324cd381601a907d25c1349e2d693c320f10a0e1418e86949707840b145a38c3e045c9004321a4fa53d43ef428386423f1c70280331a4e3f445258fbf0b460f2c77a8fd524fa1f7c9088af100da3dd4a9e82828b47292c7df8d271fa20c847e385a31f6a2ca627291dc8b4713c45258fbf1a4e3f441908fc709a23ed41cd953d0b463dd4a9681df03ee2ca27dacfb505064d7a2d1c4f106423f1c2d18fd30e7218f437e83e31765168e7028a4b1f7e349c7e883211f8e194409b813d1dea58046958d2d0a76168c28e851f1f6a4bc47ba45a39c0a168c2cf81a505324c949c486cf014210441414d2b9096214c90887cf0fce513a525cd271fa238141908fc70732292c0d281af1eea54f47da8d2b1fa6194428f85a9210a4c941ff818103b6521a842c4e5210934ae6938fd11c0a292c0d78f752a7a3ed40198d2aa10b349c7e88399078e381401983211f8e474ca0683e51faa3f4c31586552cf9292e8428fb51a4e3f441cc83c724da3f545258547259b006c4788370a4db42147da8d271fa254f47ba8af10fa241ac702927d1de94216702803306423f1cafd8ef49a570c847e392a327b1349e70283211f8e34ac69381b9276e3ed49a38f752a923f4c96681db0b7e43a4613832f210a49b47df50859c0a00cc842828325e549b60a6803f06b20f1c1db86f3255e0204937802f00ae49b2966d3b7259a3ed29dbce0500660c847e393b71faa516c7e981e727b254ec3ec8fbf098e0e54aa0920b09ee4a54278962189ca517aaa0cfd30c7638140dc855b06423f1c7ba81c303ee13f456592950c9a13c2a2dd3b71faa0f2c70286472a823dd4a2d8af10c7e1f54278914124123efc1ca95f189ca0f92aa0d3b71faa191c2dc8e05037200cc98f852b072a17d47df81db1059516e9db8fd50c8e38140dc855b1eea070c57887d5228248247df839515d94ede70280330c6a548c7df8395276e3f4c98f8f7522e2080c77a53b79c0a00cca918fbf072a18d40f385ad27b244a43ec8f75098e550490553958b5a516a97ec635040645c2966c3212b463f1a694d0b72a3e4752692c39b23a50c8677a8e87020213841908d29078a58047ea8e0521aa3f446928fb5258f1034a2e4d258372011c69287c922f543561cc91d29a4b00cc908883f2b3e460c9ec83b503b63f4c69296209a5338147438d29081a3ed401d83f9008e521c1b1883d108e41ac3e7807904164b82694ce87020213846958d2714f648ec24583b108a611447028d2900663ed402091d722b64d6453e930324723efc7ba8fd31fa24bf49b94d29808e0ed437b8321007634943ec87d10faa21ec8359141108249f403c92e1231e49447ea820f042210f421d80b50f1213c2692d18315e2076c7ba8bcb829a52525e4c3c5276d2f1e963918e970317ac9ca48f18716205ea3a92cc864303dc190437f86b20f1c1cc86e523de503439a432188aa13842458d2b081a05f47438fb51dea23c41e395f117010a0e7da8e0508c603a49eb8283077e4352141cfb5009a00dc6928d29107a211c83588490f9e0df41bf805f22f602b40c782831dea41bc9df8321102d2e06a988fbe96ff12cc96645b583ce16d25becb7d16fe2e043bd8bca96ff1d843b78b7e96fb2f1c5be8765179147b60f791ecac3b5874801863f2015587631e863b200d57e6992809cabcf1af431c8bb0ab7f132cb1b547d81da2c6aa18c03900dd4f6e88f8b5ea4ab532492a93daa7bf10fc2ba53db8c5a14f42d683bd0c194d2622584cb267f0434956532fa19a1a8433a8412a5430bec881c2e703ad3eae01d92a09f5351f40c14fa78c363e8619b875494f329e47384f9983be079c7cd4f9183ce034a7c2c32f03ad3dde21e8a389e772ff486b8bff97fa2ffa773cf3b21ae2ff47734f3b8ece1dbc3b08b9097ff1dec5ff4bfd8f021dac5fe4ee78ece1d7c5c64bfd8eee2ff273cc75f0ed22e1a6fbc2630cf21092688c2912ac1343e74880511c99343601d963300e5234606981e11ce11b769ed807889d739e446884eb1f321b747c28d0b8faa210493948d18dba3e142758f99007634446869431285e01bc9ec8f3b01ca076c8818fa701020abc2df95e70556354c15481d708ba007c0cd815323be4f7a36ecee7267e3e8446896951bee1b741ca8f9120ce212c42992110f9e1f9ca1d806e8dbb37dcb4a8ee7267e3e844688d111a1a01041b883730812104436e84e51a1e21a44398d0b20d61f6c7d4951d16a645cc03683cb2386041c79d81f901ca49e4a8b845f21ea57e433d4d0fa67e3e842758f9900820dc41fc86dd09ca3eac265840906e611246888d0d251211cc07680e90dfa3ddc79d8fa7055e4e9a36ec4eb1f32) (q (ReplayFast.packedGroup 6 0x8cc11a83b5298e00c4632916b0dee1bf437f8cbb2bc23292590cb4516422d242f6855f16852e465c8825504c207125c8c0fd0ce6199c130825f04aa098c2cc86550ca21d548dd904f2c5e36a4697834d0e6a34dc19f86ff07c62e5473c8b90967f0cfc37f8b3ea09f18ac07e90d70b1e16642cd86550ca246ec117904f078e0e3ca13804504be19cc3aa81a504aa5aa41f181ef069a2d3e66d8ccf0ce6199c39a8ca5067e1bfc5a78b950ed22e42b54c203078a1b72827c0fd2376098412f820904c6016c1198231046a074482781d8a7d332548c18c60a377098412a81bea1af160c8be4d8b8bde1d7c4dc4b6380a25aa244fc27b21ad03f632686470c9618ac07e8c891b2e5b1c667965f216503f612a8261038a097c13180fd16c657346058c612afe45c444f8c21185234be0f781d096c708cc1188b63198e5b2c6324b63846608c45b18c8123ca1f643e884c720d634bc2ed4b63808e08cc11881b916c61b7410e83a327d2201207ecce901fa31a627b826104be095413195cd09fa13ec61096c9185903f6119823118d232048f287d90fa2131c83580fd1a5f0e8c5b1917299d313dc66384fd09f6327cb648caa81fb41ac2ee86f718d2367c94186ff1afa34bc07e8ce916a646ec6c54c6989ee13f4b358233046231a4b65cb6321655b260219468ad8f191c6295645a136098412f825504c657340d88c20913f1bfc19f889f0bc155663ec9133098e0fe4aac85e0ac1312f419c80bb0eae19c4215537f8a4e4dfaa69c4b7240115be5478a590ade2a3297fc35706ba0ecc29a85370c9e2a92899c03b22660d9a57ec6f523592a961ab85f70a6d2a4eb0494da94d30cb43ab4a5f95262a5c2358aa494b71bb484c446d88da297c237846b14b511b657e8b0f08da29a27ccc7750ec62cea57bcf991d5e078473a4a9dac8a0abc97f4a5f95ee297a2d4c5a920c2167a54dc4d109963aea533c3b30bf10a8e18e82a28e8b1274192874494c7247c0174917922e00ba530ca6114ce2a72530ca9b14c2157c5314a9b8ace15b454d48e98756534a45ac6710e75190647488b50c815b162c894eaad874ee42fb56c1829e19eab5fcde11b6e039c7014af795ee11c4587549980b20f3ca4c56bd9cce3a240758eacad770ec424556b981ce03b47ae56b79e9a3edc0738e96a40f1ac435987aa97eb2fd4903817097eb1c0437f8ff495431da43ba8bf494cf2a842b08a66ad6b0ecc01681d8977f11c42378bbea34f1af45f6416da34e07940f38e80812705b495a4089812602220c9c19703251fbe3f7933b22455ace35e8aeead6313648ee56af886a11d2901c44b240632e296ac4d10dfa32e28d0c6fd23412fde1c5838d09de068c33d92d508be170c5fb4d3989fe06cc69c56ad88462e72b51c1072a394476227911cad3f16fc0f88c27029a17d42fb85290a2e525437491ad0cf611741db569588aa56929a7c037269e460a7e8c051077e3f42b47c6cb216e1a4c2f94b3d967a2d065a0877116955a263748ce30e694c0e0b793028327064c017567d8dd61d4a248c64707c907560ca820882d3138c392849082c316fc0ea400782d2001c0b056658de64aba83ed66520fa37cab32c1b1035e38aab19c50309fa3fca95cd06725724292b14c35906ae0e7286fc66121bd12ce2599396ac0319d43378460a77b0eec9de55fb8cc219bc29b55a586b20f1c1db55478b0e446a1c4c7c1005e0e2405e8428aa8b056c275554184ca095c0df54f5806e55129bfc357278a4dfa2f4d3c50bd24cc22f2c7190bca1cacaa352ab80664aac69654df8b720f44998548b872a4c7aa3cc6250c3e06842aa545b90e61f6cb3c48f189de23c2a1dc041274e0dca9e1c0412cc94ede95c9250a76751641da94e6a737134c9c3c3c907c94d9e2df939aa66b117c22e9238a6374b843e4883f1af54c0e1459502a5b70cdc96d50ed863a43b293bc16f29d1496e3c98fa6a22f13841f250d78d0a445c46f4bfd9dce435c5fe8b8e8e231c440b850cf86ae145499a509d87f211ca843c035210d426e0d7907d837213aa7efc50309d53b9e39f8ee69cf31dac73c4fd986ae496a7e5c64b26cd356e0f98d5a9777068484e48b7916e2eea581c3c516053f0e1e5909a9deb145c77a4fbf852a5a3a7dcc081219d3de63489688848b06f41224b7f88ae4e1a39ec6970e790fce05d8b7e816f02dc1f94ef9820a537a745c3d124ed323607f8c8c9c130d5c98147e980d61fa2455c3c1115534ce0fa948a9a6351a4a3c4b4d876a4eca564c6eb076d29fe5a694f717d520b63ef921115e112960fc918c80cb06e403241719c1212947dc882d2a7a3f640dc8e8b02e200cc03787d522824b8477c482d905a13dc74581711c1200cc7bc81af15e2289653f9062905b3a2c2528fb9105a07dc8ea84a51f7210442528fb92a0e38244168f79035e05c42528fb91fb2070c5628ac907be0f841ca8ac715963f0c2ae8569244a013456687c715ea21245128435070120b60b88e09006612947dc953d24163f641ca81b9105a3f0a0b8c4a51f720d5c0ed81712a7a010c0a68d31233e060c0c3828b038a065c046802e9a633be40b884a51f7214642968e092a7a3f640dc814d0086076c01983571a6634c497080470f8e41ac848907d1fbe3f0c1e591930b8a4d641f681d70de619ea7a2c69f19ca5692252ce8b1f7e) (ReplayFast.packedGroup 6 0x1cb496e852b08125b04b79571b9cbe499c204964cae33091c0f794a0ae2f5b5ca4d571597ce2fa43bb8b82a9df138ca775711a6aa193cb8857138692498ab88ca3127d9327e1fc8c9eae1f41ac2d6881f00224242b86d0671bbd3bf60d88efcae1707e4b84c1ef23195c1e39883f92b055c162df81f329b534ce3988d33076a571a9c6d21d27195c0e35b86b5071557ae2288453274e17ca601c651078e57aa5f8c1db18052e265f78bf10eee2e22b80c54d29e55bfe90e840523864cc2b7ec7270c9e17eab11d623013d28d639381f31469537e9e294deadf70084015829301455be6144829103095bde1d9802d064e0ca40ec5307a60e17da176c2ed03ad5bd6b7681f514cd5bce0fa967ea4db0ecc1ae835b0756148c2bd926d0cf55bc634e8412addf1c4c38f91acaddb1c6c39691aca6d3112437e9368a79f00dc9e756eb835e00d487e56e984ca095c0e2537180761cc4a6d93518be6076c9a844b989724dc2b73c1910c12221289cc31d2272044c3fb882aadcb03d46ad531785e24c5ab71c5b90c8e5a3aa7ec44f29f95b8622491baaa6b0fe4a9a462d8b5a18b2b6fc1e720f22274453906b0fb6424400093d8adbb1cfc31256db8b5a44a2ae6c1e1035e5732a4ad4950bed5b6636d82a2ad8f0a440ca81bea2df0f241db40d7821a2d4c22680d687df0654b6381c4832754f41ab804322de08fc29883ef032607123f6c04324ce1fb2b6bc5c9055a47b2b6ac083007e0414123840701495b4e1e48457076d4c8e328851b264617da54ec2ab03ae054c54e5377876a4ddc9c756d1a42220fca1780e52961066e0cd8208a65716fc613814d0a56010c99554638076518aa6bc6350372535a5a3cb4729ee2ed2b67c3c304061d0430856cd808e53d2562c1c315895b2e20290cead9354cc99d9288ad8f095c104566380b2153c1c756498c8e1892b17d2fb070157864718362a8c7539ca3150fd808e43f2aeec0412a514fce22492950dfa13349f988a2ab9b18c4a6b55458fa253962e294e6a98f1af4a60d339108918b63169128a8a3011c8505435a6b250c600d838ca84f0e6c1b953e9807603a4225943ca6471c6c33d529b8a56397a8d8c3d10c8a46c28f0c063086e15ca8ddc0692bb9462e113831720ea3cea8bec78b2821435e14a86cca0db091c01f94c0a09f0cd494d4f3b8d160b3c11c4d9f8d2e3d226c9c459097d28763c882f9069902f605e8a1c9a6f0e9c26594349a5f133cb244d1b8b5a4ef2674c6f725c932960ed8c9f89ee44ca634c483082530a6240841290bf16b41e2885e972b41b4a8e4b91a0d62d4a5a7c9ef10a92d2610481d8968b098412a81c528a12d0e7738f3b17292d0601f817e81fb03f40ed81d0967b1584aa24a3f947e460a232c4651f8d2c860199522963b462c99195da8ce71d7c4dd42339082429207ec26104be03f410482330ce6598c6674673846619cc59e826104be03f4104862b04aa098c58e81b9008e5aa4b31962e963b08cc3398b3d0ab6098412f80fd0412199c12a8c5918a6080c32986cd07c22c82119c673167a156c5c8826104be03f4104862b163a08cc62c8c69181616b42ed889d114e41ac3ed9091167f00040374233846608c40dc804729ea5aa46ae8c8f2a76460c6ba87d9078e0e54263838f03b2006c2d591e0963b33546098ce918ca200e8c1906520f119ce5c8825f01fa18ac339917d0afe15dc32a86510eaa200c66d8ccf182633542d68c650066460c8b587d910162d140d78a6d0eca1ddc58e480381fa45f4328865504c2097c104862b100631646308c5304062cfc5a18c0a9007097c33980fd22fa19543aa865117220984104862b04aa08cc1318231100658bc6d48c8f03a207645a085ab1a6e0cfc5a74b41a3061f64405826104be0824119823103a207640f785ab1a362d3c5a4821c967b03f4130825f04aa098c59e86551b36331cae6927d0fbe48448c18c80967b0f8459e48038406200c5a0821e968b59ac64f4b438b5a34bc5a24b41a4fa1f7c3f29211227a22bc8c18c89160632543b294e4967b097c33980fd0eaa0984104862b04aa098c59e8d9b198e57346cf820324fa1f94405821f07c62d0259ec25f0ce603f43aa8b9104c208243158233046219445a181d103b216ac59e82032cbe31646d48b49191e2d3e62c803322d601bc37f87d91a6e202c0f78d1b04452d26118822f0676083c19f8d37191e00cc8b586f70eca1df4184813716212cf6118823304c2097c07e820903b216ac0e886510c562cf462c8c6118a62cfc0f78c0b168b308401c916b28621f6440588af043e1d945814b3f98a63184339866704be0954614834d0e6a2cfa59ec65104be19cc07e87550c56200c10f833b168a49f43ef921107c62cf49f44b458c56087c19d825f0ce603f43aa8da907c62cf2401c04704be19cc3aa826104aa098c4028803227a41ac93e807500f258bc6d4810707460f0c9418d9320a6361a5a1c65104be03f413082090c56095466a8ccf19b6304c2d68b43069a08cc11881d103b20bf417d83b518ca571c019916b0dfa32ea5a1cb43078e0e3c00d80fd19aa194466785ad1826336c12f86730eaa2e443158231045e0f8c0e88b45193e00d40fb8c6522d61bdc37e8309020632ea5a2d46903de162c5a74b4381fa194412f8261041218ac131805b2bc6335466785ad19b6))))) (q (q (q (ReplayFast.packedGroup 6 0x1b3a5f9c02b0042027230cc0ab2271184e1968799069a184c37686eb0ce204d40958bf304b6050430c951107b613041db8359084d1866376861b0c324652309c799065a04d409d8fa70eaa04ac5f986129837148cb7c46138c260cb43cc8bd32c0e07625f9c6ef21ea417c3aa85c5230a116c015916e97a70a2417b834c8343187c0d08624978b14ac2fa4bbf807207a40374b39a746478a566c4f30aaa0d74017471d8b72190c30f471b8ca617d232ccff52c663e02286d27d04060f149d0450980d60d3cabb446d8fba4b82234c5090cb21432233c4fb1fbd0f4e1e98ddd01ca1c746f0846908da37ac32986551bce37940f3846688db11a431580e50e3a37840768ddb08da379c32886471bca37a46e1820322e2376401f824703ea468c1f790e88e2f0ffc437446d81ca1c746f086fd01ca1c746f081e708d218ac1e98ddd007645b423385ad1bca192c6f4446987a63774072871d1bc203b46ed84691bd611b46f381e700762efc27b85031cbe3762236c3d31bba039438e8de101da376c38b871b1bb2077c38e8de10b7e07cc2fa84f708d91c6e38d8c1d183600fc12381f521d2397c8d1851f2936065404194a68e2f039438e8de101da376c38b81f51b211c5e1e98ddd01ca1c746f080ed1bb637640ef969308db0ffc899446987a63774072871d1bc203b46ed84e508d2379c39387171bca27bc6ec81c309fe077c0d8913307f211b24f7c727048e07d4a5047178692139439387b507fe34cc1f295a30b22076cb7e446981ca1c746f080ed1bb60f4c6ee803b27b21f54420803b07fe4f041b394971bb1119e31d84fb00764f6489987d908e251ca1e9c0e50e3a37840768ddb00820f4c2338de703ce1c5c5668deb09ca2ce46ec803908d24f645e287d9098e178427b84fd284e3792234cb3901ca1c746f080ed1bb60f4c2338de703ce1c5c5668deb0692139437b846f08d211c43d889ef178b18ec3188de51a4a37a24f7cdd9007213946e18de700ce27bc5e0840927b21f6c42f8de90e961d1c2308fc296730f4c072871d1bc203b46ed84671bce07bc38b4acd959a07bc6ec4acd9bc2379c37e804100722b345e28de4959b05543ae855b09fa1af431c8d2917e62fe486f95d28e2f079c020871d1bc21c5c6ec8039159a37ac5e98b391bc92f4e6f58bc5a84e13dc5dfd58b25292b3638b81e7008213945668de50736474ca1394771bd12b362ad8dd9038618ec0d88aca8e2f079c020871d1bc2307460d82472a7a37945668b391bd61c5cb8d4b398eba1af431c8d2916692b366f294a11bd634a437e86bd1671119e1e980e50e3a37840768ddb183a306c233852b2d8207d42fd4467808254a46f280e50e3a37840768ddb1bb2119c0e181df036207cc56384d108de37ac3938ace88cf0f4c072871d1bc203b46ed83df0082307460d837106e61044204934b274e1c6c0f985f687a70104072871d1bc203b46ed83d30ca2194c6f28deb1a52134435e929b1bb2070c0ef81b1159a2c342f683dd06e50f4e315804106ae039438e8de101da376c60e8c1b00ce379c0f390cf1bb2091ca9e93b706e24d648ea80a501420f4c1ee8ddf09ee14b428c8bbf010602dc57a85e10cf62274372846717da2f4c2178bc4a76f54f46f28de706ae1c746f083f908224edca6d8de9079619346f58d290dfa134435e8bed0dca1ccaa6dce5f28ef13dcb6f8dc2a76f379c0f380410e3a378427284db07ba37ac6f18373226b13dc9f950cf9bce18ac072871d1bc2433c37e8deb0caa19346f296db1bd1433e01c8de703ce010486783e106e5433e6f3862b09ee4f8a233c35109a2119c6f5954f0c9a37a25dfcde51bbe1bf46f5864d1bd252d429e8bbea15753041b34d3387920f1c6f18ddf1b864edc833471d9b861c746ec803909c2307460d81df1a66379c8558ddd2a9601bc53d91f70fa21cac3988de310924d1c6f2837f2e1942ae27091d7081a434c293923b08a2433a699cdc30e3a376401c93d90fa221246998ddd258e46bc6ef90671bc534ce38e87bd1bb11c762708c1d18361c746ed83771bba00ec0f18d331bce42ac6e193d92a961f6453d923b27fa131c37b9117272a37a446994631bca0e646ef50ab9a66379c38e8ddb03c6306c60e84e106ee377401d80670c5644d453d91f709161bdc6f18447215637a432591a71bc944d63158d331bce1c746ed81e31836307427083771bba00ec03391352b8e1bdc8d38de50c9637a42d6916aa34f13eca3b5135888e113c23e8de3215637a4326864b1bd63794a8f86ff099e469a855c62b069e16b41e088212756131c37f90ab1bd619546f24d338e3a376c0f18c1b183a13841bb8ddd1a66194432986472a96376c6f5833f1bd200fc60e8c1b14f647dc245872b0bde17ac6f19107243a1d040a78b25218a060a699c71d1bb6078c60d8c1d09c20ddc6ee954b24765a7a1bbd1d721a60ddc89a471d983a306c6998de72daa091c270871d0c5618ec31e86311bca37ac6f48aaf0e520d243d88c01081e43bc184471d83de1c72a67c03b27b11c7660e8c1b1a66379c0f396d5299e1bdc38e94a529b6053c6ee967f007613dca3b54cfadaa091c27095c714f60c3c1d683b1076a103c1a3938d1cbe506c8738513299d2a4e3988a92ade70fe489954dba3ae5b54933537788a61b942474a93a9b64ddc54956c18e36) (q (ReplayFast.packedGroup 6 0x3ebe21989be9f1723f421f89c8956700cc55945658ac615944a84f53865a1d5437781d89b2706642ac4d6585ea075a6b1c219042a271c2ca894e8587265c48a943905864c0c4c04ced85da05fa5aec981058a265a160cb5d12ba0b044c04b5d85760ae44ac4a89a46646b24c2c21712b923e6b8b96f4916706e487e47d39372264c15c89a48b77358c4598357005a00841ac85bb0fa626f4a53839d264a42ec2c88985128a06145ae89d28fa70d641ab85bb1ac622cc010802b0fa60e7454488f9087610f44f99325014523e61ab802d0042240c21c890b264a42ec2c888f9030a23d45ae890495130d5c1ac8d630b763fbc3e9839d07620d6c1d58b7519da1064544900099db0d5c016802113ba10e44f29325217616444c38185128e277c5aec15b1f1516ee6b18f530b7658a43e9c9c1085a10ec4df94cd11f916ee7a983ff16ba449c6c980370b761944325804d116600840158d6519da027c81c80c10fa647926b2c0e5020201b4aca903a96bb22cc6b28eb28b77358c1d583e51ea60ffc8938d93005a00848148b5d25e206942ca8faf25de076c2dd916c96bb358c1ff9127006e2d747d7920d09ee0d949a78a1f108e076c8b680e50f9e46a2906c04d005a00842d0853b0306076c03787d10faa21248a0922f0701449e45983591aca405a5aecb5d035e10ec21e8b0ca053358c1d583e51ea60ffc6c9802d00424c9485d8591030a3ebc5ae81af087625227d7c8b31aca3e7a7a9c35706b222cc4de839d1ac600b401094a721764c942c88597128a26140c289d313ae056c73f8217290d364e1ac8d6311660d5c01680211b2626f4a53839d21764c942c88945130a06144e9815b1bf9364e459959b1acb04046764d63916600840158137027a027a459cf5302023d4c2708d9307660ec41ae835707560d64ae3840f1f5e358c7f78e1b1aca00cc77c920d235a13c480586e3116607b403991270fa255748004faf86b20fe46c9803b06c6211c3e787db1ea6103c1d895c706ba0d5c91687311f5e14dca4381db03ce40a48d48e42a45b13c4459916d00e53ebe0168731007601bc0ed81e703be59fc7d74f539b260fe41ab802106b600ac57f84130d3a1a94916935b1ea600ec1b188470fb604ec03781db061e45b27a9c3b106ae00ac1ac8fef1ff24afc0748f5301ba54c40949296a45b0d5c1ac80e501fe03cc9168ff91fde4afe1ab8e1b00660ec41d596c92002136c7859459257d48b61d9802d00760d8c42387db2ad601ca6c9c35700420d6c01583591d3a3aa46e0804d006e50f46c984131d664d6c9eb80c12459364e1ab8e9d1b8200dc1ac8ea9192e32541fc83b307620d741d584e12b8e103c77c920d0e6a1b8c1b1883d1092364cb21543d820203941ab8e9d1b8200dc1ac8ea907f20d6c2098eb3012203cc34b93d71cda20f42258849287a396c5af84350866242aa53c9d113b251de1ad8359087e10cc47f8b75139d51ce34d852ea52f0d5c1ac8fef06b6108c800841909962772677c3ff27d133b61d894e091670ec41ab802b06b2039c076947319da037408388b31ff2405c02883bf0076078c94b806e916700ac1d880e701da33b4070816506ae571c27086e909160fe434e91ad11663592676c3b307620d741ab83ab1ea633bc7b18ced0076571c270848b07f2103c928920d108e56247b7547387620eac0158f2119be3b6c27094d0a87324544cb82c913714c6e0d9931a880b113c1ab840b080a2ce29f7c6652c71449e2698d93a0a6449c6c953b7855607cca1c51b981ea046c8dc53a18b720f2cb244fb58a3e321464085170a523ed490e93a1276e040424653b78a3e32046428fb52742145c294921d0e32526c20391bca74313847da52b1891202642464fb58a3e3ed472a5257814255e404e4fb58a56147c74b8ead07fe13dc1b088470f9e20f483592571d7e36ec01b804725c206949588fb507863ad27dacc8128363ed292bd27d1b75364628b85290a56147c54f8d90810f08d4043949aa447011c96451e38892133443751cb8aa246561e59185834243dc30f516f8f42435a8abc45929352cee8ab8b3b16661d9c597516d83c613c259dc76d0efe2cea8abcb35166e1da4596513984ca155408b50df8146588ca7444878606121a858d5332bda214a5d0c63103ce5aa4101800121612e6e10385c503b2074c15381f696f708940fb4b67872e2e7a5acd5bd2505223e1de925684a313a4447885d04a222125a5c6e30d261e2c39a4487890e4a9a595c6950a5d25ee4bd877712f12bce3c690ea90af472c42b4a3d87da104a41ac6e92d1203ec87d4311902208f2059c5f1244502565dc809516b22ea40598ba90872025c5cd409597722dec5d48ba10d0a0a0411d8811106a2dec21f8a3d17421e0c140834106220c541898b4b16ce08c404a829715e6072c10a8b2a97430b34548843f087228f40488b9a95b70c0498140b3887e28f204ac9cd087210fc2198b9b147a2e8460286b701660fac04a808b229a09c4b468adaa19f055c87f4fbf8d2a3efa828c44f09193f7ea7c8ddb81e21fc44154d339592455a5f9c0cf227109e613c950a8c33033c30c491f921e24440ad891e8c272fcc196879917a6184c17282fb0276186c9f7905097e70cb43cc813b0c260bec5e9875517e634ca014c029230d34ce37586ed0f3245bca884c1d852a) (ReplayFast.packedGroup 6 0x42fc47c827313aa11ac2e585bb0bda444c14c828b29b61a9c50a89b91406264c342833f09d208ea353c8f9217e17b488982990b761a9cb4489b72d271dd44d756898eee1df44f946a78b7642fc47c85ed22260a64145846b2d120d741ab835b067e1c044db89811fe61d7c16b82c5137624544cb84830d4e43bab44c46b06ae07cc7db511391f209cc4ea846b0b9616ec4a6959b1282254c4a588b9067e13a4343893d0477141444487c3047542fe47c85bb052a0a444a890bf12a61d7c4aa861311f20a4414a89510b7642fc4a9875f12aa0a2449e846b06ae00b40108a67127605fc16a92911f6e3e9cb1150bf8bde17ac89c893a91f3275423583571a9a35442dd88f92dda3edc19f91130bde17ac89c893b12ba259cac58d11217e40144ab860912dd44e623583571a9a3544b768fb707560d741d992f7005a00840ee84eb030e309c37490faa22716ec23583571a9a3544b768fb7067e0eac1ae83b325ee444c8b789b5136e18dc8d4877f200a1b8c4d791390eae4a9c258954f935653e621789aca2df0ecc0168f53aac245bc1a648f98b760ecc47c94f90bee449cb7b81f3069923e6aa7864708d60d5c6a68d510b760d6c7a981c32d265a2419f88f91f6d5a4e23596931a2243a2b49c3571a9a35441ad88f8ad1316ec4dd89b90ebe44fc4db4f53ad2611ac1ab90052d120ecc0168f52ad273e9cab186ef184d5a261ab968904063c12b44c5bb227e25eaaa7c46b06ae35346a885bb12a6553cacd89410d9a0cfc34a95ed1f6d553e2dd96f7069a553cb11861b12aa1d8cb19c1411291588e1d9802d03e6074aaa7d6f70b76553c4aa87552a22198426d86cd2c45553e2dd875f227e25428b7c32703b127561ae83592236155412c916f12a627542dd894f29f243ce3b9895093ab27541ac916f08d60d5c6a68d510b7643cc87c95ec93ab0d741ac855504ca096429d846b06ae16ec7db834d13a945be29d846b06ae35346a885bb2dda5b247db89d5867e5a32235c35d06b2156c235954f13aa58cc2f796932d1245bc2b689c52236250ab49c35d06b228244b585512236185c4a8820b12f145beaa796330bd617bc07e846b0ab60ecc1ae802d00420eac1ac96890ada45bc35986e325ee5bb487d81872d265b6e30a8550ad27070c4a6516f81fa16ecb49876b0ed25a348b796c986ba0d6435a85552dda430e12c90c2ad270d741ac8a0d22362552b46c35d06b226cc88d8940ad1317ac07e85bb06ba0d644fe86b50aa2155430a96ed04b20994502834d0ed626c2b19c9d52a9e11ac2ad835d06b258cc3238550ac6716ec5048a0b0eea27148b7c3dd13d943ce1ae83590aa20d741ac911b0c2a25444a9875f12a927562ad835d06b227542aa8259227d3efe4a9876512a927562ad88b90d62553c07e846b06ae00b4010898d13aa17bc2f590f30d265bb40c18967129a45bc0ab9633136527562ad846b0b76282c4ea8a0d0eca43044d949d588d6282caa7855b076627544d98fbf0c2617e24eac5bb06b60d643be89ed15f6547c48389d508622784b24c4b10845553e2dd863f2a9d5656504856913f944e61d9835d07560d6489c556b827e0272aa7c55b08d60d741ac8a070aaa0964a7c956a8acb1594aa78a0e88d711ac2ad83b32d1e5652b21c55d0ac2253aacac46b2ad716ecab59594ac730a64a7c55958c7e283aab5c6bd0b75159e35986e3235911aeaca846b0ab655ac53390f307c2159ab14c9b70abe26c2ab5d5950b7617bcab586b92c520f742b34f3b84ea3ceaac5cd11217e23a2ab5d56b03ea17bc23595950b76191cac5833f2c7254242b35639ac72542450a563987ba16eca8489f3136e1d8c85f8a16ac53157c4f58775140557b61d996ed03e617e2ab5c55b038611aa2b3d56b138511aeaca855b005a0084af685ef2c5215842b38a011172547c0c2856113a6270c50183b106ae0f744f58489036211ac7c0562987c2250aaf6d59501fa156c1ab802d0042299c0c195ed2c52252c2af89510d6222e488996ed127a0a540ae89412c670b2c7b956298ab615842b38a0122260a5410a89b0abdb25942b0893aab2b17b4aca855b2af217ac2dd83e107c657b44a9962392a21dd44a455ed8ace2722acac6472b29574eb428e8103ba39c2acac4d70bd617b407e85bb07660d5c016835b06b2574caf6958b2b2a077c0eb82ad2c0e526c7bf853d1f11581e1ab83591a8614f46b0497b92f625c2af6c1e32b29574e4b6896b12be1dd41ee8962ab7b0d741ad95d3134a26e4165876b132656f450c55d386ba0d6c16a82d10ebe26044cb89bb2b7b1a8c877559ba9c2254aacac35706b23a4429e8e9aab170d5c1ac8fb10a7a3eeaabcc35d06ae00b401094292aef1a5429a556b8abe2722aaec4d702fd553e2b3894ea9f30ecc88986cd0d2a17caa6dd4db141553864a0877712a1536e5048777136553464d489c90eee272aa1ec5bb21f653a437191a8a607253c0ad898ea45b0ecc1ad85f5245a1b8c88c5127a24e2844507877713694a5e94b89f313ee1dcc4f852bf826e27da94bd29714221dfc50a52978ef21dd4507522fa352284c3b58a0ea45b25bc4b4876712d546a68d4876f0f02285a906d20d0ede1dec50c520d94261d9450851a993761d9c4db5127a24e26e43b989b6a24f1e043bd8a14a0531e044f94c1987665bb460c50019392))) (q (ReplayFast.packedGroup 6 0x1dd44d7867f04760a14354922f136223e4893846b0b96072c2f783370c36265c4d987590e1e08a40c784e9096224ac28289ad063a221c057881c8bdf0d741ac861720b511a62be830f047611ac2e585bb06ba0d642f885ef136226d41088637227225c40aa84691102222c45289b320ba44422bec30f047611ac2e5898104ee15f42f889b10f87056c347846911121f0c11e457d861e260411d81a50b760ecc0168021257e06142be85ed2d1e449a95fc30f047611ac1d9922f136217cc0ad865109d548be18785bb06ba0d5c2f691270d2a161c54f51398b760ecc1ae83ab045e53a489391a90be250f435992f8a227033c7a05111a64a23e24bcd63b02ae05644c546a7876600b4ab081d88b0f26a42c38591224d190e2c889ca8b0f16342c594d0861f1a9c11d821b042a0c3c2dd8587241a25e44be85970c852fce5f98a190ee227da5f9c77d0eca27ea321c9cb0eca27322c3c6a70476086c187833b0b760ecc2c385f3224e16444e34587861e1a9c11d864317e6162c53385bb067e4c940d2857d06ae07cc2c34bf38b760cfc107833b06ba0d644bd905d1f4e53dca6d86d50dde124c0c78d8b22225a243bb88dd0962268c49a89e5026e02bc5f98922a22328544d289f7026e04b409e8925126e44444864d8b8efa1e0c50a46a78b7608ec107830f06761a9c6c5897b224e0cdc30d875909b643ceb448a150f0627da85fc3b306ba0d5c2fb85f303ea55da6c5cafb1172547c614c0210056028a353c5bb0476086c10a830f004200ac4bc897d1172547c57d80a2861f11ac2dd8357061e35446a696ed067e3eda187c23b0b760d5c18786a7045e1a7c6148d8b235a1b8c10a833b235225e44b585ef141d25e63b5897912dd362e19f8d1e98530ecc01689d586025742353c23b034a15f4353858f86ae163cb768c31035e33ea353c23b034a15f41ab8587067e16ea2cdc42f13b9163e61681af19ed161e6ff81af1ee515f601680210a3e061211dc58704760c3e34986b107660d741ab802106b60eac0159083264a44ec12a92f70826028a11dc6a70b0e15f4187846b0b9616ec1d9835d06ae0d6c1ac89d50b1e507482e83370bea1684a0881cb15b608ec3c1878113e212c44f1842f0d0a275a11dca011412268c4c884e904ea0ae4347823a8b1f16ec18786a713aa163c8d48c291b1625442cd89c89b171dac4aa859b139930a61d985f512f2283a4eac6a70b0e163c2dd85eb245e161c2f8830f0a360ecc1ae802d06b643bc0eb46a78b0e15f42c7830f0b760ecc1ad894113aa1a9c61486b3283a1b8c2fa9443223130a68d489b515e7166c4d449d58b1e25042c385bb0bde26d44ea8af3235127562c78587128217bc4da857d0b760cdca0889d5136e2bce14c908293ab0d5c1ad877f135e12c44d6842f13561a1634e8c288b0f163c18785bb0b0e1a14893859b29a125f650b87651429161e2c7830f0b7625044a9959b0ef6253c2cb89428afb163c187857d128216ec1d9802d2bc6074c0ec962312fa17bc2c3894f0f0225424bec5bb12a63efc3bd905f129e190ca2545878d620ecc1ae83ab0dd24bdcb09457d861e0ecc1ae802d0756578c0ec96230afa1ac42cc85930d0a4be437496128afb588c1d9802d03b2074c2c7830f0b760d741ad8587136e23e482f90f521de512c321857d136a1a743bf89ab135e12c4a7c48f9936e46a44dd8d8b1369161e187858f0b0e0ecc01681d30b7623e48d48979142e283c3b285ef142925e63bb876b143217bc50948f9ac460ecc01681d90756417ca2586430c46162410989c68b0f588c1d9802d03b216ec1d5897111f225f482f944b0c8625dc31187810b0e25e247cc76f0ed625dc2cc897891eb0ce487548dd8b765a243bb876515c2285a387c5bb137226dc3af877513762b844d74685876616642c985f28b1f0ecc016868505223d4c18786850e1e07cc2c7457d87660eac32186230afa17ca2c7c3b30bee163c533470f8d0a0a441d9802d2dee0d3417482fd03ad1a9e1d985990b2617d2342c357005a008434286a70e1e03f42f785eb1276252c0c18c5f127a057467d96ed22dd1c3e38789550d0a16ec4a787672a022542387c6a70d0a1acc196834d2dda0bf4a2146a78d0a0c3c2dd8257052a2544353894f0ece1dfc4aa894909b65042353c64315e625543b496328d0b0c3c2dd89530d0a190c35389510ebe1dd44aa8949065a1d543ac8ae10daa1bbc24984b1125224fc4a380af0e1e0a4c21b88f48e1f0cb41a68139056e2fcc48746a7861e16ec342895308d6172c1d9857f0b160a544a685f9129613a43438505110e23748b78295056e0bec172890f127e1b6c38784712cea2512342c953129e1de4b19430f8b7623e418786a713aa0cec14a82910d0a43cc4a949d58b76449cb1c894f12821dec4a946a7861e23e44ea846b06ae35346a885bb07660d7401083ab00564bdcb768fb7067e1a1431b90050c3e1b8c87d92a72df6250414b80a28d0b253c14889b4861f11ac1ab8d4d1aa216ec85f830f2dda17bc2f58fb722720cfc4ae430fa17e1a14533830f09ae55e2187c5bb08d60d5c47c86a714ce0d741ad959b05160c3c4db898112ba1d7c3ba82d5137626bc7db830721ea43bc25886a12a9d0c3e1ab833f2d123edc09b830e8d4f0d5c4a989b905320a2c19f8a151f6e1e0c95f830e8d0b) (q (ReplayFast.packedGroup 6 0x16ec11d8bf5076600b40108ced06ae16ec11d8bf5076600b4010891b09ae0bb40c3491b8b761ddc37b824f076600b4893891b12f908f61d9823d11e6190e11d8739060600b46b2423d847a190a48dc91b03a5255e351853692370ecc0168fa70dde075a234c3570bde186c7d384690cad190e2dd8d8b13ee093c183c3e3224d08f6479891b060e190c11e82ff29d108f6321899304ea255c4c9823b124a280c34785bb06ae254c0ad8f8712ca0a6c89f89cb047a165c2c2880f1422282c445862f114925961ab835b12ca287634b841292cb008401590de924b0d741ab89248c8708ec1ae835712ca1a54321852e92cb00b40109325030a255e85d89ca860f246c016802112da0c1c4ab8187030622e42cc82191421255e016802109ae4c940bf430791e608ec1ae8357123e0c1c492c6950a6d247e1d9802d05da53a2183c91b140625b4127823b0b760ecc1ab802d13261a3c165905702ba20547c38f73110e174c1838a1103a60ab42f7925b141613a428589cb0ac242ec7df491b91e608ec1d9802d0e721a4c39986e90606075a48cc35701a63e1c0ae896891e7093c11d85bb122a23cc48c892312361df43b88925124e1a4c37187329237246c4888919264a248a48dc91d004200ac11b809d1232248c479824f122a08ec2dd8357005a008457d8fe11e92249434a877b1242034c2cc86fd030a247c7c04919849e24542dd87830f0224741f1892091e7093c48a85bb091e246c4918783123a120448c843d027a23ca48dc24f122a123c11d85bb06ba0d6c358891b123a1e143b88921124e03f4a528b4a9237093c48a848f1fc223cc240891907620d6c1ac95ef04b6109c218891a891f16ec1d880210056249424787771246367cafc48898862278a353ca0f14261d7c508424f826a093a1a3c769141d093e1278021005604ec04e8289068e0c9c1a6434785121a9c127c24f11120ecc0169103068e0ecc016829e91130bdc17d82fd0c3316ec010802b013a029409f8d9f252d0ca619495f68b4b17444b2446987ba57ec2d242e987c60c3a127c2e9049e0a548b782fb0c310d1e010802b08d50ba611d82e9049e165c1a3802d052a0eccab081d2868f22244af424f847603f4174846912ae093c4448141068d22261ab83b3005a008444491ed05c644240bf434786860d1c11d85bb06ba00841ad802b12d6258c3b4877512de25b435986e3143a52943998a9f8d3a02924abc469047616ec1ab80212186255c68895611f9e0a2430d91a3111225ac4b781410ed2258a4abc46911f30ecc747446985d208ec23490c311f2192c7e783b3005a00840fb81d9064e454c60d834c91f305042dd8613061d11a617b82fb05fa11a2474c61b03b111a61a182e90b760ec41ab802106b600ac32595c708d20c3c3aa86612ce1234625a90f491133e4446847c386ba0d64b6d42e986ba0d6417487c32186155411d83572c3a22245038135124200ac1d8812b01ba4314b5b96430aca27fc34a90d691130d741ac90c30aaa05042dd8357005a0084309865711d2562c194956103ee2f4c14a8185061e1a6c54f47c385d208ec1ab87c307c205b44af47c385d208ec1ab961d02da25a2339c9ff0bae284230cc02b05ee0084235c13b01390ba6010802b026a04ec8a28021076600b4015829f01390a1617481d6849f0ecc01692a084770a143e1813b0ce611ac127823b004200ac30c9561026a0a2404e461986ae35346a88c1903ea18623e1c46b04760a14127867306ae35341d9835d07560d6432386231c2a5b242aa909b0bee07d48614673849e11ac2dd8357200a18dc3398f05040625dc1f089728ce70a14194846b06ae093c11d81a50042082486181f30b1e0b8c8d18619a13638522c7c3b3005a07cc0eb430f861e163c4fd875f13ed163e3b4877514310c3e50a8a170ec627ca14fc2e303ad09ce498891d13361864481424f8ca20a141d982730be6146c60e83b304e617cc28d851f050a0c3c2dd92970b1e093c09f829e8b1f0ecc2fb82fb05ee16ec94b8469804200acab5430f850a0a4c144829f8b764a5c010802b02720272139c23b034a16ec1ab827308d20c3c14f825d04aa5bb4ae9922c853f0a1462f823b06ae163c4b4898f0416055c4bb8cf719f60a7a2c7c5bb042e25ac3bf814112c50c3e139823b034a11a41428295061e085c10889570b1e5582187c285052a1ac462f823b06ae25a44c7820b02ae25dc67b829fadda5582139c285076600b417e8273052a3d4a139c28505fa430c11d81a50be211ac2e585bb06ba0eac1ac85a1053e15649ea83292ac22f4c139830f0f8628144ff876714010c3e4c789910ece265214fc23b034a17c4932828505fa0ecc1ae8021075600ac19686e317a60d3412a829325ee4a9c0514285850a07cc142830f0476069423585bb06ae257410b89b501fa0a7c6a896ed14ce26e4abc857d936e1dd41f189ae853f257410b89b501fa06941d98357005a11a40eb857d136257b40ac8cfa850b0a141ab830f12ba08ec0d2829f08d2574a2bec35d06b6162c2f5851b136e26e4877867288d300b40108fbc853f0c3c11d828512ba085c4da81a508d616ec1d98357005a00847db81dd09d650a40c181d7136e17ac14f95bc850b0c3c2dd83b3005a15f423481f129d2449c47c828503b2417c323944a850b0c3c2dd89b9136e) (ReplayFast.packedGroup 6 0x24d419c84b5282a0c6a18bc35706b6033c7ef8463082504a607285bb066643cc4be80e10676449c169877706b204a449a8469062e025c6028991083a279411382752a16268c35780af101e1bbc87a88190fe63e9c249811503f625ea234c2d301ca008401580a513b2092c23889a306260fce0678fde86670394010802b0666367c99280a486670394010802b2bf10c6ea6d83330d5a16ec879897d0676449c169877706ba0d6c231840f21de268c1148313083a025c485827f1fbe033c49a88dd07e6186c4f2897b015a064440d88290635107616980e5004200ac4c8809d04ea542c40788252db22462199c6ad0b7625f4879833b224e1ddc1ab835b08262bfc35294171f4e26444f2897b044e09d4a8583150322203c40c80af126a0bc619c9536847b2fcc4dd89b90ec626ba11dc15913761db44da4151847a08ec0a880e5004200ac0528d9f0139093e1278a110f0a27da127c77b0efa27c211ed3250477093c2dd823b05e215aa11dc23d02a203942348333049e08ec2dd835d06ae0d644db89970d5208a42409127137250e406987c30cfe1be437e877529b626bc32c892b0e1e0ce4b0484b50bfa186c4d6875712f619840c8852f136258a427488851fd23fec446841d115912061278af3136d08f612785bb0e6a26dc4dd875f137212044b2824f0e6a12044db85bb13761d7c4dc823d02a20394010802b298512062dd824f0e6a26dc4dd875f090226e239ac5bb049e46a40a8846906660d5c4be87350ed6269c50982bd01fa23a447986bd1f6d23ce1ae835706b6529458b86b51aa228142af8a0c91d312044b247358b7625f4127823d02a211a439a88e911e62572474c15101ca0084015891e8e6b0544072823b004200ac48f873888d30544072824f047616ec010802b08d208f4474873512f923a62dd824f08d208f40a880e50476008401589b713761d7c4dc87358dd21cd4474423d847a4812234c24f0b760d741ad90ef08d224dc87989b72d2626e249bc15101ca08ec010802b0e6a2a7a234c6ef02a2039411d80210056038482f846905de23a657180a488d3093c18385ba8667093c2dd82f1224e11a44db89b90ebe26ec1998151049e11a42dd82f1137226dc3af89bb04760d5c89380d30dfa1be437f83b3005a196449588e90e1d19664cb80cf1bb60a8a234c5bb05e225f4127912708d20cce19986ef0c961d52234c46905e20544072824f06121962234c15101ca16ec17890f312fa038412791270476092c32c8247126e2694234833703a926964be824b2d6924de1d9802d11d119660a880e50b760bc4879897d01c2093c89386590c962b8232cc357126e1ddc4d18659126924de1ab89a50cb224da125c35d06b6417c12590ee81c30ec401580e111a203724bec97d0eee1dac50c42f185e22bce579848184761cd40a8824f0b7612044798738890308bc34f8567005603940108b2b13761da44d78481013e04f44d74b2b845e1a7c2b3802b01ca0ec4070835700421dac11e89a70902027c4798659025224e2579c15101ca093c2dd802100560d64052809d0d3a30144b2848115e61e0c3c0823d13e21acc37180fd23592bce4d68433135d25960a8895d81ca008401580a5124b1a741ab835b0825196615e911285e30544072824f0b76008401589b705e2196448fc481014a16ec0a8824f136e0bc4240823b0e6a0394010802b123e027a39ac69f0dd20bbc39a491f85e203941d88357005603844d182bd11e63d040678919825224d2479c3b3005a246232cc35706b65bc411d873902a20ecc01686590dd223cc48cc30103ad23ce07280210056029232cc23b02a20394010802b0cb21cca178c0e5004200ac11e89f30d661b8c17880fd235a1fe634e86598d3e0292321c35d06ae1fe22c3c35d06ae1a542c5852e82b305643c2876f13f505460a8810111e515f601680212aba061a2b5d12707c643ca17fc2f1205227c2178c7850f06283a11ec23d13f61dac4f9423d8f061dc450b415994261dc44f8415191e605441d9824f02b2190c4dc4159849e08ec2dd8357047a056429989b10cb21bf40699003136a15742b5968c82b30d5c2dd823b047a25945fa824f05fe24944d8857d1282056c0ac82f08afb16744d442ff86ae16ec11d823d12ca2fd437b824f224e2bcc12785bb04760d5c37b912701a6538417f858713610bfe2eb815b05e3257417f8980847b08f42dd86f7049e15f489342ed87ba26a211ec3570b7608ec5fa835d047a0bb459585bb04760d5c11e8bf5005a0084a848fa885db00b4010858b0b323ea211ec5bb04760d5c5fa86f7076600b411e82ff05d908f612789b504760d5cb0e85bb005a00842c389a90b3a06120a8c8f306ae16ec11d823d17ea246417f82f1123e07bc0a8491f8b7604dcb44415186ae16ec11d89650ef624940a889ff131e056c48f894e92cb3e1c37e8f80923f42ec4e3491b86b60d64b244151847624942dd877d06ae034c37e8f8102a2070432c85971306056c4a141c187c627aa0a8c3b3053216640e0956302a124662dd877b04760ecc01689651236306414c89190b32558c0e94919924a25a44ff891f0bae24644c74c19847624941ab8c19129e25a44ff85d702b23e1a60cc23b124a16ec1ab80d30dfa3e0460c891f0bae25e44a54c1986ae3e0411d892512764c944bc496586ae)))) (q (q (ReplayFast.packedGroup 6 0x10ec4e74337866e0c9c4ee843f13c90cde481890b08662402199c3b106b60eac1ac8423084e02ec262432b86b60d6405d842a864f10dc21a89f2864710c4216890286370cbc61343178c120c8a188ca01113e262a150c6db06260afc15040ad815a02a44dc430f87660d741ab82e50d2a05cc2fb852e860f0bec4b685a512d10bee33985d50ba6280a178ca1107660d5c2fb89690a66190c0aa898f05aa43fa176c0a90eba27244cc8983058a227a174c60114190b9e16782bf12fd0b961ae83572aed0b8e1da91588477132411d42d9887251da16bc5bf276d0a8e08194ee85370d6cb69429389aa53f213dc6b314b504a63b7812884ef0f24b58427380760d9211ec7630e8908e62899326844f07c49954191879612420c5c3f1097105ae1e7966281531bdc054415d877e3f4a09fc3cf2bbd04e65aa816a825318ac5ff412789aa20ea08ccb55023103c61a8952e81c30d741ac9546815f25e44a5893d02ba24ea054c0ad01e203842dd80a9135e1de44da80af053626a42cb913e815f16ec3bc89b511f602bc21d89aa815f02bc4d440a981c202b4078818b015226ec48d89ad027a26ac21888fa81c303c40708139031600ac010813f013d038607880a907620d6c1d58359024e099c12f832d06560c9c070834313f6269c49c84c50d3210ac4ca89e9058a3f52093c0f1052a0d34093812901e202a43698613139904a6078831714ce02a41d983b1005a075c11382e7047215f4246892713f625bc2378af6824f03c414a834d076600b409381d705ce0ecc016829f0c31049e0788295069a0bec5e9861881e316ec0938775015202b40c889bb135e03c487a84b1135a10dc09e88fa81e316ec0938775015a06444d7812d015a06442dd81270eea26bc09b80ad1256265c36d891528720a8c06788291056204c3f880f108e226ac09488fb012e260413d950a82530c7411480a9015a26ec2dd912702522b620c8c5bb024e1dd41d8802b04ee03940a0830f252e0cb4309812b0276258c49880dd12060b6411e899b04521b6c18e96d904e620a42498ad92a22505430d89ed032225d213bc141026a2472127c1730a6508f611c905e844f0c9c14482e30699049e05480ad076600b44db8a17065a049c1448bd3053e0d32093c991015a26dc09382d70479049e05689b713220504113812704f2242a11ec1351245049e2dd929713e602b44db80a9142e0cb4149812702660d3449a892308de08e44d1831d07e508e61d9802d0471089e2dd80ad136e02a450b8141252e0cb41d9802d101e2094113890b0526049c099834d126a248cb6c89a304731bbc1728fa703a5089e06080ad136e0706010802b026a0272070c3b3076209a41938afc815302a42dd873f01c20ba435340e18ece1d8450a40a98b76038405481c1031608e4992823d13261a44860968b0ab6089c4e5423d8b7602a40e0818b04721a243b080e121825a2c2ad89c7044f42ec2c282268473276c3b089d6844f16ec1138a031422264c4a98a0b04ee056c2ff88a506222232113c6ab0ec21b5c4c789ff129e281c113827702b613a411e94cd13c60f9c3e2880f110208e437f8506847b0fe461441c183821d843b189f0838328443b689f68153038436989cb062e16ec3b181c101c21b4c2dd8763015227040c589bc815316ec3b180e10d560d6c1ac89c1218215fc2cc89c51286063c9928983044e09dc0ad823d137e109ca6684b3015223f44968f79064a41d211ec5bb0ec62704218813f11f9038639f80ad0b7626e411e876105da26d2056c5bb067602b439f823d07c64832056c5bb067602b4a6880ad0b7643cc19d83dd224d02b605685bb01c20c5c12740e1815a16ec070824f849e0f7c4e5418b804200ac6cf9675060e451a070c0ad01c2165c4e540e1815a28640708a0b1172272c85d8993140600b40108953030a2cf2070c57f0f8502be2cb951e815b16ec3be818b015e02b45f9824f1f4e198489b831a815b02bc070818b06660bc419b83dd0bde273448d8fa70cc21b543778f49226e250c4de89c311fa26fc4cc89c504fa063c34480ad0d5e0f9c114831317790cde17885bb0ef60d741ac920d13ae27fc48d905d0d12271c4f18a0721761abc1f3964309d2253c992898f044e056c79d880f102a1f1444386f90a0d0bc62dd877b0d2a3d2418b920d13ae242448d8888815f03840c585bb0ef602bc19b833306720bc490683dd13990bc62dd877b07660eac1ac891b11a22b8417886d507be107487c83170c4510762fe89c7128626f44e189bf1332185434483e70452524c4e24339a17627341788661226e271a19bc5bb0efa0cda18dc339063502be0c585bb0efa02bc19bcbf3049e542420e831b866e27ac18bc317063510762dd824f0673165c4e0433789ee2524016802111721f0c0c28989167a27b2199c35706b61a5c183848f082502be1f180ae8637135c2c59578815f062c2dd877b241a25dc499891b13c61abc057831b13fe135c107894e863716ec3bd89c72176253c992827d031a263c0ad918a862f17b42c3430786ae0d6c2418a1c8317062c2dd424b83b6075a0c5d0f306760c1a094c1290c2a186ca6d819112f504a60c585bb06ba0d642ac94db032225ec19b820881c316ec3bb833b004200ac07282d30666449c879897d01c204a404e935b013e092c4d18313062e) (q (ReplayFast.packedGroup 6 0xeac3ce83e51486059449282ed16960ccc29785ef093a023c191449d85da0ecc016849d03ad059634982ed0b0e1e7c1d5879d07ca14bc2f786b100421c542b1823d04aa1b442ce946902ca127405782c119e5059634982ed0b0e1e7c1d5879d07ca14bc38a856300420954368859d0d6208f41d8816519ca15aa2c7c591004d161e1768b4b0b76162c2c342ed85da162e1ef802685db0bb4371858b0cb2158a2c5c6030b760bb4359802707c20bfc196858f2dda04d42c5834c8b1f08c412a858f0699180e17686e30d6608f439296ef124a0084015961128a50bb630187130e3e18642b182550da2180c30c85ef0abe0eac32983e505da0ecc01685850c3e2d2230cc3ab0c06194c39283b106b60a5c1998925097e1864b77826f02762afa30cc357004204d4b3946038b76180c01383e10531180e2dd8587804e0f842c3452f86ba0d5c2c8852e8bdf08c437485628aff1a6c2bf4599931e180c4ac4587aa0205622bfc35d06ae1a422b5c3b3005a4aba2b1c6b10d2646b2160c2c1132e18644bf455d86ba0d5cac3449d80420c0c67242cd859a244415e897e859b0b3415c8912890b4c0c4ff443987620eac3a484be883b25244a3849b12510d1e50889b90436254a195c5330c864ada18cc21b13090c3e487891504362482176c26904be5bba168c7ad02821eaa167c211043625c210cc21914290b2e10182bb80764d3214cc347142e15ac509429785fe1ecc2dd428b851624c424c892e8517127425089dc8503254444f893c84fb0ec41d58333097d09e6248894a847b0d741ad861a8433283c2ea896a81c341740e940b3a782431c9d840a98d36159a013c0b301fa02a401380e104321e4c2c380ac8433009c10c89c081c326a44e089cd01c208664e48f8b13820d6421c89bd180a3eba070c7710b761e744e580e1056e0b4416782bf12be260c4cc92771286083c0e5897281c31dc42dd879d13960384475883911ca22a436b870d137a506413e827f128623f42cc94aa81c334d411e8493093224b419589be8153009c1d580a901c204ec1f280fd0bde159a070c0a9004e27044e680b30f4616ec3b49501139102ce01383ab07c902a64e580a9004e02cc1d5879907c902ce4e580a9004e2704199900107561e9c1f2402787c61a0c07089c904f2009c1408287135204ec47e40278d4e27244e389cd0ece16ec176833b0f5a15fc463888b104a086401382971305009e14589990dd20adc4e683b3005a008401383ab00560b34165891712be12140e580b30c4a25cc4e1841d2dce271214bc9c715b61902145c2b90576260c56d895e84330c64109821912e6257c0e586e1133109e61f189c70d0603844e482ed0d5e1d743c7879b139626a433f82810d822324408829905160a5c4c188fd059e09e2176c35d06b2156c2b1911b13890a661f189c70d0603844e486af0f3626a4176830f0532432a187c68301c227241f189c70d5e1e6c4d4830f0aba147c0df8299832a0a622aec3e3138e03844e486af0f1e272c3cd89a90cfe0a043ae855b0d822324408830f0aba190610c895e8abb12d4a0f898285db03844e483e3138e1a0c357879b13520a043c7875d0aba26f4320830f01c227241f189c70d5e1e3c4e5867f0f3626a4140875d0ab61b0446488a906ba0d6c35090ef13321b6c15f870b1ac6172c4af84b505d919064e5867f138e0ecc1ae835706b2446c4e285630d82231c467888b110e19044e186a1219a14d40b985f68c830d641ae911b138a174469e905912e60554ab1455d91fa10f44e4430f938e0d741ac859f20ba0a66109897281c303844e6879501521a144e540e18d060a6407089cb0f3e420a070c3e30d0603844e389c50bfe1bdc0548761061e1ea44e189a90ba2157418c864128411abe2dd87810d4d1a0e34186a7828226a2341c94307c6086c4e3457f8d821a0c2bf89bc8d330d5c1ad86a118d11a462f5858d0a5d1a1634986738ace196612a94be83330d741ac81988c3708bc34f867a8c330b2c4ad46018c02529a30ac6e30d264b4a309c9ad085a26aa304c1cb1341180e2e9898a85ff0bfc4d789b70efe26d211dc3032209056611d8159135d166e19c94a7299a166a300c9f3085a27922cdc4390b3517be34e8693067117b632a86510e7116964d684991375164e26b89548b1700840159220868f0d1c3b6876713e50d1e1a389f08b0f1a4c2b3457f86ae0d6c342457d834a00b4010817f06ba0d5c057869b0a6e17ac4c7815712d115ae3b3877f13f50ba62b582e9142515ae3018609140d135e26b849d1251157e13682612ddd141e4f6843313c1135e24984990656251a26ac35706b61a9420944b993b617444eb44b582f211c2240c3b32d8617ca164c5d109020b244ce44b39422263c16789b485cf0b9c3e944b18922056c4c785d1132512464a985d1129d123e1d98021004e0eac015835903422b3430f44838b220b92189c56312d50a861898827054112060168021004e00ac53185d1124111c61ae835712ad11be1ae835b045e5942173c2e716b911a635886b30f5910ae2158a0f0856281c2af89fe885756542ae856314010c3e2c9830e883b0d741ac8d92833306642c4855487e70b3ca85434384b609ac0e24339a94e0ce421e843b13e50ce648182d912150c8e19c8901064623fa19cc339064610d44e8433993ba) (ReplayFast.packedGroup 6 0x55c2b295f30a3e3544a4d4157812205443938713004e15fc0ed83b306ae0d6c1d58fd92cb64464054825d28fe358467d950302ae15f42ff899482cb02b40d281db02b2059495b821905020bb40ed809102a20ecc016829f08d10a060ed83b3005a574210cc09106ae05b20b2c15907ce02b4048835708e205940ee81e51f0d059610b809102a21d7450790cf131d02b60ed802701220ecc1ae835700420f9c056816502b208643338d4d154a1654af94219815a05941f381db004e02440a8875d06ae0a042ca8323200614cc10c815505e217544c981e521fd0a0605683e7012205443ae82c705aa11c414042d5929e05944a985d5058e05c404883571ab2076c17692b6858f02441ab894f02ca254c2ea8d5903b60cac013815106ba0d6c16a82c7127a24fc351847121de49b4172895482cb076c29d802701220ecc1ab802d00420eac2bf81650aba1a6c2ca95f3129e02a430f89550bfe358454440ad87ce076c013809102a20ecc1ab841d0bee02b42ca8d4d1aa25bba056c3b303b617dcb2d894f0a7602440a883b306ae0eac05496ef0c3e02b44aa446f8122054439383571a3a347cb77441d8122194c0a841758ab602440a883b306ba0d5c1ad83ab0aca17dc7ec869b0e4e05d420e947f091e5bbc3c890ef0582347220ec09102a2157c2ad96072dde09540e243e78ab6163a191c09102a21a8c0ba92fe85db5b5c23742e782621232167c2cf0b4a26d2172c5ff201109e638a91ac84a315ac486424b9fd610647fe40ad8bfe3582048c58b0122056412582ed015a009c3da82298b3a163a048c2ed0b160d641ad825116ea02440ac85630452135c10d8593085a278a128c2ed04960564056858b0f6208a413c858f0b0e1b0c1d982e50be611a4010835b06b20944a348d1484a346b43a4842306460d7412582ed015a163c2c386c306b605642c587b121de09e41d982e50be611a41d883570756104c9588ef905ce05c2114c58b0496254c172894b0d0e094449482ed128205644a782790b1e02b42c386c3076617cc3ae83b106ba0d5c1ad80270f62161487784bd129a24fc4a386ad09d208a436d82bf02e2545446d885d07ce2514a62841284a309e42c7824b05da02b42c386c307660b940ac85f308d20ec41ae835706b60eac1ac810704a2162c3d890ef0c06108c300849b12a624fc20e8945057e363c2098ef902e11806300858b04a20bb44d589af012210d447d449b8c02180c0ac858b04a209e412582ed07660b942f9821509ae521c24d8eb68c030bb41ad83590c06108c0ac86008c070bb41258159015a162c3d881070b1e161c361846907620d6c1d5835909820d1e3a4842704c646b2128c3470c06092c17680ad0b0e1e541ad835904a21364211425188060ff41ff82790b0e163c2ad815905ca092c17680ad0eba278c4f389df13d21aac36b80270e12161446d89e10bfe0942301c34707f209e42c7824b05da02b42c386c307660b940ac85f308d20ec41ad83590f6212241ff8d81235a1d24211860193c616ee4d6821b128d0d1e1ff83f9020e162c20a827904960ecc17281590be60ec41d58359091213048098419205909e6125815906b60d6413c8b75012216ec25c802707be0d1c2e889e3085a27c22ddc27901220d641ad8b750b160b944e989df085a27aa048c58f04960bb405685870d860ec41ab835b082602442c5848c84f30564125858f05da02b42c386c308d20d6c1ac82790846109c13191ad0e9213643d84279868e09e40ac82e505da26d42e889b084f316ec0ac82e5049609e22ddc15905ca0d1c2b5821b13c610d401383df13e10d1e0ac824b05da0d1a2c3c1590b0d169610789768b1f0ecc1d883570f76009a2c6c10d27f10b96172858f0b1a009a2c7c2e50b1e161a2c9c9d7043626aa2c3c24b05da02b42cd802685cf0bb412582e685cb092c17680ad0b0e0b9401385930b370f7c3da45938b0e0d5c299824b05da194c0564587804e092c17680ad07be0f843da86951b2214ba176c24b0b160bb4010802b09aa11ae09a846a897b0d6c1ac84bd084513561d880998132123426a456b92121744482432b86ae0caa24ec1950c450ce61d990bf061f16442f942ed804200ac09d8135013d092e047802707be092c34e828586b60d642cd94a7067227cc2168b7513c9092e142808f004e0f7c1f083b307620d74016802106b60eac015835905da0a5cad886e321de159c11e8263084e0cdc17f80c1014a04941fc84c1061e092ca43430f86b2302c6328c6f18f600dc85842ff866e02442cd860085db023c01383df050a1e4414cc33302760cda142c08f004e0f7c1f083b106b60eac1ac85bb05fe0a643718a69050a159c131842702561302142c285011e009c1f083df0b760bfc34e81352d750a16047802707be0f842dd82ff05da0ecc0168739291e0a120b2c35d06ae51ca047d5010d2619cc047815987c2009a047c08f0b76162c0ac408f811e1a4c35883b306ba0d6c1d5879f0f3a1c8c1f2825504be098436885850c3e5982047c5870f3e0eac3ce83e505da2d2c34983b1066612fc0b28a43011e0c3c14184d70b4a164c24e821b1425135e4f889af0436252224ec4d70b4a126410d89e2861f17bc34983ab07ca290c4928333061e12742b182bd043624fa2b1c613135d12764da82bd1341023e34985870f3e))) (q (ReplayFast.packedGroup 6 0xd5c1d583590b4202641838feb015223e482d8fd11e0d02a61d9835d005a0d6407040998056008401681830b1e499404883b306ae02647c382c7015d0266015858f24ca00b41d982c70056163c9328021005a060c04883b306ae02bc67b8a89005600840168183015e0a7c15b85990b1e156c34e809102a21d74168896b12d224ec4b088df0632232409d88111ef223da015c0a30056282401383df13da0d6c1ac8507087e2dd4483402b8056009c1ef86b50332163c2bd8099050a009c1ef809102a20d5c0108c6b19ca09e4140402b8146055c01383df012205441d9835706b60eac1ac802b1c1e05940548a090c3e1d2c2118506815302441ac83571a82350c01383df02a20d74010835b033205d405682970f6a1c8c0548ce482eb076c048835706b20cec0ba8fe90c7647ea0bac027033202441ac83571a82350c1ef81510eba00b4010855b0af60264142818519ca09e47bf82b709620c420b2c1db23061f44835809106ae0d647f6927d1dfd00ae0518157004e0f7c0ed809106ba0d5c1ad835902ca00ac70c8631140e06645dd8559129e09ac167813b084e0cda015c1db0146059404883b307620d5c1d5802b02ea384c6e48d2d29ce214c3e887e700e24efc0728107021a03741e94175812205441d9835702ba37220b2c02707be028c026918300661f443ea884922820e04193805e82af009c1ef81db012205441d8835706b23fac70b804d1d32055ca1194b907020eec8048415253a3ff20abd5e9230502b6117809102a20bc43da4099845e0ec414282790131028e05680a3004e0f7c26a8284815b028c117853b012205441ab80ad02ea1c9cb77825d1aa2540c327851f0532055a056c0a3045e1a7c2b381c1015a14ec04883b306ae0eac06981650c3e400c804824f096a0a6656d85a0849f25a42ff896e81470a64051858b049e02440a88725083a04ccb7781352b6104ce1ab82fa8147009c1f0824f0532009c0488151004200ac16480a307be04cc3da42c9876617cc34c809102a204d43da4299838202441ab8e991c2e14ec0e083570122059480180d3015a093c07282990b420d647f58d591aaa009c0a8835d004200ac02680332d221f443ea88492282017c06080a30d4214dc936900905be0f7c193429986ae0d640488feb034a385c02680332285059604883570382034c056855b02ca15942998173062625a2127c1c1043105d601383e102ca156c0ba920f0ac90866013809102a20d5c010802b014a02741ef83e1043235546ac827902761ed210cc09102a20ec41ab835b0432442c209421987661a7435085f28383009c1f082190b9602b404881510eba07045078969096a263c12785650532227c15b81f68533172c10c81c1141e02b44b484b5049e15944a7818f0532263c04881510eba237c46388e1111613dc0aa852321fe0b2437b85e1114e203416689b5059e0ae430442cd8a7602440a8875d06761e4410f8a1305d20c5c32d853e8593263c013809102a20d741ad8a11058a268487782c387be1eaa14cc98f012205443ae88df119220441ab853302aa3482127c02706ae165412741c18432009c1ab8359038216541ce41c18432070414c809102a20d5c1ad835901521e441318d410c62109c6ae874b1a8e10642dd4299804e0f7c14c8296838308642e5802706ba0d5c0e085370d420f7c14241c1843202b401381c112d64adc1ef896309aa0b620e0c09102a2009c1ef87b50b9612d409d81c0843314ec048815107660d5c1d5816505ca0b0c166862b060e0bb42d08fb70b161ed431890050c46072c17f8155043204d416442ff8b9607da176c62b060e172c0fb862b060e05bc013809102a2008401583df08d61ed2166c2c305ca059404881510eba05641838a0f13fe1a0427482cd0a16220c464950f11be12444c7816f16f50b361618159060e0b942e582cc8433059404881510eba285450189530d020862161c02707c20b0c17281650b9602b429d809102a21d741ab8a0f13fe25a4274868105da16844a78d4d0b16543c46788870a1605542428c5f05e31a7c2b3829685db1a0404881510eba2b6c4c788df119e221c28582cd82aa07da161c6310a76059417282c30c56009c17883df050a09e6048815106ae0d6c34e827908250b0e3158027012205441d9835700420d6c1d58359045e08c4131825504c235346ae8d1d0b420f7c30f81bf084e1e4485a82ff059a0b0a172c165004e02440a8835d06ae0d6c172872902b20bb431882f10e460f7c17dd68305090bc604883b306ae0eaca3f8d6085db02440a882b7015a1d7450789690602227c4c742e5804e0f8404881510b160a061a487b4815b14ec01381db015a055c0b28281030e0f8417d42d181220d5c0f081e51ee5061e0ed809106ae034c80185a1030e009c0488151076600b40e996c70b35061e1ab809101a6076c0a883b306ba00b4010835b030e075c168824d21dd0a0605681db02ae02440a883b306ba0d5c016802106b60a046aa8d5905ab1c8c0b881dd1f0e061c163d23304790a060ed809106ae00b401081e503c20a7c0c3828102d90a7e048815106ba0d5c1ad8cf71ee633ec3914219aa1e13a45b8850a82cb14ec01383e10855055e048815107661c6a056c1db012205441d981651fc6059405681a503b6009c048815106ae00841ad857f0e26) (q (ReplayFast.packedGroup 6 0x22b2282c0ad159913d61f8842289af1afc35d907e89ab301c93544b98b7e12e225ec1170152187a25cc1f3291912d69ed93be89673cdca988f82896313dc13944afacf20afead78f4e85430afc150449b8e0e595c88a4499a54a0b7a248d5311cb9123e2f9969723a912160809354890703b4b0744818b7246c223dd2852cdd11c62e2966e8053117c014431380a241ac424807906264efa237d27f210d0ace55881d880530acc014446b889e0f448bf91d888d300dc98d427d87a20b542e2827c88cb37bc27e8e1688731af476d442b85ea4c5a128c14d04a10a160288284883b1c94903971087e7111c14c439f873e32621c4c4fb07110f9eab88bac847b0f4411e43b7a0ce40b21d9c53b2a4d0ec604292448757116414c43a58b8a33c21c4c3ff06c10d76a0d8e8c86b7116cb254359aaae39821abc0fb1cd50d1e22a82b68673115416a4337889e0b52071c5c5059100a69df906f020e07e401480e2866b02dc07143238b8a0f44163832286670f44a40917e8657131493884be864f150c27a432387a251fc84c8298863301ac9f0431787a20b1a156c2ad03ad0c4e08381f91d150c461668460861f12bc25d87b280430084980430780424dda17fc02116710bee010938c85ef008469942f1804211ea176c02125310bae010904e85d3008437340bd804202f2044c0210111024e010809285cf00841c442e580424dd216cc02127250b56010919285a300849b742cf80424592166c0210dc90b26010940a858f00849d142c380424df2160c02121190ade010909e853f0084477429980420eda017c021005d0a5e8b584650fa10a3e0fa96c10bf10a2e0109668851302b42aa4285a8da4bb2140c44d267d058e00b83a51002058a0aec5c502b909f6b3281d68337075c19a819a84f300f477e42518b7e5252127c6b52b85092e3e79372847b1d2c8c24229889e4fea10cc33f044507060769226833b576443941998cca11820c3c02101022d6a0bac61d25b50596079951682b7226c40441598602540a0abc10d078603a49bc415188be4712099c6a123d103862d686310a1902be34f8834815b00840ce81a3005d02a6010920115921d5a051c467243502661a884492479025e01083c909a60edc8e7917f1699024615580f5011f4c740ec402d878e0e541c696a7071500ae92383c90809009e13a83f28043009c1f0808f004219f4013802b005a172c29783b106ae0d6c04c84130122025c1ef92b08123008433e8027005600b42e5852f01320c1c05186b101220ecc1d8835707561a1c345870513fe28144c5822f051e46b467586f50c3e27f417585ff1f75028e010867d004e00ac01685cb0a5e02440a883b106ae0d6c3ca878b0132104c95880970d0e1a2c4c5409980420264501868d13b5026601086890131025e0108a030d1e264a016c09102a200ac04b87950f2e00b404780210cfa1ac401383b306ae028c6a38ffd235a17cc19c87470b225b141418fff1ff618d425940a3804219f40544097804e0f7c04b40998d0e274a04bc02d011e008433e802b004e02440a883b306ae1ec413e82951ffa0c3c368402d811e025c1d985f306ae0d640488feb092600841ad8423083200b44f34097804e008433e802b090614bc6c8802b012205443d080a2805b1a1c4ef4021804e0f7c057808f0056009c048815107660d5c2c785910b2e1b0c2f981570152008401681331ffa03840478099086a10b41288097097202b2099c3b30056009c2c78597011e16442f9809107620d5c1ac813308323fac04c8435099609441738fe4826702440a8802b0b1e1b0c35880270b22055c0548021235a1b542c285970ab6023c3ae89e313ce27744ef89e10996174427487090a0a20c446d4021815e02441ab802106b208bc6a094691a8e33dc20c81328153055c01586b1012205441d88357253a10e48d680a91ab9055e01586b1012205441ad835908460d1c19940af805608a4013402d811e00ac3588027012205441d98357005a00841ac85910d8617cc0c291ad087202bc7c38f7f1f061064070c9e313ce17444ef40af8122054401586b10d8646b421c8021004e16441d9808f0be60ec41ab835b075602bc09980e108263be46724133930e277c0ad894681c30ecc04785f301220d5c1ac80ad0962092a056c9eb085a274a054c08f0056009c04883b306ae00b4010822f04aa199c07e86d1148616440c285f319ee35543188484811f023c01540a380561a4c2f786b1004e02440a8852f0e2611bc2f8823d058102664f889f70ba227aa015c0a3013200ac04881510b16194c3da40a3813200ac051846f015226cc056822f0462263415c899e815b028c054858b13da00ac04881510e3e0ec41ab83ab2dde159c35b917f141a278424c8d48815300ac04881510e4a009c35a96ef07be04ca04cc02b0122054404c87a50e4a02a435a80ac815302440a880990f22028c506802b0e4a1e9405480ad82665bba054c09107620d5c1d586b722fe3524095828a81330264015809102a21e6405485cb026a0862054c289076617dc17b84808133009c048815107c20b0a015c1590146009c048815107660d741ab802d00420d6c015858f0ab602642ca8199140e259c4fe85d31aaa356416a81868133163c01580a3004e02642bd8a07129a085c4b340998b1e00ac04883b306ba) (ReplayFast.packedGroup 6 0xae63d887b520be53ac15c48e196c620f2242c44f09091e9e383835108960c6440f884b10d21e9a46fc6f72e25237637b87b091b70e1430f48d1840618c40f187df0fca44f4405939505a6087a467c44b107123261a8883886270efc18948c78b8a28ec8bc48a98a7a10645ec46278072189a452c4370945227e392875926a90cf6908883f06791b3636693148eb7077c165432d865a1d6a448c3f910112236aac81aa9117426c576404f901622bc835804e91133bfc7d88f4b110f423c3e88e0c910b2d4c79e4883879e151c25ec5c5097922062188bce8e531ca4b8c40b38b5a02ca131c26b084a5262130c26304c2016c16741b58a7e06d444842ed94460bb21d9c3b3094521f601e885f87fe4aec833485da1fa1b263ef800910a9169e36485a68f3f0d3c3cf927c8f530e2ca3a87a8865b1ed419687aa9077014403483bb20ce026499d8d3690731e7c85c449f893e1e02408c63b1021127e581849f179120d677184fd1e3520c66e884fd1b8920ae0d884fd1495209e27e8ac287633ee41d84537883214dc5e747f38f821fcc05244b5808612d2412c8f125152056076881490332ac4311481781da457240ad49f0381204627e8aa890131124265870708e5200610d82e08fe7439404e40a78182029a3f4c10701211f7695491e48fa7470cb8047c3a51a5b7a3ddc1e70362501a3d6c40f080e0bea3d4c7c12ae5063e1cb8547079e205c5b3404f83ce18c42d68203078a5b7c5d09091160642e45e4942b0c1a063c691804f064a22423d3c559273a11e23d2d4eb21b606123d1c3cf0f4302d416a479f8fce1dd23cec03b03ce4f8a3cdc73b21ba14b48cf47978e82133c3cb47998a564ad23cbc75d17d6544488386b30e911de6b818d768bf700e49724541acfa1d4c3768298867b00ec0d5942f03b603942fd8ca329e10aee37b870c835b07cc59b41a783c61e5a087c2030c6e0f043a080d522e2077c5788f7d05761f643e881ad034e202c457906b043e1de43078bc9067a1ab42768541021e22423cbd1f903551dc60f985bf0ee258123cacb9523051dce380877282c34b64a7b81608f27441c5f54783977e42a4241477181ea57f23b4c87d289117562ea82988df35a0437c87690f061dc45fd47698df25a045c7876917151d9e07a961e8cfb2a8c33e8a868eb30ed42298451293617ca386c5bf03e217da366d0e903ab0c6c0ea46b38eb21d4c12b86610d99168e03f857e85b70eb42d1425183e2094213ec2d104f9025e2278096820b0b6c08245c984621d9a162d0b70589162e359870c85df147c2c5428f96d60a3a099c6b7026502be17780ae87ef115c1fb42ad8b920ab2193c50f064d1e3e28793228f0b481c8e0478180d25c3a2f2c0fd0bc9155e2ab94b68eff13bc8e54105820a2a4a215c42b23e51dee3ae8bf48ef318dcb67477580d2217a176c2ed02411dce07692e48edf198c33787368edb097413681c48ed72e647bb8bb0812b2e945bc876b0129142e28594848ecb2ccc591876516611d9e37983f50cf51d8e09a814109191d8643284408e9f18fcb1e449d88ae455a162c8b9217a0602148d6e90522127215cc2b916ca2d5c1628b8c8427084c5438a65041e29da109c74f0426084452b474f94a6086c53a4749ae2a1d245f68781170d1d263bd87790ee62e123a2c03f010249bc9224735971239e45f6876517090ae65a88b6105722dca38ad6bd2d723d0c0748fc8893b0d0c24e81c48e1f1bd4278449da0c2127237ac70f0dea3aca387c0ed01ce3d8a386c69d21e1037699b80dc8e170b3488047098e9613743d94705951a2a043c08a8e8df35a0486c8be70ed62e0a37ac0eb1cd91bbe50d8a4f087a2942094cee716862ff4094877317251b9e02383c325c21f7403c46e583ba4f3a08fc11f0ea2130a36ac6d515c91b865f891828db74f5c92192808dab2c3c3b28b10848303fc12046d383be4a8c8c146c3a43a0ada360d30b261d1afe93591d48d7743d4a8b46b5aa620f4a357c1070d4f03a422587e88d3310542514691801a4de2205c40b2dfd1a3e0f18cd88d1b1a54368468b83be078c76e4689807e091c07f80c729051a1e0768b1b21524a22342c0ed01d23b2a341d2910b361d5c8c246458c8a1c9cb8942ad83e60ab2340c44b01d2490233ec76b154d0a161428a4d000a4b7a339c8530f9e4a0230cc0510c31196e2f98c9f0911196607492028c8702f42144641a412484cb3b461b9a162bc216bc0f505ad1866ad392ec8c2716e429592dd2536309c0f885f50bf21ba432292a68c130eeca1b4603a522580423086650a69180684d81b11b5d17fe041808108c117be39f8fd082b718fc19f870109a21af410c815b0f111756166819983321cda2e9c6bd0ba32f9c1ef8bb08827104c34e85f28b7b4ea414c42198c7e08622ddc0ad0c45169612a8261038a57ca2cec03727760d922cdc26521ee045a2ccc5b903ea2f122c9d0432a623db22c7ca7d24d6499c603458b83ea4b2a2c3c0e907a515fe12391b28afb54c47a6428fa5ba1044204934b0a560a3a2b5c3a502e1159e072942e8acb02040174563881e4e3a2afc5b90c8a187a25ac14d2dae397c743802e892f1054a234495892e125425a455d8e9e3f422acc44b2ad114de214814d017914be0f892ea8a1b0cbc0ea92348a1700745b643ab8b7a0eaa283c40107f6)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x91c13380bb069a050a2a2d703071615143d645a3add6168c1628e7a8f1b041408084e10bfa113c1e491f72292101c3c69355281a0e64260842704ce04748759052898323d4260478d820a47dc2038101235e0794270892b0f1a227a495c105020247dc20384e107324e1c07e8096913f3a941628e908f1b0f24227878d1912025a44ad6eb100a3a9473982c52a7a3a42359c5e50d6654f474a41e589c2303c10188951b7220146da83c70732493ca0691ef03ca370408c84051b592256605894890ef393c1e3839923de396c3a084cf0a822ea2402d5a721711e3631885ad040601445b490b88ed3080c2d695d48d670b1475b45e5add639da0f2cdbd0c6207922d1d6eb1ce107966d98daf28f636f2082c10518f239447568c751b6e168ca6b81b92dd643f473a8031006e3a4c1ca935924164c7c20884090a323abc33d81e52dae3a122d1cead1f8a3a7a2b1ce3b2dd63caa082c1051caa3214640810109c236ecb7584eb007e0ddc74b803721fa06941628ebd1f6a4c52162c03724fa1f7c41f87690f3d041608084e10bfa20141e392c7020a31946338dab1c9a06e41628e570b46179472d86bd0ac6394c2678741129642f486094fb0d661b522b1cc6718ca158a2d1c1011b564b1c72682c51cae00dc0dc8635078e13842fe81c31c9213fc89582b71ca6114c2d18e5b112a133c58545a389c2194c3928169065a0fe435c893e858b18d42d694f509f6002c4a7878d0782394a082c105058a06e401b90fc858b080c1e3810109c2303c60582c50b4636bc08c8dad0bca370420285631b711796329889e8b47080c1e28635036200f427f912b056e36e422a8dad26ba04343ef93dd107e07741b397071b610b1631a8dbd0b5a13ec94f8daf125621da082c2030c6a4b1c1e3810109c231ac6368db329ae49f40dc96eb03b61f943f090fd1ce2202c8a0803102320884031833b0182050cb1685a3058a227c0828e9d067e3a02162cc6d09c2194c74e82c50d7a17944a645a383b604040b685a32aa2025cb7481208ac747dc2b18940900b250c6328c671b56393ca9194ad006e20124a1cfc51b6a31c463781b92dd643f4739803706ee3a42402ce4906ee39323c6c4fb12851da622393ae880b133c3b4402b81fa138420281230055101607e9191080a1e349c547fbad52087400787fb10092516319923e912b396c35e862b09c217f42ba8895107e25141b3492b878a01a41a784e10202303c6de81190b5a36b44a78db9089a215c69383f903b62abc4954943869e16b44a190ac90ef0d3c1e28101181e36f46e081190b5a13ec6d6894f1b72133c43b494fa48e45241fc86f726f60d824a6ce9d0bfa3a543a084cf129715045f749498202251e9238407012d25161fc91f714f6394c2a085eb0e82133c5f24943908a20f4263881f2b8a111cae545e5889e17924a0c3cd089e0a6249fc1b109fe42aa2f2c5e5229123d647a84be927b39ec72480e11b5d134e22783c9056d0bde22784d3079245fc163802b080a0a64171810327164fbc2138267023a0bdc829493b83ae4b1401743b7876e404a43bc44d10ed1fee3fd882a88870ffc22149399fda0144784493790f61e2249ac3ab287524ce4858132926356bc2c346b581d21ad2491c4c50986115c491449fa0d6127a497d5311b59248e22c892286af3ae497683569117070c44544a5894a01e2496c5c529a923be02791e49157116c14c485badae499c72f46c18e9659bc31083b5070a4a72356c18b02851aae0d781df0d8119262a383cf173e51d4212461187a21922306c53b115516ce2df802500b2075c9b59524814f06bc94080a700c5082e10584e888db0534477941a841b083410b846d22e513a630885b310aa183c30686df09d2216a308c6ab0d5a184243bc0690b5a21dca2443d381ce0f4a495c10114f64ff45e549298dfe2b3a493d6bf01d203ac6d8458187a2107c2a3921887270e4c2c0838c8c931d2c324861e924b03a4466487fadae397cb6a93b48d6f21fc5b3839700361adc1b891d9031d15b60819246888b0c5c48e87d287ef13dc2b6853107f2111200ec397079a1014163837106de00741fb92389247449453e47d394fa499c20887d324d522d633288b492431a6c8ea491983e60b5a0c1c04321d214ac0f8814d07de060a16bc2ab0b7e0b5cb7281d7075a062c01293828f335c0c48c428d80824754146879901491bce37886f29233149c48c491f8cde4a3a0e9c15303a524762048b7e92374cdc93c4919a69616f248bca7d09d524560f68908922754c476a481583da2052488c1a52aa1243eac2838e8de71bcc14c490d86a2112441c490b879a0b1a24dc0ed03c601c43ec87d7098e429c24d4909a22a0e9c40a49078e4a138c482c40d14f5240e38387d90fae131c853965723fd126e076956d285a126a446c1eb111924060f181e702e123fe1f5848891fb0404aa5924691f747c477948f983ce013c03748f7834a4c52479d19d02e2079c74148f1a9321f0493747698ed24d72027c7d9009e1f420d3c33f034d23be2df81f326d923ae3a08b468fdb080c92a4767adae1d9c32f87328ecf05340f781d12dae1ccc33286630fd9171e27e929482732ac4b84412f83de040c22a957505561d9c67881390b8e04bc5a6488d8a062232474c2d91fe5239618d94668d2303a406880050d21) (q (ReplayFast.packedGroup 6 0x2c420b1c63503620f1403481e109fa349c00481628aef04141e28e770892132c6d7927d0fc21f8c42688792a6639cc1e383950aee1b54a94940d003613941c696310d311b561ca893d0a7621da2bbc1c309d6426c31a84f995d20e5e1f1888a8173061426d83c9072e0e6ca9683e50daa13e405c96eb00720e6c57887d120d6424485c804512b20e3c2bb95068173136c1e4952d078a1f0c019820324fa28fc3ef80b903ce4844ad796791e791f0e4958df900621fecb6f44f98daa0f2426d952d04ee13e4b7587c290eb0f945d382cd221e1ccc34e836e8f870f146de8dc10b5a0784941889d20d621d43c08bc91606111c9f544f98792136ca9682771b5e39ec73f927d0fbe44f427c95c88dab136c1e4952d020a20b42cbc0392dd623ba27cc4f72a0d0e5e4a8839709f2165cb7583c925fa2bc46268c510fa216fc163906b053642e471083952875165e27c85eb079217f44aa8c21184a0e54016841f126913e627c96eb25fa2bc471d8c4f1896013a27cc5eb125625546fc8031072a1f0a1cbc1c309b60e5c27c96eb0792136c6dd82030362165c6da839519fa0f946e084d10d7a2c3456994fb21820eac92d86d48b2f3f146dd44f9838636bc84d8597072a33f457484d11cfd0e5e1cb96eb1b7a13e46dd43979b5e39ec93e87e7128600241cb877492a30614082894f2dd64bf4715494f8bd637ca477ce2d187e30ec47c482d9f36340c67f88ef1be512ce2598def105a3dfa43ec52708224752416c033072520961e3839526b220941b9475b9b6a21f46d946e1878a532420c96468c0f132c2248ea922aa4d2408392791cd913166dd8ebd1d6a346c75144919d524ef475d4335a88e0cd42624397889611242488e7687270d441e28069089603a4b3c92ab0fa241ac40f860722e50b1699a82c486eb0e5c020837106e6242c979433d88f24e7423b42c5872e0104ae7926b06e90856383865900bd061619e939108c606142708393058a300cb758033078a1d6c101927d21fa2acc3ef87e5242220fc370887b2306494437b87310e4a085c10a895122d91d6e0198f7f100a5a947c184b323b659dc7b942c588c606141c984e102024e442ad96eb00660f14034894d069e080c93e90fd058a1f7c3f28d13242220fc457918304e6494410b84e987fa100c274439389c204049c883930ca21d6c601882d03be0b2c61a84d3083a253c70f482d9c1e20b485c475b984237bc101841d1bfa5c1431b81a71bd90e4e27081012722255c01c85630eb625641e3839923de0f9431580fd111a390c1018af1034e1f440b8906b268642445e48de7008a04341c98e35083e025a4acce23186e30cc47c4563985630bc47c8e16867b118c0c285eb0ac6256419e820303be256c1e3895d1c2a06ac3e884d3056e41ac719845528c125760ef8203078a4d1c0d8863527ba134c15b8e1308aa04346ee495b83be256c70a82cb1c410cf66f7895504060f1c16c82b71bea11546ec840526ba37f43ef87250ca60cf24acc56312b200e44ae8c4f189623e471d495da68e13e470b495ba68e3f1470749598ac6255e6f7803b1255158e2b185eb8066250a2b1c041258e13848698da1020210349fe923b120a46bc8eb915b0bfa25542b189070bd617c4704968f0a82077c59d8c628ac74b1c4aa91d709ee5b7c2b18fc51c4525562758fc51be1254e01993f892a310f421d8788917322e4a8f80a0929f043c713494d99f233d447c8f869287426c87e492b9bf2308c60f88f891ef352c47c900291eb133c5f348f383da01ca475c3eb0981227e05e8424912b0f8457546df805a0e549ac86df241521de1e392cd071d1fee27b94268f3f15045da47699d323a543b48e9c8f1b0f1c1ca920b008600b49ac851907d610942a9c26b0aa651d236fc51912651ace6da88f329ad1796a7590e32345168e12691d08b2f13ac7e28e728b070e6c28e836e8a8b36f46da8db3257236e2280cdbd214a36ca19ad3ad06690f6e2df82b714624be21ecc3db07b22f3a27cc1b10c6a078427c80012d5113e60d882030c6a07843fd434dadd6384217bd6eb1c5104160c281050bfa394417b8379078e0e646db8203069a3abc32883e509b613947558eb3086f18dc475434da4fa1f9445787df107e31cc63b95cd01c22c0c73a953d1d2600dc3cf90fd06ca1b7c1b184f90a0249ec69142f7830a394408282f71b6e5bac73a953d0a3e00fc21b8e9285ef3a7c1e28eaf1b6e573493e8e750fbe1f84a9e883f22822134a388e92816718c405941e589c24e1c13b80fd05ed061608285fd09c204040c28c6518ce36ac0f28e53069a395c32897111cb61d04267863717d62e8c1ea8540869b4e4472681e51ca6040427085fd0b5a18c494f8e49007e21dc01b804d2a6610644258853107e1f3c1b1919b156a0fe43e0843b116e2e742cb8bce83cb31944a44185820a040427081e50f1a06143288203069a300c2fe8ea118e231bcb888ea90c6e1d042678a7e886f00dc47b90fc869b0f1493e87e1109a50cc8a093330202201463d8c7d0bca3a54b88851f006e2ad475d90fd018210d421b8637034a142c9928be6830b040427086b3112a138408083c70732493cb8183e523de03f42d1803f017629ec24593fd060e114411c94a505f648a41268e6f0fe606142c1838a817700fc08084070a8a1fcc87284250486) (ReplayFast.packedGroup 6 0xf2c38e43cdae062fda1d8c6a909ad02661dd809886c31e3c845433581e60ec213cc64f08390546334815081c318d413c402585ee02e4082833506c2009426d8c03064236f43188c0b069e0f241cc970304060f1403495d72a62165c6d685230896546492f8db10a765b5c9cf402586c20f241cc970309b6300c6358db31d3249f407087df0a7644f41c7838b2d42009420f8e812dae07bcaeb867b0a4659fa1b0c3c500d20f341a783ff064236d4470836109ee54c42cbcdad0896397c6d895191b7a194412843cd879231b46358e911b660d4493e87e72a62398422587751d32194428f83939cbe5a7a19ac1050726165c1ff8321125e302c60783c500d217f4225803f066a36f40f883cc8b2f0e4c08285fd1d2e31b46358db329ae22cc93e81db001200c43f395311cc2112c3ba8e99079b0f340a685bf0b660a649b6802f093a44821c9c10507260c846dd8fc51b690e4e74b8fc51d210cd62d6834f2a32215c27b84fb1cbe3a2217bc0b90bfa0bdca9e8335030617f4a9e878d008605343218261072615862b0803324fa22cc3ef87e1242221348f2903d2a6640822b0c5611c66388471d890d1c55158610183c500d23f1431a8e1f1c3a388c4ac84492dbe2e84004856124bd0e4e10183c509c2475c206837709ee1ac4b6f88b71566315219ad53d0bfa060c26d953d008617f419a9531235e54f42cb83931c424084b5291e4872742e43ef92110bd600cc8f2903107263d9a2f5c3511c7638ac4678de48b2f3f142cb8c33186e387435a8e2303ce013c03844d589aa14c22cbc0331165131616687328967197c3328661082229f21b7d51f216e14c21a6d1070ea61bb424443098892132c40a42f7817217f4a9e81832a7a04142fe82f706121e347528ea30d6652441b74309820a0bdca9e80430bfa0c2464486df1d490c2608282f72a7a010c2fe830919021b7c7514309aa620f2426d810505ee54f402185fd069a091c07f836f072a5c0c9ac891d24164e1c208851901fa195c391867b06920c2422c86f12b490dbe2d683c500d2398c6da927d0372112c42e434d89b6041417b953d008617f43598335872a00b49ac920b270e146407e893285ef54f419a953d05ee0de403487ed09890bdea98833506a20bdc1a688cf1ccd0d3629e80e0866b3f1475e42f78fda36ea16bc11b08b60cd2129c4f72dbd044e4349288802b0314061825310361fdc414811301d2085432c90ed002906165d982cd0e662b8c290836e821f4f14b2540b9830a02e425982d70b2e043c17b861b069910deab38170869b0bdc19083ff007630946108df51256132c402865127d237c46ec8c030ee213946f6868f1bf90bde10183c505ee00e40ef8af1147e1f442b18e13186230b483596190ca242e46ee8e0f0ee2300c6ff84e50f06386a17bc3c51bde3e0c67d8cf7008e00cc51f8157129a5a142f58f36821f10dc01c81df069a5bac16582f711de38740878c0309ca38c221bc2030bfa3e5c7c08cff1a0600ec47c8f9b0ca220147c683991806139421b8f9e8b2f080c16b85fd020a18342cb83ff064202cc6dc8dbd0eb61944601839909ca10dc6e0460d9ce20c846d745eb8ca21dc216bc3c500d217f436a860d0e220b5c0ef86990ff65bac97e844909960ffc9e3915d1c7603b42c389191c0d0b5e2fe85eb1bde00ec1ff88d71256521c076858703b60b5c6f64711929e1e04b7593471c5512ce05c81850926136c3888839096620b4190861b00760f24612892b184219442df82c70536446498495a2905b00ec101882d03be5bac16588ef18063872416c3c9078a37cc4168d051a0228fc2df81db058e0a6c44fd119211512ce10183c5069a12cc01c81df15e228fc3e8856320d6300c85c8e0e896737bc019894d180612ca1a6c34d1f0120e6082883907fe0c846d7803d016636f46018a2d06c644c484848398b2e39c2388c0b9030a1b5438881df0ff65bac9a395a31c551fee0ef8203078a4bf451f8e148f0317ac7084711929e17ac6f786e18d6a235a36ac1c3020a058c2cb803d2dd60ffc0598dbb1b7a06c431a893f09fe1af46e0865315f258ac58941639ce20ffc0b14597add636ca0b1ce7109d6488c6d740b9830a0f1403480b902c61b5410186e103be1c442cb844909962bc451f87d10fae41acb0c8781214e42445e48011020e4acc2d587c30b0619441fc933d2cb91f0e6f38c5518a6010441c92788b2f57742cb471183be080c1e28af1147e1f446218c4720d6013c85c8e352786387a370c6e10ff6577410183c50f86011c0198a3f02ae076c0f381e30e223cf40208d5303a2345c41cd335284d1feeaee882c8dc3080c1e28d091bea341c0198a3f11f2076c7d185bf0a3a422a162c2af058a354a36ac0b902c617f42bb860c8d33077c10183c525fa28fc719460d84060f1430681df15e24bf451f87d116c63882306c5eb12a90f5e1eb82988aef0f1c1ca8539005a01041b883eb113d058e082857702c65774101860d078e2ca434c96eb1b7a37042d681e10c622c7234ccdb92b9a3ada306ca2d0c1a1b54848911f0d311b566da95cd1d491a6622483512a6620e46de460dadd636e20b1c577020a070cb7585fd1b7236ec22484cb040606c431a81631b7a1a642728dc10e821b846da8395005a21dc20a860c8d3336e42fe8b0b15a6194ca7b8dc10e82))) (q (ReplayFast.packedGroup 6 0x405495c8f9c89b318ec31f8e4289733e5c7558ff1268e40aa24fd4e51ea912361ef83e11571101e21196352c591016326815c87af5b54a5243c5859a183219cc5c30b8249ac8cf43218c722f9ca7d8be885ef13145fc42c380820e6c16142d98b861572162d4e710d10b0ea1392f306e10a8e1e5833884d756ec3e8415189660f2c1ca945d02a25c0c20487d284a701041e5839528ba5c0c1b9841108120b0ca5d8598845b0f1c1cc9703058908ae0d0827082ff05fc016419b8b7e07cc15584b90336356a106c20d07be0f8c5cc420d97820f845cb420389b2471a0eac3c9075616fc2ab81a78536020ca82407b8b7e07c403d814d26da0f248cc82ca83470f24455417f872a107c05c412f88ba117ca4d94008173499c9054093812628e41ef8a48812718ac1f08a36811b03e4327408987920b1a041c3c92d31009696092888003000401285fd017201ee01f85bf03e2309c874814d0d9a0cbc0ea85170a3e14a42f28209283605fc135826d04b2067c04480930aca020c04685c904a20f5c55f404f87c22e92000c001004a02e40aa804f025e0ffc0d1807b0892132c19093e91bce52440b88901102d068e000812f009e0c846de412f809e02e40aa8001069e01a4082803b025e011c106927d045608b468c412f800202e40aa804f020a009403d880503460f1c12983992e06080c71691ef222e390c31581a7080a05c40978de684a7000405c8155009e0414012807b100a068c101803b0bfa094c10688b31b29094e01d8c551c5a13840a6803f0232379c9ae87df242220fcacf81ab06ca0ed4228845303b6240427b936d1a61068e01d89591ade0832042c047007604343ca937912a60c2c0ed80e701820694aa8817080f738d46c6820c809f00041a7802500d216b40278085007601ec95987d127b101ee01d832100f50216000804f07fe16b41a78025078a01a4042844909964acc41093f5107a22bc37b86fd0e0e0e249eb8dc11b6236ec2728655069256a45814085864236e2027c001020a00ec0278105007600941e2820303ce28fc03dcc47188623e2027d3d90fb21f44457849e800300941e282f70172000474c8e171ffa034c023803304061a3c93e87e1109a54cc7f583c70732445c7fa8157147e3d3ca48816c800302e417b83c5010a00040d186708003021403d80b905ee0f14000804f0347080c0f38a3e809f30b47088c310cc1000604282f7078a079c0008203147d00060f383c5185e30ac6ff8563009e080c000807111a201e2042c07b0b5a0bdc01283c500d2041474a8db30892132c023927d0c621da43ef84e50caa2d3a03dc5ad01720bdc012807b010a0f140348e951b663a5c224927d0d9222ca042c68f0ce101ee17b80250bfa0414151825309c201ec04286572c3a05f43478e1a82fb17f43cb40858e5202e203dc2f7020a094c27082a3034601ec042817d1fba45449ff42538d1e38420d1c2f7020a079c15180b90d1e30c46ff8119040637741e98a2e810b0a8c08280b905ee009403d803f168a158407980b9007e139422a817d1fba4ffc04286e90e42101c0a6856500b609b40d1867b04a6301a151c10505ee00943478e1280f70a8c226820300f50a8e464888880f73d2c92a8f4c804b02e4012815507920b6403d85cb01aa083424682a30595123601280b902aa0b6403d85cb01aa083424644c18a3e14ba106c03b069e080c1e2806924fa22cc51f820d0fbe1f9441f88af06ca13a4928448d80f60f2405c85fd059607d48ed8c3d188216fc0a682c705364db414c842ba93606044ea9304859716fc16388ab0b2d01ee16c807b06420094ad18901054724c446b407b804a0b6401d820301720f1403d82a324fa28fc3ef81db2da22402151c03b11de113c26d83c90bfa0a642d582cb03b624040e881030ada0a8c04b88eb09190b2e01d8203078a06ac16587d90fa22564457906b073242441f280450c56243a03dc02505b200ec10180b9078a01ec45990fd156628fc0d280c103b6079c48090310206554203dc02505b200ec477844f004a0b6401d84db079217f414c85ab00f64f64a1781ab1c76314c07289011f8a025c24682a312b2107c260407b84060f143ec87d1115e41ac03d810723221cfc581860f0c6a38ea16cc02505ee02e416c842b0ca2147c354803321fa069493284ae8d5330c4257c651079216fc0f894432d3e0a6c1b0442b804a080c17b80b9078a10ac338927d006628fc3ef816d03ce484425746719c2e16b43188ba1222a0694b27442b804a0bdc338927d00661f7c90893d91fea35544a442d9804a080c17b80b9078a1aa416c842b24fa00cc4598a3f0fbe078c9088fb72cf256bc7a6442b879217f470a8c31185a3f142df8c27029a43a40f882c71c1e569414d8d3f26da3e14472949b260a161c2158a610e3653ea16cc6a9004a0f2417b82d9006622cc47442d98d520f2417b82d91c211aa601282f70d1e385c6178c2b0ce2079c02786998d6a01c2347c0331166353c47b46719c2230b44a4466981822442330c87f0a26397a053c035014d127e1e2849e8cbf4a6c3b3464f83e657f2306c0430f35052e344814a8bd7032c493412f96aa04ba271c3bb273109e6271827882a319c40a845b395f622e22ccc39510ed165e0f8936685b70ed416d44b38cce12ca2afc6470b31135e1e5855e883b) (q (ReplayFast.packedGroup 6 0x4b840d2803f2d9a3a8c600864b18de31c40a683e9064609f4291824d19c9151601e84670b1a4f2c2a28e731cee568430c8e75054639722c6cea51d6e5684a998eaf10a61f9c38a454588ce00f41e596cd0b1a1e041ff93d7107a210c83590a70ee2192c2a28eb48ee34f5c2e28843214e0ffcb66877128fe3a8c6378ea107d220247414781ad9a00dc1e58eab1d3e3ab485886190c9600fc0608e650ee256d22c6c03d2d9a119c270858d0c9a192c760839d1d6a3a8c2678419007e04042038b9c8b1b138401e8467006e0f2c88b839d18021d9c2c683bf0ee20d8c1b283f909ee53943e392e1231e238c0d280c1087610f442987e720de08443bad5b717cd1dc6a72883c8b1b31c46378ea11d520f0c31e84cf007e040420387ad179e4ffc5e084310b1a398a3b3c3cb0f41184630885850e111d4e41e962688cf00f402384670ea639ec94086db0f8e3abc2e2906b0e2a250475b475388ce00f4b6693cb0ece13aa2cfc4d1174d12a61cc859f0ea61922233c03d08ce12a401b80471d7a06e403087c90f8e20fc83593d71d5e1c5475b962524451c565a982a31cd1119e01e84670953192c1cc85a707322e7c20a83cb0c96445cb81816b0a8e00dc1a78df70c920fc41f584a907fe4f5c5cc88470f9e4b848c781a5042e086c0608fcb164e2ddc0bc8135014112a60238eab066a0f0c7328b5322c2113408687e30b5621e4254861e8b4f136c9c34467807a00dcb6684671d5a0ffc9eb883d1086211c83590a70f9e4b840d285451d6a54c4733844b28363a2438a94448a8b2d4c4048e67074a3a22233d6cd007e320464284e10232399c4a496cd008e040401b8eb507862d4c08687df0fc24fe441f914101821e8c1b1919b2c5a16cc1fc823380fe2afa099c6bd0bd500f61e58133007a119c1198df91c4617140ef934728c6192c71d423388ce00f401d81330a8a079c9ec95a30faa08cc6f945458f7a37c488e85a688cf00f4099854508ce37e471681df07fe4d1c8998e3b0ed313dc2cf44678266119c3b3c3990b3e1d4c324875b89b643523a9c6652525167e1cc816b0a8e192c7e590810b3d119e01e813308cd151601e813309c243542a295811bf11516099803d09c24354233c4672b21140608085b2807b04cc1e58dbd1b5e00f46da8a2d0a8a0efc28084db107a210c42490a71a5a0df429d8415288e36b42e282c91b6e0ffc3a9844b0c2206f46e0403d826636f46d7850318160d3c01e8db707fe4f04422883d1086131c85387530c960e64a76854702d641cc02b81e1252a37042e28b9b09ca18443c28db90dee34dcb704753826636f46d783ff2782211426385031b7614cc0e181e1252a20443268dc0807b36f46d78503007a138486a81e11b7614cc0e19231036220442d58b07128219346dc84cf1b811ca601d82c503be2bdc42f8fa28d8f18fc2ba41bd8dfa46fa099c133037a1b1c71187291c5a0a8c88e8de70c3238d2363c5c50d8e38d44a08e2d0e530ffcad188cd12020e942c346c780761b1c71683ff004a161c2b5c0ed0ad51b1e1e584e10f4243547218e3b099e18fc35e81010b6617ae5d282ed87c22f9a0dec1330b8a0bb40f388d3037a23f41e595a30bd6192c71541bd83ce234c2e2894103790ede37e84d116b10bb62e2803b0796079c9ec88d30fa2212417683b70c96169c2f5d5a328c638722d3c1e711a600ec9ec87d110920edc32585c50796138415187a105aa114421191d305b61614a43946307f2387c6ef8e271482043431e84cf024a2ae21dbce3320ce3882176c03b27b21f4483581e711a60bb40dec5c52436568c27b8c41187a38ac7e5864b29da492c0de805715610bb627082a321aa3794719888726ba5c2c70342c583561f4442495a3076d04ce6de8c0d181e3024605814d0b8a0f2c01f82ed1b6e0ffc394864b026636d451680ef1b7254c46d6844b07d236c42f58707058a11e21f4c03f0d1204e2077c3ff00d2112442f883b0fde02649a490670832001438387030df603bc2d7884b07d21fc443041339802192c6078c0b0b8a0f2c2d383990a8e2bfc0b58b9f28ea045c1f581330d8d1ca66db8c0f1b7613ec31d8389108a131cab68db101fe5c2472f941b040a081c865932f07cd0bb660585c50796138408082a312921e8416a8dad1b723704223810d099e4ab46da86d51b7616cc35e82ed1575169e3258c0f181617141e5839929da151c9268b9900ae045c31e81891562169c6e04139829a07bca6e81388a1700dc07f824720da142c1fc80c1178d08fe11f81388e3b18ec27e928120f655b2388d26b28b91bc60f98a9c8dd3132c58546df87c22eda18bc3170e651b5632583cb0a8e0e641c5861f28ea4b8a366c0470d99008609780208bb31bf431c85d88d9b47940dc930c8a5f076c29746c988aa0a62359c4b711b51aa632381f3282512260c883952bba21f42dc83cb0c8e51fc8eb840d0a2a487424487250ac11a3e0f990948d1b191c2dc9095060617ca338c3cb0c8e16e42b0868303ea504a327c69b0c1f13bc29a44ad895a12dc52045e5a9be42522e1c2550645165e1e585b90c8e187c2f987b10f5615ec14a868c8ac70c4414c4561a30a166ca08413f873204fa178c3cb0c8e16e414c82f105b611f4ad981908abb46143ab82db04ca43da125c24b10a514be27b909489d3000481790371fee) (ReplayFast.packedGroup 6 0xf0c9c4830b02ae039407682ea827f08cc3668e11057a0bec0f3863b0c9a242470d8dff0d7a03fc09f42fb9c220af40f3863b122a2cb46ff81ef0a6611945f0423389ca58741198e1520063fec7f98d4f1a96401c01983c30dfa079c8f28ac1147e45ac3eb80c5018607ec0ff85af0b62429c3dc850726d108ce27284c90466385c7fe8ff52016011c0dc8033078611249c4830b02ae1dcc07282eb820e3d3c255817084670f8c272961d0d9a139470d86bd04650b6637e86bd06410af670984cb1c2103ee049803d09c2435407d8e171ffa400c0dc803307860c2c086816d85463d3a07dc4e121aa024c01e87672c3a048436680fb1c26386c15184cf0d7a37744438dff020604fe2d9804e824338547fd804723ca1f4483592ed05463d3207dc4e10d9a384c70d84cf0d7a2f9ca8f94fb14f5024e01e8e9901f6048426d8e91079604fc749816d0c96101416c8e9d0c7a134437e8be90e661a4c34e866517ce083421e842f01262dd45e7416d807a04fc74980fb0242136c7488e971b660e740dc84051d3a134435e8ae9217a2e9209fc03d01f6038c090ce911d2a10641df8d0f079601a4833884f10f2048474984cb08924d2404c84e3094639842d581070e7e04fc0b6864b1fa105b674a8e9309963a4420c9279073a1174b56413f9d2a048474984cb1d221064833884f10f20efc22484a30e7e343c03480990b560f2c1f18fd082433a54748906710a61f9c6d98b5306b2547207dc12109b600f407d90d502d903ee09084db21aa00f407d8121007e136c749813f09a23a74326938709b61d2c3268c6d18d60f2c36085c5029a242c16a82050c3e0a6c2a683850cf6130c09582eb0d8a0c3a09fcdb31d2e06e474c863b09b631b4635813f1d3a1af413e83e102d62ba48a78ba484fb2c2c85e8be6827f136c326874b17462c2c360834322ce5092090c03d024212a40b64121807a03ec74c85c518da31ac1e5827d007e23c4090864b073253b42a383e9027e192402b8117116a1e12090c03d1d3203ec7498e950996171413e8e970c7604843268e9d0dfa1af41f08ba729f62e92090cdb31d2e06e474a8c6d18d62e8c58596e906861d140908e61021a123213ec4e51d3a18f413e864b027d09f62728e9d1d2e1af41f1823389ca04dc1ef85b3176103ee01e83cb09c243540b6833701f505b66d98e9703723a647388a790a66070c44a881081f700f46d984e121aa3a5c0dc8e9507863a6431d8c6d18d60f2c08c8e6116a604343ef87e50fc20c2c3f5880b2282001490a88bf01ae030407d8e8102da0af411140fb820200fcb168689161215fc21287ad00460cc201ec03d008e09f407d823305f60c8c1b2800102aa119c162884710a606e40d493d724a209cc8098403077e4beca114323a23a35c44a442fb807a09f407d8233006e1ef4b6681e727b2521c9a78ac12b461f443ea83f9086213dc060884922822d7c97081a501c6359c8088f8d0c962dbc6008243849a0c8a119c0470466090c17d83658cd21f24a9892811e7a485c7cd42fb88ce211c9eb827309ee0b140d281b91f9640c2162c467108e00dc023806127121f2407292110a8a460a121c4db006e113c86a959f0f924b840dc8d97129108ce26d803707965b340f393d90ace521c9a78ac12b461f541fc84f7018210f421d914125c206947e580e31afa35fca988b6f0a16090ca758ba5116e0f842108ab1118d03ee01e827d06ca08cc17d80fb0e5216d416240fb85f603ec80d92f11f4503ee01b83c301f61f7c3f09211107e4504426918324a2238c2da40fb96a6547408380fb1e7a4bc47ac42fb806e0bec162890108ce03fc423854485f700dc1e584e1007e0404233807f080e211c3258c0124a215141fc8ac114f64ff424588b728fe0984349921c846700dc3de81e727b2521c56095a30fa20fe4218906b10922d7c1198f8f1f1a2d4c27093ff1e7108ce01b93d90faa450497081a503ce521c56084310fa221245af906b01824d3c27b83f92b465b341e582332c2e403c01f864b16a6457c24f423387961384119864b1802499401f966b16de0404126962d05f50d9601e827d006e0d942b3858d0cd21f2497084a9213519a6908883f23064f5c57b458d806e011c27090d5213601843e487c72422567c8358af108aa22147d145678f7a5b340f384eb0ed24d3a1b2c03706ca1634233884727ae49441fc85670fbe48448c1942f01ca15122b3d02d1b02360c01f8b53265a3d7c0fc915f22ea23c4158c2b123bd119e3ed856708cd163627090d500ff00dc01f810108ce211c92883f9091611442a28ac10182027c050807f1ee915160ed94b11201119e01b87db0f9e460c970918f03b619a44804365806e5b340f393d9290e4d3c56095a30fa21f541fc84f7018241ac8a092e1034a3f2c119902b007e457c5a98f5c8467138401f8b6f020258b4a758233013d09f601e804708ce151413e83651cf63a9494086db0f8e56ec757436589b600dc1e596cd279613ac739864b276620f49eb83632c4a39d213ec4db008e0f2c071827d1d4a3abc1ff93d7259220f475e864b276509f607184db006e0f2cb66827d080a163432593b30f8e20f4970918f27ae0d8c1b281a501823acc1fc843d087613dc31e87748b1b3ab476083ff2a62134437e8e67089621ba13ec0e3006e3a7c9eb88470f9e)))) (q (q (ReplayFast.packedGroup 6 0x13943268fd129ce1d1c3e39215232e4a0406080311cee17fc259814d0afe1cec32182830e0e2f7421a8be8827f024c75a80fb08c600f41e583952c4236e475d804723ea1bf418783031ced024e07d803d0892132c1798a2d012604fc6428c811d8236ec751906705024ab442588531cce041c43587cf0fce49e49b49281005211741fc8916827f00f407d82f30126132c23183cb0c7604fc0e182910372092c37e86bd063e34a41f08b14861f0b4c83d928084973aa473f824b20cd0a466da8dc11b5e419c89782d2827f00f407d82f3012618ec2658463079604fc0dc82910dfa1af4164c30307c20f7c13e429180d2325c64a8ea909220b2483385ab0c0e33c4425938109e221ac448413f899636d46078c0b1b82419c140884b1b5a21ac7e1936907f24e02049c2f301f6132c22483cb09ca193409f863b0126070c3008b0a827f0f0c75185c5083204fc8334093807a010c07d84e505e60f2c265864d0eba118c000863b04c20c3c0dc8b0b01260d0c3b68429179e106473185c51f864e04678829121b60f143da430f8a6e36d2179c0fb0996118c01e83cb072a5c0cb1082f3008e0c3c31e86fd06260c7e1cb887486271bf422483c3072a132c021920b26b213dc1fc93f308e6076c434906b09490c3eb1084cb00023254760863b03723f0c0498e6d08ba117c05c81c309f10c0e1b7920b176e14b426242f3899611242318dbb1b8218ec37e86bd2a4211cc43884c710f61e2419f8fc31b620b4c6d78043074a5b5c90f935885a707842e340fb807a0f2c07d864b073654f459491171cea3acc63a8eab18f2078431e8db70786011c0d786dd03f20afe2e28fc30c4a1bb416140fb807a0f2c07d8c7d18f63ad475584e1258e36e40dc8fc30f421144211840d06ee34a40e18a4481f700f41e583c301f6011c15f82f31d5a3a7c31d81b9083254cc30c885110a6399440587cf0fce03cc04080412502485403c8e75018207e48af93d3290a17148c694cb25a23a141e2816f04462c141698a5c85e700f41e584e10ece456c8eb840d0202434c9fe830707c2157216ccb5500ed0b2675486191cd90afe1ca92c72c420afc160d51f216e51ba15fceb31d5a05b6af3812187c60c8206bc39507965c0c06b40fb879636dc6078c0b09c201dc6d680fb0c3236d207dc4e1181636ec60783cb072a567488b8dc1099e1af407d8daf038613f40d88b0d2d0e2c1a07dc3950796035e021920b0a32102c9ac409388920f0c5a9810d0fbe1f8c185886b10f200142ac84a7063e035a03bd3ff0d921704205403d807a024c03b84db01f6385c16c8ff50242402c268816d057e1f443ea91410b8a3fd480584d1008e034c6ac8d5507964a04a738f871fd60fa41cc87390ef62e9a15fc033230659e415f890082db402c06990032c3a1af40dc827c8243034c26d8ce11e9e03a49c3840527123fac0dc8399200503ee01e809300ee03ec326864b02da04843268e1b03ce1a643ec87d7098e429c94192d50b560b046ee416d82da1714164830e82db0f2c19b8e1081f700f4049807709b60c8c07d831305e647943e887d7214e0f2c3ad85c529ce05b2179ce1b03ce18f426886fd165a24245f48dff06060bcc54b91b90b0d0c4e26d8ce10e9643541898047006647943ea87d72282429c8c784051e96196410a86f72e263ec2189c5871c1e079c03885c506261f4207dc323012600f403b84db06b203ec090d1e50fae429c366812086b30c8c01e809300ee136c1e5836506b21014707436583ce47943eb90a70faa4504019804719c22b043668f4d0cb2085437b97131f6d0d663a58ce10666385461685871bba079c31d807108961f643eb880b214e171423881a10c3e1f2c0fc82070a9a1bdc8b8821f043a51cc23c8def067606941fc870929d6477c5b7432380ee136c199803d01260f2c19182d91c22079c8f287d90fa2202c1ac8ff90c7a0d94a728fe486cb35141e5839929da151c9269475003607e410f821d067e06bc7d981391f010d6626d90d5080a3f92191c093007a0b64708830f8d9a3fca16cc0e300ed05b67f7953125aa3d2a07dce1501f6386a090d00725aa15f207dc4d105b101de049803d079603ec090864b00ee3ff47098fe72a8a479203bc64b079601a41e1816d00ee3fac7fa8e170832112426593bd061e54ca09fc13f109d01de03b841900a20f0c034832320cd0cc62d596dc82db0cc47f5861902d901de1e18e0f1fca011c01981e723ca11242658157147e1f4440a8f4b03f217148358fb10fd201da198c33120ce1864425921123ca0a8c6ee43319c1e47943e8906b05462d4c7a543239096213c429921110f21f3c3f38323289e3842191c4490996026425185ab0bdd048607d8093007a04847fe90031fd6419c42987cf28c9048607d8093007a048470986cd1ff504860908fe91c2a0bee83395e923c9048609082fb2c3a1b347078e11057a4d2422489151bba4ab46ff80f581ea315a17dc12109ca193436682fa8243048419186cd1c250c8e090839d2b3a138428083211fde54ec70d4321899e48aa187c84f0b5604fe43c85ef094503ee049803d01f604fc175d0d529da006c2a38399079604f409b87a8827f04fc70a90031ff63fcc02380330892132c8f28157102a1f547a68fb722825244119d09b22f504fe09f8e171ffa3fd402381b90066) (q (ReplayFast.packedGroup 6 0x128c19893bc81f74a047cd40d79f2616d498840939d4a11bc73d40298786023c03b803d012600a406b908501f64084695953281f701e401983c3202606e42e286e706164e240fc810701da02440b840d781ae3d9c30c902081af00cc1e180791eb206e49b24079aa5654ca014c08f00ee024c1e18047007a00046458c871d7a3a9420c9533109e214c43c87cf0fce06e490a871516a649249b98079018203140618eaf1cd204440208e7b03f207ec22484cb0b8a00a4a48918d029a457cb01881b094643740b894cb0c8605bc473815b28422c12049c03d011e011c03b83952c420b0406b8033258e024c6cb903102ae3d9c0a8825281274b1c01983952c420b0402380fb0226055c0498f6e82270e54b1082c1258e03ec019811303721b9cb2f8252822700cc021935907f215ac01240fb812640e206bcebd1d8a024e35e863f02422ec2047c0771c6a00f41e58077011e04fc325839b2a7a0f9488b812d1b7a388c7168df900a200e40ab87c2811f01dc01e8dbd011e388c0498e2d20ce186422484cb1096379c9569211020e355c21b40938796138462a82d90c32379a047c39518a638ecb108e43099e1af40478e2d008251741fc809302a22092049cde70b0e5864089408f872a588416084e101ae22c40e18b0c80ef00f404980fb00ee023c0c280470796192ca9e91e50fa21f548a094e525023e3a0c2c3cb0c960e6c59483e5222e38a40c28e38811f01dc07d8093007a0f0c14081e723ca28fc3e881f920d621245a9951d2a66041c1e5864b049e023c67382be811f0e6c1e5864b07ca04dc59485c523fa023a140c3c300ee03ec049803d03ce0f2c325839b2a7a2ca48e9911709920a0420c82c905da161c03882850fae37ac85391a085db01441e5864b165254f42e28fc328fe0b6c22f853b0706212c9088af118420b0a164c0511be62bc47e187d105b621249304281aa7a37c470e8c351872389c01c8449102a1bf470082c325ca0abc2c3407781f6024c03b828123ca1b343e887d520320f2c835884922820efc2e291731a5a4894a7381f90a76426c32694b322e90a06049803d01f601dc0f383cb1c3e38cc31d85c5050237d457884fd03621f643e884c710161efca7385e1044615d432687771c710a067e185c51c6618ec6228c490796079c14082c91bc6161c03887d10fae539c853864d25aa38e2164c1e7074a4e0414183f901da240c0384281988a31241648e2880ef03ec049803d0786079c14091e50d9a28fc3e881f920d62124a8e9533020e2b546b68d6b00ee17147e190110122111c26588151f810a0601e809301f60a0417684eb15e2472471042ed83ce010c7108fc3029a1064223864305da38ac26588151c0e0e940f780ff0b0e29ba176cc4d18a20b262708376850300f404980fb0786079c034863b05021124265890905920bb4028841901324ab41be86190b56041c425885324221f9c57880791bb237b40fc809085db18ec6f88e0115e21eec8b887d1028a07e4b0c91870556377a164c63b0996079c48482c90832014402184cb08920f2c1e1806920ce0264425884f10a616ac90888790fce01c425180790b0e1cfc0fc957f1fa218a405f829909e6117422f864301720f7417642c9986a30e470085c50d1212d4a51820500b50a0601e809301f60a041648df31c3a472457842c9854613841e5863b1f861e84228842305e618ec6f88e2715e213f40d886bd26721f62140c63b007a03ec140836f0592387471884190d7a0c0c30c8de08607053402183cb074a190c70183c50dfe2f7a164c04309c20a8c0a682610c860b24179c4190c3237ac26782ed973a0f845e742c998720dda140c03d008603ec1e583c300d2193414087671c3a310461e83510832186483384950b8a3f0c0a68de1109633c422e845f0c8621541e2926717ba173c5eb4281807a03ec32684e500860f2c3d085371c39092e35e8639099e0bb40b640778796138403b40fb807a04fc01e809301f6079c1ca962104960a048f286cd0fb21f5c82084c7214e134437e9295250613dc1d3909d28dd0a060f38e331c7213441408df505922bc2140c6fd188a0e5490584f70bbe05442c3424b84961b34963902a84974b1c71440fb807a024c07d824b0892132c0f388150502011c01991e50d9a055c3e8906b2a3a041c14884f12ace3daa140c449102a079c1488280859341941694291872a0104a2e837309ee0fe49f94281872a0f3c63084f11f860104a2e8409082203fc1b983f922ba161c15583cd0316545a125c3cf007a0e54b8180fb0786024c0f3824b23ca28fc3e881f920d62d4ca8e81070d9a0a049638d7d1eba17147e1845d08be024405c81f70e723f240e1909b12510a0681a82a31ed5092e160824b05024b1c7154281899e0e5435e95e701fa0a040e192c720fa0f8c5864281879e0e54b81804324164d6428c852d01ae3f0c1f6933701723784b6b88871c05092e9638e3081f700f41ca9620812700f41e580fb0126192c1cd8b2907ca092c0c28eba849700f4049813f07360f2c32583e501f62ca4a9e8a2d030a3aa46e08e7f0ce6419a0c2c4630c7a1bf40c2413f8a8e1662049c0fb08c600f41e580931d6a18ec09f8ea100a236e40dc824b15363aec8fa86fd061e0b2473b424b807a024c75a863b027e3a8402880fb1b723f0c2e284630796) (ReplayFast.packedGroup 6 0x5ee84d938882df191c2dc83cb28fe165c26b87270be2193c01f85a52d3d057635e863f162902fe30a80be82b74cdc11880da82a346142cd80a8819b1e2c05fc585083901de323870c809f191ca0985b90be605ec1e5947f05321d6416d8387059d00f622580eb288100a634d925680271bf48f14007807a00a426d82d11a4a001c00980cd009e00cc03b80bf20423d9c81883bf080a03a4225967920961f443ea81510fad02fe03b80cd009e00cc023803d0052136c692800700260b441e881b922f61f243e687c724221efc835884902ba1014a2c906f1a5a056c1da845903f2597c29d86bd0c7e02fc2ba84f702d7301c35f415d9eb259e480941519092450485384d111c611d2027c0cd007a00a426d8d25000e004c75e8ea50372101476294ff0c7e46bc75784d104fa34a402740cd807a00a426d8d25000e004c7118e3b080a136472186bd235638b42688d290bd5004e01e802909b6349400382d107a20e54b4e83e5058203f400980cd006605447b3904b00ee40c4074844b09a24974b3c4151807a00a426d8d25000e0e54b4e82c107a20f9407e8013019a00cc02382d1037245ec3e49211235605440add0392cf23dba066c03d0052136c6928007072a5a7416083d107ca03f400982d11c76390c35e91ab1c5a161c2688a99026a2e1407f833f02e1004e6de8ebd02a23b12003c03d00520b4426d83d100ee004c066800702b605740b591e50fae429c3ea91410fa221243ec84c703ce011c560928109d605bc31e929509a24b5427b89151cbe3d0a0b7c033204a3dac1df943311c603a4225843522b905ae8f287d522821f4442490111afa35fca2c8d2d244a115c22c853b0b1e426a0aec0cd0d9a001a0adc033008e19340ae81e723ca1b3456087d50fae40447ab9141214e085432c88df1f81001e066801300ee00f401482d102d6001c71f80931c55001e0668029007a01dc009816b1a5200a403b803d00260b4406680070126171414d8e1d011230f46f08c410d7a18ec0f383d102de0f8405c81c302b505be2e294e7166a1f4470694091c0607bc6f9409383ce161c37e84d100e21f643eb84c7214e49a4941400785a205ac31d81e707a238c46f58e2718c2318c0038587089601c43e883e1012505ae16884db07a21d2c32684051c3a377c71086b503ce112c31d80710fb21f543eb84c71016219485385c508e21f2c0fc86f722e252a432c84790bc232e46f88113885a0fda066c01300ee00f401482d109b60f44089816b02de18f40c28ea318fe320c7568e670dfa1344066887509d60224259873307c22fa20c2c16f007a00a41e884db00ee004c089816b0c7a06e435e81851d3e34a4014803d0b8a0a6c0448fc318ea31e40dc84db03da0f8457780b9038507b61e88fd129ce2f9c25b87c717b610d490a41858dfa134443a83e104f905be0b58113005200f4009807705a23acc736844b1a5200f402080290b8a0a6c0448ec103723aa464a8c97145a0b4426d816f030a0f84577837115d210cc21f8ae7180a289a0c2c04103865ba41a18a7d24ce08fc93584d50c2e247a0b7c0891f86171464a8c9705a2136c1e88fd1270e024c3a884b70f8e485485088b71cfe0da49358e5f09aa187448f416b822600a4009807709b60f443a5864d080a3a8c0dc863b0b8a0a6c0d094790cc605ac3688af5229e096c5158b0b084e10d4580416b8e961c243d583492369044e014803d002601dc26d8dbb1b6e36d431d84051b821af426880891a522f9c6db8dc10dfa2fb439c865f221e36bc27e8be2802700f401484db07a20e54b8183e501fa044c009804723ca1f548a085c501120a6c05c82328027044c01484db07a200f41ca83e501fa18acb4e82c12e0601dc16880070b8a3f0c044829b088e02e40098de51c5613ac07486fd09a217ea009c1c303ce1af4009815ba0fa2bba009c6fd09a2161c5f68a9904762cba003c1e72d3a38fc7188deb0b0e01c43ec87d1098e202c3ff90690b8a022414d80b91bfa13f40d887bb000e1784111801304ea0a8496141138052136c1e8803d072a0f9407e969d05825c0c0b5807702261714044829b0172070c84d815b00825174208815106e61ccc46c8ead07161bf414f8b1e82b700f401484db00ee044c1e883952d3a5c0c1f280fd0b8a0a6c04480b92136070c160816b1d8239fc0f084fd15d22bbc702843f028a289c5cd91de82a30f44b8186bd03722bbc22281c282270e54b4e82c11b7636dc6e086bd2a421bf42688bc317da1a7418b40fb86fa238cb57805e81af0e9c0de40cd8c7a112c1df8351008e00040f081af25021b743e487c703f621ac89e8319109206f494a85af0b62508c20083fb28d5008e00d802304824532049c3bf06a201a440f85ab29cd023e38381ed11e6458c3eb83a7214e070203bc03d235600a601e8077011e011c0148eb7012654f49898fa28127023c03b80291d6e00cc1e58047007a01a481e809320360d441df81b924120c2c3e487c7020e4844835884920de34b40fc853b0b8a18a4a73864d21ea07648bc91eb028a02440ed87b71eca03340394093a07a0e54b109045058206e435e863f22f62bbc3e681c30f7e479c9054029807a0f2c047804700ee00a409f864b073654f48e991170992024c1e1804700d2035c20c9533109e214c43c87cf0fce4cb40fc80fb0892))) (q (ReplayFast.packedGroup 6 0x1454b2e9413079651fc998844702a20e540a08137025a517490783f90476008405486ed04be1c42010c6472826076c9d08129039613c4a8b86f50ade40d48ae8ec0803f007c00383cb0b720a640108693059a013c0c880310516094c51e80bf019a03fc992913b014100c6003801f0b720f2c14c8021059a013c0c886930dee111c323947f022e5b8ca7586d115ea1e2c393872504aa4e840b7969f147a17fc0fc90950142437c0ed80e5006201dc04f92e52b4605ec15e409f82c6027c74b8e951b6606c4373409f87fe21bca2084cb1b7101de83e84b90dce36dc7158df3268e3842027c69309c2136c2728f492bca28f405780a0804316e41e582990c8e504c2f98695004228f402781910b225b141298af5014207c40798602809f191c2dc84db09ca5a3c2bc82da8043191c2dc83cb05321384227911714f6045c05a951e803f001c00f84db0c8e008460183cb0b720a6414583ab00ee027c14f80d901fe04c409a9101095a425437c8fd1009e076c12795a31d51036600385b907960a6400f828b013e0a7c03b83ab01b204ec05082f921f5036600385b907960a6400f828b013e0a7c03b829b0756008426d8c030c8e51fc0e280c701922dd408f80d90e6e440433382710a92188c0ca85a081b3001c2dc801f05360f2c1d580210c8e51fc06c8305113d03660f98006813f001c00f80770b720a6c1e583ab05160a6426d8647270e008460182e528fe504c2f981db0a3615ec2ca9119147a107425b84ad148a04c409d81f3013e086c120870e813f359c63a94631a8901de14585b907960a6426d8647270e51fc322874b0e12165c0d0834b068a04d409d829f07ce557a027c6f900ed007e00380210b720f2c14c86d5009e007c0c8809f01b20a7c27a8a4102620b342ff81250c8e0b6c2bd909502b2036c0f9828482b3072c87a93a081b3001c00f85b907960a6401086d509ea013c04f829f1482032406382cd0bfe191ca3f82310e3e1d3406c84610cf2477c2a4881881b3049409886470b720f2ca3f80d902b6428c193409f800e16e41e582990daa13d4323947f0e4a11f416d8a410a8604ec97b825f28221be47e88d78803f001c1e5804f059a16e414c84e109ca0a7c2ff80af027a028404f90fb003e2752057c0f301fe066203bcfd11fdd013e00385b907960a6401086d509ea191ca0985f3009e06442bd82db016a0942027c021000e191c2dc85f30a36143c1e5947f0532139416d857b026e138451e813d014208bc99b812d0282504c36a81f32772095c90081290e1e08fa010c0070042136c3239387073a16e41e5947f05322504027829f015e04c4359811f2932477c8659673007e047c03b404f8b720a6c26d8647270e0e744a083cb053217cc02781312aa602be25688db1481013e2dc86470796136ca099387073a25042f98251053251fc027962b0c8e483c26d83cb0b7202bc0e280a106522f4a057c4db0c8e4e1c1ce85b9079651fc06380c905021d44a698077a9322914b2291de809f00fcb39849c8043001c010909500ee013c0578191073a0f2c32385b90532056416d8385053e29040988007009e01dc010909507960b342dc82990bfe02bc0ac8191073a191c16d83850a9e51fc520812502f21cdc14286670562036a0bcc00700421a3a0acc3cb0b720a640c8839d0e3e07c451e815901e604c40bc856282b31c7c39383cb059a16e414c85ff0c8e51fc0f6874d0f22071406380c902b25704131856320be19e4159426388ba098c06c41c58d5a290206cc12523be19dc0ad402180ee013c00380d90be2191c2dc83cb28fe0a6416682db0bfe440432780ff007e091c2d28021243e029206cc04f000e01dc05783cb032205bc3c8874d0e261c9c34d85f1073a191c2dc947f05320714301864f01e6188c1029443246e477c06c8142838b16e41e582990d3617c4323947f007e145c47885a5004219ec8ef921f02f30fc45204077809e001c0578191073a01dc38c872b0e4a0f2c32385b928fe0a64178845108fa0b6c064826320aa15340e2867b148a59acb2240778e321cac39283cb0c8e16e4a3f85f1056e114416d84ef0c9e19ec01f85a4809f001c05786470b72504c2f9804f00ee03cc1e585b9053207c43014077809e191c2dc85f307960a640bc86470b720f2ca0985f3009e0a640c8839d04a20b6c1c28a41018e032409280770c061aec14042518f6a0d241a5813502764ee4050829902f31a8451e404f8c8e16e42f98191073a040453d95c7081e1d9c16d804f0c1d02be00383cb0c8e16e427084e5015e03cc07f81790baa17ca0bcc0af01e6001c27284e10796191c2dc81790d06180c6b94179800e02bc079864701fe0942057c00709ca13841e586470b7205e484a85f3027a04b405780a105320a7e34e8a3c815f0c040578165050b443418882d482f3139427083cb0c8e16e409e81790d0658ac05084bd0d46153429a41798796191c01f852924ae091c0bc870b28250a0632385b9079651fc9d0861f0a9a14d43338ab084a7191c9c396e3073a1d2c2cb84d70e3e15342e186d0849f405c75994631ff1090626887488437297c10d8a82822f0f2c32385b90b0a164420e811722fa17ca11fc6ef15223f4454587050942407a11dc6a9000d08c63d9813b148213d416a41edac42139432384d70f660e140c2c13b1481) (q (ReplayFast.packedGroup 6 0x1c00080ad0f7a533c0f3954924361f54a4395a3206613dc8a083f91c5e3e7432a92e1231e0694060843b087a565c5b74021802a001c0008e9b19223b0c0108ea701523ac41ff80b11d7254c4735844b1b7e4f5cb6688431d7e429c32a81bd1d8d02c60288001000e006407740a9800e00040108ea7009e02a2010c00700023b0c74d8015009e00847588dbf2d9a3afc1cc86551d8e1bf42cf40218002001c1e380fd1b7e5b3475f93cb0732195473e8a7b0202452405d4015809e00040038019004202c40668d5f201224e47f683bf01a23fdc70c803303ce1b348f28a3f15821f443ea87d703f607fc06280c320d621248a090a710464efca998d2d112600542d7853e81a300040038fdd1ea2001c00086191c323ffc13591e4819b001c000803b019a409c068903710be045e9af80d981d2164a068c00700023f7488e8f6d0c32410a066c001000e00ec04f80bfa99e079c3e887d5290e568c42491411c5e585480a40bd800e0004a6781e70fa21e54424810d2a663d6a05ac007000238946f486191c6d02c6010804f000e00040348e9b1d863a9c1a783bf01623ac46df95a127ae3ae441e8847079241ac42487cf2866508c20a841b288e39ac225881f0b5e0f9400380011d3636fc01b8ea7077e324400c839d0ab64924970810b035206d2058c007000202a67ee8e6b0c323ae403ec10120a10086027800700020f1c03e80a92012386400f86cd200a0e6401993d90fae429c3ea91410fa241ac0f38001000e3fdc0238ac125c24a040608f8901623ffca988f5125aa085480680211f7502c6265932d04222e8a00fc3c7222e0e6400f40a9800e000405480b100eb390481b804727ae1b6c03a40b181520f1c05683e4815f06240a540ad8002001c1cc954d2a9240ca054c001000e0f1c88b8399013e3904824846903720b147d6409faaaa29ea04ed5491c7901f602783c7000e000474d8ec300ee3ac41ff8dbf008e5b3401b93d70db63afc41e8843108e39f41cc90a70f9e463c060809b1d7254c4735844b037a3b1c03e8021869203fc12380210f69026e1a784cb089246ec38b85cd174501f6abe8e8c80ef0f1c0038001222e0e646df96cd1d7d013e1f1804f000e000426d84e509c201dc03e8ff72012403431e86fd07be2eca03ec007000200ec04d83ff24a220f403e88491c82410ca999026813700040038e2f205e13a480a808b88ce214c833407dab12211a03bc00700023ac474d8ec31d723b1c75386fd1075013e1f1804e80eb211c2338fac809f1324000800709b613942708013078e0f7c0a08137027a04b42a08075009e403203ac007000201d41ff8cef2a9a3db4826916902522df404d802080eb001c000903b009f04a4992802181421a5c39e943124ad007e003800120121b3480240139d623a6c6df8ec31d723b1c1ff80370025001e00380210796007c027952d2dc606441ca86470b7201dc349878b0e4a1b4430993a109ae06843bf94791fa2096c0fc90950cea016c0ed842701160b9426181070082141403e809d008e01d43f0914121364a048bd8e72813b38746ef80d11b69022e00380210796007c027952d2dc601dc3c584d70c8e06441ca85b903421a4c368825b00b651e427987252662061cb0040778b720f2c998952d2dc606441ca864728fe504c2f985970a4e0db43a386d104c2096c12c93a700b64f441fa802f0392188a027c6470b721394b4780312cb9008600f8007004201dc04e804f0b72191c1e5952d03220e5404f80a9212a022c24391d48117064405490950b7259ec1e593310c8e54b41ca809f015a0dac95382610abe0bf418081c30116099c892811e811751fc0458143053a12ec08e822a811751fc04580c70192477c17485ba815b06448ea80a9872a191c2dc83cb28fe0db413094de813f19bc3719478809f001c03b804f0262007c0c8839500420f2c2dc9331059a02a404f404f800e008404e83cb0c8e007c03b8191072a54b42dc8561212a4cc416682db09e602a402791d48153001c1e5801f00ee54b40c88395013a191c2dc80210ac2475a04ec007003e01dc0c88395079654b432385b9013a1c2411e874b090204ac84a94790392130c33a8427008202f204ec021000e1c4c392801f00ee06441ca809d02623f0c04fc4f5148203cc90f409d8042001c38987250e4e007c03b8191072a0f2c2dc9331013a027c1b585ff04c202a41a5813b0c264d12054c7130e4a16e41e593310bfe06441b5921f07da191ca3f87b30e9a162c6038153015a05d48ef944d0285027e003801f004201dc8ea809d83220e542dc83cb26621c4c393864728fe0db41b48261274e0fd414640778042007c003803189ca136c27083cb0b724cc41668031028204dc03b93290796191c2dc851d02a101de32382db0b720f2ca3f854d2652149c2f89101060a4cdc9d3921f07e250d2018c4e50c8e136c2dc83cb26620b6c270839507361584018868d0ede51e42aa8265282100c62dc86470796138426d84e526620e541cd8561212a0b6c27982cd0062013e953921f06d617fc1808565015a0274058805a8063139426d83cb0c8e0e542dc839b0ac24752010c01f000e191c2dc83cb28fe504c2f9965d004206441ca836d06d246142cd933104c21bb42f4875709ea06143da4021800e139426d84e10992007c32385b90be6) (ReplayFast.packedGroup 6 0xe8c92481072ade01f604482c280eb004c02c839b009e136c9c382770792008400380011c8a01d40f282d7012638ba03acc5d01fa0dd2027c01300b254f40108007000201d4023807d0082509c290851123ca1f448358849009e041c03f800700022d4ca998f5b1aea35dc48d407fa6263e9203ec39b000e00041e38b292e060104963945d284e0fe420884f70a22079c8f287d90fa2131c835807d208e4a54817407d800e00045a9951d020e01f49f98da912363dc203ecd8712363d8203bd0a926d101d600980592a7a008400380011c6e37eca0487d1109201d48338e2480eb54f400080071bf607ac1e38b291c8a4b1c1488e2e80b3008400980070002016403b8047006601d48d795310d9a36746cd90331ed2479498987d50fae13ac8a090a700b608547ed407580ee004c010805909b60f240038001072a00b49c39703083e18ac07e865700824b1ca2e953106e6104427b86cd20663da40f391e5093603a49f387d91fb60e8c26380ff0692494c2f0810705fe1bdc03a40778026008402c8001000e00640348c5b1c7a079c31d80771c4a0d441df8051235e54c47178de90b0e112c348810900e2042c3ec87d10fae1efc8358849103e429c8378b5f067a16bc2d881fb082e1c0c2e788ad07621ee40db857480ef00040038e3d0c7600840f38c5d18b2004c02c84db07920e540169387083e195c02092c728ba54c41b98e2f082237a427b8587093601c470587d901fe0d2426385e10bb61bdc1d1869105fe041c03ac4b70f5e050a02cc007000201d402c86cd20460bec81f4075800e000462c8c5d1c7a38dc0f3863b00b2389483380b510964844a048dfb210a016c7178e0b0996242202cc0070aed013e00380012a3a4efc80e40218026001c0008c93191e0104010839b2a7a4e44161942706e239f475884f707f207840448eb909964fcc76384e516520f1c75392d11195008600380011b7e011c6478c9300d23afc0108eb1009e54c41e480891cd60164746871d01d639f40bf8ea70aae0efc3d384d50b560a6c93340598002001c6df804f2a6239ac75f80211d6218ec0dc8047191e324c00c80591d4e0d441df805b1cfa00d40f084fd21420c2c9e487c90f9a1f1c08581090292051c18c87bf109216c42ba9433082e0ec202dc689283612d40cb805a80b303fc04483c900820e54016891d0e220dcc05c91cf0722070c0c5805914b22ab401180cf15b9013e00380011d7e008475880411d72112426585771d4e00549a491551096214c735810710d61f3c0b2921505560304746889122bd00860038001258e46bc8428ea71d721864735401f8996023a00ac00700023a9c8338eb88027004c0038001002a007c01090091c3247943eb90a703ce011c7fb86f726262b047c480c10cb200fc7a8915f27a655ea010c6f7000e000402780ad0041013e000800700ea1bdc000800700761ef4a6781e72a921f643ea95a3290e486c819882f228238bc7ce83f909ee0e648c792e1007e030421d81a522be142c5b787391f9a32742f6823709ca20045d14021a04e40dc41d8116803f004c00a8007000200848048e190066007c7f693d90fa22124add90671ffd007e0098001000e00540108e190066402437b801f0c56079c9ec918122d61f442d5906b2d2a25049248f51021a3ffa010c0070002008402790271c824474978904301163eb2027c1010002001c27094cf03ce1f44a43884907f2491c9ff80b5017a2b04aff901c8043000400380211b46390402393131f5a252482183c30002001c6d38101010a04647b64021878e013c88b80fd12921bdc2708001000e0f1c0279703222e18ac07e80210caa01dc080888d1c6e3e943ce82c5007e198427b81a506fe1a7c8e840778202223401d800700020f0ca6781e70f3a1f643e887d5290e13dc43d906b22820fe49ff8077008e2b0451f8b5300c210f421d820f0f123dc203bc007000237ec6f48e5f110e382a010c4e10002001c1e3804f222e03f404e89490041013e000800709c20e6404e80212aaa47da010c1e700fe028a009c013000e00040108eb11d363b0c00a8dbf008e00dc9eb88470f9e53d49e592e11d7e39f40d2941b0bd9004e003800100423ac474d8ec3191e324c64880150dee004c753805101623ae41e484db2a6239ac6df844b007a00dc9eb94f527961c5c746883d28b23afc73e84d108ae3b1c72f85130e45004e000800700423ac474d8ec3002a1bdc6df8013008e00dc9eb94f5279620f44238ebf1cfa1f3c1cc92e10136069475c95311cd600f41ae401389b613940094021800e00047618e9b002a00847538dbf0002001c01b93cb1cfa040401f804f1d7256ec3a9404f8002001c02890670c32212c4298e6b107e1f3caa140218002001c2708c8f192601dc6df804729ea4f2c75f8e7d0732195408c8101128e00040038e6b1d8e3ae488384cf021a2adc095914b2106025200ac04f002a008404f80d30c56001c000807d1fee079c70c91e50d9a1f443eb900520d6429c32a900d0dfa134496a9189122a3d4492480f51f7501f600380011fba3d4470c803327b21f448358b5300fa3ffa04fc021009e027c0548007000201d2054c001000e3f747b6803b1c8229ec08083f922920d8c8218b911079027e010804f013e02a4056c03b000e000405f40a9809e0054010809f0076))))) (q (q (q (ReplayFast.packedGroup 6 0x372a14fc0011e190a760008cb48523000465b428d8002371a142c00118290a060008c1684f7000476f427180023b72135c0011b89099e0008ca084cb000472c426380023952130c0011b5509660008e5a84af0004633425380023b5a128c0011e35093e0008f2084830004726423f8002395a11dc0011ca508c60008f268457000479a421b80023c7a108c0011de1083e0008ef683ff000477741fb80023c2a0f6c0011e1107960008dc883a7000478741c980023c8a0e2c0011b9d06de0008f02836b000478c41a780023c920d0c0011e51067e0008efe83330004788419780023c5a0cac0011e6106360008f2c831700046e8418980023cba0c3c0011e0906160008e4882f70004775417980023ba20bac0011dd905be0008ee082d70004771416580023cca0b1c0011bad056e0008f0082b300047724157800233220a5c001182505260008cbc828f000466e413d8002335a09dc001198504c60008cde824b000465d411f800232a208ec0011961045e0008cc482230004632410d8002331a085c00119b504260008cd481f700046084051a0d216fc02840f583ce54342f040ef8276028206fc4292c6a108c968825b0cca1b3c3b540d38e4a034a06cc5f3194a17da069c3af075a059c0ed865a81a31064b239122819f000477191291ca10336000833f0432087c0d881f921d23b8a05fc0011b9902ee05d8298817b16fc0f890e7184e053428640bb85c612fc22c86eb053102e63a084cd16320f8c58840b590d22274ae4953526d102c64fc910713e902b6328839b0b4d02a632980878b7e07cca71402f8ca616fc8748c2703e21c3418d871b0e4e1c4c8f9803f010e00ba051c4fb2b89027e8e681d30cf5027623682ca805f43a40a6831b005e067c104409b80824754a2e826127510266270848881230aac06f8090812b0004795408f8c6a0f84585408b909e21e46c24085888e33a4651407f80ce0d3ca6c93d680eb091c02096d71cbe506c0f785250a5a14642d2876d0cf649acb264069835e00d48a087fd279901661ff868680a307cc49d404f85561182023c5b928fe16f200ed32108ba117c04083cf0c8e16e4a3f803f1dea526c99b87f90be5006632583990b4e0baa00ac1e30c7e2952009c15b24f1001e1a79274800300040038013003a0054aee8051008e00cc00c909b00c21f2490880592cf22bc49c48f3f01ca03b40274059802a01440238001000e004c00e95dd00b200cc00c909b00c21f1c42480690792136c8d78d871b12405469694590a764f1422c816a80d3005402880470002001c009801d2bba00cc00c909b00c21f1c42481c300d20efc1be9533082a40bc270840d120e34a45224069802a01440238001000e004c00e95dd00b200cc00c909b00c21f1c8359015203a42149768f5a80b3004c00e95dd0082001c0008379072a0f1ca2e802d0ef20dcc20485150aa610942d380fd0bc6020a028c013003a21f400a80070002016400c8c5918ba38946fd83bf00a200e40ef806f0fa216fc8358849277e0df46969067020e105429d8e37117a0f2426d808328b2301c13d4059803a010400a8013000e00041ca83c7258e517498f83730042316471783f9081237ec7228799007213442c38de90896516c23a40218ca657c200ac01d0026001c0008021008e21f46498c8f00563a9c1df80191cfa4a043e385bf1092508c00a853b0112069a015d5dd00820e541e3945d06e610249d383ab0aed008600380011b7d00760038001003a011c015802100324c4c7c44021804200ac00e80470026001c00088d701ca03a4076807b26263cfc027c19b1ef500ae00380011d36008400e8047000e000400c86db1cf9008600e80070002008400c802b1fee3e240d7804f1fda48943e388492b7654cc7ff404f803a008400c802b000e00047fb84e11f12004c1e38c03068e40147a894510f8e41ac2698b531ffd00ae0238007000200ac9898f9c8057011c003800109c200ac9898f95223a3e94a99861910965aac79f402b89c2011c009800700020f1c6019313213613ac8bd9389068e488c3e38f3f07f241ac07391f72cda4bb41414021800e000474d8019003a011c0098007000200dc7588e7d035e4b843e384d320d63ae4b518356803b001c00080191c3237ec6df801d0c3638ba00ec007000236fc70c80191bf6004c2708af1268e1f4471e884918063894833911d1c6d0066009800700f5004e003800100423b0c720804700660064249801d204e0efc00990370b2603a422596790fa21f543eb88492282429c07d4013803246bc009401d8032001c00080211b46369c009801d06ea412200ec00700020084761801d206e00642498e41037203649c4401d800e0084000801900260e546d18da7003a001c01080010032004c26d93870792369c01586568033001c00080211d86390401980471b46369c6d28013003201a4821804f204e54cc85886191096214c06080c501863db4020908510d61f3c3f3960322be40dc970951d265a1a941fc84cb089202640c681070222246c23986d9103a139c2db404f8002001c01090431d86390401980471b46004c1e3804f2a7a2ca47d6904d00b240dc0ab87831eda08b40b84059a722004a027c0070aee004a010c013004201641cd804f09b64e1c31580fd00ea079c8f287d120d60104a1384f727ce) (q (ReplayFast.packedGroup 6 0x58841ca8261056606e403184f70a6205cc19c812f100e450408241738566015417e823b25a256fa097c64d07961d2c461947903f2053c11087a506761c22082c04d0c9a0f2c42688972a6608ec3a5861f0a7647841c0406384c206e41ca8091047e18ec08288a12282225c0318575087a10fc106836917c1041602a82fd012208fc01a811104ae55b402d82bc8053024411f863b00aa0bf401a811104ae090427d8389108a131cab682bd029a5c240f78207040a00fcb3f9719048e03fc8ef802881af098c02a82fd012208fc12c8105048213ec1c483ff108a210c26390a701ae1762082c26304b21af402a82fd09a2024411f86fd006a0dbc082852d05ee131436f41058a62482c09783dd020a2fb2097cbe717f20b3457141058d3a1312048c09104ca0f2c01a811104ae0414323814d03e2309c16a870d025e338c5a041058122099432383cb006a044412b810503e2309c16a969f059a42540978ce305ea1cb40bb8517293617241f680a4820b16e4323941302e617ca075c09104ca01543098034812317f403d803480ab118c0488105028a01541e580eb024200d4088825707be0dda0a2c3cb222d04861ce9116820b03ac159805504c6098401a864d03720484a848105028a0dbc11d839d25cd048632682590c8e08fc07582b300aa098c130803502220f841f18a290242090411d804308d60dc20aec3e107c62e920a2c4230852199412d86d0821f3bd497c4105a9f6547c9c540eb81c6098402a8263258e09043b382590c7e06e407586bd0c8e08fc27d94c1215903ae02a8263037208ec12c863f099e1af4270827c80ab03ac01a8463020a09941e58055034a044412b8c0105aa487429185a281d700fc01a40b58a461cbc7a2405584c200d4a9e8241006e01541cc82b3009a01843e487c7107e2124a99823b006e589a02ac46309c20152029c635161500d601a823b00a60acc0c28261009a11ba01ac0b5048200d41e4811104ae0b1c1614035806a014c159818504c606c407582650a7a18d4130940526c208fc42880a90f7e52bc12c40eb830a098c0d880350792070c26d80eb047e043c19b82fc821f098c31d818509fa06c41e4805308c61714163810f04b2134437e8b0b160e443c587410f8c9a08f440840eb8c8a057201ac3c9006a0bf4082844f05aa099201ac3c9016a09040c2811104ae00d41fc8261008247541b8839b04c606cc0e1810f030a0af40ee8463047e07dc8709076806b0af405a824100a60acc0c284db04c2013494087c9227a00d411f871d2d42098c6928264806b061402982b3009a4a043e6880b0f9221ac0d7803503ba02d412080ad04c6548c10c826504b20b941be874b05d6165c22580eb259d04a624b82ea82370dfc11d40b5830a098402982b3016a422411f40b580a60acc130804d030a4a0436d87c705fa2124a9984d30475014e05a82fd00a609040c28261006a0f1c08d8399028a194460180210b4e13240a08259047611249eb83ff0db61c5c42180450dee219c1c694ed082a22ec22086b90251051611f8053048209849e581848237014c1208185023609940a29489047d051608d826504c20614029824104c635ec42287bf09fe06cc0a2934104b1051608d826504c20614029824104c635ec42387cf108a1efc27f81b3078e008427281c30c6a023c9ef9214823709840c280530482098c27f81b30236070c0ae80a90dca0af208dc0530a6608fc1308185048202d417e82631af6211426381c305a620443268258816b014c1208261078e061427080b504c606cc27f811b03860a1c11f8533214a078431d8b07102234e442295b90c9a05143df82d517361bdc12c8575089e114c3ab8aa0850f061405a811b0386098413181b30f460576323826304b25b8c0ae411b88c6024205ac4e108c60e6402ad1d30121014e0c2826100aa044405a82650d6e098c0d983952b3a070c02940b580aa118c0824091820a099202ac18505fa015413081af078e4f0c594823f04b2078431e80b5281e192c1fc82652bb6228c45390a7101a06f49b48223043a112c11d833f03f20bac15e811b012102d61e38b2904b20e542d3823b0b3204fc29d82650b5a0f0405a874127e101561ca8261078e061413181b300aa070c010805280ab08fc131818509fa09840d983950386078431d888b00a619341328ac300d22282029c263072a0b04b598258801710641dd83ff0996112441e88431092218c43390a722460dec27184a30882110c239800b001a014c02a83250dae19fc143953910b2208c276865c86ff5684130437da8be09621bac6a12d950006000843886db000447d436b8002244a1b2c00110610d8e000883486bb0004342435980021a2a1abc001073d0d2e000960a868b000456f4343800245da19ec00119a10cc60008ccc8653000466743238002334a18fc001195d0c6e0008ca6862f000465f431380023b6a188c0011ba50c3e0008dd48617000478e430580023b42181c0011981045600081148603000478942ff80023c1a17ec0011ca10bee0008cac85f3000465542f380023c52178c0011df50bb60008ecc85d7000472342e980023b62171c0011b850b660008ece85af000464d42cf80023b22164c0011da90b160008ed2857f000466542bd8002392a15bc0011de50ace0008e4e8563000465942a18002) (ReplayFast.packedGroup 6 0x4bcacc82511a4a300c09ac4af02b60a7c978816a825f006c0a4812503b6077c84a949b02d504a600d8097049e04bc31e84db03f2079c09483a3017e479401990b30fa21f5412888492282210469290d502b6578414f4129812e04bc07b84db017e079c127863d076a02240fc91e5006604a485987d90faa3e9c25b916b04a2202c8a08d250daa087c0ad829f0efa521c4408ab4825f025c127808909b607e410d8fa1017e16b4317801b025300cc12791e503ce1f648b5880b0dee0db410f821d06761df40d7876503de05aa07bc097049e022426d83c903f20b5414c821b1f4216ac2df81cd017e0c2c317801b006647940f387d922d6202c37b821f06761df43b240978112136c1e4844f09a60b5414c80bb039a07447d0809707d615b407b4097812e048c82940f7a7de23fa01bc037257903ae24c9224817b4374490873a8137058c0e28741061d022e265943e80cb01943ea408580820e541b94083831217f404182731b3213dc05e81748107065c0c4883d10924d4c26981a0806300c40e283c906b6021405f8031038a136c045809b0152026c056816309a2062c0b186bd04c20a040a582270b7e07cc041826b0bf2077ca7d8b2e81370b8c13080ad03160a040a5828d03c6089c135963f03621f64405809b0432058a04dc5bf0106194c67e8225072a1c7c0ea408b810a02fc171844b04c2161c01881c5015a136c32385b903220e54045874b0c8a165c11e828d0dee078c03887d7214e4a1c23c408b8c8e062c0b196e309a21d3a042c03109a60712018c493010a00c41d683cb078e0c3c150808b017e138407b8fdd27fe4d5488392d108322f540b1408b80620f1c150841900c60f2c18783ad07720214aee92790316041c045935280630a040a580850926592c1da844708aa4ea405f80eb0c8e57742f9818b0dee00c42658191072a026c15092d107f210642398bcf179a21b42b4876081d70214b25830f04c2115405f83b50502052c24995dd10fa15dc04d818b05420fe49ab80ed0de20a32042d5dd031603ac05f84e105c60214146844d0502052c0948653025e18d43b3830e825f1c9415c81350ec605a49f683ad06e904a60c58163067e133c35e863f02360c3c1e087410f0e23b4424886326a6128c15084150059046e32396e317cd03ae1308085051a0b8c1e981e3089a03ac18786470b725774265818b0222058c3808483067e1af431f893710e104462659621072a457403882a107f21f441dd841923aa218c251873f232903ae1308085051a089c135878302c6194c27295dd0316070c31a81b10dd1021608880eb010a02fa075c4e12259021604282e301d60c3c2498587023609aca9e92dd0f1a062c1fc93570541046e26580eb092600e40ef86270d021f5c1fc90a703e602a42c180ff1a5232e40b0816314e61d7c5384111810a0c3c088865302c61d041d684930a8219440c580eb0d7a133c08d80bf09c259b4a8f894a8237062c0b186bd0b0e03fc6948aaa822303ac14083b5010a124c08884630b0e5804aee83ad061e0ed4249818b0c6a046c1ca84f505421544454411b87ca008409b814102c61504b47867c810b046c0428260823716e41e59330810b0f2c32385b928fe0214088c14b017e1cc4af540858b0e021451a8162810b157c13580390c8e13340f98084820b28cc0ed81ab061a1f541da8841096217ca06bc75d0dfa18e435e86cb05ed002e0059272806b06e497a852f00690346b4d86712129028e08682f92a920ca2048c1e723ca54ec85991fb0fb2065c0fc833f098e0844169970902dd018e26583c9003613440d083c700c6069c329809103b6078c0b387270505024600d81d3038a4bd48c181c90faa21049eb95dd036d018e1e483cb0462006c1e381d3038a079c31885ad00ce00cc14b91e480af0f745e8405585e60664413816e807b0eec0684035809a167200dc03d0566006c0268260803700f4159803500ae0904a9e8263012208fc00d82650a7a18c41de83510b5a015417e9259111e212c0fc913d06325a8417593e50579015e130805505fa00f4159837f0476006c1328091047e1424a9882ea807b006c01a803d048254f41ca920b0a3200a40219359022224cc3c6403d812208fc00d82650b5a015417e8035007a098c27d8389108a131c2ec80a32b1a096437b870703b60af412394a0807b0e641e38261007a08ec02b820304b1015e02a82fd27ae210c85383ff012208fc0de844708964344175403d80aa0bf42248037069e024411f801b04ca16b401a83ff27ae132c41e886f05ba1c1c1759491057900a6a9e802c8037024411f805505fa00d408882570052192c01e82590dfa018c159839929da006c02b863d02721ce45d94063806a00a4a9e824100aa0bf403184db0235018e048823f00aa0bf401e82590dfa00d4014953d04820f2c13083ff27ae0dfc2688037107a08ec43788490742112c0949432807b00d4014953d0482192c048823f00aa0bf4130803d00c60acc1bf823b19c2498c17583492afa0af2031c4e521a900f6272802901ae018c1a482bd0dee00a413080352a7a090402a82fd06fe00f411d8ce105d5018e27280290b8a018c06bd0d50565018e01484e50eba00d4a9e82410c96015417e837d06fe184411d402984c60f2c048823f006a044412b863b01ae193427280290086))) (q (ReplayFast.packedGroup 6 0x14459092f503c6077c178929b02f501460228005015a00c4026931309d654c41134045800a00c402a80ad00d20f2402d82910562592c16381830b7e0a6c9bf844708b605bc16c8af1262603a4020887d23aa49ac3e8804503aa054c028405b8792136c002839507ca03f402a97030055015600284db03220e5432385b905ca00c401980ad00d201543a58645047a165c26b835d23aa1bdc29d806d07f21f443eb8849214e11e41d0844b28460b6202ac069000a02b401882e509b6191c0c8839500aa06e402d92f5032e134435e863f04f9016e00285b90c8e0f24a3f81db2cb6179202ac03303320624164804d09a2112c989877309d6157c107400580b6136c02a8d2500d20b4400280e90b0e0b2401991e50fb21f543ff87bf22820212002c05b03ce015416884db1a4a01a41e4846300e21f643e8880b20d202240028039006609ac0a5828103160b8c049863b28aa058c083864d0e96517c4608395076a116449187cb0d121832044c05b03ce01a403887d91016015416884db1a4a02240c580930c76058c326874b014652a411181f9067611eca1281230425028e26d8055011201a4168805b0126058ca2f83950c9a0b8c2258d25031618ec0f380710fae429c3ea88650fb2202c0d8826b0086028c0fc821f0676498c37b847925ca196408980f481471d2c32688c3118a18842e080b70511022602d81e700d201c43eb90a70faa45043ec87bf0ffe015416884db1a4a021416492d503121934a2f839503320134912821500be069484d820f0cb2091c07f83490dee5594109408580b6079c02a82d100d206e431d953b216607e404282d901221934357847a810b015402d83c9072a5a7403ec3950c7606e48bd800f008a20ac1c7853b0ae215cc27b86bd241605d202dc4db00aa3494034831100fa0254019806d0faa45049048301072a5a740b282c12979015602a805b00fb01a4074953104a5016e02d803300da1f548a0805506460ca403e804100aa016c0ca832306520f2404a81b916420c048bd839526b224740228373058e0e44933928a80ab016c26d806900aa47943ea87d72282429ca9882e9010a0bc496a822b04ee06340dc92150d4e03040839456810b01a48f287d7214e1f548a0844b01d21c1c23c83f900660854026945d05e5015602d953100aa079c8f287d9098e41e427b808480ab16b4019806903ce4794318911522d61f6437b86fd098e0224108819704ee5c6402a408980d216b4019863103ce45ac37e91e50fa2019ca918fc708960b2413b831280b70c44187953103ce01a42c3805b072a01c404987d902c6131c13b90790e860d9202dc2e30896161c140814b00ce0a841a883bd1f8e54643e8828d0c4e016c1354069803602248d780cd014602ac04480690526113c26e83111202079404b830f061a16b43189652814702ac04480690526240405180cb012a09dc47e82fe819702248d780ca819b038c04440cba3ca1f6426380a30156022403482931202113c26e83c922fe04048fb95c707f2103c37b9487272a0be40c381ed0caa049c3a585810451028e05580890ab6032c0518948819746bc04440ab81121214034408980d2006c05580cb0112078c04382b681130f2400d80cb0112056c0668251268e05ac05f80ab029204949a784f70725033603484dd019604d405f40cb815601a400d812509ba0c2c04481e70196056c10d80bf23ca4f2c9a7948711a61f540b584f707f209448a090d518020a7c9778ab5034a03041218b6e819701a400d80bf0b5a02ac26e808903ce18c48f2815b0fa21f5486488492282094405f8033270e0e64a439593053d02ae034801b0caa194c32682510616086c0f380bf2b56056c044c0bf006601a413b8251011202ac1858cfd015216fc1ca82b703460a7c3208304815709dc1288149024a02aca9d969d053e086c0bf862d02d502ee218962e81570e6c1ca82512a760a7a04fc0ab0229025e01d803303c901a61e484db00d2113c16a80891292095412f866701fa042c36787550df204ac8294069817e093c04f830b0176094431c80890292049404b8069043616b400d81e72a76234c067829f02fe056a034c2510c72006c0f391e523f61f5419f82b72e1205ac1b180688177032c05d80be81970c141a1845b24f102ee04f830b09b60f2404b80cb019a086c00d91e50fa2212407b84570176105420f82df053d03de10d801b03ce47943ec84c720f213dc2d68033049e18f48b5836d00d602240a48125079203dc1da91cd0252056c9d8816b03de46941228249054e4eb419581bb030104a60a48125058503de10d801b03ce47943ec84c720f213dc40585ad0066093c31e916b06da1bdc3e88149024a0a642238fc729460a7c0b583992b9e140c53683e50cf6056c19d877d281e41c434b81d9275a1cd2066c30b09b60f24692864b21aa056c463829f2e1242240b5409f8112136c04b85bf0536068c18280bf026a0944874816b0362093c31f855b0036077c01c85bf029204940e180cd056e07cc6b4809f15962b1c39686470bf22b3c3aa86951f31033631f801b2cee42bc066409783f20f2426d8089012e04940a4824f01ee0ed422b8129061604bc10d80bf0c6e04d41f78251027205ac16581f1029a10aa09cd171003504d600d81490792300ca968134825f006c26d8149017e) (q (ReplayFast.packedGroup 6 0x6c018831103ce00140e281630c7a015c146807703ca022405f86fd099a3d1c171949104d6140cad640898062006c03b809703ca015c146831102c618f40f3800502960a0402580890796171416a845109c2040cac186f70e5e529446a89d50142032406391a71562062c2a1892c811301dc0f2834f00ae0a34018831102c618f400d81e700ce00140e2804b061e16b41e084e1011501de0b18077061e022404984e1017d024e00281c5078200c4188801b03ce019c02584490dfa4eac1a8945d0541022600281c500ee0c3c1e0809b02c6006c018831103ce019c0448093017e112437e80b12755024e0448005038a01dc18783c100620c442d6809b00ae0a340b1863d0036079c033804b069a27e4045c1032805022600281c5099e058a03bc163000a0714267808902c601dc0c58fc3000a0714025945d054213d46949640811301dc2e2804b000a010404483dd06e102261e5945d02a2475202bc04b00ae062c044807103c90226018831102c602242d6830f00ae062c32583cb0c7a006c0f38005038a336405f82d5110613d415084cf083213845e7405780620c440b180890b5a0c3c37f863d0036079c00281c500ae079404b8cd909f602fc2f082a3114e0f4c3ed88f280af058c0448031062216b41878fc30ab60f2c2d58163000a0714025945d008247541508d2909ea0dc40a88419099e1af402b408980620c4437f833f0c7a006c0f38005038a1774451889b0112062c2679654811300140e2801b00620c4437f81e70c7a177445190a7090602fc45387db00ce012c044939103ca025c1a788f301ca1384a014089800a07141e083bb061e0a8432583990289021607f807480ef012c038c39b2a3501a6224808a80071c1c2d6866b0bba000c44e404b80360fe402581e5054a00c4188404b881a012a001c0030012556a025c01b00d2079402580bf000a00c4033807100ee161c0768281029607141468449055e0b0c0c5857705424d4c42580f1062101de038804b017e01a40f283f9000a00c403b8e35251221a443988490fb6189c6fc953d0f1a38ec9a98e2280ef079c05f83f900ee01cc3eb90a7251200140e2407780e202fc0338005001207142d683f907824e92038c04b061d01a6025830f00620c4400d80710c620fe405980bf000a00ec0f380690cd634346fa9497050501c600281c5078202fc224863107f202cc1a782810296006c13580670076079c33585871a4e0a3404084f709f61a2415480af031501a622483c10b5a019c1a7803b000e556c1d487db107a01cc2eb8366809701a420683f9003601a400281c500620c4402580bf00ee19341f0807102c501de0348005038a006c05f8411099600c418883f900ee062c31d83cb01ae058c2729621072a4b44b1b82a080ef0f2c00281c500620c443258b29073654f40a2816304d602fc03b940880d3006c02583f900d101c6a9f93f2809700c40f38310808b05742e84031809600c41358281008a00bc0b14045861e01141468005038a00c413582610eba1d040f890e9184e0584197820903c60cfc8618b24808b00c4135804b08d900c60228155000a00c402581c304c2062c0ef81b1015207cc0b0809b15a100c614680050062071202cc3c7056900c6038818b003607a401881e509fe016405f84e50e4a5bcc53d4071831601c41e583c7061e0a8401880e103c901c602581630316006c0aa81c3036200140e2809b0f0602fc08083470a820f4c535406ba6c601ca034d48703c9012e00280450036191c03496e3038a062c0b184cf009501a601881e50796008402d839d0296062c05f934711ae01ac13580e50039016e323805189be1c94082404b8c7e174a022c01b008a300c2648651073201441e380050062139488b81e5029607140b180bf007611243b98cef051a023417140458036012c022405184de0974134826d0cda1ac4afa85a90a3e06fa025c005006213840e280fb050a0a840f2800b017d011600d8651000a00c40e280fb050a0a840f2800b083202fc08287310e4a0a340b181e3099e521c1fc810127fe46f41e984f515290016022800503ca0014022831f023e0bec03480510036136c249953105da012c0c38c03033e013498984af04f5012e01996790faa45043e8906901d206e490a917b0d4e0314061800d00964b0c18e87f5013d011600d8069242e01a4028801b00b60b9426d8045268e191c19985b907920b5c16783ff290e076c2fa849d05a90116028805b05ca006c034806b008a0394074835d06d60bbc98c82ce80b7006c02d86e100d101ae2c388d680b7016c03480512a62006c26d83c90b7e027414d806b06ba235a035c5bf0036596407f81f300be300c1b0829125e2099a02fd31909d5016e00d934700a2006c034953111ae015600d80e906ba11b4167404587fe0112028d53100a2094c00282ed00d2553400d4051800a136c034849300d6112c00d80e900a201548f280330fa21f543eb906922822104853835727ae4b540fd805b030e19540388399033e01347e3821500be07b40ff86590e960d2446e40718caa169a02dd1e50faa21049eb82fb2282079c31d81b9242a42cc8fd86a722f603140618315022a012c3fa4055800a079400d805103ce01a40748faa80a3001417f8069003603a41ff82ff008b233400d4005803600140188055008a) (ReplayFast.packedGroup 6 0x1efc43187cf0bf2485427b88990aea1814452402d8006002400d801f005200ac010804f092600b4329802f03e6058494d81c300de2c840cb402d8006002400d801f005200ac010804f0926014c1e383952e0600b402c948b1bee1f0409b84e5025a070c45d82c1175615bc293851501d20374037831280a7013c05481f30b7e5a3c2498161164225140cb404f809e066422480a91a5e0622027c0530926118c1e38395005a14e42df81f31ae60ab40eb83f1009d014e0c38053033235cc02b818701fe017a02bc1f30b7e043415f849308c6439c613949d2dae0cbc23083f51919014e978846d09d5008601580290006006c0108053030e00cc10780ed00d1014e00d802b0042083c014801f00a6522c275878300ae0622029c01b00560084107801f0052000c0cc818309d64aa4a3e402f805600a424985768043008403180030012007c03b802f0ca600ac27281c30372014a010c01f00ee000c004802f005600a42728021038606e4265808e80af0f1c1ca8020805f01dc00f80030036002402b831b005d015e0f885bf00ad01de01580290926007c00d8009000601dc27885bf010a05d40f88057a1ce07e402b4085a8fa1f443ea884910824d846bd81970aee07ea03bc02900360024001863300ee021413881b3011207fc6bd84ff298d0226001801b00520024042802b08921d042498d2f0d7a08441e38395058215045dc4085899a1124019877280ef00a400f80090006124c2df81f1029a05849b6806f8c6606e405c405783c64b5a025c1df04f5010e37b81db033a11ca015c01f2bba000c004801b003e00a432883c1089200cc265802b27ae01fc38b88470b561bdc3ed9306805700a426580030012006c00f802b0ca211242498033033e0f1c1cc802103f613043a087730c6e150413d81ff03be06b2015c651009a130498995a104f500a600f8003005200ac02680050ca257740db86db006313040ac402b800a00a400d813b062e074c3288c0309924f0c0db95a319de078c162808d050500a60018009003600a4015800516420722015c00503a500a603d801b000a072418b813b00464d1c01581b6804700140ac401f8036000c00f817915e21f54420802327ae0bfa011c0030036007c0bc8031004600142bb40238006002400d801f02f200c41ca83c700522bc43e88863035e0c8c19480051652069c2a0816508920f0426687410c6e128c05c84152a820e342a5802280632bc43ea9141035e00c2014c01f02f2006c0018af10faa45040d78029006348941804029803605c400f81f702f2000c0d781df078e00a417f8395158a001459481a70f060592014c01b0006007c3698178803f006c014953d05fe007ca9e82ff2922485c1294029829a00a400d8003001200c404282ff2cfe524427b966704a500c601980952a460c04033890100de4b5c3ed81f9000a439c0d385ab0782001c3c682fe80530c8c194801b0012000c0ed81ef029a00c417f80432a7a025496b92f503f20c041e3839526b200a41b986a107d6146433d86f3236d00c600d801fac3605c2004c01b000600141188009032a007c2728030803f00240ca8005046201dc1788003027a042411584cf003e07b414795dd02f606340ef92f500560bca00fc01f04361384025401f91ae33bc072819b05d10026002823100ee0bc400191e50faa2104004805703da4f5c10d84e1003d015e11591e50fa22124a9982f3078e1f5c85387d522821f643df87ff0066042403e818d00ae138410d92d5045a0ba2004c4e5001101de03b84c9003d01de0018033003e001411884e509c208ac10d84490ee5007e00282310006007c0f6804b05e2078c0d594872b461f641fc821b105e29ec08086f700124ffc11582e9099e0cfc0738a8505c208dc077401f800a08c400180090456015c26782f100ee065400f95dd0c560634694813280ef0cfc0f1863d23f624240c693910435015e1158005046203fc02581ed0082015c0ca91e503ce1f643e887d7098e2124853953305e64b1c9ac821b00d70fe41db40578456007caee818d0b6601561f08320809703fc98c817b009611b40ca404b81fe4c640bd8005046204f408491e503ce55243e894872b46063442483f9043654ccac193fd07ae08e41794009800a08c40018009032a00c63298033003e07b4028821b2b4601a40f181df01ca0bc40cd8054803f0164179953310a61f3caee9209031900260028231000647943e887d510922104a9982f3078e00240f691dd0aed00261e390ad27ae063410d839923dd000e02b800309be006c018831103ce019c00281c500962abc9ff828d07a6040453d923b0dee1e8418785ad0c620f048b180092805000e00281c500360a1407d80310622012c05f80030c6218ec187818b00e2079400580190541000e05f8005038a006c018831103ce000c2c3801f03ca025c035401f8036161c00281c50892015c018831103ce019c025945d23aa01c415084f706a20eec693830f0b8a19340884003817e015c00d80310622079c00281c5009601dc146870700060c3c326801f03ca51747e182a109ea117c20c80bd17b9007e00d80ed000a071401883110076007a03bc2ab00ae012c0029491010203e413580db00ee0794a2e804123aa01c49cb8371014a062c0e196c5036213945224077803600c4aa6831080af)))) (q (q (ReplayFast.packedGroup 6 0xc44596210c7e093a000c00d008a16e41e58003000a0fcc000839503a6132c006801b002613dc29586ab02dd004e006801b0c8e16e48ea90950be60fe402140018796003432385b928fe21f4020855b00364c7c1b981912c4214540e184c9026e04b4694856f01d20004040801280030c4c0008028808b0024017c02f008a01262fe800d0036001c0ad934700f605aa022c0050bfa156c2bb802f0bfa00342e5803f803e0a7a017c10109c200142ad800d0032010443e92e9120e4b1c20684070d96070c56b80028033000c08084e1000a17f42ad800d003600bc00c816926aa194c392840f08a61154028832d0da218d40438295057207fa00cc5fd0ab6003400d85b3003207ec98c807b02e900be2fe800d003606dc98c807b00450066319855b00aa05f2006c00d00324b1c017830127220254001801b000a01e40d3402f801a00648eb84f7258e4e44001801b03ce47943ec84c7005e066431d85e10dee1384482402f8036003400c800323ca1f4442493912a6654ec00281c88033000c017830b003600340208019043600fc14f839506e613dc0f38802807f00bc185801b000a1f740da4019805e00140da801b061600643ee829e803300bc00281b50616003409f8052801b006c006803f030e0c7c17f82f9008a017400191830fb21f44263884909c204040139533033e00640f6939520f21bdc27b8a7b2b8e573c207921c807f0034022801b00ba000c9a79487230613dc1fc87d11092012403093cb0796000c022800d000a1384080848b14f64ff4183845100c654cc034810d057e13ac0cc803f11e201b48e8824d2e024872036d6e921960f9a034c45109c20014325801923a605bc01f8c0106961c8405a858905b5018e0028045001a072409d831702b2006401f8c0103a619ec97781a50169018600180950c9605141cc83012a6600140d340498036000c02e91830fb2131c3e8948707fa100c1fc934f069e001400484e102024c640248a7b0dee4e54198833d034e563c129405d83b6079c480805d03a20c8c33080948093138404093ff07f2521c5238900808b0034017815b04a2000c00281b5003600bc185834f024a052403391e50fa21ef4424816b2a6600fc14f8019043616b41e082dd103e0c14223808124de0cd2006c02f001a0124022830a80930034001855b000a13840808045034e01240b285b30d7a18fc26785ea8093040400d931902f200fc191832909c2001402481ab290e4d3c3ea83f909ee450453d848b155e4ffc9fe92150e4248740b88253087610c40a794f301ce0b9c54a404983b6073c480400d8ab600bc0ad82ff063e0bec08f8027000a1384080801b0006018431d81e70372479485991fb0fa21f5418a833b20d2450490a917b01820314007800d0092050c3dd8833020e09ec08c82ed22964e1407381ff06822c24510824a80c3000c00d953b033d00be00d806100c601a4003800300da009c13d91e5035e1f444249533033e00641a2802e80db5534031406980d2018403181e70006025c03583ff004e0c240ff406b80d603b4a4381fe80d701cc3ea87d71082429c9eb9289004d01a6002803f00c2018c0f380ff1cbe091ca48941b03de1fcc87180692b460bb2034c0e914de29c42178433012e1a02031c06105fe0ffc00281a70996001ca4393e9120201741d2825280c3000c0308033000e01a48c1806d120203940314069800a069c02087d90fa21efc424953306020e54a2e818f06e6588404a84f702ca06e435e86c680c701d402e40618006001c00283cb03ce47943ec87d10faa1f5c26388492282429c030806900c6588459483950331018e0208063072a51740c7837307f2062489a81c880d34894a9981af004654f40e440638332065c035807080c347943eb90a70faa45043ec87bf0ffe079c1e580330c7647ec97a81b9242a42cc13f8061062a018c03e809080c700143ae9621072a074c08e829d0892132c02481c11a7501760ef817880af19342dc872726a23f8a029c251072a588412782c102d9013e18b813b0cf50116aa4801a805f07ac0198a25281100b626f865301a60f92015c6bd005318fc022400b839209440ab8117030e002c0cc4027800a06da010c01b010608aa00bc1c92c1a0622003c0070012007c2d6801b000600cc8f281e70c6244548b587d90dfa131c40587ff0bb600847eb8a6d0c5a06bc10e82010052009c0af800f23ca1f64405863114da06bc3ea91410066017413f81e7043a08042d687ff2126005c8b586fd222a0d0441b80c3103500a6181814705f609dc0ab402784ea0d0441b88132a25008600480070036000c00f81e70b5a18c488a91e50fb2131c2ed84f70022397c011401783fa06a410e4011800a0a0a003c01f001218c400d81e70b5a000c8f287d9098e176c27b80670fa24acc1a98355002e0f04457860b0fb6001c3ff880b006645ac37d8703222a004408f81ff0f8a203c72f827b14da06bc013815e8023007c00486310036079c2d6800323ca1f6426385db09ee019c3e892b300221f548a084491f8e4454249950704661e3415882910422064c42d401f8006006c004801f005200ac010802d009e02a424981b90c6a00bc0fd81f302c2132c05c86bd217a0112017c3c1089201fc2d5863503720f04224803309964f5c38b95a3108a20f442386f703b6) (q (ReplayFast.packedGroup 5 0x9440078647003d003e0068251030e172c00f800d04a200041bc83cb0b72000c026800507e607242659533007a212c39f886b230a123a000c00d0036000400783cb0c8e004c00a810d003a061c02092c7072a0164a45945d06e6094426484eb07f2011c01c82c92cf242a49fb401d8006009400a8001001a003c2dc801d04a204341e5864728fe006c50f84f70be60b541c9847f00bd009600a8001001a003c2dc8013003a0944b4a82c90c8e006c073820f09c21cc4082401d800200540868013001e003400d83ff00520b2401280e5003a017c0014025802a0004006800f07fe00a416482e50392006c01d80248053249400d40158026003400785b90daa4c82009c00f0002003400d81992bba067c0018013053e568c0ef802902dd004e0068001033257740cf801b0562003c1e586470b7251fc364937105b208440738a1f09ee17cc39582d507b62354193400f801a172c007803f001e000400683c7000a001c0048251036a1944601839909ca093c3a086370f3d003e000800d001e004c00a818709c2300a00ac00d003613840808c03000601ec02f4013801a00040cc8651001e0bcc0cf82b100360014270810103a609e40cb8741099e18dc3c98104801f000400695dd258e0662000c02f0002003c00981ed258e0bca009c00f00020f2c2708015004e1e842ad800d03f61af42678012802b001400692c705620262007c00d008a191c2dc83cb00360d7c000855b00060014270812126e2003400d805b001e006c01584cf002a0a0a015d16d290e06ac21d8064801f003400d805b0796191c2dc947f0056042c8b69347269e003c0ba402b8ab6003435e80138c7e046a007c4f7021d00060178009000200341e585b90c8e004c015819f0006009c1f984cb008609ec0d9800f05da003400d80e9036600ccb3c92e50faa1bdc8a085f30bee428427b81db2615003e13d800d0c8e16e400d80f326421174025931315e2003c3ec87d520c61ffc8a084f70826029a021c003004e132c00685b907960fcc17c864700860bb4079801c8087003400d803301d20aec972402b8056004c1ff800d003600ec2dc83cb000a0fcc02186f70e2e132c9a381588087003432385b901b2006a015c0130002000c014c3ff001a16e41e583f3003600ec32380290dee17dc0ed81f500d500a6002800d003600eca20871701da132c268828313de0682009c00102b600140da801307be003400d934702d600ec09283cb0c8e16e4a3f802900ae5a7a014c00d0c8e16e42ad824f2d1e1af431f88f48027003432385b90ab606442649621049e5a3c0154001801a0114000829f29160e5400686470ab6) (ReplayFast.packedGroup 4 0x4040008379001e000c32991bd2b8e567c968910710964d8400b400f801a003c009801523ae456c974851517020f744824015801a004c32380010036061c0f68b210005004e0078013002a061c00c81ec802b456c1ef8905001a475c28a8009000a000c00a887d00021c6439285e7003a111c228921d009e34bc098401da2b60f5414c4013801e00341e585b928fe004c43e91d70a2a1b0c00ac235045e2af2009c00d00020de400984c9073a0642009c1870796003400785b90d920bb400d80130e4a1cc4b7181fb03fe1af407384e102022a62009c0010796003400785b90d920bb41bc85f3232a1cfc009828b036d004e000844d007a0134001400f800a003c00080150026007c0ad801d001a006c2dc83cb06f206dc1f9802510d2009ca0980d10dee425c0ff40278002005400983cb001a16e4007801f02b600740db83f3004a21a41dd841900360de40ed8027109e21e427184a3020e1cfc9d091850be61bdc0e5847719720394a8b82ec804f00041e5800d0b7200740db83f3004a1f4400d8b3f224500961dd84191092218c1d98608803f003400180050c2600342dc83cb00020de400d801f03b60d64a0990950e4e158200fc00125ea006a009c013001d00762658026802b003c00686470027000400d800316420022007c00d0b96))) (q (ReplayFast.packedGroup 3 0x3ac425885108060ff4908883f115e460c13982170415001e0028001001e0d7c1bc800d0036002cad1935f03b603b400180072b420344141400b8016004c007835f002a012410d40158002003c005800d003600d4001400b8026003c1af800106f2006c002800a8027003c1af800106f20e74009800f00020de4006801b005a005400b8009004214f43198baf038e1544a5a86630d962eaa00bc013028900560098145001e0004006801b00264e6c0e48419005a06242678379031a1d0431b879f01be0f62009c3e3001a194c323800f06be00041bc80050012004c1d684f50a82006400b4013801a191c002801b0012) (q (ReplayFast.packedGroup 2 0x2ea005c007001a006c908883f035609cc0ed84f72595002600680010006013400d80070ca25774989800e800b000c00680070ca25774000801b000a002400581b7083203ac0d7800f898209ea005c001001a006c003865125e200c4006801b00024bc406a83bd009a001c2ad835100ce172c20c9123006e) (ReplayFast.packedGroup 1 0x3000a002400085fd009a003400d80070ab6172c978800b0f92212c55a92252a6606a401182ef0022078ca43934f0806)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok41308 : (runProg 6 (evenMask 217) (s41308,get4 s41308 0) p41308).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H3_R1_H3_R1_H4_R1_H2_R1.H4 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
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
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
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
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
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
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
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
  have Z671 := (m.sepC 13 (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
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
  have Z724 := (m.sepC 14 (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z738 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z744 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z754 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z760 := (m.upC 14 1 [15, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z833 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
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
  have Z910 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z918 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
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
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1000 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1006 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z1007 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1069 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1072 := (m.upC 20 1 [21, 22, 52] (by decide))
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
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1115 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1130 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1156 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1157 := (m.upC 22 0 [23, 30, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1189 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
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
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1331 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1360 := (m.pinC 26 0 (by decide))
  have Z1361 := (m.pinC 26 1 (by decide))
  have Z1368 := (m.upC 26 0 [24, 18] (by decide))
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
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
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
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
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
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1522 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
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
  have Z1615 := (m.upC 31 0 [30, 23, 63] (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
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
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1878 := (m.upC 36 0 [38, 32] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1883 := (m.upC 36 0 [32, 52] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 32] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1899 := (m.upC 36 1 [32, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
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
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2129 := (m.upC 41 0 [43, 45, 57] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2162 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2244 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2245 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2247 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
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
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2350 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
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
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2403 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2436 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2438 := (m.upC 47 0 [46, 45, 63] (by decide))
  have Z2441 := (m.upC 47 0 [46, 43, 63] (by decide))
  have Z2447 := (m.upC 47 0 [45, 43, 63] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2558 := (m.upC 49 0 [53, 57, 33] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2564 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2578 := (m.upC 49 1 [51, 53, 57] (by decide))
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
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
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
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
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
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2714 := (m.upC 52 0 [54, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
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
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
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
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2831 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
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
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2864 := (m.upC 55 0 [54, 51, 63] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2868 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2874 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2877 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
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
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3069 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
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
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3160 := (m.upC 61 0 [60, 63, 53] (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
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
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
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
  have Z3289 := (m.lowC 63 0 [62, 59, 55, 47, 31] (by decide))
  have Z3290 := (m.lowC 63 0 [61, 59, 55, 47, 31] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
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
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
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
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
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
  have Z3603 := (m.bitC 29 4 (by decide))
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
  have Z3699 := (m.bitC 40 1 (by decide))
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
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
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
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3887 := (m.bitC 63 0 (by decide))
  have Z3890 := (m.bitC 63 3 (by decide))
  have Z3891 := (m.bitC 63 4 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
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
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 49] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 47] [32] 0 1 (by decide))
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
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4324 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4336 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [21, 49] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [21, 50] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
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
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [28, 49] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [28, 50] [32] 0 1 (by decide))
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
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [41, 49] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [41, 50] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [42, 49] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [42, 50] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [47, 49] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [47, 50] [32] 0 1 (by decide))
  have Z4659 := (m.poolC true [47, 55] [32] 0 0 (by decide))
  have Z4660 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4667 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4671 := (m.poolC true [47, 62] [32] 0 0 (by decide))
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
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 50, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 50, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 50] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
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
  have Z5754 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 61, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 59, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5874 := (m.poolC false [3] [24, 58] 0 1 (by decide))
  have Z5882 := (m.poolC false [6] [24, 58] 0 1 (by decide))
  have Z5910 := (m.poolC false [29] [24, 58] 0 1 (by decide))
  have Z5946 := (m.poolC false [54] [24, 58] 0 1 (by decide))
  have Z5953 := (m.poolC false [3, 5] [24] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [24] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [58] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [58] 0 1 (by decide))
  have Z5957 := (m.poolC false [3, 6] [24] 0 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [24] 1 0 (by decide))
  have Z5959 := (m.poolC false [3, 6] [58] 0 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [58] 0 1 (by decide))
  have Z5965 := (m.poolC false [3, 12] [24] 0 0 (by decide))
  have Z5966 := (m.poolC false [3, 12] [24] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 12] [58] 0 1 (by decide))
  have Z5973 := (m.poolC false [3, 17] [24] 0 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [24] 1 0 (by decide))
  have Z5975 := (m.poolC false [3, 17] [58] 0 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [58] 0 1 (by decide))
  have Z5985 := (m.poolC false [3, 29] [24] 0 0 (by decide))
  have Z5986 := (m.poolC false [3, 29] [24] 1 0 (by decide))
  have Z5989 := (m.poolC false [3, 33] [24] 0 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [24] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [58] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [58] 0 1 (by decide))
  have Z5993 := (m.poolC false [3, 34] [24] 0 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [24] 1 0 (by decide))
  have Z5995 := (m.poolC false [3, 34] [58] 0 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [58] 0 1 (by decide))
  have Z6005 := (m.poolC false [3, 45] [24] 0 0 (by decide))
  have Z6006 := (m.poolC false [3, 45] [24] 1 0 (by decide))
  have Z6007 := (m.poolC false [3, 45] [58] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 45] [58] 0 1 (by decide))
  have Z6009 := (m.poolC false [3, 46] [24] 0 0 (by decide))
  have Z6010 := (m.poolC false [3, 46] [24] 1 0 (by decide))
  have Z6011 := (m.poolC false [3, 46] [58] 0 0 (by decide))
  have Z6012 := (m.poolC false [3, 46] [58] 0 1 (by decide))
  have Z6013 := (m.poolC false [3, 51] [24] 0 0 (by decide))
  have Z6014 := (m.poolC false [3, 51] [24] 1 0 (by decide))
  have Z6015 := (m.poolC false [3, 51] [58] 0 0 (by decide))
  have Z6016 := (m.poolC false [3, 51] [58] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 53] [24] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 53] [58] 0 1 (by decide))
  have Z6021 := (m.poolC false [3, 54] [24] 0 0 (by decide))
  have Z6022 := (m.poolC false [3, 54] [24] 1 0 (by decide))
  have Z6023 := (m.poolC false [3, 54] [58] 0 0 (by decide))
  have Z6024 := (m.poolC false [3, 54] [58] 0 1 (by decide))
  have Z6025 := (m.poolC false [3, 63] [24] 0 0 (by decide))
  have Z6026 := (m.poolC false [3, 63] [24] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [58] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [24] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [58] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [24] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [24] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [58] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [24] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [58] 0 1 (by decide))
  have Z6077 := (m.poolC false [5, 45] [24] 0 0 (by decide))
  have Z6078 := (m.poolC false [5, 45] [24] 1 0 (by decide))
  have Z6079 := (m.poolC false [5, 45] [58] 0 0 (by decide))
  have Z6080 := (m.poolC false [5, 45] [58] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 46] [24] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 46] [58] 0 1 (by decide))
  have Z6085 := (m.poolC false [5, 51] [24] 0 0 (by decide))
  have Z6086 := (m.poolC false [5, 51] [24] 1 0 (by decide))
  have Z6087 := (m.poolC false [5, 51] [58] 0 0 (by decide))
  have Z6088 := (m.poolC false [5, 51] [58] 0 1 (by decide))
  have Z6089 := (m.poolC false [5, 53] [24] 0 0 (by decide))
  have Z6090 := (m.poolC false [5, 53] [24] 1 0 (by decide))
  have Z6091 := (m.poolC false [5, 53] [58] 0 0 (by decide))
  have Z6093 := (m.poolC false [5, 54] [24] 0 0 (by decide))
  have Z6094 := (m.poolC false [5, 54] [24] 1 0 (by decide))
  have Z6095 := (m.poolC false [5, 54] [58] 0 0 (by decide))
  have Z6096 := (m.poolC false [5, 54] [58] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 63] [24] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [58] 0 1 (by decide))
  have Z6105 := (m.poolC false [6, 12] [24] 0 0 (by decide))
  have Z6106 := (m.poolC false [6, 12] [24] 1 0 (by decide))
  have Z6113 := (m.poolC false [6, 17] [24] 0 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [24] 1 0 (by decide))
  have Z6116 := (m.poolC false [6, 17] [58] 0 1 (by decide))
  have Z6125 := (m.poolC false [6, 29] [24] 0 0 (by decide))
  have Z6126 := (m.poolC false [6, 29] [24] 1 0 (by decide))
  have Z6128 := (m.poolC false [6, 29] [58] 0 1 (by decide))
  have Z6129 := (m.poolC false [6, 33] [24] 0 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [24] 1 0 (by decide))
  have Z6131 := (m.poolC false [6, 33] [58] 0 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [58] 0 1 (by decide))
  have Z6133 := (m.poolC false [6, 34] [24] 0 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [24] 1 0 (by decide))
  have Z6135 := (m.poolC false [6, 34] [58] 0 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [58] 0 1 (by decide))
  have Z6145 := (m.poolC false [6, 45] [24] 0 0 (by decide))
  have Z6146 := (m.poolC false [6, 45] [24] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 45] [58] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 46] [24] 1 0 (by decide))
  have Z6151 := (m.poolC false [6, 46] [58] 0 0 (by decide))
  have Z6152 := (m.poolC false [6, 46] [58] 0 1 (by decide))
  have Z6153 := (m.poolC false [6, 51] [24] 0 0 (by decide))
  have Z6154 := (m.poolC false [6, 51] [24] 1 0 (by decide))
  have Z6155 := (m.poolC false [6, 51] [58] 0 0 (by decide))
  have Z6156 := (m.poolC false [6, 51] [58] 0 1 (by decide))
  have Z6157 := (m.poolC false [6, 53] [24] 0 0 (by decide))
  have Z6158 := (m.poolC false [6, 53] [24] 1 0 (by decide))
  have Z6159 := (m.poolC false [6, 53] [58] 0 0 (by decide))
  have Z6160 := (m.poolC false [6, 53] [58] 0 1 (by decide))
  have Z6162 := (m.poolC false [6, 54] [24] 1 0 (by decide))
  have Z6164 := (m.poolC false [6, 54] [58] 0 1 (by decide))
  have Z6165 := (m.poolC false [6, 63] [24] 0 0 (by decide))
  have Z6166 := (m.poolC false [6, 63] [24] 1 0 (by decide))
  have Z6167 := (m.poolC false [6, 63] [58] 0 0 (by decide))
  have Z6168 := (m.poolC false [6, 63] [58] 0 1 (by decide))
  have Z6237 := (m.poolC false [12, 17] [24] 0 0 (by decide))
  have Z6249 := (m.poolC false [12, 29] [24] 0 0 (by decide))
  have Z6251 := (m.poolC false [12, 29] [58] 0 0 (by decide))
  have Z6258 := (m.poolC false [12, 34] [24] 1 0 (by decide))
  have Z6278 := (m.poolC false [12, 51] [24] 1 0 (by decide))
  have Z6285 := (m.poolC false [12, 54] [24] 0 0 (by decide))
  have Z6290 := (m.poolC false [12, 63] [24] 1 0 (by decide))
  have Z6292 := (m.poolC false [12, 63] [58] 0 1 (by decide))
  have Z6357 := (m.poolC false [17, 29] [24] 0 0 (by decide))
  have Z6358 := (m.poolC false [17, 29] [24] 1 0 (by decide))
  have Z6361 := (m.poolC false [17, 33] [24] 0 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [24] 1 0 (by decide))
  have Z6363 := (m.poolC false [17, 33] [58] 0 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [58] 0 1 (by decide))
  have Z6365 := (m.poolC false [17, 34] [24] 0 0 (by decide))
  have Z6377 := (m.poolC false [17, 45] [24] 0 0 (by decide))
  have Z6378 := (m.poolC false [17, 45] [24] 1 0 (by decide))
  have Z6379 := (m.poolC false [17, 45] [58] 0 0 (by decide))
  have Z6380 := (m.poolC false [17, 45] [58] 0 1 (by decide))
  have Z6381 := (m.poolC false [17, 46] [24] 0 0 (by decide))
  have Z6383 := (m.poolC false [17, 46] [58] 0 0 (by decide))
  have Z6385 := (m.poolC false [17, 51] [24] 0 0 (by decide))
  have Z6386 := (m.poolC false [17, 51] [24] 1 0 (by decide))
  have Z6387 := (m.poolC false [17, 51] [58] 0 0 (by decide))
  have Z6388 := (m.poolC false [17, 51] [58] 0 1 (by decide))
  have Z6389 := (m.poolC false [17, 53] [24] 0 0 (by decide))
  have Z6390 := (m.poolC false [17, 53] [24] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 53] [58] 0 1 (by decide))
  have Z6393 := (m.poolC false [17, 54] [24] 0 0 (by decide))
  have Z6394 := (m.poolC false [17, 54] [24] 1 0 (by decide))
  have Z6494 := (m.poolC false [29, 33] [24] 1 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [58] 0 1 (by decide))
  have Z6497 := (m.poolC false [29, 34] [24] 0 0 (by decide))
  have Z6509 := (m.poolC false [29, 45] [24] 0 0 (by decide))
  have Z6513 := (m.poolC false [29, 46] [24] 0 0 (by decide))
  have Z6514 := (m.poolC false [29, 46] [24] 1 0 (by decide))
  have Z6515 := (m.poolC false [29, 46] [58] 0 0 (by decide))
  have Z6516 := (m.poolC false [29, 46] [58] 0 1 (by decide))
  have Z6517 := (m.poolC false [29, 51] [24] 0 0 (by decide))
  have Z6518 := (m.poolC false [29, 51] [24] 1 0 (by decide))
  have Z6522 := (m.poolC false [29, 53] [24] 1 0 (by decide))
  have Z6524 := (m.poolC false [29, 53] [58] 0 1 (by decide))
  have Z6525 := (m.poolC false [29, 54] [24] 0 0 (by decide))
  have Z6526 := (m.poolC false [29, 54] [24] 1 0 (by decide))
  have Z6529 := (m.poolC false [29, 63] [24] 0 0 (by decide))
  have Z6530 := (m.poolC false [29, 63] [24] 1 0 (by decide))
  have Z6531 := (m.poolC false [29, 63] [58] 0 0 (by decide))
  have Z6532 := (m.poolC false [29, 63] [58] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [24] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [58] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 45] [24] 1 0 (by decide))
  have Z6550 := (m.poolC false [33, 46] [24] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 46] [58] 0 1 (by decide))
  have Z6553 := (m.poolC false [33, 51] [24] 0 0 (by decide))
  have Z6554 := (m.poolC false [33, 51] [24] 1 0 (by decide))
  have Z6555 := (m.poolC false [33, 51] [58] 0 0 (by decide))
  have Z6556 := (m.poolC false [33, 51] [58] 0 1 (by decide))
  have Z6557 := (m.poolC false [33, 53] [24] 0 0 (by decide))
  have Z6558 := (m.poolC false [33, 53] [24] 1 0 (by decide))
  have Z6559 := (m.poolC false [33, 53] [58] 0 0 (by decide))
  have Z6560 := (m.poolC false [33, 53] [58] 0 1 (by decide))
  have Z6561 := (m.poolC false [33, 54] [24] 0 0 (by decide))
  have Z6562 := (m.poolC false [33, 54] [24] 1 0 (by decide))
  have Z6563 := (m.poolC false [33, 54] [58] 0 0 (by decide))
  have Z6564 := (m.poolC false [33, 54] [58] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 63] [24] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 63] [58] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 45] [24] 1 0 (by decide))
  have Z6585 := (m.poolC false [34, 51] [24] 0 0 (by decide))
  have Z6586 := (m.poolC false [34, 51] [24] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 51] [58] 0 1 (by decide))
  have Z6589 := (m.poolC false [34, 53] [24] 0 0 (by decide))
  have Z6590 := (m.poolC false [34, 53] [24] 1 0 (by decide))
  have Z6593 := (m.poolC false [34, 54] [24] 0 0 (by decide))
  have Z6594 := (m.poolC false [34, 54] [24] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 54] [58] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 63] [24] 1 0 (by decide))
  have Z6657 := (m.poolC false [45, 51] [24] 0 0 (by decide))
  have Z6658 := (m.poolC false [45, 51] [24] 1 0 (by decide))
  have Z6660 := (m.poolC false [45, 51] [58] 0 1 (by decide))
  have Z6662 := (m.poolC false [45, 53] [24] 1 0 (by decide))
  have Z6664 := (m.poolC false [45, 53] [58] 0 1 (by decide))
  have Z6665 := (m.poolC false [45, 54] [24] 0 0 (by decide))
  have Z6666 := (m.poolC false [45, 54] [24] 1 0 (by decide))
  have Z6668 := (m.poolC false [45, 54] [58] 0 1 (by decide))
  have Z6674 := (m.poolC false [46, 51] [24] 1 0 (by decide))
  have Z6677 := (m.poolC false [46, 53] [24] 0 0 (by decide))
  have Z6678 := (m.poolC false [46, 53] [24] 1 0 (by decide))
  have Z6681 := (m.poolC false [46, 54] [24] 0 0 (by decide))
  have Z6682 := (m.poolC false [46, 54] [24] 1 0 (by decide))
  have Z6689 := (m.poolC false [51, 53] [24] 0 0 (by decide))
  have Z6690 := (m.poolC false [51, 53] [24] 1 0 (by decide))
  have Z6693 := (m.poolC false [51, 54] [24] 0 0 (by decide))
  have Z6694 := (m.poolC false [51, 54] [24] 1 0 (by decide))
  have Z6696 := (m.poolC false [51, 54] [58] 0 1 (by decide))
  have Z6698 := (m.poolC false [51, 63] [24] 1 0 (by decide))
  have Z6701 := (m.poolC false [53, 54] [24] 0 0 (by decide))
  have Z6702 := (m.poolC false [53, 54] [24] 1 0 (by decide))
  have Z6703 := (m.poolC false [53, 54] [58] 0 0 (by decide))
  have Z6704 := (m.poolC false [53, 54] [58] 0 1 (by decide))
  have Z6710 := (m.poolC false [54, 63] [24] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 12] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 45] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 46] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 29] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 45] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 53] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 12, 63] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 46] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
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
  have Z6885 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 53] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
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
  have Z7054 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 12, 29] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 12, 46] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 12, 53] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 12, 54] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 45] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 46] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 29, 34] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 45] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 46] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 45, 51] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 45, 53] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 45, 54] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 46, 51] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 46, 53] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 46, 54] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 51] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [12, 17, 53] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [12, 17, 54] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 29, 33] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 29, 51] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 29, 53] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [12, 29, 54] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 33, 53] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 33, 54] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 33, 63] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 34, 45] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 34, 53] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 45, 51] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 45, 53] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 45, 54] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 46, 53] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 51, 53] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 51, 54] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [12, 53, 54] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 53, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 54, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 29, 46] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 45, 46] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 45, 54] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 45, 63] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 46, 51] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 46, 53] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 46, 54] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 46] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 46] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [29, 45, 54] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [29, 46, 51] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 46, 53] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [29, 46, 54] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 46, 63] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 51, 54] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 53, 54] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 53, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 54, 63] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 45, 54] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 46, 53] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 46, 54] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 46, 63] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 45, 54] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 46, 53] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [45, 46, 51] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [45, 46, 53] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [45, 46, 54] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [45, 51, 54] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [45, 53, 54] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [45, 53, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [45, 54, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [46, 51, 53] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [46, 51, 63] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [46, 53, 54] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [46, 53, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [46, 54, 63] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  intro h8 h24 h36 h38 h44 h72 h74 h80 h85 h102 h104 h108
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u85 := posOk (f:=f) (i:=85) ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mpr h85)
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u71 := (R u104 (R u80 (R u72 Z388 72) 80) 104)
  have u70 := (R u104 (R u80 (R u72 Z394 72) 80) 104)
  have u68 := (R u104 (R u80 (R u72 Z397 72) 80) 104)
  have u88 := (R u104 (R u80 (R u72 Z399 72) 80) 104)
  have u10 := (R u74 Z459 74)
  have u16 := (R u80 Z777 80)
  have u21 := (R u85 Z1042 85)
  have u27 := Z1360
  have u91 := Z1361
  have u37 := Z1871
  have u101 := Z1872
  have u40 := (R u104 Z2011 104)
  have u57 := Z2912
  have u121 := Z2913
  have u69 := (R u101 (R u85 (R u65 Z239 65) 85) 101)
  have good : Claims4 f s41308 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3496,Z7762,(R u1 Z3 1)⟩,⟨(R u24 Z1157 24),Z4684,(R u24 Z1157 24),(R u24 Z1157 24)⟩,⟨(R u44 Z2129 44),(R Z5874 u68 68),(R u44 Z2129 44),(R u44 Z2129 44)⟩,⟨Z2813,(R Z6830 u68 68),Z2813,Z2813⟩⟩,⟨⟨(R u74 (R u65 Z437 65) 74),Z3775,(R u74 (R u65 Z437 65) 74),(R u74 (R u65 Z437 65) 74)⟩,⟨(R u27 Z1401 27),(R Z5138 u36 36),(R u27 Z1401 27),(R u27 Z1401 27)⟩,⟨Z2367,(R Z6086 u70 70),Z2367,Z2367⟩,⟨(R u57 Z2948 57),(R Z6982 u70 70),(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R u80 (R u74 Z710 74) 80),Z4092,(R u80 (R u74 Z710 74) 80),(R u80 (R u74 Z710 74) 80)⟩,⟨Z1544,Z5393,Z1544,Z1544⟩,⟨Z2558,Z6378,Z2558,Z2558⟩,⟨Z3174,(R Z7131 u71 71),Z3174,Z3174⟩⟩,⟨⟨Z931,Z4428,Z931,Z931⟩,⟨(R Z1789 u36 36),Z5724,(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨Z2679,Z6662,Z2679,Z2679⟩,⟨Z3282,Z7525,Z3282,Z3282⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z3578,Z7791,(R u65 Z23 65)⟩,⟨(R u24 (R Z1226 u8 8) 24),Z4933,(R u24 (R Z1226 u8 8) 24),(R u24 (R Z1226 u8 8) 24)⟩,⟨Z2214,(R Z5974 u68 68),Z2214,Z2214⟩,⟨Z2854,(R Z6852 u68 68),Z2854,Z2854⟩⟩,⟨⟨(R u74 Z508 74),Z3813,(R u74 Z508 74),(R u74 Z508 74)⟩,⟨(R Z1469 u21 21),Z5184,(R Z1469 u21 21),(R Z1469 u21 21)⟩,⟨Z2401,(R Z6116 u71 71),Z2401,Z2401⟩,⟨(R u121 Z2980 121),(R Z7004 u70 70),(R u121 Z2980 121),(R u121 Z2980 121)⟩⟩,⟨⟨(R Z776 u71 71),Z4176,(R Z776 u71 71),(R Z776 u71 71)⟩,⟨(R u27 Z1570 27),(R Z5421 u36 36),(R u27 Z1570 27),(R u27 Z1570 27)⟩,⟨Z2581,Z6497,Z2581,Z2581⟩,⟨Z3196,(R Z7162 u71 71),Z3196,Z3196⟩⟩,⟨⟨(R u91 Z980 91),Z4500,(R u91 Z980 91),(R u91 Z980 91)⟩,⟨(R u37 Z1879 37),(R Z5767 u36 36),(R u37 Z1879 37),(R u37 Z1879 37)⟩,⟨Z2695,Z6701,Z2695,Z2695⟩,⟨Z3303,Z7557,Z3303,Z3303⟩⟩⟩,⟨⟨⟨(R u74 (R u65 Z70 65) 74),Z3635,Z7845,(R u74 (R u65 Z70 65) 74)⟩,⟨(R u74 Z1345 74),Z5022,(R u74 Z1345 74),(R u74 Z1345 74)⟩,⟨(R u44 (R Z2244 u36 36) 44),(R Z6008 u68 68),(R u44 (R Z2244 u36 36) 44),(R u44 (R Z2244 u36 36) 44)⟩,⟨(R Z2880 u40 40),(R Z6881 u68 68),(R Z2880 u40 40),(R Z2880 u40 40)⟩⟩,⟨⟨Z565,Z3840,Z565,Z565⟩,⟨Z1505,Z5307,Z1505,Z1505⟩,⟨Z2430,(R Z6151 u71 71),Z2430,Z2430⟩,⟨Z3074,(R Z7033 u70 70),Z3074,Z3074⟩⟩,⟨⟨(R u80 (R u72 Z823 72) 80),Z4272,(R u80 (R u72 Z823 72) 80),(R u80 (R u72 Z823 72) 80)⟩,⟨(R Z1629 u16 16),(R Z5544 u36 36),(R Z1629 u16 16),(R Z1629 u16 16)⟩,⟨Z2618,Z6534,Z2618,Z2618⟩,⟨Z3219,Z7343,Z3219,Z3219⟩⟩,⟨⟨(R Z1037 u88 88),(R Z4564 u36 36),(R Z1037 u88 88),(R Z1037 u88 88)⟩,⟨(R u37 Z1972 37),Z5798,(R u37 Z1972 37),(R u37 Z1972 37)⟩,⟨(R u101 Z2738 101),(R (R Z6730 u68 68) u70 70),(R u101 Z2738 101),(R u101 Z2738 101)⟩,⟨Z3327,Z7701,Z3327,Z3327⟩⟩⟩,⟨⟨⟨(R (R Z164 u8 8) u36 36),Z3697,(R (R Z164 u8 8) u36 36),(R (R Z164 u8 8) u36 36)⟩,⟨(R u91 Z1384 91),Z5082,(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨Z2325,(R Z6026 u68 68),Z2325,Z2325⟩,⟨(R u121 Z2931 121),(R Z6922 u70 70),(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨(R Z669 u69 69),Z3880,(R Z669 u69 69),(R Z669 u69 69)⟩,⟨Z1526,Z5359,Z1526,Z1526⟩,⟨(R u104 (R u80 Z2476 80) 104),Z6237,(R u104 (R u80 Z2476 80) 104),(R u104 (R u80 Z2476 80) 104)⟩,⟨(R u57 Z3118 57),(R Z7086 u71 71),(R u57 Z3118 57),(R u57 Z3118 57)⟩⟩,⟨⟨Z905,Z4336,Z905,Z905⟩,⟨(R (R Z1733 u36 36) u38 38),Z5648,(R (R Z1733 u36 36) u38 38),(R (R Z1733 u36 36) u38 38)⟩,⟨Z2651,Z6564,Z2651,Z2651⟩,⟨Z3266,Z7386,Z3266,Z3266⟩⟩,⟨⟨(R u24 Z1108 24),Z4632,(R u24 Z1108 24),(R u24 Z1108 24)⟩,⟨(R u104 (R u72 Z2056 72) 104),Z5839,(R u104 (R u72 Z2056 72) 104),(R u104 (R u72 Z2056 72) 104)⟩,⟨(R Z2779 u38 38),(R Z6773 u68 68),(R Z2779 u38 38),(R Z2779 u38 38)⟩,⟨Z3385,Z7731,Z3385,Z3385⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3548,Z7766,(R u1 Z7 1)⟩,⟨(R (R Z1199 u71 71) u88 88),Z4700,(R (R Z1199 u71 71) u88 88),(R (R Z1199 u71 71) u88 88)⟩,⟨(R u74 Z2152 74),(R (R Z5953 u68 68) u70 70),(R u74 Z2152 74),(R u74 Z2152 74)⟩,⟨Z2824,(R Z6836 u68 68),Z2824,Z2824⟩⟩,⟨⟨(R u74 Z488 74),Z3783,(R u74 Z488 74),(R u74 Z488 74)⟩,⟨(R u91 Z1421 91),Z5145,(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨(R Z2376 u102 102),(R Z6090 u70 70),(R Z2376 u102 102),(R Z2376 u102 102)⟩,⟨(R u57 Z2952 57),(R Z6988 u70 70),(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨Z735,Z4108,Z735,Z735⟩,⟨Z1549,Z5398,Z1549,Z1549⟩,⟨Z2564,Z6383,Z2564,Z2564⟩,⟨Z3179,(R Z7135 u71 71),Z3179,Z3179⟩⟩,⟨⟨Z935,Z4444,Z935,Z935⟩,⟨Z1811,Z5737,Z1811,Z1811⟩,⟨Z2683,Z6668,Z2683,Z2683⟩,⟨Z3290,Z7529,Z3290,Z3290⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3593,Z7795,(R u65 Z31 65)⟩,⟨(R u57 (R u27 Z1267 27) 57),Z4947,(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,⟨(R Z2221 u108 108),(R Z5986 u68 68),(R Z2221 u108 108),(R Z2221 u108 108)⟩,⟨Z2858,(R Z6869 u68 68),Z2858,Z2858⟩⟩,⟨⟨Z512,Z3818,Z512,Z512⟩,⟨Z1476,Z5190,Z1476,Z1476⟩,⟨Z2408,(R Z6129 u71 71),Z2408,Z2408⟩,⟨(R u57 (R u27 Z3003 27) 57),(R Z7008 u70 70),(R u57 (R u27 Z3003 27) 57),(R u57 (R u27 Z3003 27) 57)⟩⟩,⟨⟨(R u80 Z810 80),Z4192,(R u80 Z810 80),(R u80 Z810 80)⟩,⟨(R u91 Z1584 91),(R Z5466 u36 36),(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨Z2585,Z6515,Z2585,Z2585⟩,⟨Z3200,(R Z7166 u71 71),Z3200,Z3200⟩⟩,⟨⟨(R u24 Z995 24),(R Z4516 u36 36),(R u24 Z995 24),(R u24 Z995 24)⟩,⟨(R (R u37 Z1888 37) u38 38),(R Z5773 u36 36),(R (R u37 Z1888 37) u38 38),(R (R u37 Z1888 37) u38 38)⟩,⟨Z2699,Z6710,Z2699,Z2699⟩,⟨Z3309,Z7562,Z3309,Z3309⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3642,Z7849,(R u1 Z90 1)⟩,⟨Z1351,Z5038,Z1351,Z1351⟩,⟨(R u37 Z2278 37),(R Z6012 u68 68),(R u37 Z2278 37),(R u37 Z2278 37)⟩,⟨Z2890,(R (R Z6887 u70 70) u71 71),Z2890,Z2890⟩⟩,⟨⟨(R u80 (R u74 Z603 74) 80),Z3859,(R u80 (R u74 Z603 74) 80),(R u80 (R u74 Z603 74) 80)⟩,⟨Z1510,Z5321,Z1510,Z1510⟩,⟨Z2435,(R Z6155 u71 71),Z2435,Z2435⟩,⟨Z3096,(R Z7054 u71 71),Z3096,Z3096⟩⟩,⟨⟨(R u1 Z840 1),Z4288,(R u1 Z840 1),(R u1 Z840 1)⟩,⟨(R u80 Z1648 80),(R Z5548 u36 36),(R u80 Z1648 80),(R u80 Z1648 80)⟩,⟨Z2627,Z6552,Z2627,Z2627⟩,⟨Z3240,Z7352,Z3240,Z3240⟩⟩,⟨⟨(R u85 Z1069 85),(R Z4580 u36 36),(R u85 Z1069 85),(R u85 Z1069 85)⟩,⟨(R u104 (R u101 Z1986 101) 104),Z5813,(R u104 (R u101 Z1986 101) 104),(R u104 (R u101 Z1986 101) 104)⟩,⟨(R u101 (R u85 Z2746 85) 101),(R (R Z6738 u68 68) u71 71),(R u101 (R u85 Z2746 85) 101),(R u101 (R u85 Z2746 85) 101)⟩,⟨Z3352,Z7719,Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u37 (R u1 Z207 1) 37),Z3742,(R u37 (R u1 Z207 1) 37),(R u37 (R u1 Z207 1) 37)⟩,⟨(R u91 Z1389 91),Z5086,(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨Z2339,(R Z6046 u70 70),Z2339,Z2339⟩,⟨(R u121 Z2935 121),(R Z6929 u70 70),(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨Z680,Z3884,Z680,Z680⟩,⟨Z1530,(R Z5375 u36 36),Z1530,Z1530⟩,⟨(R u57 Z2490 57),Z6278,(R u57 Z2490 57),(R u57 Z2490 57)⟩,⟨(R u121 Z3138 121),(R Z7092 u71 71),(R u121 Z3138 121),(R u121 Z3138 121)⟩⟩,⟨⟨Z909,Z4356,Z909,Z909⟩,⟨Z1752,Z5689,Z1752,Z1752⟩,⟨Z2658,Z6585,Z2658,Z2658⟩,⟨Z3270,Z7393,Z3270,Z3270⟩⟩,⟨⟨Z1112,Z4648,Z1112,Z1112⟩,⟨Z2086,Z5848,Z2086,Z2086⟩,⟨Z2786,(R Z6777 u68 68),Z2786,Z2786⟩,⟨Z3441,Z7737,Z3441,Z3441⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3564,Z7783,(R u1 Z11 1)⟩,⟨(R u24 Z1208 24),Z4716,(R u24 Z1208 24),(R u24 Z1208 24)⟩,⟨(R u74 Z2163 74),(R (R Z5957 u68 68) u71 71),(R u74 Z2163 74),(R u74 Z2163 74)⟩,⟨Z2831,(R Z6842 u68 68),Z2831,Z2831⟩⟩,⟨⟨(R u74 Z498 74),Z3789,(R u74 Z498 74),(R u74 Z498 74)⟩,⟨(R u91 Z1425 91),(R Z5156 u36 36),(R u91 Z1425 91),(R u91 Z1425 91)⟩,⟨(R Z2381 u102 102),(R Z6095 u70 70),(R Z2381 u102 102),(R Z2381 u102 102)⟩,⟨(R u57 Z2956 57),(R Z6992 u70 70),(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨Z744,Z4140,Z744,Z744⟩,⟨Z1553,Z5402,Z1553,Z1553⟩,⟨Z2570,Z6388,Z2570,Z2570⟩,⟨Z3184,(R Z7141 u71 71),Z3184,Z3184⟩⟩,⟨⟨(R u27 Z954 27),Z4460,(R u27 Z954 27),(R u27 Z954 27)⟩,⟨Z1815,Z5750,Z1815,Z1815⟩,⟨Z2687,Z6681,Z2687,Z2687⟩,⟨Z3294,Z7535,Z3294,Z3294⟩⟩⟩,⟨⟨⟨Z35,Z3613,Z7837,Z35⟩,⟨(R u121 (R u91 Z1293 91) 121),Z4998,(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,⟨(R u44 Z2227 44),(R Z5992 u68 68),(R u44 Z2227 44),(R u44 Z2227 44)⟩,⟨(R u24 Z2863 24),(R Z6873 u68 68),(R u24 Z2863 24),(R u24 Z2863 24)⟩⟩,⟨⟨(R u91 Z546 91),Z3827,(R u91 Z546 91),(R u91 Z546 91)⟩,⟨(R u85 Z1487 85),Z5204,(R u85 Z1487 85),(R u85 Z1487 85)⟩,⟨Z2414,(R Z6133 u71 71),Z2414,Z2414⟩,⟨(R u121 (R u91 Z3029 91) 121),(R Z7025 u70 70),(R u121 (R u91 Z3029 91) 121),(R u121 (R u91 Z3029 91) 121)⟩⟩,⟨⟨(R u80 (R u72 Z814 72) 80),Z4228,(R u80 (R u72 Z814 72) 80),(R u80 (R u72 Z814 72) 80)⟩,⟨(R u91 Z1591 91),Z5492,(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨Z2589,Z6522,Z2589,Z2589⟩,⟨Z3204,(R Z7170 u71 71),Z3204,Z3204⟩⟩,⟨⟨(R u24 Z1002 24),Z4532,(R u24 Z1002 24),(R u24 Z1002 24)⟩,⟨(R u101 Z1898 101),(R Z5783 u36 36),(R u101 Z1898 101),(R u101 Z1898 101)⟩,⟨(R u37 Z2708 37),(R (R Z6720 u68 68) u70 70),(R u37 Z2708 37),(R u37 Z2708 37)⟩,⟨Z3314,Z7688,Z3314,Z3314⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3649,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R u27 Z1368 27),Z5070,(R u27 Z1368 27),(R u27 Z1368 27)⟩,⟨(R u101 Z2307 101),(R Z6016 u68 68),(R u101 Z2307 101),(R u101 Z2307 101)⟩,⟨(R u104 Z2897 104),(R (R Z6895 u70 70) u71 71),(R u104 Z2897 104),(R u104 Z2897 104)⟩⟩,⟨⟨Z640,Z3866,Z640,Z640⟩,⟨Z1515,Z5326,Z1515,Z1515⟩,⟨(R u44 Z2447 44),(R Z6159 u71 71),(R u44 Z2447 44),(R u44 Z2447 44)⟩,⟨(R Z3102 u108 108),(R Z7062 u71 71),(R Z3102 u108 108),(R Z3102 u108 108)⟩⟩,⟨⟨(R u85 (R u65 Z868 65) 85),Z4304,(R u85 (R u65 Z868 65) 85),(R u85 (R u65 Z868 65) 85)⟩,⟨(R u37 (R u1 Z1672 1) 37),Z5594,(R u37 (R u1 Z1672 1) 37),(R u37 (R u1 Z1672 1) 37)⟩,⟨Z2641,Z6556,Z2641,Z2641⟩,⟨Z3257,Z7360,Z3257,Z3257⟩⟩,⟨⟨(R u85 (R Z1089 u69 69) 85),Z4596,(R u85 (R Z1089 u69 69) 85),(R u85 (R Z1089 u69 69) 85)⟩,⟨(R u101 Z1998 101),Z5820,(R u101 Z1998 101),(R u101 Z1998 101)⟩,⟨Z2764,(R (R Z6744 u68 68) u71 71),Z2764,Z2764⟩,⟨Z3372,Z7723,Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R (R Z271 u8 8) u38 38),Z3747,(R (R Z271 u8 8) u38 38),(R (R Z271 u8 8) u38 38)⟩,⟨(R u91 Z1393 91),Z5099,(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨Z2348,(R Z6068 u70 70),Z2348,Z2348⟩,⟨(R u121 Z2940 121),(R Z6949 u70 70),(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨(R (R Z694 u10 10) u16 16),Z3891,(R (R Z694 u10 10) u16 16),(R (R Z694 u10 10) u16 16)⟩,⟨Z1534,(R Z5380 u36 36),Z1534,Z1534⟩,⟨(R u121 Z2523 121),Z6357,(R u121 Z2523 121),(R u121 Z2523 121)⟩,⟨(R u121 Z3149 121),(R Z7119 u71 71),(R u121 Z3149 121),(R u121 Z3149 121)⟩⟩,⟨⟨Z921,Z4380,Z921,Z921⟩,⟨(R Z1760 u102 102),Z5702,(R Z1760 u102 102),(R Z1760 u102 102)⟩,⟨(R Z2670 u36 36),Z6590,(R Z2670 u36 36),(R Z2670 u36 36)⟩,⟨Z3274,Z7397,Z3274,Z3274⟩⟩,⟨⟨(R u85 Z1128 85),Z4660,(R u85 Z1128 85),(R u85 Z1128 85)⟩,⟨(R u121 Z2102 121),Z5852,(R u121 Z2102 121),(R u121 Z2102 121)⟩,⟨Z2797,(R Z6797 u68 68),Z2797,Z2797⟩,⟨Z3456,Z7754,Z3456,Z3456⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3572,Z7787,(R u1 Z18 1)⟩,⟨(R u24 Z1216 24),Z4732,(R u24 Z1216 24),(R u24 Z1216 24)⟩,⟨(R u44 Z2175 44),(R Z5965 u68 68),(R u44 Z2175 44),(R u44 Z2175 44)⟩,⟨Z2840,(R Z6846 u68 68),Z2840,Z2840⟩⟩,⟨⟨(R u74 Z504 74),Z3799,(R u74 Z504 74),(R u74 Z504 74)⟩,⟨(R u91 Z1429 91),Z5175,(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨Z2388,(R Z6105 u71 71),Z2388,Z2388⟩,⟨(R u121 Z2976 121),(R Z6998 u70 70),(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩,⟨⟨(R u80 Z753 80),Z4156,(R u80 Z753 80),(R u80 Z753 80)⟩,⟨(R u27 Z1560 27),Z5414,(R u27 Z1560 27),(R u27 Z1560 27)⟩,⟨Z2577,Z6393,Z2577,Z2577⟩,⟨Z3192,(R Z7158 u71 71),Z3192,Z3192⟩⟩,⟨⟨(R u91 Z971 91),(R Z4476 u36 36),(R u91 Z971 91),(R u91 Z971 91)⟩,⟨(R u104 Z1850 104),(R Z5757 u36 36),(R u104 Z1850 104),(R u104 Z1850 104)⟩,⟨Z2691,Z6693,Z2691,Z2691⟩,⟨Z3299,Z7553,Z3299,Z3299⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3619,Z7841,(R u1 Z41 1)⟩,⟨Z1329,(R Z5017 u36 36),Z1329,Z1329⟩,⟨(R u44 Z2235 44),(R Z5996 u68 68),(R u44 Z2235 44),(R u44 Z2235 44)⟩,⟨Z2870,(R Z6877 u68 68),Z2870,Z2870⟩⟩,⟨⟨(R u91 Z555 91),Z3833,(R u91 Z555 91),(R u91 Z555 91)⟩,⟨Z1501,Z5294,Z1501,Z1501⟩,⟨Z2421,(R Z6145 u71 71),Z2421,Z2421⟩,⟨Z3052,(R Z7029 u70 70),Z3052,Z3052⟩⟩,⟨⟨(R u80 Z819 80),Z4252,(R u80 Z819 80),(R u80 Z819 80)⟩,⟨(R u91 Z1598 91),Z5506,(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨Z2593,Z6529,Z2593,Z2593⟩,⟨Z3208,Z7311,Z3208,Z3208⟩⟩,⟨⟨(R u24 Z1008 24),Z4548,(R u24 Z1008 24),(R u24 Z1008 24)⟩,⟨Z1958,(R Z5787 u36 36),Z1958,Z1958⟩,⟨(R u101 Z2729 101),(R (R Z6726 u68 68) u70 70),(R u101 Z2729 101),(R u101 Z2729 101)⟩,⟨Z3319,Z7694,Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3665,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u91 Z1380 91),(R Z5078 u36 36),(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨(R u101 Z2316 101),(R Z6022 u68 68),(R u101 Z2316 101),(R u101 Z2316 101)⟩,⟨(R u57 Z2916 57),(R (R Z6899 u70 70) u71 71),(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨Z660,Z3875,Z660,Z660⟩,⟨Z1520,Z5349,Z1520,Z1520⟩,⟨(R u104 Z2469 104),(R Z6165 u71 71),(R u104 Z2469 104),(R u104 Z2469 104)⟩,⟨(R u57 Z3110 57),(R Z7066 u71 71),(R u57 Z3110 57),(R u57 Z3110 57)⟩⟩,⟨⟨Z896,Z4320,Z896,Z896⟩,⟨(R u101 (R u65 Z1698 65) 101),(R Z5616 u36 36),(R u101 (R u65 Z1698 65) 101),(R u101 (R u65 Z1698 65) 101)⟩,⟨Z2646,Z6560,Z2646,Z2646⟩,⟨Z3262,Z7367,Z3262,Z3262⟩⟩,⟨⟨(R u85 (R Z1094 u69 69) 85),Z4612,(R u85 (R Z1094 u69 69) 85),(R u85 (R Z1094 u69 69) 85)⟩,⟨(R u104 (R u72 Z2046 72) 104),Z5828,(R u104 (R u72 Z2046 72) 104),(R u104 (R u72 Z2046 72) 104)⟩,⟨(R Z2774 u38 38),(R Z6765 u68 68),(R Z2774 u38 38),(R Z2774 u38 38)⟩,⟨Z3378,Z7727,Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R Z323 u8 8),Z3754,(R Z323 u8 8),(R Z323 u8 8)⟩,⟨(R u27 Z1397 27),Z5124,(R u27 Z1397 27),(R u27 Z1397 27)⟩,⟨(R Z2354 u38 38),(R Z6080 u70 70),(R Z2354 u38 38),(R Z2354 u38 38)⟩,⟨(R u121 Z2944 121),(R Z6955 u70 70),(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R u74 Z703 74),Z4072,(R u74 Z703 74),(R u74 Z703 74)⟩,⟨Z1539,Z5386,Z1539,Z1539⟩,⟨Z2547,Z6363,Z2547,Z2547⟩,⟨Z3160,(R Z7125 u71 71),Z3160,Z3160⟩⟩,⟨⟨Z927,Z4412,Z927,Z927⟩,⟨Z1765,(R Z5710 u36 36),Z1765,Z1765⟩,⟨Z2675,Z6598,Z2675,Z2675⟩,⟨Z3278,Z7519,Z3278,Z3278⟩⟩,⟨⟨Z1148,Z4671,Z1148,Z1148⟩,⟨Z2117,Z5869,Z2117,Z2117⟩,⟨(R Z2804 u102 102),(R Z6803 u68 68),(R Z2804 u102 102),(R Z2804 u102 102)⟩,⟨Z3488,Z7758,Z3488,Z3488⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3545,Z7763,(R u1 Z4 1)⟩,⟨(R u24 Z1158 24),Z4688,(R u24 Z1158 24),(R u24 Z1158 24)⟩,⟨(R u44 Z2131 44),(R Z5882 u71 71),(R u44 Z2131 44),(R u44 Z2131 44)⟩,⟨Z2815,(R Z6833 u68 68),Z2815,Z2815⟩⟩,⟨⟨(R u74 (R u65 Z441 65) 74),Z3776,(R u74 (R u65 Z441 65) 74),(R u74 (R u65 Z441 65) 74)⟩,⟨(R u27 Z1402 27),Z5139,(R u27 Z1402 27),(R u27 Z1402 27)⟩,⟨Z2368,(R Z6087 u70 70),Z2368,Z2368⟩,⟨(R u57 Z2949 57),(R Z6983 u70 70),(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩,⟨⟨(R u80 Z713 80),Z4096,(R u80 Z713 80),(R u80 Z713 80)⟩,⟨Z1546,Z5394,Z1546,Z1546⟩,⟨Z2560,Z6379,Z2560,Z2560⟩,⟨Z3175,(R Z7132 u71 71),Z3175,Z3175⟩⟩,⟨⟨Z932,(R Z4432 u36 36),Z932,Z932⟩,⟨Z1791,Z5734,Z1791,Z1791⟩,⟨Z2680,Z6664,Z2680,Z2680⟩,⟨Z3283,Z7526,Z3283,Z3283⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3579,Z7792,(R u65 Z25 65)⟩,⟨(R u24 (R Z1227 u8 8) 24),Z4934,(R u24 (R Z1227 u8 8) 24),(R u24 (R Z1227 u8 8) 24)⟩,⟨(R Z2217 u108 108),(R Z5975 u68 68),(R Z2217 u108 108),(R Z2217 u108 108)⟩,⟨Z2855,(R Z6853 u68 68),Z2855,Z2855⟩⟩,⟨⟨(R u74 Z509 74),Z3814,(R u74 Z509 74),(R u74 Z509 74)⟩,⟨Z1470,Z5187,Z1470,Z1470⟩,⟨Z2403,(R Z6125 u71 71),Z2403,Z2403⟩,⟨(R u121 Z2981 121),(R Z7005 u70 70),(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨(R u80 (R u72 Z805 72) 80),Z4180,(R u80 (R u72 Z805 72) 80),(R u80 (R u72 Z805 72) 80)⟩,⟨(R u27 Z1571 27),Z5457,(R u27 Z1571 27),(R u27 Z1571 27)⟩,⟨Z2582,Z6509,Z2582,Z2582⟩,⟨Z3197,(R Z7163 u71 71),Z3197,Z3197⟩⟩,⟨⟨(R u91 Z982 91),Z4504,(R u91 Z982 91),(R u91 Z982 91)⟩,⟨(R u37 Z1880 37),(R Z5770 u36 36),(R u37 Z1880 37),(R u37 Z1880 37)⟩,⟨Z2696,Z6702,Z2696,Z2696⟩,⟨Z3305,Z7558,Z3305,Z3305⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3637,Z7846,(R u65 Z71 65)⟩,⟨(R u74 Z1347 74),Z5026,(R u74 Z1347 74),(R u74 Z1347 74)⟩,⟨(R u44 (R Z2245 u36 36) 44),(R Z6009 u68 68),(R u44 (R Z2245 u36 36) 44),(R u44 (R Z2245 u36 36) 44)⟩,⟨Z2886,(R Z6882 u68 68),Z2886,Z2886⟩⟩,⟨⟨(R u44 Z574 44),Z3841,(R u44 Z574 44),(R u44 Z574 44)⟩,⟨Z1506,Z5310,Z1506,Z1506⟩,⟨Z2431,(R Z6152 u71 71),Z2431,Z2431⟩,⟨Z3089,(R Z7034 u70 70),Z3089,Z3089⟩⟩,⟨⟨(R u80 Z826 80),(R Z4276 u36 36),(R u80 Z826 80),(R u80 Z826 80)⟩,⟨(R u80 Z1635 80),(R Z5545 u36 36),(R u80 Z1635 80),(R u80 Z1635 80)⟩,⟨Z2621,Z6536,Z2621,Z2621⟩,⟨Z3233,Z7349,Z3233,Z3233⟩⟩,⟨⟨(R (R Z1038 u68 68) u88 88),(R Z4568 u36 36),(R (R Z1038 u68 68) u88 88),(R (R Z1038 u68 68) u88 88)⟩,⟨(R u37 Z1973 37),Z5799,(R u37 Z1973 37),(R u37 Z1973 37)⟩,⟨(R u101 Z2740 101),(R (R Z6732 u68 68) u71 71),(R u101 Z2740 101),(R u101 Z2740 101)⟩,⟨Z3339,Z7702,Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R (R Z166 u8 8) u36 36),Z3699,(R (R Z166 u8 8) u36 36),(R (R Z166 u8 8) u36 36)⟩,⟨(R u91 Z1385 91),Z5083,(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨Z2329,(R Z6028 u68 68),Z2329,Z2329⟩,⟨(R u121 Z2932 121),(R Z6923 u70 70),(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨(R Z670 u69 69),Z3881,(R Z670 u69 69),(R Z670 u69 69)⟩,⟨Z1527,Z5360,Z1527,Z1527⟩,⟨(R u80 Z2477 80),Z6249,(R u80 Z2477 80),(R u80 Z2477 80)⟩,⟨(R u121 Z3132 121),(R Z7089 u71 71),(R u121 Z3132 121),(R u121 Z3132 121)⟩⟩,⟨⟨Z906,Z4344,Z906,Z906⟩,⟨(R (R Z1734 u36 36) u38 38),Z5656,(R (R Z1734 u36 36) u38 38),(R (R Z1734 u36 36) u38 38)⟩,⟨Z2652,Z6566,Z2652,Z2652⟩,⟨Z3267,Z7387,Z3267,Z3267⟩⟩,⟨⟨(R u24 Z1109 24),Z4636,(R u24 Z1109 24),(R u24 Z1109 24)⟩,⟨(R u104 (R u72 Z2057 72) 104),Z5840,(R u104 (R u72 Z2057 72) 104),(R u104 (R u72 Z2057 72) 104)⟩,⟨Z2780,(R Z6774 u68 68),Z2780,Z2780⟩,⟨Z3386,Z7732,Z3386,Z3386⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3550,Z7767,(R u1 Z8 1)⟩,⟨(R u24 Z1202 24),Z4704,(R u24 Z1202 24),(R u24 Z1202 24)⟩,⟨Z2160,(R (R Z5954 u68 68) u70 70),Z2160,Z2160⟩,⟨Z2827,(R Z6837 u68 68),Z2827,Z2827⟩⟩,⟨⟨(R u74 Z489 74),Z3784,(R u74 Z489 74),(R u74 Z489 74)⟩,⟨(R u91 Z1422 91),(R Z5149 u36 36),(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨(R Z2377 u102 102),(R Z6091 u70 70),(R Z2377 u102 102),(R Z2377 u102 102)⟩,⟨(R u57 Z2953 57),(R Z6989 u70 70),(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨Z738,Z4112,Z738,Z738⟩,⟨Z1550,Z5399,Z1550,Z1550⟩,⟨Z2565,Z6385,Z2565,Z2565⟩,⟨Z3180,(R Z7136 u71 71),Z3180,Z3180⟩⟩,⟨⟨Z936,Z4448,Z936,Z936⟩,⟨Z1812,Z5747,Z1812,Z1812⟩,⟨Z2684,Z6674,Z2684,Z2684⟩,⟨Z3291,Z7530,Z3291,Z3291⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3595,Z7833,(R u65 Z32 65)⟩,⟨(R u57 (R u27 Z1269 27) 57),Z4948,(R u57 (R u27 Z1269 27) 57),(R u57 (R u27 Z1269 27) 57)⟩,⟨Z2222,(R Z5989 u68 68),Z2222,Z2222⟩,⟨Z2859,(R Z6870 u68 68),Z2859,Z2859⟩⟩,⟨⟨(R u27 Z518 27),Z3822,(R u27 Z518 27),(R u27 Z518 27)⟩,⟨(R u85 Z1481 85),Z5191,(R u85 Z1481 85),(R u85 Z1481 85)⟩,⟨Z2409,(R Z6130 u71 71),Z2409,Z2409⟩,⟨(R u57 (R u27 Z3012 27) 57),(R Z7022 u70 70),(R u57 (R u27 Z3012 27) 57),(R u57 (R u27 Z3012 27) 57)⟩⟩,⟨⟨(R u80 (R u72 Z811 72) 80),Z4212,(R u80 (R u72 Z811 72) 80),(R u80 (R u72 Z811 72) 80)⟩,⟨(R u91 Z1585 91),(R Z5472 u36 36),(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨Z2586,Z6516,Z2586,Z2586⟩,⟨Z3201,(R Z7167 u71 71),Z3201,Z3201⟩⟩,⟨⟨Z999,Z4520,Z999,Z999⟩,⟨(R u101 Z1894 101),(R Z5775 u36 36),(R u101 Z1894 101),(R u101 Z1894 101)⟩,⟨Z2700,(R (R (R Z6713 u68 68) u70 70) u71 71),Z2700,Z2700⟩,⟨Z3311,Z7563,Z3311,Z3311⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3644,Z7850,(R u1 Z91 1)⟩,⟨(R u74 Z1352 74),Z5039,(R u74 Z1352 74),(R u74 Z1352 74)⟩,⟨(R u37 Z2285 37),(R Z6013 u68 68),(R u37 Z2285 37),(R u37 Z2285 37)⟩,⟨(R u104 Z2891 104),(R (R Z6890 u70 70) u71 71),(R u104 Z2891 104),(R u104 Z2891 104)⟩⟩,⟨⟨Z618,Z3860,Z618,Z618⟩,⟨Z1511,Z5323,Z1511,Z1511⟩,⟨(R u44 Z2436 44),(R Z6156 u71 71),(R u44 Z2436 44),(R u44 Z2436 44)⟩,⟨(R Z3099 u108 108),(R Z7057 u71 71),(R Z3099 u108 108),(R Z3099 u108 108)⟩⟩,⟨⟨(R u65 Z859 65),Z4292,(R u65 Z859 65),(R u65 Z859 65)⟩,⟨(R u80 Z1651 80),(R Z5550 u36 36),(R u80 Z1651 80),(R u80 Z1651 80)⟩,⟨Z2630,Z6553,Z2630,Z2630⟩,⟨Z3245,Z7353,Z3245,Z3245⟩⟩,⟨⟨(R u85 Z1070 85),(R Z4584 u36 36),(R u85 Z1070 85),(R u85 Z1070 85)⟩,⟨(R u104 (R u101 Z1987 101) 104),Z5816,(R u104 (R u101 Z1987 101) 104),(R u104 (R u101 Z1987 101) 104)⟩,⟨Z2753,(R (R Z6739 u68 68) u71 71),Z2753,Z2753⟩,⟨Z3353,Z7720,Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u37 (R u1 Z212 1) 37),Z3743,(R u37 (R u1 Z212 1) 37),(R u37 (R u1 Z212 1) 37)⟩,⟨(R u91 Z1390 91),Z5087,(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨Z2341,(R Z6062 u70 70),Z2341,Z2341⟩,⟨(R u121 Z2936 121),(R Z6930 u70 70),(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨Z681,Z3886,Z681,Z681⟩,⟨Z1531,(R Z5376 u36 36),Z1531,Z1531⟩,⟨(R u57 Z2493 57),Z6285,(R u57 Z2493 57),(R u57 Z2493 57)⟩,⟨(R u121 Z3142 121),(R Z7093 u71 71),(R u121 Z3142 121),(R u121 Z3142 121)⟩⟩,⟨⟨Z910,Z4360,Z910,Z910⟩,⟨Z1753,Z5691,Z1753,Z1753⟩,⟨Z2660,Z6586,Z2660,Z2660⟩,⟨Z3271,Z7394,Z3271,Z3271⟩⟩,⟨⟨Z1114,Z4652,Z1114,Z1114⟩,⟨(R u121 Z2093 121),Z5849,(R u121 Z2093 121),(R u121 Z2093 121)⟩,⟨Z2790,(R Z6778 u68 68),Z2790,Z2790⟩,⟨Z3443,Z7738,Z3443,Z3443⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3566,Z7784,(R u1 Z15 1)⟩,⟨(R u24 Z1210 24),Z4720,(R u24 Z1210 24),(R u24 Z1210 24)⟩,⟨(R Z2164 u108 108),(R (R Z5958 u68 68) u71 71),(R Z2164 u108 108),(R Z2164 u108 108)⟩,⟨Z2834,(R Z6843 u68 68),Z2834,Z2834⟩⟩,⟨⟨(R u74 Z499 74),Z3792,(R u74 Z499 74),(R u74 Z499 74)⟩,⟨(R u91 Z1426 91),Z5161,(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨Z2382,(R Z6096 u70 70),Z2382,Z2382⟩,⟨(R u121 Z2973 121),(R Z6995 u70 70),(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩,⟨⟨(R Z747 u16 16),Z4144,(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R u27 Z1554 27),Z5404,(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨Z2571,Z6389,Z2571,Z2571⟩,⟨Z3186,(R Z7142 u71 71),Z3186,Z3186⟩⟩,⟨⟨(R u91 Z964 91),Z4464,(R u91 Z964 91),(R u91 Z964 91)⟩,⟨Z1817,Z5751,Z1817,Z1817⟩,⟨Z2688,Z6682,Z2688,Z2688⟩,⟨Z3295,Z7536,Z3295,Z3295⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3614,Z7838,(R u1 Z36 1)⟩,⟨(R u121 (R u91 Z1295 91) 121),Z4999,(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,⟨(R u44 Z2229 44),(R Z5993 u68 68),(R u44 Z2229 44),(R u44 Z2229 44)⟩,⟨Z2864,(R Z6874 u68 68),Z2864,Z2864⟩⟩,⟨⟨(R u91 Z548 91),Z3828,(R u91 Z548 91),(R u91 Z548 91)⟩,⟨(R u85 Z1493 85),Z5205,(R u85 Z1493 85),(R u85 Z1493 85)⟩,⟨Z2415,(R Z6134 u71 71),Z2415,Z2415⟩,⟨(R u121 (R u91 Z3038 91) 121),(R Z7026 u70 70),(R u121 (R u91 Z3038 91) 121),(R u121 (R u91 Z3038 91) 121)⟩⟩,⟨⟨(R u80 Z815 80),Z4240,(R u80 Z815 80),(R u80 Z815 80)⟩,⟨(R u91 Z1592 91),Z5493,(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨Z2590,Z6524,Z2590,Z2590⟩,⟨Z3205,(R Z7171 u71 71),Z3205,Z3205⟩⟩,⟨⟨Z1005,Z4536,Z1005,Z1005⟩,⟨(R u101 Z1899 101),(R Z5784 u36 36),(R u101 Z1899 101),(R u101 Z1899 101)⟩,⟨(R u37 Z2712 37),(R (R Z6721 u68 68) u70 70),(R u37 Z2712 37),(R u37 Z2712 37)⟩,⟨Z3315,Z7691,Z3315,Z3315⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3651,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R u27 Z1377 27),Z5074,(R u27 Z1377 27),(R u27 Z1377 27)⟩,⟨(R u101 Z2310 101),(R Z6018 u68 68),(R u101 Z2310 101),(R u101 Z2310 101)⟩,⟨(R u104 Z2899 104),(R (R Z6896 u70 70) u71 71),(R u104 Z2899 104),(R u104 Z2899 104)⟩⟩,⟨⟨Z642,Z3868,Z642,Z642⟩,⟨Z1516,Z5333,Z1516,Z1516⟩,⟨(R u104 Z2463 104),(R Z6160 u71 71),(R u104 Z2463 104),(R u104 Z2463 104)⟩,⟨(R Z3103 u108 108),(R Z7063 u71 71),(R Z3103 u108 108),(R Z3103 u108 108)⟩⟩,⟨⟨(R u85 (R u65 Z875 65) 85),Z4308,(R u85 (R u65 Z875 65) 85),(R u85 (R u65 Z875 65) 85)⟩,⟨(R u37 (R u1 Z1677 1) 37),Z5595,(R u37 (R u1 Z1677 1) 37),(R u37 (R u1 Z1677 1) 37)⟩,⟨Z2642,Z6557,Z2642,Z2642⟩,⟨Z3258,Z7361,Z3258,Z3258⟩⟩,⟨⟨(R u85 (R Z1091 u69 69) 85),Z4600,(R u85 (R Z1091 u69 69) 85),(R u85 (R Z1091 u69 69) 85)⟩,⟨(R u104 Z2043 104),Z5821,(R u104 Z2043 104),(R u104 Z2043 104)⟩,⟨Z2766,(R (R Z6745 u68 68) u71 71),Z2766,Z2766⟩,⟨Z3373,Z7724,Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R Z272 u38 38),Z3749,(R Z272 u38 38),(R Z272 u38 38)⟩,⟨Z1394,Z5101,Z1394,Z1394⟩,⟨(R Z2350 u38 38),(R Z6077 u70 70),(R Z2350 u38 38),(R Z2350 u38 38)⟩,⟨(R u121 Z2941 121),(R Z6950 u70 70),(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨(R u80 (R u74 Z698 74) 80),Z4052,(R u80 (R u74 Z698 74) 80),(R u80 (R u74 Z698 74) 80)⟩,⟨Z1535,(R Z5381 u36 36),Z1535,Z1535⟩,⟨(R u121 Z2529 121),Z6358,(R u121 Z2529 121),(R u121 Z2529 121)⟩,⟨(R u121 Z3150 121),(R Z7122 u71 71),(R u121 Z3150 121),(R u121 Z3150 121)⟩⟩,⟨⟨Z922,(R Z4384 u36 36),Z922,Z922⟩,⟨(R Z1761 u102 102),Z5703,(R Z1761 u102 102),(R Z1761 u102 102)⟩,⟨(R Z2672 u36 36),Z6593,(R Z2672 u36 36),(R Z2672 u36 36)⟩,⟨Z3275,Z7512,Z3275,Z3275⟩⟩,⟨⟨(R u85 Z1130 85),Z4664,(R u85 Z1130 85),(R u85 Z1130 85)⟩,⟨(R u121 Z2106 121),Z5857,(R u121 Z2106 121),(R u121 Z2106 121)⟩,⟨(R Z2800 u102 102),(R Z6800 u68 68),(R Z2800 u102 102),(R Z2800 u102 102)⟩,⟨Z3460,Z7755,Z3460,Z3460⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3574,Z7788,(R u65 Z19 65)⟩,⟨(R u24 Z1219 24),Z4904,(R u24 Z1219 24),(R u24 Z1219 24)⟩,⟨(R u44 Z2179 44),(R Z5966 u68 68),(R u44 Z2179 44),(R u44 Z2179 44)⟩,⟨Z2841,(R Z6847 u68 68),Z2841,Z2841⟩⟩,⟨⟨(R u74 Z505 74),Z3806,(R u74 Z505 74),(R u74 Z505 74)⟩,⟨(R u91 Z1430 91),Z5178,(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨Z2389,(R Z6106 u71 71),Z2389,Z2389⟩,⟨(R u121 Z2977 121),(R Z6999 u70 70),(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨(R u80 Z754 80),Z4160,(R u80 Z754 80),(R u80 Z754 80)⟩,⟨(R u27 Z1564 27),Z5415,(R u27 Z1564 27),(R u27 Z1564 27)⟩,⟨Z2578,Z6394,Z2578,Z2578⟩,⟨Z3193,(R Z7159 u71 71),Z3193,Z3193⟩⟩,⟨⟨(R u91 Z973 91),Z4488,(R u91 Z973 91),(R u91 Z973 91)⟩,⟨(R u104 Z1856 104),(R Z5760 u36 36),(R u104 Z1856 104),(R u104 Z1856 104)⟩,⟨Z2692,Z6694,Z2692,Z2692⟩,⟨Z3300,Z7554,Z3300,Z3300⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3620,Z7842,(R u1 Z42 1)⟩,⟨(R Z1330 u10 10),(R Z5018 u36 36),(R Z1330 u10 10),(R Z1330 u10 10)⟩,⟨(R u44 Z2236 44),(R Z6005 u68 68),(R u44 Z2236 44),(R u44 Z2236 44)⟩,⟨(R u24 Z2872 24),(R Z6878 u68 68),(R u24 Z2872 24),(R u24 Z2872 24)⟩⟩,⟨⟨(R u91 Z557 91),Z3835,(R u91 Z557 91),(R u91 Z557 91)⟩,⟨Z1502,Z5295,Z1502,Z1502⟩,⟨Z2424,(R Z6146 u71 71),Z2424,Z2424⟩,⟨(R u44 Z3066 44),(R Z7030 u70 70),(R u44 Z3066 44),(R u44 Z3066 44)⟩⟩,⟨⟨(R u80 (R u72 Z820 72) 80),Z4256,(R u80 (R u72 Z820 72) 80),(R u80 (R u72 Z820 72) 80)⟩,⟨Z1606,Z5507,Z1606,Z1606⟩,⟨Z2594,Z6530,Z2594,Z2594⟩,⟨Z3209,Z7316,Z3209,Z3209⟩⟩,⟨⟨Z1019,Z4552,Z1019,Z1019⟩,⟨(R u37 Z1969 37),Z5789,(R u37 Z1969 37),(R u37 Z1969 37)⟩,⟨(R u101 Z2732 101),(R (R Z6727 u68 68) u70 70),(R u101 Z2732 101),(R u101 Z2732 101)⟩,⟨Z3321,Z7695,Z3321,Z3321⟩⟩⟩,⟨⟨⟨(R (R Z139 u68 68) u71 71),Z3666,(R (R Z139 u68 68) u71 71),(R (R Z139 u68 68) u71 71)⟩,⟨(R u91 Z1381 91),Z5079,(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨(R u101 Z2317 101),(R Z6023 u68 68),(R u101 Z2317 101),(R u101 Z2317 101)⟩,⟨(R u57 Z2923 57),(R (R Z6900 u70 70) u71 71),(R u57 Z2923 57),(R u57 Z2923 57)⟩⟩,⟨⟨(R Z665 u69 69),Z3876,(R Z665 u69 69),(R Z665 u69 69)⟩,⟨Z1522,Z5350,Z1522,Z1522⟩,⟨(R u104 (R u80 Z2470 80) 104),(R Z6166 u71 71),(R u104 (R u80 Z2470 80) 104),(R u104 (R u80 Z2470 80) 104)⟩,⟨(R u57 Z3112 57),(R Z7067 u71 71),(R u57 Z3112 57),(R u57 Z3112 57)⟩⟩,⟨⟨Z898,Z4324,Z898,Z898⟩,⟨(R u101 (R u65 Z1703 65) 101),Z5636,(R u101 (R u65 Z1703 65) 101),(R u101 (R u65 Z1703 65) 101)⟩,⟨Z2647,Z6561,Z2647,Z2647⟩,⟨Z3263,Z7368,Z3263,Z3263⟩⟩,⟨⟨Z1095,Z4616,Z1095,Z1095⟩,⟨(R u104 (R u72 Z2047 72) 104),Z5832,(R u104 (R u72 Z2047 72) 104),(R u104 (R u72 Z2047 72) 104)⟩,⟨(R Z2776 u38 38),(R Z6768 u68 68),(R Z2776 u38 38),(R Z2776 u38 38)⟩,⟨Z3380,Z7728,Z3380,Z3380⟩⟩⟩,⟨⟨⟨(R Z324 u8 8),Z3756,(R Z324 u8 8),(R Z324 u8 8)⟩,⟨(R u27 Z1398 27),Z5125,(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨Z2358,(R Z6082 u70 70),Z2358,Z2358⟩,⟨(R u121 Z2945 121),(R Z6956 u70 70),(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨(R u74 Z704 74),Z4080,(R u74 Z704 74),(R u74 Z704 74)⟩,⟨Z1540,Z5387,Z1540,Z1540⟩,⟨Z2553,Z6364,Z2553,Z2553⟩,⟨Z3166,(R Z7126 u71 71),Z3166,Z3166⟩⟩,⟨⟨Z928,Z4416,Z928,Z928⟩,⟨(R Z1786 u36 36),(R Z5716 u36 36),(R Z1786 u36 36),(R Z1786 u36 36)⟩,⟨Z2676,Z6657,Z2676,Z2676⟩,⟨Z3279,Z7520,Z3279,Z3279⟩⟩,⟨⟨(R u24 Z1154 24),Z4672,(R u24 Z1154 24),(R u24 Z1154 24)⟩,⟨(R u44 Z2118 44),Z5870,(R u44 Z2118 44),(R u44 Z2118 44)⟩,⟨(R Z2805 u102 102),(R Z6804 u68 68),(R Z2805 u102 102),(R Z2805 u102 102)⟩,⟨Z3489,Z7759,Z3489,Z3489⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3546,Z7764,(R u1 Z5 1)⟩,⟨(R u85 Z1187 85),Z4692,(R u85 Z1187 85),(R u85 Z1187 85)⟩,⟨Z2148,Z5910,Z2148,Z2148⟩,⟨Z2817,(R Z6834 u68 68),Z2817,Z2817⟩⟩,⟨⟨(R u65 Z443 65),Z3778,(R u65 Z443 65),(R u65 Z443 65)⟩,⟨(R u27 Z1403 27),Z5141,(R u27 Z1403 27),(R u27 Z1403 27)⟩,⟨Z2371,(R Z6088 u70 70),Z2371,Z2371⟩,⟨(R u57 Z2950 57),(R Z6986 u70 70),(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨(R u74 Z716 74),Z4100,(R u74 Z716 74),(R u74 Z716 74)⟩,⟨Z1547,Z5395,Z1547,Z1547⟩,⟨Z2562,Z6380,Z2562,Z2562⟩,⟨Z3176,(R Z7133 u71 71),Z3176,Z3176⟩⟩,⟨⟨Z933,Z4436,Z933,Z933⟩,⟨Z1799,Z5735,Z1799,Z1799⟩,⟨Z2681,Z6665,Z2681,Z2681⟩,⟨Z3284,Z7527,Z3284,Z3284⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3589,Z7793,(R u65 Z26 65)⟩,⟨Z1254,Z4937,Z1254,Z1254⟩,⟨(R Z2219 u108 108),(R Z5976 u68 68),(R Z2219 u108 108),(R Z2219 u108 108)⟩,⟨Z2856,(R Z6854 u68 68),Z2856,Z2856⟩⟩,⟨⟨(R u74 Z510 74),Z3816,(R u74 Z510 74),(R u74 Z510 74)⟩,⟨(R Z1472 u21 21),Z5188,(R Z1472 u21 21),(R Z1472 u21 21)⟩,⟨Z2404,(R Z6126 u71 71),Z2404,Z2404⟩,⟨(R u121 Z2982 121),(R Z7006 u70 70),(R u121 Z2982 121),(R u121 Z2982 121)⟩⟩,⟨⟨(R u80 (R u72 Z808 72) 80),Z4184,(R u80 (R u72 Z808 72) 80),(R u80 (R u72 Z808 72) 80)⟩,⟨(R u27 Z1572 27),Z5463,(R u27 Z1572 27),(R u27 Z1572 27)⟩,⟨Z2583,Z6513,Z2583,Z2583⟩,⟨Z3198,(R Z7164 u71 71),Z3198,Z3198⟩⟩,⟨⟨Z989,Z4508,Z989,Z989⟩,⟨(R u37 Z1883 37),(R Z5771 u36 36),(R u37 Z1883 37),(R u37 Z1883 37)⟩,⟨Z2697,Z6703,Z2697,Z2697⟩,⟨Z3306,Z7559,Z3306,Z3306⟩⟩⟩,⟨⟨⟨Z88,Z3639,Z7847,Z88⟩,⟨Z1348,Z5029,Z1348,Z1348⟩,⟨(R u44 (R Z2247 u36 36) 44),(R Z6010 u68 68),(R u44 (R Z2247 u36 36) 44),(R u44 (R Z2247 u36 36) 44)⟩,⟨Z2887,(R Z6883 u68 68),Z2887,Z2887⟩⟩,⟨⟨(R u44 Z585 44),Z3854,(R u44 Z585 44),(R u44 Z585 44)⟩,⟨Z1507,(R Z5317 u36 36),Z1507,Z1507⟩,⟨Z2432,(R Z6153 u71 71),Z2432,Z2432⟩,⟨Z3091,(R Z7035 u70 70),Z3091,Z3091⟩⟩,⟨⟨Z830,Z4280,Z830,Z830⟩,⟨(R u80 Z1642 80),(R Z5546 u36 36),(R u80 Z1642 80),(R u80 Z1642 80)⟩,⟨Z2623,Z6546,Z2623,Z2623⟩,⟨Z3234,Z7350,Z3234,Z3234⟩⟩,⟨⟨(R (R Z1040 u68 68) u88 88),(R Z4572 u36 36),(R (R Z1040 u68 68) u88 88),(R (R Z1040 u68 68) u88 88)⟩,⟨(R u37 Z1974 37),Z5800,(R u37 Z1974 37),(R u37 Z1974 37)⟩,⟨(R u101 (R u85 Z2742 85) 101),(R (R Z6734 u68 68) u71 71),(R u101 (R u85 Z2742 85) 101),(R u101 (R u85 Z2742 85) 101)⟩,⟨Z3341,Z7704,Z3341,Z3341⟩⟩⟩,⟨⟨⟨(R (R Z167 u8 8) u36 36),Z3727,(R (R Z167 u8 8) u36 36),(R (R Z167 u8 8) u36 36)⟩,⟨(R u91 Z1387 91),Z5084,(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨Z2332,(R (R Z6030 u70 70) u71 71),Z2332,Z2332⟩,⟨(R u121 Z2933 121),(R Z6926 u70 70),(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨Z671,Z3882,Z671,Z671⟩,⟨Z1528,Z5366,Z1528,Z1528⟩,⟨(R u104 (R u80 Z2481 80) 104),Z6251,(R u104 (R u80 Z2481 80) 104),(R u104 (R u80 Z2481 80) 104)⟩,⟨(R u121 Z3136 121),(R Z7090 u71 71),(R u121 Z3136 121),(R u121 Z3136 121)⟩⟩,⟨⟨Z907,Z4348,Z907,Z907⟩,⟨(R (R Z1735 u36 36) u38 38),Z5659,(R (R Z1735 u36 36) u38 38),(R (R Z1735 u36 36) u38 38)⟩,⟨Z2654,Z6568,Z2654,Z2654⟩,⟨Z3268,Z7389,Z3268,Z3268⟩⟩,⟨⟨(R u24 Z1110 24),Z4640,(R u24 Z1110 24),(R u24 Z1110 24)⟩,⟨(R u104 (R Z2058 u102 102) 104),Z5842,(R u104 (R Z2058 u102 102) 104),(R u104 (R Z2058 u102 102) 104)⟩,⟨Z2781,(R Z6775 u68 68),Z2781,Z2781⟩,⟨Z3388,Z7735,Z3388,Z3388⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3551,Z7768,(R u1 Z9 1)⟩,⟨(R u24 Z1205 24),Z4708,(R u24 Z1205 24),(R u24 Z1205 24)⟩,⟨(R u74 Z2161 74),(R (R Z5955 u68 68) u70 70),(R u74 Z2161 74),(R u74 Z2161 74)⟩,⟨Z2829,(R Z6838 u68 68),Z2829,Z2829⟩⟩,⟨⟨(R u74 Z495 74),Z3786,(R u74 Z495 74),(R u74 Z495 74)⟩,⟨(R u91 Z1423 91),(R Z5153 u36 36),(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨(R Z2379 u102 102),(R Z6093 u70 70),(R Z2379 u102 102),(R Z2379 u102 102)⟩,⟨(R u57 Z2954 57),(R Z6990 u70 70),(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨Z739,Z4116,Z739,Z739⟩,⟨Z1551,Z5400,Z1551,Z1551⟩,⟨Z2567,Z6386,Z2567,Z2567⟩,⟨Z3181,(R Z7139 u71 71),Z3181,Z3181⟩⟩,⟨⟨(R u27 Z941 27),Z4452,(R u27 Z941 27),(R u27 Z941 27)⟩,⟨Z1813,Z5748,Z1813,Z1813⟩,⟨Z2685,Z6677,Z2685,Z2685⟩,⟨Z3292,Z7533,Z3292,Z3292⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3596,Z7834,(R u65 Z33 65)⟩,⟨(R u57 (R u27 Z1270 27) 57),Z4988,(R u57 (R u27 Z1270 27) 57),(R u57 (R u27 Z1270 27) 57)⟩,⟨(R u44 Z2224 44),(R Z5990 u68 68),(R u44 Z2224 44),(R u44 Z2224 44)⟩,⟨Z2860,(R Z6871 u68 68),Z2860,Z2860⟩⟩,⟨⟨(R u27 Z522 27),Z3823,(R u27 Z522 27),(R u27 Z522 27)⟩,⟨(R u85 Z1482 85),(R Z5198 u36 36),(R u85 Z1482 85),(R u85 Z1482 85)⟩,⟨Z2411,(R Z6131 u71 71),Z2411,Z2411⟩,⟨(R u57 (R u27 Z3014 27) 57),(R Z7023 u70 70),(R u57 (R u27 Z3014 27) 57),(R u57 (R u27 Z3014 27) 57)⟩⟩,⟨⟨(R u80 (R u72 Z812 72) 80),(R Z4216 u36 36),(R u80 (R u72 Z812 72) 80),(R u80 (R u72 Z812 72) 80)⟩,⟨(R u91 Z1586 91),Z5490,(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨Z2587,Z6517,Z2587,Z2587⟩,⟨Z3202,(R Z7168 u71 71),Z3202,Z3202⟩⟩,⟨⟨(R u24 Z1000 24),Z4524,(R u24 Z1000 24),(R u24 Z1000 24)⟩,⟨(R u101 Z1895 101),(R Z5776 u36 36),(R u101 Z1895 101),(R u101 Z1895 101)⟩,⟨(R u37 Z2703 37),(R (R Z6715 u68 68) u70 70),(R u37 Z2703 37),(R u37 Z2703 37)⟩,⟨Z3312,Z7564,Z3312,Z3312⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3645,Z7852,(R u1 Z92 1)⟩,⟨(R u74 Z1353 74),Z5054,(R u74 Z1353 74),(R u74 Z1353 74)⟩,⟨(R u37 Z2291 37),(R Z6014 u68 68),(R u37 Z2291 37),(R u37 Z2291 37)⟩,⟨(R u104 Z2893 104),(R (R Z6891 u70 70) u71 71),(R u104 Z2893 104),(R u104 Z2893 104)⟩⟩,⟨⟨Z619,Z3861,Z619,Z619⟩,⟨Z1512,Z5324,Z1512,Z1512⟩,⟨Z2438,(R Z6157 u71 71),Z2438,Z2438⟩,⟨Z3100,(R Z7058 u71 71),Z3100,Z3100⟩⟩,⟨⟨(R u85 (R u65 Z862 65) 85),Z4296,(R u85 (R u65 Z862 65) 85),(R u85 (R u65 Z862 65) 85)⟩,⟨(R Z1654 u88 88),Z5568,(R Z1654 u88 88),(R Z1654 u88 88)⟩,⟨Z2632,Z6554,Z2632,Z2632⟩,⟨Z3246,Z7358,Z3246,Z3246⟩⟩,⟨⟨(R u85 Z1072 85),(R Z4588 u36 36),(R u85 Z1072 85),(R u85 Z1072 85)⟩,⟨(R u101 Z1995 101),Z5817,(R u101 Z1995 101),(R u101 Z1995 101)⟩,⟨Z2755,(R (R Z6742 u68 68) u71 71),Z2755,Z2755⟩,⟨Z3357,Z7721,Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R (R Z269 u8 8) u38 38),Z3745,(R (R Z269 u8 8) u38 38),(R (R Z269 u8 8) u38 38)⟩,⟨(R u91 Z1391 91),(R Z5092 u36 36),(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨Z2342,(R Z6064 u70 70),Z2342,Z2342⟩,⟨(R u121 Z2938 121),(R Z6931 u70 70),(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨Z691,Z3887,Z691,Z691⟩,⟨Z1532,(R Z5378 u36 36),Z1532,Z1532⟩,⟨(R u57 Z2499 57),Z6290,(R u57 Z2499 57),(R u57 Z2499 57)⟩,⟨(R u121 Z3143 121),(R Z7094 u71 71),(R u121 Z3143 121),(R u121 Z3143 121)⟩⟩,⟨⟨Z918,Z4364,Z918,Z918⟩,⟨Z1754,Z5698,Z1754,Z1754⟩,⟨Z2662,Z6588,Z2662,Z2662⟩,⟨Z3272,Z7395,Z3272,Z3272⟩⟩,⟨⟨Z1115,Z4656,Z1115,Z1115⟩,⟨(R u121 Z2096 121),Z5850,(R u121 Z2096 121),(R u121 Z2096 121)⟩,⟨Z2792,(R Z6795 u68 68),Z2792,Z2792⟩,⟨Z3445,Z7739,Z3445,Z3445⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3568,Z7785,(R u1 Z16 1)⟩,⟨(R u24 Z1212 24),Z4724,(R u24 Z1212 24),(R u24 Z1212 24)⟩,⟨Z2170,(R (R Z5959 u68 68) u71 71),Z2170,Z2170⟩,⟨Z2837,(R Z6844 u68 68),Z2837,Z2837⟩⟩,⟨⟨(R u74 Z500 74),Z3794,(R u74 Z500 74),(R u74 Z500 74)⟩,⟨(R u91 Z1427 91),Z5165,(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨Z2383,(R Z6098 u70 70),Z2383,Z2383⟩,⟨(R u121 Z2974 121),(R Z6996 u70 70),(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩,⟨⟨(R Z749 u16 16),Z4148,(R Z749 u16 16),(R Z749 u16 16)⟩,⟨(R u27 Z1558 27),Z5412,(R u27 Z1558 27),(R u27 Z1558 27)⟩,⟨Z2573,Z6390,Z2573,Z2573⟩,⟨Z3187,(R Z7143 u71 71),Z3187,Z3187⟩⟩,⟨⟨(R u91 Z967 91),Z4468,(R u91 Z967 91),(R u91 Z967 91)⟩,⟨(R u104 Z1845 104),Z5752,(R u104 Z1845 104),(R u104 Z1845 104)⟩,⟨Z2689,Z6689,Z2689,Z2689⟩,⟨Z3296,Z7537,Z3296,Z3296⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3615,Z7839,(R u1 Z38 1)⟩,⟨(R u121 (R u91 Z1296 91) 121),(R Z5013 u36 36),(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,⟨(R u44 Z2230 44),(R Z5994 u68 68),(R u44 Z2230 44),(R u44 Z2230 44)⟩,⟨(R u24 Z2866 24),(R Z6875 u68 68),(R u24 Z2866 24),(R u24 Z2866 24)⟩⟩,⟨⟨(R u91 Z550 91),Z3829,(R u91 Z550 91),(R u91 Z550 91)⟩,⟨Z1496,Z5244,Z1496,Z1496⟩,⟨Z2418,(R Z6135 u71 71),Z2418,Z2418⟩,⟨(R u121 (R u91 Z3040 91) 121),(R Z7027 u70 70),(R u121 (R u91 Z3040 91) 121),(R u121 (R u91 Z3040 91) 121)⟩⟩,⟨⟨(R u80 (R u72 Z817 72) 80),Z4244,(R u80 (R u72 Z817 72) 80),(R u80 (R u72 Z817 72) 80)⟩,⟨(R u91 Z1596 91),Z5503,(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨Z2591,Z6525,Z2591,Z2591⟩,⟨Z3206,(R Z7172 u71 71),Z3206,Z3206⟩⟩,⟨⟨(R u24 Z1006 24),Z4540,(R u24 Z1006 24),(R u24 Z1006 24)⟩,⟨(R u101 Z1901 101),(R Z5785 u36 36),(R u101 Z1901 101),(R u101 Z1901 101)⟩,⟨(R u37 Z2714 37),(R (R Z6722 u68 68) u70 70),(R u37 Z2714 37),(R u37 Z2714 37)⟩,⟨Z3316,Z7692,Z3316,Z3316⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3661,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R u91 Z1378 91),Z5076,(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨(R u101 Z2311 101),(R Z6020 u68 68),(R u101 Z2311 101),(R u101 Z2311 101)⟩,⟨(R u104 Z2902 104),(R (R Z6897 u70 70) u71 71),(R u104 Z2902 104),(R u104 Z2902 104)⟩⟩,⟨⟨Z643,Z3873,Z643,Z643⟩,⟨Z1518,Z5340,Z1518,Z1518⟩,⟨Z2464,(R Z6162 u71 71),Z2464,Z2464⟩,⟨Z3105,(R Z7064 u71 71),Z3105,Z3105⟩⟩,⟨⟨Z883,Z4312,Z883,Z883⟩,⟨(R u37 (R u1 Z1678 1) 37),Z5601,(R u37 (R u1 Z1678 1) 37),(R u37 (R u1 Z1678 1) 37)⟩,⟨Z2644,Z6558,Z2644,Z2644⟩,⟨Z3259,Z7364,Z3259,Z3259⟩⟩,⟨⟨(R u85 (R Z1092 u69 69) 85),Z4604,(R u85 (R Z1092 u69 69) 85),(R u85 (R Z1092 u69 69) 85)⟩,⟨(R u104 (R u72 Z2044 72) 104),Z5822,(R u104 (R u72 Z2044 72) 104),(R u104 (R u72 Z2044 72) 104)⟩,⟨Z2768,(R (R Z6746 u68 68) u71 71),Z2768,Z2768⟩,⟨Z3375,Z7725,Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R Z321 u8 8),Z3750,(R Z321 u8 8),(R Z321 u8 8)⟩,⟨(R u27 Z1395 27),Z5104,(R u27 Z1395 27),(R u27 Z1395 27)⟩,⟨(R Z2351 u38 38),(R Z6078 u70 70),(R Z2351 u38 38),(R Z2351 u38 38)⟩,⟨(R u121 Z2942 121),(R Z6953 u70 70),(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R u80 Z700 80),Z4060,(R u80 Z700 80),(R u80 Z700 80)⟩,⟨Z1536,Z5382,Z1536,Z1536⟩,⟨Z2537,Z6361,Z2537,Z2537⟩,⟨Z3155,(R Z7123 u71 71),Z3155,Z3155⟩⟩,⟨⟨Z924,Z4396,Z924,Z924⟩,⟨Z1762,Z5705,Z1762,Z1762⟩,⟨(R Z2673 u36 36),Z6594,(R Z2673 u36 36),(R Z2673 u36 36)⟩,⟨Z3276,Z7517,Z3276,Z3276⟩⟩,⟨⟨Z1139,Z4667,Z1139,Z1139⟩,⟨(R u121 Z2109 121),Z5862,(R u121 Z2109 121),(R u121 Z2109 121)⟩,⟨(R Z2802 u102 102),(R Z6801 u68 68),(R Z2802 u102 102),(R Z2802 u102 102)⟩,⟨Z3463,Z7756,Z3463,Z3463⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3575,Z7789,(R u65 Z21 65)⟩,⟨(R u24 (R Z1224 u8 8) 24),Z4905,(R u24 (R Z1224 u8 8) 24),(R u24 (R Z1224 u8 8) 24)⟩,⟨Z2181,(R Z5968 u68 68),Z2181,Z2181⟩,⟨Z2850,(R Z6850 u68 68),Z2850,Z2850⟩⟩,⟨⟨(R u74 Z506 74),Z3810,(R u74 Z506 74),(R u74 Z506 74)⟩,⟨Z1446,Z5180,Z1446,Z1446⟩,⟨Z2392,(R Z6113 u71 71),Z2392,Z2392⟩,⟨(R u121 Z2978 121),(R Z7000 u70 70),(R u121 Z2978 121),(R u121 Z2978 121)⟩⟩,⟨⟨(R u80 Z757 80),Z4164,(R u80 Z757 80),(R u80 Z757 80)⟩,⟨(R u27 Z1565 27),Z5416,(R u27 Z1565 27),(R u27 Z1565 27)⟩,⟨Z2579,Z6494,Z2579,Z2579⟩,⟨Z3194,(R Z7160 u71 71),Z3194,Z3194⟩⟩,⟨⟨(R u91 Z977 91),Z4492,(R u91 Z977 91),(R u91 Z977 91)⟩,⟨(R (R Z1868 u68 68) u108 108),(R Z5761 u36 36),(R (R Z1868 u68 68) u108 108),(R (R Z1868 u68 68) u108 108)⟩,⟨Z2693,Z6696,Z2693,Z2693⟩,⟨Z3301,Z7555,Z3301,Z3301⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3632,Z7843,(R u1 Z45 1)⟩,⟨(R Z1331 u10 10),(R Z5020 u36 36),(R Z1331 u10 10),(R Z1331 u10 10)⟩,⟨(R u44 Z2239 44),(R Z6006 u68 68),(R u44 Z2239 44),(R u44 Z2239 44)⟩,⟨(R u24 Z2874 24),(R Z6879 u68 68),(R u24 Z2874 24),(R u24 Z2874 24)⟩⟩,⟨⟨(R u91 Z558 91),Z3837,(R u91 Z558 91),(R u91 Z558 91)⟩,⟨Z1503,Z5303,Z1503,Z1503⟩,⟨Z2427,(R Z6148 u71 71),Z2427,Z2427⟩,⟨(R u44 Z3069 44),(R Z7031 u70 70),(R u44 Z3069 44),(R u44 Z3069 44)⟩⟩,⟨⟨(R u80 (R u72 Z821 72) 80),Z4264,(R u80 (R u72 Z821 72) 80),(R u80 (R u72 Z821 72) 80)⟩,⟨(R u24 Z1615 24),(R Z5532 u36 36),(R u24 Z1615 24),(R u24 Z1615 24)⟩,⟨Z2600,Z6531,Z2600,Z2600⟩,⟨Z3210,Z7317,Z3210,Z3210⟩⟩,⟨⟨Z1030,(R Z4556 u36 36),Z1030,Z1030⟩,⟨(R u37 Z1970 37),Z5793,(R u37 Z1970 37),(R u37 Z1970 37)⟩,⟨(R u101 Z2734 101),(R (R Z6728 u68 68) u70 70),(R u101 Z2734 101),(R u101 Z2734 101)⟩,⟨Z3322,Z7696,Z3322,Z3322⟩⟩⟩,⟨⟨⟨(R Z162 u8 8),Z3668,(R Z162 u8 8),(R Z162 u8 8)⟩,⟨(R u91 Z1382 91),Z5080,(R u91 Z1382 91),(R u91 Z1382 91)⟩,⟨(R u101 Z2320 101),(R Z6024 u68 68),(R u101 Z2320 101),(R u101 Z2320 101)⟩,⟨(R u57 Z2929 57),(R Z6918 u70 70),(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨(R Z666 u69 69),Z3877,(R Z666 u69 69),(R Z666 u69 69)⟩,⟨Z1524,(R Z5353 u36 36),Z1524,Z1524⟩,⟨(R u80 Z2471 80),(R Z6167 u71 71),(R u80 Z2471 80),(R u80 Z2471 80)⟩,⟨(R u57 Z3116 57),(R Z7084 u71 71),(R u57 Z3116 57),(R u57 Z3116 57)⟩⟩,⟨⟨Z901,Z4328,Z901,Z901⟩,⟨(R u101 (R u65 Z1704 65) 101),Z5644,(R u101 (R u65 Z1704 65) 101),(R u101 (R u65 Z1704 65) 101)⟩,⟨Z2648,Z6562,Z2648,Z2648⟩,⟨Z3264,Z7384,Z3264,Z3264⟩⟩,⟨⟨(R u24 Z1106 24),Z4624,(R u24 Z1106 24),(R u24 Z1106 24)⟩,⟨(R u104 Z2054 104),Z5833,(R u104 Z2054 104),(R u104 Z2054 104)⟩,⟨(R Z2777 u38 38),(R Z6769 u68 68),(R Z2777 u38 38),(R Z2777 u38 38)⟩,⟨Z3382,Z7729,Z3382,Z3382⟩⟩⟩,⟨⟨⟨Z406,Z3757,Z406,Z406⟩,⟨(R u27 Z1399 27),Z5134,(R u27 Z1399 27),(R u27 Z1399 27)⟩,⟨Z2361,(R Z6084 u70 70),Z2361,Z2361⟩,⟨Z2946,(R Z6957 u70 70),Z2946,Z2946⟩⟩,⟨⟨Z707,(R Z4084 u36 36),Z707,Z707⟩,⟨Z1541,Z5388,Z1541,Z1541⟩,⟨Z2554,Z6365,Z2554,Z2554⟩,⟨Z3172,(R Z7127 u71 71),Z3172,Z3172⟩⟩,⟨⟨Z929,Z4420,Z929,Z929⟩,⟨(R Z1787 u36 36),Z5721,(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨Z2677,Z6658,Z2677,Z2677⟩,⟨Z3280,Z7521,Z3280,Z3280⟩⟩,⟨⟨(R u24 Z1155 24),Z4676,(R u24 Z1155 24),(R u24 Z1155 24)⟩,⟨(R u44 Z2119 44),Z5871,(R u44 Z2119 44),(R u44 Z2119 44)⟩,⟨Z2806,(R Z6805 u68 68),Z2806,Z2806⟩,⟨Z3491,Z7760,Z3491,Z3491⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3547,Z7765,(R u1 Z6 1)⟩,⟨(R u85 Z1189 85),Z4696,(R u85 Z1189 85),(R u85 Z1189 85)⟩,⟨(R u74 Z2150 74),Z5946,(R u74 Z2150 74),(R u74 Z2150 74)⟩,⟨Z2819,(R Z6835 u68 68),Z2819,Z2819⟩⟩,⟨⟨(R u65 Z450 65),Z3780,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R u27 Z1404 27),Z5144,(R u27 Z1404 27),(R u27 Z1404 27)⟩,⟨Z2374,(R Z6089 u70 70),Z2374,Z2374⟩,⟨(R u57 Z2951 57),(R Z6987 u70 70),(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨Z724,Z4104,Z724,Z724⟩,⟨Z1548,Z5397,Z1548,Z1548⟩,⟨Z2563,Z6381,Z2563,Z2563⟩,⟨Z3178,(R Z7134 u71 71),Z3178,Z3178⟩⟩,⟨⟨Z934,Z4440,Z934,Z934⟩,⟨Z1801,Z5736,Z1801,Z1801⟩,⟨Z2682,Z6666,Z2682,Z2682⟩,⟨Z3289,Z7528,Z3289,Z3289⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3591,Z7794,(R u65 Z27 65)⟩,⟨(R u57 (R u27 Z1258 27) 57),(R Z4942 u36 36),(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,⟨(R Z2220 u108 108),(R Z5985 u68 68),(R Z2220 u108 108),(R Z2220 u108 108)⟩,⟨Z2857,(R Z6855 u68 68),Z2857,Z2857⟩⟩,⟨⟨(R u74 Z511 74),Z3817,(R u74 Z511 74),(R u74 Z511 74)⟩,⟨(R u85 Z1475 85),Z5189,(R u85 Z1475 85),(R u85 Z1475 85)⟩,⟨Z2406,(R Z6128 u71 71),Z2406,Z2406⟩,⟨Z2998,(R Z7007 u70 70),Z2998,Z2998⟩⟩,⟨⟨(R u80 Z809 80),Z4188,(R u80 Z809 80),(R u80 Z809 80)⟩,⟨(R u91 Z1580 91),(R Z5464 u36 36),(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨Z2584,Z6514,Z2584,Z2584⟩,⟨Z3199,(R Z7165 u71 71),Z3199,Z3199⟩⟩,⟨⟨(R u24 Z990 24),Z4512,(R u24 Z990 24),(R u24 Z990 24)⟩,⟨(R u37 Z1885 37),(R Z5772 u36 36),(R u37 Z1885 37),(R u37 Z1885 37)⟩,⟨Z2698,Z6704,Z2698,Z2698⟩,⟨Z3308,Z7561,Z3308,Z3308⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3641,Z7848,(R u1 Z89 1)⟩,⟨(R u74 Z1350 74),Z5033,(R u74 Z1350 74),(R u74 Z1350 74)⟩,⟨Z2276,(R Z6011 u68 68),Z2276,Z2276⟩,⟨(R u104 Z2888 104),(R (R Z6885 u70 70) u71 71),(R u104 Z2888 104),(R u104 Z2888 104)⟩⟩,⟨⟨(R u80 (R u74 Z592 74) 80),Z3858,(R u80 (R u74 Z592 74) 80),(R u80 (R u74 Z592 74) 80)⟩,⟨Z1509,Z5320,Z1509,Z1509⟩,⟨Z2433,(R Z6154 u71 71),Z2433,Z2433⟩,⟨Z3093,(R Z7036 u70 70),Z3093,Z3093⟩⟩,⟨⟨(R u1 Z833 1),Z4284,(R u1 Z833 1),(R u1 Z833 1)⟩,⟨(R u80 Z1644 80),(R Z5547 u36 36),(R u80 Z1644 80),(R u80 Z1644 80)⟩,⟨Z2626,Z6550,Z2626,Z2626⟩,⟨Z3239,Z7351,Z3239,Z3239⟩⟩,⟨⟨(R (R Z1041 u68 68) u88 88),(R Z4576 u36 36),(R (R Z1041 u68 68) u88 88),(R (R Z1041 u68 68) u88 88)⟩,⟨(R u104 (R u101 Z1985 101) 104),Z5812,(R u104 (R u101 Z1985 101) 104),(R u104 (R u101 Z1985 101) 104)⟩,⟨(R u101 (R u85 Z2745 85) 101),(R (R Z6737 u68 68) u71 71),(R u101 (R u85 Z2745 85) 101),(R u101 (R u85 Z2745 85) 101)⟩,⟨Z3351,Z7718,Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u37 (R u1 Z201 1) 37),Z3729,(R u37 (R u1 Z201 1) 37),(R u37 (R u1 Z201 1) 37)⟩,⟨(R u91 Z1388 91),Z5085,(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨Z2333,(R (R Z6032 u70 70) u71 71),Z2333,Z2333⟩,⟨(R u121 Z2934 121),(R Z6928 u70 70),(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨Z679,Z3883,Z679,Z679⟩,⟨Z1529,(R Z5374 u36 36),Z1529,Z1529⟩,⟨Z2488,Z6258,Z2488,Z2488⟩,⟨(R u121 Z3137 121),(R Z7091 u71 71),(R u121 Z3137 121),(R u121 Z3137 121)⟩⟩,⟨⟨Z908,Z4352,Z908,Z908⟩,⟨(R Z1737 u38 38),(R Z5671 u36 36),(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨Z2656,Z6578,Z2656,Z2656⟩,⟨Z3269,Z7392,Z3269,Z3269⟩⟩,⟨⟨(R u24 Z1111 24),Z4644,(R u24 Z1111 24),(R u24 Z1111 24)⟩,⟨(R u57 Z2067 57),Z5847,(R u57 Z2067 57),(R u57 Z2067 57)⟩,⟨Z2784,(R Z6776 u68 68),Z2784,Z2784⟩,⟨Z3390,Z7736,Z3390,Z3390⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3563,Z7782,(R u1 Z10 1)⟩,⟨(R u24 Z1206 24),Z4712,(R u24 Z1206 24),(R u24 Z1206 24)⟩,⟨(R u74 Z2162 74),(R (R Z5956 u68 68) u70 70),(R u74 Z2162 74),(R u74 Z2162 74)⟩,⟨Z2830,(R Z6839 u68 68),Z2830,Z2830⟩⟩,⟨⟨(R u74 Z497 74),Z3787,(R u74 Z497 74),(R u74 Z497 74)⟩,⟨(R u91 Z1424 91),(R Z5154 u36 36),(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨(R Z2380 u102 102),(R Z6094 u70 70),(R Z2380 u102 102),(R Z2380 u102 102)⟩,⟨(R u57 Z2955 57),(R Z6991 u70 70),(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨Z742,Z4128,Z742,Z742⟩,⟨Z1552,Z5401,Z1552,Z1552⟩,⟨Z2568,Z6387,Z2568,Z2568⟩,⟨Z3183,(R Z7140 u71 71),Z3183,Z3183⟩⟩,⟨⟨(R u27 Z945 27),Z4456,(R u27 Z945 27),(R u27 Z945 27)⟩,⟨Z1814,Z5749,Z1814,Z1814⟩,⟨Z2686,Z6678,Z2686,Z2686⟩,⟨Z3293,Z7534,Z3293,Z3293⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3603,Z7835,(R (R u65 Z34 65) u69 69)⟩,⟨(R u121 (R u91 Z1284 91) 121),Z4989,(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,⟨(R u44 Z2226 44),(R Z5991 u68 68),(R u44 Z2226 44),(R u44 Z2226 44)⟩,⟨Z2861,(R Z6872 u68 68),Z2861,Z2861⟩⟩,⟨⟨(R u27 Z531 27),Z3824,(R u27 Z531 27),(R u27 Z531 27)⟩,⟨Z1483,Z5203,Z1483,Z1483⟩,⟨Z2412,(R Z6132 u71 71),Z2412,Z2412⟩,⟨(R u57 (R u27 Z3015 27) 57),(R Z7024 u70 70),(R u57 (R u27 Z3015 27) 57),(R u57 (R u27 Z3015 27) 57)⟩⟩,⟨⟨(R u80 Z813 80),Z4224,(R u80 Z813 80),(R u80 Z813 80)⟩,⟨(R u91 Z1590 91),Z5491,(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨Z2588,Z6518,Z2588,Z2588⟩,⟨Z3203,(R Z7169 u71 71),Z3203,Z3203⟩⟩,⟨⟨(R u24 Z1001 24),Z4528,(R u24 Z1001 24),(R u24 Z1001 24)⟩,⟨(R u101 Z1896 101),(R Z5779 u36 36),(R u101 Z1896 101),(R u101 Z1896 101)⟩,⟨(R u37 Z2706 37),(R (R Z6717 u68 68) u70 70),(R u37 Z2706 37),(R u37 Z2706 37)⟩,⟨Z3313,Z7565,Z3313,Z3313⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3647,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z1355,Z5064,Z1355,Z1355⟩,⟨(R u101 Z2304 101),(R Z6015 u68 68),(R u101 Z2304 101),(R u101 Z2304 101)⟩,⟨Z2896,(R (R Z6892 u70 70) u71 71),Z2896,Z2896⟩⟩,⟨⟨Z621,Z3862,Z621,Z621⟩,⟨Z1513,Z5325,Z1513,Z1513⟩,⟨(R u44 Z2441 44),(R Z6158 u71 71),(R u44 Z2441 44),(R u44 Z2441 44)⟩,⟨(R Z3101 u108 108),(R Z7059 u71 71),(R Z3101 u108 108),(R Z3101 u108 108)⟩⟩,⟨⟨(R u65 Z866 65),Z4300,(R u65 Z866 65),(R u65 Z866 65)⟩,⟨(R u37 (R u1 Z1666 1) 37),Z5591,(R u37 (R u1 Z1666 1) 37),(R u37 (R u1 Z1666 1) 37)⟩,⟨Z2639,Z6555,Z2639,Z2639⟩,⟨Z3251,Z7359,Z3251,Z3251⟩⟩,⟨⟨(R u85 Z1073 85),Z4592,(R u85 Z1073 85),(R u85 Z1073 85)⟩,⟨(R u101 Z1996 101),Z5819,(R u101 Z1996 101),(R u101 Z1996 101)⟩,⟨Z2758,(R (R Z6743 u68 68) u71 71),Z2758,Z2758⟩,⟨Z3359,Z7722,Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R (R Z270 u8 8) u38 38),Z3746,(R (R Z270 u8 8) u38 38),(R (R Z270 u8 8) u38 38)⟩,⟨(R u91 Z1392 91),Z5094,(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨Z2345,(R Z6066 u70 70),Z2345,Z2345⟩,⟨(R u121 Z2939 121),(R Z6948 u70 70),(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨(R (R Z692 u10 10) u16 16),Z3890,(R (R Z692 u10 10) u16 16),(R (R Z692 u10 10) u16 16)⟩,⟨Z1533,(R Z5379 u36 36),Z1533,Z1533⟩,⟨(R u121 Z2516 121),Z6292,(R u121 Z2516 121),(R u121 Z2516 121)⟩,⟨(R u121 Z3144 121),(R Z7118 u71 71),(R u121 Z3144 121),(R u121 Z3144 121)⟩⟩,⟨⟨Z920,Z4368,Z920,Z920⟩,⟨(R Z1759 u102 102),Z5699,(R Z1759 u102 102),(R Z1759 u102 102)⟩,⟨Z2665,Z6589,Z2665,Z2665⟩,⟨Z3273,Z7396,Z3273,Z3273⟩⟩,⟨⟨(R u85 Z1126 85),Z4659,(R u85 Z1126 85),(R u85 Z1126 85)⟩,⟨(R u121 Z2100 121),Z5851,(R u121 Z2100 121),(R u121 Z2100 121)⟩,⟨Z2794,(R Z6796 u68 68),Z2794,Z2794⟩,⟨Z3454,Z7740,Z3454,Z3454⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3570,Z7786,(R u1 Z17 1)⟩,⟨(R u24 Z1214 24),Z4728,(R u24 Z1214 24),(R u24 Z1214 24)⟩,⟨(R u44 Z2172 44),(R (R Z5960 u68 68) u71 71),(R u44 Z2172 44),(R u44 Z2172 44)⟩,⟨Z2839,(R Z6845 u68 68),Z2839,Z2839⟩⟩,⟨⟨(R u74 Z501 74),Z3795,(R u74 Z501 74),(R u74 Z501 74)⟩,⟨(R u91 Z1428 91),Z5174,(R u91 Z1428 91),(R u91 Z1428 91)⟩,⟨Z2386,(R Z6100 u70 70),Z2386,Z2386⟩,⟨(R u121 Z2975 121),(R Z6997 u70 70),(R u121 Z2975 121),(R u121 Z2975 121)⟩⟩,⟨⟨(R u80 Z751 80),(R Z4152 u36 36),(R u80 Z751 80),(R u80 Z751 80)⟩,⟨(R u27 Z1559 27),Z5413,(R u27 Z1559 27),(R u27 Z1559 27)⟩,⟨Z2574,Z6392,Z2574,Z2574⟩,⟨Z3188,(R Z7144 u71 71),Z3188,Z3188⟩⟩,⟨⟨(R u91 Z970 91),Z4472,(R u91 Z970 91),(R u91 Z970 91)⟩,⟨Z1847,(R Z5754 u36 36),Z1847,Z1847⟩,⟨Z2690,Z6690,Z2690,Z2690⟩,⟨Z3297,Z7552,Z3297,Z3297⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3616,Z7840,(R u1 Z39 1)⟩,⟨Z1307,(R Z5014 u36 36),Z1307,Z1307⟩,⟨(R u44 Z2233 44),(R Z5995 u68 68),(R u44 Z2233 44),(R u44 Z2233 44)⟩,⟨(R u24 Z2868 24),(R Z6876 u68 68),(R u24 Z2868 24),(R u24 Z2868 24)⟩⟩,⟨⟨(R u91 Z554 91),Z3830,(R u91 Z554 91),(R u91 Z554 91)⟩,⟨Z1500,(R Z5270 u36 36),Z1500,Z1500⟩,⟨Z2420,(R Z6136 u71 71),Z2420,Z2420⟩,⟨(R u121 (R u91 Z3041 91) 121),(R Z7028 u70 70),(R u121 (R u91 Z3041 91) 121),(R u121 (R u91 Z3041 91) 121)⟩⟩,⟨⟨(R u80 (R u72 Z818 72) 80),Z4248,(R u80 (R u72 Z818 72) 80),(R u80 (R u72 Z818 72) 80)⟩,⟨(R u91 Z1597 91),Z5505,(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨Z2592,Z6526,Z2592,Z2592⟩,⟨Z3207,Z7310,Z3207,Z3207⟩⟩,⟨⟨(R u24 Z1007 24),Z4544,(R u24 Z1007 24),(R u24 Z1007 24)⟩,⟨(R (R u101 (R Z1904 u69 69) 101) u102 102),(R Z5786 u36 36),(R (R u101 (R Z1904 u69 69) 101) u102 102),(R (R u101 (R Z1904 u69 69) 101) u102 102)⟩,⟨(R Z2722 u21 21),(R (R Z6725 u68 68) u70 70),(R Z2722 u21 21),(R Z2722 u21 21)⟩,⟨Z3317,Z7693,Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3663,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u91 Z1379 91),Z5077,(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨(R u101 Z2313 101),(R Z6021 u68 68),(R u101 Z2313 101),(R u101 Z2313 101)⟩,⟨(R Z2907 u88 88),(R (R Z6898 u70 70) u71 71),(R Z2907 u88 88),(R Z2907 u88 88)⟩⟩,⟨⟨Z644,Z3874,Z644,Z644⟩,⟨Z1519,Z5348,Z1519,Z1519⟩,⟨(R u80 Z2465 80),(R Z6164 u71 71),(R u80 Z2465 80),(R u80 Z2465 80)⟩,⟨(R u57 Z3106 57),(R Z7065 u71 71),(R u57 Z3106 57),(R u57 Z3106 57)⟩⟩,⟨⟨Z894,Z4316,Z894,Z894⟩,⟨(R u101 (R u65 Z1692 65) 101),Z5604,(R u101 (R u65 Z1692 65) 101),(R u101 (R u65 Z1692 65) 101)⟩,⟨Z2645,Z6559,Z2645,Z2645⟩,⟨Z3260,Z7366,Z3260,Z3260⟩⟩,⟨⟨(R u85 (R Z1093 u69 69) 85),Z4608,(R u85 (R Z1093 u69 69) 85),(R u85 (R Z1093 u69 69) 85)⟩,⟨(R u104 Z2045 104),Z5824,(R u104 Z2045 104),(R u104 Z2045 104)⟩,⟨Z2771,(R (R Z6747 u68 68) u71 71),Z2771,Z2771⟩,⟨Z3376,Z7726,Z3376,Z3376⟩⟩⟩,⟨⟨⟨(R Z322 u8 8),Z3752,(R Z322 u8 8),(R Z322 u8 8)⟩,⟨(R u27 Z1396 27),Z5111,(R u27 Z1396 27),(R u27 Z1396 27)⟩,⟨(R Z2353 u38 38),(R Z6079 u70 70),(R Z2353 u38 38),(R Z2353 u38 38)⟩,⟨(R u121 Z2943 121),(R Z6954 u70 70),(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R u80 Z701 80),Z4064,(R u80 Z701 80),(R u80 Z701 80)⟩,⟨Z1537,Z5383,Z1537,Z1537⟩,⟨Z2541,Z6362,Z2541,Z2541⟩,⟨Z3158,(R Z7124 u71 71),Z3158,Z3158⟩⟩,⟨⟨Z925,Z4408,Z925,Z925⟩,⟨(R Z1763 u102 102),(R Z5708 u36 36),(R Z1763 u102 102),(R Z1763 u102 102)⟩,⟨Z2674,Z6596,Z2674,Z2674⟩,⟨Z3277,Z7518,Z3277,Z3277⟩⟩,⟨⟨(R (R Z1147 u70 70) u88 88),Z4668,(R (R Z1147 u70 70) u88 88),(R (R Z1147 u70 70) u88 88)⟩,⟨Z2112,Z5866,Z2112,Z2112⟩,⟨(R Z2803 u102 102),(R Z6802 u68 68),(R Z2803 u102 102),(R Z2803 u102 102)⟩,⟨Z3465,Z7757,Z3465,Z3465⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3577,Z7790,(R u65 Z22 65)⟩,⟨(R u24 (R Z1225 u8 8) 24),Z4917,(R u24 (R Z1225 u8 8) 24),(R u24 (R Z1225 u8 8) 24)⟩,⟨Z2207,(R Z5973 u68 68),Z2207,Z2207⟩,⟨Z2853,(R Z6851 u68 68),Z2853,Z2853⟩⟩,⟨⟨(R u74 Z507 74),Z3811,(R u74 Z507 74),(R u74 Z507 74)⟩,⟨Z1447,Z5183,Z1447,Z1447⟩,⟨Z2398,(R Z6114 u71 71),Z2398,Z2398⟩,⟨(R u121 Z2979 121),(R Z7003 u70 70),(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨(R u80 Z760 80),Z4168,(R u80 Z760 80),(R u80 Z760 80)⟩,⟨(R u27 Z1566 27),Z5417,(R u27 Z1566 27),(R u27 Z1566 27)⟩,⟨Z2580,Z6496,Z2580,Z2580⟩,⟨Z3195,(R Z7161 u71 71),Z3195,Z3195⟩⟩,⟨⟨(R u91 Z979 91),Z4496,(R u91 Z979 91),(R u91 Z979 91)⟩,⟨(R u37 Z1878 37),(R Z5765 u36 36),(R u37 Z1878 37),(R u37 Z1878 37)⟩,⟨Z2694,Z6698,Z2694,Z2694⟩,⟨Z3302,Z7556,Z3302,Z3302⟩⟩⟩,⟨⟨⟨(R u74 (R u65 Z69 65) 74),Z3633,Z7844,(R u74 (R u65 Z69 65) 74)⟩,⟨Z1344,Z5021,Z1344,Z1344⟩,⟨(R u44 Z2242 44),(R Z6007 u68 68),(R u44 Z2242 44),(R u44 Z2242 44)⟩,⟨(R u24 Z2877 24),(R Z6880 u68 68),(R u24 Z2877 24),(R u24 Z2877 24)⟩⟩,⟨⟨Z560,Z3839,Z560,Z560⟩,⟨Z1504,Z5304,Z1504,Z1504⟩,⟨Z2429,(R Z6150 u71 71),Z2429,Z2429⟩,⟨(R u44 Z3072 44),(R Z7032 u70 70),(R u44 Z3072 44),(R u44 Z3072 44)⟩⟩,⟨⟨(R u80 Z822 80),Z4268,(R u80 Z822 80),(R u80 Z822 80)⟩,⟨(R u24 Z1621 24),Z5540,(R u24 Z1621 24),(R u24 Z1621 24)⟩,⟨Z2616,Z6532,Z2616,Z2616⟩,⟨Z3211,Z7318,Z3211,Z3211⟩⟩,⟨⟨(R (R Z1036 u68 68) u88 88),(R Z4560 u36 36),(R (R Z1036 u68 68) u88 88),(R (R Z1036 u68 68) u88 88)⟩,⟨(R u37 Z1971 37),Z5797,(R u37 Z1971 37),(R u37 Z1971 37)⟩,⟨(R u101 (R u85 Z2736 85) 101),(R (R Z6729 u68 68) u70 70),(R u101 (R u85 Z2736 85) 101),(R u101 (R u85 Z2736 85) 101)⟩,⟨Z3326,Z7700,Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R (R Z163 u8 8) u36 36),Z3670,(R (R Z163 u8 8) u36 36),(R (R Z163 u8 8) u36 36)⟩,⟨(R u91 Z1383 91),Z5081,(R u91 Z1383 91),(R u91 Z1383 91)⟩,⟨(R u101 Z2322 101),(R Z6025 u68 68),(R u101 Z2322 101),(R u101 Z2322 101)⟩,⟨(R u121 Z2930 121),(R Z6921 u70 70),(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨(R Z668 u69 69),Z3879,(R Z668 u69 69),(R Z668 u69 69)⟩,⟨Z1525,Z5358,Z1525,Z1525⟩,⟨(R u104 Z2475 104),(R Z6168 u71 71),(R u104 Z2475 104),(R u104 Z2475 104)⟩,⟨(R u57 Z3117 57),(R Z7085 u71 71),(R u57 Z3117 57),(R u57 Z3117 57)⟩⟩,⟨⟨Z904,(R Z4332 u36 36),Z904,Z904⟩,⟨Z1712,Z5647,Z1712,Z1712⟩,⟨Z2649,Z6563,Z2649,Z2649⟩,⟨Z3265,Z7385,Z3265,Z3265⟩⟩,⟨⟨(R u24 Z1107 24),Z4628,(R u24 Z1107 24),(R u24 Z1107 24)⟩,⟨(R u104 (R u72 Z2055 72) 104),Z5835,(R u104 (R u72 Z2055 72) 104),(R u104 (R u72 Z2055 72) 104)⟩,⟨(R Z2778 u38 38),(R Z6770 u68 68),(R Z2778 u38 38),(R Z2778 u38 38)⟩,⟨Z3384,Z7730,Z3384,Z3384⟩⟩⟩,⟨⟨⟨(R u74 (R u65 Z434 65) 74),Z3763,(R u74 (R u65 Z434 65) 74),(R u74 (R u65 Z434 65) 74)⟩,⟨(R u27 Z1400 27),Z5135,(R u27 Z1400 27),(R u27 Z1400 27)⟩,⟨Z2365,(R Z6085 u70 70),Z2365,Z2365⟩,⟨(R u57 Z2947 57),(R Z6958 u70 70),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u80 (R u74 Z709 74) 80),Z4088,(R u80 (R u74 Z709 74) 80),(R u80 (R u74 Z709 74) 80)⟩,⟨Z1543,Z5390,Z1543,Z1543⟩,⟨Z2557,Z6377,Z2557,Z2557⟩,⟨Z3173,(R Z7128 u71 71),Z3173,Z3173⟩⟩,⟨⟨Z930,Z4424,Z930,Z930⟩,⟨(R Z1788 u36 36),Z5723,(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨Z2678,Z6660,Z2678,Z2678⟩,⟨Z3281,Z7522,Z3281,Z3281⟩⟩,⟨⟨(R u24 Z1156 24),Z4680,(R u24 Z1156 24),(R u24 Z1156 24)⟩,⟨(R u44 Z2128 44),Z5872,(R u44 Z2128 44),(R u44 Z2128 44)⟩,⟨Z2811,(R Z6829 u68 68),Z2811,Z2811⟩,⟨Z3495,Z7761,Z3495,Z3495⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p41308 ok41308)
