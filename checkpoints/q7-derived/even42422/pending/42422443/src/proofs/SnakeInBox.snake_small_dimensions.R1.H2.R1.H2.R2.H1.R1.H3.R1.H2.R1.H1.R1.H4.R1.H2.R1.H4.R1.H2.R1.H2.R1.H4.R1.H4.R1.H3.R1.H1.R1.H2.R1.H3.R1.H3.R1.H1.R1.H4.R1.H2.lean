import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H2_R1_H3_R1_H3_R1_H1_R1_H4_R1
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
private def s22259 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 8265006121918684200988) (lf 57349) (lf 57349)) (node (lf 11745419427) (lf 8191093033839028895752) (lf 11745419427) (lf 11745419427)) (node (lf 16443482325) (lf 8191201138921783656490) (lf 16443482325) (lf 16443482325)) (lf 116061638510494949099438144)) (node (node (lf 11745353863) (lf 9298167911833444024360) (lf 11745353863) (lf 11745353863)) (node (lf 12819243183) (lf 7305649320498383061004) (lf 12819243183) (lf 12819243183)) (lf 140202833862815) (lf 3391797)) (node (node (lf 720660063086346376) (lf 9372063014101892137072) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 1531963) (lf 8191201126827155750932) (lf 1531963) (lf 1531963)) (lf 8121016393) (lf 126454307012636)) (node (node (lf 10805829787) (lf 98417699913770) (lf 10805829787) (lf 10805829787)) (node (lf 141300197744829) (lf 8117333092335960277024) (lf 141300197744829) (lf 141300197744829)) (lf 16712114357) (lf 136354743648356))) (node (node (node (lf 1409392645) (lf 9150620974244193681436) (lf 1409392645) (lf 1409392645)) (node (lf 792726454291169416) (lf 8191201120230085984264) (lf 792726454291169416) (lf 792726454291169416)) (node (lf 53332287348761) (lf 7674737344151785357360) (lf 53332287348761) (lf 53332287348761)) (lf 3162371)) (node (node (lf 46732801122323) (lf 8855337969871575646252) (lf 46732801122323) (lf 46732801122323)) (node (lf 106114751766697) (lf 8117360102938608271372) (lf 106114751766697) (lf 106114751766697)) (lf 53332555800657) (lf 3244369)) (node (node (lf 837756402579759250) (lf 806225706555179020) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 33539064504365) (lf 720660608680460314) (lf 33539064504365) (lf 33539064504365)) (lf 16980418733) (lf 117659019165736)) (node (node (lf 10625756967207516209176) (lf 108863664357446) (lf 10625756967207516209176) (lf 10625756967207516209176)) (node (lf 15302557828) (lf 8117459193125526880288) (lf 15302557828) (lf 15302557828)) (lf 17181909176) (lf 7379454317788934766616))) (node (node (node (lf 4764803079) (lf 7084360464600666636328) (lf 4764803079) (lf 4764803079)) (node (lf 26941055131685) (lf 6272559594774731063308) (lf 26941055131685) (lf 26941055131685)) (node (lf 2056415) (lf 936852082492309564) (lf 2056415) (lf 2056415)) (lf 3244301)) (node (node (lf 99516071190661) (lf 9298239982621621616704) (lf 99516071190661) (lf 99516071190661)) (node (lf 134702322458773) (lf 8191291194421656813580) (lf 134702322458773) (lf 134702322458773)) (lf 141302345375905) (lf 3228009)) (node (node (lf 51129505521677) (lf 806232304161914900) (lf 51129505521677) (lf 51129505521677)) (node (lf 139100906021037) (lf 7674638252865355120666) (lf 139100906021037) (lf 139100906021037)) (lf 8657969233) (lf 102266661453876)) (node (node (lf 1335331) (lf 8117197971152999383048) (lf 1335331) (lf 1335331)) (node (lf 48933166964745) (lf 8117333094534983532580) (lf 48933166964745) (lf 48933166964745)) (lf 17249050869) (lf 9150548914451132366872))) (node (node (node (lf 9740205152083657170948) (lf 7896107275837910876200) (lf 9740205152083657170948) (lf 9740205152083657170948)) (node (lf 103915728511141) (lf 8117261023746805940236) (lf 103915728511141) (lf 103915728511141)) (node (lf 16980353181) (lf 990906273405534288) (lf 16980353181) (lf 16980353181)) (lf 3277089)) (node (node (lf 14429708439) (lf 9150548947436481200212) (lf 14429708439) (lf 14429708439)) (node (lf 1368215) (lf 7674566191972782178324) (lf 1368215) (lf 1368215)) (lf 15369789605) (lf 105563317338136)) (node (node (lf 121506840682645) (lf 846775146974248992) (lf 121506840682645) (lf 121506840682645)) (node (lf 12953575599) (lf 8117504225823265783834) (lf 12953575599) (lf 12953575599)) (lf 2007267) (lf 138551351017536)) (node (node (lf 125906229436579) (lf 8117261021547782684680) (lf 125906229436579) (lf 125906229436579)) (node (lf 132506252353737) (lf 8117504231320823922724) (lf 132506252353737) (lf 132506252353737)) (lf 70927023841393) (lf 8486258964412544385052)))) (node (node (node (node (lf 1161947396767268868) (lf 9298023790048298139676) (lf 1161947396767268868) (lf 1161947396767268868)) (node (lf 15503515783) (lf 8117333079141820743688) (lf 15503515783) (lf 15503515783)) (node (lf 1761367) (lf 8117459198623085019178) (lf 1761367) (lf 1761367)) (lf 141304359002305)) (node (node (lf 1425566) (lf 9150611973642008690728) (lf 1425566) (lf 1425566)) (node (lf 1433771) (lf 8191093036038052151308) (lf 1433771) (lf 1433771)) (lf 1144037465621446814) (lf 3350935)) (node (node (lf 828750302635262088) (lf 806225706286743560) (lf 828750302635262088) (lf 828750302635262088)) (node (lf 103916399583387) (lf 936830092259754004) (lf 103916399583387) (lf 103916399583387)) (lf 7584129097) (lf 105563719991326)) (node (node (lf 12819112095) (lf 936847140595564592) (lf 12819112095) (lf 12819112095)) (node (lf 141300197630113) (lf 792721501253402656) (lf 141300197630113) (lf 141300197630113)) (lf 16443547861) (lf 138554572243056))) (node (node (node (lf 10000343173) (lf 8855446048566051340318) (lf 10000343173) (lf 10000343173)) (node (lf 1400875) (lf 8117459179931387346952) (lf 1400875) (lf 1400875)) (node (lf 53332287332377) (lf 8117504237917893689392) (lf 53332287332377) (lf 53332287332377)) (lf 3260675)) (node (node (lf 46732801187861) (lf 9150548925446248644652) (lf 46732801187861) (lf 46732801187861)) (node (lf 434227) (lf 7674692288364302270476) (lf 434227) (lf 434227)) (lf 53332555735073) (lf 3178841)) (node (node (lf 33537319477275) (lf 806237801183264780) (lf 33537319477275) (lf 33537319477275)) (node (lf 68723570860061) (lf 6493992588950267789338) (lf 68723570860061) (lf 68723570860061)) (lf 16913301676) (lf 131952670539816)) (node (node (lf 106113677910169) (lf 999913478498795600) (lf 106113677910169) (lf 106113677910169)) (node (lf 1468229558448218118) (lf 8117504229121800667168) (lf 1468229558448218118) (lf 1468229558448218118)) (lf 16980598971) (lf 7822194189957278826520))) (node (node (node (lf 13355786375) (lf 7084387486198430908456) (lf 13355786375) (lf 13355786375)) (node (lf 24741897609229) (lf 7674512144379207122956) (lf 24741897609229) (lf 24741897609229)) (node (lf 1126021967398977690) (lf 990895278289256508) (lf 1126021967398977690) (lf 1126021967398977690)) (lf 3195157)) (node (node (lf 7822122132367603810436) (lf 9372081002112122585152) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 9002839869819446395028) (lf 1152998479011446796) (lf 9002839869819446395028) (lf 9002839869819446395028)) (lf 9445746397716005126304) (lf 3252619)) (node (node (lf 51131384569877) (lf 846775146168942612) (lf 51131384569877) (lf 51131384569877)) (node (lf 106115557073053) (lf 9445525683944693301274) (lf 106115557073053) (lf 106115557073053)) (lf 1657395039200477232) (lf 105565599039546)) (node (node (lf 15235063971) (lf 6051198663690790535176) (lf 15235063971) (lf 15235063971)) (node (lf 5436416009) (lf 792723700276658212) (lf 5436416009) (lf 5436416009)) (lf 16980549853) (lf 9150666008041444212760))) (node (node (node (lf 900803497552822404) (lf 8855337967672552390696) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 11879686285) (lf 6272613637970259607564) (lf 11879686285) (lf 11879686285)) (node (lf 1135030266232471708) (lf 9445723872015111913552) (lf 1135030266232471708) (lf 1135030266232471708)) (lf 3227941)) (node (node (lf 18143619751945) (lf 9150621006130030886998) (lf 18143619751945) (lf 18143619751945)) (node (lf 8120705081) (lf 8117306064141126238228) (lf 8120705081) (lf 8120705081)) (lf 16443547813) (lf 123155503644696)) (node (node (lf 103914386137229) (lf 990890335050367008) (lf 103914386137229) (lf 103914386137229)) (node (lf 12819325087) (lf 8191345245313766752282) (lf 12819325087) (lf 12819325087)) (lf 2056403) (lf 123159530176596)) (node (node (lf 125906229469349) (lf 6493974564656153624584) (lf 125906229469349) (lf 125906229469349)) (node (lf 16107962577) (lf 8191345250811324891172) (lf 16107962577) (lf 16107962577)) (lf 70927023808577) (lf 6862963500321660567580)))) (node (node (node (node (lf 1204359) (lf 8265105201110486532124) (lf 1204359) (lf 1204359)) (node (lf 2751766537) (lf 7674638242969750470664) (lf 2751766537) (lf 2751766537)) (node (lf 122060220809366) (lf 990885382684606506) (lf 122060220809366) (lf 122060220809366)) (lf 141304224751809)) (node (node (lf 1812111379) (lf 9298275998224501112872) (lf 1812111379) (lf 1812111379)) (node (lf 62126769446959) (lf 7305676342096147333132) (lf 62126769446959) (lf 62126769446959)) (lf 70925010329693) (lf 3162439)) (node (node (lf 1270046982769180699) (lf 806237800914829320) (lf 1270046982769180699) (lf 1270046982769180699)) (node (lf 9224227824150620029082) (lf 8191345242015231868948) (lf 9224227824150620029082) (lf 9224227824150620029082)) (lf 6778593321) (lf 139648580960286)) (node (node (lf 14966579355) (lf 1153019922709741616) (lf 14966579355) (lf 14966579355)) (node (lf 9445602264933327044768) (lf 7305757417884556427296) (lf 9445602264933327044768) (lf 9445602264933327044768)) (lf 991351) (lf 139654889193596))) (node (node (node (lf 11074117765) (lf 6862963506918730334248) (lf 11074117765) (lf 11074117765)) (node (lf 1342104577746755618) (lf 9445669789237164769288) (lf 1342104577746755618) (lf 1342104577746755618)) (node (lf 103972048137830297584173128) (lf 1153018270220746800) (lf 103972048137830297584173128) (lf 103972048137830297584173128)) (lf 3178761)) (node (node (lf 83418980840616371656237060) (lf 8855301948771138011194) (lf 83418980840616371656237060) (lf 83418980840616371656237060)) (node (lf 1466515) (lf 9445579719443640451084) (lf 1466515) (lf 1466515)) (lf 70925010280481) (lf 3195229)) (node (node (lf 51129237069845) (lf 936825693676134412) (lf 51129237069845) (lf 51129237069845)) (node (lf 35738221912093) (lf 8117306067439661121562) (lf 35738221912093) (lf 35738221912093)) (lf 17114734767) (lf 102266124582956)) (node (node (lf 123705863938201) (lf 5903588682303826657288) (lf 123705863938201) (lf 123705863938201)) (node (lf 117661167575174) (lf 999887084515426336) (lf 117661167575174) (lf 117661167575174)) (lf 2072701) (lf 7822284261949826400280))) (node (node (node (lf 13355901063) (lf 9297996775047603634216) (lf 13355901063) (lf 13355901063)) (node (lf 33538393350157) (lf 9445399575458545303564) (lf 33538393350157) (lf 33538393350157)) (node (lf 68725987057693) (lf 9445723861019995635772) (lf 68725987057693) (lf 68725987057693)) (lf 3195163)) (node (node (lf 7822230220957885309060) (lf 9150548940839411433544) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 1564857) (lf 5903651739295679725588) (lf 1564857) (lf 1564857)) (lf 15369789603) (lf 3391869)) (node (node (lf 103914654638235) (lf 806232304564568090) (lf 103914654638235) (lf 103914654638235)) (node (lf 139100905971885) (lf 8117414153830718210074) (lf 139100905971885) (lf 139100905971885)) (lf 17248952529) (lf 138550948364346)) (node (node (lf 1351717) (lf 8117233999950018412552) (lf 1351717) (lf 1351717)) (node (lf 114912455614601) (lf 7305757420083579682852) (lf 114912455614601) (lf 114912455614601)) (lf 2089087) (lf 8855148809891132719132))) (node (node (node (lf 900812294652502148) (lf 8265096200508301541416) (lf 900812294652502148) (lf 900812294652502148)) (node (lf 12684992653) (lf 7674566187574735667212) (lf 12684992653) (lf 12684992653)) (node (lf 69825498701855) (lf 1153043558988234840) (lf 69825498701855) (lf 69825498701855)) (lf 3244331)) (node (node (lf 48932092846089) (lf 9298276029010826690656) (lf 48932092846089) (lf 48932092846089)) (node (lf 16711622837) (lf 6936768486617095995412) (lf 16711622837) (lf 16711622837)) (lf 15503777959) (lf 92369446043676)) (node (node (lf 6936696433977169445004) (lf 806241101328810020) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 17114325151) (lf 6936714450018637217824) (lf 17114325151) (lf 17114325151)) (lf 1728691) (lf 131955757547606)) (node (node (lf 6641602578041397330052) (lf 8191075019440519381000) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 14295916691) (lf 792726998811541546) (lf 14295916691) (lf 14295916691)) (lf 70926889590897) (lf 6862999529118679597084)))) (node (node (node (node (lf 1089541) (lf 9371954881531346681884) (lf 1089541) (lf 1089541)) (node (lf 101716168319113) (lf 9445525674049088651272) (lf 101716168319113) (lf 101716168319113)) (node (lf 53332287348821) (lf 846773492874969136) (lf 53332287348821) (lf 53332287348821)) (lf 9482770506747171700960)) (node (node (lf 14161191059) (lf 7084387488397454164012) (lf 14161191059) (lf 14161191059)) (node (lf 11216124826914795126824) (lf 6936768482219049484300) (lf 11216124826914795126824) (lf 11216124826914795126824)) (lf 53332690018337) (lf 3293511)) (node (node (lf 10537361555) (lf 936847137911209992) (lf 10537361555) (lf 10537361555)) (node (lf 35738222026805) (lf 6493974574551758274586) (lf 35738222026805) (lf 35738222026805)) (lf 8120770601) (lf 102265856147496)) (node (node (lf 1318945) (lf 990895284127760444) (lf 1318945) (lf 1318945)) (node (lf 15369576581) (lf 8191201133424225517600) (lf 15369576581) (lf 15369576581)) (lf 17181909236) (lf 9150287705672744402968))) (node (node (node (lf 1351813) (lf 8486276985408123666472) (lf 1351813) (lf 1351813)) (node (lf 102266259734699) (lf 9445732839631948070920) (lf 102266259734699) (lf 102266259734699)) (node (lf 1810643) (lf 7674737350748855124028) (lf 1810643) (lf 1810643)) (lf 3293449)) (node (node (lf 117108525670547) (lf 9150593972437638709312) (lf 117108525670547) (lf 117108525670547)) (node (lf 93091568025198314593337364) (lf 8191246158425383026700) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (lf 123710025113761) (lf 3244383)) (node (node (lf 18143888187405) (lf 990890333708189708) (lf 18143888187405) (lf 18143888187405)) (node (lf 68723570810909) (lf 765696604954247194) (lf 68723570810909) (lf 68723570810909)) (lf 17047617710) (lf 123156845821996)) (node (node (lf 1008894837821505688) (lf 6936606350433440595976) (lf 1008894837821505688) (lf 1008894837821505688)) (node (lf 48933703852103) (lf 9445732852826087604256) (lf 48933703852103) (lf 48933703852103)) (lf 14020102025498824769596) (lf 7896161310237346398232))) (node (node (node (lf 9740205143286557491204) (lf 8855301938875533361192) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 11611234469) (lf 6936669403027247153164) (lf 11611234469) (lf 11611234469)) (node (lf 16980386013) (lf 8191291226307494019142) (lf 16980386013) (lf 16980386013)) (lf 3326235)) (node (node (lf 14429659287) (lf 8855473093253559795784) (lf 14429659287) (lf 14429659287)) (node (lf 1466535) (lf 8117261028144852451348) (lf 1466535) (lf 1466535)) (lf 6778806309) (lf 3277185)) (node (node (lf 103914386186381) (lf 936847139119169562) (lf 103914386186381) (lf 103914386186381)) (node (lf 9298023808194401697948) (lf 8117459189826991996954) (lf 9298023808194401697948) (lf 9298023808194401697948)) (lf 16174948529) (lf 123158187999296)) (node (node (lf 88255274414894044227608580) (lf 6936669400828223897608) (lf 88255274414894044227608580) (lf 88255274414894044227608580)) (node (lf 663565) (lf 9445579732637779984420) (lf 663565) (lf 663565)) (lf 17114587327) (lf 7379454319987958022172))) (node (node (node (lf 10470137988) (lf 8855401018067335692328) (lf 10470137988) (lf 10470137988)) (node (lf 34637904994347) (lf 9445453618654073847820) (lf 34637904994347) (lf 34637904994347)) (lf 1576329145255452702) (lf 3211569)) (node (node (lf 101715631349909) (lf 9150621013826612281444) (lf 101715631349909) (lf 101715631349909)) (node (lf 12416524441) (lf 8191147083631627206676) (lf 12416524441) (lf 12416524441)) (lf 6913040425) (lf 105563585773596)) (node (node (lf 8117414155484147122316) (lf 990890335318802468) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 70922862567457) (lf 8117306070738196004896) (lf 70922862567457) (lf 70922862567457)) (lf 8389566517) (lf 136354475212896)) (node (node (lf 8412526040113556504708) (lf 6936714436824497684488) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 1744981) (lf 7305757423382114566186) (lf 1744981) (lf 1744981)) (lf 70926889394241) (lf 7084387479601361141788))))) (node (node (node (node (node (lf 155655) (lf 8412580074508629049372) (lf 155655) (lf 155655)) (node (lf 15503515811) (lf 9445471630853560107016) (lf 15503515811) (lf 15503515811)) (node (lf 14832803989) (lf 9445579735936314867754) (lf 14832803989) (lf 14832803989)) (lf 116061638501487749844697152)) (node (node (lf 11678236806) (lf 9371954888128416448552) (lf 11678236806) (lf 11678236806)) (node (lf 1450159) (lf 7674584201973245181964) (lf 1450159) (lf 1450159)) (lf 17114587351) (lf 3522869)) (node (node (lf 828750302635278484) (lf 9372081028500401651824) (lf 828750302635278484) (lf 828750302635278484)) (node (lf 33539064422427) (lf 9445579723841686962196) (lf 33539064422427) (lf 33539064422427)) (lf 8121016361) (lf 136349911810076)) (node (node (lf 105014166282395) (lf 990890335721455658) (lf 105014166282395) (lf 105014166282395)) (node (lf 106115557171361) (lf 6936768493214165762080) (lf 106115557171361) (lf 106115557171361)) (lf 16980549861) (lf 131956831289446))) (node (node (node (lf 2483134469) (lf 9150666010240467468316) (lf 2483134469) (lf 2483134469)) (node (lf 828755251310133384) (lf 9445579717244617195528) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 48934106505241) (lf 8117459201921619902512) (lf 48934106505241) (lf 48934106505241)) (lf 3195139)) (node (node (lf 29139004497941) (lf 7896161321232462676012) (lf 29139004497941) (lf 29139004497941)) (node (lf 1080961229026328744) (lf 8191147079233580695564) (lf 1080961229026328744) (lf 1080961229026328744)) (lf 70925010313305) (lf 3260753)) (node (node (lf 1286173) (lf 806229005090111500) (lf 1286173) (lf 1286173)) (node (lf 33539064504349) (lf 8117288053041151606810) (lf 33539064504349) (lf 33539064504349)) (lf 16913400036) (lf 123156577386536)) (node (node (lf 88521357631641) (lf 990900781685899334) (lf 88521357631641) (lf 88521357631641)) (node (lf 1630279) (lf 8191246169420499304480) (lf 1630279) (lf 1630279)) (lf 8389615675) (lf 7895963151853741735960))) (node (node (node (lf 1122439) (lf 7379508369780556333096) (lf 1122439) (lf 1122439)) (node (lf 33538393350187) (lf 6493920523659648335884) (lf 33538393350187) (lf 33538393350187)) (node (lf 1826971) (lf 8117504244514963456060) (lf 1826971) (lf 1826971)) (lf 3260685)) (node (node (lf 117110136316053) (lf 9372026958916594040896) (lf 117110136316053) (lf 117110136316053)) (node (lf 6936804533563976614036) (lf 9445669791436188024844) (lf 6936804533563976614036) (lf 6936804533563976614036)) (lf 1153045214564942032) (lf 3285391)) (node (node (lf 51131384602653) (lf 806234503185203220) (lf 51131384602653) (lf 51131384602653)) (node (lf 106115557138605) (lf 792718202718519322) (lf 106115557138605) (lf 106115557138605)) (lf 8657969201) (lf 105565196386356)) (node (node (lf 2885984291) (lf 8190984947447971807240) (lf 2885984291) (lf 2885984291)) (node (lf 4899528713) (lf 9445498667844487168036) (lf 4899528713) (lf 4899528713)) (lf 17249050845) (lf 8486511163792654336024))) (node (node (node (lf 110511187370119) (lf 8265042157312772997160) (lf 110511187370119) (lf 110511187370119)) (node (lf 11879686309) (lf 8191048000041778364428) (lf 11879686309) (lf 11879686309)) (node (lf 139103322218709) (lf 999913472794493008) (lf 139103322218709) (lf 139103322218709)) (lf 3326241)) (node (node (lf 14429642887) (lf 9150593983432754987092) (lf 14429642887) (lf 14429642887)) (node (lf 855785096216887446) (lf 8117288049742616723476) (lf 855785096216887446) (lf 855785096216887446)) (lf 2007269) (lf 109961363914776)) (node (node (lf 103914654638221) (lf 891811143248035872) (lf 103914654638221) (lf 103914654638221)) (node (lf 12953575583) (lf 8191291202118238208026) (lf 12953575583) (lf 12953575583)) (lf 2007251) (lf 139650862661696)) (node (node (lf 99517413531813) (lf 8191047997842755108872) (lf 99517413531813) (lf 99517413531813)) (node (lf 131956429430984) (lf 8191291207615796346916) (lf 131956429430984) (lf 131956429430984)) (lf 70927023841345) (lf 8855193845887406506012)))) (node (node (node (node (lf 1106053) (lf 8412616103305648078876) (lf 1106053) (lf 1106053)) (node (lf 1384489) (lf 8191120055436793167880) (lf 1384489) (lf 1384489)) (node (lf 52232775721031) (lf 8117504234619358806058) (lf 52232775721031) (lf 52232775721031)) (lf 141304358969569)) (node (node (lf 11678236806) (lf 8855473075661373751336) (lf 11678236806) (lf 11678236806)) (node (lf 1433767) (lf 9445471633052583362572) (lf 1433767) (lf 1433767)) (lf 1843297) (lf 3375425)) (node (node (lf 1269787) (lf 806229004821676040) (lf 1269787) (lf 1269787)) (node (lf 138001394393259) (lf 8117504222524730900500) (lf 138001394393259) (lf 138001394393259)) (lf 7584129065) (lf 117658348077086)) (node (node (lf 14966595743) (lf 98418102566960) (lf 14966595743) (lf 14966595743)) (node (lf 7121298999747529801888) (lf 8117360113933724549152) (lf 7121298999747529801888) (lf 7121298999747529801888)) (lf 16443547829) (lf 139654083887216))) (node (node (node (lf 11074084997) (lf 9150666011339979096094) (lf 11074084997) (lf 11074084997)) (node (lf 10994520702001000833058) (lf 936823495189987336) (lf 10994520702001000833058) (lf 10994520702001000833058)) (node (lf 66526426865689) (lf 8191291214212866113584) (lf 66526426865689) (lf 66526426865689)) (lf 3293443)) (node (node (lf 83417800140907063963435012) (lf 9150593961442522431532) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 1482931) (lf 846753701665669132) (lf 1482931) (lf 1482931)) (lf 70925010313249) (lf 3227993)) (node (node (lf 51129505521691) (lf 806241099718197260) (lf 51129505521691) (lf 51129505521691)) (node (lf 35738221977645) (lf 6936714446720102334490) (lf 35738221977645) (lf 35738221977645)) (lf 138554573095084) (lf 136350717116456)) (node (node (lf 123705863954585) (lf 1153043562411065438) (lf 123705863954585) (lf 123705863954585)) (node (lf 127008023060679) (lf 8191291205416773091360) (lf 127008023060679) (lf 127008023060679)) (lf 2089211) (lf 7895981166252251250712))) (node (node (node (lf 1237127) (lf 7379535391378320605224) (lf 1237127) (lf 1237127)) (node (lf 33538124898317) (lf 666609716570521612) (lf 33538124898317) (lf 33538124898317)) (node (lf 1810525) (lf 999902477678215228) (lf 1810525) (lf 1810525)) (lf 3227925)) (node (node (lf 7822230220957885309074) (lf 8265105225299742343240) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 9002857884217955877012) (lf 8191345237617185357836) (lf 9002857884217955877012) (lf 9002857884217955877012)) (lf 1153045214564843680) (lf 3408249)) (node (node (lf 51131384569869) (lf 936847138716516372) (lf 51131384569869) (lf 51131384569869)) (node (lf 139101174472877) (lf 7305757414586021543962) (lf 139101174472877) (lf 139101174472877)) (lf 2105585) (lf 117660227125306)) (node (node (lf 11476983971) (lf 6493920521460625080328) (lf 11476983971) (lf 11476983971)) (node (lf 5973286921) (lf 8117360116132747804708) (lf 5973286921) (lf 5973286921)) (lf 16980549821) (lf 9372062965723380514840))) (node (node (node (lf 900812293645844612) (lf 9150485872852442087464) (lf 900812293645844612) (lf 900812293645844612)) (node (lf 103915460010125) (lf 6493974566855176880140) (lf 103915460010125) (lf 103915460010125)) (node (lf 1826911) (lf 9445732879214366670928) (lf 1826911) (lf 1826911)) (lf 3309861)) (node (node (lf 48930482233365) (lf 9150612004428334268512) (lf 48930482233365) (lf 48930482233365)) (node (lf 12953526453) (lf 7674611227969055965204) (lf 12953526453) (lf 12953526453)) (lf 1892455) (lf 126454038577176)) (node (node (lf 121506572181645) (lf 999897534305124384) (lf 121506572181645) (lf 121506572181645)) (node (lf 17114325179) (lf 9445723842328297963546) (lf 17114325179) (lf 17114325179)) (lf 2056371) (lf 136353669906516)) (node (node (lf 125905424130181) (lf 6936696422425988169736) (lf 125905424130181) (lf 125905424130181)) (node (lf 131956429430984) (lf 9445723847825856102436) (lf 131956429430984) (lf 131956429430984)) (lf 70927023743073) (lf 7084324429206577840156)))) (node (node (node (node (lf 1335431) (lf 9371909845535072895004) (lf 1335431) (lf 1335431)) (node (lf 3288670217) (lf 792708307113869320) (lf 3288670217) (lf 3288670217)) (node (lf 118211594469526) (lf 8191345254109859774506) (lf 118211594469526) (lf 118211594469526)) (lf 141304224555201)) (node (node (lf 5570207763) (lf 9372080988917983051816) (lf 5570207763) (lf 5570207763)) (node (lf 62126769446957) (lf 7674611223571009454092) (lf 62126769446957) (lf 62126769446957)) (lf 53332690051105) (lf 3211591)) (node (node (lf 1270046982634954770) (lf 806241099449761800) (lf 1270046982634954770) (lf 1270046982634954770)) (node (lf 9224218816401005428890) (lf 9445723839029763080212) (lf 9224218816401005428890) (lf 9224218816401005428890)) (lf 8121098313) (lf 94569274638376)) (node (node (lf 14966579351) (lf 891816092325429308) (lf 14966579351) (lf 14966579351)) (node (lf 9445602263833815416992) (lf 7674692299359418548256) (lf 9445602263833815416992) (lf 9445602263833815416992)) (lf 2039929) (lf 6198808653873847435288))) (node (node (node (lf 1155205) (lf 7084324435803647606824) (lf 1155205) (lf 1155205)) (node (lf 102816082665643) (lf 990866690986934280) (lf 102816082665643) (lf 102816082665643)) (node (lf 103971162662587912732344344) (lf 8191345257408394657840) (lf 103971162662587912732344344) (lf 103971162662587912732344344)) (lf 3211529)) (node (node (lf 86321931657363) (lf 9298023806540972556346) (lf 86321931657363) (lf 86321931657363)) (node (lf 1482805) (lf 7674737324360576057356) (lf 1482805) (lf 1482805)) (lf 70925010214945) (lf 3244381)) (node (node (lf 33537051025421) (lf 936847138179645452) (lf 33537051025421) (lf 33537051025421)) (node (lf 68723839311917) (lf 9445471640749164757018) (lf 68723839311917) (lf 68723839311917)) (lf 17114652847) (lf 105564659515436)) (node (node (lf 123708011454621) (lf 6051162634893771505672) (lf 123708011454621) (lf 123708011454621)) (node (lf 126457260597382) (lf 1153009474127724576) (lf 126457260597382) (lf 126457260597382)) (lf 70926889607261) (lf 7896071238244798824472))) (node (node (node (lf 13356032135) (lf 8265006128515753967656) (lf 13356032135) (lf 13356032135)) (node (lf 33538124849165) (lf 5903651734897633214476) (lf 33538124849165) (lf 33538124849165)) (node (lf 68725718556701) (lf 9445732868219250393148) (lf 68725718556701) (lf 68725718556701)) (lf 3244315)) (node (node (lf 10268893331) (lf 8486529204579442917448) (lf 10268893331) (lf 10268893331)) (node (lf 1515687) (lf 6936669407425293664276) (lf 1515687) (lf 1515687)) (lf 15504007331) (lf 3416479)) (node (node (lf 121506840682651) (lf 806234503587856410) (lf 121506840682651) (lf 121506840682651)) (node (lf 139100905906333) (lf 8191201130125690634266) (lf 139100905906333) (lf 139100905906333)) (lf 17248952497) (lf 109964048269376)) (node (node (lf 55528894308389) (lf 5903651732698609958920) (lf 55528894308389) (lf 55528894308389)) (node (lf 14027399305) (lf 7674692301558441803812) (lf 14027399305) (lf 14027399305)) (lf 17249067259) (lf 9371657643955939688476))) (node (node (node (lf 1155085) (lf 9150539916047970631720) (lf 1155085) (lf 1155085)) (node (lf 6936768500368374268044) (lf 720652912099065868) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 69825364418591) (lf 9445732885811436437596) (lf 69825364418591) (lf 69825364418591)) (lf 3260715)) (node (node (lf 84122774184073) (lf 9372063005305799114848) (lf 84122774184073) (lf 84122774184073)) (node (lf 12953526441) (lf 7674638249566820237332) (lf 12953526441) (lf 12953526441)) (lf 127008761233574) (lf 94568469331996)) (node (node (lf 8117288054694580748428) (lf 846775147242684452) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 1581121) (lf 7305649331493499338784) (lf 1581121) (lf 1581121)) (lf 1126034062429536434) (lf 136353804124246)) (node (node (lf 8412526040113757855906) (lf 9445453616455050592264) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 1761491) (lf 8117360119431282688042) (lf 1761491) (lf 1761491)) (lf 70926889590881) (lf 7084360458003596869660)))) (node (node (node (node (lf 872488965) (lf 8486529180390187106332) (lf 872488965) (lf 872488965)) (node (lf 101716705222793) (lf 7674692286165279014920) (lf 101716705222793) (lf 101716705222793)) (node (lf 66526426882133) (lf 8117414165925346115632) (lf 66526426882133) (lf 66526426882133)) (lf 9482770506746634698944)) (node (node (lf 7748434236364146507923) (lf 8486367059599694495788) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 11216124835161333678124) (lf 7305703363693911605260) (lf 11216124835161333678124) (lf 11216124835161333678124)) (lf 70925010329681) (lf 3342663)) (node (node (lf 12550643867) (lf 98415418212360) (lf 12550643867) (lf 12550643867)) (node (lf 35738222026797) (lf 6936696432321592819738) (lf 35738222026797) (lf 35738222026797)) (lf 13282196226605658472488) (lf 105564391079976)) (node (node (lf 10625612834976808796184) (lf 999902483382517820) (lf 10625612834976808796184) (lf 10625612834976808796184)) (node (lf 15302557896) (lf 9445579730438756728864) (lf 15302557896) (lf 15302557896)) (lf 140754200461496) (lf 6198817661073102192664))) (node (node (node (lf 1105927) (lf 8855211866882985787432) (lf 1105927) (lf 1105927)) (node (lf 102266125508770) (lf 5682263784414951669772) (lf 102266125508770) (lf 102266125508770)) (node (lf 2056413) (lf 8117459208518689669180) (lf 2056413) (lf 2056413)) (lf 3326217)) (node (node (lf 117110136283283) (lf 9298167925027583557696) (lf 117110136283283) (lf 117110136283283)) (node (lf 103916265447589) (lf 9445624755439914237964) (lf 103916265447589) (lf 103916265447589)) (lf 141302345474257) (lf 3277151)) (node (node (lf 33537319477269) (lf 999897532962947084) (lf 33537319477269) (lf 33537319477269)) (node (lf 106115557187765) (lf 8117333089037425393690) (lf 106115557187765) (lf 106115557187765)) (lf 139654084739246) (lf 131952938975276)) (node (node (lf 1008911880453079196) (lf 7305541231908302716936) (lf 1008911880453079196) (lf 1008911880453079196)) (node (lf 5436416071) (lf 6494019616045590200356) (lf 5436416071) (lf 5436416071)) (lf 16980599005) (lf 8265096191712208519192))) (node (node (node (lf 9740205152082650513412) (lf 9150449844055423057960) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 103915460059277) (lf 7305604284502109274124) (lf 103915460059277) (lf 103915460059277)) (node (lf 15101304989) (lf 9445669823322025230406) (lf 15101304989) (lf 15101304989)) (lf 3178785)) (node (node (lf 10671546515) (lf 9150620998433449492552) (lf 10671546515) (lf 10671546515)) (node (lf 1466519) (lf 6051252713483388846100) (lf 1466519) (lf 1466519)) (lf 7852564517) (lf 3309953)) (node (node (lf 121506572230797) (lf 990890334647713818) (lf 121506572230797) (lf 121506572230797)) (node (lf 9298023808193998979228) (lf 8191246166121964421146) (lf 9298023808193998979228) (lf 9298023808193998979228)) (lf 141303419117745) (lf 125357211287616)) (node (node (lf 95119098552483) (lf 7305604282303086018568) (lf 95119098552483) (lf 95119098552483)) (node (lf 761869) (lf 7674737337554715590692) (lf 761869) (lf 761869)) (lf 1153061709118423230) (lf 7895963154052764991516))) (node (node (node (lf 11543879812) (lf 9150548923247225389096) (lf 11543879812) (lf 11543879812)) (node (lf 11879702699) (lf 6272631652368769122316) (lf 11879702699) (lf 11879702699)) (lf 17114603743) (lf 3244337)) (node (node (lf 101715094446217) (lf 9150666049822886068324) (lf 101715094446217) (lf 101715094446217)) (node (lf 16711622825) (lf 9445525680646158417940) (lf 16711622825) (lf 16711622825)) (lf 8121098343) (lf 116558702215196)) (node (node (lf 8117414157133615890572) (lf 806241101731463210) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 70922862469153) (lf 8191093047033168429088) (lf 70922862469153) (lf 70922862469153)) (lf 16980582645) (lf 138553498501216)) (node (node (lf 8412526040113757855876) (lf 7674584199774221926408) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 51133264076821) (lf 7674692304856976687146) (lf 51133264076821) (lf 51133264076821)) (lf 70926621089889) (lf 8264979100320919928860))))) (node (node (node (node (node (lf 286727) (lf 8855301932278463594524) (lf 286727) (lf 286727)) (node (lf 11745419399) (lf 6494019600652427411464) (lf 11745419399) (lf 11745419399)) (node (lf 16443416725) (lf 7674737340853250474026) (lf 16443416725) (lf 16443416725)) (lf 141304359002361)) (node (node (lf 1294470) (lf 8486529186987256873000) (lf 1294470) (lf 1294470)) (node (lf 11745452199) (lf 738667310608580620) (lf 11745452199) (lf 11745452199)) (lf 14967038111) (lf 3359031)) (node (node (lf 828746454143238280) (lf 9372081032898448162936) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 34638576050203) (lf 7674737328758622568468) (lf 34638576050203) (lf 34638576050203)) (lf 6912811049) (lf 138548935098396)) (node (node (lf 122606352326811) (lf 846775148047990832) (lf 122606352326811) (lf 122606352326811)) (node (lf 106115557105825) (lf 7305703374689027883040) (lf 106115557105825) (lf 106115557105825)) (lf 16980549845) (lf 136354877866086))) (node (node (node (lf 2483200005) (lf 8855193846986918133790) (lf 2483200005) (lf 2483200005)) (node (lf 828759099802173576) (lf 7674737322161552801800) (lf 828759099802173576) (lf 828759099802173576)) (node (lf 66526426882073) (lf 9445624775231123537968) (lf 66526426882073) (lf 66526426882073)) (lf 3219847)) (node (node (lf 46731190542357) (lf 9150539918246993887276) (lf 46731190542357) (lf 46731190542357)) (node (lf 1080969475564880044) (lf 9445525676248111906828) (lf 1080969475564880044) (lf 1080969475564880044)) (lf 53332555800609) (lf 3293521)) (node (node (lf 18143888236565) (lf 806232303625043980) (lf 18143888236565) (lf 18143888236565)) (node (lf 68723570860085) (lf 8191075029336124031002) (lf 68723570860085) (lf 68723570860085)) (lf 16107995308) (lf 125355600674856)) (node (node (lf 106113677910173) (lf 114361222496336) (lf 106113677910173) (lf 106113677910173)) (node (lf 1468229559387750471) (lf 9445624766435030515744) (lf 1468229559387750471) (lf 1468229559387750471)) (lf 17114833147) (lf 8264898033328603856920))) (node (node (node (lf 10134560903) (lf 8264952085320225423400) (lf 10134560903) (lf 10134560903)) (node (lf 26941055131661) (lf 6936642381429482881036) (lf 26941055131661) (lf 26941055131661)) (node (lf 1728667) (lf 8191291220809935880252) (lf 1728667) (lf 1728667)) (lf 3293453)) (node (node (lf 117110136348821) (lf 9298276011418640646208) (lf 117110136348821) (lf 117110136348821)) (node (lf 9002857885867424759972) (lf 990868890010189836) (lf 9002857885867424759972) (lf 9002857885867424759972)) (lf 1013431976714698912) (lf 3408241)) (node (node (lf 33537050976269) (lf 806237801720135700) (lf 33537050976269) (lf 33537050976269)) (node (lf 106115557138589) (lf 8117360110635189665818) (lf 106115557138589) (lf 106115557138589)) (lf 7583965233) (lf 123157382692916)) (node (node (lf 11208532131) (lf 9445363544462503018504) (lf 11208532131) (lf 11208532131)) (node (lf 5973352521) (lf 7305703376888051138596) (lf 5973352521) (lf 5973352521)) (lf 17249050813) (lf 9150593950447406153752))) (node (node (node (lf 110512261243017) (lf 8412616109902717845544) (lf 110512261243017) (lf 110512261243017)) (node (lf 103915728511117) (lf 9445426597056309575692) (lf 103915728511117) (lf 103915728511117)) (node (lf 123709890928797) (lf 1153035862406791248) (lf 123709890928797) (lf 123709890928797)) (lf 3178789)) (node (node (lf 7895918115861830975622) (lf 9150593984532266614870) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 1515577) (lf 6493992585651732906004) (lf 1515577) (lf 1515577)) (lf 16443547813) (lf 116558433779736)) (node (node (lf 121506840682637) (lf 936847139521822752) (lf 121506840682637) (lf 121506840682637)) (node (lf 17114341567) (lf 9445669799132769419290) (lf 17114341567) (lf 17114341567)) (lf 2007219) (lf 117661166649416)) (node (node (lf 95119098552453) (lf 6051252706886319079432) (lf 95119098552453) (lf 95119098552453)) (node (lf 15034097864) (lf 990882084149723172) (lf 15034097864) (lf 15034097864)) (lf 70927023808625) (lf 9150341751067296202780)))) (node (node (node (node (lf 1204357) (lf 8855337961075482624028) (lf 1204357) (lf 1204357)) (node (lf 26940786647049) (lf 6936768480020026228744) (lf 26940786647049) (lf 26940786647049)) (node (lf 122609976533143) (lf 8191291210914331230250) (lf 122609976533143) (lf 122609976533143)) (lf 141304358772929)) (node (node (lf 1204243) (lf 9150620980841263448104) (lf 1204243) (lf 1204243)) (node (lf 1564847) (lf 6494019602851450667020) (lf 1564847) (lf 1564847)) (lf 53332690051161) (lf 3522881)) (node (node (lf 32437673631771) (lf 806232303356608520) (lf 32437673631771) (lf 32437673631771)) (node (lf 7010609527555859234970) (lf 8191291198819703324692) (lf 7010609527555859234970) (lf 7010609527555859234970)) (lf 8121000009) (lf 123155906297886)) (node (node (lf 10671579287) (lf 990890336124108848) (lf 10671579287) (lf 10671579287)) (node (lf 9445602264933595545776) (lf 8191147090228696973344) (lf 9445602264933595545776) (lf 9445602264933595545776)) (lf 16443416757) (lf 138555109113976))) (node (node (node (lf 1122437) (lf 9298239963929923944478) (lf 1122437) (lf 1122437)) (node (lf 1342097980676988962) (lf 8117504215927661133832) (lf 1342097980676988962) (lf 1342097980676988962)) (node (lf 66526963769369) (lf 9445669811227397324848) (lf 66526963769369) (lf 66526963769369)) (lf 3318163)) (node (node (lf 83418980732527781374738436) (lf 7084387492795500675124) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 1532083) (lf 8117414146134136815628) (lf 1532083) (lf 1532083)) (lf 70925010280529) (lf 3277145)) (node (node (lf 15944730714125) (lf 846775145632071692) (lf 15944730714125) (lf 15944730714125)) (node (lf 35738221977629) (lf 7305649328194964455450) (lf 35738221977629) (lf 35738221977629)) (lf 17114734823) (lf 138549740404776)) (node (node (lf 123708011454623) (lf 5460866824533992112136) (lf 123708011454623) (lf 123708011454623)) (node (lf 118210990497927) (lf 9445669802431304302624) (lf 118210990497927) (lf 118210990497927)) (lf 17114816699) (lf 9150359763266782461976))) (node (node (node (lf 1368199) (lf 8264979106917989695528) (lf 1368199) (lf 1368199)) (node (lf 33538393350181) (lf 8117234002149041668108) (lf 33538393350181) (lf 33538393350181)) (node (lf 68725987057749) (lf 1153024867290513468) (lf 68725987057749) (lf 68725987057749)) (lf 3277077)) (node (node (lf 7822230218758660702340) (lf 8486466154184659615816) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 93696104730989123072213014) (lf 9445723834631716569100) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (lf 1153045214430625952) (lf 3187075)) (node (node (lf 88521223397525) (lf 98416223518740) (lf 88521223397525) (lf 88521223397525)) (node (lf 139101174472861) (lf 7674692296060883664922) (lf 139101174472861) (lf 139101174472861)) (lf 1974481) (lf 123157785346106)) (node (node (lf 15235113123) (lf 6936642379230459625480) (lf 15235113123) (lf 15235113123)) (node (lf 14027399367) (lf 8191147092427720228900) (lf 14027399367) (lf 14027399367)) (lf 16980353213) (lf 7895918118056491204636))) (node (node (node (lf 7379454317793297612932) (lf 9298059825442386935848) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 12684992677) (lf 6936696424625011425292) (lf 12684992677) (lf 12684992677)) (node (lf 69825498701911) (lf 999920069864292440) (lf 69825498701911) (lf 69825498701911)) (lf 3162411)) (node (node (lf 48929945329673) (lf 9150621011627589025888) (lf 48929945329673) (lf 48929945329673)) (node (lf 12416622761) (lf 765693306419363860) (lf 12416622761) (lf 12416622761)) (lf 15504007367) (lf 131951596797976)) (node (node (lf 121508719730837) (lf 1153019921635999776) (lf 121508719730837) (lf 121508719730837)) (node (lf 12819226783) (lf 6272631663363885400096) (lf 12819226783) (lf 12819226783)) (lf 1859795) (lf 138552693194836)) (node (node (lf 99517413499013) (lf 7674566185375712411656) (lf 99517413499013) (lf 99517413499013)) (node (lf 14430150867) (lf 7305703380186586021930) (lf 14430150867) (lf 14430150867)) (lf 70927023743041) (lf 8855211860285916020764)))) (node (node (node (node (lf 1335443) (lf 8412724189696705167388) (lf 1335443) (lf 1335443)) (node (lf 92919941079177) (lf 8117360100739585015816) (lf 92919941079177) (lf 92919941079177)) (node (lf 122060220711062) (lf 7305757426680649449520) (lf 122060220711062) (lf 122060220711062)) (lf 141303956119745)) (node (node (lf 10134659219) (lf 6862999537914772619308) (lf 10134659219) (lf 10134659219)) (node (lf 62126769446953) (lf 765688908372852748) (lf 62126769446953) (lf 62126769446953)) (lf 53332690018385) (lf 3227975)) (node (node (lf 87421711769747) (lf 846775145363636232) (lf 87421711769747) (lf 87421711769747)) (node (lf 9224227823600260169882) (lf 6051252716781923729434) (lf 9224227823600260169882) (lf 9224227823600260169882)) (lf 8121098281) (lf 95668786282536)) (node (node (lf 14966841503) (lf 936852088599216188) (lf 14966841503) (lf 14966841503)) (node (lf 15369674953) (lf 846764696781946912) (lf 15369674953) (lf 15369674953)) (lf 8658034777) (lf 7084252369413516525592))) (node (node (node (lf 11074183301) (lf 7379472340983537303592) (lf 11074183301) (lf 11074183301)) (node (lf 837765199746654370) (lf 8191345235418162102280) (lf 837765199746654370) (lf 837765199746654370)) (node (lf 103972048137830297449857048) (lf 9445723854422925869104) (lf 103972048137830297449857048) (lf 103972048137830297449857048)) (lf 3227913)) (node (node (lf 99516071190675) (lf 8265105220901695832128) (lf 99516071190675) (lf 99516071190675)) (node (lf 31339638464533) (lf 891789697939456012) (lf 31339638464533) (lf 31339638464533)) (lf 123710025212113) (lf 3162463)) (node (node (lf 51129237069837) (lf 936825696293617676) (lf 51129237069837) (lf 51129237069837)) (node (lf 68723839311901) (lf 6936741468317866606618) (lf 68723839311901) (lf 68723839311901)) (lf 17047617766) (lf 109962706092076)) (node (node (lf 123708011454617) (lf 6272523563778688778248) (lf 123708011454617) (lf 123708011454617)) (node (lf 126458200121478) (lf 8191345248612301635616) (lf 126458200121478) (lf 126458200121478)) (lf 70926889361469) (lf 8265006119719660945432))) (node (node (node (lf 1122313) (lf 8412580081105698816040) (lf 1122313) (lf 1122313)) (node (lf 11879686315) (lf 6272586616372495335436) (lf 11879686315) (lf 11879686315)) (node (lf 12839492374438441811996) (lf 936857580050448454) (lf 12839492374438441811996) (lf 12839492374438441811996)) (lf 3277083)) (node (node (lf 10671562903) (lf 8855464086054305038408) (lf 10671562903) (lf 10671562903)) (node (lf 1515671) (lf 7674539170375017906196) (lf 1515671) (lf 1515671)) (lf 126459139874978) (lf 3539325)) (node (node (lf 86322065875085) (lf 806241100657721370) (lf 86322065875085) (lf 86322065875085)) (node (lf 7084401006900703232156) (lf 9445579727140221845530) (lf 7084401006900703232156) (lf 7084401006900703232156)) (lf 16174948529) (lf 116561118134336)) (node (node (lf 88253503491431971867082756) (lf 6051225685288554807304) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 114362699792520) (lf 8117414159328276348964) (lf 114362699792520) (lf 114362699792520)) (lf 17249067231) (lf 6346436651858344083484))) (node (node (node (lf 1206988891270258692) (lf 8265105207707556298792) (lf 1206988891270258692) (lf 1206988891270258692)) (node (lf 1433647) (lf 8117288045344570212364) (lf 1433647) (lf 1433647)) (lf 1576329145255452758) (lf 3309867)) (node (node (lf 88520954929289) (lf 9372081019704308629600) (lf 88520954929289) (lf 88520954929289)) (node (lf 12953526425) (lf 792714904183635988) (lf 12953526425) (lf 12953526425)) (lf 7584145509) (lf 98966515908636)) (node (node (lf 8117414157133615939732) (lf 936847139790258212) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 35738221944865) (lf 7674584212968361459744) (lf 35738221944865) (lf 35738221944865)) (lf 8389599349) (lf 139652339056726)) (node (node (lf 8412490009117514285188) (lf 6272631650169745866760) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 14430134419) (lf 8191147095726255112234) (lf 14430134419) (lf 14430134419)) (lf 70926889590849) (lf 8855247889082935050268)))) (node (node (node (node (lf 1409359877) (lf 8855464061865049227292) (lf 1409359877) (lf 1409359877)) (node (lf 6789194545579406164104) (lf 846751502642413576) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 48934106603545) (lf 8191201142220318539824) (lf 48934106603545) (lf 48934106603545)) (lf 9482770504547611443392)) (node (node (lf 1220629) (lf 8855301941074556616748) (lf 1220629) (lf 1220629)) (node (lf 11216124835161333661736) (lf 7674638245168773726220) (lf 11216124835161333661736) (lf 11216124835161333661736)) (lf 53332689952801) (lf 3178833)) (node (node (lf 10671579283) (lf 990890333439754248) (lf 10671579283) (lf 10671579283)) (node (lf 35738222026781) (lf 7305631313796454940698) (lf 35738222026781) (lf 35738222026781)) (lf 16175112365) (lf 109962437656616)) (node (node (lf 10625756950164884652056) (lf 1153024870713393212) (lf 10625756950164884652056) (lf 10625756950164884652056)) (node (lf 14228717700) (lf 7674737335355692335136) (lf 14228717700) (lf 14228717700)) (lf 140754200461496) (lf 6346436649659320827928))) (node (node (node (lf 1543577607) (lf 9150359772062875484200) (lf 1543577607) (lf 1543577607)) (node (lf 102266259726498) (lf 5903624713299868942348) (lf 102266259726498) (lf 102266259726498)) (node (lf 1810587) (lf 8191246184813662093372) (lf 1810587) (lf 1810587)) (lf 3178765)) (node (node (lf 86321931657349) (lf 9371954901322555981888) (lf 86321931657349) (lf 86321931657349)) (node (lf 101716973625493) (lf 936825694213242892) (lf 101716973625493) (lf 101716973625493)) (lf 123709890896033) (lf 3318163)) (node (node (lf 51129505521685) (lf 1153019920293822476) (lf 51129505521685) (lf 51129505521685)) (node (lf 103916399665325) (lf 6936768489915630878746) (lf 103916399665325) (lf 103916399665325)) (lf 17047535790) (lf 136350985551916)) (node (node (lf 1008911880453079192) (lf 7674476113383164837896) (lf 1008911880453079192) (lf 1008911880453079192)) (node (lf 44535120453641) (lf 7305676355290286866468) (lf 44535120453641) (lf 44535120453641)) (lf 16980598973) (lf 9150539907251877609496))) (node (node (node (lf 79791760605869319544422404) (lf 9298023796645367906344) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 12684992683) (lf 7674539165976971395084) (lf 12684992683) (lf 12684992683)) (node (lf 16980353237) (lf 990900775847395398) (lf 16980353237) (lf 16980353237)) (lf 3211553)) (node (node (lf 14429642899) (lf 9150666034429723279432) (lf 14429642899) (lf 14429642899)) (node (lf 1564839) (lf 6493974571253223391252) (lf 1564839) (lf 1564839)) (lf 1876195) (lf 85772107743256)) (node (node (lf 121508719730843) (lf 806234503990509600) (lf 121508719730843) (lf 121508719730843)) (node (lf 4362592315) (lf 9445624763136495632410) (lf 4362592315) (lf 4362592315)) (lf 111830139851395718072385586) (lf 131954281152576)) (node (node (lf 125905424130211) (lf 7674539163777948139528) (lf 125905424130211) (lf 125905424130211)) (node (lf 1712209) (lf 8117459195324550135844) (lf 1712209) (lf 1712209)) (lf 2105473) (lf 8264898035527627112476))) (node (node (node (lf 11544002701) (lf 8855446054063609479208) (lf 11544002701) (lf 11544002701)) (node (lf 11879702699) (lf 6493992581253686394892) (lf 11879702699) (lf 11879702699)) (lf 15101321375) (lf 3260721)) (node (node (lf 101715631349897) (lf 9150666050922397696102) (lf 101715631349897) (lf 101715631349897)) (node (lf 16711622809) (lf 7674692292762348781588) (lf 16711622809) (lf 16711622809)) (lf 7584145481) (lf 123155772080156)) (node (node (lf 1302559) (lf 846775147645337642) (lf 1302559) (lf 1302559)) (node (lf 96718788228421268288241696) (lf 9445471644047699640352) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (lf 16712114405) (lf 139653010145376)) (node (node (lf 11745435815) (lf 738665111585325064) (lf 11745435815) (lf 11745435815)) (node (lf 14832804051) (lf 846770194340085802) (lf 14832804051) (lf 14832804051)) (lf 70926621089857) (lf 9297996768450533867548))))) (node (node (node (node (node (lf 286739) (lf 9150449837458353291292) (lf 286739) (lf 286739)) (node (lf 15503581351) (lf 7674611221371986198536) (lf 15503581351) (lf 15503581351)) (node (lf 1098999269653364884) (lf 891806190613872682) (lf 1098999269653364884) (lf 1098999269653364884)) (lf 141304359002337)) (node (node (lf 1425542) (lf 8855464068462118993960) (lf 1425542) (lf 1425542)) (node (lf 12819226795) (lf 8117306059743079727116) (lf 12819226795) (lf 12819226795)) (lf 17114587295) (lf 3408183)) (node (node (lf 828750302635278472) (lf 806221308240166920) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 105016045559979) (lf 8117459186528457113620) (lf 105016045559979) (lf 105016045559979)) (lf 8121098341) (lf 92369580261406)) (node (node (lf 10805829783) (lf 891811144321777712) (lf 10805829783) (lf 10805829783)) (node (lf 141300197728417) (lf 7674638256163890004000) (lf 141300197728417) (lf 141300197728417)) (lf 16980549813) (lf 136355548954736))) (node (node (node (lf 9463472261) (lf 8855247890182446678046) (lf 9463472261) (lf 9463472261)) (node (lf 828759099802157192) (lf 891787498916200456) (lf 828759099802157192) (lf 828759099802157192)) (node (lf 66526963769429) (lf 936845485422542896) (lf 66526963769429) (lf 66526963769429)) (lf 3227907)) (node (node (lf 46732801155093) (lf 8265105209906579554348) (lf 46732801155093) (lf 46732801155093)) (node (lf 1080969475564880040) (lf 7305757406889440149516) (lf 1080969475564880040) (lf 1080969475564880040)) (lf 70925010313297) (lf 3342673)) (node (node (lf 18143888236557) (lf 806234502648332300) (lf 18143888236557) (lf 18143888236557)) (node (lf 33539064438813) (lf 9445453626350655242266) (lf 33539064438813) (lf 33539064438813)) (lf 16913399980) (lf 126455112319016)) (node (node (lf 123705863954589) (lf 990906279244038224) (lf 123705863954589) (lf 123705863954589)) (node (lf 1468220762355195910) (lf 936836689329520672) (lf 1468220762355195910) (lf 1468220762355195910)) (lf 2072827) (lf 9150341748868272947224))) (node (node (node (lf 11208302727) (lf 9297969753449839362088) (lf 11208302727) (lf 11208302727)) (node (lf 33538124898341) (lf 7305577262904345001996) (lf 33538124898341) (lf 33538124898341)) (node (lf 2056347) (lf 9445669817824467091516) (lf 2056347) (lf 2056347)) (lf 3178773)) (node (node (lf 6641530511650192507012) (lf 9372062987713613070400) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 9002857885867424759956) (lf 999876089399148556) (lf 9002857885867424759956) (lf 9002857885867424759956)) (lf 1153045214564941984) (lf 3391859)) (node (node (lf 51129237020685) (lf 806241100255068180) (lf 51129237020685) (lf 51129237020685)) (node (lf 139101174472885) (lf 8191147086930162090010) (lf 139101174472885) (lf 139101174472885)) (lf 70926083956785) (lf 138550545711156)) (node (node (lf 11476967587) (lf 5682263782215928414216) (lf 11476967587) (lf 11476967587)) (node (lf 48933703852041) (lf 7674638258362913259556) (lf 48933703852041) (lf 48933703852041)) (lf 141304224522429) (lf 9150620972045170425880))) (node (node (node (lf 756688309476966532) (lf 8486403086197690269736) (lf 756688309476966532) (lf 756688309476966532)) (node (lf 12685025453) (lf 6051252709085342334988) (lf 12685025453) (lf 12685025453)) (node (lf 139103053717661) (lf 8191345275000580702288) (lf 139103053717661) (lf 139103053717661)) (lf 3195173)) (node (node (lf 1253401) (lf 8855473100950141190230) (lf 1253401) (lf 1253401)) (node (lf 8120639541) (lf 7674584206371291693076) (lf 8120639541) (lf 8120639541)) (lf 1876133) (lf 117657945423896)) (node (node (lf 121508719763613) (lf 98417028825120) (lf 121508719763613) (lf 121508719763613)) (node (lf 12819325103) (lf 990876586591584282) (lf 12819325103) (lf 12819325103)) (lf 2056419) (lf 136352864600136)) (node (node (lf 125905692598437) (lf 6272613635771236352008) (lf 125905692598437) (lf 125905692598437)) (node (lf 16107839688) (lf 1153011673150980132) (lf 16107839688) (lf 16107839688)) (lf 70927023808609) (lf 6641602571436743295004)))) (node (node (node (node (lf 1335429) (lf 9150485866255372320796) (lf 1335429) (lf 1335429)) (node (lf 3288670245) (lf 7305703361494888349704) (lf 3288670245) (lf 3288670245)) (node (lf 122060220809414) (lf 9445669807928862441514) (lf 122060220809414) (lf 122060220809414)) (lf 141304224751841)) (node (node (lf 1543675923) (lf 9150666016837537234984) (lf 1543675923) (lf 1543675923)) (node (lf 1450033) (lf 6936741460621285212172) (lf 1450033) (lf 1450033)) (lf 53332690051153) (lf 3547567)) (node (node (lf 1270031589472165906) (lf 806234502379896840) (lf 1270031589472165906) (lf 1270031589472165906)) (node (lf 9224227824150620029098) (lf 990873288056700948) (lf 9224227824150620029098) (lf 9224227824150620029098)) (lf 8120999977) (lf 131951999451166)) (node (node (lf 12819095707) (lf 999897535378866224) (lf 12819095707) (lf 12819095707)) (node (lf 9445602264933595480224) (lf 9445525687243228184608) (lf 9445602264933595480224) (lf 9445602264933595480224)) (lf 9298276040562678857908) (lf 139654620758136))) (node (node (node (lf 10000375941) (lf 6641602578033813061672) (lf 10000375941) (lf 10000375941)) (node (lf 1342104577880981547) (lf 8191291192222633558024) (lf 1342104577880981547) (lf 1342104577880981547)) (node (lf 66526426767385) (lf 990888681219489840) (lf 66526426767385) (lf 66526426767385)) (lf 3547567)) (node (node (lf 83418980840616371454885892) (lf 7822284277342989189172) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 1466531) (lf 8191201122429109239820) (lf 1466531) (lf 1466531)) (lf 53332287299617) (lf 3178845)) (node (node (lf 33537051025429) (lf 891811141905858572) (lf 33537051025429) (lf 33537051025429)) (node (lf 68723839311925) (lf 7674584209669826576410) (lf 68723839311925) (lf 68723839311925)) (lf 16175128751) (lf 98967589650476)) (node (node (lf 106113677893785) (lf 5682227753418909384712) (lf 106113677893785) (lf 106113677893785)) (node (lf 127008023044231) (lf 990879885126467616) (lf 127008023044231) (lf 127008023044231)) (lf 2056379) (lf 7084360455804573614104))) (node (node (node (lf 1630343) (lf 8855274917277769089064) (lf 1630343) (lf 1630343)) (node (lf 26941055082509) (lf 8191020978444014092300) (lf 26941055082509) (lf 26941055082509)) (node (lf 53332555767837) (lf 8191345264005464424508) (lf 53332555767837) (lf 53332555767837)) (lf 3162395)) (node (node (lf 7822230220957683957892) (lf 8855401035659521736776) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 1515699) (lf 9445732841830971326476) (lf 1515699) (lf 1515699)) (lf 15504023779) (lf 3219847)) (node (node (lf 88521223397517) (lf 990890334245060628) (lf 88521223397517) (lf 88521223397517)) (node (lf 103915996946589) (lf 846761398247063578) (lf 103915996946589) (lf 103915996946589)) (lf 1974449) (lf 131953878499386)) (node (node (lf 8338730055520019054755) (lf 7674512142180183867400) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 13490512009) (lf 9445525689442251440164) (lf 13490512009) (lf 13490512009)) (lf 9445872513900345000124) (lf 8264852999531353325596))) (node (node (node (lf 900812294652502150) (lf 7896161319033439420456) (lf 900812294652502150) (lf 900812294652502150)) (node (lf 11611185293) (lf 7305631306099873546252) (lf 11611185293) (lf 11611185293)) (node (lf 53332690001951) (lf 1153042459476590680) (lf 53332690001951) (lf 53332690001951)) (lf 3195179)) (node (node (lf 48930482233353) (lf 9150666047623862812768) (lf 48930482233353) (lf 48930482233353)) (node (lf 12416622745) (lf 8117333085738890510356) (lf 12416622745) (lf 12416622745)) (lf 15504007335) (lf 136349643374616)) (node (node (lf 121508719730829) (lf 806237802793877540) (lf 121508719730829) (lf 121508719730829)) (node (lf 17114325167) (lf 6493992592248802672672) (lf 17114325167) (lf 17114325167)) (lf 1859763) (lf 123159664394326)) (node (node (lf 125906229436549) (lf 8117288043145546956808) (lf 125906229436549) (lf 125906229436549)) (node (lf 1745107) (lf 7674638261661448142890) (lf 1745107) (lf 1745107)) (lf 70927023611969) (lf 9150359765465805717532)))) (node (node (node (node (lf 89070240841860) (lf 9150593952646429409308) (lf 89070240841860) (lf 89070240841860)) (node (lf 97318121824393) (lf 8191147077034557440008) (lf 97318121824393) (lf 97318121824393)) (node (lf 999917328870719638) (lf 7674692308155511570480) (lf 999917328870719638) (lf 999917328870719638)) (lf 141303419248833)) (node (node (lf 10403094675) (lf 7084360466799689891884) (lf 10403094675) (lf 10403094675)) (node (lf 11215908654132681343016) (lf 8117333081340843999244) (lf 11215908654132681343016) (lf 11215908654132681343016)) (lf 70925010329689) (lf 3260743)) (node (node (lf 10671595675) (lf 891811141637423112) (lf 10671595675) (lf 10671595675)) (node (lf 1548349) (lf 6272613645666841002010) (lf 1548349) (lf 1548349)) (lf 7583899689) (lf 98967321215016)) (node (node (lf 8191210140627843104918) (lf 103366106218556) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 14295834757) (lf 8117414157129253093408) (lf 14295834757) (lf 14295834757)) (lf 113643749955258445950812216) (lf 7379400274593406222360))) (node (node (node (lf 1220741) (lf 7895981175048344272936) (lf 1220741) (lf 1220741)) (node (lf 95669055742114) (lf 9445723832432693313544) (lf 95669055742114) (lf 95669055742114)) (node (lf 1827037) (lf 9445732861622180626480) (lf 1827037) (lf 1827037)) (lf 3260681)) (node (node (lf 99516339626131) (lf 8855446067257749012544) (lf 99516339626131) (lf 99516339626131)) (node (lf 33538661720085) (lf 8117459182130410602508) (lf 33538661720085) (lf 33538661720085)) (lf 141302345490641) (lf 3211615)) (node (node (lf 51131384569883) (lf 98415686647820) (lf 51131384569883) (lf 51131384569883)) (node (lf 33538661785629) (lf 7674611231267590848538) (lf 33538661785629) (lf 33538661785629)) (lf 16108011694) (lf 116559775957036)) (node (node (lf 864779649745649816) (lf 6493884492663606050824) (lf 864779649745649816) (lf 864779649745649816)) (node (lf 1646665) (lf 9445723845626832846880) (lf 1646665) (lf 1646665)) (lf 14020102025499227619388) (lf 9150485864056349065240))) (node (node (node (lf 9740061028098481635332) (lf 8486367057400671240232) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 95119232770189) (lf 6493947545257412608012) (lf 95119232770189) (lf 95119232770189)) (node (lf 15101305045) (lf 8117504250012521594950) (lf 15101305045) (lf 15101305045)) (lf 3293467)) (node (node (lf 10268893319) (lf 9150611991234194735176) (lf 10268893319) (lf 10268893319)) (node (lf 1564851) (lf 693635712381304852) (lf 1564851) (lf 1564851)) (lf 1876069) (lf 3383707)) (node (node (lf 103914386186389) (lf 846775146571595802) (lf 103914386186389) (lf 103914386186389)) (node (lf 9298023808194401697964) (lf 7674737332057157451802) (lf 9298023808194401697964) (lf 9298023808194401697964)) (lf 17248952529) (lf 117660629778496)) (node (node (lf 88255274378863047984037892) (lf 6493947543058389352456) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 761937) (lf 8191201135623248773156) (lf 761937) (lf 761937)) (lf 17249067199) (lf 7084306414808068325404))) (node (node (node (lf 94568470126724) (lf 8486466136592473571368) (lf 94568470126724) (lf 94568470126724)) (node (lf 26941189349415) (lf 8191075021639542636556) (lf 26941189349415) (lf 26941189349415)) (lf 1576312652513853470) (lf 3178801)) (node (node (lf 88520954912905) (lf 8855473108646722584676) (lf 88520954912905) (lf 88520954912905)) (node (lf 16711688377) (lf 8117360107336654782484) (lf 16711688377) (lf 16711688377)) (lf 8121016421) (lf 102265050841116)) (node (node (lf 8117414157133615939724) (lf 98417297260580) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 70922862567473) (lf 738678305724858400) (lf 70922862567473) (lf 70922862567473)) (lf 8121131061) (lf 125359358771296)) (node (node (lf 8412526037914533249156) (lf 6493992579054663139336) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 1728659) (lf 9445525692740786323498) (lf 1728659) (lf 1728659)) (lf 70926889525313) (lf 9297969746852769595420)))) (node (node (node (node (lf 2483101701) (lf 9150611967044938924060) (lf 2483101701) (lf 2483101701)) (node (lf 828759099802173604) (lf 8117414143935113560072) (lf 828759099802173604) (lf 828759099802173604)) (node (lf 66526963769431) (lf 9445579739234849751088) (lf 66526963769431) (lf 66526963769431)) (lf 9482761497348356702400)) (node (node (lf 29139004465171) (lf 7896107278036934131756) (lf 29139004465171) (lf 29139004465171)) (node (lf 132503030849705) (lf 792710506137124876) (lf 132503030849705) (lf 132503030849705)) (lf 70925010329633) (lf 3211601)) (node (node (lf 12550660251) (lf 999897532694511624) (lf 12550660251) (lf 12550660251)) (node (lf 68723839311931) (lf 7674566195271317061658) (lf 68723839311931) (lf 68723839311931)) (lf 16980517037) (lf 116559507521576)) (node (node (lf 10625756967207516225564) (lf 936857586157355078) (lf 10625756967207516225564) (lf 10625756967207516225564)) (node (lf 15302459524) (lf 891800693055733792) (lf 15302459524) (lf 15302459524)) (lf 16712106168) (lf 6862945483724127797272))) (node (node (node (lf 2617319431) (lf 6862999535715749363752) (lf 2617319431) (lf 2617319431)) (node (lf 1417261) (lf 6051198665889813790732) (lf 1417261) (lf 1417261)) (node (lf 1827027) (lf 9445624781828193304636) (lf 1827027) (lf 1827027)) (lf 3195149)) (node (node (lf 117108525703317) (lf 9150666030031676768320) (lf 117108525703317) (lf 117108525703317)) (node (lf 103915996881045) (lf 8117504218126684389388) (lf 103915996881045) (lf 103915996881045)) (lf 141302345474209) (lf 3342687)) (node (node (lf 33537319477261) (lf 806229005626982420) (lf 33537319477261) (lf 33537319477261)) (node (lf 139100906021045) (lf 7305703371390492999706) (lf 139100906021045) (lf 139100906021045)) (lf 1974385) (lf 138550008840236)) (node (node (lf 1008911880453062808) (lf 630578720528236552) (lf 1008911880453062808) (lf 1008911880453062808)) (node (lf 5973286983) (lf 7674611236765148987428) (lf 5973286983) (lf 5973286983)) (lf 139105067049149) (lf 8265105198911463276568))) (node (node (node (lf 9740205152083657170950) (lf 9371810772940340330536) (lf 9740205152083657170950) (lf 9740205152083657170950)) (node (lf 11611234445) (lf 693631314334793740) (lf 11611234445) (lf 11611234445)) (node (lf 14832803997) (lf 8191345269503022563398) (lf 14832803997) (lf 14832803997)) (lf 3244321)) (node (node (lf 10671546503) (lf 8265105231896812109908) (lf 10671546503) (lf 10671546503)) (node (lf 1564823) (lf 6936696429023057936404) (lf 1564823) (lf 1564823)) (lf 15369789605) (lf 92369177608216)) (node (node (lf 88521223348365) (lf 806241101060374560) (lf 88521223348365) (lf 88521223348365)) (node (lf 12953575611) (lf 936833390794637338) (lf 12953575611) (lf 12953575611)) (lf 2056437) (lf 136352327729216)) (node (node (lf 99517413499043) (lf 693629115311538184) (lf 99517413499043) (lf 99517413499043)) (node (lf 1513271053890756680) (lf 936838888352776228) (lf 1513271053890756680) (lf 1513271053890756680)) (lf 70927023841401) (lf 8412471988117571960860))) (node (node (node (lf 94568470126724) (lf 9150593959243499175976) (lf 94568470126724) (lf 94568470126724)) (node (lf 11879702695) (lf 6936714439023520940044) (lf 11879702695) (lf 11879702695)) (lf 123710025162911) (lf 3309873)) (node (node (lf 6789122479188201341064) (lf 9298276037806919712880) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 9150449853405299277976) (lf 8117414150532183326740) (lf 9150449853405299277976) (lf 9150449853405299277976)) (lf 7584145449) (lf 125354795368476)) (node (node (lf 52229017165851) (lf 936847140192911402) (lf 52229017165851) (lf 52229017165851)) (node (lf 106115691421857) (lf 6936741471616401489952) (lf 106115691421857) (lf 106115691421857)) (lf 16712114389) (lf 131956697071716)) (node (node (lf 15503532199) (lf 8117306057544056471560) (lf 15503532199) (lf 15503532199)) (node (lf 14295916693) (lf 8117414162626811232298) (lf 14295916693) (lf 14295916693)) (lf 70926084087873) (lf 7822284264148849655836))))))
set_option maxRecDepth 524288 in
private def p22259 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x35c60e1822c9adf027c0ea41d987f63102057c02503b202bc26b83f9074135b602480169ac30e740348901076132fe3188691074d32466b080668aa70e242a982a689d300dc1d044e189c213a42b9439387260df2428c09102251ee601b840307411b6e14180868db30a0c04446d38076013c61c8d6507820e9a368c04f01151b3e21c843b09c215ca10dc0ed1881085e10b821b05c51b3602780848d93010c64846c3825a32fa2cbc42d0f7116462c885968d130ab442846598d121962311c6cf0c45199e36786668abb1b4c2ae46c18da61b4235ec6bd0db51ad636186d88d5b1b0c35646278d92189a355c6c90d811a5636486aa8d0f1b2434a46218d9a1882314c6cd0d690b3634382cc801318a400446238c460022315c62b0011189e31380088c4318840044d6b829e01e219ec3f506790c56156831486270ab4189430f855a0c3a04dc2b101350b1e15582c6839f0abc0e74cb984b232e235dc6c30d7535a601c840109d20e826a9c43b1aa509fe13f82e29acf0f541cf4d658816358e21b8c449ac3011402382e29abf007407680589abb05946adc02700f118ee02c80718d1218ea037c06f001601c26acc4bb07d133fe0208cfe9a7f03bc25281a083f7010469f41f383f6003c0f94d57809a0a2c0434d5587de11226a9c4390ae534a66a9813f1a51354e5388133163d354631686568ca31b3c3284d4f851214e26a6cd4d026e050c58f4d4d975204a45b04d4b85e60e2a6a4cd4714da29640958aac9a8f351c093814116a1351e5cb813516353516109805e8c7f1b3c31f4d4383ce08826a0c041003634fe07783c100b134f601c839e9a77006c36341eb855a07aa69cc2f3037d224e2d585da9123224444085e7112534de14382e29a6b010c01480668baf175c14685389a47348c07f4311855a0da41884d339a6604fc094814314c134ce699814b026e294a699ca7502662c8a698c3030e9133ce25b8cf28eb31d8c3ac85e70ebd34be15683108c9f193c05686cd0c8d34b60dd81b905ea0e32695c3ed0ae51b1e109866e8abb1b1c2ae4c0f96ca0c0c6074d1585123452694c12914b9349e0ed806699f3035467c47538eba0f843a94d2581de017a324c63300c31b3c324405f80c2000402f4d2385be0e2a31ac6350d9219ea690c3710bb5347e30d861905ee0e2a325c6c90c95066e0cd8d1d8c9e1b3432d4d1b8086021a68cc6a70cc71a243314d1786ea067a68ac23d0026022a689c1f7057a0b8a688c4bd07c9343e2ea853890a316a4187484790a20c644234d0d85ea0e2a672cce5037d32962608cf284af095c6524d0b896e0fa2684c013010d198636186608d631b3c3584d0780860212682c16500f1340e14e8d018cfe1a9267fc01b00b51956361865497630ac4157801689432ec425084af17692ec663684a9176119fe35e867e99fb33f467f8495094231ca67fccfd18d212346354cfd892e12b42518c6699f700dc201839c99f301ac03482f9020533de0c3818905c533d6016839e998b0be4083433d81ba1042186c36b19890b16156833d058e0b14186803503be025c00b4ced855a33b2679c55107d133c61ff857299df29ac09a8b8a99db0da41864ceb818e101a674c64100b6339e364863499cb0bcc0334ce389da0eca670c141168906ce0d9838e99bf0f646164cdd87da104a66dc3db154933661ed8c348d1f1ad4366869c8d1b1a3434786d499af04d44e94cd583fe13ca2b4c5690b9d1a0e1b785368c5f052453042b98c5e1a0a154c2a90571334e155834705d6161c1634cd18b06173a165c2ab0595333e15582eb058d33360518ade999704c45294ad395a604d457f4cc98b0e173a663c4cf09e51a063698680998b16b42ed4cc382822b42660c58b059132fe09a812715c532f615582c485930aac1644cbb82c206fa65cc1c7046d1936361864c85870aac1614cb78fae21041918848996b0ab42d48312920303641f684108d1715f43de4685855a0c321c9c2cd0d0a1a2a084c55f0ad2101a080c10905aa04021c7c39305a20e3a42fc85f10a6179c42d48ff917e23fc2f1890099670594658c03300f132be17c8224995b057c6544cab817e32a60178078994f09bc652c03100f5328e179822505ba0e32650c02f02d601e264fc2f70b4132763d2887510fd326e019839e993300cc03d4c9785f61682113c3f3090616ac20882df0bb5088611082d3044d1ef617d859e8f771eec3de87c108321f1243ac2fd0b4121ce17e859e90df21bc43d887f083221ca437c86f10ea106c438486f883e109c43747bb8f721efc20d87ba8f73107c21387b8992b15f42cc4c938c7e1b3c33c4c91810a021c035806901c20db417c8c768cdf0f0c640466d8d9a19b2312c6250cde08b2646cc8d001e073c27984e70a6a0e8429185ab0b0a323e1f78572991b080c100853699170f6c6374675803e084402d462d8c5a19d2644c55907d119ae35e866a990f10fc2b94c858a9a1492641c6cf0cdd3206020805a8b3b15ec2ce4c7f84be01ea348c6cd0d211b5e33386cf0c651a1636b868498fb15341f340bd86e2169405e4c7b81ea0b8a63cc6310cd31b3432744818d9219a205ec4810c0e176a059c0b3017a005a63bc1ff05c507ae1b585ad062107760ee81eb002d31d663a88fd0a16223263ac4f509f2223a0f2c0d90821076e0ed81e5002d) (ReplayFast.packedGroup 6 0x49c0bf84770d6e1ae43288687021e000c1d3427f810a09fc0434e0985de0b1a0f0c1e117a5381e145828d05c537be0e3825903e934de1428d368c97064c0ca82e284ff0db413f41e19552365c3cb802b00862aa40048b930c96048c0938139169a2bf404b84030f72005c0f080ce8c972aa46f78e07087a192a703c79700562aa403a823f09ce36fc1d0464b9bda192a5fdc275010d192e320864b169a1e5c620802b00122e4c57e80eb012238223cbcaa91b2e10f45fd8aa900122e4c67d8afd0272040450d8c4101de05c41e587969beb07ec0208cbf881632fa5fdcaa900122e4c6fa8a1b00122e4c5548c4101de0edc703821100be18cc31f801b00ea093c5fd8c169c0f2f4c21e8e069c1302b40a9c3f902a5381e7038ded15f9381e554800917262d340938a1b188203bc00d80910d26358e1fc80ad0c8e19a47008d629c0b00245c9817d032206742498c449c07320c1184e0182fe043a2d6c04b009a0b8a1b5c039088e111427083a0861f0dac2d6830e9bff34740ce4dfd802607da6fdc05305c537e608086dc9bef02440564df5824e37326f9c1cd09a937c62738d769bdf00840118afd17a637b627387b89bd7084433740f581d20162004c009196203d26f3c03300fd379611b800f00fd375e137803100fd373e336822c8c7700b403440f59552365c07a863b19ea138c26e89951aa503d655480f51b2d35960c58d069a73355c3edccf71a0d03d66f28c170c762aa4004802d079e310461c8d651a7203dc03280fd01ea2bf46f38bd3041e375c66e8dcf0fb5379e016899509ce35a416381f70392354a69cc995001218ec6f2802d0086019c6f38d391bad37a60e580169a73355c10f84571a71379e0218215043233dc04181b703720d8425f838c9bcb18ec6f1c0430db5378606380c90b1a32f26efc58b0595377634386b29bb719fc14c4dd988160e9a6ebc9951b8a0e826eac0990ae5374e2ca849711c937462c385288c772aa431d8d969b8314343f24dad851208f231dca1b1552370431d8c17042636b40048cfb01a22bf411087d91b9f04b46e6c43d169918ee6d0863a9b97331c29b463b9872286c6d6854f0506355c6208537198e18ea068c4e71a79032e068800d0195372621d843d1a5d371e12a82369b830f545548a1b1882368460b8d9704260edc00d89951b8a1ee457e80ed00be18cc31f843d169a04b403a824f1b822f4a6e2c4dd09c6354a6e0c4e7007237041d04dc3888a15ca6e0c23f1b7f11742944dbd851232e26ddc5231a1317246a94bfb847e09246848bfa9b7304b46ba463b8082006c3dc8d6515fa0e9c076863b0d3535fe27380391acd35de1318d9e801300246bf80271aee30e402483cf00d2068c3664d779afe00240b28c431882341c0be818b1aee3114328840b091a36de35b84769b6b0e7c1ce84dd09c60fbc22085729aff35fc0048d85808636ba6bfc0091b0a1b340d1802d1afd361661c8009008636144ca802d1aae341c36d8cf7034e068c0c5818700ce311410c82fb04e6310420a840b0f56229c21688a89b67170c291421b879e139c67a40098012086c5fd8da784be326210dc009194e2f4c6c281c3043630e402786cd010e05f413a8d770cae18b4116421b8012329c5e981c31436057c57e801d029e2d340488d85008218843188665194e2f4c0e1801d0ce6369c60b8c9b041a0edc10d805c9b630bb41634dab85da1634163467384d23262004ca1b155219cc004825504b2305c5e98dab1872013c6d7c289010d36ae6c28123003636aa004c6730012013c55486db04e600e427383a108be365a6d6c3cb188100265fd867315520f6c621845f00121b4e13986938072054e27383a0801319cc554826305062f4c0e18a1b1872010400d812307b6310c0b0815315fa2d34048862300121a4c32a810f02fa020c3698c409b4b169c2b94d8f8c0a173a339c67317f6363c02782890472022c08d8d7a9b4709d414c4d9b809e09ec0434d8f8ce62fec6c78bd314362aa400d8d85024630e40208d9b182e083403a864119ce016c1e08c409b37363c5e98d9b038209ec11b4d9b9b3630e26b9c2210e2519ce5548da3155236946b98bd303863614091804f0d9a021c0be818104ea2d3411680910ce619540874da59ae62f4c50d801b1b0a048c61c8da5182e36ae10680750c82339c3374da9810a012c1714da789ae08440eb4da5987235cc5e981c31b37286c6d182110082006c6c28d9b03ae135c6cf4d9b8cca18840488d9b169935ce50d801b1b0a048c01c84e7073e0edc6b98c411b42305c10980750c82339c02f80ed1b472bf40b08d969b43013c36d4d738072139c1cf83b70742286c00d8d85024630e402080750c82339c67f8059041607cc0628d729b3f153c2924d859b0a367611f8c989b0b2aa411f8d8517a609241278bfb182e342613d8d09046d36166c28aa89b1f00e427383a1038e36440fc81f505da363a63dc0fd18f5366e0a98d969b33071c11d4d859b2e08fc6c24d9787b6310a6cac4771b271aec34b4d9189c614a42c283a09b1f03141634d8d8b0a173a6c5c3f9015936261d48d878d2218c26c2c03909ce14a423383a09b0700bc0674d8187e2026a6bfc3cf009201a26bec0910262043a6bdc5af062135e606d80df002d35de091814f02be2d3457e8d758122043a6b9c21b15f9)) (q (ReplayFast.packedGroup 6 0xdec25881a09c9f0f341ce4e4d896e38f2725c585080d392625783c701de391c1ef4dfb83161b32295c5c50a5522be0288dfa8ff7002c04547b186061fea054c4ad07bd029e01983a08147029c05480a5014622ba3cac54707bd02a63ca87af01521ec2723cc3900bd391602783b09c870b7c16881069c8301046ec4dfd801637f200ac01503ed1ffe01683a0814f1e543f980a70ffd22b60b2807c912f05bc03f489580ca0f5219bc41108410cc601c83a0864f0cc419b832711591f9e44a831d0fce0c643f5431d912a0c74191889691af235c43584fb10cd38fe1318526912b1fa444a832d1131360e71f8a9a91ab030c46a40d381ae034c00b4a2782c2100c01b80ce8d470aac1588d828cab195435148e58a96149a46dc02111b5238e06e801691bf13b41da48db9b7204b432a864300e923562c682c886d30db41b4823c8dab0b3c2cf450d8a1a23522dcc54b0a450ce623483951c790ae62bc8339055216e415c86d491af145427f88da911b13f4289851711191eee01a80c68b2f165c3dd83bf078628aa3ddc59718aa0f2c512459787760f241e28a2688431eec2cb88d70842107447148d791c210a447245978856165c21288de842f00d406580c90556085a286c50d11ae145c284888891af1434447851111f5143628985190a1a221a46ace4111ae235428788dc91af142c28a88d69c8321a4435850710c938fe551840b153d38f62a883e29c770dd414b4e39823e08f271bc0df01aa01a271ac0271b2d1b2601686c89a7f00b469f4e3380660e72718c40b1c1538be0c080849c5b01041d34e2b8756337417084f28403005c5d8820105c538a614681890111389e30e861b0af61ef2712c4bd07d1388e02780868b53161c2d48d2f196a0b441b38cb9197938862d285da9c3f153c29b40f5803a03d2708c40519e1334e66981f29c1b062c0424df587b22a626e5c275011131161fe85729887070c3114c4187ae30ea61cc0710d4d305e31986310cce1a440eb84f507512f4e0e181d697271a1c3504b4d8a9e0a0c6ab8dcb0a49286e1ec8008899f062c36c41e1899e0eca004c1e10012048c65841db843208540ed8217812a0b8a0a9c00500b500260f08009196102ce1ea8c9a8013085c05981e102a600bc0048d3f143500260048b9302a6078410b8c4101de02cc622816b1886124c7068c98842f02cc6228c3903c2054c0aa8b4d00122e4c0bf816b1886124c01782170086310420584770d6e1ae43288687021e000c1d383b7073a32ac03442179872085c50d49958dae075a10bc1e1016631140048b93194e2f4c00f8c4103270f046fa40b3932a38440a981e10812341c0c98217182e346c021816b188600bc0048b931882129405982e301f6019c17982fb088210fc6b1847d090e0e8420280b90ae6005c26985350a96311c1bd8e1d8b2a22e2059c043040207f40598d349c37064c0424e11943607840a9816b188600245c98c4101de129470d8e111c1b07841378e0d17a5386e0f08153132a00bc7024e1199320782706c01f03c2054c0aa8b4d00122e4c13486cd182e05f4106819d0cba197c3288ce7021e000c02b4e0587aa36d26e6c4cf0ae51e76106879c9ac7110421f8d8a9ac308040e74afd9a0e0db468d4409832a341a0f3c15b00f107660488e0082a72bf40f08009172626540198153188610240ec804300f201ec0ba8aa9188a124c69f8c391ac2326c035806903ce0be46ab8e0d043d35860048b93076e3104075840b0866341c354817d0c5211da69fc043079e3582554c1911a0d164e356869688132aa4027815303c200cc2048c9b073a0ec42c483ed080d1026554804f00122e4c57e8a1b01d2054c62183b7188204041fd84a51c22305c6b1821302ea017c31b86610d5a381469f84350866022c1b9837b0b26102462383b50a5e14cc30e844309892aa650d81e11552326c4ca8dcd1c33111c2228d8a9b9b00240a981e102ea32c2554c00917260edc57e801d1872010407a86370cc218cc35880e902a6310c0f08033132a2aa470286d9182e110c622849303420dec623854b088e11146c583a10a460fe42d884549b1713742718572955300245c983b715fa007407a863300c203a40a98c43169a02440ec80ac82a7078401989951552054c364c049079e0ec436483b282a707843cb81529ac7305c0f0803300fe286c00e83b70426017c3c98633044201840ed81e7011a362c1d0415395fa286c00e8009172607840198c4101d62d3404881531ac60e720a9cafd169a024450d801d001204045c98c4101d60edc7088c170426017c3198061015a054c6dbc2210dbd054e0f0803302a52aa66e68aa9188230e457e800917260244683817d086e31147008499081619446db4cf999f201a2708c67303c1365e134807a9553373450d8009172630e457e80e9003a07840198091188207ec3198061015a0fe41ea839c8f2f056c6584217808609fc10b8e1083c31e5c55480091726365c09c8afd024e2d3404b81411886048c0f081d10052100c3dc80c9019e162c07d8cbc9b2f2aa44ca8d9707b6310c70bcdc50f71385610080869c270b8c708c0fb1a69383e07084149b2f365c55483db087a310a706c043010a01ac0c6818f042d365e57e8b4d1552365c0488aa903c2008c3cb8009172626540168c4101d637146b183a09c17) (q (ReplayFast.packedGroup 6 0x2c22778c617071d3b3e0758ece9ddf198433e4eed895e12a46174eeb89e20ed2774c1291d8f0c0c7634ee7812e065a0a9c15303a93b960e484d49dc70c0c09487f89dc304a40d04edf89d6174429e4d9585560abc0fb40f3805203cc04a80c8989b151c62642cd8486365213cc219042a0b8a13bc27704f20b3276ec40b1d993b6e06a82e29a6f005c04a8d3681cb03cc04a80e49db305fc68b4ed7893a128270dc2431c353b5625783de9a2f04a468b4195832a0a34368460386f6180a6f2c16f04b6379202bc66b19ce015a769c28d032a022a0cfc37b093e067a0abc09702ae0322768c3d714513b3e09d81a08c9f03a475e81250122193a766c17f08ed386e1ba8303053608bc33b4d4786f60a72699c4ab06f2067a661c04300562ec263bcb611d7a2c2a361c6c318ee04e40a38b2298ef1b0c6618ad895bf01cc6998d468713012c70d435b870a0d6a13fc04f0d9a061c13f42a5827e351c2218c4e85030a040a5814715bd0a065cb814515c5020e14081890105037e1418c771c52153c29c80df054a15ac1c485da9d9709542924ec9891e129c5dc4e9184ce3a42763c17f02213abe13d823898e712742598c729d2f08640334dc3888e370a19fc1f9067e14a26d4c595086931de0c580888b17162c65e42a399ee36a206fc283133a1b6c29c82a3054a022406f837105e631da730c5c51c41387e0798d34864f0afc0f942e98bea0ba218ec3270639235e00d8e60911b223446b499d8506387a2d4c25d13390cfe19f85a899bb0d1474b48d585de235206cc0d919b91e463c787630bea1e42754c6210c62016a628c4b9191131361bd829a8d071a0c29a4c47878e357a118c6650cda08c25cdc3cf19e92ac61e98cf494470ef472a499d860e08e2456c27100f5068e0d18ab11d52267462388ad14460f4c688899d188e22b451183d319f600b472d4b558932102c23b4b03896a0fa24ceceaf0347068c4568a23133a0f4c623499d933a2d544568a2317361a7c32883d71ab63144091816b16060244626810e9d8b12bc761c0eb033931364568a23183f05f46834b9b83460edc4568a23004e0f5c6288b9b1c6a313460f84af1cd1068e45681a314453b0612f807e933b22b45118d5b115a288c68380271ad6010c4ce8d1b01f6056c62883d31d753afe05a80169d7b04940ec4df784de14a2682c1251bed2e6e6828b9a9d571ba4212876e9acf15fc2cc4c5384421ca202bc057000a075a61fc4810cf5300e31b805c97b300dc6b348ad980600247558c531d7a22b461f80411d86314c4568c3f08061a4c73a8bd898a722b461f8ebd008218c43488ebf18a231346ec843718a53afe6018eba9bd7174429a4c039d7e2ac464c825f1806329c5ec801f047e19cc0198c1f04263b0475e88ad187e01046f586330c62199c3488c4d0a9a2f4c6ec84d718a611041d08d8d0a453b0675f8ab1183e084c02a8ca7196632841108b9b160603a408086de9d7f006c4568c3f1d7e314c760869b00e237ac69d8bd9183e139c2ac82630a493b0e5818d5f18993b064568c3f1d7a01046ec8c4c9d7f0f6c21b8c509d7b22b461f83c1189922b64568c511d6e3aee1eb80089d7330e47414eb7879a31f275ac5a70b9d3ace1e683e69b7f03a43c948ad9b7e0f344568eb18ab20f9a456ceb11b7e0f34456845707c522b66df83cd01a22f6460f820d1d62100c4568b03189a03b402a851d04420e7c1e5800b0f420ec421b8900915b2f645818c4d01da01547598559183e088410983cb106a1e841278101115a2ac2759c3e308c6149a6dfceb108723acc1098211183e2f6427382631b7d3ace6268009078e26742018b030876362c7418c39086e11746298523092a14fc1ef4eb19d62029c72c8a1b15613ac64ce8dc49d5f0f645584d7b805a0f3c1ce411f823e35ea756c6d703a93aae1eb8c509d530f6c6284ea787da103a752c0431a0e00b41e983e500d306ac0344ea38aaa0f4c1f34e09849e01d20d1c99d004e356c0218d071a3601a40d180fa9a930d0411983670d111a3604b81208c5713041f446119a6635222bac58d018638221bec66b0c550ba61748575063e168c1be868d0b6d167630882f70b393a861b383149d3f139c0fc422f8cda08ba71fc54f1c7d0b262a683e283d30bb42c581e905913a76273852485e3160474e42c785e20b1a74ec2f10b3d3a6e178858119793a662aa8e249d2f16340628cce9d2b3a545908135175d3a56093814116cd3a4e1ed8c2e9d2317342934d238262297a67cc0e3075a33720d7c2f5035e348a07dc36d00d201ac71b8cf901f607f4171406f90ea325c0374e8f86920e3a741c0ed1d053a3602780169d17070c1184e8982aa32a2743c24d1b293a160778e838796017a740c03104d601ea73fc0910ca2044a6bac1251ae90b0e17782c29cfb0904312c1c30532189433c4e7b860608c273cc3fb086539de205876e9ceb007c6f54e73804e01ea738c303026e044a737c15b1ab539b60b180769caf09b472b4e6b85de030c0824ce3809e338a734c54507bd0c2618482389ccf173429486cf89ca1b3a6ccc2591b31399621b88929cc709c403e4d9586ea0a721d3c3c10082102c6ca83a69cc304fc03a4e5f8cd219b4088822b1cbb05f46e54e5b808633e46834e59879a0e6a72bc1c7061208ea72ac0410751394e25a83e49ca3) (ReplayFast.packedGroup 6 0x241c021808b086e065a173c0ff1306253c21e89230a960ae416b82db06ae1e7429c85d10baa24ec0cb849d02fe11e43e8816d12410ae616b82cf05b6260c07f879d00b20a3c15682ab0246253c22585cd087a0d644918391024a10dc49d8197093a05fc6f3854b0bba209c414882d05721854173882a929f03fc7b54357930603fc1ab85cd1ed90d5e07f894f0a960d5c1ec893c86af253c4c182ad0556016414782d7059e152c1c883570a3a379c13a89730f3a03fc2598c4d0cfe1a941ec83df07920eec4838b9b125d253e1ec8de700b2260c07f894f051e0b64167821f124e083c3944d019a020f7a6f3c54500b12666230811702ed260e02c879d13320dd4147898305ae0b3c1c58f770a3e1d7402c854701fe0f6449e85c31ed5266607f8998930703fc4c1899987b224b24c1c0590f3a25cc14782d7059e0e2c1ba873292e703fc02c823f047625cc4c1824504a225f24c1c2d905ae0b3c16d88e7048624b24b9c23f047603fc02c82d905ae0b3c16d83d911ce09044a7892692bb1714291494f807209b4511491d84ba08ee15782ad04751e7607f8f688d47329c456897281ff1a8c74080fe8dc3049476240ff8d4609c407f416981d21b7a07fc95d00b20a3c351803305b20b3c6f388970dc205a47aa821d07ae0b6c16780ff12d2253c48e80e90f392576351803300b208fc44b86e104820f5c7b989828dc31a8c019889707ae25e207ac3bd01e91a8e7aa899907ae016414782d9059e0aac7ba821d0dc225a4486895d0d4608344a087af856e1c5a370c05913323dd416782d9051e08741eb82d707160dd438d86e1041a247416782db05561a8c07f8909056e246c07587ae93330f5c7b88059051e0b6416782db12c226647ba86a312e6010c48a821d01fe3dbc10686de9eef0ab415587438e861d2419287608dc301641ba8f75059e0b6c487810712ee03bc3704f73855e0ab47b94f75806609bc5114f7384be08ea351c4030d453dc60198bb09edf2454074894884cb09940ba4e9f806e36562018d9493470f6c4d14a23855e0aac74f405980b2288c3398f6987b22492511c0591bc63da47ab8de305b60b3c15782b11446013c00b803701fe00e44a68f7100720b6416782231edd3dc61ec89269edf084436f494d81d203bc4a64a2394463dbc1de8f709447288c01b8de3059e0b6c1ec81071b2a100c7b54a2394463dc61ec892e94473dbc02083d9124203d4318869114453dbe6f18f569edb0f647b5c3d712713da6339805892230ab4155890b1222243c48a8f67856e0c0c3a04f5787b2241a511c92f144613ac4ce4d6d87b2248202cc0591ea6244a20bc2af056235b202cc417128e3d9c4c7895f00b20f1c4c540599eae03a400e82af056200cc00b803b00b218cc3288ebd07ae25540f3898c882f105c5d8802f1ead105e02784169eb30abc15880291ad9105e7b38f590ae20b6c20b8987131e257c16b843d12aa065c0bf898b08161c2a351c16b0d453d9e21b8f589ecb202419287f89ec7132c21b84cc9ec30b3c16d81069ebf01247984ca982d232a27aac2af056200cc7aa4f5d820e031a7adc27100fd3d661eb898c9eaf0f644954f558086005a7a9c0431e613d4606482ef019d3d3e0938b5881c303842084f4d98d2124c6354f4b805e365a7a4c3db18153d1e2738bd89e8b0e8c7a242f585ea041a7a2c3d519f5189e0e186269e870e8c6bf4f4187b62f8223cc17f08f23af279fc49902fe0e9a79ec3d913613cee1eb89ee9e730f6c5164e8b8d2e1aec23a462781220c0c31386711d153cde2c382ca9cef125473b4e1f877e387a79acea501f53cce26b8bd29e6300b45d848ed90ea23b2797c3d714e93ca61ed8c609d9b320c6b84dc7808638ba35fc4070741196632c86be903b0f5c55b47f587b6315a07dc02d07a603ea35cc81d0fc6074c3fa40ab804a04ec15b80aa8d0f199c32e41298932043e205817f1d9a04a435b86b90ca21a1c794810e91d3248c171427b84f6371a473c92905c521de43b88e70a2a23a2796ca91048e2a9a23cc6510d6e11e2795c929048e24b2718c12d16a1387e24c8e308ad3158c2b44ad395a604cc0a58ad8874b102c1d24e139c3e384a152c141054931ce2548c7299af12ac63348dd99ae050409389e091b3223446e88d90a0621a21a7c34f01990f4602483d107613ca60018dd89e4f080410282e29e4b068c259849b173139ee0e18e7a99af335c4f74f0b8b9a14a26cac2b11e15156e2ad8d589a2708445e94bb9806a3654009804b1a252ece5d9840b17713c061558f008bdf17443ac85e90bde1de2791c6911c5937ce2768df29e43059c1ac440d915e10341da4f1f85560ab41aa4f1d828a052c5894f1b89720fa22cec1bf0b3a11a278cc4690c3e15fc4394f17865e1cba65dc0f719753c5625d8e3c81f7010c68d80fb1a0d227e205889e9e2707ac68a4f1189323b72773c303045d3a5e0218e971a71025604a8ee69e1f0dec0d04f0d8392005a785c2ab01993c26144808a9e0f143c40e4f05824e3802781c69114453c0617582e29dff12cc1ef426b806209aa77ecef91ad53bee076813101593be60058e2e9cdb021400880c705d606da065c2bd019509ae1358e6c9d2f00ac07e8e969def07f410f4ed986ee2eb2763c1291d8e347476c4ef58ca238020cdc17f03363af2779c0ef01d2)))) (q (q (ReplayFast.packedGroup 6 0x4940748dfe8ea70dec2a1875281f712dc06dc0fb00122abc07d8009144225f45808c4f033220a451080270086341c57e879700f6065c06d80d51a4d2c0607d8eba90532f5c5108e35183a083c07d8009144220a44becb991aba25f2414c829160203ec0048a211c6a30742a28d07189a356c0be8679022e19446ba8b52905303ec0048a211c6a30742a288291732312c1e28ed50d4a19fc626c0271a3601ec13a823f053130f600f820d00b52d360e484ed09a9288607d8009155e28843398c1c944303ec0048a21155f0f645574a2194422d341068ca717ad2d365a68b9901f600245108c4b180315147244b4d81f60024659897d87ae313a4bbc26f0a4903ee4bb8aaf12fa313411f80fb0346329c12f855717ae300410781c307ce0edc5a68eb307a630f451080411cea007c60b4b4d81f6068c2ab83e712fa25dc5578ca717ae083c147872907a6088207dcb4d12fa31344bb8aaf051e03ec6278ca717ae083c63283d30442312c251872298cb0fac28e8c9a989b25dc64c8aae969b25dc5578c9912ee2abc07d85dd169a32b42634b4d960225f44bb8aaf01f6313c6538bd7041e150c2ee8c4b0b2a0fec5a68c971ace1c7a5a6c7870a3a0f8464d4a278a6a1a0c449499b86f6068a4c9c0130479260e2a18d4692fb307407d8c4f0ce60f6c55746d7803e0104077805d0dae344a4bdc56d0ac2101a4bbc0fb07b6313a4b9cc951ace13a22cec3cd1a2103ee07d8b99053f12f449642799b5e0a240098089023e08f20c4ce25097a03dc6838d1b1a6a32ec0c3818905e609e414f41fb880600dc72740f3897a058421c80f701e6167419b40fb81f632844bb40fb955e10f45a9812712ee06644cd80fb080600dc6258a211c9e006c61e81fb0c6618fc03a8973047e2d3460e497792ee2abc5808199133603ec6588a21020225ec1f284651c6525ee625801d01d210f45a983cd187a07ec31980611a0a0fe4053897b0976068c64a85950ddd25ee1f486e90aa212c40d14977887a2d4c0cc807302e2312c58081250332266c07580fb1bf125ce03a824f0d262f5a482c3cd01a101a6683804300d1240e2e88474918b0a2454a48c1917623fc2fbc8bb0bed17862f088ff117623022f0c5e50bda178446245f78bee241245dc5fd0bd222ea460c5e50bbe230245dc5f51205179e2ef85e7117525be16d857108210a7e14f8ef692bb12647614957878201047208d871abd255602783b307ce254e2978086929f0e0c0df49479bb2364c5aa46e182fe1b8468e8ebc928b362c64d45538506154a44bc271112d05be0b78cb0928710fc22085d50a96239429285350b82373249fc2710b8a2392496c54d07d11f9e1388c988bff16bc18945fb803601d2195c04301150c8610184d309e50c760e38d3686371f9c18e83210fe20c6c3f9432186560c843fc45eb8bf617ac45c85ed11e517ae2f585ff118d17ee2fe85fb0bca22f206bc035057e07e206ac0d501ae0212098caad148a04c452c4911922231bc2478c64924733f43b7877908361da23b0c5df0ec124862f7877c9223124424d8c60921333f46388c63094e31b208ac0db022a02e46c048e7810e0db4042482d89ce00e40fa482b8b862392414c15f1ab51c56099825100e90fd62558f0e81bb0fd406e809a85231ca438d82910e29209e02783b28fa30ab41588181029a04823d7c2af055600d40fb46e78422083c48946db82c6398a351c2af05623a3230ac21f00cd151e3a68745064a1dea173c2d9059e288c0a882630449044e27d85150e4d00662a3801907b2044a0cdc23f0476066a0a8c2af0556139c0fb4113855e0ac400b803b1ea601640a882e71dfa3dd43518f73196232b44a9890f12de048c4a183030122044c3298ce7188e25da173c151055e0ac400b804f1ea61594167857105b6241c49789270d26034467c893705ce2484203810501da10dc373840b12750b9e02c82ab056218520a8c2cf1ea60b640e8821d055e0ac400b804f0076016415582e7120e24bc49583bd003e083402d87170c661b6c16c82d7059e0b6c15b892d02a2247449187d111cd0b9e16782d903a2087402c82ad05563bf47b988ad195a0b9c414820d104e1c5c38c87af1325209e1de88269053244448442e7930a25ec4a382e712a9209e00f82ad05561c5c38c805b0c661ebc4a4897d12ae1f460488c428f5f0adc4a28303127d1e7620380a682db0b6416782af055605b22a3c019055e0ac400b804f0a8d1b6e4908615944e3daa2a3c56f05b213cc4ce4479879219d200cc02d006600647ab4151855a0ac40c081510241006600c8033006e35b215cc5c504e5006601c802d00660b6416782af05560f64493801904f6247410e892b125a08343d74019801600cc1ec8039124e0ae401682d905ae0b3c16d88e70db60874495820d08f22fec00c4479924e0aac139892d06af0adc4174019806600e4493820d038600646e786770cca0a645e9853f0a8e135c4ae893c85cf0ab41558f668573016416c82d7059e0b6c15682ab047e08ec4738f2b048224ac1c2835502ce3daa0cdc19b12e209244bd419b849e09144b7416d844a07c207fc2af055a36b202cc3d900b2151407f8f6b00b20a3c07f82d7059e0b9c1c8879d127a0dec15c898306ae0ab415585cd087a0d64491816d124211e40cd8437127511e616b82db01d2) (q (ReplayFast.packedGroup 6 0xee41e081fb0011056e0ad8a9903b2286a0fdcf35141907660ec8b3d089610f460d41d98dd2036c0ad8a990896306c09381d902fe3af47008af1000607ec4a38c1483b3112c60d865319ce119457881d902fe2d4a232c15b1532112c60d81fb19f630541e98d41141907660ad8a99024e112c60d843701b619a432d895c82b7112c60d8ca1196200cc578815b167a076421b80db02fe3af432886b716aa30541e68e4f08ca0f920ecc009095e112c60d8cb102b62cf46508af101d600cc24480e5182a1ba406d81d90cb23b72374c44b086e306a244c00915e2112c60d8199130a283408088290dd2036c2328d630741112e57d83d70012112c06d8c990d9228345108c9b0a3a0f9a225c3d70012112c23e892c889706641ed8a991962112c1eb8009088605d43648a0d183203bc044848908f614c41f4448987121b3421f8413088230643648a0d182a0f04042804d091212dc1c781a3183225cc2ca87cb10aa1eda3e5c3e10a6a331c0538cab1b1a17843e541d9804e1e5c03c8ca1167a048c0ec8af095f70f6c54c4a2194420f3460a4a2189260edc60c80ef1732102c0b083a70d2e2a640bf86ad167a28847448af0954b255c5784a198cd618e473a499189321b5a4aacd570506267466380890a7202f429149118b3232542bd852291ff0c3429d465d83421974358845491ef0fcc20744318816125c218488997662e920a9c01f0cf219ec3338ce702a5221e32b8bcb042627fa32bc20f04222852316cee90cae18b473d4855995638ca326c3bf0c991b5e0bf83bf1dba251c35b80031de919d620280a68c9f13440e7447f88fe383a326c2110dad18de00f8d128c43073c201c56d0ace112212bc4ff09ea21520f3c4ff1111042e08581e7110e13dc44541e78a1e140c47b410b8a2a13ec2838884812b025400b40f3867a005c1d780e3082902c616e82d1043901760588a1900ba0f2c61840b180ba34dc6168c3107720394612405d81e630dc4c8815d185a01740f38a1880bb02c457d810b005e01ec12f8403179e007c0588afb021605746168e89169232a40d18cb1024600bc03d823f186232b45c780ef17ee070c18182111cbe18c402e825700820f346124403994e042a12bc10b01e630dc4888c9a8217042c552418b8972062c1c4808907d223fc21f841283cf358c55841898a7214d410384f28217042c079c0b115f603cc6128189154a0f6c1ec8c3503f630b20c4c0b115f605746168cad01e6309423583cd03f6131c1f2415d81622bec4c8815c821f00dc6c5839e81e702c457d80f3154a32b45c78c31077e043a0aec3d71c2e30d2087c49901e62a940588afb1d1232a45a4810f034503ce1ec8c2d186203cc5c7816102ba28620b0c01b032505760588afb07a633ec66c40f387b230b466c8c3108d602c457d8991080633ec3dc8161097a03cc23483b71432169c21c815d0082138434d8bcf00e219d20aec0b115f626445cc8189143102c60ae8257154a02c41e98cde8163079c61a80b10c423444616462199f2095e0ae80b11aba30d40f3cc8102ba3a94058415d8162095c0ae81e71a2230d212bcc2d19f2079c61a8cb30161079e6408cdb1432095c612804118620f040f3425782ba25520f3c0ed003a02c40198cb3196235ac61a816316920fec0d180911df6191c32686690c6e39c402e8bf70422095a0aec3b714320074058815d154a00cc61881e7185a0f346b58c2519662d240208c350122357c1fd863300c23bea0f3ca1902ba2a9465880b102ca33f20aeccdf079a30c46128957021730dc1ed8437186902c604e8b8f01622a9409c810b03ce057461683d3079a28646188101184a03a436e89571a4e05ea0f3c6211a6e079a310ca1902ba30b404e80b1171e2a9409c810b01d2188461b80211862064c4aa8c248c43394c0bd8df88217042c0f3415d816233e2085c10b186a05742a68b0282bb30dc0ae83d3079a286461889571849057661b810b186a264469b815d1b8a0e6a0aecb8f01622a9450c80e9021630d409c809d07f2193c0808b4902ba1b720f3c0b119be2a92085ccdb01633474658812300662e3c61880eb1a7e28646a38eb3184a0f0402081e7186a0fec0858b4902b2329c0d1801d179e0adc058864d1601042e6188b8f0066347469f8a191a8e3acc61281e7186a0fec020801d01d632c464c809d0216024468281750c8e3a0412d8621179e070c5fb41e783ce2c0c5a48f3f186d354628e8c989a8f153468e4d3f9a3a34de4c88f349a3b30b40198b8f1a3a079c5a48c310dc2349e21b8c369a3b30b467ec3d718692e4e5c983de84af095c5e74cf987b22a9265dc0eb1a0932061eb8c2c98db0a3404541118222354411549119322358a47fc53109110b8e15582ed05c5230e2358cfd122117ae2f588bb8bc223fc45d88c298cb0b4c1708106989f01041de8ea8989b007c1068c8080db00b41e7804900d9312e109820f13f105060a0813915fd30766b28d3e905305fc4144c01842630022f0c5d10bc1179e2f485e685cf00e4173464f803a193a601c1991dad0d762548ec885d30d741744b4d89be2d320a8c03902a1288e01c8a228d933d4c79a40e59ea61b22022c04501c9259602c896497af09b47334b99878239025a9c43701b52c061088c02955f15041ef4a21891a39e24becd571c520a8a414cebd093a) (ReplayFast.packedGroup 6 0x1594167859f0ade0f3416c84f305ae0b6c22184b9096e23a44928107127a03bc09585950f921f1c3cc84ff02ee1e9c1338a23044507c61e982d9059e00e41cc822303e10abe2ca80ef0ddd09ae00c8673126603dc1f341b5836a25c417381b5198625c20dacf53036908762f088c1119106d616c81d1059e08740da80f70aca15c416d86e704d6148400c8989055e0f3466383951316167c209898710de0afc02e859510f6102c29a847b131d0afe4c58913059e0b6c26084b712be041c4c780ef08161e8a157c01905b20b3c10e891301ee0ab415582af13160f2c421884b10d221b443585790b460c942f885490b6e1b0436242af8aca1b52135c2d903a20b3c10e80f70aca00644c481f10b3e14320f8c0f70ade159416c82cf079a167c279810a836b0b3c0e882d9043e00644c481b503e203dc2b282cf07a6167c27e41f18ade0b647af84f2836b074464c892b033600644c482cf05b2087c07b856f0dce149c0da883909e60f341f1845907b626320dac0f71076159416784fb0b3e20f207bc0f7047e153c0da8a23033506d62a780f7047e0b6416782af04d6249c0da81f0855f153c07b823f047600642a68989048225fa0f8c2af055600e40f8426b9b3a03da102c85f1122178c2fa85f911e507be0a8885c83d30f3441341b5998608920a8c2ad055621041928848820b0ab41558847055a0aac18f832f107d03de2b7856505b20b3c0a88f530a9e15342a58f73003203dc65382251312166c4bf80c112ea06d4279899f1cea18cc333863709ae04120dac1511aa2153400c81511ea6153c65389890182152c16785650b360b64112804f010e14bc08241518a9a05442a780191311054629f856f05b20b5c167828f0a9a152c00c89331ea6089407b821302a2013c279899f1a7618e433f829907b609d44d38e650a79054610980ff003225fc0a88975010e09d431241058e561c9c27b8724820714bc71140f78032153448c40c18426083c48740b58e8e0c643a840638906224a023c04705de018c08340778ef21dec2ef877c80d7049c5b540638e160b0c1a1834505de018c135807701823302031c2c3070e0dfc1c28063008e06d41788343068a0cec1a382ef1cd6041406080b5057e11bc1be820480c7011c0da82c3068a0d1c7358468808f1c2c177806301ee33040f781e905860aac081870d072a011c035410380c603dc38582ef0d263302031c2c305de040c031411382261caa1c0c5090f0d080610087e5101e145c411420184021f6428987e28403146428a880c80c71c2c1778cc111aa030410080630739080638582ef198202d406082c306860cec3b7823905de1c2c66080b50182005c26882c31c2a1da20f3cb47025a2be2081c2bf020506d617781b50206079c0da82ef040213d41e98f62840303040da87110739079e306861705860e040da8f0105de040c17780c1016a079c100853a8eeb14543f742058e72081478047398e722a1c5508241152d1ce639c824f048a2f0239ccbcb04922fca1b0cba11e9e2ada100c3610ca2080211ac6c3046a2984526812514e91cde2d58c86846b08d46658a3c846b04f40958a3a840b37a40e58205046911be39f873d06fa1ce423787390e7a109c39b476f86c208023b6c43d0872026a3b4c2bf039e056a388c2ef0186040a386c37f18f511ce239873c8e170b0c1a383430a51112e4db821114f90df61be844a8a07292c6918ac488a7140c229881e8a07140c3ef84f70fc1140e281850f10351bee2d38cc88a23322c56444898a221222374c6ff0e06143c37845118dd214446e046e9903e14643ef46b7836a3bc2244c4891015196640b88150a1e1f72329c4a1180612545d74451839215ca1bec12308a20df2239cb670b2a2daa237c5f318dd11b6239846f0e2211b438544718346036c24d800888df11bc23887748ca30d841028f008c8f230c484463b80a63baa09bc3d916c104c609b813115a6051c7184131826e04c2317cd29001111ce3be876f08e61c32280c3d9159513f627e88d9111a140428c888a85870b0c2bac5750d25142628187828227044c394450589fe1e1227ec8d9111a23f4282888e89eb06d4083413789ea13f451d8137149913f6097862e89eb051456944898fb2143c4074465894e12b46244453904213e43f241e78406114a085c10b18ea23ec0f388f885870b0c177858b0aea13a2229c20902b5114622984510ed1113e227846509fe145c4694465889e219427e8884889f13d4285850910cd1136226844f102211cc40c444f88e211bc409444d8f9e1f3423687d288970df437e844d0df50df6382876d089e1dea0ecc3ab0825056e0608ebe829f37746ec40ad82b62e0c0ec8a0d06fa036c2258cb3196232b460d8123029e2bc459e801d0122306407683fb015a191c33486911afa2e640be86cd1829112e54c8a1b1832056c5c18afb1836167460a81d9141a0df406d8aa515f6306c4c28e1686fb0df4004815b17060f5c60d8cb31be90df60ad8b83042b12e41f283cd031507660ec8043042a00b4035421587a6112c00441d982b62e0c4c281d9043208543ed41d983b22a641be8a1a889707646fa437d86fa07f468d437d87a6010c0ad8b83043e03f431d41fb83860df45e941d982b62e0c6ae8c1b1d4a3aea0adcc1902b6076460a80e5079628320ecc15b130a))) (q (ReplayFast.packedGroup 6 0x278207ec1fd05ad035e1368f0a814b242c70b406f8b7a172c34984e707fe114406b4005800a04b403780a507b22772052c06f07b204b40a28009026e04e403d8123014a2d941c385c70a9612fc78c81be814b04dc21b83d9025a01bc09c807b028a00244ac80a5070634e2052c1370bba0f64096806f024604e403d8b63005a051c5af859512b207845ab840b01fa06dc0df847f0f82029422b88e081fb03f469c41e78b2a1e443c685e30ebd07866bd83fd08022e6c02483cf005a10ec20b81e10ae5062e1e284ad1cd1051e64a8d67074104de0968147026e01be0a3818b025a01bc5a280051d462782037c147031604b409c807b013a00144f08b6712b601bc25c8b6907a62ac4016839d021225ec2c4857307da0f445ac840b077e1d92037c3d300de08fc127824516620cfc59d406f87d62ac428e855700de11ca0c5c139025a0a7c03d4005827204b403d818b053e00141ec812d16bd020e6c5839a80b7096419f40219b8a14a2002c139025a01ec1ec81e7000a2d040a28009070a07c40c5802102460d3c5ab804f1b3609fc7118083166e09d41308b2f049208440e18d710ce212040ea82b304ce016a130c38504c20aec02d434f83ce00141ec812d168204e403d84cf12ae2d8a0f3c005031604e4096807b013a0d3c21b8e9912ae079a1a7ce990b3a2cfa02dc35506b616fc18a4005831604e4096807b053e00140c583d9025a0514004828f004210dc2e68b6312ae2d5c027808704ea084c1e5805b0c7219fc234823f069e09142868b3688d3256414c853f087210ec116cd8b0a4500160c583d9027204b403d81450246001401d846900120a3c1098e830c6618e4641867f010e09d4116823f069e091419f8b36845b0a641168543166e0a145b24469808212f401d8e2507ca383475b8b4b16b617342ab846916ba359c2ca84970a25062e1ec8139025a01ec0a38b6116ce3adc5ac895703162da22b5c8f311ea17d445e455b8a9e149a2accce71d0504d6587813515ad0d3e5a0824f165d03261a780c8850b171412e88e481af09b406b41cb83960a1411b40b18162352a2a4c25f051208dc11c8013023e022a29dc2dd05a20892070c48501c114662a68910886b03ac21a4517804a02440fd44138212029a0b8c24f02e2104c27383d916e9104e11f841302e2094412784e716e208ec6b1854d0512149c6a785a91cc1104e1228171049e139c5b6417184a20914127823f02e2104c1ed8b808a270f843bc4413847e093c122825102e2104c1ed8b78882708fc1278251048a05c4209850d9cae0cfa209c3db172d05c60b885291e1617245b880390f72071c4168db103f105c67858b7e80f705c458c8413162e01ec11f833f162a093c64c8a52867f36640e384e700720cfa209c171163201ec1228a530482329c58a43a791ce065a03dc07b14a60e9c58f81711632254436489d30a9a104c58e8d3b07860104318869107b60ea459184eb087610e429a86831b1636cc732407b874e2c7c019807b00f2143459083d313a6104c58e8d570a9a22b44968b1b08b6122c2898d0b164a100c5cc840b09e61a5c29a86bb1205144e590817116322c9c74789110a8616541bb88be8a1b0e9c63e8b1e88270e9c75b8b1e876722846a1886880a7014c27883b287c7153429c43a7874e0f1459043a7882605c458c8545074e2c5410783e31cd21a9433f829904ea1a84673869f0cce346c4e9801f08f200140eb84d716421ee47418ad087c7104c5908495086e2c921d3c3e3074d14262c284f587de101a23bc40b092a11da268c25f1ce5118e2d3844887c70b0c209417188c605c41f1446f8a9e3a42132cc9904ca32c2231c67314a510c62ac8c890506388c4aa41718ab205c41e68955191105c63398a53086215542318b2319f63a4478a8ad102e22c6c5938b21122205142ca880e88c70f6c5294431876e3ac2209c3d716450f8e1ec8b1e874f0f64529437f894e2aba1bec90107690d1e2a58d0e863b00d418e43458c26118c6c6433b85ee166a178c36511250b5e1b68eda858f160416340e381c6238a119c23306290b0e6eb84e70d26119c6fb41f1836a378c0f842af92ce102c4b541f1836a07c4157828304d6388c4d142af850615bc16c83a309e603dc29b41f1836a1594167859f055e246c07b856f05b20b6c6d084f313420f0c0f882c31c4a041c4b38d95129a1bbc37684fb0dd50b0e00c89a4857f01644d242af886e09ac6d082af122e247c15f801912310afe20583bf01ee38941f4890d0916382c21e890a855f15bc16c8da109e603dc2b582d7055e088c2ad85db050614ea111c019133d07c62b782d909e61594167859f01ee00e411188d903e20f52157c96f04d60afc15783d913510abe2b282cf0b3e03dc16d8e250ab6041c4b582af13550afe2b782d9074613cc1e58565059e167c07b840b057e0f5446688cf09f6234215fc26b02c201041e58dd90d2e1ab42058565059e167c07b82db05560ac4712855b07ce041c0f8896d0b2a1f0421880ed07f203344a0426b81ee1594167857105b60064339893304d60f4c1e6859f120e24dc209892f057e38942ad8b03124a041c49e893b01de165420587c0857f0064339893301ee0fa4245826b079a24bc1e98907126e0afc49d83a702fa1b6215fc0190ce624e449980f707d209ac49b83d3120e) (q (ReplayFast.packedGroup 6 0x11e431986670a922fcc1238636859b135c3758549042e2f5450f8bff0386010423c801f0482265210bc545059a085a375c67b0cfe339c3528e69093a1bac02084791ac62fa2375cd631469085e2a28bc114123a1c020863508f1039e6588e73024608fc07340cb8196085a373c4eb1bd51926020801d01d2192407a432784da0c9a117c6a70cc61a745508aad048629841818d171cba08ba073c6a70cc61a9433f80e68c93192468246d981d2292a36ac25d1e1513f61ba8ece895b1274763437989fa01741bc80ac833b12b461e40e7804e010c68d8d0704ea05f414c80e703390ee61dc8ed48ceb029c33a8cf08d8b0dd477046a98b4e321a0c9c01f0325187612e8d911b8516fe0128cba89fb0dd44cd44ad98721e52183c289046d0b0e2e28523050a193a032c3bd00ca16fa143c54f058501961438de300c90b0e13385bd0a4d0a1e16183bd1e7901961ec806480df09b40378528847311f4243861c83170c1c143823880cb0ef416189b100ca139c349802d00b20fbc0c5826d1b223c2c294806f080d062e34984e70316152c6d98f2e831729b45398a6b07ba29e41c78d6706ee12b42ca84fd117101961de8a6b058626c4016805914ce01940c58a690b9309746c8830b84ba0a1414485a9047208dc18581cd064215cc29e843f1125062e1078241077a0b0c4d8805914e6062c2e48a788317010c2a2818b0ce31a9433f8bfb053117262e285b909ba138c6a985c889fb115c2664065877a0b0c4d8806505db010c1448f09023e08f419085370a7a152c27e4065877a29ac16189b10a8a299c1078a6d0d5209cc362802d1b2229a41dd805907ba29cc032839d1b6a29dc753889e80cb1ef402180651aae19c439d8085043e110c21e8445023a152c08b80e105da132c67589228d8b29b4535883b0a9629e41c7837710651b061ae8bb68d5b13ac27c8da30a6d1aa6129824d14d519c603d83030e620c4c65a868506be157c39f82d10e6632f478b4203840613ca2fcc3b9092a2e4c6ec43bd8ce617e430a8033115a17e430b83bc878f010c0ed8e12877b17e41de8c99047e32c40918d0702fa346c13a807b194e0f5c5cb8b7902230c0c0e18110877b32641de83c68c97358c05345f980b20f742fc8627887210ec6c580b28c2b39bc57e8043004e341c6ab8ca7086e065c16a80d50c29185e68381171ab5182613a8d1a84630adc181820f04620752057c0610cce02ba2fcc2c31e750f1e1eb8b80877b096c13c42c3877a0b0c1e385f79cea267431884eb1e0517d61ea8e32877b0ef402a83dd1afd0ef62fa83bc86cb0d943048e208beb00cc6cb82c28b6f135c5ec43bd87b2299a045c64b01150ece63c86c6858716dc1e382c3076601041de8e750c621a4421b8b8d1bb22e221d9c2c30b6e0f1c1de805507b215e41068ce70d420ecc2a283df0bea29e42a5882b0e52350c6d945f5895a29ca1d9c5450b6e00cc44b83c7077a0b0c2bc86310d2238b467386a10c7219fc106805507ba0f7c21b85f50bee152c4158db3047e0f541d945f7886e22222fac5dd1e4a09342efc37705390b0e2db83c705860f6453384e70f7228f45398957086e29da161c5b7078e01541ee8d7f058610dc5bd42c380b20b0c4ab8b7685870b0c70b8ada8b6f16dc2e4c3d707b229d22dbc3d70b6e074402a83c7044200cc02c83dd1716221c2bc854519ce1a842b785c91c0a2ed22e4c49b176e152c39445b780aa0f5c1ee8d7f16f10f1e2df8673078d16266cf855b050626746b185a7198e362c17082d305ba111428643c78b120f1c5cf45898b7e2e7c2db8b73170a083402a805907ba00cc11083d50a8a38cc64d8db510d2162426e8ba30a96354c24a84c910c50dfe2a2837f06ee340a2e3c2cb049a0d5a2dfc3d914dd16de2db83d7174116de1ec82c314dd16b604b8037002d16960a6868c8b4726f44ab8abc8b3b07fc66344d38a823bfa0ecc3ed1c560764269839701c5166e2c68cce8b27162469545818bc617a43c6457b88860c32191c32506461c12104c4370619080e1018209002d15e61de8c4c8adf0f2473445658efe143c3c34513881611d2286c1970115140e144823d1a2a0c8429b853d0aa213f624385ab1a41133e2a88e3d0a6a182c27e44bf897e049c67044bf99de01ea25ec487112512e600d8ce90bf511fe00c897488e73534004446982b23d6a228c3d717b910ce2d2857b1b1d04a65c58c23168a30cc0948c2e87fb0b54170822487cb0b6c1fe42a583320a92034ce5b00d20f921f5c5ed07d510a6136850c84670d9c119429f8c1a0a7a070c3f301c1105e123862681f303e4736440d809a2ee21fec2d508190fae29f85f687a3050c699438787c213321c2c2cf0aca166a1c1c3d915750d6e00381d481cf082c0738066869f070c1068c4e868710a4215887e83db1a445cc41df83be07b400b433f8b2610ca194cf6506320cbc3fe426188663c8c354415d888610420a0c54102b904fe1308141027e050c09d8a4c85f3081c663853485af10fc27040cd819a032474d40fd85f203f2140c4671b1909861408141147a052453a414185ae05041308aac85af0a0453642a185e60a841c542bb85d60d0c1c541358a06001409a408b8b5a022a14fc47b05e109fe19481a2840f14d4103853884c304f40a18a44826f0c8400b40a5800a271c052812d87b6) (ReplayFast.packedGroup 6 0x39a4353866300c200ac02c8a4d09fa2ab4273869304da25ec29483ef1b22369214dc54b0a69085e2ea854b068e0be413a8e1b042e2ab2117c6a50cfe2a841178aad03220dd41218dcb0535085e1368216846f152c6d942319ad200e41d08ee51889005603083a300ca00641ee8e971afd0036006801480c3001c1ec8061124e0f5c54382370a7e15041188a8a846f0f640038061046e26cc02083d7150e10dc54485f9150908de00383d900c20f5c543843715120eec6f18d0714fa05f42a28237150902a62a080a880c30b442fb8060815f150405742d180c20154110821107760f741d183d50e3901861eb806084fb0fec21a4255912a325c7558778839b172417640839a720b44391889305f60bcc490406180c20e8c1ee83d507b2001c4df89c100320eec21b843b0872270c20784950816232c22b808280c307346f1801907b2001c030853f0a8a1504550805d046337146d9406187b20eec00383a304aa019425783df0d3a18a40308aa1086e10f45518f1114ad01861d18065000e0f641dd84af07be00b4352867f0d3e018400c820f1d0e08c413e8acb155a172439c8299053a09d41bd8347159909f621b843d087610e45318d8b1c2e1ffc52783f90b7d08c610783a300ca001c1ec83bb095e0f7c34e86290d4a19fc788823702fa022411882750532090439c843d14a9095600c83d90776001c0218d651a0e239c6ab817d005a08dc565843b087234e463d8d8b00ce1ffc179845f08ae06fa11bc49508ee1a3c1ef41cd9bc60f6400381cd0a8a2a7a0e6c3d9000e2a7c0218d85041e021c13a8e7d152905662a7827d04aa3b2c11b855b1056160c19081cd02b10b366c587b882770a2409d83068463010c78442178a9614aa0acc27d1d5e1aa447f413b864214da07acf131a9d039e2c68406800f0eec003879701e902be24d83de800f02bc003826f1ce502be00383dd1e85001e1dd80068157176429c40078ce603d430b8033074603d41eb81591dfa01940738887000e28544e88545004a11a40578a1e800f03d41eb815907463bf403288871cea007c319863900c2199c33f813b01d211a411880ad0a920adc0558bf3000e085a118c54518023a1c624413b87463bf403280e715ee11a42a48230815f093415b8e87027619e4333835b015d056633983d717960e8c07a83d71dfa01940738ae9059a27fc5548cb117d2056424e8bd51cd21a9c33184fd17c90b3600e86c719ce110c3508be9093a39a210bc24703a903d633982cd033203d430a8216869f127475e865507bd085e07a8019042d0b3607a83a319660192132c2130811096e07584af07723464362421787ba062e1d1862682c712743768ebc81eb058c07a80e703d903d607a816307ae039c0c582651689062e07a83a302c6016403283d701ce062c1328a15105219243048c328317099457b40f5851e0e8c0b1806507ae039c0c58ad913c2010410980f50c72339c33f86a109a62dac49f81750b8e2d446eb82168317329c1d1816300b201941eb80e7031627fc57488290c9218245f4418b82c600cc166834f04b60e8c14483070316004c1908f090a6e14f42a584bc869f039c0ba8ec0859b0e8c0b1828f07ae221c02c806507ba0b342bc8025012218d41a7893f146e134c34f86670e1518d650488290c92304c304c3f90c9515e607389d11cea339c49f86a109a62c4a166c3a302c60a3c1eb888700b201941ee82cd016508c6147888713a22bfc73a8635042d058e2bc83d70c1208c471a870d02c61baa386cca71795058e64c825f0e1a356c0b18123194e2f541818d6517ca2fa424a88510ddb195473442318c1215e464c823f1ab6058c01983d7004a08c45a88e3518fe0adc5a28b3b041e070c5b381d50cca3594683862916d205f423b42318af2378c0e886090af2356c0b1803307ae039c11880ad18fe1cc45f942318c1202442bc8d5b02c60f5c1d18da70dda08c46248d651a0e036c70781a71ced08c60e18025193208fc11846ed993208fc6ad8163024600cc5ff82b7041e3044057869f1cd212546b28c128c1315e46ad816300660f5c07383a315b22bfc63f8aef0606341c6b28b0f1c1e33b4588840b0e9515e60198d9700660f5c073857915b22d144f086ed16a2171c59d86090dd7329c5984609848600740e186ea8b8f2d445a28ad90066016c12f8b311b22088444385c68af30f5c6d386090af200cc1eb80e70dda1cec01986ed0e22329c5ea812f06061cfc73f86328e7f01046238be48e2300740208091069e1c4239dca1f194e27fc398c2b7004a0c0c7148685082e1d0401d82cb1c1a158c2af84488e23105c05645798066039c57b89d10dda2bfc1818243194e2ba40e185791c0618ca304c03301ce2bbc5f98a0901221bb45ff812f0c121c366538bc08c1308342bc824d0c111c2e1208bd309ae02ca376c1631eb51bae1068579056e3ab2304c2b7015e18ca23cc0251885102610789c883db009c456817500f1039e65080e6825307b431840e787763d2c65384791d1232a40218cad074601941eb84d101ce3bb40568b4517e604a41818409010a1a1423e874c81cf39cc11f85450c122f9425780e7077118262a2820f0dd6182414c46eb8a8a19e433f8c830d4a3b5460886091ae111e61ee83a317b2135c1eb8887195a01640328ca9059a2f2c50a80ad0082))))) (q (q (q (ReplayFast.packedGroup 6 0x24538837515860e3c2a1889c803b096c0128df10ce60e8c4ce832104f610c46f18007137a2924549801d150639d410881c30c66199c0ea82b701be099c004402584b60e8c04780250a9a329c6d3809f0136088415a8c7d194e369c04f809b19623264496854d05f20d3c1ca8435061e11ec0ba81011c3223dc0f880c104ca1c7c39086df083a265a04fc54d04e232141a780c2804b009404f80a284cb138c29082cb0141028e051854901360884003821704ca0ad615a80a686b3362473a43518fc61f7c28387e4864b1ca439285070e5509961d18c99000e00242a484e30a420be4165830f0143028439642178772284410789fa8167029c29185851d69028e2a4809b0746326428e80b281431c5c1928718813f09bc11740258066001c1d18271127e11a41848e731afe0094292852709ae0be41a785a70bb6358c4bf8f7108fe252c0f889590076083c28b40258a7e09c473983a31afe088418486db127e001c01283b907860f5441a4025800e0e8c10b89cf140e27ec51889ed041e00941bd829d187e1c2a04dc0431a36341c0138cb10516045c0ba8d65030e024e310801707ee026a047c25b0746023c2a683fb013e3214291809304e6140c6a7811f03d63c24222857b0016170435f40938a9a027c29185c50b961b241fd82210746024c78d8d570b32042c279897b08063be41d040938a9a1b241fd809f0a46172c2e28c8506a20d4c050834b068208841d18265012614d427580a3008200741e182d71b1219ba0c7c6910751028e4e0813d1361028611080a105ae1f7c3f185070b321f92050c9b7136602844e240938b8a169c2a686c9031e028c16e85d901261a0a051c5c50b963984031843f08f604042cc84070842028c54f8a7306f62b220c7c4430bb6063c6368011024109965218265147a29441aac54306f6216204fc54d0d920fec11083a305f20d3c21a809f02f604fc1aa827305590d562a682f901fe140c70c81ea855b149c3f687d508661dd204fc54d07460be4156825d0b56135c1fd8221013e0d5411a8173062a0d6444389c114ea04046df4435994a3c6c44943598a9a0e8c17c83fb04420ab4290823502e60d642ea843505ae1bc221ac9b1138626bc4df84930dad0d664498d6305560b3c1c8835886ab110c70c89071276255c49b409f948226b404f8a3e855b149c2e28e611ac6110c15582ad059e05cc1c8835487f7139c34982b58a12148a13bc4d3017902862a186b8813f286431b4093880613ca047c00714922a7455f83fb150611dc21a89bd011e2a4c12e8278811f39d431886910c7219fc31986670d620f0c0208025041e001c49a8931038618dc23c81d509b2136c047809301220ad404f80a114ba110c5608e55182e1ab414c854b04ee2b0c2ae84910b66115221ac477000e2a74541820f074610d4269c2ed04e510d655f8a4904ba2a4c0e184350ffe0fbc55e84070212172c2bf85b91586165426984fd9b8e359422444d3957a2afc56184a3095f13343bc4477800e2a74541820f157e24cc52484770012052415b84af04421f544178179059638646e844af805a3644165872e88ef001c5418a9d041e0e8c23b8d72861724cc26b84e30c6e0c2c5494477957e24cc524802d1b22172454981c3086a13d41d04435804a24cc26b81d70cca19a470c8a5d183e35f21fdc007153a0e8c068822f04da00241ea8abf1492052434983ef07f2139c4998e97157a101c53880eb094a16141ba85b90cba16d4561425b84b608fc1adc3a301bd096e12d823f000e0e8c204835b1932010411f800707460fec0da8a9d14fa32146b183c31cea2a7c65f8aa2881300dc6c884e71d3a288c294854b0b4e01642e743b9842608445e342d78426112a135c44105ad096e11f83a304b6037e13580df0b11096e12d83b9047e102464c81f1000e2a745218c851ac62a8c4ab8a9e881308fc00383a319320fee11f83fb0a9a321429382f9069e04ec204824d04822a3c4948d631cc110264938a7b1ac6090c7308a7e87f708fc4998a83049a09040048a9307770c1c00785c88773096c00383a306b708fc1ad8217017a32644db435b847e326411f835b0a9a321405e852705f2138c26e834f1366241c354824d1cc226e21adc9bd12662a0c016824d048200242e48a9286130a2407f8549060e0c2c18480130642158c2af84491e12121c29e40bd817a341a1a7c2dd198e1a0a168c4e71909096e11f822f80721a4c6c884f4817b1534642892d05f202f42934217942239cc54e40c38a9a321449682f90a4e11ec730406f84da3a72030c0c303ed001e1ec800680b3139c03740158d26101402184e70056169c2e78e110a96175c0e48f0d1d3a076c05d81f6800f01846f88061042e37b410b8061000e15142a0805d09ce08da003c00700c2005410b83bb086e066402c822f093a0f7c34e86a70c52198c21d8439087a096c1a78a5709c2035c52f84fd14b1096e51d8f11149508be10b801500c2001c5278aa309ce10f406b8ac714c6096c06d4217874601841ee8d7f074600540cc800707ae2b1425783bb1bc62a84734869d0c521514021806100560164168821715963c4453080971e1a1a4c2238e10842f36f454b86a50d7a378c5508ac5045e110c1368a61042e2b342ca86030b62139c29442d1802a066400383d7158a12bc1dd8de31542) (q (ReplayFast.packedGroup 6 0x1bc1ea852307de3d4c2c28015080d063e7a982f90b56358c70c8448827708fc127824502762efa041c083003a001c1df8f288107063c2a580f70a7e007400383a3038207140e483db17c231846348c0b041e07345d48d650c8e020a0e6c595041e0dec25889830cf219ec33e8c830d561ad46b8851b0c0209d476f41c9805a07320c7c01d0a9603dc1478007074636f4068869307aa359c74b84cd031e0f6c5d48c6118d20dec2588595115622e4136838e838b001c14782170a9603dc1d181c1038a00240e4851d17b20f6c5f08a2d161631a415b8153013d07161d1800701ee070414782170392147412e8bd90389072600383a301ee07041478007042e35ca0e2c3db17c2302c5168b0b004639d40e180410c66188c31f86671ade17ea0e0c23f049e0944122800907762efa0c7c2451e9105b6298808682b714c4243832a82a31124310811387ee005a075c06f01bf363434940cd85ae083c4d940998132025c22440cb8c0e388205bce4b0a45009625280eb027a16541fa802504f902ce17c8522813f150c2ef40258d2a197a00ec25b074600740128de3133a10c4190827b06b6098c1348095800e0e8c4de8a931506084473a801f0c66199c2db8bd2804b0e8c012809f195232b42a480b70a9a355c4968e89012a08840598cf3080613cc29a860b02260e0428a8504817b312c05640b3925a153405984c708f60be204ace89005e341c0218afd08fa188404a40b7813e32a42a48cad004a001c1d18009016e088410b8bd9017a152c2eb82f9061e032c29080cd0a4232a42a483a305f20c3c00380090e5a1c6c18f8718819b0aec05040cb8baa16ac017807f02aa11241ff85f4817b00241c7808f10661474290834f10ba054405e408f811e002205bcca9195a00bc0218e731a36341c57e8bb105163a2405b854b1c26087c15082d505f608e40cb40b79952341c08f817d1a3600bc0218bb115fa001c2a483a312e602dc05ec0b305f2358c44940b7995232b41c784cd1d1209d473980090a7e147c28e8531014e32ac69a820b017a02dc1bc875900b902de14c867d0cc20dd405b875918d102f65d381e7175902de1ba83d1181e1d2204fc0250746027c05b803701be02f4061c27904e502f6012809f074602dc01b80df04ba08842a680bd194a171429184d709c6137417c85ab0186033406589b7151a29ac53e864d153d033601b839d099e384416c8cc6819716ac01b83950196187c2cf8873059e375406640cb8baa16ac11083a30c16355c66380cb041e044a065c221124e26cc5428a890ae60b5c20583f30e41030e14f892c817b009404f83a3016e00dc06f825d044215344b980cb09d2148c1cf83ff0b4e0d4c1a0834b018602f4225832481873c6c22481810d1902f611080bd110e29d41aa8acc817b0edc11080bd041e0c9205ec0bd0185032e2a683a309ae0be41a784351126358c49380cb120d037e110854d074632142938d9109ae137417c834f086a037c39b8e191cc218440bb82ac81bf249c483823b019724a4492864d126d030e1108a8b14ce26cc2a184ab05ae21f205eca8b0ea6299a05bc54d0052341c02183e904ee355c4738bb108fa384c05b8ca50586025205bc4c71126371c29a840319a9027e00383a3153a24cc541820f013e02dc4de8bd900820f0c61e801f09ae147470c82f90c66199c18581d704e607ac0e08dac816f00dc0038a9d1506083c49983a3008602dc2a584d304ba171429184dd05f232342d580170132362a05bcabd157e24cc5618973094602dc6b280838986020a05bcabd157e2b0c2518595095d027e003820f074602dc4de8bd900820f0c61e801f09ae18cc3338637013e075a05bc007157e24cc1d180b70a96250c4728abd0a4a0be456085a70c0e102c2468d8b07e6229a05bc007158600a46c88abd0b32165439e409f83820c1c5494025804a09bc204408f86f23b645c34025806a0e8c012854d011e027c16880d109ce1a4c173852307f20ffc20285b10b4e173c2b98ca50bae072426a84eb09de076405181e3054232bc0618403012e1eec05b89c114ea2a845568ac515960dd4077840b0f6502de09183b7074602dc05e89b7153e360c25280ef04c1030e2ea84b71c4d02de1db812302ee16b4221803b017a02dc2458455031e1aba05ec9b114e629dc5cc848d019502de05b80bd06ea030c56384931caa032e6ee84548187129407787b4817b2aac06d84a501de102c3df40b79372270c4df83750926102c45a40a3839200d42068f0d03ee056c05b80bb0195027e6618043017a355c47383c6811f15341368c85017a149c17c84e509be0d3c0b687371cc1009600383a3153a24cc55f80d109ce1a4c7a380591d2e2af400a8025001229c425285b9070e359c1ba8ac3071e3872012c007001224cc54e8dbd006a0e8c0218e9714e20dd4012808f013e175c0ed80a3018607dc0e283c681872a4c16082bd03be0b1405b80971dc62972051c2bb07160bdc0fb83210215027e54e800914e20dd455f814315860e3c2a184ab100a22dc0bb84430991023e003893307460be41a7808f04d6224a012c007153a00244998e9714e20dd41d18025011e175c04f821907161cca04fc03503e607d415e83210716227412b889a811f001c4998043006a0e8c17c834f0ba6138404c801703ba07147094025953a) (ReplayFast.packedGroup 6 0x95e1de8bc5165a2ef45e885451c35062e1eb83d9150d019e00381671bc607747398271047e134430b80671a3609d42a2820f053219dc1eb80e51812062c61d406781ca378c30b81dd196239cc138801d195a095c013806684af0394032416787b2059a029c24b00a508ee1d3808480a70784029416782ce0064125825702ce07840cc801900a7014c11d424b805a092a12bc16707ae30740f08a7482cf001c12b816700ca0f6452d825b157210dc40e425b80320f5c55b8e17148e1b8455a4167800e0f646ab8d850032378c1eb8ab71c2e051e0b3814684af012400383d9087a2072036cabd0b2a2b0a024c0491e6201b2125c3cf1b6901b670c8b9a80a701246bd8b9b079e13741d8805307da164c143806c847701240168d7b17360f3c27183b107de3864203833d03ca10440bb823985aa378210fc3790df1067e0cf8a9b04822a42104c209178a2f441218bbc841308245fc824101590826123824d17d9045608a81d083b307645408bd104962ef2022c3d9150100a60148e37008907660ec8f2c82a3054422483f30c7507de1eb8c2283db19fc04f41eb8afa167a0a0c54502810766124825317f101b6480806d043e0b5420841d18fea2aca0e2c0070229067e124824f17d9062e7738b58816f358c05b411587ae0f6455b411384e60702033c0431b5e02146ab811309d23bb408a80bf002e04dc03381cf0c42087c17d82f30ace121c23e829b00ba0a041bc856b0bce22e20c3c04311ce0b5406a821f1921059e6ab8e291b8e35940218d071ea600b40c3809302ce1db400b864f0ffe0a8c63d8457129d051e6e38d650086341c016818701261db400b864f0ffe11746ae84d30a5102de21f80b7074100560b582891a9e36bc0f58992800f005421b8007051e07c41d181258a9e0a0c29c81c5046e148c449845d06e21fec1d040918a9e0a0c4ce8d571c5214e466382371cc9001e0488ca7000e10dc00a4007802a001c6f68090800f051c0038015024a10f452e4125800e051c5248015031629c45608933153a02440bf8ebd024a19a432d81d9033d062e0a38007158202440c58ded0029062e0a380071492168c0a3800712663a5c048c091002905ae6d7825d00260c1a048c43d028e001c1d18091036a2a740ee86268123051c00383a303a202440b589750c4d05ae0f6814703a2024421b8007074610ec0b7800903ee0c4c106816b18c62d8c60683c1060608841ea884a82d707440a38091196605bc104816b005e062c10cc2b105560b6c1678f5c84130e8c00381d1028e024410489590c4d08261d1800703a2051c04881ed001207dc0208209003e105c57083b31dd108264bf862683ef246431341ed828e07440488095851237942a44091800e2a0c4de8a5d0082007c1e186c70c6618c43488e5509d6079c54981c30482188c04a80911491079e144853d0a6e152c1048e6506e234520e8c14703a207766ae861483a3001c1d18933086e10e421d8ac11b162af420787ff046e102c22b8d671ba62b0a0e6c2ed0512097414286d50b52072c7328cc70a79067e0cf8ac2839300140998ad4828f051c0e681c919863a5a0e4c1cd002a051c68381871aae36147148043005a3d4c0c7876d002e193c3ff8cf718f6117c22b8ce4831f3d4c70b4147839a00540398007086e10f421d818f0056330c6de81d917ae00243178313011e0e3c34981470996117422f880110121fe440385f3181d063e0e68015087610f421c8437000e0e8c207818f12ca2eac5d3840b005a362c1d082370f72117c22b8bad15c2125c0028810831f074400381cd002a10f421b81dd049e079c0e483bf031d072621e81ec831f093c21d843d0872001c1d1840b0932382c4ac81c91b162cdc11b818f16c907b615f8b5f1c2e05fc46d8b0883cf093c21d8439086e001c1d18c63135207246c583bf181a08dc0c78c6a83bb2dd45ef8be31c3e2cba0ecc6cf046d07460e6800703e207445c381d91d2e2f1a0ecc007039a00540f881d90c7a385c579843d0046001c0028075049236145f741d983e219a421e8d07168210e421d817d1b1636e43dc8af283a3001c00a8c27077e10dc615840b0932382c21e8b40839b005400381d114220e8c6bf8bc7039a18c43488c27173210dc61541d183b2074400a8007074607745158221042e0f541df8437145e102c21c840f10c107760ec824f002a001c1d1804107aa33ec1e18c3d0c6618c421b863f0d2217ec21e80051c5a2c242058b0c83b3001c0ec8f4313f5076e071841483b3005400383a303b235fc5ef8ae712ae10dc5f141d99e8a005204dc09b09d1075e0c085a48137169c708401d8c2e36140f686db01350056003801d03ae28b41e18041002a30a44ce84eb1be20d645f041d7800e007400a8de3185107360038e75142100761ed801c838b153c1418539133a358c70c834f0b3a331c44982e105a6154c28641c19b221494294854b1d69044e28e811282770dec25588b681070f0467f40158106007414780070746005409d83d50b2e088410b886907b6269c6308a2d1a7618c43488e55173213ac6338d63089d04ee1d18007003a020c00a813b00e60a3c7a981c902261ffc67a85250a460fbc1db82730b8a169c27e83db18d22ea45f08c611816063e2a181cc82273d4c0e48043005a13740c78c8d0225005606884e70d26))) (q (ReplayFast.packedGroup 6 0x3e22280331c320e842918585080e055400740458e8a1c8c0e98776801f370c27684d5001e01e201ec1170d99009e3398021804e0084541803d087a11fc02280051c2e2b9a022c03d00921734013801d008a001c0108bdb042e2a0c4fd8bc7003611fc09280751926044a024c027003a0114003802117b600f410b8a83178e002412880ae808b0084013800717b600f423f80fc807b009c05c8021804e00740038021144a2acc01e8c21008a315c12780070422007c21e8b570876012460281e705120c84183823d04ba0c4400480f50e2a152c32281ed18b50126003843718b210e421d843d16ae093c108801f133e070c6c582370f72316c5828543000a236c03a817f0c8a18f45ce867f0cd619a404f829d03aa2144004837305660c042e68f20808b001c013802107b62aca01ec027000e00844cf8ab307b6315c0ac846f03b211bc0048007133e05646028091087a10dc5ce8b570c5a3162010c027003a00f406189bd0422011400e846f0442173421e802714ba26f4499804f086e385c21d843900422b045248d8b046e04445618abd00da125c0768c9d08b6021c119852f076a0794070879f0f2604343cd4045804e002400e80c3137a084401e843d1266013c024843b0872088454e8d8b049a044402280f181c2040c1da40c3807a030c2e6846f01e2049611f819b004103c601e801d018611bc0138217004610f40788075000a049435180371295049621c843b08de009c6c58e170daa2bcc57581130cf2320c09240f1803a009c01e8023018611bc10b85cd0c8a190433f866b19ce03c408980f701fe25fc7998522822710e421d846f1b16044429f818681e306d45088e1715e63a0c61340c3804e0024129803d003a012410b80af803a012411080c280a715643204049851e07c407e403d809e388c366803d0a5e03841da403d803a36841108027042e02bc0898a9d02d62a4c12086cd02fa355c0298a5d009e2afc4de89330e52150c56185c50586148c26b8d630c6e19943348d7d149200dc01e8d79047500fe44085e3110500f655e83cb038629744988935157e24cc5608403091a026c26b86370cca19ac240866d0c7219ec61e803d007e03c45618543009103c61e5805f01e2066418b85dd1c4609d41158297060a0e4a029c04f157e24cc22184451c46014c560854b0a5e2b0c1da84910986057403682d50b4221fa089c027153a002412680c381861c4a022ca5d001231b478480451525026e04d852282170c6418f87171e6e1cb2057c01d004e368408580af1e71042e0278249049e36bc5f740af804600746d08221004e085c1ed80af021604ec29f8c291c4609d41448113053104ee614813b18d2150c394413b8b8a0a142918c0b09ae18dc332866d024b059c6b841138cf23b34605410b804e2d8461480090e2a191433f809f18d2152c2eb804504f2302a057c0271b4230a44d3801d0442085c2238e231c3209d41448c0b015e014c29f8624815f009c00482730226149429480370a9633241ab8b0a80a7386429185cb0b8a370c48884ed02150116114830304e61a144184027800e009c0228053004e0f6400e89b3024a0b5c1e48019086e10ec21c8a891b1608dc3dc8a8b150a04ec51f4027803a001c01380af07b226ea057c01d004e0f640af801d07b2009c0298125136e033421b89c30032013c0a3843b0872362c11b89c50a8a19c4057418f86ee126c0c5cd010539057e1e289be824b006407e80528153338c21d84391aa6362c200839a804f02a400383d900a608441e48019086e10ec21c8ab9024a362c54d82370a8a2aec057849b0d4a067433f803b004e021a054c3c90152051e02984390876006411f8d8b0042342422e84ed0742003c26a40a9803a014c1ec80a9003203f421d843905ae362c11b87b90282051c0af80af0d4a19fc0c3c29902cf09d4711415f9592294424a8e83187215ba0a3c05d14862a7c09dceb9015d02a61ec80530032007407e8437087610e416b83c91b1608dc3dc8acf149e2b1c7418c390151044629185cd0a4a36ec6f9827281fb153c4ce84ed1aa6138c6dd40e587ae27fa029c18b07b2014a033c60d0521014e02983d700ce12545624067803a0f5c4e08211038a3684033405387ae00744e081c50422014c5508e230a8a09d414487390c4a2a5a033caa11c46151413a856f05121a9439c8dda80a72b2c2a782830da2121c29c40498b2a244426188ee804f09d4144819f05310076003801d004e185c6588e7309a208fc1388009009203945ed40499a3609d4683817d024603945ab81111809009e07e801d02763d040338199004e01247ac8052809304ec0a3824f0046019c0248199004e007411a80750c7a19a40b3815f1ea6092a0b3c3db18ed057e0338199004e00744d48052828f04ec00e8de307b630a2024c049004d04ee0338199004e0074499805281fb078401340b99e822a0a033c027183a25940294027803a378c0038c2115662f6c4cf824f004e10f421b8b5718b210ec21c8067173a05fc46d82cd1609019e6ab81cd1bc6063c0a34027803a001c0e8401d8086378c003801900ce059c30b802703ba32c47398d071a36134457e801d02be09c413a828b04ae061c70980e10476381c07e82fb05e6237c1da847d090e073c2978e27002e050405c842117ca2f245bb813b17cd) (q (ReplayFast.packedGroup 6 0x843398c2100122f6c12381c3144a084400f84431dfa31645ce814306ea124c744807f16090096309860d05f216e2007c021001e05bc0108033007a002400e800f004a085c1108439087610f404a8cb30d46385c6c585ff046e029c047838f08be10041658cb6804b0a3c0f8803e801f007401e8027145a00843398a11001e32a449f86db139e28c44f68065076e0094515402780da0084007893f195200f400e8027042e088402786db1ee2024403284c9008a0e540808647192a1e944388ef306862e9a036c021001e00cc234404588263554053400f801e009c049804f00423dc401e801d042e08840228dfb015e05d4239809e808b013c0108f710066152403680448127013c0108f71006600f400e8217044232b402280af011e0e3c38d404580421524027803d02a213142d585a7008a024a04fc08f071e1f5a007c021088a111c221803d003a009c10b8221009e3bf47b8800f128a152c1c38093811e0e3c323885280ff0adc07481a10d0e075202fc627004100f6010803d003a017c00c862680bf008401e816f00be008400c803d007e10f421b801d012a17fc0498a0113aa27dc4fc89f5060612b44f28cad02ca01fc4e4409380be008401e843d012a17fc027801d003200fc1108439087610dc04982130a8a32cc0198d8b074208dc265840108ba359c1c78d5311be038411386d1040a09d40d18b331786386c5be4093803202b45e68b2917760c0c0498b6f1052385c5724093995a0594572807f825e1bda02fc021007a05bc010803d003a017c00c803f0442006403f83b7015101fe21b843d003200fc04a807f0a8a083c2ff809f049a1ca42a580a10126063c65989f28143278c5058a39060632cc1bb838f1091027e00c80db13b232cc70b89eb02c6273203fca1713ae006470b8cb3139627a43708a1280bf008401e816f004200f400c84390876017c1db894480bf008401e843d012a17fc027801d003200fc1108439087610dc65980331b16385c1d082370996117c200845d1ace0e3c03f8d530596148c11f84ed11be14fc07082270da209d41088453040a068c02e8cb7065a054c14c403f886e153c134855b105634242768a26807b00f400e80e5004200fc36d8673007a24fc654801d07920f5c5e5888715d22fac5bc84b300be1e52024c5cb0a5100fe003803d08a200f40108019013e00fc221801d0a9237ec2ff80af02820e3c0248a0313fe27e44ea89f713ea16d41bb8303048622cc44c851f1161012600c809f015e008422185490bfe37ec00e803f044210fc220803d009200cc6c581c080930e3c050804904262f545988bc116f20c0c1ba8848815f008421f84410a96175429a80331b1613b433a80b6809308fc1e480a1042601245b8837f16f901262548379009102861c780ad17762dbc59483791a61027e04f803d003a039204fc021007a0064019809f03820f5c70c8b3117d22f5400c86730a9201b45e58bc1095a2de204fc021006600f41e48019003a08fc12f826907ae2f545e5888717d21514049806d16f1024e1ba849d031501b677e806c8123008421f844104e232a40198d911b161e7201ec0210fce00f2032c03304e23644654809080bf03a4723403f8882153c134805e807b0084019803f003200f400e8e04807f00f400e80071da200842a48673007a0074003803f0bfe310411080650cae2d64604808b86061c62032cc410a9217fc339808b041a17fc1048221012601946568cb119321c64132810b014e1c6c1f78cdd0892169c050409389520dd4024c3c90091022e5f68b3f060608841088718807f001c01e8019004219cc2a482091dfa0ef40fb820d007e0dd41eb8c5f1c32127464d83b7009315140c5403f800e310201ec01d004e008401e8443009e08846fd8549087e110400c80331ac636d4053803f0ae619d415a80b90afe1634080854b076a0e3c17f808a807f013c057403d804215240278049004e006400e803d044200cc0a8855f0b56169c03684c5013e00fc0228887017a0e3c2cc80930ad616d42f388f08127083c02e406d809e32b44be8d5705aa024a01fc4c5013e01141c7803f10a60de44f940458a96175c68f403d8042013c0138019003a11141108033001e38642a581c1007a01b402240b9875a0eac24180dd0a7a358400b405f9286017a01fc03f10a5024627a8e328093007401380210092013c1108019006602446fd81951ac610fc05380b9016e101c080854b0b1a15fc1c782ff01160ed41f2848301ba3c9c29e408b832a13c4297808a8173008400c80911ac611040278675015f237c24286cc812300840198549009e01240a88091015e354420940af804201240278549006605442d785a70b56157c00e80270442006410385390a461884049828d05aa034c6bc80e312fa0e2c7228175072a13142cf809f0c3602bc21085eb089a31c2048c02100920242057c211109a081413f8880812332b42a480330121027e250848f0ca502460278d570d9a08ec3108d7880bf14946688526808b147405386470986101c2c680448093008400e8027009208842a5853f088a111c2218019009e3bf470c84c9014e326c6c68d67076e00f432383df0d42339c32c806d080e16341088881071e214c02f884506f20cd4666406d8066111422384430cea026446f81e504720572024c0210032) (ReplayFast.packedGroup 6 0x84c6294095810a002c07c4093824e0292045cd9919720d9c6e4407f84b2366465c8def0116072c1b382e280ef04cc0524065806a32e404582bd0639017e5cc840b067d016602f805901da2b72031c3db1361008601b84e91ea20084067402f84d2365c03e802f02e9017e07780599712284c0748af480a71ccc058871280a31b9c23a40498426014c2fd40458692187a015c4e30a450086273858a803b0a34055401980e612fa007c519000f001c00c8223003a0084007854b008a25dc2e18114804300840038019044600740078693088210dc0758d8d0a3e01641174021800e0064111801d001e1a4c22e800f0042001c00c80d10d263a9c261864704aa31741eb8c548043011400380190446007400780210a3e20b4190802b0b7608c2015c00f000e0064111801d0042147c02280390382001c00c800f04460074010851f0d2601140f98587064e13d2010c0070032088c00e800f0d26169c22e80ea803b006400e802b003a0084028800f1c7e0114294826d1aca0e3a010c01d00320084015c54b0baa02ca010c01d001e01440228df70042010c6de8d65086e3b4c266802b192e110c2948441062a09b40f1815b02ee184405a402b803a10dc0288043001e01146fb802b0032110c294844104da10fc3498d67001a3c3409b8e11026205e4229400d801a02ec073401d803a152c010c0450a45007600e800f00a2010c21d86cf0a46021c2978230803b003c02f8051004200640078007008a018c13680431d2e132400e838f0d26148c0b68d6701420122031c0450a51014600c83d5013501261c18c5a80630d3c44982f8804338fc0074019801e086c0078045006209bc0108d77046e035c21e8049059e0b6407b8019126601fc1c282250a4600240e48461007d012600780211ad2003c0108b4d1aa500c60078021169a149429480f71a110086007821b0041007600e803100a2335c5d540218092003c010826d169a0114292852901ee172c2de8c8680bf139c6fb40498092017a00ec01d1e9a2eb2024c00f004209b45a68445088e0b9c6e184e10091017e007802104da011429485bd01c5014624f8491175100c6259835d09362ed2010c00f09ce0084007803104de0702027c75d0e9e0c7c3c44021801e139c01040478faa1fb414a87ea8043025406d80210b4e037c007403d812600f42fe85ed0f1d00f63c385e90f150086027803d02f2046c027803d02f2008406d805f008d00f6291802101b6011c64b8ca3009e003c01e80c301fa017c098821f016d00f60d1803d00a21be438281e3065e1bd202fcc970a76328c00784430a52224c0f180c3011e068a028c1a3007a1be438283330de5011e010804f01b6003c07880b900a221d4072805f035e06a435b8d2d05be0d7c0238103001a048202fc0db00a221d4027805f02f203c408d84430042003c02880db017206c42ba8dfd00ca027c296837c80bf14a4028800f0042013c06d80f10172066412c805f026221d42ff80b680bf03c40078021009e036c05c8443015203c4010800f00a2013c06d80b905ce060c08f811d097a017c17788af03bd017e0078021009e036c07880b900a206ac43a805e80a303c4027800f01ea014428f8cd280a303d400780db0a52014419d857f0d250146010800f009e036c07880b901ea018c0d281790366110c08d844505e201dc070859b00a2194419b853d075e11b4069407781b601dc323854680c703d40078021009e036c07880b900c606e406e8c9f0205018e0078021009e036c07880b906c606b41c682eb05ee37f408f806300bf040c0c2810b00ee00f402f80af0a8d01de0d1847100ed042e37e86f70dea0c8c238410382621ba207ec53119720c3a07ac00f0042013c06d80f1017203d407e81bd01ba05e207ec04f022e05e207ac00f0042013c06d80f1017206fc0db80db08fa130a05cc38f027e05ec37c86f10dfe0de407a80e50e0a0cbc37a82c7017103d6056821313d503c606d800f01e2148a071c44907de1a4a06dc00f043616e42a580e2816b036c05a40f18b4e03aa072c51f0df607ca071c5a7001e2d3407585c105ce323c34940e18232077a04fc0f7169a027a06ec4430985036e19487f10fee0c7c3f940d38c8e01dc63840c38f2216043b0875e8173143c38140b78dee1c0c38282e90df102d600481a308ca0282057c49b094e1402031c52d00c60ed2032c08f00c902a626181ba814315ac2f388f10bc622e204fc58f1b85019604f81a2809f013c03286cc813f17bc3c8406581e2019204dc0d1001d025610d800e81271d743af85e50ec5024619285650a2a142c3c0407f85b201fa047c743016a0c7c19787408117071c12c81f880ff0b3c11287ae80cb003c10d82e700c901b61b8836d0a7101965a6809a80bf017c55f81491491017e0a5814516150116273800e807f0d4401f85151e0d00fe411850b103d00f678e8a5102922b32013c5e1043a22ec1f585f1118d00866f8800e803b31cc360400f807a001c007801d0042267c02f4021801e00f40038c570042009c138803f0612301201fc007001e00f4010893f18b632a45828bdb003a289410886730db630845ce8241027a03a44c18eef07e9009e0108549007a001c0078c57007a0024003800f17b6301400e8a25042200843398221004e2d5c2ff808a804f007401e8007001e)))) (q (q (ReplayFast.packedGroup 6 0x35c293834f00621714303860506ca34bc0bb802102023cdc210831b1439000611f804f0056237420180c301b6009c00b8131031217442d58d5508921a4c2b88221000201b41db80d3021e131c305800382e60802000c001000601d431e86690c523c144ef89db0932144a036c1890ba20f6c5148a33093204fa027c43d01b6030c015801700263adc06880cf098e175c0278085023a01b42dc80d70196171429a8273007204da036ce1907322ec2027c0cf076e0344245802b00263adc061803b009e386409282f91236245c033c5d1027d013e01d800b0022030c21e84c70bae122c06d80170b72035c1d085b101961714344823f07f203dc06e8273081a09d4040820b0242048c02789bf138226ec4e1814f08a9013e098804f07b628a46ec8a32809f009c34c867f07b6285471d8a1e8057329475b82150186013c71284031c5e002c06180310a4a11141d08523005604440eb4063940a09244fb404f818632946ab8eb302a100f629d82a08067005c4d883db086e27ba013c0c3004e329c4d8869309ce148c22e80fc804f005c01e8027018600cc036804f0b4e0c544f380db13d22794120807b1362018c4f58273060601dc4cc87e8809f030c027852280c7173407e4033806600f621e803d13dd00ce019804f921a00f46e289ee807b005c0314033806601ec06d89e90186009c4f385230b4e00f44f9810b009e17344f5838f0a860c0c1bb88b0809f009c06185230b4e00cc01e810b13e6149403d84490ad209b4027403d807a005c4d8403d804e030c29185c50b4e00cc6d98d550a4a036c039833104e500ce06180af1a1600cc01384410186007418a843700f6036c4f489e7121a27cc01e826f04da09ac4d880fb13d60e3c56f830306ee1fe201ec03d009f279406d89e90186009c4f38221041e150c412884f060604344f580f90fc500f64868d628067036c4f480c3004e279c48680d7128609ac4f9822113ca083c2a182411075009e144802713e202240c88014804f11ac009c2891b5e0224009804b06d238e40cb4017800e00cc3398009062e329c03c8c99002e029c0138e891dfa038c01e8523062e155c1c7811a804f005c053803300f2002418b802708be0fbc084815302e900f628f846701ed009e00b80a7006601e4004831719420ffc06185230b4e0a046858462802f002418b803318fe009c74485ff195a326428e83e7076e0fa41ca807908b6122c29084d7047e3adc33980df194e08846ab82f9069e331c32785d108f60a7c44985ab0a6e076c04c860b04ea005c01d803d00ce284c5e48bf1009e2d0a033c067027e2f345c68a170c9a2fd2033cbed167e283c5e2804f8c6e3b9c332403d807a047c0a18295009d00f601e8719063e1cb201ec85710b213ec42d4027993200cc03c851d07d2116c2908eb70ce6037c653822100120c5c17c834f08f60a7c449862b02ea38640f880c1020a07ba004c033115a00cc3398009015a329c03c8c9918fe08fc75b80df044202f401381a30aae18ac05983e91a16038447b8d57007a009403385d30c16181c29985b909ae193c05b81750132005c04080e502062e445ca840b10ee051443c410382fe27640bf8b3516562d2c3268b4e816f002406f80270346155c1f486731d6e02cc68580670c0e16e43158ca7017a08847448e190202252448a816912c1019e0c482f90ada158420180a71d12101a01ec0670a71009e06180270012329c0198673017a08842ee807907d206cc05b8103007a0dbc44940278012329c0198673017a08842ee80790882110c10a8103071e05541f48b0302ea02d42e7847b004d05562ee81031932147c28e8c9b07c208142988487011100be2218c51005d054e77e8215089105462798a268297030c138826f1e6e377c291414982921eac454842b114505260a487a9084a22920a4c41d08361eb20a3c5af1d41051627d84ff10f5050e3aa875f08361d5a0a0c1410ed610943724141883a106c37740c78022002c063413f88163a2c6ec4127879a043e01b8127021d04f62e981888047008c704411388b2044a09dc12f1b6d04ce0b9848882630f6c51a412f842608445e440b785220a9c056407f84a2235a032cce701cd00d634984e7007210a412c81c7016e00d4032804b00fd049e1ff839c824b247c70c411b8236023a08fc213041e27f208cc3db110d0336066844a822b04543b284250ecd045621784230ee5044e2918031818600c2088cd49061a0372030ccaf00c1042e1868ea101b9040e6b38c95014d0366391872b084e107c216871f0e42036436f40fd87b627ba07dc17701f3030c06b83530a4503de1f7802a81eb001c11b85c309760ce2078c0c30a46186c30c82f703d503ae17c85db144e0b74663402b9c9600ac20340e787963512072c70f0e0e0a5438440e39bbe0b2c2c680a681c303ec0d1409b80aa026a05dc0370175016602a8058802b030c00a40df8d92001a037c0c300dd03761f1800681b710c400340d7990a001a069c2c9000d03464968006819f31f400340c38a9a001a05dc91d0c3900361f8800c81730f6c50a40b783ea36ac0fc40b589c6101427440b38aae3562058c4b11b5102961df83cb137500260528008815f02944f640ab814a2842022c5c5008902a61ed8bae814b0f7400340a1849e09144fa409f846a05cc36e409b851e) (q (ReplayFast.packedGroup 6 0x209c27684e31aa602a2006c04d03fa021a005c0db0231000e00180d08013036c09d80008007005c00180090026036c001800b0f7200242638037073e0f841e683b709d20fe400680c50246122c558800101ae03ec01280f90b72007411f81170b620214044803b1bfa09d4105800f00322a7c555801514e5006606d8001003201b433d86b308aa2ab471d8aa0803329d453b8a6f08aa011c357400f89720002004c00b006e0e7c1f084e9194a0022005c00d001e32940d3808500160e7c1d083e10011003e006845b001a03e40bd400d801a003c19883a1001636bc00e400f87de00342a885d7097613040018ab107ce355c7598013072e003c025844701ee101410c80970ae60064051801d81b6035c15c85b88033036c1108caf05c61eea006c003001a0f841cf839b001600dc22b8109098e38bc6aa400d8006002472c83a1001600844738893098e38bc20181888013000c1f784570a4603dc263801d08c5000e00b800d0886006425a80631562000c01b839f01f600241f084b71ace0242004c0db0712355c29d8caf05c6031c23e80848007036c25b80191ace12d40318ab1000604d40b98027044200e469e83cd0011009e24483e1007d006606d84b500c62ac40008331014e13a40b98235000600ba006c44300c62ac40068331014e13a421b8173046a000c01a400d99e610dc00b80db00c600341c780d701860d2c291400d801a08fc06b400d81b600345588443005a0f341cb80091ace0fe41db806300020064013802914e629d453585950946084c43f402981b62ac40008029158a2a7c255837b007900a65588001096203bc06d8d671562165443f88eb0f8a033427c8c6500c20c84028402781b601742888a79159a29940778213025612943ee80bf0f490066221806300020064288802901b6017400d80ef004e0194320402780ea0f6c035401980320f6c2218063004e2ebc10985430b2a030c447402786f6009c74a84b1007b084c42940278bf619043218ce70cc2009c69d8c5c8033036c2218063003217ec320869507b62e2c61780ef016100365588443005a0f341cb8009080a0ffc03180fb01b6018c55883fd198a14ec1108441043215cc77281ff05c6031c4a983e88013359c0318009000625ec09a8173006a003466a87010e0613dc37f400d88a60034101403581b60004017c221025e1bc2016c0db0886018c5588c9b1a7a0e7c1cd8e4d044200dc6b38437000604d4099402987b62eda00ac0db042601541ba83170332005438d80290441005606d821300aa090c1148375062e066401680c301a200541398052802b1a4c74e84e701ee005429180b50b4e0d142e7875b0c1e141c3af402d81b602cc564838f0a86030c3ae4029805a329c000802906ea084c03f82510c8a190433f8ce7052e34ec13a8cb91c46301a016c0db194e2a7c0168bf101163a4a016c0db194e2a7c01680db045202b45c480b306f20e3c21e85ff1a622d0a016c0db1d25005606d8729007a1d72002c01500020014016401591ee0052002c005005e016c603402f81b6006c02d8bf1167234ec319806f0c7e1c545fe402d800a375c014ca95126e00d2002c8f7000a0056021802d07a63a940144005800a036c00a8bf0800b32c403483db005e001400a898115da385c6084069802a2a52014c029047500be06d8221005e0002028c8ed0f85012e025818d010901262738220805f084c378400980c633cc0048da700920c5c0ba802f071e17fc03e814b011d0126031844300120c5c0ba807900fa002c28f808508fa0fa2001c063000601dc0348051009101de016810080d3018c221809e80a303bc0768a3c8007110c0018049805a0002001c06300a21b0c1ed8ae300062e2c0b88048805b0f4c016405188860142016c02d00d10146031807302e61b0c3648001020203bc36e404f81de1b62023c40b0d2218a402883a48067030c25d8112804f03bc728401d8fa206040a6809512f9003e201813d1aa9000e2aa828307d211f40444001800e036c06180030a46003c0004003802e00040318443000610dc07d800f8186034423e847b0d9a0be2001c0770002018c0198443009e024c67980c3003a05ac007852100060e441678d628007110c03180330126030c0138f1f04d608840018046801f003c06180d704da088401f40778002018c0198443009e024c679800f01860de41c78805100e110421b8cd10a0e200a027c00100c600cc221804f0186005c4df8907086e2704252812b00ee12dc2ea8347128603c46a781470a4217144da80fb0f6226e203bc00100c600cc221804f002e10dc4e0812b137e030c013800f138a0dec2a18595117e208c1c7834d1d1e149a013c017136e02e401380aa80db339c6924063842a001a027c017009e04b44d7404f800e009e21b80008007028403140018056005c06180db009e00041e681e9120a13c472280d304420fcc013844908c6157c2d585231a9e193c20880f305aa00dc2cf82350005009e1e68e4507e610ec22c896f0459000602780c30056009c000843b087200846d980f51b16048c48589171236264448f402181b6030c00b8031144e035c29183210b9a11740888dad0da50006027802b004e005c00089af137e27044dd89c302562642000c02b009e23dc20180c3031216ac6aa844907ee000434980c3002e) (ReplayFast.packedGroup 5 0x4618b86c90002003c1098025001a0664001801118ca035475b810105ea041c663809d006e1c6c17282fd05de1c9c1ce837b0e561c5c27d85770552026c34083e10d9603642c84011801a1b24000800f004a084c36f80ef047e005c002800309ae2a140278eb7003e00dc0648ab500220234020808703f62312005c199007200ac38d40058006139c00286c90002084c00986c90016001600686c90002001400d8003007a0664080803b0dbd006e1ed86c9000600f400d8037000a07c40068001005e03bc1e58023004e0f3472781271c8a1e841ff844103c9008e0f881611ac600c200dc005002707c46e28002800b00340cc86c9002604040028001000600f426e84e30dbe25346a94013800a003436481990006004c7b08dc4802700140018e9f1b89001675b800309ce0034364800100260f6c002897917ca358c0b08be8800b003436480010036004c36386330c7e0f6c3338035006e000c27184dd0332135c12780230c6e048c10c803f08d6064c6e18004807f003400182a502d6358c6094013806a000c26e84e7001a1b24000801b00e6066426b83db17ba317412780ef1d0a004c319807f0046199c61d83610c6e02ec60440358006139c00686c90002135c01a83db160e00fc5ee4035803601cc02086c7078618cc31f866707b601fc0218139007e12e45ea816b0069010e5748aff049e18dc0b58aee807f093c106801f027203a40098022807b036c024403b81b6016201cc0db06f100d606d87388067036c686403181b630ca017c0db185d00b606d8a568057036c1c7402981b609ca013c0db1845009606d82208043036c53e401d81b62a8a00cc0db1535005606d8a9e8027191402b8640801b00ac00b80c30d92000463e83cd001a29bc0208a73076e000c1f4848b09ba29bc4928d630312019c53b400f89ce000a006c00f0026005402a83cb0426036c0318eb711ee000c00c801d0e3a00343458caf022a1b8a00ec0db00c63adc47b8003072a0084006868b195e089417984210282050c1f082930ee100660318eb711ee000c00c8395003a0086390871f0832107420d87230dbe1cac2608874803b036c0068d430d1632bc0a4401981b61c746a18734802b3adc009800f0006084c00a83db12d22e846b1808302522ed200ac0db0026000c1098055009205c403980db0006138c26e84e7018610dc6a9843b11ee03ac01982cf01fe258c157883701ea167c0228272802700ac06d8eb7001e0f2c5c2804101a2030c24580db170a06d40018d6305f2019c5c6400f801e0e8c001801312ce03446b183db00662eba009c06300063294018400f800600ac4b38b9f079a))) (q (ReplayFast.packedGroup 3 0x3400280110e3e002475b800b0002066455a8aa701de0dd436f871b1c8600ca005c00d0d92000400780250426004438f800900163adc2ee8017000a066400980ef01ce1b7c31880d5020e1a4417a82fd17321c6c06c837501c1004e5428aab049a1c4c13c80288023005c3648001001e084c012800500060e5438e8eb7014a0f0c55a40098d9200040078213004a00341fc8017000a066475b80d100220e7438e8037014a0404027800880231b24000800f0426009400680110e260664001839907c2026c149871b0026035417a40138d9200040078213004a00340088713002e001436f80ef009e2a140ab824100d1) (q (ReplayFast.packedGroup 1 0x34364800100820f0c6ec86970d763c44016869b00e21264077805f07f207c473a836b0041000e001800903e2358a004c0170d9200040078213004a) (ReplayFast.packedGroup 0 0xe005c0028009002a000c00e8eb70032))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok22259 : (runProg 6 (evenMask 217) (s22259,get4 s22259 0) p22259).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H2_R1_H3_R1_H3_R1_H1_R1_H4_R1.H2 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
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
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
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
  have Z578 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z583 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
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
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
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
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z699 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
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
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z754 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z770 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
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
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z868 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z878 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z909 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z913 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z914 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z918 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z935 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z973 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z977 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1066 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1092 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1097 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1100 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1103 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1106 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1109 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1112 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1129 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1130 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1150 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1188 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1258 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1295 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.pinC 26 0 (by decide))
  have Z1361 := (m.pinC 26 1 (by decide))
  have Z1377 := (m.lowC 26 0 [27, 24, 30, 18, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [27, 24] (by decide))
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
  have Z1394 := (m.sepC 27 (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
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
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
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
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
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
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1874 := (m.upC 36 0 [37, 32] (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1876 := (m.upC 36 0 [37, 52] (by decide))
  have Z1877 := (m.upC 36 0 [37, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2036 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2130 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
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
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2244 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2245 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2249 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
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
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2352 := (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2403 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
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
  have Z2445 := (m.upC 47 0 [46, 63, 15] (by decide))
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
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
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
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2556 := (m.upC 49 0 [51, 57, 17] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2584 := (m.upC 49 1 [53, 57, 33] (by decide))
  have Z2585 := (m.upC 49 1 [53, 57, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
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
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2876 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2877 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2879 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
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
  have Z3052 := (m.sepC 59 (by decide))
  have Z3069 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3161 := (m.upC 61 0 [60, 63, 45] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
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
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3281 := (m.upC 63 0 [59, 55, 47] (by decide))
  have Z3282 := (m.upC 63 0 [59, 55, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3289 := (m.lowC 63 0 [62, 59, 55, 47, 31] (by decide))
  have Z3290 := (m.lowC 63 0 [61, 59, 55, 47, 31] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3890 := (m.bitC 63 3 (by decide))
  have Z3891 := (m.bitC 63 4 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 49] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 50] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 28, 42] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 49] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 42, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 47, 49] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 49, 55] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 49, 59] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 50, 55] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 50, 59] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 42, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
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
  have Z5761 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [24] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [24] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 12] [24] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [24] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [24] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 20] [24] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 23] [24] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 29] [24] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [24] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 39] [24] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 43] [24] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 45] [24] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 46] [24] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [24] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 12] [24] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [24] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [24] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 20] [24] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [24] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 29] [24] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [24] 1 0 (by decide))
  have Z6069 := (m.poolC false [5, 39] [24] 0 0 (by decide))
  have Z6070 := (m.poolC false [5, 39] [24] 1 0 (by decide))
  have Z6071 := (m.poolC false [5, 39] [58] 0 0 (by decide))
  have Z6074 := (m.poolC false [5, 43] [24] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 45] [24] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 46] [24] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 63] [24] 1 0 (by decide))
  have Z6170 := (m.poolC false [9, 12] [24] 1 0 (by decide))
  have Z6174 := (m.poolC false [9, 15] [24] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [24] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 20] [24] 1 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [24] 1 0 (by decide))
  have Z6190 := (m.poolC false [9, 29] [24] 1 0 (by decide))
  have Z6202 := (m.poolC false [9, 39] [24] 1 0 (by decide))
  have Z6206 := (m.poolC false [9, 43] [24] 1 0 (by decide))
  have Z6210 := (m.poolC false [9, 45] [24] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [24] 1 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [24] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [24] 1 0 (by decide))
  have Z6250 := (m.poolC false [12, 29] [24] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 39] [24] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 45] [24] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [24] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [24] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 29] [24] 1 0 (by decide))
  have Z6314 := (m.poolC false [15, 34] [24] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 39] [24] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 43] [24] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 45] [24] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 46] [24] 1 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [24] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 20] [24] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [24] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 29] [24] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 39] [24] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 43] [24] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 45] [24] 1 0 (by decide))
  have Z6402 := (m.poolC false [20, 23] [24] 1 0 (by decide))
  have Z6406 := (m.poolC false [20, 29] [24] 1 0 (by decide))
  have Z6418 := (m.poolC false [20, 39] [24] 1 0 (by decide))
  have Z6422 := (m.poolC false [20, 43] [24] 1 0 (by decide))
  have Z6426 := (m.poolC false [20, 45] [24] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 29] [24] 1 0 (by decide))
  have Z6458 := (m.poolC false [23, 34] [24] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 39] [24] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 43] [24] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 45] [24] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 46] [24] 1 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [24] 1 0 (by decide))
  have Z6498 := (m.poolC false [29, 34] [24] 1 0 (by decide))
  have Z6502 := (m.poolC false [29, 39] [24] 1 0 (by decide))
  have Z6506 := (m.poolC false [29, 43] [24] 1 0 (by decide))
  have Z6510 := (m.poolC false [29, 45] [24] 1 0 (by decide))
  have Z6514 := (m.poolC false [29, 46] [24] 1 0 (by decide))
  have Z6530 := (m.poolC false [29, 63] [24] 1 0 (by decide))
  have Z6570 := (m.poolC false [34, 39] [24] 1 0 (by decide))
  have Z6574 := (m.poolC false [34, 43] [24] 1 0 (by decide))
  have Z6578 := (m.poolC false [34, 45] [24] 1 0 (by decide))
  have Z6602 := (m.poolC false [39, 43] [24] 1 0 (by decide))
  have Z6606 := (m.poolC false [39, 45] [24] 1 0 (by decide))
  have Z6610 := (m.poolC false [39, 46] [24] 1 0 (by decide))
  have Z6686 := (m.poolC false [46, 63] [24] 1 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 29] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 45] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 45] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 45] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 20, 46] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 46] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 45] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 45, 46] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 45, 63] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 46, 63] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 20, 45] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 20, 45] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 29, 46] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 29] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [12, 17, 39] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 45] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [12, 17, 63] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [12, 20, 29] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [12, 20, 43] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 20, 45] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 29, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [12, 29, 39] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [12, 29, 43] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [12, 29, 46] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 34, 45] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 34, 63] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 43, 45] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 20, 29] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 20, 45] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 29, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 29, 43] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 43, 45] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 20, 45] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 20, 63] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 29, 46] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 45, 46] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 45, 63] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [20, 23, 45] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [20, 23, 46] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [20, 23, 63] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [20, 29, 34] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [20, 29, 43] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [20, 29, 45] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [20, 29, 46] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [20, 29, 63] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [20, 34, 43] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 34, 45] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [20, 39, 45] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [20, 39, 46] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [20, 39, 63] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [20, 43, 45] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [20, 45, 46] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 46] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [29, 39, 46] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [29, 43, 46] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 46, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 45, 46] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 45, 63] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [43, 46, 63] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  intro h8 h38 h52 h71 h72 h98 h103 h108 h116 h118 h119 h123
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := posOk (f:=f) (i:=38) ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mpr h38)
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u71 := posOk (f:=f) (i:=71) ((cell (p:=z) (x:=6) (s:=1) (by decide) (by decide)).mpr h71)
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := posOk (f:=f) (i:=98) ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mpr h98)
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := posOk (f:=f) (i:=118) ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mpr h118)
  have u119 := posOk (f:=f) (i:=119) ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mpr h119)
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u27 := Z1360
  have u91 := Z1361
  have u37 := Z1871
  have u101 := Z1872
  have u39 := (R u38 (R u37 Z1873 37) 38)
  have u33 := (R u38 (R u37 Z1874 37) 38)
  have u45 := (R u38 (R u37 Z1875 37) 38)
  have u53 := (R u38 (R u37 Z1876 37) 38)
  have u5 := (R u38 (R u37 Z1877 37) 38)
  have u102 := (R u38 Z1905 38)
  have u117 := (R u119 (R u118 (R u101 Z2729 101) 118) 119)
  have u54 := (R u118 Z2753 118)
  have u55 := (R u119 Z2806 119)
  have u57 := Z2912
  have u121 := Z2913
  have u69 := (R u101 (R u71 (R u65 Z233 65) 71) 101)
  have u97 := (R u101 (R u98 (R u65 Z1692 65) 98) 101)
  have u109 := (R (R (R (R u101 (R (R Z1904 u69 69) u97 97) 101) u102 102) u103 103) u117 117)
  have good : Claims4 f s22259 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z5141,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u91 Z973 91),Z6801,(R u91 Z973 91),(R u91 Z973 91)⟩,⟨(R u98 Z2160 98),Z7583,(R u98 Z2160 98),(R u98 Z2160 98)⟩,Z3289⟩,⟨⟨(R u71 Z343 71),Z5401,(R u71 Z343 71),(R u71 Z343 71)⟩,⟨(R u71 Z1182 71),Z6950,(R u71 Z1182 71),(R u71 Z1182 71)⟩,Z2418,Z3564⟩,⟨⟨(R Z613 u108 108),Z5870,(R Z613 u108 108),(R Z613 u108 108)⟩,⟨Z1447,Z7243,Z1447,Z1447⟩,(R u52 Z2655 52),(R (R Z4763 u8 8) u72 72)⟩,⟨⟨(R u71 Z752 71),(R Z6422 u108 108),(R u71 Z752 71),(R u71 Z752 71)⟩,⟨Z1636,Z7417,Z1636,Z1636⟩,(R u121 Z2976 121),(R (R Z4891 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u1 Z40 1),Z5184,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R Z1038 u116 116),Z6834,(R Z1038 u116 116),(R Z1038 u116 116)⟩,⟨Z2230,Z7652,Z2230,Z2230⟩,Z3317⟩,⟨⟨Z469,Z5469,Z469,Z469⟩,⟨Z1238,Z6976,Z1238,Z1238⟩,Z2446,Z3691⟩,⟨⟨(R Z665 u69 69),Z6034,(R Z665 u69 69),(R Z665 u69 69)⟩,⟨Z1505,(R Z7300 u108 108),Z1505,Z1505⟩,(R u118 Z2797 118),(R (R Z4791 u8 8) u72 72)⟩,⟨⟨(R Z803 u8 8),(R Z6574 u108 108),(R Z803 u8 8),(R Z803 u8 8)⟩,⟨(R (R u98 (R Z1763 u97 97) 98) u102 102),Z7455,(R (R u98 (R Z1763 u97 97) 98) u102 102),(R (R u98 (R Z1763 u97 97) 98) u102 102)⟩,(R (R (R Z3103 u108 108) u116 116) u123 123),Z4942⟩⟩,⟨⟨⟨(R u1 Z92 1),Z5341,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1096,Z6904,Z1096,Z1096⟩,⟨(R u109 (R u101 Z2316 101) 109),(R Z7705 u108 108),(R u109 (R u101 Z2316 101) 109),(R u109 (R u101 Z2316 101) 109)⟩,Z3375⟩,⟨⟨Z499,Z5748,Z499,Z499⟩,⟨Z1353,Z7011,Z1353,Z1353⟩,Z2481,Z3795⟩,⟨⟨Z686,Z6174,Z686,Z686⟩,⟨Z1535,Z7335,Z1535,Z1535⟩,(R u52 Z2876 52),(R (R Z4826 u8 8) u72 72)⟩,⟨⟨Z830,Z6725,Z830,Z830⟩,⟨Z1827,Z7495,Z1827,Z1827⟩,(R u118 Z3195 118),Z5033⟩⟩,⟨⟨⟨(R Z167 u8 8),Z5374,(R Z167 u8 8),(R Z167 u8 8)⟩,⟨Z1132,Z6926,Z1132,Z1132⟩,⟨(R u109 Z2365 109),(R Z7797 u108 108),(R u109 Z2365 109),(R u109 Z2365 109)⟩,Z3472⟩,⟨⟨(R u91 Z557 91),Z5793,(R u91 Z557 91),(R u91 Z557 91)⟩,⟨(R u91 Z1390 91),Z7194,(R u91 Z1390 91),(R u91 Z1390 91)⟩,(R u98 Z2577 98),(R (R Z4740 u8 8) u72 72)⟩,⟨⟨Z710,Z6306,Z710,Z710⟩,⟨(R u91 Z1584 91),Z7371,(R u91 Z1584 91),(R u91 Z1584 91)⟩,(R u121 Z2932 121),(R (R Z4857 u8 8) u72 72)⟩,⟨⟨Z918,Z6773,Z918,Z918⟩,⟨Z2054,Z7540,Z2054,Z2054⟩,Z3266,Z5083⟩⟩⟩,⟨⟨⟨⟨(R (R (R u1 Z18 1) u5 5) u33 33),Z5146,(R (R (R u1 Z18 1) u5 5) u33 33),(R (R (R u1 Z18 1) u5 5) u33 33)⟩,⟨(R u91 Z982 91),Z6812,(R u91 Z982 91),(R u91 Z982 91)⟩,⟨Z2170,Z7599,Z2170,Z2170⟩,Z3294⟩,⟨⟨(R (R (R u71 (R Z350 u69 69) 71) u72 72) u103 103),Z5405,(R (R (R u71 (R Z350 u69 69) 71) u72 72) u103 103),(R (R (R u71 (R Z350 u69 69) 71) u72 72) u103 103)⟩,⟨(R u119 (R u71 Z1190 71) 119),Z6954,(R u119 (R u71 Z1190 71) 119),(R u119 (R u71 Z1190 71) 119)⟩,(R Z2433 u103 103),Z3613⟩,⟨⟨(R Z617 u108 108),Z5962,(R Z617 u108 108),(R Z617 u108 108)⟩,⟨Z1481,(R Z7265 u108 108),Z1481,Z1481⟩,(R u52 Z2659 52),(R (R Z4773 u8 8) u72 72)⟩,⟨⟨(R u71 Z758 71),Z6462,(R u71 Z758 71),(R u71 Z758 71)⟩,⟨Z1652,(R Z7427 u108 108),Z1652,Z1652⟩,(R u121 Z2980 121),(R (R Z4899 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u65 Z63 65),Z5294,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1042,Z6850,Z1042,Z1042⟩,⟨Z2236,Z7661,Z2236,Z2236⟩,Z3323⟩,⟨⟨Z478,Z5485,Z478,Z478⟩,⟨(R u57 (R u27 Z1258 27) 57),Z6984,(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,Z2450,Z3725⟩,⟨⟨Z674,Z6050,Z674,Z674⟩,⟨Z1510,Z7308,Z1510,Z1510⟩,(R u118 (R (R Z2804 u102 102) u117 117) 118),(R (R Z4795 u8 8) u72 72)⟩,⟨⟨Z809,Z6610,Z809,Z809⟩,⟨(R (R Z1788 u33 33) u39 39),Z7462,(R (R Z1788 u33 33) u39 39),(R (R Z1788 u33 33) u39 39)⟩,(R u121 Z3138 121),Z4957⟩⟩,⟨⟨⟨(R u65 Z118 65),Z5352,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1101,Z6909,Z1101,Z1101⟩,⟨(R u109 Z2325 109),(R Z7712 u108 108),(R u109 Z2325 109),(R u109 Z2325 109)⟩,Z3413⟩,⟨⟨Z507,Z5752,Z507,Z507⟩,⟨Z1357,(R Z7021 u108 108),Z1357,Z1357⟩,Z2485,Z3854⟩,⟨⟨Z690,Z6190,Z690,Z690⟩,⟨Z1540,Z7342,Z1540,Z1540⟩,(R (R Z2883 u54 54) u55 55),(R (R Z4838 u8 8) u72 72)⟩,⟨⟨(R u65 Z866 65),Z6750,(R u65 Z866 65),(R u65 Z866 65)⟩,⟨(R u52 Z1837 52),(R Z7505 u108 108),(R u52 Z1837 52),(R u52 Z1837 52)⟩,(R u118 Z3201 118),Z5051⟩⟩,⟨⟨⟨(R Z189 u72 72),Z5378,(R Z189 u72 72),(R Z189 u72 72)⟩,⟨(R u118 Z1137 118),Z6933,(R u118 Z1137 118),(R u118 Z1137 118)⟩,⟨(R Z2381 u102 102),Z7807,(R Z2381 u102 102),(R Z2381 u102 102)⟩,Z3491⟩,⟨⟨Z576,Z5829,Z576,Z576⟩,⟨(R u27 Z1401 27),Z7209,(R u27 Z1401 27),(R u27 Z1401 27)⟩,(R u98 Z2587 98),(R (R Z4744 u8 8) u72 72)⟩,⟨⟨Z714,Z6326,Z714,Z714⟩,⟨(R u91 Z1591 91),Z7383,(R u91 Z1591 91),(R u91 Z1591 91)⟩,(R u121 Z2940 121),(R (R Z4869 u8 8) u72 72)⟩,⟨⟨Z924,Z6781,Z924,Z924⟩,⟨(R (R (R Z2061 u72 72) u102 102) u103 103),Z7552,(R (R (R Z2061 u72 72) u102 102) u103 103),(R (R (R Z2061 u72 72) u102 102) u103 103)⟩,Z3271,Z5090⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z5165,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u52 Z1005 52),Z6821,(R u52 Z1005 52),(R u52 Z1005 52)⟩,⟨(R (R Z2219 u108 108) u123 123),(R Z7612 u108 108),(R (R Z2219 u108 108) u123 123),(R (R Z2219 u108 108) u123 123)⟩,Z3303⟩,⟨⟨(R u1 Z411 1),Z5415,(R u1 Z411 1),(R u1 Z411 1)⟩,⟨Z1210,Z6962,Z1210,Z1210⟩,Z2438,Z3642⟩,⟨⟨(R (R Z642 u5 5) u45 45),Z5978,(R (R Z642 u5 5) u45 45),(R (R Z642 u5 5) u45 45)⟩,⟨Z1496,Z7278,Z1496,Z1496⟩,(R u52 Z2663 52),(R (R Z4783 u8 8) u72 72)⟩,⟨⟨(R u71 Z765 71),Z6490,(R u71 Z765 71),(R u71 Z765 71)⟩,⟨Z1657,Z7435,Z1657,Z1657⟩,(R u57 (R u27 Z3003 27) 57),(R (R Z4903 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u65 Z67 65),Z5315,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R (R Z1067 u5 5) u53 53),Z6862,(R (R Z1067 u5 5) u53 53),(R (R Z1067 u5 5) u53 53)⟩,⟨Z2244,(R Z7672 u108 108),Z2244,Z2244⟩,Z3351⟩,⟨⟨Z485,Z5659,Z485,Z485⟩,⟨(R u121 (R u91 Z1296 91) 121),Z6991,(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,Z2454,Z3743⟩,⟨⟨Z678,Z6069,Z678,Z678⟩,⟨Z1514,Z7314,Z1514,Z1514⟩,(R u119 Z2841 119),(R (R Z4801 u8 8) u72 72)⟩,⟨⟨Z816,Z6716,Z816,Z816⟩,⟨(R (R Z1813 u97 97) u103 103),(R Z7469 u108 108),(R (R Z1813 u97 97) u103 103),(R (R Z1813 u97 97) u103 103)⟩,Z3158,Z5003⟩⟩,⟨⟨⟨(R u65 Z129 65),Z5361,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1109,Z6916,Z1109,Z1109⟩,⟨Z2345,Z7722,Z2345,Z2345⟩,Z3443⟩,⟨⟨Z511,Z5765,Z511,Z511⟩,⟨(R u91 Z1379 91),Z7173,(R u91 Z1379 91),(R u91 Z1379 91)⟩,(R u121 Z2523 121),Z3874⟩,⟨⟨Z700,Z6234,Z700,Z700⟩,⟨Z1544,Z7347,Z1544,Z1544⟩,(R u119 Z2893 119),(R (R Z4847 u8 8) u72 72)⟩,⟨⟨Z883,Z6758,Z883,Z883⟩,⟨Z1851,Z7513,Z1851,Z1851⟩,Z3211,Z5069⟩⟩,⟨⟨⟨(R Z193 u72 72),Z5383,(R Z193 u72 72),(R Z193 u72 72)⟩,⟨(R u118 Z1141 118),Z6938,(R u118 Z1141 118),(R u118 Z1141 118)⟩,⟨Z2392,(R Z7826 u108 108),Z2392,Z2392⟩,Z3521⟩,⟨⟨Z585,Z5850,Z585,Z585⟩,⟨(R u91 Z1424 91),Z7227,(R u91 Z1424 91),(R u91 Z1424 91)⟩,(R u119 Z2639 119),(R (R Z4752 u8 8) u72 72)⟩,⟨⟨Z718,Z6354,Z718,Z718⟩,⟨(R u91 Z1598 91),Z7400,(R u91 Z1598 91),(R u91 Z1598 91)⟩,(R u121 Z2944 121),(R (R Z4879 u8 8) u72 72)⟩,⟨⟨Z930,Z6788,Z930,Z930⟩,⟨(R u121 Z2100 121),(R Z7571 u108 108),(R u121 Z2100 121),(R u121 Z2100 121)⟩,Z3275,Z5115⟩⟩⟩,⟨⟨⟨⟨Z35,Z5177,Z35,Z35⟩,⟨Z1029,Z6828,Z1029,Z1029⟩,⟨Z2224,(R Z7636 u108 108),Z2224,Z2224⟩,Z3311⟩,⟨⟨(R u65 Z441 65),Z5443,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R Z1224 u8 8),Z6971,(R Z1224 u8 8),(R Z1224 u8 8)⟩,Z2442,Z3649⟩,⟨⟨(R u109 Z651 109),Z5998,(R u109 Z651 109),(R u109 Z651 109)⟩,⟨Z1501,Z7295,Z1501,Z1501⟩,(R u52 Z2667 52),(R (R Z4787 u8 8) u72 72)⟩,⟨⟨Z777,Z6510,Z777,Z777⟩,⟨(R u98 Z1754 98),Z7439,(R u98 Z1754 98),(R u98 Z1754 98)⟩,(R (R (R Z3099 u108 108) u116 116) u123 123),Z4918⟩⟩,⟨⟨⟨(R u98 (R u65 Z71 65) 98),Z5322,(R u98 (R u65 Z71 65) 98),(R u98 (R u65 Z71 65) 98)⟩,⟨(R (R Z1092 u69 69) u117 117),Z6877,(R (R Z1092 u69 69) u117 117),(R (R Z1092 u69 69) u117 117)⟩,⟨(R u109 (R u101 Z2307 101) 109),Z7697,(R u109 (R u101 Z2307 101) 109),(R u109 (R u101 Z2307 101) 109)⟩,Z3357⟩,⟨⟨Z492,Z5735,Z492,Z492⟩,⟨Z1330,Z7004,Z1330,Z1330⟩,Z2470,Z3753⟩,⟨⟨Z682,Z6078,Z682,Z682⟩,⟨Z1519,(R Z7325 u108 108),Z1519,Z1519⟩,(R u119 (R (R Z2856 u103 103) u117 117) 119),(R (R Z4806 u8 8) u72 72)⟩,⟨⟨(R Z825 u72 72),Z6720,(R Z825 u72 72),(R Z825 u72 72)⟩,⟨Z1823,Z7482,Z1823,Z1823⟩,(R Z3184 u54 54),Z5021⟩⟩,⟨⟨⟨(R Z163 u8 8),Z5369,(R Z163 u8 8),(R Z163 u8 8)⟩,⟨(R u118 Z1128 118),Z6921,(R u118 Z1128 118),(R u118 Z1128 118)⟩,⟨(R u109 Z2358 109),Z7771,(R u109 Z2358 109),(R u109 Z2358 109)⟩,Z3449⟩,⟨⟨(R u91 Z548 91),Z5779,(R u91 Z548 91),(R u91 Z548 91)⟩,⟨(R u91 Z1384 91),Z7182,(R u91 Z1384 91),(R u91 Z1384 91)⟩,(R u52 Z2545 52),Z3890⟩,⟨⟨Z705,Z6262,Z705,Z705⟩,⟨Z1549,Z7364,Z1549,Z1549⟩,(R u118 Z2901 118),(R (R Z4852 u8 8) u72 72)⟩,⟨⟨Z909,Z6768,Z909,Z909⟩,⟨(R u38 (R u37 Z1909 37) 38),Z7521,(R u38 (R u37 Z1909 37) 38),(R u38 (R u37 Z1909 37) 38)⟩,(R u119 Z3257 119),Z5078⟩⟩,⟨⟨⟨(R (R (R Z295 u69 69) u72 72) u102 102),Z5393,(R (R (R Z295 u69 69) u72 72) u102 102),(R (R (R Z295 u69 69) u72 72) u102 102)⟩,⟨Z1150,Z6945,Z1150,Z1150⟩,(R (R Z2406 u39 39) u45 45),Z3546⟩,⟨⟨Z603,Z5854,Z603,Z603⟩,⟨(R u91 Z1428 91),Z7233,(R u91 Z1428 91),(R u91 Z1428 91)⟩,(R u52 Z2651 52),(R (R Z4757 u8 8) u72 72)⟩,⟨⟨Z722,Z6378,Z722,Z722⟩,⟨Z1622,Z7405,Z1622,Z1622⟩,(R u57 Z2953 57),(R (R Z4886 u8 8) u72 72)⟩,⟨⟨Z934,Z6795,Z934,Z934⟩,⟨Z2117,Z7579,Z2117,Z2117⟩,Z3280,Z5127⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z5142,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u91 Z977 91),Z6805,(R u91 Z977 91),(R u91 Z977 91)⟩,⟨(R u98 Z2161 98),Z7587,(R u98 Z2161 98),(R u98 Z2161 98)⟩,Z3290⟩,⟨⟨(R (R u71 (R Z347 u69 69) 71) u72 72),Z5402,(R (R u71 (R Z347 u69 69) 71) u72 72),(R (R u71 (R Z347 u69 69) 71) u72 72)⟩,⟨(R u119 (R u71 Z1184 71) 119),Z6951,(R u119 (R u71 Z1184 71) 119),(R u119 (R u71 Z1184 71) 119)⟩,(R u109 Z2420 109),Z3570⟩,⟨⟨(R Z614 u108 108),Z5871,(R Z614 u108 108),(R Z614 u108 108)⟩,⟨Z1455,Z7247,Z1455,Z1455⟩,(R u52 Z2656 52),(R (R Z4765 u8 8) u72 72)⟩,⟨⟨Z753,Z6426,Z753,Z753⟩,⟨Z1644,Z7423,Z1644,Z1644⟩,(R u121 Z2977 121),(R (R Z4894 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u1 Z41 1),Z5187,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R Z1039 u116 116),Z6838,(R Z1039 u116 116),(R Z1039 u116 116)⟩,⟨Z2232,Z7654,Z2232,Z2232⟩,Z3319⟩,⟨⟨Z471,Z5473,Z471,Z471⟩,⟨(R Z1250 u72 72),Z6977,(R Z1250 u72 72),(R Z1250 u72 72)⟩,Z2447,Z3692⟩,⟨⟨Z671,Z6038,Z671,Z671⟩,⟨Z1506,Z7301,Z1506,Z1506⟩,(R u118 (R (R Z2800 u102 102) u117 117) 118),(R (R Z4792 u8 8) u72 72)⟩,⟨⟨Z804,Z6578,Z804,Z804⟩,⟨Z1765,Z7456,Z1765,Z1765⟩,(R u57 Z3112 57),Z4944⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z5342,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z1097,Z6905,Z1097,Z1097⟩,⟨(R u109 (R u101 Z2317 101) 109),Z7706,(R u109 (R u101 Z2317 101) 109),(R u109 (R u101 Z2317 101) 109)⟩,Z3376⟩,⟨⟨Z501,Z5749,Z501,Z501⟩,⟨Z1354,Z7015,Z1354,Z1354⟩,(R Z2482 u108 108),Z3823⟩,⟨⟨Z687,Z6178,Z687,Z687⟩,⟨Z1537,(R Z7336 u108 108),Z1537,Z1537⟩,(R u52 Z2877 52),(R (R Z4827 u8 8) u72 72)⟩,⟨⟨(R u1 Z836 1),Z6726,(R u1 Z836 1),(R u1 Z836 1)⟩,⟨(R u52 Z1828 52),Z7500,(R u52 Z1828 52),(R u52 Z1828 52)⟩,(R u118 Z3198 118),Z5037⟩⟩,⟨⟨⟨Z176,Z5375,Z176,Z176⟩,⟨(R u118 Z1134 118),Z6927,(R u118 Z1134 118),(R u118 Z1134 118)⟩,⟨Z2367,(R Z7798 u108 108),Z2367,Z2367⟩,Z3475⟩,⟨⟨(R u91 Z558 91),Z5799,(R u91 Z558 91),(R u91 Z558 91)⟩,⟨(R (R u91 Z1393 91) u123 123),Z7196,(R (R u91 Z1393 91) u123 123),(R (R u91 Z1393 91) u123 123)⟩,(R u118 (R u98 Z2584 98) 118),(R (R Z4741 u8 8) u72 72)⟩,⟨⟨Z711,Z6314,Z711,Z711⟩,⟨(R u91 Z1585 91),Z7372,(R u91 Z1585 91),(R u91 Z1585 91)⟩,(R u121 Z2933 121),(R (R Z4858 u8 8) u72 72)⟩,⟨⟨Z920,Z6774,Z920,Z920⟩,⟨(R (R Z2058 u102 102) u103 103),Z7541,(R (R Z2058 u102 102) u103 103),(R (R Z2058 u102 102) u103 103)⟩,Z3268,Z5084⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z5151,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z989,Z6813,Z989,Z989⟩,⟨Z2175,Z7606,Z2175,Z2175⟩,Z3296⟩,⟨⟨(R (R u71 (R Z352 u69 69) 71) u103 103),Z5408,(R (R u71 (R Z352 u69 69) 71) u103 103),(R (R u71 (R Z352 u69 69) 71) u103 103)⟩,⟨(R u119 (R u71 Z1193 71) 119),Z6958,(R u119 (R u71 Z1193 71) 119),(R u119 (R u71 Z1193 71) 119)⟩,Z2435,Z3614⟩,⟨⟨Z618,Z5966,Z618,Z618⟩,⟨Z1482,Z7266,Z1482,Z1482⟩,(R u52 Z2660 52),(R (R Z4776 u8 8) u72 72)⟩,⟨⟨(R u71 Z759 71),(R Z6466 u108 108),(R u71 Z759 71),(R u71 Z759 71)⟩,⟨Z1653,Z7428,Z1653,Z1653⟩,(R u121 Z2981 121),(R (R Z4900 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u65 Z64 65),Z5307,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R Z1063 u5 5),(R Z6856 u108 108),(R Z1063 u5 5),(R Z1063 u5 5)⟩,⟨Z2239,Z7662,Z2239,Z2239⟩,Z3325⟩,⟨⟨Z480,Z5491,Z480,Z480⟩,⟨(R u121 (R u91 Z1284 91) 121),(R Z6985 u108 108),(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,Z2451,Z3727⟩,⟨⟨Z675,Z6054,Z675,Z675⟩,⟨Z1511,Z7309,Z1511,Z1511⟩,(R u118 (R Z2805 u102 102) 118),(R (R Z4796 u8 8) u72 72)⟩,⟨⟨Z810,Z6686,Z810,Z810⟩,⟨Z1799,Z7463,Z1799,Z1799⟩,(R u121 (R u109 Z3143 109) 121),Z4958⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z5353,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1103,(R Z6910 u108 108),Z1103,Z1103⟩,⟨Z2329,(R Z7713 u108 108),Z2329,Z2329⟩,Z3415⟩,⟨⟨Z508,Z5761,Z508,Z508⟩,⟨Z1358,Z7022,Z1358,Z1358⟩,(R Z2486 u108 108),Z3859⟩,⟨⟨Z691,Z6202,Z691,Z691⟩,⟨Z1541,Z7344,Z1541,Z1541⟩,(R u119 (R u118 Z2887 118) 119),(R (R Z4841 u8 8) u72 72)⟩,⟨⟨(R u65 Z868 65),Z6752,(R u65 Z868 65),(R u65 Z868 65)⟩,⟨(R u52 Z1838 52),Z7506,(R u52 Z1838 52),(R u52 Z1838 52)⟩,(R u118 Z3202 118),Z5055⟩⟩,⟨⟨⟨(R Z190 u72 72),Z5379,(R Z190 u72 72),(R Z190 u72 72)⟩,⟨Z1138,Z6934,Z1138,Z1138⟩,⟨Z2382,Z7811,Z2382,Z2382⟩,Z3495⟩,⟨⟨Z578,Z5840,Z578,Z578⟩,⟨(R u91 Z1421 91),Z7219,(R u91 Z1421 91),(R u91 Z1421 91)⟩,Z2594,(R (R Z4746 u8 8) u72 72)⟩,⟨⟨Z715,Z6330,Z715,Z715⟩,⟨(R u91 Z1592 91),Z7387,(R u91 Z1592 91),(R u91 Z1592 91)⟩,(R u121 Z2941 121),(R (R Z4873 u8 8) u72 72)⟩,⟨⟨Z925,Z6782,Z925,Z925⟩,⟨(R (R Z2063 u72 72) u102 102),Z7556,(R (R Z2063 u72 72) u102 102),(R (R Z2063 u72 72) u102 102)⟩,Z3272,Z5091⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z5171,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u52 Z1008 52),(R Z6822 u108 108),(R u52 Z1008 52),(R u52 Z1008 52)⟩,⟨(R (R Z2220 u108 108) u123 123),Z7618,(R (R Z2220 u108 108) u123 123),(R (R Z2220 u108 108) u123 123)⟩,Z3306⟩,⟨⟨(R u1 Z415 1),Z5417,(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1216,Z6963,Z1216,Z1216⟩,Z2439,Z3644⟩,⟨⟨(R (R Z643 u5 5) u45 45),Z5982,(R (R Z643 u5 5) u45 45),(R (R Z643 u5 5) u45 45)⟩,⟨Z1498,Z7282,Z1498,Z1498⟩,(R u52 Z2664 52),(R (R Z4784 u8 8) u72 72)⟩,⟨⟨(R u71 Z768 71),Z6498,(R u71 Z768 71),(R u71 Z768 71)⟩,⟨Z1658,Z7436,Z1658,Z1658⟩,Z3052,Z4905⟩⟩,⟨⟨⟨(R u98 (R u65 Z68 65) 98),Z5316,(R u98 (R u65 Z68 65) 98),(R u98 (R u65 Z68 65) 98)⟩,⟨Z1070,(R Z6863 u108 108),Z1070,Z1070⟩,⟨Z2245,Z7673,Z2245,Z2245⟩,Z3352⟩,⟨⟨Z486,Z5661,Z486,Z486⟩,⟨Z1307,Z7001,Z1307,Z1307⟩,Z2455,Z3745⟩,⟨⟨Z679,Z6070,Z679,Z679⟩,⟨Z1515,Z7319,Z1515,Z1515⟩,(R u119 Z2850 119),(R (R Z4802 u8 8) u72 72)⟩,⟨⟨Z819,Z6717,Z819,Z819⟩,⟨(R (R Z1814 u97 97) u103 103),(R Z7473 u108 108),(R (R Z1814 u97 97) u103 103),(R (R Z1814 u97 97) u103 103)⟩,Z3161,Z5004⟩⟩,⟨⟨⟨(R u65 Z130 65),Z5366,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1112,Z6917,Z1112,Z1112⟩,⟨Z2348,Z7726,Z2348,Z2348⟩,Z3445⟩,⟨⟨(R u91 Z541 91),Z5774,(R u91 Z541 91),(R u91 Z541 91)⟩,⟨(R u91 Z1380 91),Z7177,(R u91 Z1380 91),(R u91 Z1380 91)⟩,(R u121 Z2529 121),Z3875⟩,⟨⟨Z701,Z6238,Z701,Z701⟩,⟨Z1546,Z7348,Z1546,Z1546⟩,(R u119 Z2894 119),(R (R Z4849 u8 8) u72 72)⟩,⟨⟨Z898,Z6764,Z898,Z898⟩,⟨(R u98 Z1857 98),Z7514,(R u98 Z1857 98),(R u98 Z1857 98)⟩,(R u119 Z3239 119),Z5072⟩⟩,⟨⟨⟨Z247,Z5387,Z247,Z247⟩,⟨Z1142,(R Z6939 u108 108),Z1142,Z1142⟩,⟨Z2401,Z7836,Z2401,Z2401⟩,Z3522⟩,⟨⟨Z593,Z5851,Z593,Z593⟩,⟨(R u91 Z1425 91),Z7230,(R u91 Z1425 91),(R u91 Z1425 91)⟩,(R (R Z2644 u116 116) u123 123),(R (R Z4753 u8 8) u72 72)⟩,⟨⟨Z719,Z6358,Z719,Z719⟩,⟨Z1606,Z7402,Z1606,Z1606⟩,(R (R u121 Z2945 121) u123 123),(R (R Z4880 u8 8) u72 72)⟩,⟨⟨Z931,Z6792,Z931,Z931⟩,⟨(R u121 (R u109 Z2102 109) 121),Z7572,(R u121 (R u109 Z2102 109) 121),(R u121 (R u109 Z2102 109) 121)⟩,Z3276,Z5116⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z5178,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1032,Z6831,Z1032,Z1032⟩,⟨Z2226,Z7637,Z2226,Z2226⟩,Z3314⟩,⟨⟨Z455,Z5459,Z455,Z455⟩,⟨(R Z1225 u8 8),Z6973,(R Z1225 u8 8),(R Z1225 u8 8)⟩,Z2443,Z3651⟩,⟨⟨(R u109 Z654 109),(R Z6002 u108 108),(R u109 Z654 109),(R u109 Z654 109)⟩,⟨Z1502,Z7296,Z1502,Z1502⟩,(R u52 Z2672 52),(R (R Z4788 u8 8) u72 72)⟩,⟨⟨(R Z798 u8 8),Z6514,(R Z798 u8 8),(R Z798 u8 8)⟩,⟨(R (R u98 (R Z1759 u97 97) 98) u102 102),Z7443,(R (R u98 (R Z1759 u97 97) 98) u102 102),(R (R u98 (R Z1759 u97 97) 98) u102 102)⟩,(R (R Z3100 u116 116) u123 123),Z4921⟩⟩,⟨⟨⟨Z88,Z5323,Z88,Z88⟩,⟨(R (R Z1093 u69 69) u117 117),Z6901,(R (R Z1093 u69 69) u117 117),(R (R Z1093 u69 69) u117 117)⟩,⟨(R u109 (R u101 Z2310 101) 109),Z7699,(R u109 (R u101 Z2310 101) 109),(R u109 (R u101 Z2310 101) 109)⟩,Z3359⟩,⟨⟨Z495,Z5736,Z495,Z495⟩,⟨Z1344,Z7008,Z1344,Z1344⟩,Z2475,Z3754⟩,⟨⟨Z683,Z6082,Z683,Z683⟩,⟨Z1527,Z7326,Z1527,Z1527⟩,(R u119 (R Z2857 u103 103) 119),(R (R Z4809 u8 8) u72 72)⟩,⟨⟨(R Z827 u72 72),Z6722,(R Z827 u72 72),(R Z827 u72 72)⟩,⟨(R u52 Z1824 52),Z7489,(R u52 Z1824 52),(R u52 Z1824 52)⟩,(R u118 Z3192 118),Z5022⟩⟩,⟨⟨⟨(R Z164 u8 8),Z5370,(R Z164 u8 8),(R Z164 u8 8)⟩,⟨Z1129,Z6923,Z1129,Z1129⟩,⟨(R u109 Z2359 109),Z7775,(R u109 Z2359 109),(R u109 Z2359 109)⟩,Z3469⟩,⟨⟨(R u91 Z550 91),Z5780,(R u91 Z550 91),(R u91 Z550 91)⟩,⟨(R u91 Z1385 91),Z7188,(R u91 Z1385 91),(R u91 Z1385 91)⟩,(R u52 Z2556 52),Z3891⟩,⟨⟨Z706,Z6270,Z706,Z706⟩,⟨Z1552,Z7365,Z1552,Z1552⟩,Z2905,(R (R Z4853 u8 8) u72 72)⟩,⟨⟨Z910,Z6770,Z910,Z910⟩,⟨(R u38 (R u37 Z1914 37) 38),Z7531,(R u38 (R u37 Z1914 37) 38),(R u38 (R u37 Z1914 37) 38)⟩,(R Z3260 u123 123),Z5080⟩⟩,⟨⟨⟨(R (R (R Z296 u69 69) u72 72) u102 102),Z5394,(R (R (R Z296 u69 69) u72 72) u102 102),(R (R (R Z296 u69 69) u72 72) u102 102)⟩,⟨(R u71 Z1177 71),Z6946,(R u71 Z1177 71),(R u71 Z1177 71)⟩,(R u109 Z2411 109),Z3547⟩,⟨⟨Z605,Z5857,Z605,Z605⟩,⟨(R u91 Z1429 91),Z7237,(R u91 Z1429 91),(R u91 Z1429 91)⟩,(R u52 Z2652 52),(R (R Z4759 u8 8) u72 72)⟩,⟨⟨Z723,Z6402,Z723,Z723⟩,⟨Z1626,Z7406,Z1626,Z1626⟩,(R u121 Z2973 121),(R (R Z4887 u8 8) u72 72)⟩,⟨⟨Z935,Z6798,Z935,Z935⟩,⟨Z2130,Z7580,Z2130,Z2130⟩,Z3281,Z5131⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z5144,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨(R u91 Z979 91),Z6806,(R u91 Z979 91),(R u91 Z979 91)⟩,⟨(R u98 Z2163 98),Z7597,(R u98 Z2163 98),(R u98 Z2163 98)⟩,Z3291⟩,⟨⟨(R (R (R u71 (R Z348 u69 69) 71) u72 72) u103 103),Z5403,(R (R (R u71 (R Z348 u69 69) 71) u72 72) u103 103),(R (R (R u71 (R Z348 u69 69) 71) u72 72) u103 103)⟩,⟨(R u71 Z1186 71),(R Z6952 u108 108),(R u71 Z1186 71),(R u71 Z1186 71)⟩,(R u109 Z2421 109),Z3572⟩,⟨⟨(R Z615 u108 108),Z5872,(R Z615 u108 108),(R Z615 u108 108)⟩,⟨Z1461,Z7257,Z1461,Z1461⟩,(R u52 Z2657 52),(R (R Z4766 u8 8) u72 72)⟩,⟨⟨Z754,Z6450,Z754,Z754⟩,⟨Z1646,Z7425,Z1646,Z1646⟩,(R u121 Z2978 121),(R (R Z4895 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u1 Z43 1),Z5204,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R Z1040 u116 116),Z6848,(R Z1040 u116 116),(R Z1040 u116 116)⟩,⟨Z2233,Z7659,Z2233,Z2233⟩,Z3320⟩,⟨⟨Z472,Z5478,Z472,Z472⟩,⟨(R Z1251 u72 72),Z6981,(R Z1251 u72 72),(R Z1251 u72 72)⟩,Z2448,Z3694⟩,⟨⟨Z672,Z6042,Z672,Z672⟩,⟨Z1507,Z7302,Z1507,Z1507⟩,(R u118 (R (R Z2802 u102 102) u117 117) 118),(R (R Z4793 u8 8) u72 72)⟩,⟨⟨Z806,(R Z6602 u108 108),Z806,Z806⟩,⟨(R (R Z1786 u33 33) u39 39),Z7460,(R (R Z1786 u33 33) u39 39),(R (R Z1786 u33 33) u39 39)⟩,(R u121 Z3132 121),Z4945⟩⟩,⟨⟨⟨(R u65 Z116 65),Z5345,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1098,Z6906,Z1098,Z1098⟩,⟨(R u109 (R u101 Z2320 101) 109),Z7707,(R u109 (R u101 Z2320 101) 109),(R u109 (R u101 Z2320 101) 109)⟩,Z3378⟩,⟨⟨Z504,Z5750,Z504,Z504⟩,⟨Z1355,(R Z7016 u108 108),Z1355,Z1355⟩,(R Z2483 u108 108),Z3827⟩,⟨⟨Z688,Z6182,Z688,Z688⟩,⟨Z1538,Z7337,Z1538,Z1538⟩,(R u52 Z2878 52),(R (R Z4831 u8 8) u72 72)⟩,⟨⟨(R u65 Z859 65),Z6730,(R u65 Z859 65),(R u65 Z859 65)⟩,⟨(R u52 Z1835 52),Z7503,(R u52 Z1835 52),(R u52 Z1835 52)⟩,(R u118 Z3199 118),Z5039⟩⟩,⟨⟨⟨Z187,Z5376,Z187,Z187⟩,⟨Z1135,Z6931,Z1135,Z1135⟩,⟨Z2368,(R Z7802 u108 108),Z2368,Z2368⟩,Z3488⟩,⟨⟨Z560,Z5820,Z560,Z560⟩,⟨Z1394,Z7203,Z1394,Z1394⟩,(R u118 Z2585 118),(R (R Z4742 u8 8) u72 72)⟩,⟨⟨Z712,Z6318,Z712,Z712⟩,⟨(R u91 Z1586 91),Z7376,(R u91 Z1586 91),(R u91 Z1586 91)⟩,(R u121 Z2934 121),(R (R Z4860 u8 8) u72 72)⟩,⟨⟨Z921,Z6779,Z921,Z921⟩,⟨(R (R (R Z2059 u72 72) u102 102) u103 103),(R Z7546 u108 108),(R (R (R Z2059 u72 72) u102 102) u103 103),(R (R (R Z2059 u72 72) u102 102) u103 103)⟩,Z3269,Z5085⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z5153,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1001,Z6818,Z1001,Z1001⟩,⟨Z2214,Z7607,Z2214,Z2214⟩,Z3300⟩,⟨⟨Z406,Z5409,Z406,Z406⟩,⟨(R u119 (R u71 Z1194 71) 119),Z6959,(R u119 (R u71 Z1194 71) 119),(R u119 (R u71 Z1194 71) 119)⟩,Z2436,Z3619⟩,⟨⟨Z621,Z5970,Z621,Z621⟩,⟨Z1494,Z7267,Z1494,Z1494⟩,(R u52 Z2661 52),(R (R Z4777 u8 8) u72 72)⟩,⟨⟨(R u71 Z761 71),Z6470,(R u71 Z761 71),(R u71 Z761 71)⟩,⟨Z1654,Z7429,Z1654,Z1654⟩,(R u121 Z2982 121),(R (R Z4901 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u98 (R u65 Z65 65) 98),Z5308,(R u98 (R u65 Z65 65) 98),(R u98 (R u65 Z65 65) 98)⟩,⟨(R (R Z1065 u5 5) u53 53),Z6857,(R (R Z1065 u5 5) u53 53),(R (R Z1065 u5 5) u53 53)⟩,⟨Z2242,Z7666,Z2242,Z2242⟩,Z3326⟩,⟨⟨Z481,Z5587,Z481,Z481⟩,⟨(R u121 (R u91 Z1293 91) 121),Z6986,(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,Z2452,Z3729⟩,⟨⟨Z676,Z6058,Z676,Z676⟩,⟨Z1512,Z7311,Z1512,Z1512⟩,(R u119 Z2837 119),(R (R Z4797 u8 8) u72 72)⟩,⟨⟨Z813,Z6714,Z813,Z813⟩,⟨Z1800,Z7467,Z1800,Z1800⟩,(R u121 Z3144 121),Z4963⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z5356,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1106,Z6911,Z1106,Z1106⟩,⟨Z2341,(R Z7717 u108 108),Z2341,Z2341⟩,Z3417⟩,⟨⟨Z509,Z5763,Z509,Z509⟩,⟨(R u27 Z1377 27),Z7026,(R u27 Z1377 27),(R u27 Z1377 27)⟩,(R Z2487 u108 108),Z3866⟩,⟨⟨Z698,(R Z6206 u108 108),Z698,Z698⟩,⟨Z1542,Z7345,Z1542,Z1542⟩,(R u119 (R u118 Z2888 118) 119),(R (R Z4842 u8 8) u72 72)⟩,⟨⟨(R u65 Z875 65),Z6753,(R u65 Z875 65),(R u65 Z875 65)⟩,⟨(R u98 Z1845 98),Z7507,(R u98 Z1845 98),(R u98 Z1845 98)⟩,(R u118 Z3204 118),Z5065⟩⟩,⟨⟨⟨Z191,Z5380,Z191,Z191⟩,⟨(R u118 Z1139 118),Z6935,(R u118 Z1139 118),(R u118 Z1139 118)⟩,⟨Z2388,(R Z7818 u108 108),Z2388,Z2388⟩,Z3517⟩,⟨⟨Z580,Z5844,Z580,Z580⟩,⟨(R u91 Z1422 91),(R Z7220 u108 108),(R u91 Z1422 91),(R u91 Z1422 91)⟩,(R u119 Z2632 119),(R (R Z4747 u8 8) u72 72)⟩,⟨⟨Z716,Z6346,Z716,Z716⟩,⟨(R u91 Z1596 91),Z7398,(R u91 Z1596 91),(R u91 Z1596 91)⟩,(R u121 Z2942 121),(R (R Z4874 u8 8) u72 72)⟩,⟨⟨Z926,Z6785,Z926,Z926⟩,⟨(R u121 Z2093 121),Z7569,(R u121 Z2093 121),(R u121 Z2093 121)⟩,Z3273,Z5098⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z5172,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1018,Z6823,Z1018,Z1018⟩,⟨(R (R Z2221 u108 108) u123 123),Z7634,(R (R Z2221 u108 108) u123 123),(R (R Z2221 u108 108) u123 123)⟩,Z3309⟩,⟨⟨(R u65 Z434 65),Z5431,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1219,(R Z6964 u108 108),Z1219,Z1219⟩,Z2440,Z3645⟩,⟨⟨Z645,Z5986,Z645,Z645⟩,⟨Z1499,Z7293,Z1499,Z1499⟩,(R u52 Z2665 52),(R (R Z4785 u8 8) u72 72)⟩,⟨⟨(R u71 Z770 71),Z6502,(R u71 Z770 71),(R u71 Z770 71)⟩,⟨(R u98 Z1752 98),(R Z7437 u108 108),(R u98 Z1752 98),(R u98 Z1752 98)⟩,(R u52 Z3069 52),Z4910⟩⟩,⟨⟨⟨(R u65 Z69 65),Z5317,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R Z1089 u69 69),Z6869,(R Z1089 u69 69),(R Z1089 u69 69)⟩,⟨Z2249,Z7677,Z2249,Z2249⟩,Z3353⟩,⟨⟨Z488,Z5725,Z488,Z488⟩,⟨Z1321,(R Z7002 u108 108),Z1321,Z1321⟩,Z2463,Z3750⟩,⟨⟨Z680,Z6071,Z680,Z680⟩,⟨Z1516,Z7321,Z1516,Z1516⟩,(R u119 (R (R Z2853 u103 103) u117 117) 119),(R (R Z4803 u8 8) u72 72)⟩,⟨⟨Z822,Z6718,Z822,Z822⟩,⟨(R (R Z1817 u97 97) u103 103),Z7474,(R (R Z1817 u97 97) u103 103),(R (R Z1817 u97 97) u103 103)⟩,Z3174,Z5005⟩⟩,⟨⟨⟨Z141,Z5367,Z141,Z141⟩,⟨(R u118 Z1125 118),Z6919,(R u118 Z1125 118),(R u118 Z1125 118)⟩,⟨(R Z2352 u45 45),(R Z7769 u108 108),(R Z2352 u45 45),(R Z2352 u45 45)⟩,Z3446⟩,⟨⟨(R u91 Z544 91),Z5775,(R u91 Z544 91),(R u91 Z544 91)⟩,⟨(R u91 Z1381 91),Z7180,(R u91 Z1381 91),(R u91 Z1381 91)⟩,(R (R Z2537 u97 97) u117 117),Z3879⟩,⟨⟨Z702,Z6246,Z702,Z702⟩,⟨Z1547,Z7352,Z1547,Z1547⟩,(R u119 Z2895 119),(R (R Z4850 u8 8) u72 72)⟩,⟨⟨Z904,Z6765,Z904,Z904⟩,⟨(R (R Z1869 u108 108) u116 116),Z7516,(R (R Z1869 u108 108) u116 116),(R (R Z1869 u108 108) u116 116)⟩,(R u119 Z3245 119),Z5073⟩⟩,⟨⟨⟨(R (R Z268 u5 5) u8 8),Z5390,(R (R Z268 u5 5) u8 8),(R (R Z268 u5 5) u8 8)⟩,⟨Z1148,Z6940,Z1148,Z1148⟩,(R (R Z2403 u39 39) u45 45),Z3524⟩,⟨⟨Z596,Z5852,Z596,Z596⟩,⟨(R u91 Z1426 91),(R Z7231 u108 108),(R u91 Z1426 91),(R u91 Z1426 91)⟩,(R u52 Z2648 52),(R (R Z4755 u8 8) u72 72)⟩,⟨⟨Z720,Z6370,Z720,Z720⟩,⟨Z1620,Z7403,Z1620,Z1620⟩,(R u57 Z2947 57),(R (R Z4882 u8 8) u72 72)⟩,⟨⟨Z932,Z6793,Z932,Z932⟩,⟨(R u121 Z2106 121),Z7573,(R u121 Z2106 121),(R u121 Z2106 121)⟩,Z3277,Z5123⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z5179,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1036,(R Z6832 u108 108),Z1036,Z1036⟩,⟨Z2227,Z7638,Z2227,Z2227⟩,Z3315⟩,⟨⟨Z459,Z5460,Z459,Z459⟩,⟨(R Z1227 u8 8),Z6974,(R Z1227 u8 8),(R Z1227 u8 8)⟩,Z2444,Z3689⟩,⟨⟨(R u109 Z657 109),Z6006,(R u109 Z657 109),(R u109 Z657 109)⟩,⟨Z1503,Z7298,Z1503,Z1503⟩,(R u118 Z2792 118),(R (R Z4789 u8 8) u72 72)⟩,⟨⟨(R Z799 u8 8),Z6530,(R Z799 u8 8),(R Z799 u8 8)⟩,⟨(R (R u98 (R Z1760 u97 97) 98) u102 102),Z7453,(R (R u98 (R Z1760 u97 97) 98) u102 102),(R (R u98 (R Z1760 u97 97) 98) u102 102)⟩,(R (R Z3101 u108 108) u123 123),Z4937⟩⟩,⟨⟨⟨(R u1 Z90 1),Z5324,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R (R Z1094 u69 69) u117 117),Z6902,(R (R Z1094 u69 69) u117 117),(R (R Z1094 u69 69) u117 117)⟩,⟨(R u109 (R u101 Z2311 101) 109),Z7700,(R u109 (R u101 Z2311 101) 109),(R u109 (R u101 Z2311 101) 109)⟩,Z3372⟩,⟨⟨Z496,Z5737,Z496,Z496⟩,⟨Z1347,(R Z7009 u108 108),Z1347,Z1347⟩,Z2476,Z3756⟩,⟨⟨Z684,Z6098,Z684,Z684⟩,⟨Z1531,Z7332,Z1531,Z1531⟩,(R u119 (R (R Z2858 u103 103) u117 117) 119),(R (R Z4810 u8 8) u72 72)⟩,⟨⟨(R Z828 u72 72),Z6723,(R Z828 u72 72),(R Z828 u72 72)⟩,⟨Z1825,Z7492,Z1825,Z1825⟩,(R u118 Z3193 118),Z5026⟩⟩,⟨⟨⟨Z165,Z5371,Z165,Z165⟩,⟨(R u118 Z1130 118),Z6924,(R u118 Z1130 118),(R u118 Z1130 118)⟩,⟨(R u109 Z2361 109),(R Z7776 u108 108),(R u109 Z2361 109),(R u109 Z2361 109)⟩,Z3470⟩,⟨⟨(R u91 Z554 91),Z5783,(R u91 Z554 91),(R u91 Z554 91)⟩,⟨(R u91 Z1387 91),Z7190,(R u91 Z1387 91),(R u91 Z1387 91)⟩,(R u118 (R u98 Z2573 98) 118),(R (R Z4733 u8 8) u72 72)⟩,⟨⟨Z707,Z6294,Z707,Z707⟩,⟨(R u27 Z1554 27),Z7369,(R u27 Z1554 27),(R u27 Z1554 27)⟩,(R u57 Z2929 57),(R (R Z4855 u8 8) u72 72)⟩,⟨⟨Z913,Z6771,Z913,Z913⟩,⟨Z2011,Z7533,Z2011,Z2011⟩,Z3264,Z5081⟩⟩,⟨⟨⟨(R (R (R Z297 u69 69) u72 72) u102 102),Z5399,(R (R (R Z297 u69 69) u72 72) u102 102),(R (R (R Z297 u69 69) u72 72) u102 102)⟩,⟨(R u119 Z1178 119),Z6947,(R u119 Z1178 119),(R u119 Z1178 119)⟩,(R u109 Z2412 109),Z3548⟩,⟨⟨Z608,Z5863,Z608,Z608⟩,⟨(R u91 Z1430 91),Z7240,(R u91 Z1430 91),(R u91 Z1430 91)⟩,(R u52 Z2653 52),(R (R Z4761 u8 8) u72 72)⟩,⟨⟨Z724,Z6406,Z724,Z724⟩,⟨Z1629,Z7410,Z1629,Z1629⟩,(R u121 Z2974 121),(R (R Z4888 u8 8) u72 72)⟩,⟨⟨(R u91 Z967 91),(R Z6799 u108 108),(R u91 Z967 91),(R u91 Z967 91)⟩,⟨(R u98 Z2148 98),(R Z7581 u108 108),(R u98 Z2148 98),(R u98 Z2148 98)⟩,Z3282,Z5136⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z5145,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u91 Z980 91),Z6810,(R u91 Z980 91),(R u91 Z980 91)⟩,⟨(R Z2166 u108 108),(R Z7598 u108 108),(R Z2166 u108 108),(R Z2166 u108 108)⟩,Z3293⟩,⟨⟨(R (R (R u71 (R Z349 u69 69) 71) u72 72) u103 103),Z5404,(R (R (R u71 (R Z349 u69 69) 71) u72 72) u103 103),(R (R (R u71 (R Z349 u69 69) 71) u72 72) u103 103)⟩,⟨(R u71 Z1188 71),Z6953,(R u71 Z1188 71),(R u71 Z1188 71)⟩,(R u109 Z2424 109),Z3574⟩,⟨⟨(R Z616 u108 108),Z5954,(R Z616 u108 108),(R Z616 u108 108)⟩,⟨Z1475,Z7259,Z1475,Z1475⟩,(R u52 Z2658 52),(R (R Z4768 u8 8) u72 72)⟩,⟨⟨(R u71 Z755 71),Z6458,(R u71 Z755 71),(R u71 Z755 71)⟩,⟨Z1648,Z7426,Z1648,Z1648⟩,(R u121 Z2979 121),(R (R Z4898 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u65 Z62 65),Z5243,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R Z1041 u116 116),(R Z6849 u108 108),(R Z1041 u116 116),(R Z1041 u116 116)⟩,⟨Z2235,(R Z7660 u108 108),Z2235,Z2235⟩,Z3321⟩,⟨⟨Z475,Z5481,Z475,Z475⟩,⟨(R Z1252 u72 72),Z6983,(R Z1252 u72 72),(R Z1252 u72 72)⟩,Z2449,Z3696⟩,⟨⟨Z673,Z6046,Z673,Z673⟩,⟨Z1508,Z7306,Z1508,Z1508⟩,(R u118 (R (R Z2803 u102 102) u117 117) 118),(R (R Z4794 u8 8) u72 72)⟩,⟨⟨Z807,Z6606,Z807,Z807⟩,⟨(R (R Z1787 u33 33) u39 39),(R Z7461 u108 108),(R (R Z1787 u33 33) u39 39),(R (R Z1787 u33 33) u39 39)⟩,(R u121 (R u109 Z3137 109) 121),Z4949⟩⟩,⟨⟨⟨(R u65 Z117 65),Z5350,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1100,Z6908,Z1100,Z1100⟩,⟨(R u109 (R u101 Z2322 101) 109),Z7711,(R u109 (R u101 Z2322 101) 109),(R u109 (R u101 Z2322 101) 109)⟩,Z3412⟩,⟨⟨Z506,Z5751,Z506,Z506⟩,⟨Z1356,(R Z7017 u108 108),Z1356,Z1356⟩,(R Z2484 u108 108),Z3835⟩,⟨⟨Z689,Z6186,Z689,Z689⟩,⟨Z1539,Z7338,Z1539,Z1539⟩,Z2879,(R (R Z4836 u8 8) u72 72)⟩,⟨⟨(R u65 Z862 65),Z6748,(R u65 Z862 65),(R u65 Z862 65)⟩,⟨Z1836,Z7504,Z1836,Z1836⟩,Z3200,Z5048⟩⟩,⟨⟨⟨(R Z188 u72 72),Z5377,(R Z188 u72 72),(R Z188 u72 72)⟩,⟨(R u118 Z1136 118),Z6932,(R u118 Z1136 118),(R u118 Z1136 118)⟩,⟨Z2374,Z7803,Z2374,Z2374⟩,Z3489⟩,⟨⟨Z565,Z5828,Z565,Z565⟩,⟨(R u27 Z1398 27),Z7207,(R u27 Z1398 27),(R u27 Z1398 27)⟩,(R u118 (R u98 Z2586 98) 118),(R (R Z4743 u8 8) u72 72)⟩,⟨⟨Z713,(R Z6322 u108 108),Z713,Z713⟩,⟨(R u91 Z1590 91),(R Z7377 u108 108),(R u91 Z1590 91),(R u91 Z1590 91)⟩,(R u121 Z2939 121),(R (R Z4865 u8 8) u72 72)⟩,⟨⟨Z922,Z6780,Z922,Z922⟩,⟨(R (R (R Z2060 u72 72) u102 102) u103 103),(R Z7551 u108 108),(R (R (R Z2060 u72 72) u102 102) u103 103),(R (R (R Z2060 u72 72) u102 102) u103 103)⟩,Z3270,Z5089⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z5154,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u52 Z1002 52),Z6820,(R u52 Z1002 52),(R u52 Z1002 52)⟩,⟨(R (R Z2217 u108 108) u123 123),Z7611,(R (R Z2217 u108 108) u123 123),(R (R Z2217 u108 108) u123 123)⟩,Z3302⟩,⟨⟨(R u1 Z408 1),Z5412,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1201,Z6960,Z1201,Z1201⟩,Z2437,Z3620⟩,⟨⟨(R (R Z640 u5 5) u45 45),Z5974,(R (R Z640 u5 5) u45 45),(R (R Z640 u5 5) u45 45)⟩,⟨Z1495,(R Z7272 u108 108),Z1495,Z1495⟩,(R u52 Z2662 52),(R (R Z4780 u8 8) u72 72)⟩,⟨⟨(R u71 Z764 71),Z6474,(R u71 Z764 71),(R u71 Z764 71)⟩,⟨Z1656,Z7433,Z1656,Z1656⟩,Z2998,(R (R Z4902 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u65 Z66 65),Z5314,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R (R Z1066 u5 5) u53 53),Z6858,(R (R Z1066 u5 5) u53 53),(R (R Z1066 u5 5) u53 53)⟩,⟨Z2243,(R Z7667 u108 108),Z2243,Z2243⟩,Z3339⟩,⟨⟨Z484,Z5599,Z484,Z484⟩,⟨(R u121 (R u91 Z1295 91) 121),Z6987,(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,Z2453,Z3742⟩,⟨⟨Z677,Z6066,Z677,Z677⟩,⟨Z1513,Z7312,Z1513,Z1513⟩,(R u119 Z2839 119),(R (R Z4800 u8 8) u72 72)⟩,⟨⟨Z815,Z6715,Z815,Z815⟩,⟨Z1811,(R Z7468 u108 108),Z1811,Z1811⟩,(R u121 (R u109 Z3150 109) 121),Z4980⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z5359,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z1107,Z6912,Z1107,Z1107⟩,⟨Z2342,Z7718,Z2342,Z2342⟩,Z3441⟩,⟨⟨Z510,Z5764,Z510,Z510⟩,⟨(R u91 Z1378 91),Z7030,(R u91 Z1378 91),(R u91 Z1378 91)⟩,(R u121 Z2516 121),Z3868⟩,⟨⟨Z699,Z6210,Z699,Z699⟩,⟨Z1543,(R Z7346 u108 108),Z1543,Z1543⟩,(R u119 (R u118 Z2889 118) 119),(R (R Z4845 u8 8) u72 72)⟩,⟨⟨Z878,Z6756,Z878,Z878⟩,⟨(R u98 Z1848 98),Z7511,(R u98 Z1848 98),(R u98 Z1848 98)⟩,Z3207,Z5066⟩⟩,⟨⟨⟨(R Z192 u72 72),Z5382,(R Z192 u72 72),(R Z192 u72 72)⟩,⟨(R u118 Z1140 118),Z6937,(R u118 Z1140 118),(R u118 Z1140 118)⟩,⟨Z2389,(R Z7822 u108 108),Z2389,Z2389⟩,Z3519⟩,⟨⟨Z583,Z5847,Z583,Z583⟩,⟨(R u91 Z1423 91),Z7221,(R u91 Z1423 91),(R u91 Z1423 91)⟩,(R u119 Z2633 119),(R (R Z4748 u8 8) u72 72)⟩,⟨⟨Z717,Z6350,Z717,Z717⟩,⟨(R u91 Z1597 91),Z7399,(R u91 Z1597 91),(R u91 Z1597 91)⟩,(R u121 Z2943 121),(R (R Z4876 u8 8) u72 72)⟩,⟨⟨Z929,Z6787,Z929,Z929⟩,⟨(R u121 (R u109 Z2096 109) 121),Z7570,(R u121 (R u109 Z2096 109) 121),(R u121 (R u109 Z2096 109) 121)⟩,Z3274,Z5099⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u69 69) u97 97),Z5175,(R (R (R u65 Z34 65) u69 69) u97 97),(R (R (R u65 Z34 65) u69 69) u97 97)⟩,⟨Z1021,Z6824,Z1021,Z1021⟩,⟨(R Z2222 u123 123),Z7635,(R Z2222 u123 123),(R Z2222 u123 123)⟩,Z3310⟩,⟨⟨(R u65 Z437 65),Z5432,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R Z1222 u8 8),Z6965,(R Z1222 u8 8),(R Z1222 u8 8)⟩,Z2441,Z3647⟩,⟨⟨(R u109 Z648 109),Z5994,(R u109 Z648 109),(R u109 Z648 109)⟩,⟨Z1500,Z7294,Z1500,Z1500⟩,(R u52 Z2666 52),(R (R Z4786 u8 8) u72 72)⟩,⟨⟨Z773,(R Z6506 u108 108),Z773,Z773⟩,⟨(R u98 Z1753 98),Z7438,(R u98 Z1753 98),(R u98 Z1753 98)⟩,Z3075,Z4911⟩⟩,⟨⟨⟨(R u98 (R u65 Z70 65) 98),Z5319,(R u98 (R u65 Z70 65) 98),(R u98 (R u65 Z70 65) 98)⟩,⟨(R (R Z1091 u69 69) u117 117),Z6873,(R (R Z1091 u69 69) u117 117),(R (R Z1091 u69 69) u117 117)⟩,⟨(R u109 (R u101 Z2304 101) 109),Z7681,(R u109 (R u101 Z2304 101) 109),(R u109 (R u101 Z2304 101) 109)⟩,Z3355⟩,⟨⟨Z491,Z5734,Z491,Z491⟩,⟨Z1324,Z7003,Z1324,Z1324⟩,Z2469,Z3752⟩,⟨⟨Z681,(R Z6074 u108 108),Z681,Z681⟩,⟨Z1517,Z7324,Z1517,Z1517⟩,(R u119 (R (R Z2855 u103 103) u117 117) 119),(R (R Z4804 u8 8) u72 72)⟩,⟨⟨(R Z824 u72 72),Z6719,(R Z824 u72 72),(R Z824 u72 72)⟩,⟨Z1818,Z7478,Z1818,Z1818⟩,(R Z3180 u54 54),Z5018⟩⟩,⟨⟨⟨(R Z162 u8 8),Z5368,(R Z162 u8 8),(R Z162 u8 8)⟩,⟨Z1127,Z6920,Z1127,Z1127⟩,⟨(R u109 Z2356 109),Z7770,(R u109 Z2356 109),(R u109 Z2356 109)⟩,Z3447⟩,⟨⟨(R u91 Z546 91),Z5776,(R u91 Z546 91),(R u91 Z546 91)⟩,⟨(R u91 Z1383 91),(R Z7181 u108 108),(R u91 Z1383 91),(R u91 Z1383 91)⟩,Z2541,Z3881⟩,⟨⟨Z703,Z6250,Z703,Z703⟩,⟨Z1548,Z7362,Z1548,Z1548⟩,(R u118 Z2899 118),(R (R Z4851 u8 8) u72 72)⟩,⟨⟨Z906,Z6767,Z906,Z906⟩,⟨(R u38 (R u37 Z1907 37) 38),Z7517,(R u38 (R u37 Z1907 37) 38),(R u38 (R u37 Z1907 37) 38)⟩,(R u119 Z3246 119),Z5077⟩⟩,⟨⟨⟨(R (R Z294 u69 69) u72 72),Z5392,(R (R Z294 u69 69) u72 72),(R (R Z294 u69 69) u72 72)⟩,⟨Z1149,Z6941,Z1149,Z1149⟩,(R (R Z2404 u39 39) u45 45),Z3545⟩,⟨⟨Z602,Z5853,Z602,Z602⟩,⟨(R u91 Z1427 91),Z7232,(R u91 Z1427 91),(R u91 Z1427 91)⟩,(R u52 Z2649 52),(R (R Z4756 u8 8) u72 72)⟩,⟨⟨Z721,(R Z6374 u108 108),Z721,Z721⟩,⟨Z1621,(R Z7404 u108 108),Z1621,Z1621⟩,(R u57 Z2950 57),(R (R Z4883 u8 8) u72 72)⟩,⟨⟨Z933,Z6794,Z933,Z933⟩,⟨(R u121 (R u109 Z2109 109) 121),Z7577,(R u121 (R u109 Z2109 109) 121),(R u121 (R u109 Z2109 109) 121)⟩,Z3279,Z5125⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z5180,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R Z1037 u116 116),Z6833,(R Z1037 u116 116),(R Z1037 u116 116)⟩,⟨Z2229,Z7642,Z2229,Z2229⟩,Z3316⟩,⟨⟨Z465,Z5465,Z465,Z465⟩,⟨Z1234,(R Z6975 u108 108),Z1234,Z1234⟩,Z2445,Z3690⟩,⟨⟨(R u109 Z660 109),Z6010,(R u109 Z660 109),(R u109 Z660 109)⟩,⟨Z1504,Z7299,Z1504,Z1504⟩,(R u118 Z2794 118),(R (R Z4790 u8 8) u72 72)⟩,⟨⟨(R Z801 u8 8),Z6570,(R Z801 u8 8),(R Z801 u8 8)⟩,⟨(R (R u98 (R Z1761 u97 97) 98) u102 102),(R Z7454 u108 108),(R (R u98 (R Z1761 u97 97) 98) u102 102),(R (R u98 (R Z1761 u97 97) 98) u102 102)⟩,(R (R (R Z3102 u108 108) u116 116) u123 123),Z4940⟩⟩,⟨⟨⟨(R u1 Z91 1),Z5340,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1095,Z6903,Z1095,Z1095⟩,⟨(R u109 (R u101 Z2313 101) 109),Z7704,(R u109 (R u101 Z2313 101) 109),(R u109 (R u101 Z2313 101) 109)⟩,Z3373⟩,⟨⟨Z498,Z5747,Z498,Z498⟩,⟨Z1350,Z7010,Z1350,Z1350⟩,Z2477,Z3757⟩,⟨⟨Z685,Z6170,Z685,Z685⟩,⟨Z1533,Z7334,Z1533,Z1533⟩,Z2859,(R (R Z4811 u8 8) u72 72)⟩,⟨⟨(R Z829 u72 72),(R Z6724 u108 108),(R Z829 u72 72),(R Z829 u72 72)⟩,⟨(R u52 Z1826 52),Z7493,(R u52 Z1826 52),(R u52 Z1826 52)⟩,Z3194,Z5029⟩⟩,⟨⟨⟨(R Z166 u8 8),Z5372,(R Z166 u8 8),(R Z166 u8 8)⟩,⟨(R u118 Z1131 118),(R Z6925 u108 108),(R u118 Z1131 118),(R u118 Z1131 118)⟩,⟨(R u109 Z2362 109),Z7782,(R u109 Z2362 109),(R u109 Z2362 109)⟩,Z3471⟩,⟨⟨(R u91 Z555 91),Z5789,(R u91 Z555 91),(R u91 Z555 91)⟩,⟨(R u91 Z1388 91),Z7191,(R u91 Z1388 91),(R u91 Z1388 91)⟩,(R u118 Z2574 118),(R (R Z4735 u8 8) u72 72)⟩,⟨⟨Z708,Z6302,Z708,Z708⟩,⟨(R u91 Z1580 91),(R Z7370 u108 108),(R u91 Z1580 91),(R u91 Z1580 91)⟩,(R u121 Z2931 121),(R (R Z4856 u8 8) u72 72)⟩,⟨⟨Z914,(R Z6772 u108 108),Z914,Z914⟩,⟨(R (R Z2036 u8 8) u39 39),(R Z7539 u108 108),(R (R Z2036 u8 8) u39 39),(R (R Z2036 u8 8) u39 39)⟩,Z3265,Z5082⟩⟩,⟨⟨⟨(R (R Z298 u69 69) u102 102),Z5400,(R (R Z298 u69 69) u102 102),(R (R Z298 u69 69) u102 102)⟩,⟨(R u71 Z1180 71),Z6948,(R u71 Z1180 71),(R u71 Z1180 71)⟩,Z2415,Z3550⟩,⟨⟨Z612,Z5869,Z612,Z612⟩,⟨Z1446,Z7242,Z1446,Z1446⟩,(R u52 Z2654 52),(R (R Z4762 u8 8) u72 72)⟩,⟨⟨Z728,Z6418,Z728,Z728⟩,⟨Z1635,Z7412,Z1635,Z1635⟩,(R u121 Z2975 121),(R (R Z4890 u8 8) u72 72)⟩,⟨⟨(R u91 Z971 91),Z6800,(R u91 Z971 91),(R u91 Z971 91)⟩,⟨(R u98 Z2152 98),Z7582,(R u98 Z2152 98),(R u98 Z2152 98)⟩,Z3284,Z5139⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p22259 ok22259)
