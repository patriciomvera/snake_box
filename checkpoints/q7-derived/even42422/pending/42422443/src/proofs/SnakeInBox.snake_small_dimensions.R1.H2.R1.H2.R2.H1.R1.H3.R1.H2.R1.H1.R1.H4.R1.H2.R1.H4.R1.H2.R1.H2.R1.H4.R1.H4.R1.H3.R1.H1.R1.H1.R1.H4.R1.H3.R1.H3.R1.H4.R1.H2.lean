import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H4_R1_H3_R1_H3_R1_H4_R1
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
private def s33578 : Store4 := (node (node (node (node (node (node (lf 90119) (lf 3309861) (lf 90119) (lf 90119)) (node (lf 8265006124671624773784) (lf 900812294115098664) (lf 8265006124671624773784) (lf 8265006124671624773784)) (node (lf 9298023808194401632412) (lf 846773490995847216) (lf 9298023808194401632412) (lf 9298023808194401632412)) (node (lf 70925010313297) (lf 738678308409212960) (lf 70925010313297) (lf 70925010313297))) (node (node (lf 1206988891270258698) (lf 3539285) (lf 1206988891270258698) (lf 1206988891270258698)) (node (lf 12416524453) (lf 9150422815860589019164) (lf 12416524453) (lf 12416524453)) (node (lf 98530627489893313900199942) (lf 130853897093200) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 1630370142700265570) (lf 990882086565675044) (lf 1630370142700265570) (lf 1630370142700265570))) (node (node (lf 7895918115861830975622) (lf 107213659177000) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 106114751783081) (lf 9371900862525073948744) (lf 106114751783081) (lf 106114751783081)) (node (lf 14430134419) (lf 8781496930589865377800) (lf 14430134419) (lf 14430134419)) (node (lf 16980582645) (lf 999906878006476868) (lf 16980582645) (lf 16980582645))) (node (node (lf 10805813389) (lf 1026927929504596020) (lf 10805813389) (lf 10805813389)) (node (lf 8120639513) (lf 1112511163147206668) (lf 8120639513) (lf 8120639513)) (node (lf 14832853203) (lf 8117450174931155845132) (lf 14832853203) (lf 14832853203)) (lf 9408965512754617893054))) (node (node (node (lf 873787397950718084) (lf 3522869) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 55528894341157) (lf 1008908580776837178) (lf 55528894341157) (lf 55528894341157)) (node (lf 12819226783) (lf 1071955129416925232) (lf 12819226783) (lf 12819226783)) (node (lf 15504007331) (lf 7305793446681575456800) (lf 15504007331) (lf 15504007331))) (node (node (lf 113261375783046) (lf 3342687) (lf 113261375783046) (lf 113261375783046)) (node (lf 1417261) (lf 9372062967922403770396) (lf 1417261) (lf 1417261)) (node (lf 110514274869385) (lf 6936606350433440595976) (lf 110514274869385) (lf 110514274869385)) (node (lf 7449731119) (lf 882802292578353200) (lf 7449731119) (lf 7449731119))) (node (node (lf 12416458905) (lf 900827138058944536) (lf 12416458905) (lf 12416458905)) (node (lf 417811) (lf 108863664611398) (lf 417811) (lf 417811)) (node (lf 2007253) (lf 74775381278728) (lf 2007253) (lf 2007253)) (node (lf 2023639) (lf 122054381387856) (lf 2023639) (lf 2023639))) (node (node (lf 52231030448159) (lf 1026927930309902400) (lf 52231030448159) (lf 52231030448159)) (node (lf 67624193450011) (lf 990876586591281178) (lf 67624193450011) (lf 67624193450011)) (node (lf 68725718556701) (lf 999876091680899084) (lf 68725718556701) (lf 68725718556701)) (lf 3162371))) (node (node (node (lf 4765048839) (lf 3375425) (lf 4765048839) (lf 4765048839)) (node (lf 8412526040113757855876) (lf 8264843990133075312664) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 106115691421857) (lf 1071960072789655603) (lf 106115691421857) (lf 106115691421857)) (node (lf 16443547845) (lf 990879887542419488) (lf 16443547845) (lf 16443547845))) (node (node (lf 10109185075051814371347) (lf 3285391) (lf 10109185075051814371347) (lf 10109185075051814371347)) (node (lf 12685025453) (lf 9371756731943835041836) (lf 12685025453) (lf 12685025453)) (node (lf 1794255) (lf 8781343808202534502408) (lf 1794255) (lf 1794255)) (node (lf 974965) (lf 7305793462074738245692) (lf 974965) (lf 974965))) (node (node (lf 85232590957988797898440714) (lf 963877533244899358) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (node (lf 16443154597) (lf 1112497968739041288) (lf 16443154597) (lf 16443154597)) (node (lf 16711868629) (lf 6936696424625011425292) (lf 16711868629) (lf 16711868629)) (lf 16980598971)) (node (node (lf 14966841503) (lf 1008923977362178134) (lf 14966841503) (lf 14966841503)) (node (lf 68723570860085) (lf 1112496870838009888) (lf 68723570860085) (lf 68723570860085)) (node (lf 9298167940976811278492) (lf 7305703371390492999706) (lf 9298167940976811278492) (lf 9298167940976811278492)) (lf 3244301))) (node (node (node (lf 92919001325703) (lf 3162443) (lf 92919001325703) (lf 92919001325703)) (node (lf 1384489) (lf 7822194192156302082076) (lf 1384489) (lf 1384489)) (node (lf 1728707) (lf 108859637760070) (lf 1728707) (lf 1728707)) (node (lf 15504023753) (lf 8781496945983028166692) (lf 15504023753) (lf 15504023753))) (node (node (lf 954862087250788484) (lf 3473785) (lf 954862087250788484) (lf 954862087250788484)) (node (lf 1433767) (lf 9298023803242437673012) (lf 1433767) (lf 1433767)) (node (lf 14966972615) (lf 8117306057544056471560) (lf 14966972615) (lf 14966972615)) (node (lf 2056439) (lf 990895280705208380) (lf 2056439) (lf 2056439))) (node (node (lf 51129237069837) (lf 878300894926897196) (lf 51129237069837) (lf 51129237069837)) (node (lf 1466535) (lf 1112479277309526028) (lf 1466535) (lf 1466535)) (node (lf 16711753881) (lf 6936768482219049484300) (lf 16711753881) (lf 16711753881)) (lf 16980353213)) (node (node (lf 88521357631633) (lf 1144050657881211000) (lf 88521357631633) (lf 88521357631633)) (node (lf 139101174472891) (lf 792723702357032996) (lf 139101174472891) (lf 139101174472891)) (node (lf 140202833862815) (lf 8117459189826991996954) (lf 140202833862815) (lf 140202833862815)) (lf 3244315)))) (node (node (node (node (lf 548883) (lf 3506473) (lf 548883) (lf 548883)) (node (lf 10699552943005363372067) (lf 864785696119324716) (lf 10699552943005363372067) (lf 10699552943005363372067)) (node (lf 4362592287) (lf 882803945067020336) (lf 4362592287) (lf 4362592287)) (node (lf 12987084341976450596896) (lf 792721500716531744) (lf 12987084341976450596896) (lf 12987084341976450596896))) (node (node (lf 918820095555379332) (lf 3473751) (lf 918820095555379332) (lf 918820095555379332)) (node (lf 11879653513) (lf 9150449837458353291292) (lf 11879653513) (lf 11879653513)) (node (lf 8486466157489772093634) (lf 8590909520) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 16913301676) (lf 7231970450385677025328) (lf 16913301676) (lf 16913301676))) (node (node (lf 1261025489527685128) (lf 107215269789760) (lf 1261025489527685128) (lf 1261025489527685128)) (node (lf 97318390276241) (lf 9371972920119112007752) (lf 97318390276241) (lf 97318390276241)) (node (lf 51132995625029) (lf 8117450172732132589576) (lf 51132995625029) (lf 51132995625029)) (node (lf 16980549845) (lf 1071965570347958342) (lf 16980549845) (lf 16980549845))) (node (node (lf 121506840682637) (lf 878307492936286266) (lf 121506840682637) (lf 121506840682637)) (node (lf 16711622837) (lf 135799082319884) (lf 16711622837) (lf 16711622837)) (node (lf 16846151899) (lf 8117459182130410602508) (lf 16846151899) (lf 16846151899)) (lf 70927023808577))) (node (node (node (lf 13221568645) (lf 3473719) (lf 13221568645) (lf 13221568645)) (node (lf 10773348927599370608674) (lf 1008916277358231624) (lf 10773348927599370608674) (lf 10773348927599370608674)) (node (lf 35738356260913) (lf 882808893070671932) (lf 35738356260913) (lf 35738356260913)) (node (lf 64328208785445) (lf 882793496485330976) (lf 64328208785445) (lf 64328208785445))) (node (node (lf 10805715085) (lf 3391845) (lf 10805715085) (lf 10805715085)) (node (lf 33538124849165) (lf 8264916051025648255006) (lf 33538124849165) (lf 33538124849165)) (node (lf 1646789) (lf 8117197971152999383048) (lf 1646789) (lf 1646789)) (node (lf 69826438291503) (lf 8781541988576371720240) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 1515673) (lf 878294296783290396) (lf 1515673) (lf 1515673)) (node (lf 1466515) (lf 693629112828510216) (lf 1466515) (lf 1466515)) (node (lf 52232641372183) (lf 8781650052977196253192) (lf 52232641372183) (lf 52232641372183)) (node (lf 1693419988264583224) (lf 1071977666184069212) (lf 1693419988264583224) (lf 1693419988264583224))) (node (node (lf 10551960982613777399830) (lf 1144021520621748288) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 12819341499) (lf 738678303241830432) (lf 12819341499) (lf 12819341499)) (node (lf 12839492372788973043740) (lf 6936696432321592819738) (lf 12839492372788973043740) (lf 12839492372788973043740)) (lf 3358983))) (node (node (node (lf 11208302727) (lf 3178821) (lf 11208302727) (lf 11208302727)) (node (lf 3154436131) (lf 8265006119719660945432) (lf 3154436131) (lf 3154436131)) (node (lf 106115557105825) (lf 103362683920444) (lf 106115557105825) (lf 106115557105825)) (node (lf 1892455) (lf 6936768495413189017636) (lf 1892455) (lf 1892455))) (node (node (lf 10403111059) (lf 3482023) (lf 10403111059) (lf 10403111059)) (node (lf 12684992653) (lf 8265006130714777223212) (lf 12684992653) (lf 12684992653)) (node (lf 1679557) (lf 6936696422425988169736) (lf 1679557) (lf 1679557)) (node (lf 958515) (lf 8781532987974186729532) (lf 958515) (lf 958515))) (node (node (lf 102815008776339) (lf 1144021518340046878) (lf 102815008776339) (lf 102815008776339)) (node (lf 516147) (lf 135798813491208) (lf 516147) (lf 516147)) (node (lf 16711868617) (lf 8117288045344570212364) (lf 16711868617) (lf 16711868617)) (lf 1144052860663316666)) (node (node (lf 35736342749213) (lf 1026943873429831776) (lf 35736342749213) (lf 35736342749213)) (node (lf 68723839311925) (lf 135800424103968) (lf 68723839311925) (lf 68723839311925)) (node (lf 53332690034775) (lf 792718205402873882) (lf 53332690034775) (lf 53332690034775)) (lf 3358995))) (node (node (node (lf 110512261243017) (lf 3178833) (lf 110512261243017) (lf 110512261243017)) (node (lf 31338833158153) (lf 9150359765465805717532) (lf 31338833158153) (lf 31338833158153)) (node (lf 1459212463588810818) (lf 1071965570347876403) (lf 1459212463588810818) (lf 1459212463588810818)) (node (lf 15503794345) (lf 8191237164420267802660) (lf 15503794345) (lf 15503794345))) (node (node (lf 1677910035) (lf 3219847) (lf 1677910035) (lf 1677910035)) (node (lf 16040452263) (lf 9371846811632964010042) (lf 16040452263) (lf 16040452263)) (node (lf 1827023) (lf 6936768480020026228744) (lf 1827023) (lf 1827023)) (node (lf 1859795) (lf 891820483728162884) (lf 1859795) (lf 1859795))) (node (node (lf 51131384602653) (lf 1116999921515298860) (lf 51131384602653) (lf 51131384602653)) (node (lf 2023615) (lf 1112492471449255948) (lf 2023615) (lf 2023615)) (node (lf 1117010369560772760) (lf 8117360102938608271372) (lf 1117010369560772760) (lf 1117010369560772760)) (lf 70927023726687)) (node (node (lf 123705863954577) (lf 900803498022076440) (lf 123705863954577) (lf 123705863954577)) (node (lf 139100906021021) (lf 882803944261713956) (lf 139100906021021) (lf 139100906021021)) (node (lf 8265145767599913156766) (lf 84670985928730) (lf 8265145767599913156766) (lf 8265145767599913156766)) (lf 3359007)))) (node (node (node (node (lf 1335429) (lf 3178801) (lf 1335429) (lf 1335429)) (node (lf 1368227) (lf 1135001673762045996) (lf 1368227) (lf 1368227)) (node (lf 4228243487) (lf 96762392371248) (lf 4228243487) (lf 4228243487)) (node (lf 15101304993) (lf 792721503937757216) (lf 15101304993) (lf 15101304993))) (node (node (lf 11745239175) (lf 3244381) (lf 11745239175) (lf 11745239175)) (node (lf 12550791341) (lf 9298113862040845713436) (lf 12550791341) (lf 12550791341)) (node (lf 8486466157489704943750) (lf 135804451029084) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 1957999) (lf 8191201142220318539824) (lf 1957999) (lf 1957999))) (node (node (lf 1261038684137005064) (lf 123158389719136) (lf 1261038684137005064) (lf 1261038684137005064)) (node (lf 797232803100295312) (lf 9372063005305799114848) (lf 797232803100295312) (lf 797232803100295312)) (node (lf 14295916741) (lf 891787498379329544) (lf 14295916741) (lf 14295916741)) (node (lf 16443416757) (lf 990900778263347270) (lf 16443416757) (lf 16443416757))) (node (node (lf 14832607389) (lf 1035935129162006586) (lf 14832607389) (lf 14832607389)) (node (lf 12416524441) (lf 738675004706947098) (lf 12416524441) (lf 12416524441)) (node (lf 9224371956933029675162) (lf 990868890010124300) (lf 9224371956933029675162) (lf 9224371956933029675162)) (lf 8658067577))) (node (node (node (lf 1351813) (lf 3440955) (lf 1351813) (lf 1351813)) (node (lf 99517413531813) (lf 1117015862554853472) (lf 99517413531813) (lf 99517413531813)) (node (lf 35738222010417) (lf 103366106153020) (lf 35738222010417) (lf 35738222010417)) (node (lf 1603345245796859940) (lf 8781541979780278698016) (lf 1603345245796859940) (lf 1603345245796859940))) (node (node (lf 11879587985) (lf 3539301) (lf 11879587985) (lf 11879587985)) (node (lf 11879686285) (lf 7822284265248361283614) (lf 11879686285) (lf 11879686285)) (node (lf 745551) (lf 5903651732698609958920) (lf 745551) (lf 745551)) (node (lf 131407076245678) (lf 1071953475720052784) (lf 131407076245678) (lf 131407076245678))) (node (node (lf 12416393353) (lf 878307490923020316) (lf 12416393353) (lf 12416393353)) (node (lf 11363716799950966136882) (lf 738665109102297096) (lf 11363716799950966136882) (lf 11363716799950966136882)) (node (lf 14967038163) (lf 6493947545257412608012) (lf 14967038163) (lf 14967038163)) (lf 2056315)) (node (node (lf 122606352326807) (lf 1035937878545055816) (lf 122606352326807) (lf 122606352326807)) (node (lf 12819325083) (lf 792721498770374688) (lf 12819325083) (lf 12819325083)) (node (lf 139103322218709) (lf 8117288053041151606810) (lf 139103322218709) (lf 139103322218709)) (lf 3178761))) (node (node (node (lf 1630343) (lf 3293509) (lf 1630343) (lf 1630343)) (node (lf 11745435815) (lf 8264852999531353325596) (lf 11745435815) (lf 11745435815)) (node (lf 869299194305118368) (lf 135802840023108) (lf 869299194305118368) (lf 869299194305118368)) (node (lf 13208400242012120989734) (lf 8117360116132747804708) (lf 13208400242012120989734) (lf 13208400242012120989734))) (node (node (lf 12147990681) (lf 3473779) (lf 12147990681) (lf 12147990681)) (node (lf 12819243183) (lf 9371846803936382615596) (lf 12819243183) (lf 12819243183)) (node (lf 1679501) (lf 8117288043145546956808) (lf 1679501) (lf 1679501)) (node (lf 811091) (lf 8781541995173441486908) (lf 811091) (lf 811091))) (node (node (lf 981886983952629915) (lf 878307491728326696) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 319511) (lf 74775381041160) (lf 319511) (lf 319511)) (node (lf 16711950549) (lf 6493992581253686394892) (lf 16711950549) (lf 16711950549)) (lf 14020102025499227619420)) (node (node (lf 53330676293663) (lf 1144037463741677664) (lf 53330676293663) (lf 53330676293663)) (node (lf 95509714830349899919687724) (lf 1071955128343183392) (lf 95509714830349899919687724) (lf 95509714830349899919687724)) (node (lf 69825364418591) (lf 8191201130125690634266) (lf 69825364418591) (lf 69825364418591)) (lf 3375385))) (node (node (node (lf 7379454317793297612932) (lf 3293521) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 10920724719606218145800) (lf 7379481341585722294300) (lf 10920724719606218145800) (lf 10920724719606218145800)) (node (lf 8412670172896167502018) (lf 135802974634054) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 16711753897) (lf 8117459195324550135844) (lf 16711753897) (lf 16711753897))) (node (node (lf 5838725143) (lf 3441021) (lf 5838725143) (lf 5838725143)) (node (lf 3288719401) (lf 8265096213702441074752) (lf 3288719401) (lf 3288719401)) (node (lf 1513262256791076936) (lf 8117360100739585015816) (lf 1513262256791076936) (lf 1513262256791076936)) (node (lf 8121131093) (lf 891820486949388356) (lf 8121131093) (lf 8121131093))) (node (node (lf 88521223397517) (lf 900827139535339566) (lf 88521223397517) (lf 88521223397517)) (node (lf 3825639465) (lf 76971183071244) (lf 3825639465) (lf 3825639465)) (node (lf 6376104027) (lf 7231970430594467725324) (lf 6376104027) (lf 6376104027)) (lf 140204578824415)) (node (node (lf 123705863938193) (lf 1008892088102420508) (lf 123705863938193) (lf 123705863938193)) (node (lf 106115557073053) (lf 98417297195044) (lf 106115557073053) (lf 106115557073053)) (node (lf 9371950412022486253726) (lf 8781650062872800903194) (lf 9371950412022486253726) (lf 9371950412022486253726)) (lf 3211553)))) (node (node (node (node (lf 1597575) (lf 3375413) (lf 1597575) (lf 1597575)) (node (lf 55528357404707) (lf 954862086713409588) (lf 55528357404707) (lf 55528357404707)) (node (lf 17114341567) (lf 990888681219186736) (lf 17114341567) (lf 17114341567)) (node (lf 6778806307) (lf 8117414157129253093408) (lf 6778806307) (lf 6778806307))) (node (node (lf 11745353863) (lf 3162463) (lf 11745353863) (lf 11745353863)) (node (lf 11678351522) (lf 9298167905236374257692) (lf 11678351522) (lf 11678351522)) (node (lf 44535120453641) (lf 5682227753418909384712) (lf 44535120453641) (lf 44535120453641)) (node (lf 8523735143) (lf 882802289357127728) (lf 8523735143) (lf 8523735143))) (node (node (lf 88520954929289) (lf 138551552508028) (lf 88520954929289) (lf 88520954929289)) (node (lf 1466419) (lf 135800423866400) (lf 1466419) (lf 1466419)) (node (lf 16443482325) (lf 891787501600555016) (lf 16443482325) (lf 16443482325)) (node (lf 974935) (lf 999920069864292432) (lf 974935) (lf 974935))) (node (node (lf 18144022454295) (lf 900827140743299136) (lf 18144022454295) (lf 18144022454295)) (node (lf 1531963) (lf 891811142845382682) (lf 1531963) (lf 1531963)) (node (lf 51133398294557) (lf 8191345237617185357836) (lf 51133398294557) (lf 51133398294557)) (lf 8658034785))) (node (node (node (lf 1543577607) (lf 3277117) (lf 1543577607) (lf 1543577607)) (node (lf 8412526040113757855906) (lf 6346382606463792283672) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 70922862567457) (lf 1112510066856788028) (lf 70922862567457) (lf 70922862567457)) (node (lf 15369789605) (lf 1071944679627030560) (lf 15369789605) (lf 15369789605))) (node (node (lf 792721505079361672) (lf 3457383) (lf 792721505079361672) (lf 792721505079361672)) (node (lf 1417381) (lf 9371954882630858309662) (lf 1417381) (lf 1417381)) (node (lf 1695949) (lf 7305604282303086018568) (lf 1695949) (lf 1695949)) (node (lf 8657952817) (lf 990888683635441712) (lf 8657952817) (lf 8657952817))) (node (node (lf 32437673615379) (lf 1116999920441557020) (lf 32437673615379) (lf 32437673615379)) (node (lf 12416622757) (lf 1112492471180820488) (lf 12416622757) (lf 12416622757)) (node (lf 14430036119) (lf 8191048000041778364428) (lf 14430036119) (lf 14430036119)) (lf 8523833403)) (node (node (lf 10671579287) (lf 1008922877850550356) (lf 10671579287) (lf 10671579287)) (node (lf 35738222026805) (lf 846764694902824992) (lf 35738222026805) (lf 35738222026805)) (node (lf 139103053652125) (lf 7231862351899992031258) (lf 139103053652125) (lf 139103053652125)) (lf 3293449))) (node (node (node (lf 40134926082057) (lf 3227975) (lf 40134926082057) (lf 40134926082057)) (node (lf 11745419399) (lf 9297915703657241051164) (lf 11745419399) (lf 11745419399)) (node (lf 565315) (lf 1112519962998456388) (lf 565315) (lf 565315)) (node (lf 16040911015) (lf 7305757420083579682852) (lf 16040911015) (lf 16040911015))) (node (node (lf 14295474309) (lf 3375481) (lf 14295474309) (lf 14295474309)) (node (lf 131403519221927) (lf 9372080991117006307372) (lf 131403519221927) (lf 131403519221927)) (node (lf 7449747535) (lf 6493992579054663139336) (lf 7449747535) (lf 7449747535)) (node (lf 2023669) (lf 1071960072789819452) (lf 2023669) (lf 2023669))) (node (node (lf 18143888236557) (lf 1135014319756378152) (lf 18143888236557) (lf 18143888236557)) (node (lf 1515687) (lf 720652909616037900) (lf 1515687) (lf 1515687)) (node (lf 16711852185) (lf 8117306059743079727116) (lf 16711852185) (lf 16711852185)) (lf 139105067049149)) (node (node (lf 10625612834976808796184) (lf 1117019164512288870) (lf 10625612834976808796184) (lf 10625612834976808796184)) (node (lf 95509714830349899516968988) (lf 87969521131552) (lf 95509714830349899516968988) (lf 95509714830349899516968988)) (node (lf 105785658223678075989245982) (lf 882790194729222170) (lf 105785658223678075989245982) (lf 105785658223678075989245982)) (lf 3490073))) (node (node (node (lf 221195) (lf 3391829) (lf 221195) (lf 221195)) (node (lf 11879653543) (lf 9371756723147742019612) (lf 11879653543) (lf 11879653543)) (node (lf 8412670172895966150788) (lf 122052099571763) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 136354878521512) (lf 990882084149657636) (lf 136354878521512) (lf 136354878521512))) (node (node (lf 14429642899) (lf 3309953) (lf 14429642899) (lf 14429642899)) (node (lf 4362477609) (lf 9371954901322555981888) (lf 4362477609) (lf 4362477609)) (node (lf 5839151123) (lf 7305757404690416893960) (lf 5839151123) (lf 5839151123)) (node (lf 8389566517) (lf 107760730112068) (lf 8389566517) (lf 8389566517))) (node (node (lf 12684861595) (lf 878307492533633076) (lf 12684861595) (lf 12684861595)) (node (lf 4362543129) (lf 990890333708189708) (lf 4362543129) (lf 4362543129)) (node (lf 8255168603) (lf 8781496932788888633356) (lf 8255168603) (lf 8255168603)) (lf 1148555360443678942)) (node (node (lf 123708011454617) (lf 810734804009386014) (lf 123708011454617) (lf 123708011454617)) (node (lf 139100905971885) (lf 999889283538378788) (lf 139100905971885) (lf 139100905971885)) (node (lf 53332690051105) (lf 7305649331493499338784) (lf 53332690051105) (lf 53332690051105)) (lf 3178789))))) (node (node (node (node (node (lf 155655) (lf 3375401) (lf 155655) (lf 155655)) (node (lf 8265006124671624741008) (lf 783720902826508332) (lf 8265006124671624741008) (lf 8265006124671624741008)) (node (lf 9298010295745849426076) (lf 846775148047990832) (lf 9298010295745849426076) (lf 9298010295745849426076)) (node (lf 53332555735073) (lf 6936768493214165762080) (lf 53332555735073) (lf 53332555735073))) (node (node (lf 95118293082253) (lf 3359063) (lf 95118293082253) (lf 95118293082253)) (node (lf 11342749833) (lf 7379562406379015110684) (lf 11342749833) (lf 11342749833)) (node (lf 98531217785703672605851654) (lf 135805658841168) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 16980418765) (lf 8781650068370359042084) (lf 16980418765) (lf 16980418765))) (node (node (lf 1253401) (lf 107213927612460) (lf 1253401) (lf 1253401)) (node (lf 97318524493969) (lf 9371909869724328706120) (lf 97318524493969) (lf 97318524493969)) (node (lf 14698569875) (lf 846751505326768136) (lf 14698569875) (lf 14698569875)) (node (lf 16712114405) (lf 1071964472044535876) (lf 16712114405) (lf 16712114405))) (node (node (lf 12684894365) (lf 1116999922052169780) (lf 12684894365) (lf 12684894365)) (node (lf 12953526453) (lf 1071933684510515212) (lf 12953526453) (lf 12953526453)) (node (lf 16846135515) (lf 8781532961585907662860) (lf 16846135515) (lf 16846135515)) (lf 70927023841401))) (node (node (node (lf 9463472261) (lf 3359031) (lf 9463472261) (lf 9463472261)) (node (lf 10773132750418941878306) (lf 1008911879311720512) (lf 10773132750418941878306) (lf 10773132750418941878306)) (node (lf 17114325167) (lf 1112519961656279088) (lf 17114325167) (lf 17114325167)) (node (lf 1035953273856082082) (lf 882793493264105504) (lf 1035953273856082082) (lf 1035953273856082082))) (node (node (lf 113261375897744) (lf 3490145) (lf 113261375897744) (lf 113261375897744)) (node (lf 33538393350181) (lf 6420241643651337650206) (lf 33538393350181) (lf 33538393350181)) (node (lf 1646791) (lf 7231754255613330292744) (lf 1646791) (lf 1646791)) (node (lf 69826438324327) (lf 891809488611885104) (lf 69826438324327) (lf 69826438324327))) (node (node (lf 1319065) (lf 1116999920173121560) (lf 1319065) (lf 1319065)) (node (lf 1482931) (lf 135804450734131) (lf 1482931) (lf 1482931)) (node (lf 14832804037) (lf 8191345235418162102280) (lf 14832804037) (lf 14832804037)) (node (lf 2039929) (lf 130850474541136) (lf 2039929) (lf 2039929))) (node (node (lf 10551816850933027127318) (lf 1035935129564659776) (lf 10551816850933027127318) (lf 10551816850933027127318)) (node (lf 11585104751533025091634) (lf 999883785980239898) (lf 11585104751533025091634) (lf 11585104751533025091634)) (node (lf 12839492374438441861204) (lf 1071933685718958092) (lf 12839492374438441861204) (lf 12839492374438441861204)) (lf 3227907))) (node (node (node (lf 9666409167489918369799) (lf 3408193) (lf 9666409167489918369799) (lf 9666409167489918369799)) (node (lf 2751782947) (lf 6346391613663047041048) (lf 2751782947) (lf 2751782947)) (node (lf 106115691323553) (lf 1112519962461585468) (lf 106115691323553) (lf 106115691323553)) (node (lf 16443547813) (lf 8781650066171335786528) (lf 16443547813) (lf 16443547813))) (node (node (lf 1237139) (lf 3375473) (lf 1237139) (lf 1237139)) (node (lf 11879686285) (lf 9371783753541599313964) (lf 11879686285) (lf 11879686285)) (node (lf 1794243) (lf 693629117995892744) (lf 1794243) (lf 1794243)) (node (lf 1007733) (lf 882808886426894396) (lf 1007733) (lf 1007733))) (node (node (lf 85232590957989897410068490) (lf 1008913529518686238) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 9002857885867424759972) (lf 74772159815688) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 15101255881) (lf 7231844329804901122060) (lf 15101255881) (lf 15101255881)) (lf 17114816731)) (node (node (lf 8191210140627843104918) (lf 1117010368419266646) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 33539064438813) (lf 1112497970349654048) (lf 33539064438813) (lf 33539064438813)) (node (lf 9298154428528259072156) (lf 792718202181648410) (lf 9298154428528259072156) (lf 9298154428528259072156)) (lf 3260685))) (node (node (node (lf 92919001391241) (lf 3195211) (lf 92919001391241) (lf 92919001391241)) (node (lf 22542605918217) (lf 8264916049926136627228) (lf 22542605918217) (lf 22542605918217)) (node (lf 1859779) (lf 135802974240838) (lf 1859779) (lf 1859779)) (node (lf 15504023721) (lf 846766898489557028) (lf 15504023721) (lf 15504023721))) (node (node (lf 954862087519223940) (lf 3506553) (lf 954862087519223940) (lf 954862087519223940)) (node (lf 16040452263) (lf 9371846808334429126708) (lf 16040452263) (lf 16040452263)) (node (lf 16040714439) (lf 8191093033839028895752) (lf 16040714439) (lf 16040714439)) (node (lf 2056419) (lf 8781650081564498575420) (lf 2056419) (lf 2056419))) (node (node (lf 51131384569883) (lf 878307491996762156) (lf 51131384569883) (lf 51131384569883)) (node (lf 1466519) (lf 792710503654096908) (lf 1466519) (lf 1466519)) (node (lf 1117015867253227720) (lf 7231916387398939181068) (lf 1117015867253227720) (lf 1117015867253227720)) (lf 1139548161054572732)) (node (node (lf 106113677910173) (lf 1144052856904466556) (lf 106113677910173) (lf 106113677910173)) (node (lf 103916399665325) (lf 846766893926080548) (lf 103916399665325) (lf 103916399665325)) (node (lf 140202699612375) (lf 990876586591518746) (lf 140202699612375) (lf 140202699612375)) (lf 3277083)))) (node (node (node (node (lf 9518817198302440800262) (lf 3391789) (lf 9518817198302440800262) (lf 9518817198302440800262)) (node (lf 11208532131) (lf 1008900884195442732) (lf 11208532131) (lf 11208532131)) (node (lf 4228341807) (lf 1112496871911751728) (lf 4228341807) (lf 4228341807)) (node (lf 15101321437) (lf 8117360113933724549152) (lf 15101321437) (lf 15101321437))) (node (node (lf 918828891648401540) (lf 3539287) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 12416524425) (lf 9371810766343270563868) (lf 12416524425) (lf 12416524425)) (node (lf 7896134315035445444742) (lf 16576938064) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 15302492332) (lf 7305757426680649449520) (lf 15302492332) (lf 15302492332))) (node (node (lf 1261038684137005078) (lf 109964250185800) (lf 1261038684137005078) (lf 1261038684137005078)) (node (lf 106114751766673) (lf 9371981927318366765128) (lf 106114751766673) (lf 106114751766673)) (node (lf 64327672045637) (lf 8191237149027105013768) (lf 64327672045637) (lf 64327672045637)) (node (lf 16980549813) (lf 108860241739846) (lf 16980549813) (lf 16980549813))) (node (node (lf 121508719763613) (lf 900827140340645946) (lf 121508719763613) (lf 121508719763613)) (node (lf 12953526441) (lf 720660606197432346) (lf 12953526441) (lf 12953526441)) (node (lf 14967070875) (lf 8191246158425383026700) (lf 14967070875) (lf 14967070875)) (lf 8658083937))) (node (node (node (lf 1155205) (lf 3522871) (lf 1155205) (lf 1155205)) (node (lf 10773348927599370633253) (lf 1144024266179592264) (lf 10773348927599370633253) (lf 10773348927599370633253)) (node (lf 35738356260897) (lf 1112496872717058108) (lf 35738356260897) (lf 35738356260897)) (node (lf 1603345245797105732) (lf 891800692518862880) (lf 1603345245797105732) (lf 1603345245797105732))) (node (node (lf 11879456909) (lf 3424613) (lf 11879456909) (lf 11879456909)) (node (lf 1351112876781576228) (lf 9371720695450234617886) (lf 1351112876781576228) (lf 1351112876781576228)) (node (lf 13490495625) (lf 8190984947447971807240) (lf 13490495625) (lf 13490495625)) (node (lf 140203773452463) (lf 891809491833110576) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 101715631349897) (lf 878297595318222876) (lf 101715631349897) (lf 101715631349897)) (node (lf 1482805) (lf 806229004821676040) (lf 1482805) (lf 1482805)) (node (lf 12618104422856248672278) (lf 999873892657643528) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 1693423836756623416) (lf 1071978765695696990) (lf 1693423836756623416) (lf 1693423836756623416))) (node (node (lf 10805829787) (lf 963880284506996808) (lf 10805829787) (lf 10805829787)) (node (lf 12685107355) (lf 806234503990509600) (lf 12685107355) (lf 12685107355)) (node (lf 12839492374438441811996) (lf 7231844337501482516506) (lf 12839492374438441811996) (lf 12839492374438441811996)) (lf 3383707))) (node (node (node (lf 13355786375) (lf 3195205) (lf 13355786375) (lf 13355786375)) (node (lf 6912532515) (lf 9371846792941266337816) (lf 6912532515) (lf 6912532515)) (node (lf 106115288670369) (lf 135802303545404) (lf 106115288670369) (lf 106115288670369)) (node (lf 61029808365639) (lf 7231916400593078714404) (lf 61029808365639) (lf 61029808365639))) (node (node (lf 14161240211) (lf 3359091) (lf 14161240211) (lf 14161240211)) (node (lf 1433647) (lf 8412580083304722071596) (lf 1433647) (lf 1433647)) (node (lf 13758931085) (lf 7231844327605877866504) (lf 13758931085) (lf 13758931085)) (node (lf 1007735) (lf 882808889648119868) (lf 1007735) (lf 1007735))) (node (node (lf 120409073901723) (lf 878296496611885096) (lf 120409073901723) (lf 120409073901723)) (node (lf 417831) (lf 990866690986631176) (lf 417831) (lf 417831)) (node (lf 14430052505) (lf 8191075021639542636556) (lf 14430052505) (lf 14430052505)) (lf 2072701)) (node (node (lf 53328528793629) (lf 1035951072684589152) (lf 53328528793629) (lf 53328528793629)) (node (lf 68723570810909) (lf 990879885126164512) (lf 68723570810909) (lf 68723570810909)) (node (lf 69825498701911) (lf 7231970438291049119770) (lf 69825498701911) (lf 69825498701911)) (lf 3391763))) (node (node (node (lf 6198790635083801870468) (lf 3211601) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 31339370061833) (lf 9297933718055750565916) (lf 31339370061833) (lf 31339370061833)) (node (lf 1459221259681833026) (lf 1112519963132674118) (lf 1459221259681833026) (lf 1459221259681833026)) (node (lf 16711983305) (lf 8781532974780047196196) (lf 16711983305) (lf 16711983305))) (node (node (lf 2080579607) (lf 3375485) (lf 2080579607) (lf 2080579607)) (node (lf 16040583343) (lf 9371954898024021098554) (lf 16040583343) (lf 16040583343)) (node (lf 1958095) (lf 7231916385199915925512) (lf 1958095) (lf 1958095)) (node (lf 9224480056518695862450) (lf 8117459212916736180292) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 51131384569869) (lf 1135014320024813612) (lf 51131384569869) (lf 51131384569869)) (node (lf 9076653869361316282518) (lf 882803942651101196) (lf 9076653869361316282518) (lf 9076653869361316282518)) (node (lf 1117015867253129368) (lf 8191147079233580695564) (lf 1117015867253129368) (lf 1117015867253129368)) (lf 69826438225983)) (node (node (lf 123708011454623) (lf 774704907478728732) (lf 123708011454623) (lf 123708011454623)) (node (lf 106115557138605) (lf 1112496871106445348) (lf 106115557138605) (lf 106115557138605)) (node (lf 9371954918371161194654) (lf 8191345245313766752282) (lf 9371954918371161194654) (lf 9371954918371161194654)) (lf 3408159)))) (node (node (node (node (lf 1597573) (lf 3244337) (lf 1597573) (lf 1597573)) (node (lf 1859747) (lf 837768496401563700) (lf 1859747) (lf 1859747)) (node (lf 12953575611) (lf 98418102501424) (lf 12953575611) (lf 12953575611)) (node (lf 123709958095008) (lf 7231970441589584003104) (lf 123709958095008) (lf 123709958095008))) (node (node (lf 11745353873) (lf 3277149) (lf 11745353873) (lf 11745353873)) (node (lf 12550774947) (lf 8265105201110486532124) (lf 12550774947) (lf 12550774947)) (node (lf 1646665) (lf 1112519964743286878) (lf 1646665) (lf 1646665)) (node (lf 7449960551) (lf 8781496952580097933360) (lf 7449960551) (lf 7449960551))) (node (node (lf 10805780631) (lf 125357412974692) (lf 10805780631) (lf 10805780631)) (node (lf 864788446912544912) (lf 9372081019704308629600) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 1745107) (lf 8117459179931387346952) (lf 1745107) (lf 1745107)) (node (lf 991351) (lf 8781650087062056714310) (lf 991351) (lf 991351))) (node (node (lf 121508719730829) (lf 1116999922454822970) (lf 121508719730829) (lf 121508719730829)) (node (lf 16711622825) (lf 792718200235491354) (lf 16711622825) (lf 16711622825)) (node (lf 1810525) (lf 999876089399083020) (lf 1810525) (lf 1810525)) (lf 70926889590881))) (node (node (node (lf 1613957) (lf 3506491) (lf 1613957) (lf 1613957)) (node (lf 125906229502117) (lf 1135030261064368224) (lf 125906229502117) (lf 125906229502117)) (node (lf 35738222010401) (lf 103362079621180) (lf 35738222010401) (lf 35738222010401)) (node (lf 1876195) (lf 891800695740088352) (lf 1876195) (lf 1876195))) (node (node (lf 88520417976457) (lf 3359079) (lf 88520417976457) (lf 88520417976457)) (node (lf 1450157) (lf 8412580075608140677150) (lf 1450157) (lf 1450157)) (node (lf 876623) (lf 6493947543058389352456) (lf 876623) (lf 876623)) (node (lf 139654017433774) (lf 96765613834288) (lf 139654017433774) (lf 139654017433774))) (node (node (lf 1269787) (lf 900827138327379996) (lf 1269787) (lf 1269787)) (node (lf 11363716797751741530148) (lf 792708304630841352) (lf 11363716797751741530148) (lf 11363716797751741530148)) (node (lf 14430134471) (lf 6936669403027247153164) (lf 14430134471) (lf 14430134471)) (lf 8389615723)) (node (node (lf 12819112095) (lf 1117002671837872200) (lf 12819112095) (lf 12819112095)) (node (lf 16845856923) (lf 806241101060374560) (lf 16845856923) (lf 16845856923)) (node (lf 139103322218701) (lf 8191075029336124031002) (lf 139103322218701) (lf 139103322218701)) (lf 3211529))) (node (node (node (lf 13355901063) (lf 3342661) (lf 13355901063) (lf 13355901063)) (node (lf 15503532199) (lf 9371657643955939688476) (lf 15503532199) (lf 15503532199)) (node (lf 869299194305052832) (lf 999906881429028932) (lf 869299194305052832) (lf 869299194305052832)) (node (lf 16040911075) (lf 8781442902787499622436) (lf 16040911075) (lf 16040911075))) (node (node (lf 12147957893) (lf 3506547) (lf 12147957893) (lf 12147957893)) (node (lf 1450159) (lf 8265105209906579554348) (lf 1450159) (lf 1450159)) (node (lf 1695823) (lf 8191075019440519381000) (lf 1695823) (lf 1695823)) (node (lf 811059) (lf 891816088902877244) (lf 811059) (lf 811059))) (node (node (lf 981886983818403986) (lf 1008913530189774888) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 93696104730989123072213014) (lf 98415418540040) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (node (lf 15101239449) (lf 7231862344203410636812) (lf 15101239449) (lf 15101239449)) (lf 14020102025499227619388)) (node (node (lf 35736342732825) (lf 1117018065000661092) (lf 35736342732825) (lf 35736342732825)) (node (lf 95509714830349899919687708) (lf 1071944680231256096) (lf 95509714830349899919687708) (lf 95509714830349899919687708)) (node (lf 105785658228184424664186958) (lf 8781496940485470027802) (lf 105785658228184424664186958) (lf 105785658228184424664186958)) (lf 3408153))) (node (node (node (lf 7379454317793767399558) (lf 3342673) (lf 7379454317793767399558) (lf 7379454317793767399558)) (node (lf 92919941079177) (lf 8264925057125391384604) (lf 92919941079177) (lf 92919941079177)) (node (lf 7822338331541218279556) (lf 120952453726259) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 136354878750920) (lf 8191246171619522560036) (lf 136354878750920) (lf 136354878750920))) (node (node (lf 10671562903) (lf 3359103) (lf 10671562903) (lf 10671562903)) (node (lf 4362477615) (lf 8412724209487914467392) (lf 4362477615) (lf 4362477615)) (node (lf 5839167571) (lf 8781442887394336833544) (lf 5839167571) (lf 5839167571)) (node (lf 8121131061) (lf 990899676335702084) (lf 8121131061) (lf 8121131061))) (node (node (lf 103914654638235) (lf 1116999921649516590) (lf 103914654638235) (lf 103914654638235)) (node (lf 3825639449) (lf 98415686582284) (lf 3825639449) (lf 3825639449)) (node (lf 6241869907) (lf 846753701128798220) (lf 6241869907) (lf 6241869907)) (lf 140204578824383)) (node (node (lf 123708011454621) (lf 1116978479159509020) (lf 123708011454621) (lf 123708011454621)) (node (lf 139101174472877) (lf 90167940087844) (lf 139101174472877) (lf 139101174472877)) (node (lf 1843297) (lf 6493992592248802672672) (lf 1843297) (lf 1843297)) (lf 3277089)))) (node (node (node (node (lf 1335443) (lf 3391797) (lf 1335443) (lf 1335443)) (node (lf 29140078370853) (lf 1008905282241953844) (lf 29140078370853) (lf 29140078370853)) (node (lf 12819325103) (lf 990890336124108848) (lf 12819325103) (lf 12819325103)) (node (lf 7181492323) (lf 8191201133424225517600) (lf 7181492323) (lf 7181492323))) (node (node (lf 13892968607) (lf 3211615) (lf 13892968607) (lf 13892968607)) (node (lf 12483674284) (lf 9371954881531346681884) (lf 12483674284) (lf 12483674284)) (node (lf 44535120437257) (lf 5903588682303826657288) (lf 44535120437257) (lf 44535120437257)) (node (lf 7449927727) (lf 8117450194722365145136) (lf 7449927727) (lf 7449927727))) (node (node (lf 10805780631) (lf 139651064135806) (lf 10805780631) (lf 10805780631)) (node (lf 434227) (lf 135800692301860) (lf 434227) (lf 434227)) (node (lf 1810645) (lf 990866690986868744) (lf 1810645) (lf 1810645)) (node (lf 2040055) (lf 1071977664975962192) (lf 2040055) (lf 2040055))) (node (node (lf 34636831121435) (lf 954870336271843392) (lf 34636831121435) (lf 34636831121435)) (node (lf 34638710399003) (lf 84667764465690) (lf 34638710399003) (lf 34638710399003)) (node (lf 68725987057749) (lf 8781641047976964751372) (lf 68725987057749) (lf 68725987057749)) (lf 8658034753))) (node (node (node (lf 2617319431) (lf 3309885) (lf 2617319431) (lf 2617319431)) (node (lf 8412490009117514285188) (lf 6641530511643681980440) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 70922862469153) (lf 999902477677985843) (lf 70922862469153) (lf 70922862469153)) (node (lf 2007269) (lf 87969520812064) (lf 2007269) (lf 2007269))) (node (node (lf 1204243) (lf 3506535) (lf 1204243) (lf 1204243)) (node (lf 1548461) (lf 9297996775047603634216) (lf 1548461) (lf 1548461)) (node (lf 1679555) (lf 693629114774667272) (lf 1679555) (lf 1679555)) (node (lf 7449747505) (lf 8781650074967428808752) (lf 7449747505) (lf 7449747505))) (node (node (lf 85231410240267290920763402) (lf 1135014318951071772) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 134702591025317) (lf 882803942382665736) (lf 134702591025317) (lf 134702591025317)) (node (lf 9076798001593970114710) (lf 693631317019148300) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 8255266875)) (node (node (lf 12819095707) (lf 1117009268907638868) (lf 12819095707) (lf 12819095707)) (node (lf 68723839311931) (lf 846775146974248992) (lf 68723839311931) (lf 68723839311931)) (node (lf 9298167940976811344076) (lf 738675006653104154) (lf 9298167940976811344076) (lf 9298167940976811344076)) (lf 3326217))) (node (node (node (lf 1188989885655097350) (lf 3260743) (lf 1188989885655097350) (lf 1188989885655097350)) (node (lf 15503581351) (lf 6420241642551826022428) (lf 15503581351) (lf 15503581351)) (node (lf 581699) (lf 107764153057348) (lf 581699) (lf 581699)) (node (lf 15503777959) (lf 846766895268331556) (lf 15503777959) (lf 15503777959))) (node (node (lf 810733705035399300) (lf 3408249) (lf 810733705035399300) (lf 810733705035399300)) (node (lf 12819243183) (lf 9371846805035894243374) (lf 12819243183) (lf 12819243183)) (node (lf 6375989319) (lf 7231862342004387381256) (lf 6375989319) (lf 6375989319)) (node (lf 2007267) (lf 103362683600956) (lf 2007267) (lf 2007267))) (node (node (lf 33537319477275) (lf 1144021519011135528) (lf 33537319477275) (lf 33537319477275)) (node (lf 1515671) (lf 806232303625043980) (lf 1515671) (lf 1515671)) (node (lf 16711950537) (lf 8191093036038052151308) (lf 16711950537) (lf 16711950537)) (lf 16980549853)) (node (node (lf 10625756950164884652056) (lf 1135033563021803622) (lf 10625756950164884652056) (lf 10625756950164884652056)) (node (lf 106115557187765) (lf 135800424497184) (lf 106115557187765) (lf 106115557187765)) (node (lf 123710025195735) (lf 8781532969282489057306) (lf 123710025195735) (lf 123710025195735)) (lf 3522841))) (node (node (node (lf 1155085) (lf 3424597) (lf 1155085) (lf 1155085)) (node (lf 11342766217) (lf 7822257242551085383708) (lf 11342766217) (lf 11342766217)) (node (lf 1630279) (lf 122057803939920) (lf 1630279) (lf 1630279)) (node (lf 136354744303784) (lf 999889283538616356) (lf 136354744303784) (lf 136354744303784))) (node (node (lf 10671546503) (lf 107212585435160) (lf 10671546503) (lf 10671546503)) (node (lf 11215908654132681343016) (lf 9298276011418640646208) (lf 11215908654132681343016) (lf 11215908654132681343016)) (node (lf 102157552558725185994768402) (lf 846751502105542664) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 7852564565) (lf 8781641078763290329156) (lf 7852564565) (lf 7852564565))) (node (node (lf 14832345243) (lf 900827139937992756) (lf 14832345243) (lf 14832345243)) (node (lf 8120705081) (lf 1112510063635562508) (lf 8120705081) (lf 8120705081)) (node (lf 6376087579) (lf 846753704350023692) (lf 6376087579) (lf 6376087579)) (lf 1148555360443678910)) (node (node (lf 123708011454609) (lf 864777999537930270) (lf 123708011454609) (lf 123708011454609)) (node (lf 139100905971869) (lf 1071946878650048548) (lf 139100905971869) (lf 139100905971869)) (node (lf 70925010329681) (lf 738678305187987488) (lf 70925010329681) (lf 70925010329681)) (lf 3195173))))) (node (node (node (node (node (lf 286727) (lf 3408169) (lf 286727) (lf 286727)) (node (lf 8265006124671490523280) (lf 810742500590780460) (lf 8265006124671490523280) (lf 8265006124671490523280)) (node (lf 1564735) (lf 846773494955343920) (lf 1564735) (lf 1564735)) (node (lf 70925010313249) (lf 7231916398394055458848) (lf 70925010313249) (lf 70925010313249))) (node (node (lf 112711552966797) (lf 3408215) (lf 112711552966797) (lf 112711552966797)) (node (lf 101716705222793) (lf 7822284264148849655836) (lf 101716705222793) (lf 101716705222793)) (node (lf 98531217821732469624815622) (lf 8590590003) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 16980418733) (lf 999889285820432420) (lf 16980418733) (lf 16980418733))) (node (node (lf 18143619768329) (lf 107214061830190) (lf 18143619768329) (lf 18143619768329)) (node (lf 106114751783057) (lf 9298167929425630068808) (lf 106114751783057) (lf 106114751783057)) (node (lf 8043744303020015894674) (lf 7305793433487435923464) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 16712114357) (lf 990900775847329862) (lf 16712114357) (lf 16712114357))) (node (node (lf 14832378013) (lf 1135014320561684532) (lf 14832378013) (lf 14832378013)) (node (lf 12416622761) (lf 1112519959240359948) (lf 12416622761) (lf 12416622761)) (node (lf 14832853147) (lf 882782501369053196) (lf 14832853147) (lf 14832853147)) (lf 8658083965))) (node (node (node (lf 1122437) (lf 3408183) (lf 1122437) (lf 1122437)) (node (lf 10773348923201055662114) (lf 1116998270368809024) (lf 10773348923201055662114) (lf 10773348923201055662114)) (node (lf 17114325151) (lf 98418102894640) (lf 17114325151) (lf 17114325151)) (node (lf 1876069) (lf 8117450185926272122912) (lf 1876069) (lf 1876069))) (node (node (lf 113261375897734) (lf 3514795) (lf 113261375897734) (lf 113261375897734)) (node (lf 26941055082509) (lf 7379472335485979164702) (lf 26941055082509) (lf 26941055082509)) (node (lf 13490512009) (lf 7305541231908302716936) (lf 13490512009) (lf 13490512009)) (node (lf 61030076833839) (lf 8117459201921619902512) (lf 61030076833839) (lf 61030076833839))) (node (node (lf 12416393353) (lf 1135014318682636312) (lf 12416393353) (lf 12416393353)) (node (lf 1532083) (lf 806221308240166920) (lf 1532083) (lf 1532083)) (node (lf 16443482325) (lf 8781641045777941495816) (lf 16443482325) (lf 16443482325)) (node (lf 1693423836756623476) (lf 8781650099156684619868) (lf 1693423836756623476) (lf 1693423836756623476))) (node (node (lf 86441664369572614550798358) (lf 1116999922857476160) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 94905178124558541550665754) (lf 1071941381091909658) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 12839366271999406669852) (lf 6051252716781923729434) (lf 12839366271999406669852) (lf 12839366271999406669852)) (lf 3514795))) (node (node (node (lf 1122439) (lf 3440961) (lf 1122439) (lf 1122439)) (node (lf 3154452519) (lf 7379472332187444281368) (lf 3154452519) (lf 3154452519)) (node (lf 106115557171377) (lf 103362683437107) (lf 106115557171377) (lf 106115557171377)) (node (lf 16443547813) (lf 999887086797176864) (lf 16443547813) (lf 16443547813))) (node (node (lf 1269907) (lf 3441009) (lf 1269907) (lf 1269907)) (node (lf 12684992677) (lf 7379562415175108132908) (lf 12684992677) (lf 12684992677)) (node (lf 119860593524930) (lf 6051252706886319079432) (lf 119860593524930) (lf 119860593524930)) (node (lf 958563) (lf 8117450201319434911804) (lf 958563) (lf 958563))) (node (node (lf 102815008792731) (lf 1116999920575774750) (lf 102815008792731) (lf 102815008792731)) (node (lf 466995) (lf 98415418146824) (lf 466995) (lf 466995)) (node (lf 16711950551) (lf 7305631306099873546252) (lf 16711950551) (lf 16711950551)) (lf 17114816699)) (node (node (lf 1318945) (lf 1135024766928781398) (lf 1318945) (lf 1318945)) (node (lf 68723570860077) (lf 87966299349024) (lf 68723570860077) (lf 68723570860077)) (node (lf 9298167940976408625308) (lf 8117360110635189665818) (lf 9298167940976408625308) (lf 9298167940976408625308)) (lf 3293453))) (node (node (node (lf 110511187435657) (lf 3260747) (lf 110511187435657) (lf 110511187435657)) (node (lf 26940786663433) (lf 8412490002516081475612) (lf 26940786663433) (lf 26940786663433)) (node (lf 1613893) (lf 990900781685899334) (lf 1613893) (lf 1613893)) (node (lf 16711999689) (lf 882795692287361060) (lf 16711999689) (lf 16711999689))) (node (node (lf 954862087519273092) (lf 3539321) (lf 954862087519273092) (lf 954862087519273092)) (node (lf 1564847) (lf 9371954894725486215220) (lf 1564847) (lf 1564847)) (node (lf 1695943) (lf 8781388844198808289288) (lf 1695943) (lf 1695943)) (node (lf 2056403) (lf 999902479959965756) (lf 2056403) (lf 2056403))) (node (node (lf 33537319477261) (lf 1008913530458210348) (lf 33537319477261) (lf 33537319477261)) (node (lf 1564839) (lf 806241099718197260) (lf 1564839) (lf 1564839)) (node (lf 1008923978503880856) (lf 7305703363693911605260) (lf 1008923978503880856) (lf 1008923978503880856)) (lf 2089087)) (node (node (lf 106113677910169) (lf 774702708455473176) (lf 106113677910169) (lf 106113677910169)) (node (lf 103916399665309) (lf 846775147242684452) (lf 103916399665309) (lf 103916399665309)) (node (lf 140202699579551) (lf 999883785980477466) (lf 140202699579551) (lf 140202699579551)) (lf 3391773)))) (node (node (node (node (lf 1106053) (lf 3440941) (lf 1106053) (lf 1106053)) (node (lf 1351843) (lf 1035922481959714860) (lf 1351843) (lf 1351843)) (node (lf 4228341791) (lf 891809487940640816) (lf 4228341791) (lf 4228341791)) (node (lf 123710025212065) (lf 8191147090228696973344) (lf 123710025212065) (lf 123710025212065))) (node (node (lf 918828892453732493) (lf 3178845) (lf 918828892453732493) (lf 918828892453732493)) (node (lf 6789194545579406164104) (lf 8265042150715703230492) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 8486430125394151096454) (lf 1071977664975962163) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 16913105068) (lf 846773492338098224) (lf 16913105068) (lf 16913105068))) (node (node (lf 1261038683667218440) (lf 116561319952468) (lf 1261038683667218440) (lf 1261038683667218440)) (node (lf 106114751733905) (lf 9372081006510169096264) (lf 106114751733905) (lf 106114751733905)) (node (lf 1531287651155091538) (lf 8781532959386884407304) (lf 1531287651155091538) (lf 1531287651155091538)) (node (lf 16443547861) (lf 8191345269503022563398) (lf 16443547861) (lf 16443547861))) (node (node (lf 12684861581) (lf 963877535123947578) (lf 12684861581) (lf 12684861581)) (node (lf 12953526425) (lf 806232304564568090) (lf 12953526425) (lf 12953526425)) (node (lf 14698569883) (lf 8781541968785162420236) (lf 14698569883) (lf 14698569883)) (lf 8658083905))) (node (node (node (lf 11074117765) (lf 3359035) (lf 11074117765) (lf 11074117765)) (node (lf 99517413499043) (lf 1008922874427998292) (lf 99517413499043) (lf 99517413499043)) (node (lf 70922862583869) (lf 891816085010481203) (lf 70922862583869) (lf 70922862583869)) (node (lf 1603345245797105700) (lf 8117459193125526880288) (lf 1603345245797105700) (lf 1603345245797105700))) (node (node (lf 10805715081) (lf 3457381) (lf 10805715081) (lf 10805715081)) (node (lf 11879686309) (lf 7379508364282998194206) (lf 11879686309) (lf 11879686309)) (node (lf 13490495625) (lf 8781280757807751200776) (lf 13490495625) (lf 13490495625)) (node (lf 139654017630414) (lf 990888681219424304) (lf 139654017630414) (lf 139654017630414))) (node (node (lf 10805780617) (lf 878300893853155356) (lf 10805780617) (lf 10805780617)) (node (lf 11363464596172608782372) (lf 1112473779482869768) (lf 11363464596172608782372) (lf 11363464596172608782372)) (node (lf 12618104419007622332438) (lf 1071931486695702536) (lf 12618104419007622332438) (lf 12618104419007622332438)) (lf 2040053)) (node (node (lf 122606352326811) (lf 1008916280780783688) (lf 122606352326811) (lf 122606352326811)) (node (lf 16845873339) (lf 738678307805233184) (lf 16845873339) (lf 16845873339)) (node (lf 139103322218715) (lf 7305631313796454940698) (lf 139103322218715) (lf 139103322218715)) (lf 3424519))) (node (node (node (lf 1237127) (lf 3227973) (lf 1237127) (lf 1237127)) (node (lf 3154436103) (lf 7379409283991684235292) (lf 3154436103) (lf 3154436103)) (node (lf 7121298999747529801888) (lf 1112497972765573188) (lf 7121298999747529801888) (lf 7121298999747529801888)) (node (lf 61029808136231) (lf 7305703376888051138596) (lf 61029808136231) (lf 61029808136231))) (node (node (lf 12147957907) (lf 3391859) (lf 12147957907) (lf 12147957907)) (node (lf 11142328850567662002214) (lf 9298023798844391161900) (lf 11142328850567662002214) (lf 11142328850567662002214)) (node (lf 1810637) (lf 7305631303900850290696) (lf 1810637) (lf 1810637)) (node (lf 1007699) (lf 891816085681651772) (lf 1007699) (lf 1007699))) (node (node (lf 837756402579759250) (lf 878300894658461736) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 417815) (lf 1071931485487259656) (lf 417815) (lf 417815)) (node (lf 16711868569) (lf 8781370831999322030092) (lf 16711868569) (lf 16711868569)) (lf 70926889607261)) (node (node (lf 35736342749209) (lf 1117015865977405536) (lf 35736342749209) (lf 35736342749209)) (node (lf 68723570745373) (lf 1112510064977739808) (lf 68723570745373) (lf 68723570745373)) (node (lf 53332690001951) (lf 846761397710192666) (lf 53332690001951) (lf 53332690001951)) (lf 3490067))) (node (node (node (lf 7379382255801213173892) (lf 3244369) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 10920724719606218145828) (lf 9371720694350722990108) (lf 10920724719606218145828) (lf 10920724719606218145828)) (node (lf 1459221260487139394) (lf 108863664685126) (lf 1459221260487139394) (lf 1459221260487139394)) (node (lf 16711983273) (lf 882795695508586532) (lf 16711983273) (lf 16711983273))) (node (node (lf 5838675991) (lf 3391869) (lf 5838675991) (lf 5838675991)) (node (lf 1450033) (lf 8265042170506912530496) (lf 1450033) (lf 1450033)) (node (lf 6510223439) (lf 7305703361494888349704) (lf 6510223439) (lf 6510223439)) (node (lf 2007157) (lf 8191246189211708604484) (lf 2007157) (lf 2007157))) (node (node (lf 10478164998020239958042) (lf 1144021519279570988) (lf 10478164998020239958042) (lf 10478164998020239958042)) (node (lf 1515577) (lf 1112496869495832588) (lf 1515577) (lf 1515577)) (node (lf 1117015867118911640) (lf 8781442889593360089100) (lf 1117015867118911640) (lf 1117015867118911640)) (lf 115457138711704186634747966)) (node (node (lf 88521223381137) (lf 864776900026302492) (lf 88521223381137) (lf 88521223381137)) (node (lf 106115557138589) (lf 891802890870874148) (lf 106115557138589) (lf 106115557138589)) (node (lf 9371954918371161129118) (lf 8781641055673546145818) (lf 9371954918371161129118) (lf 9371954918371161129118)) (lf 3440927)))) (node (node (node (node (lf 1204359) (lf 3260721) (lf 1204359) (lf 1204359)) (node (lf 1351717) (lf 864790094165835828) (lf 1351717) (lf 1351717)) (node (lf 12953575599) (lf 96765009854512) (lf 12953575599) (lf 12953575599)) (node (lf 6913040483) (lf 7305757417884556427296) (lf 6913040483) (lf 6913040483))) (node (node (lf 13892837521) (lf 3293533) (lf 13892837521) (lf 13892837521)) (node (lf 12550791331) (lf 9371909845535072895004) (lf 12550791331) (lf 12550791331)) (node (lf 44535120453701) (lf 130853897240686) (lf 44535120453701) (lf 44535120453701)) (node (lf 8523735147) (lf 846773495559323696) (lf 8523735147) (lf 8523735147))) (node (node (lf 10268893321) (lf 126456924602470) (lf 10268893321) (lf 10268893321)) (node (lf 864788446912512144) (lf 9372081032898448162936) (lf 864788446912512144) (lf 864788446912512144)) (node (lf 14832804051) (lf 8191246156226359771144) (lf 14832804051) (lf 14832804051)) (node (lf 1040503) (lf 999907977518104646) (lf 1040503) (lf 1040503))) (node (node (lf 8117414157133615939724) (lf 1135014320964337722) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 16711622809) (lf 806241100657721370) (lf 16711622809) (lf 16711622809)) (node (lf 53332555817045) (lf 1071933684510752780) (lf 53332555817045) (lf 53332555817045)) (lf 8658067553))) (node (node (node (lf 13221798021) (lf 3178813) (lf 13221798021) (lf 13221798021)) (node (lf 125906229436549) (lf 1144037460319125600) (lf 125906229436549) (lf 125906229436549)) (node (lf 35738221944865) (lf 135802303152188) (lf 35738221944865) (lf 35738221944865)) (node (lf 15369789637) (lf 990879885126402080) (lf 15369789637) (lf 15369789637))) (node (node (lf 97316510998665) (lf 3408231) (lf 97316510998665) (lf 97316510998665)) (node (lf 12684992677) (lf 8265042151815214858270) (lf 12684992677) (lf 12684992677)) (node (lf 876635) (lf 6936669400828223897608) (lf 876635) (lf 876635)) (node (lf 1144045712428351662) (lf 8191345257408394657840) (lf 1144045712428351662) (lf 1144045712428351662))) (node (node (lf 32437673631771) (lf 1008913529384468508) (lf 32437673631771) (lf 32437673631771)) (node (lf 103916265447589) (lf 806241099449761800) (lf 103916265447589) (lf 103916265447589)) (node (lf 14967038151) (lf 693631313797922828) (lf 14967038151) (lf 14967038151)) (lf 8389615675)) (node (node (lf 14966595743) (lf 1135017070347386952) (lf 14966595743) (lf 14966595743)) (node (lf 9224227824150620029082) (lf 792721503333777440) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 139103322218653) (lf 8781370839695903424538) (lf 139103322218653) (lf 139103322218653)) (lf 3227913))) (node (node (node (lf 13356032135) (lf 3162439) (lf 13356032135) (lf 13356032135)) (node (lf 11745419427) (lf 6346436651858344083484) (lf 11745419427) (lf 11745419427)) (node (lf 869299194036617376) (lf 1112511166905303108) (lf 869299194036617376) (lf 869299194036617376)) (node (lf 15504007367) (lf 792723702961012772) (lf 15504007367) (lf 15504007367))) (node (node (lf 14295670937) (lf 3539315) (lf 14295670937) (lf 14295670937)) (node (lf 16040468655) (lf 9371909854331165917228) (lf 16040468655) (lf 16040468655)) (node (lf 5436465223) (lf 8781370829800298774536) (lf 5436465223) (lf 5436465223)) (node (lf 679987) (lf 990895278289190972) (lf 679987) (lf 679987))) (node (node (lf 981886983952621714) (lf 1026927928699289640) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 1515699) (lf 135798813884424) (lf 1515699) (lf 1515699)) (node (lf 16711852233) (lf 7305649320498383061004) (lf 16711852233) (lf 16711852233)) (lf 16980599005)) (node (node (lf 53328528777241) (lf 1135032463510175844) (lf 53328528777241) (lf 53328528777241)) (node (lf 95509714830349899919622172) (lf 1112519960582537248) (lf 95509714830349899919622172) (lf 95509714830349899919622172)) (node (lf 105784551419033653416149022) (lf 846761400931418138) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (lf 3424537))) (node (node (node (lf 7379454317793767399556) (lf 3227987) (lf 7379454317793767399556) (lf 7379454317793767399556)) (node (lf 11342766245) (lf 9297942725255005323292) (lf 11342766245) (lf 11342766245)) (node (lf 8412634141899923931268) (lf 120958292295760) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 136354878750888) (lf 8781541981979301953572) (lf 136354878750888) (lf 136354878750888))) (node (node (lf 10268893319) (lf 3383707) (lf 10268893319) (lf 10268893319)) (node (lf 3288703017) (lf 9150593972437638709312) (lf 3288703017) (lf 3288703017)) (node (lf 5704933395) (lf 792708309798223880) (lf 5704933395) (lf 5704933395)) (node (lf 8389566565) (lf 999906875724660804) (lf 8389566565) (lf 8389566565))) (node (node (lf 121506840682651) (lf 1135014320159031342) (lf 121506840682651) (lf 121506840682651)) (node (lf 8120639541) (lf 76973800554508) (lf 8120639541) (lf 8120639541)) (node (lf 8255152219) (lf 8117414146134136815628) (lf 8255152219) (lf 8255152219)) (lf 140204578693311)) (node (node (lf 106113677861009) (lf 1134992877669023772) (lf 106113677861009) (lf 106113677861009)) (node (lf 139101174472861) (lf 135800692539428) (lf 139101174472861) (lf 139101174472861)) (node (lf 53332690051153) (lf 6936714450018637217824) (lf 53332690051153) (lf 53332690051153)) (lf 3326241)))) (node (node (node (node (lf 1597587) (lf 3473717) (lf 1597587) (lf 1597587)) (node (lf 55528357437477) (lf 1116991673299042356) (lf 55528357437477) (lf 55528357437477)) (node (lf 12819325087) (lf 999895880608145456) (lf 12819325087) (lf 12819325087)) (node (lf 15504023779) (lf 8781496943784004911136) (lf 15504023779) (lf 15504023779))) (node (node (lf 95668115996806) (lf 3277151) (lf 95668115996806) (lf 95668115996806)) (node (lf 12483657890) (lf 9298185919634883772444) (lf 12483657890) (lf 12483657890)) (node (lf 1477224663142137864) (lf 6051162634893771505672) (lf 1477224663142137864) (lf 1477224663142137864)) (node (lf 8523735119) (lf 8191237171017337569328) (lf 8523735119) (lf 8523735119))) (node (node (lf 10268893321) (lf 878294296514854936) (lf 10268893321) (lf 10268893321)) (node (lf 483379) (lf 135801497608240) (lf 483379) (lf 483379)) (node (lf 16443416773) (lf 999873890375827464) (lf 16443416773) (lf 16443416773)) (node (lf 2089207) (lf 120954869743696) (lf 2089207) (lf 2089207))) (node (node (lf 52229017165851) (lf 963877535526600768) (lf 52229017165851) (lf 52229017165851)) (node (lf 67624193466427) (lf 98416626106394) (lf 67624193466427) (lf 67624193466427)) (node (lf 53332555767837) (lf 990868892426141708) (lf 53332555767837) (lf 53332555767837)) (lf 8657838145))) (node (node (node (lf 4764803079) (lf 3326269) (lf 4764803079) (lf 4764803079)) (node (lf 8412526037914533249156) (lf 7084252369413516525592) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 96718788228421268288241712) (lf 999902483382517820) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (node (lf 1876165) (lf 8191345248612301635616) (lf 1876165) (lf 1876165))) (node (node (lf 1812127763) (lf 3539303) (lf 1812127763) (lf 1812127763)) (node (lf 1417357) (lf 9371846801737359360040) (lf 1417357) (lf 1417357)) (node (lf 1794253) (lf 8117261021547782684680) (lf 1794253) (lf 1794253)) (node (lf 8657707057) (lf 999895882890199088) (lf 8657707057) (lf 8657707057))) (node (node (lf 85232590831888008332066826) (lf 878307491057238046) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 16443187381) (lf 1112496869227397128) (lf 16443187381) (lf 16443187381)) (node (lf 15101255893) (lf 6051252709085342334988) (lf 15101255893) (lf 15101255893)) (lf 17114833147)) (node (node (lf 14966579355) (lf 1135023667417153620) (lf 14966579355) (lf 14966579355)) (node (lf 33539064504365) (lf 1112492472791433248) (lf 33539064504365) (lf 33539064504365)) (node (lf 8265136760400524181660) (lf 6936768489915630878746) (lf 8265136760400524181660) (lf 8265136760400524181660)) (lf 3178765))) (node (node (node (lf 1188989886728839174) (lf 3342663) (lf 1188989886728839174) (lf 1188989886728839174)) (node (lf 15503515783) (lf 7084324429206577840156) (lf 15503515783) (lf 15503515783)) (node (lf 1614019) (lf 135802840416324) (lf 1614019) (lf 1614019)) (node (lf 9076870067985174806694) (lf 8117414159328276348964) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 954848893111255172) (lf 3424633) (lf 954848893111255172) (lf 954848893111255172)) (node (lf 131404458762415) (lf 9371954891426951331886) (lf 131404458762415) (lf 131404458762415)) (node (lf 7449731143) (lf 7305649318299359805448) (lf 7449731143) (lf 7449731143)) (node (lf 2007251) (lf 8191345264005464424508) (lf 2007251) (lf 2007251))) (node (node (lf 51129505521691) (lf 783720896249823243) (lf 51129505521691) (lf 51129505521691)) (node (lf 2023609) (lf 720652914179440652) (lf 2023609) (lf 2023609)) (node (lf 15101141145) (lf 8781388846397831544844) (lf 15101141145) (lf 15101141145)) (lf 16980549821)) (node (node (lf 10625756967207516225564) (lf 1144040762276560998) (lf 10625756967207516225564) (lf 10625756967207516225564)) (node (lf 106115557187757) (lf 792723697793630244) (lf 106115557187757) (lf 106115557187757)) (node (lf 140202833862871) (lf 882790197950447642) (lf 140202833862871) (lf 140202833862871)) (lf 3162395))) (node (node (node (lf 147336437276682) (lf 3473749) (lf 147336437276682) (lf 147336437276682)) (node (lf 11879653541) (lf 8264979100320919928860) (lf 11879653541) (lf 11879653541)) (node (lf 56630687899719) (lf 135804584968272) (lf 56630687899719) (lf 56630687899719)) (node (lf 7449960547) (lf 1071946878650286116) (lf 7449960547) (lf 7449960547))) (node (node (lf 14429708439) (lf 107212853870620) (lf 14429708439) (lf 14429708439)) (node (lf 106114751783085) (lf 9372062987713613070400) (lf 106114751783085) (lf 106114751783085)) (node (lf 14430150867) (lf 8117414143935113560072) (lf 14430150867) (lf 14430150867)) (node (lf 7852564533) (lf 990899678751719492) (lf 7852564533) (lf 7852564533))) (node (node (lf 121506572230797) (lf 954870335466537012) (lf 121506572230797) (lf 121506572230797)) (node (lf 3825541145) (lf 999876089398845452) (lf 3825541145) (lf 3825541145)) (node (lf 8255135771) (lf 7305793435686459179020) (lf 8255135771) (lf 8255135771)) (lf 1148555360443547838)) (node (node (lf 7084274890716363292816) (lf 1144001176435408926) (lf 7084274890716363292816) (lf 7084274890716363292816)) (node (lf 139100905906333) (lf 98417297588260) (lf 139100905906333) (lf 139100905906333)) (node (lf 53332689952801) (lf 8117306070738196004896) (lf 53332689952801) (lf 53332689952801)) (lf 3227941))))) (node (node (node (node (node (lf 286739) (lf 3457321) (lf 286739) (lf 286739)) (node (lf 1335331) (lf 837764098355052588) (lf 1335331) (lf 1335331)) (node (lf 4362592315) (lf 1112492473865175088) (lf 4362592315) (lf 4362592315)) (node (lf 70925010214945) (lf 7305703374689027883040) (lf 70925010214945) (lf 70925010214945))) (node (node (lf 774704907479523460) (lf 3424599) (lf 774704907479523460) (lf 774704907479523460)) (node (lf 12416589993) (lf 8265006121918684200988) (lf 12416589993) (lf 12416589993)) (node (lf 98531217821735768159698950) (lf 12013535312) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 16913301708) (lf 1071946879858491428) (lf 16913301708) (lf 16913301708))) (node (node (lf 31338296188937) (lf 107214464483380) (lf 31338296188937) (lf 31338296188937)) (node (lf 106114751766697) (lf 9371954905720602493000) (lf 106114751766697) (lf 106114751766697)) (node (lf 1744981) (lf 882780299124572168) (lf 1744981) (lf 1744981)) (node (lf 16980549861) (lf 999907975236288582) (lf 16980549861) (lf 16980549861))) (node (node (lf 103914654638221) (lf 1144021519816441908) (lf 103914654638221) (lf 103914654638221)) (node (lf 12416622745) (lf 98415686975500) (lf 12416622745) (lf 12416622745)) (node (lf 14967070931) (lf 891789697402585100) (lf 14967070931) (lf 14967070931)) (lf 8658083961))) (node (node (node (lf 11074084997) (lf 3424567) (lf 11074084997) (lf 11074084997)) (node (lf 10773348927599102173218) (lf 1144019868133081152) (lf 10773348927599102173218) (lf 10773348927599102173218)) (node (lf 1581121) (lf 135801498239024) (lf 1581121) (lf 1581121)) (node (lf 55531981545509) (lf 8781532972581023940640) (lf 55531981545509) (lf 55531981545509))) (node (node (lf 9731940489) (lf 3375461) (lf 9731940489) (lf 9731940489)) (node (lf 33538393350157) (lf 7895981169550786134046) (lf 33538393350157) (lf 33538393350157)) (node (lf 13490512009) (lf 630578719991365640) (lf 13490512009) (lf 13490512009)) (node (lf 69826438324271) (lf 8191246178216592326704) (lf 69826438324271) (lf 69826438324271))) (node (node (lf 1253513) (lf 1144021517937393688) (lf 1253513) (lf 1253513)) (node (lf 1466531) (lf 1112466082901360648) (lf 1466531) (lf 1466531)) (node (lf 1761367) (lf 990866693402886152) (lf 1761367) (lf 1761367)) (node (lf 13872528070710259515448) (lf 999920072146010204) (lf 13872528070710259515448) (lf 13872528070710259515448))) (node (node (lf 10551960982613844549654) (lf 1135014321366990912) (lf 10551960982613844549654) (lf 10551960982613844549654)) (node (lf 11585104751532957909018) (lf 84670985691162) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 12839492374438441861148) (lf 6493974574551758274586) (lf 12839492374438441861148) (lf 12839492374438441861148)) (lf 3547567))) (node (node (node (lf 10134560903) (lf 3547567) (lf 10134560903) (lf 10134560903)) (node (lf 6912548903) (lf 9150422813661565763608) (lf 6912548903) (lf 6912548903)) (node (lf 106115557171361) (lf 103366106546236) (lf 106115557171361) (lf 106115557171361)) (node (lf 15369543845) (lf 1071944680835235872) (lf 15369543845) (lf 15369543845))) (node (node (lf 1728659) (lf 3457393) (lf 1728659) (lf 1728659)) (node (lf 11611185293) (lf 7822284272944942678060) (lf 11611185293) (lf 11611185293)) (node (lf 14832738501) (lf 6493974564656153624584) (lf 14832738501) (lf 14832738501)) (node (lf 958547) (lf 8191237177614407335996) (lf 958547) (lf 958547))) (node (node (lf 120409073885339) (lf 1135014319085289502) (lf 120409073885339) (lf 120409073885339)) (node (lf 466967) (lf 74774777298952) (lf 466967) (lf 466967)) (node (lf 15101255833) (lf 720652911562194956) (lf 15101255833) (lf 15101255833)) (lf 16846119099)) (node (node (lf 18144022470681) (lf 1144031966183538774) (lf 18144022470681) (lf 18144022470681)) (node (lf 68723570860061) (lf 98417028759584) (lf 68723570860061) (lf 68723570860061)) (node (lf 1826911) (lf 8781442897289941483546) (lf 1826911) (lf 1826911)) (lf 3326221))) (node (node (node (lf 110512261177481) (lf 3342667) (lf 110512261177481) (lf 110512261177481)) (node (lf 26940786647049) (lf 8486276978811053899804) (lf 26940786647049) (lf 26940786647049)) (node (lf 55531042054213) (lf 1112510067527876678) (lf 55531042054213) (lf 55531042054213)) (node (lf 16711999657) (lf 8117450188125295378468) (lf 16711999657) (lf 16711999657))) (node (node (lf 1237015) (lf 3187075) (lf 1237015) (lf 1237015)) (node (lf 1958063) (lf 8265006138411358617658) (lf 1958063) (lf 1958063)) (node (lf 16040845519) (lf 738665114269679624) (lf 16040845519) (lf 16040845519)) (node (lf 2056371) (lf 1071960073998024764) (lf 2056371) (lf 2056371))) (node (node (lf 51129505521677) (lf 1026927928967725100) (lf 51129505521677) (lf 51129505521677)) (node (lf 1564823) (lf 1112485874379390988) (lf 1564823) (lf 1564823)) (node (lf 1117015867253227672) (lf 792710505600253964) (lf 1117015867253227672) (lf 1117015867253227672)) (lf 70927023824959)) (node (node (lf 106113677910161) (lf 810731505474502680) (lf 106113677910161) (lf 106113677910161)) (node (lf 139100906021045) (lf 1112492473059868708) (lf 139100906021045) (lf 139100906021045)) (node (lf 9371954918371161194702) (lf 1071941381092147226) (lf 9371954918371161194702) (lf 9371954918371161194702)) (lf 3490077)))) (node (node (node (node (lf 1204357) (lf 3440943) (lf 1204357) (lf 1204357)) (node (lf 15235063971) (lf 1116987275252531244) (lf 15235063971) (lf 15235063971)) (node (lf 8523341883) (lf 891811144321777712) (lf 8523341883) (lf 8523341883)) (node (lf 15101321377) (lf 8781442900588476366880) (lf 15101321377) (lf 15101321377))) (node (node (lf 918828892453707908) (lf 3195229) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 11745468579) (lf 9371846795140289593372) (lf 11745468579) (lf 11745468579)) (node (lf 8486466154191170060422) (lf 120954869743667) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 138553767592108) (lf 8117414165925346115632) (lf 138553767592108) (lf 138553767592108))) (node (node (lf 10330428900450345598984) (lf 117660831580246) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 864788446912544936) (lf 9298276029010826690656) (lf 864788446912544936) (lf 864788446912544936)) (node (lf 14832804051) (lf 882780302345797640) (lf 14832804051) (lf 14832804051)) (node (lf 16443547829) (lf 8781641079862801956934) (lf 16443547829) (lf 16443547829))) (node (node (lf 14832345229) (lf 1008913531397734458) (lf 14832345229) (lf 14832345229)) (node (lf 16711688377) (lf 1112477079225761818) (lf 16711688377) (lf 16711688377)) (node (lf 16846119067) (lf 891789700623810572) (lf 16846119067) (lf 16846119067)) (lf 70927023611969))) (node (node (node (lf 13221601413) (lf 3391803) (lf 13221601413) (lf 13221601413)) (node (lf 125906229436579) (lf 1135023663994601556) (lf 125906229436579) (lf 125906229436579)) (node (lf 70922862583841) (lf 103359462211635) (lf 70922862583841) (lf 70922862583841)) (node (lf 1603336999258325028) (lf 8191246169420499304480) (lf 1603336999258325028) (lf 1603336999258325028))) (node (node (lf 11879456905) (lf 3506533) (lf 11879456905) (lf 11879456905)) (node (lf 12685025453) (lf 7379562407478526738462) (lf 12685025453) (lf 12685025453)) (node (lf 1646729) (lf 630578723212591112) (lf 1646729) (lf 1646729)) (node (lf 139654017630382) (lf 999895880608383024) (lf 139654017630382) (lf 139654017630382))) (node (node (lf 12416458905) (lf 878304192388087836) (lf 12416458905) (lf 12416458905)) (node (lf 93091568025198314593337380) (lf 720650710592782344) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 12618104422856248573974) (lf 5903651734897633214476) (lf 12618104422856248573974) (lf 12618104422856248573974)) (lf 2039993)) (node (node (lf 10805829783) (lf 1026930679290298440) (lf 10805829783) (lf 10805829783)) (node (lf 138001394393243) (lf 1112479278651703328) (lf 138001394393243) (lf 138001394393243)) (node (lf 139103053766813) (lf 720660608143589402) (lf 139103053766813) (lf 139103053766813)) (lf 3490055))) (node (node (node (lf 1368199) (lf 3260741) (lf 1368199) (lf 1368199)) (node (lf 6912598055) (lf 7895918118056491204636) (lf 6912598055) (lf 6912598055)) (node (lf 869299194305118384) (lf 107764152664132) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 13208400242012121219110) (lf 792723699739787300) (lf 13208400242012121219110) (lf 13208400242012121219110))) (node (node (lf 14295474323) (lf 3424627) (lf 14295474323) (lf 14295474323)) (node (lf 11879702695) (lf 9371810775139363586092) (lf 11879702695) (lf 11879702695)) (node (lf 14832738445) (lf 720650712538939400) (lf 14832738445) (lf 14832738445)) (node (lf 1007667) (lf 8191246184813662093372) (lf 1007667) (lf 1007667))) (node (node (lf 981871590655615122) (lf 878304193193394216) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 516119) (lf 1112519958971924488) (lf 516119) (lf 516119)) (node (lf 15101239497) (lf 720652914783420428) (lf 15101239497) (lf 15101239497)) (lf 70926889361469)) (node (node (lf 53328528793625) (lf 1135030264486920288) (lf 53328528793625) (lf 53328528793625)) (node (lf 95507501207548606221221916) (lf 1071944679626792992) (lf 95507501207548606221221916) (lf 95507501207548606221221916)) (node (lf 69825498701855) (lf 8117414153830718210074) (lf 69825498701855) (lf 69825498701855)) (lf 3522835))) (node (node (node (lf 7379454313395251101828) (lf 3260753) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 10920724715757726105608) (lf 6641611578635998052380) (lf 10920724715757726105608) (lf 10920724715757726105608)) (node (lf 125908377247941) (lf 108860242059334) (lf 125908377247941) (lf 125908377247941)) (node (lf 15369576617) (lf 891802891542118436) (lf 15369576617) (lf 15369576617))) (node (node (lf 5838659603) (lf 3416479) (lf 5838659603) (lf 5838659603)) (node (lf 26941189365801) (lf 9298059838636526469184) (lf 26941189365801) (lf 26941189365801)) (node (lf 6510223433) (lf 792708306576998408) (lf 6510223433) (lf 6510223433)) (node (lf 8121131109) (lf 8781541999571487998020) (lf 8121131109) (lf 8121131109))) (node (node (lf 10805813403) (lf 878307492130979886) (lf 10805813403) (lf 10805813403)) (node (lf 4362543157) (lf 1112497969007476748) (lf 4362543157) (lf 4362543157)) (node (lf 1794139) (lf 792710508821479436) (lf 1794139) (lf 1794139)) (lf 115457138711704186634616894)) (node (node (lf 106113677893777) (lf 954848892573876252) (lf 106113677893777) (lf 106113677893777)) (node (lf 139101174472885) (lf 90165322604580) (lf 139101174472885) (lf 139101174472885)) (node (lf 9371954918370892693662) (lf 990876589007536154) (lf 9371954918370892693662) (lf 9371954918370892693662)) (lf 3178785)))) (node (node (node (node (lf 1335431) (lf 3309873) (lf 1335431) (lf 1335431)) (node (lf 55528088969251) (lf 900818891184865332) (lf 55528088969251) (lf 55528088969251)) (node (lf 12953575583) (lf 135801497845808) (lf 12953575583) (lf 12953575583)) (node (lf 7181475939) (lf 846764696245076000) (lf 7181475939) (lf 7181475939))) (node (node (lf 13892968593) (lf 3342685) (lf 13892968593) (lf 13892968593)) (node (lf 102266259734690) (lf 9150593952646429409308) (lf 102266259734690) (lf 102266259734690)) (node (lf 40136939708425) (lf 135805658988654) (lf 40136939708425) (lf 40136939708425)) (node (lf 7449960495) (lf 7305793455477668479024) (lf 7449960495) (lf 7449960495))) (node (node (lf 1253527) (lf 136352529252472) (lf 1253527) (lf 1253527)) (node (lf 864788446778294416) (lf 135798813253640) (lf 864788446778294416) (lf 864788446778294416)) (node (lf 14832804037) (lf 8781541966586139164680) (lf 14832804037) (lf 14832804037)) (node (lf 974951) (lf 1071965571556163654) (lf 974951) (lf 974951))) (node (node (lf 1302559) (lf 1144021520219095098) (lf 1302559) (lf 1302559)) (node (lf 9150449853405299277976) (lf 846761396367941658) (lf 9150449853405299277976) (lf 9150449853405299277976)) (node (lf 68725718605909) (lf 76974404534284) (lf 68725718605909) (lf 68725718605909)) (lf 8658067521))) (node (node (node (lf 1105927) (lf 3195197) (lf 1105927) (lf 1105927)) (node (lf 6641602578041397330052) (lf 1144050654458658936) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 70922862567473) (lf 990895278289027123) (lf 70922862567473) (lf 70922862567473)) (node (lf 15369789605) (lf 999887084515360800) (lf 15369789605) (lf 15369789605))) (node (node (lf 97317584773257) (lf 3424615) (lf 97317584773257) (lf 97317584773257)) (node (lf 11611185293) (lf 9371846796239801221150) (lf 11611185293) (lf 11611185293)) (node (lf 12175328519692063621130) (lf 7231817306008113594376) (lf 12175328519692063621130) (lf 12175328519692063621130)) (node (lf 8657952849) (lf 8781641067768174051376) (lf 8657952849) (lf 8657952849))) (node (node (lf 50029725442067) (lf 1026927927893983260) (lf 50029725442067) (lf 50029725442067)) (node (lf 12685090997) (lf 846751500763291656) (lf 12685090997) (lf 12685090997)) (node (lf 14967038103) (lf 8117261023746805940236) (lf 14967038103) (lf 14967038103)) (lf 8523833451)) (node (node (lf 122608365609119) (lf 1144024269602144328) (lf 122608365609119) (lf 122608365609119)) (node (lf 1548349) (lf 1112485875721568288) (lf 1548349) (lf 1548349)) (node (lf 139103053717661) (lf 720660611364814874) (lf 139103053717661) (lf 139103053717661)) (lf 3260681))) (node (node (node (lf 1122313) (lf 3211591) (lf 1122313) (lf 1122313)) (node (lf 15503515811) (lf 6862945485923151052828) (lf 15503515811) (lf 15503515811)) (node (lf 869298094524989600) (lf 1071964475467087940) (lf 869298094524989600) (lf 869298094524989600)) (node (lf 16040911047) (lf 7231970443788607258660) (lf 16040911047) (lf 16040911047))) (node (node (lf 12147990661) (lf 3252619) (lf 12147990661) (lf 12147990661)) (node (lf 11879702695) (lf 9371954890327439704108) (lf 11879702695) (lf 11879702695)) (node (lf 6376005711) (lf 720650715760164872) (lf 6376005711) (lf 6376005711)) (node (lf 111830139851395718072385586) (lf 999902477678149692) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 1286173) (lf 1116999921246863400) (lf 1286173) (lf 1286173)) (node (lf 1564857) (lf 1112473779751305228) (lf 1564857) (lf 1564857)) (node (lf 14295834777) (lf 738667310071709708) (lf 14295834777) (lf 14295834777)) (lf 16980598973)) (node (node (lf 53330676293657) (lf 1144039662764933220) (lf 53330676293657) (lf 53330676293657)) (node (lf 95509714816837451367415836) (lf 87969520574496) (lf 95509714816837451367415836) (lf 95509714816837451367415836)) (node (lf 105785658228184424664121374) (lf 7305793443383040573466) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (lf 3473689))) (node (node (node (lf 106507) (lf 3375445) (lf 106507) (lf 106507)) (node (lf 97318121824393) (lf 9371729701549977747484) (lf 97318121824393) (lf 97318121824393)) (node (lf 8412670170696942895236) (lf 135804450734160) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 126459139653800) (lf 891802894763343908) (lf 126459139653800) (lf 126459139653800))) (node (node (lf 10671546515) (lf 3441023) (lf 10671546515) (lf 10671546515)) (node (lf 4362477613) (lf 9298167925027583557696) (lf 4362477613) (lf 4362477613)) (node (lf 6107619411) (lf 7231970428395444469768) (lf 6107619411) (lf 6107619411)) (node (lf 8389566549) (lf 1071964470836330564) (lf 8389566549) (lf 8389566549))) (node (node (lf 10537361549) (lf 1144021519413788718) (lf 10537361549) (lf 10537361549)) (node (lf 4362543145) (lf 135799081926668) (lf 4362543145) (lf 4362543145)) (node (lf 6241869851) (lf 8191201122429109239820) (lf 6241869851) (lf 6241869851)) (lf 140203773386943)) (node (node (lf 123705863905425) (lf 774706006990356510) (lf 123705863905425) (lf 123705863905425)) (node (lf 103915996946589) (lf 990882084149420068) (lf 103915996946589) (lf 103915996946589)) (node (lf 70925010329693) (lf 7231862355198526914592) (lf 70925010329693) (lf 70925010329693)) (lf 3457315)))) (node (node (node (node (lf 1597603) (lf 3506485) (lf 1597603) (lf 1597603)) (node (lf 55528894308389) (lf 1144013271063314484) (lf 55528894308389) (lf 55528894308389)) (node (lf 17114325179) (lf 999897535378866224) (lf 17114325179) (lf 17114325179)) (node (lf 15369789603) (lf 846764699466301472) (lf 15369789603) (lf 15369789603))) (node (node (lf 113260302041222) (lf 3318163) (lf 113260302041222) (lf 113260302041222)) (node (lf 12483674274) (lf 9298275991627431346204) (lf 12483674274) (lf 12483674274)) (node (lf 13490512069) (lf 6493884492663606050824) (lf 13490512069) (lf 13490512069)) (node (lf 8523735087) (lf 8781532981377116962864) (lf 8523735087) (lf 8523735087))) (node (node (lf 10805780617) (lf 878307490654584856) (lf 10805780617) (lf 10805780617)) (node (lf 417827) (lf 135802974158899) (lf 417827) (lf 417827)) (node (lf 1745093) (lf 1071931485487497224) (lf 1745093) (lf 1745093)) (node (lf 2023655) (lf 1071978764487606352) (lf 2023655) (lf 2023655))) (node (node (lf 52229017165847) (lf 1008913531800387648) (lf 52229017165847) (lf 52229017165847)) (node (lf 67624059232283) (lf 135800021450778) (lf 67624059232283) (lf 67624059232283)) (node (lf 68725987057693) (lf 8781650055176219508748) (lf 68725987057693) (lf 68725987057693)) (lf 116061638510497148659564608))) (node (node (node (lf 4764917767) (lf 3350935) (lf 4764917767) (lf 4764917767)) (node (lf 8412526040113556504708) (lf 7379400274593406222360) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 106115691421873) (lf 1112511166368432188) (lf 106115691421873) (lf 106115691421873)) (node (lf 1876133) (lf 8781641058972081029152) (lf 1876133) (lf 1876133))) (node (node (lf 5570256915) (lf 3441003) (lf 5570256915) (lf 5570256915)) (node (lf 11879686309) (lf 9371954888128416448552) (lf 11879686309) (lf 11879686309)) (node (lf 1695939) (lf 8191047997842755108872) (lf 1695939) (lf 1695939)) (node (lf 202318730346544) (lf 1071953476928258096) (lf 202318730346544) (lf 202318730346544))) (node (node (lf 85232590957989897477251082) (lf 900827138461597726) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 12685058213) (lf 891811141637423112) (lf 12685058213) (lf 12685058213)) (node (lf 14430150857) (lf 6493974566855176880140) (lf 14430150857) (lf 14430150857)) (lf 16980599003)) (node (node (lf 14966579351) (lf 1144030866671910996) (lf 14966579351) (lf 14966579351)) (node (lf 33539064504349) (lf 882803943993278496) (lf 33539064504349) (lf 33539064504349)) (node (lf 9298167940976811344028) (lf 7231916395095520575514) (lf 9298167940976811344028) (lf 9298167940976811344028)) (lf 3195149))) (node (node (node (lf 1188989886728962057) (lf 3490121) (lf 1188989886728962057) (lf 1188989886728962057)) (node (lf 8486285992611741450374) (lf 7379472334386467536924) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 1630403) (lf 108863664291910) (lf 1630403) (lf 1630403)) (node (lf 16711999717) (lf 8191201135623248773156) (lf 16711999717) (lf 16711999717))) (node (node (lf 954862087519273106) (lf 3449251) (lf 954862087519273106) (lf 954862087519273106)) (node (lf 16040468655) (lf 8265006135112823734324) (lf 16040468655) (lf 16040468655)) (node (lf 7449862223) (lf 738665111048454152) (lf 7449862223) (lf 7449862223)) (node (lf 2007219) (lf 8781641074365243818044) (lf 2007219) (lf 2007219))) (node (node (lf 33537051025421) (lf 878297596391964716) (lf 33537051025421) (lf 33537051025421)) (node (lf 1564851) (lf 1112477078286237708) (lf 1564851) (lf 1564851)) (node (lf 16711950489) (lf 738667313292935180) (lf 16711950489) (lf 16711950489)) (lf 139104664395965)) (node (node (lf 10625756967207516209176) (lf 1135043458626453624) (lf 10625756967207516209176) (lf 10625756967207516209176)) (node (lf 106115557187741) (lf 806241101328810020) (lf 106115557187741) (lf 106115557187741)) (node (lf 123710025162911) (lf 891797393983979546) (lf 123710025162911) (lf 123710025162911)) (lf 3195163))) (node (node (node (lf 147337511018506) (lf 3490133) (lf 147337511018506) (lf 147337511018506)) (node (lf 101716168319113) (lf 8412553052910864777244) (lf 101716168319113) (lf 101716168319113)) (node (lf 98531217821735768226848834) (lf 130849266335795) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 8255299691) (lf 90168544067620) (lf 8255299691) (lf 8255299691))) (node (node (lf 14429642887) (lf 107212988088350) (lf 14429642887) (lf 14429642887)) (node (lf 97318524526737) (lf 9372081002112122585152) (lf 97318524526737) (lf 97318524526737)) (node (lf 14698602707) (lf 8191201120230085984264) (lf 14698602707) (lf 14698602707)) (node (lf 7852433461) (lf 8781650085962545086532) (lf 7852433461) (lf 7852433461))) (node (node (lf 121508719730843) (lf 1008913530995081268) (lf 121508719730843) (lf 121508719730843)) (node (lf 8120639529) (lf 999876091076919308) (lf 8120639529) (lf 8120639529)) (node (lf 14967087323) (lf 882782498147827724) (lf 14967087323) (lf 14967087323)) (lf 1148553160883421374)) (node (node (lf 8264866511433774596240) (lf 774711504548495400) (lf 8264866511433774596240) (lf 8264866511433774596240)) (node (lf 9298023808194401697948) (lf 135800692932644) (lf 9298023808194401697948) (lf 9298023808194401697948)) (node (lf 70925010329633) (lf 8781388857392947822624) (lf 70925010329633) (lf 70925010329633)) (lf 3260709))))))
set_option maxRecDepth 524288 in
private def p33578 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x15fc3068fe2a14b13ac7b050a388ba12a47df4ff589d63fd284cc0b7095e4262850c74105394276023909ca13f192433b509d80920daa3ddc83f0f75426e22e8fbe88af05d422b5099825a01d6144807380e6003403a509785aa0a62120c28106d508e612080110471425602782e90141424e1c1838d01b542460dc836aa11f16043755045a08a136c26e8f1ea11b12bc036508b832a27aa844c28b06d54166844816520b142266a3815f1b5d20ae1a9884710551f7e47487dea10f421c0b181691b5d421e71a815b1bc541fe00d80e09b9f0dac02782e10149187633d86790c3a19726bac58b037a41fa699cdcf1a8234cc0ae8d749b9f421c0ac81671b9d421e70c81611b5142163d987bf91d21efa841c4610989420622e803508e93ce61928f389127224c460884ea0ff053c83ec015013d37ae6f58d9902c634e26f5c15f02d637aa83dc1ab200d41e63a1877ca0ef0b941b55075808a41c6012806a876b0c9420e83b49a6f41c40b2815b02d234da839c2e71e6d41c6838816b02c634ba838cd4902be36c2837c4b10e9e18142d3506d864a0ed2835c2e7053141a619580e0a09706048255067856e4196106829c916f237c45b5063867208da27ec4fd0dd540663059018a0c3169c3028eda919b233436b505f805605dc06280e2a0bb005c11d504d85ce413282dc4371c7541660ad8d34a0af1f7441a505588ba12b47df5003837a400a443c8df110d414e17386b29fab15fc7ea5051814e203a3fac83f0fe9413e21a81dca09b0a7c00b80a4a097048c0ff504988a627b2823c23d06720daa822c8cb1e12137c78348cb89b2135c7894879919621e2821c18f203541062c484c4a07f06142de503d803a131281dc10301b940e62c58150a06f084c14f501b805a406a81ac4c52067118c37550318afe1312817c2b71eed40b61068296a04305c48108088906f23a441b502b8bee169a814c32b0455409e1c5844ea04b0ce40705023824a0daa810c4bd029d407e00b829e9073230441c47c7907e1f1a80ec0170141406e15b808e8fe723043f9488f91d2223a80cc51b0b79405e00f84c4a02b3d6c2d350138afe17b2808c0a3201f0294806c0450171402e1738f76a01303c44105007818a115a802c045015a027a801c0c50b16053a800c4cf015206240444fff8e421c742f84ffd8e421c742f34ffb8382108c0524ff9841a00827fbc6570d613fd616f80a09fe706d47f4446f89521cbc2b6846f0ce53fc606e83ed01c11f8e46087e29fdf147c06e4fed86520c9c0104feb84ce088a7f4c2e701493f9e17380a0902f227c40b4fe5818a06ac0a74fe3836a17a27f0c4f1096216927efc4d1011d3f76145812500e13efe01984c71f7d3f6e26684c49e5b06bc0d9836a8bdf091c79645eb8bde13042f54f898e3a107c7c4477d8e3a1df27ecc029095611da7ebcd3f02c2382a7eac60d0b81219e43384b69fa7212c4354fd180fe13c47e7c7c7107e21ca7e6c419089d3f2e03f87c100ba1ed646b87b49087210c1984fc982ce37121d2c31d026a0e927e3c31d074923ce47a88f29f8b0d9c22a4fc383e6114a7e0cfb900fd212e474884a9f7f145c2394fbd8fba1ef27ddc07d08d23ee63e3883f10a53ede44c88e710d13ed638b8f2c9f67049c036482d91ea20b27d8c16119613ebe31986ea9f5b03c4279852c9f333e641984fab87fa1a2a7c5cf8b06613ea6096806c9f4f14d42f44fa58a1e1baa7cdc71306ea3e6a46ec12301b5220e21186b090431c4c3788f3d0e52237444147a78f4e2082198c31b06611de638e873d0ef13e8e47788789f4335146a184951a8d3e7e7cf810c91bb23d446c48079192201a422c84511be23727cfc7a511c5238640388c911c13e761bf871306361bcc10d8f9b8e520cbc7ccc81b11b53e5e28d80e29f2b1efc47487f09f271c2c3b14f91883211523eac8df0fa93e3e44488b9919222e27c5cf8b0215232e47787d28f571eac46586d69f1b3df43e84f8b90361f4a421c843103723bc40d4f898e8a1df2411c7ab10460d4a459c8f51165231e46488c69f0f1b9c1b54f85900e23243eb4f83895e04b40384b3f892a2cfa3ecc73d05821d8a3d2c7a50fb13e06192871d0e8a1baa1a1c32306853dfe09380708817102c39a83a3863a0e8a7bec8f511053dee39e877a9ef31844091818504093dde106829884bf082c12f44578b0a053a229c45706ae114a7bac5230b793dce0d68f71818a053a7b7c4190ef93db60c08f6b805602227b4c53509153d9e16384d1005a022a426c8d710993d961b2844e8a5f1c64297480f899e00ac0c78088859b0b341a9880f11be209a246c45f09193d8e04f80a100de01b407e84210722094a7b0c2d50d613d7e1c184509ebb1f0c7adc8c111253d6610986ea9eaf2144400c89f10013d5639f87629ea7161c3754f518b16131279fcf3f00ff01dc03f4f4f84ce3d3624b8f4b807a01727a4c2d301413d1e00b80111e8b0a240374f43871a11527a0c52b0dae221447788cc90ab239c42a4f3b884a1cf479d411982320daa3eec8e70fb93cfe11287c10ffb235c3fe48a3914a228a79ec4f30a553cee38e85e10ef9094e38f825306d53ce620f874507693cce37d8f329e6f13ac0524f358e3a1aac12d865c9e6718543164f31850e09e41b54f2f86de0ee421e4f2d8c2a193a392c7130e49) (ReplayFast.packedGroup 6 0x138c14250d385660a2418840d781ae02b4022812d21a612bc06b50ef8572083414190eea1c7149c2b250d3804a01b2340c733104e1a02473c4eb05ce445225ac2b321c1128601484a081af060406b41198b5216942fb875281af33ec6b980d705660ae47468e5b02323b342728051222a0b9c88c8ed8823304640ab80810f863d6c3e087b50f7a099c03b8f4f1e963b0c249845d099218f423885070a2e3b548698ed909ba12d4262856f21c512d627488e71dae12d47ee50d3a1a6438e8718686a2371d2c34351078ace19942b25101806a191c23c40d79ae64384761910701ae3b3427182e700a244527fbc4e305aa3fda06bccfb2202035c74651079ae643847618ed9220e3a3488cc6b91db5445e39f86eaa22b02840f080a481af04640ab80810f821ed47a78e5b041a035a883d107222742ec7665111883e1d143c051078232055c67d80810f8221346188c35092e11ac312868b0972441a7d7c63b1f5d443e22f845900ee128c45f8ed709be41ea412c62d113e2092886c4b90d1544060589100a21722e41a94147853602940a390daa21318f428f8470a20f02c4883828704f23cb404f80a3009a0b6c1b5510781620c5c188844303c6112c16b90ff813e01341b550e38e9616a208cc18102314376312868aa16b42d42344119986230d487f90e3008a02b40138f7705ca0b8408c90dca1ff35cc1508e5b054a3a3416980b10532005c87f809ca1c733ec6b990e31d860a840ab807d041a1ef414e87dd0732061476a80d71d9a117c028816f006237340108577220b02ec0a040d782ae01f43e087b5007a125c02e863f04c208e406b823aa20713a42f651019e5e0b7c87fc1e3062543f6288851d0dd543ee2bb8140825715c42d241198256046287cc85321ef1f1c03e50f589263ea2879c855109143c624b8f4b043a11aa877c02721db18fc11d50eb8c7e1a2a874c41b20d9433e014851f219d439e3df807ca1cb1c243b150e385424386264863d0d15437e01580e2a1bb0a0c03544a18942012c036439785020e5a86dc747076943661b590d781ee03ec01050d58c221702244c65709113d462738f50a1a715bc2b884c509ce3b5a868c51f08e53f767ee85a4a19f12ac23950cd80960082865c5350911432685a846aa18f125c23450c5825a01ca452c5770ae237344528ed6a18722342d24637841e18da860c16f1ee142fe30785e891cf13a42728ed71d9a15c447350b789820b4c051507b8ae2219a838c577027d41be32c86b0a0a7081c112504d82de23ba822c01105313fa625484709fbb17dc76d4fbb806242da7cdc7dd0aee3e6c09e4fad8ed23b6a7d3c7dd0aee05047cdc0090f9d3da608f90709ec701447f4412189c63fda089c11302420daa31bc6371e7b194c3114f2f81620b7c27580a29aeb13940288fe691f312e405248f589ca014405248ef818a0372476c4a309190a1632b848c84ef09dc142836a91d31394028809e91cf116c3e748d789c2235a46fc4eb20990826104882491af15fc7d348d5864a40d2469c0451ec5234603b8fba919f1bcc7cd48cd82d241ba465c0251fb9232638c8fac8bdf1c5c2f748bf89c23da2328c7170ca1193e38b864e88d31164234446d88b211b2235c45908d50e9e18e83a68a571c64295472b8e323cf2389c7130e551c9e38987268e531c4c394452d8e3214b23b7c7150edd1db638a876c890f116c243414380f2050a09dc0790275050603c8140827f01e409f447f88b611fa242c45b0909120e22d8482827b01e409e432d86360cb2197c31b065d0cce18d83328903116c24048ad880e3cba03ec07700f9020603b8080915705bc83d4847908e4112454c4eb20a522962748d74908f135446547af908e1eba3edc8470fb5209e46f88268f9b237c3e647ad91be1eb243dc8df115520fe46f887a907b20fc41e47f791d21fda3fdc8e90ff51f2e45287ca8f4722943d1487f914a21fa42fc8a510bd1f9e45287e684132324104489f919222b244cc8ef11991ea647787a890eb23bc476486591de22a2417c8ef105d202e477880a8fcb23bc3f240c191ea0302021c8f500851fa647a87e890c7227c47c483b913e20ea27dc8d709f5002e46b800a90b3235c42c47cf91ce1f3a3d0c8e70f41218647388988daf235436b482991a61b5a413c8cf0dad209646886d68d0322fc34044fb90ea13ea25bc865096d1fde43184b68f9f218425b435390520d4a3e6c82706a51f26412835284131fdc10440c18f9203023e5c7cd01811ebe3e780c08f531f2c06040438f52010a3d6c7ad00851e8e3d7804280171e8c00547a18f42002a7ecc45d1fb13dee38e8f7a9edf1c747b7449188be1242244c45f09111e0638e87808ef71c743bd450588c21412239c45d08e51dfe38e877e8cbb1c7c32e448f88be123a245c45f0915188e231862288e31174238447988ba11e223bc45d08ed11d622e84748a771c8429d509589d642527bbc2b91eed42f628385bca17702c4460c05109ca3d2244ec8c1113942e61568f76a16f0dac090833901b542d642587b2a167138c262508f8b06423a7dfc45f093e3efa858c3b30dd53dd62638f74a15f13847d350ad816218447bc81230a36112c0ff8f2d009e0b5c05090ab897213042de464185ae0daa31ac6350c821baa854c4c708ba145c23c50a7855a0b4c7bb4fe389d2)) (q (ReplayFast.packedGroup 6 0x234428387bd0fba164c03b8dcd032a15dc1048e5b2246085c74687a101760374006801121220b4c0528197027e0e641598296a12312e48ad42099b9a15dc2c98075032a33ec6b98e1702ce01f43e087b5007a016c081884d08d6189422c88d10a0e1ef43ee8215006244c406e80b9002a02ec104813d1db2065c275809e9eeb0134027836a91ab082c16b8021097e02922bec1bb21210306060917e89eb139422f8fda874314340cdc87f1051030676a8cfb1ae601d470b8c35099a03040ab81591b9a16140628f710a36460c2de8f7502a6170c2ae85431d861d5406e850511aa0044018809b1cb60a6489182b31d19030667d803d08b6124c6b980751c2e01dc6178c3309523b0c468807d0f7a1f043ee88550f6a21347a5805b08d60df408286fb234e189c13182170f4213d428688770f560304411857d03360e8409f51a78df63b546188c351cb6444c76c84dd0902120c43ec4f30c2a1434316889f10f93dd628d80331eea157406e4fa389e614ac2868fa31109433e26490cea34b132486851a3802e08f28d0c3b107661dea8cfc129233b045c1b550b388be42ca8cdc63d08e1466609388eea32f00947bf519582f623ba8c9c0c52311464608a836a80ab01541b5518f818a463601291898a3646228c5c0252313049c06e518788c644da8c2c5310a09460e266875b0a4a170a8c0c0b70dd545668ac86eaa2ff128c766517d9fba01f28bbc4d101c9035e0548f6c80eb035c03a84d122ee00ac0475177857a01d2072c2bd011d01d6072812d00e945ce152807e80eb03948bb80d7186230d403a8045015a01cc145827b22e545ee00d80bb018a0a7c6e683990aee05840a051798caa02de109862280eb02dc03a5177895e0392388c0db0e2203728bac741076945ce796809d22e307f48b7c415089d45b60da84e9200945ae05684eb212a3cb48025151898240128a7c0ad008a3f9e2758fe6a283146c06f5129870a0d0a892c07f1fbb3ee423548a581b60374388834289f71924358424b8e96168a08cc5851fb503966b9807701ae30c461a8cfb224a229474691291daa092c766845f09ca0144245848d0a4e195c32d86551db24424761845901ca22fc29985391dae15c426f912b1cb60a94133807f0f8a1ef43e087c310021f3c4268f5b0cfa19fc091902908da1894314811901be148437584fb02c23734062915e89f715c47ee41198ae2035c6188c2f186630d41958223000e13ec41388f1023205846e681ab018a3dc40a680a522be12f414886eb0e161a3a08cc571023140a628384672052037a895cc31006218fc15c8f77041a0a7411d841b0502094a072c0d72256396c152826700fe1f143e0812310021ed4426805d08d2001428380e5044544ae22c805109ca122c06b8c31186a048c29985392256141c29088d10dd605846e681ab0b1e3dc2895c0d7186230d406f83391e5a0dac17280a4849744a476a88a51d1a44247619123092e45041258ed8a253035c6188c35099a44a422f84e500a2123432a86111fb6423c3ad85190b8944a64528e8d01ae30c461a8ecd007a455c84d8ec32246396c31f91131db213748959129098616148a7512b89ba00f406b8c31186a1304894c6112255444e27590b78c7e4542452d11322523b5485b8ec3092e229285bc4c90c7a42da8b4c2e7053d459e312846aa2cb1fdc44d516388ba132426251618e021d8a8afc58f0766054a8aec26100b93fbe0198feea2b70acc345510989924422840c4c9210145660638504a103191c8405121854a099c8908f4aa2af133424b8ec30c7a145c2385155899a454e15f90eaa24b128c89240e58656037e072800f01bd454631b9136a29f0ae47bb820d1fb60a74172858320d9453615c823aa2970a941338fcaa2930acc14c420580a2139405888e901420b5c796844b025e08128a3c1ab0149451684784c4a25b163437551259ae633ec6188c351d9a12a4761912d228244948a1c0b11e5e0b7c84a81b3035e3cb4798844b0629450672d913f85ce3dda89ec03d0f7a1f0442a87b5109a120c7a5846b08d244ee30a82470c9e1bec89cc8b510ca18b289bc4cd0d0e44ce3ad90838eaa423c84186eaa25b3b342498ed9225a3b544528e8d2246092e22d8123007a035c6188c351cb618fc018820901b603741a085070a262344234816110a637343dd87c70356053c7a5807f0b1e098415086eb041e08ea104c45b09ba01dc6178c33017603146e681610aee234403e850b0a121ef442a87cf0f42120c33e867f04960822452c0b1114a1ef4424846b0c4a42dc25c84bd226602040b08dcd226b06ac860513385424076169901d053144c615f827d225f00c411d801b01b944b6766803d22523a3489691231cb544b661a8c3101ae18447d284cd1d9a3b6426e8493225615fc2c080310a36048c2e280dd0eb6006c061908f0c4614ec3328566a25713342e085bd0eb61d54283850f08d21bac424820f10aa188c3248482a25330d461880d721593e96266863b0c66423c2e085bd0eaa3e9285bc0b1223a22943de808102c237340d590b72181229605887dd01ae229415982d305360a641cc8017013a065c0d58dcd02c204fa893c2bf0d1544967469123854a3d3c890d08500fd447e42587b521e343c403f511d85421a2a854c2b90d1500d601a86472151446615e808a850b) (ReplayFast.packedGroup 6 0x20047bf8d731d1a0a940608025042a011403a8e17024e146c25788cb1e8e46c40708007040e0d0c80b80210e163b5c25d84c322f7182c2dd4f478182011425788cb004a049c03880751c2e30c461a80bb0186405c7d68f4721114046266868a9e8f3b5c0e0901084ef13a476b84bf018200946b98f7f008a01d470b8c31186a46cc76a8f47018a0084103821104ee3a34152807d0f8a1f0c4008f5b024e04ac28391ae9e8f35cc7bf91b31daa03040128215008a01d40ca8127095e01b44658f47012e22940408fbd22f546ce0608025236646d66e680c5231305ec8c451b389d23b5c6b98f7f0182011403a8e1721a63a34152807d0f8a1ef440087dd202e02ec00391b1804a049c28d91af895e01c407091ad84c246ae195822284ef011405782d3013a06e40dd827706d6049483a4c2f818201146174353818201146188c35037206ec1a99089020601c2844c27b211146460989190a35304c408e8faca1a702bc8694f479efe03046b982a1054a3a3416980af1e8e0a628bfc7552069430e2bb90170bf21f7486150d385a6434a8abc57f1fb5453626f87cea27b0b6c04e4641813e19040504fdd9fba0202895c46713413dfe72d90250182009c02282831efd443e17482eb06d541de106914ca04b12bc0604fad85c241da619c1bf03820daa320c4210c8104ae2fc812a985f02bc7a448d582f608260628152818335cc67d80751c2e030446a816700fa1ef4430820918663b0c24b8ecd08be139402888bf091630bc1428ed70a4e065c76c85f90ae2455a619c0c1221130be02884e500ea23a405282d301710d4e03a8e17032e06f40ed85f91dad08261a98d7300ea385c46a816700fa1f0c7ad87c1109a1ef443087c7018230bc61991091d8611a4235850b0a12189c1048ecd08be139402888bf09160a1476b85271db217e42b8910f09be169c33f85d30f561da43e5c8eb0ea508266b9835300ea385c67d80c111aa4424761816700fa1f04426846b0c4a11a428484590f6a1ef442a8077185e00f47a5820900b6098410b8133020a1e8433b87a90c92221484843539ae633ec03a8e1711aa059c03e87c1109a1ed43de885500ee30c46178c33186a396c7d68133227a3b0c22c9025001a005c01b8051009a013c76684971e9611a4235805b04c2142c2848625020a041c11e87cb06721e841b582430c321014316889f06a5409672d913d1d8633ec0609025092e3b34272848b091a14e489550259cb644f47618fad1ae601d470b88d502ce01f43e187f30f8221340608c31186a11a423585070c4a0314018917f1d9a117c27288bf0916008476b8539041617e481288e9014a02e416d8303234f0dac397867aa04b00c406281970376076c1b58103204945fe72d8d73227a3b0c22c88d500ea385c67d80311f5a03140b3807d0f822134235862508d2142428581330f6a1ef442a80c100ee30bc01e8f4b00b6098408287cb0f42081c010823b12160afc05c47cb8f961ea445788850c5a1854848422f845e00827d6ccfb11aa03048408ec31f5a0144766849704113eb606090811d8623546e685771ae633ec03a8e1702ce01f43de88611f5a125c766845f09ca22fc24582851dae149c76c85f9033a455e26f85d49f5b03048408ec311aa164c03a81951b9a35cc70b816700fa1f0c3f987c1109a1ef43ee84691266141c0188fad1dae22fc1048ecca27b03048404fad80ea385c2fc819d202e076c05d903a91ab030467d8d7300ea385c6188c351daa235476684e500a2122c24685390a663eb40ab81591b9a161428d80c51ee206ec32a865b06d604a406f833d22be1baa7d6ccfb01822354766845f00a222fc76b84e50916149c76a8d7300fa1ef414288611db23eb408c8dcca02f06742bd813c9f5b137c03a8e17033a15ec7d685d891ab3b548ab8ed500ea385c6b98c31186a426c76188d522463a34266913d02ae05646e685851ee206ec0dc8f3105a60acc1888299012a405a89ec03d08b6234403e87bd0f8221543da884d1e96016c2358261020a189437d86770c92120c242913189b63e8a46aced51ae630c461a8e5b11aa37342c2913102ae146c01880c51ee203740a980e3037606e4094834106d6013c105802108c2118c25d86eb0e82170a898c03d08b6234403e85070f821ed402d81030062465246acd73007a116c03a8e1702b2234403e87bd0f82215442691a708d50306060917e905304a481240c1818233ec2548ec3092601d470b8d7302ce116446885090a1601f43e0884d08d61ed43de88550f8e01dc6178c33007a3d2c02d8105041204cc46a8627042e1e843e587a9117620a44428575212217bc26e867f10cd4246241848509b614aa46ac493018233ec2548ec3041200f422c8d7300ea385c0b3807d0f7a218442a87c700ee23540cb81bd1dae17e426d85710bae120c89e86a310cd23566b9849319f603042548ec300ea385c72d816700fa1f043da80311e960984426846b0c4a235400b914c91ab35cc2498cfb018212a4761845900ea385c72d816700fa1f043da803d00b6040c23d8209018a2344283803101c20ce47a58261109a11ac31288d50172027c25f8ff891ab30c461a82bf11aa424411d80a5041e0b7c16d865d06d619d42a48100841301d470b8cfb1ae6059c03e87c10f6a00f402d81031e962134235862508b2))) (q (q (ReplayFast.packedGroup 6 0x49be0b390f78b4e43dc44b526d81961412935c1b511d149a622f849f117d499e7de807ca4cb3cc41b59263888a0c3a930d21701010d1e1b9810a822303c4395410982220d1c084405580a60152239c4cb08e52b2e0de8154958f2b1c2338acaa4bf15fc27085e6a04f0c34813525d82be2a1a8e9d1d300b5496e01e849700b500ee01d8822a4b31374240525780360044070507f806241fc11f48e184da23843945255841a08fa929c4f30a19494620b81c306b61142927c15900f9493602884e5091512262718488a4970e342285249843a087c1ec503da07a054a923c49f08e1491624d84f0a4870c2c22952418062038400d823c88f3131c0148478a47f055c06f523d800a088a91dc2a9010148e62678189011948de0c880dea46b1784212877e9f2f0c8c1948f96a45748ac0a050c9a19248ce24d805aa1bf0c8c19490dea46318cc847522f8e421c6c2b340f981f20082916c3270426423a915c7e30f860202914c421083a0a7a28cc519211d40963799024a44f3f0423452258982488e38f871d0d59488601880da9c2f00c406f80dd0646385a90fc00f001a040290ec1732411486e02888bea43305842bb813ca42f3d742d24f63836a3d8a80ac5770b4d17163e087bf109a21ac23484f10a0e17cc2dfc5bf097a1712128c06d00de09448c844b7a02a12da05ac023016948563b485d6a4270b4c2248312a4230af414e483d907a225a907c46911261692906c4952391482e19b80daa41312f41d58153240f006c14e5205807a1202901c16100f91c9606283ab02a502d626880b48ddf1bbc39252018e7a47fe2ee8f6e8d8f03b41b9810b0fa21f4c7be881b0a561b1c198425580423fb412a836aa3fb1cfc26251fb8066469624f91a4a3f30bac0d980a2894f129c0258284a3ef125427851f588ba131c26251f3899e06242de51f18de61ca28f7c41320d947b60f983ed08a147ae02884e501411e26385874120da0d5c20d8f7706851c9e37887890e4d47a60a283b4a3cf3edc2e951e58e7a1df2815c5712055202e13682ab101620128f1c57f09ce13123c0c4250f0147861508080a3bf1d2c34648b78d7e231445b88870c9e1b442955187a30e13122b9c03d0ae215ca8eec807103930c66188f70908b09b4422862ca3b700f422c87b310ae21ac02d848109e204142fe81d500fa23443e08fa3109a1bec2354203816206d4101484590ca2012393c727108a10f28ecc02b031e023a8ebd1d51f9e47228eac16700f9474e88c84f0a3a305bc7b951cf8e3619d28e6c00b0f81472e27481b5013d472630184f0a2331eec439510390b221b2846c4e90bd1419e2bb87f69eaf135426b84d91c2a3b447458ecf1db306d47974ed7836a440a76acf5708d501d600a8070800f001c268807481cb212c2344075800e01d40ab802b01c9025626080951ee13b360538ec389a23daa70bc0c306d501d603a80071b9b00ac8bb4cfb8a0e2ad609480dc828f11ac428885310021eec112800500b901d667d84e500a2117c76c8007031e05dc26882bd098a01d4249848b0a66164439f868c80eb001c268802b057a022c67d84e500a2117c2628147012601d470b818f1daa05dc6e68ed91dae06742fc84a30c262ad272dd1650ba933ee003802b09a2396c67d80a722313a36093908c9cb7001c268818f1daa3b0c76680751c2e3b6476b85f902ee37342bb802b092e0af404580ab1d1a419c72d8f4f0f66212c44791c788d6169c31291c58e961a3a833c00709a20af47bb863f20ce0b9434791c38e8241b2761c007236e3b0a76cced9000e470605391bf805646e626891189db33d1c76c50f39eae089280ec0ab0562407276cced91d9941863dd805c9db3001c26891b91d8633ec24b803d031e3b540bb8dcd0aee00ac03a8e17057a022c0558e8d1db2396c7a787b31096223c23586250d1e1d2c8304ed9800e0af426884e9227e3ddc8338ed901260b9479c84dd20da16243a085f10d1e149c312848121e611aa8dec1bf013d46ee2c485870c6946e600391b78056132c86851b38a72122a81dc4692076016a2b9c5750ae6125c240805b01da46ca81dc507207546d63d587caa36711a423584810906142c30a8f40a03315fc0c79018a1a312a48684c2f8a3e30ba8d8c2830479234e25288d2a313462423448d389ca012c24688d30915464e025845f094a22fa8c4c893025540961ba87269eff128c1424f4780a235ce22f84a3117d30d63a2841f0ef530c620e8152985f127c23940b5816a0d4e158808a818300bc2658517095211ca003c0751c2e35cc0608025000e055c0ac81671b9a464c76a4277824a0372003c0c1004a09dc2728d73008a30c461a80071daa01f43e187f3204a122c61788cb06a6029429c8fac985f0304022827709ca35cc0038c2f204a37344658075032a3dfc03e87bd0fba009410a81271e8d001e0608025236a09dc272800684ef35cc06080751c2e09dc0ab815902ce37348c78ed484ef09dc06080251d9a116c6b9804500ee01d470b8c31186a01f43de87c310c21fcc8d880c523123b5409384af06a6232c0528fad05ce040476c85270a6e137476b85710bf2174c34a87cea31303140608025231146c67bf8d7300ea30bc03e87bd0fba03040128215008a37340038195024e12bc4658f479e8e2292003cd73185e01f43de87dd0f8a) (ReplayFast.packedGroup 6 0x812104cee10ec6480c39f874104123752102d3011d9618dc435884b24f2141c3df807d02ae000470f812301be227c7698c4b188e13342de85850f12081474a91732506398a463c0cd004116b62d684c4913f4c04765863710d6212c235862524f2141c3df807f054201f40ab886d0f6a00f48788f4b261648ca31bc0011c3e18dc01b803d1da6227c85d8e94913f1aec7bf8ee68faf447403f46378002387c31b84d309ae135426c8ee51da63d8c7734637989231149808ecb00023dcc8198dd50fae3b8431284cd0c6e141c88e92268c6f312462293011d9600047b990331baa1f5c77084cd1c3e061427885f30c4a312c62385bf0b7a1d6c847928d054201fc3e090ad0f6a3a5402e86bb04ce3b9c31b8e628faf01dc22c920302c215dc3de87c111a21f743e787b50df6142430b923300ba4ac41be810b0fa21f5c3d5889f118e19fc31682670d7d40ce0008e1f02de400c4558ee51dc23f8626b85f509e13dce9808ecb08d6214c3dd805d0f8e01fc8be81570002387c6258c471ee63b9426b84f10bea0bd477090ad1d293dce9808ecb08d6214c3e3917d02ae000470f8fe11dc2480c97f8dd5097a3dca7f0d3011d96432423588530f8e01fc081917d02ae000470f8c4b188e183427481b503fe02c474a86bb054a3b9c85b8e6280034c0476580011af6001c24d8fe108d645f4426815702ce05644368ee11baa4bdc2c28f71037a3b927f0d3011d96001c24d80011af640cc97b92fb1dca3b9c26c91c909e23b842f984cd0a3615fc2de815700fa1efc8ed8fe0a0674c047658007093600046bd90330c4a21ac43687bf10961ed403e807f24f248cc02e815705420874283930b820609848978e62a5f740cc9808ecb000e126c98591c925f613c2983c5350946122297dd3011d96001c24d80011af64bec91981d500fa1efc8ed9306a6171354983ced3260b01447bf5033a6023b2c003849b006e00f4769845f09ca40cc0008d7b00fa47540ac8ee10232375297dc7b30f6a1efc436807d02ae05646ea90031dca4bde26b92f6a0671efc43592fb0bfa40ca97dc4f109ae40ce6b98ee4909f15c42d3459988c240ca000cedb0b323b8426793070b323b8426793011d96213c922886b109649e428387f71baa000498247f7899e47640c7802b018a161482f80dd0b861c2c1c382b7068500069808ecb109e4914000859910d6212c93c849b08d61bec434886108b23114624857b033a1fdc2ea91b58bae185c27987370741213e2cc8ee1099e134c26b84d51dca40c47694599838a180c427815702ba37542cc84d725f51666062884f02ae00ac2c993011d96126c22c924510d621a4436800110961ed493c846b2076141c28585090b42166401b803d01ba417c3e78ed30252400c3098617188a31247bf84a31dce2c14940821525a1213e01593011d96126c22c8c451892213c2858509261a21ac434886d111e212c42a87b508d64c2c00091b50ae215dc2b98ee51baa3b4c6b98177018a4c3e01b903aa36b169c3e786170e6646d2000c86d0f6a21ac425802b26023b2c24d8079000237540bb80c5207547168e285a6a61b13c4985c4d709aa3b947f0cf471da5213e24d9279109e21347ad886d1fc14c260bb9002a60f17f4982d0191dc949a60289268a607116c2b884db0f9d4c0631e851f25f94bfe06b8d7b00fa05846ea91d18b16474297ec4c91fd14bee8018ee4a5f3141c264849f233544062649100a1b70a6c052814b8296436a879d0f308d54bde2fe84f0a5eb03140aa52f38a6a1592830d06110a545362b8914ca5e301140578ff4a5df0a9404041e583ca492a976c0c502994bae29b85e8a5d31dfc7c48419080142e616a90b8a5cf1bf419852df8dfa0ef496f4d339a6e34ca972c5cd02214b8e2ce9252a5c3093c34d8fb4a5bf088419752dd81da042a96dc8c70d7d4b6602c8270a5af091413652d58df20cc2969c38325a31c2c1a14fc78e6a3f1a967c4230efd4b36312917ca597105c22852c987121c141a152c787f2170a962c08107ae20e641c87c2a5871df435652c18ec21a3295fc91100413f361c78fcca04306ac0b890210112005425c809e84a310841284fb3804a3eca1c8c39106d54af61f88452a577059c0404237804e0cd413f8236a5730a9c0b580808ebf1d7c3754aed80b2073c57652b7867e08e295ac36b1f5a0ea414b52b387560532958c0bd01d604f2392c1790e4900ee01c803aa55f0144010503188be40c2882c39922094ab6293856aa53b10dc94e52ab87220a32954c4e500a223a424581970a4e1752865c4e12195497e29a925ea54f139432052a58206077a80ec2b120394a8e022806ea437117c90d505d801a4172950c4dd24e94a7e0d98f30a53b1d3c1ea529b82d2413a94cc33f046d4a5e028828484e705e4801420b84e6082c11b52958186045407052939eba020293bc2c524ed4a4632286390dd54a3e274809e83d302940f480a0a3b713548ed528d897a1a2a945c37506654a2618e840d10554a1e3128fa502ae45f2942c3ab053540f62c783af20794a0e15c9064a50319fc4125079899a478c83c84c4a4ff18fc822c4d1058e1a2a80ec0ab05a64074822808aa03b12e480e527d89a20b24046527b82ca020293cc49b08d149de10683ab053949d601e8482a17b055c85e52738c7e1a22938c1ab11d1)) (q (ReplayFast.packedGroup 6 0x57c89a8ba0979730dc60c8bcb1dab0a9c477883900fd323e344928d0ec23b546478c731dca44d45cd4c8fa51a089c6478ee5239d482e018833f24a9473e89a8b930d7a2e9a647cc8f0d1143fe018823e9dab1d843a58ed5190a31cc5e28ee523aa059c5cd87c302f23d6c801902b18f13b563a58227191e3b540d4d1d502ce180c0d487c30936475c7ad84b10b4d3b565d886bd17ad06a6772834d068a0d2c1a4845900ee47540b386030f861efc77087f31eb621ac2d391ed0ae21eb402187ed0fa206a408681da991f1d8460c86bd191d3b2e0bc8eca991b14cc3754c7f89d206d40514c6989d202925fdc4b90d1d2d36387834284a73cb487f40fb85be13ac8528ff50d660c4418980a301f610941c58252965f4434052450f8a1e170a58cc72101fa0daa58bc71f239d29be0dc8f3091830e0c965422785a60a6400b829b044e027405083110626105c25c8287241a1a343a091ef03561142113c8c1214e0b4c86980b1044e29bc5988bef17522f8c24d84d902ca475c8be8bf715db18948084a6f85a60a6400b90a7118202c41138aed003e0a6c8698b1909b22c5c1878a6f0c4a3fac5dc8b370936475c8be8c3702ae42dc7ed8095172d29be348831b0d161a2425c84cd0e8211cc05291ef23d206f48888a6f16462ee40b58bca964705940b38c3696332f149058006962f098416990a7118202c411390d3162e18947f58b4d09362cda58bc8c109b20b4c85380b1044e0a6400b829b21a60c643458689097213343a080a5083a0ed40dc8f31162e2c64591849b23ad089e14d90d3250a04741d68c690c4a2fec1878261044e31fc5f74227863e0c6c5978227178a2e6c40081590f8a01f25fdc69106360f841ef83db0ef61a3453784cd17f531fe5988ba91722126c0ac917c98d31a443448f7b18d12cbe18f831b044e2d34400849b0f8a2cbc9278b2898d30c6c3458689099a0f9c1f48a6f17f72e9453ccb8b1dca2f2a537ca790d3e29ba5d2c16702b22e825a6c31f06363b52460c2d30532005c8698321063e116403b8ba51fea23041888b4d18fe31a4130849b007a3d2c3d087b0974b429c0588ba5191a2fec5e78c41241705949054c8d85a60a6400b829b11523cdc79c81bd1f112e961698319250a49945d28ee51fca3232932c2d3023a0a641088017053613ac91188a91e6e49940df8f88a50f198c1874ed59daa089a90ac63f17ed3f4e2358fd31fc14836169868d05360f84189520b80fa1f1441d831d06360aa47f583d7240f189486dc74b0d112bb626090da8e4f0734576437b86f61c9a7d3c0791f4d3e6e03c8f9aa3f31de497451f18dfe4b8a8f6c4d52419432624d90c8a187057486151d9870647b23d7c3210f5d1ea619087a8919f0c6c467411d857604720f2c41703c9473601292948417009c1055021815240828ccc6f32515434601990d08f130f9c3c4518f86ea47c28c2c4eb23f145ee2c39184985f00cc6174ffb89d23fea8afc4cf23b111ce1f792d2805f00bc239511d9fa611aa875c4cd21d53fae1548feb00fd44060bd918ea17b18fc5f14e9580963a52497c60d063a455c2f68f39030a24ba85bc15902be2ee2856c4e108be455a819c761026140663b0868ea00f45cc1528feb8f8a200470f4fe5899a4b027dbc5710ba93ea61d5920702993dce7db85d69ec717dc90a4e8d804a3a327acc129241523be15388ee917f117c45f4ee582c2480c7de8ee49e8b00948cc4ee785aa4a12772c321063a43ea770c321063e473403e488391061ab276dc0c525653b4e30685bc9d974824062872507561a34345915f0b1a0a743838f589d2b12948cb4e6380624a6270fc31f063608a26eac51f220135ee23490bd00f9340e22c88d0989705ec8034c49863e0c6c7f54c47863e0c6c11148ef863a0c6c0b28435079d227e01e92328c6f135424c9274895b15fc8bd41318b0a05fc2e1411d87520a6a034c0251f5100060008eda80c34644038400180c2000468180691da612548678eca815f01140568fa880e706cc84440698002340c0348e95094e18da034c0011a0602bc02280610926312c623828900d201cc76584951da604c408e92a680d300a42568f4480c3018470f80011a06426474a86bb1dce018470f8001229e340a031c50711dd01860308ee100c6227c435406380c23b8430180011a06472403484d900c63a5244fc89f1af6059c87340618002340c012806080c74bc4773406180c23a540008d03051212bc05792a280c30184435806300d31aec77380011a0613c426a84a71da5018e44f8d7b0d763b9c6248ecb1896311c2f9928725ee3b94273857f099a312c623918680c3227c6bd8c491d9600046818c4b188e1efc425807d22e601fc234846b02ae056473182a10a0e18946ea8f77041a1614062823b1ee20374030806900c60942624c00120aa340a44fc89f0002340c01191b8988b133c80c489f8002029c68146378d763b9a102c14f0982027a000c2051af6000470f820989a2035a102d3011d96081424d8eda840b081476d405fa10a017a102c89f1da64c04765863710d6212c23586250f7e01fc150807d02ae49e40008e1f040a08243088ee1240637547f28b05897a1a3a104c50702ae16fc770859d0b42128c5824205a6023b2c31b886b109649e428387bf00fa055c0008e1f0246037c38582090c22) (q (ReplayFast.packedGroup 6 0x14dc061811702011eb62fa86011c891e8e38f84908ea70b047f24751899a451236ac16702551b4e25c868c8d9f137490246c9a23a4bda1ebc4d707a315ec3e7434d8aee15c46f2434b8af6067409f434985a60a6a1a2c5a70b5612c423384f0844f0b4c94241a986520c940a941a79bfa05846d241758bfa181c79340698c4a44da021ca790352010c150807f0f8a20041a280690daa290c62482b917dd01a602182a100fe1f1441d81a900d204ec3a5831d063623bc5d383d1086e22ac5eb413b8d7a0002034c043054201fc19087bd0fba1f1441d8801035213342c9834d0d9e0d24364831d0636089c0e2806906960f5c1e784370ea223ac3f4817502760ae45998b908277050409d857b034d05d60ba8a468697089c0d48185069501a6113845900ee0c7c1908043054201fc3de87a1006e06a426681571faa0d2c0af8a471746135c2e2849300d2126c594434b844e06a42668fd500860a8403f87c5100230ec15c84d717c617146248c4709262cdc13080ad2189089e02182a100fe1f1441d81a9099a0ae411387a3200d0d160218a7903520d14159892e868b010c150807f0f8a20ec53c81a9063a0c6c4788b1f068a16141a5874b07ae42dc0b28b8a86972c6c0d4434580860a8403f87c510020ae43d68e1f06360c7c36986c906960d141a6845900ee0c843de87a10ea6119c28387bf10d620ec0d484cd063a2c6c3a587550eb60f5c43a815709e217cc2de4b1f8566304258dc043054201fc3e2880105721eb44048e1e91e30acc60048758632134c26a84c508be2c7c2cc4809899a1e8a3d6c2b317b91e8e31286868ea701fc3e0884d0f8a2004913927908da12543d18809115e09c4111862c835323c40d48a790ea631cc003920d0e9e32123a9c8751dca010c150807f0f8a20ec400831d06360ae458d87ad172e1d4c1e78b3385f2311a58dc043057221d4150807f0f7e21ac3e28801163648343a78b3316a2126c6248fe123a22fe2599c1ab200a130489a4b1b83562f8c624913522a22cda0d4c8f114f206a436acbc51daa001a0d4c2ed179606a402182a100fe1efc43587c51076200415c822718921b5458d8b368dab010c150807f0f8a20ec18e86d496372ee48f68c2d094e1aec62048f19636010c150831d063601fc3e2883b14f22ccc60c91cf180205ac478913507ae12f488d4b1b80862c6c15991ce9637010c150807f0f7e21ac03d8b1b166630445d891ed181a2e6c02b849b01723f8447481bd18392e6e22c8077063e0c843de87a10f8a200402182a1069a0d2c3d1880917360ae45ee4b9b868a0d2c1388c4696670acc0214b23832e1d942eb4b1b8566306253cc2bb0085291e2c290d49073020441c83ce94870c8418e800716860a9c8b68c7911562e6c0af857b245521de1068b928f5b1eb4772816b172d1eb661b815f17411d4e5fb8ee517211b56477929d17ad089e5f188ef175106a60b58b231771043e2c287248087089c647862514f2291c0d481c5191e189411386d5069a0d14190834b06921b2418f845900ee23c48038b1b0936125485e82a700fe1ef43e087a1109a1eb4021846d0fda1f4443b810f14861d4c2c9850c9487071409981ab0346048c5214b318b1e44b2523cfe5148d2c760228069815a01a2523cc8f0c4a291c80381a91ed21d4e3a98ee52429291e0d48c8f044e0c6458e8a47031618447d24a47844e06a47b491ce8353323c0d48625044e23c480390bd054e01fc3e2883b148d2c6e803846b10a61f1c03f86bb054e31048058be283533f940d44a799822401c31f8bee8ea718fc5c841a9991e089c3a98bcb25162f2c31292551f521f143e0883b109a11b42d088f1200e06a4523c8ef0c7e2ea20d4c1a9177123c63128c011fd618fc5ee4753991e089c1db8a47239e29e45d281a918e63b945cd41a98c4a01f43e0884d08da45f403b84591dc20d341a5849b092a1eb402188f10fa221dc03e87c30fe61b541a683450d9e1b24286810d0c0606a40ef843b0ea5291e6478625044e291c608900724ee2fba523c625044e0d341a2832106961b2418f845900ee2ccc80390e90f7a1f043d0884d006e11ac249849b092a1e8c02188e30fa21ca41a6834506320c7493b83ab250a2c6c5988bed05c20b94272848d2322043432f8a46a1d349dc5fb91d517512cce60c8bb123aa059c06281790f8245f4426849b08da2ccc283918a974f0a9c18e831b0e960f5c1e8815f086e2e9a5c9c29d21d20a62497c321063a30049328b9302be01f43de87dd027605040cb856f0af63074274892ea4cb04cc2c292649ff308fc19c8fac969706f46254875838a0d3419086cf06921b2418e831b186e0a9c03f87c50f7a20ec3ee8b4b1742057c09d814107ae0f3c2bd8437034e1d4443a87ea9697116403b831f064230dc153807f0f7a1e8401b8b4b226a031401884c31ff14a2e6088007178a475441c88ee9f5301fc03e91d5079a2ee27b4c17303563ea25a5c321063e0c6c22c807717ee0a948b987c50f7a20043d08c49044600dc5a58261015a3da28e7cb931dca306280cc4cd2031323e113928d0d121d2c6479011239e2f2c92a8c11241a001a8e7d1cf1dca49949069135172d483618e831b2419499689a8b92a4ab0c7418d8bcb03522ec45dc920d854e05ac96251cf863a0c6c61b8c19054e01fc3e2883b07ae) (ReplayFast.packedGroup 6 0x4e1e26a91f6a70b095412c836aa70733f41548ce0a6c74d8c8be480b843a202a966c4cd0d122e4496685c0a7031354922937f89aa01dc435886910da1efc42587b521e2447c235846924aa4df637d85092501090e10b8242a30742845c9515989464bca53cca791a4617ec69345c3899a460c2e1875522b14dee159868ca6f317ec7e84ed38afe0614769529382d64a4c81553778d2646129bac6010e9e0d12815c74f20554bce30792f2a6e7135431b91850d2649529b8c6071fa1427e32a87508c33189484f424384861864422536f84220a7a43cc50d10f2042a2d5c74f0b554b360ab92cca6db18948ad536ba59a456a9b4c2d102394d9e01b8f68a1b7436c1a253658c0200029b1c625099a456a7d8cfb119a14d8635b8d26a6bf037c3c4829d0036004406e4f8f9f1e4b929aec2ad05a20c429a9c4190d650b6616c9352a6b705e47b853598e3e1c6c33c535785123a529aac4e9037a027a9a9c2dd06d54d467e791d4a69f05940b38cfca69b3cc4188534b9f120a6a831cb172695411e0189063002e013482351a79e62469a9a5c23d26170c8c985534985aa1aca9a3d097002e3cda9a2c10500b54d0e16988f4a6734ce484b53418eee1aca12fc04f04bd4cfe1c78450a2cf212c8b3533d88720f6299dd33b1e16125c690533b892a126c68c533985be0a7c45482af0e8a0ed27ddc16f1f75238662f84971689080e0588c7f05b6183c0da92c52396013c274820288970dfc47042038226094c2258202a66f02c41698c7ea66b0abc84b41b7836e17a2999c3e705394cc6283815711a14cbe0c29318a65b1c74357532b866e0daa731c27d1cc54ca600d801101c53eee0628fbaa64f0ab414e53258a0e413281cc625224906b60d68173075640e2598cb3102a9165e2cb87ce9af71efc4258d7a986f05640ce8c36a64749d4990c2e709f54c7e2c2817f0b81319e6478c66a61f0054987531d9e72237a02fc26700be45ca98dc4df0ba9213e2fc884e866b0834272805111da128c32d848b0a720cd28d4c0c323514c66308851b0b7d4c5e0918611030a16fc100847301bd4ace091851b256520a60188828a62b02e47f353138afa23d2933c15924ce0e5a988c43b03bd15e633f85790f9d4ad68d580e0872f056480b4335a56a0cd4223812f0e5e0e5a986c6950ba544ee1308f68a23f21ac436911f22754c2e1c1836aa5ff0c94193829ea5f71cbc2b55021866e037a0b8c17120414bd626f83d0a5e3060406d52e989d206d405243418a420d0407046ab8d5619d2102c527032e3eda0b8c00d001e02a40d5817104094b8e3128674a5a7027c00a80db070607f219cc33901bd4b1e26c8d28a58b1c8438e85ea815f12bc05752c1815a3f9a959c18501b94a9e0918183067e037a951c8bb0f4a042a94fc88b0fb6042a8c2c03d23094a660768fa2a30b461402e50b7a4a642dc2f748ed89ca23b294ac0ed0e5546169028483113e03b48c252818cfa4a027f9c4e91fe54a2e35585ea88af06ac22b5277815a2fda932c19718950e869828e6e873f056c80b834b073e02fc1d0525588b221542b987ce9e83142c2848f40a46f1fcc40a522b88321dfa90ac05b00ba040c1309240a2f7144c8bd4e1f8a36387a41ec83d07b148367a38ea8951b05a4546520b833a15ec2eb513b807a1354435886910da212c42a87b524f211ac93a913b00b9473e35d8dfea37b35cc72151a9818a070a8bdc0c722f546163958f8f0bdd454606192b4a28b4a244454b2389d60b9c4548b23014944e67d68298841f083c31150e98342175a86ac6bb19a943162fa8cd2827f065c09f419b89e6066c92950bd8c2a44e43274899913222d42f750b790fe22ea83ec4eb244541d61fb823ca0c70c8c193823ca0870ca419180e0a0171a8c2eb4115804a045406180dca00f01148395005a1123da27f5c7650d653f560928337246d3ea60bc815280c312bc0304e63841a398a7b4c4af232d3b9601080c31f59052608a80c3020103de07b81489cc70ad47314ed5833a379213fc02704fe418a72dc2b52415387e19f92369bcb056c8274c8f89ca2d4263cc4e9037a41f40aa4c73873241c2623c577188d1fde82f8177099e16148af92c70fed31262679042988f05742d24c418a361fda61dc2eb03823cda61bc43b0bfe0772616c025024e03140bc80dc983b0244010424184ea090260cc28120b903260648154981b46a40384bf98b0a170a5fbc0451d19097e32c825e8bab06742bd85d497db03140bb80dc97c715c42fc8e5a87a301e41e84bcb8b164bd25e2c8cb1f59052620e8149038514662e085190b7d2ee60b281dc91ab161446a4ba98c0a2e9e21c81dc846b0b6c0518417062508be11a822e974b05940b58e3497474bd40ca4ba182c24a4c5cb4b9b809a46f25cbc57702c2169a5c8c4bd0d1919060278640971702c402888e9035e19025a8c71f0e42014424841518356054259bcb3702be05ac6f64b379ba6058476f42d7857e18fc13e8b1704720c8c16b4b339c3a05ac71f4b2981023ee42344b1f89b2135c7924a798bea180469542d78162443453c82d705b6094c58dc44b050e0c5a53cc0b10142028c188804d253d291e08f907481f702c416f8c7f230a13ac35980fb0dce1df2521c2c1203124be66b860119a123c666a88ef8d6e335a475c5e10bca159a43ac04d037e))))) (q (q (q (ReplayFast.packedGroup 6 0x1ef462e88550a36423c375839f0d9d143635b8d8489f30aac25a90a70f510e7e29385048557407424b82ed073e0edc27c8b2f26a225749da91db0556212c406927908d621ec41f86fb0c5a1b442864b2f892e00f426e93b716f24724435886d10961ed493c889f0a0e040c1a493a70036004492b83e520751ebe15793910536006c00882110752038c06e8337233913e61cf84651cc613e43a987ae873f125c1cf90a7165e4d444ae91db0f7e01f40b28e5d17ca2f9c4404b2f873e4edc597884d10da47b45bcc6b71b392cbe1cf93b7092e00f426e927908d6141c3128b79239221b43da82d306924e9c159801b002e004481d8195028a2cba5bccb7916f60b4c1a493a70566443400d80170022084434480a50e8247a453783b4a76f1adc16992ff17122202805c19d20150e7e24b8465007a137422d82ed000e429c27c816511a201f48be87bd0f821bec42a87b524ea017402d864d0c96041c1cf884489f32ddc27c8d569c3f125c01e805b0206387a8bfc57f0c163ff4256c57f099a146c8bd84ad0eb645fa9dac49700fe1efc8ed439f88ca1a9c1cf8b76a767181c3018d268f531ea473253a1a1a6337c5a486a6a73317b429e85f0a33706f40525157a7421f02846c58b037a4232874c03d092a21ac434886d109621543da846b0c6e01743128a778c92098433a495da6a201dc24a845b007a476c3df884b00fe43c493c846b0f621ed4314821910aa21b43d086cf25ee03be0778fa2910b12a433b4303814a0c0c04f485b87320d22428c4e922ad1f8e1cc81548f931324254919a8f53314435347818d6e343a36bc85b113a174a353d01d09f10d4e268835289f31a9c3c087e3092e1b5c6a38d9109f20b041698349274e089c1cc801b002e004469a815d0d4a21243ee90710696065c6348d928d4b11ac3b586250d470fa434444f99b22351c24b84dd000e05a41698349274e0acc1cc801b002213e409981951e721dac42488551f4e49d435186a514ed1dae23584690c4a141c344878901c513e69d382110022005c103801b06920e6415982d3000e05a401e8b7516e2125c26e845b1a6a0ecc9cc88511092214c41d885510c21eec93a86cf00b601743268107020a0984187842709f21e843b5821b07a61d3c6cb476b8d36257227cc4f90f5222143e4852b0ed617e42b890e8a7332dcc23584690c4a141c88680a523d229be55a857c8daf125c36b82c10f5e38d41698349274e089c1cc80171b5e058490187bd0f821f74426907108d623e60cb8625165d1ebe160803d092e0d249d38227003600449cc917d00fa18943e086890f6a21341f4903a8daf00f424b8007174a48ec3e087b5109a11ac31282d306924e9c159801b002e00448868689014a1d048f4903a873f125c91d87c1109a11ac31484690f7a215436784f309ba49d432587170f6a21840218077007a116c1cf805b00ba49542b986a3020a085c33f8f410f421b5c2fc87af033a175a3f1d0d3199e329c68d816711f20b041698349274e089c1cc8017197629bc3f187c323a929be1a590711a3a065c63448f9a1a6329c6678d1b02ce2d1426e847b0d22001c154923b0f8a1ef43e087c3100221347ad82d306924e9c15980170422084c32e8a6f11f2124c8be8625221a1a24052874b037a213c68e4a6f8732329c6678d1b02ce32ec0ca8f391f4e299c3518a6c91f34e9c10982110cba005c103801b05660d2416983b1076623e4312863b1e7e08a423686eb04c20cac283858d0a0a18742a6925691f3443433b8a6f01491e0635387810ea623e45e3888091f3164c003839f16e622062668497274e0acc8ad801b04261a34312863b0eaa11ac91686eb1092145428288550a4e1b3a1cfc03d092e137422d807700860594468807d22fa1ef43e086290c4e1f7442a87b524ea1b3c02d805d0e2e13cc9298105042e22047d187a1073e1eba3c0d0d3199e329c3c08753000d1e060b282a924761f1441d84cd21a60d2415983990d1a1d2c1ea84391a411a9e80e8e231afe4ecc77991d502ce1ef43e187dd1eb61a9c16082d3250a0d249d38dd907320eb400b821320e24ed40cb88f88d4f35fc71193b31de647543e18f5b0f7a059c26e800705520b4c1a482b307321e046ec81951e723e9c52d86a714d91e069d38213002e0acc1a482d30d220ecc9da84b9014a47a40de878114b61a7c53653b58566313c8ad868d0c761d2c375884f22f63bd25e5c1bd17954ece3a984cd000e0aa40b28349056649ec1cc868d0f8a1d2c41d83d508723be29d8c14503294e96169834905660c4c2098311050e4e929d7c2c1044d4eb60628fa8a75740746a6402988ba00a47f653a9898205521a4c2b30691259e0af923a87af15ec0ce815900ee137c933807d00121ef443083d70d2a175a4b0c961043e259a5cdc4e917354e9e1699148a74b3f9422853a39a9615c46a453a1909a11b29cfc6030bea352a8d4d1a9038606541ad80f311494e762b385810a7546360c8918ca737212c9c5539982b2059c6f15397969a4b44344409b8982026c0aa5351a6a247b29cac7410f1241b41f480daa63f2ebc1548bbc8ebf1d8498f47598eb21d7a0bac60302e94e4e3028f18a7230abc14c4f878dc23e1a7d8cfb102ce056465e503f899a40fa9c7c1830ec24c621fbc3f701c14e3635b8000a71711ac9c4c6250d11) (ReplayFast.packedGroup 6 0x3f84456812710d6141c06d888f02ae04aa0d4c51b115906360148c1f17661b9c1af835506c60c9402b818d183623545ca81c3033a146c22a8c250efa06a405c89fb0f1a27f20d4c18f21bd06360148c1f09ae05fc5d983231fc2475c4358b65111e1f7c4688c0302d2213c09583c10a0e0d2c82f8b94805305fc1b785f3176606a460d8029166a063460784d50932475c8e48b6510d621cc44787f511a24c246018b9502d215dc2d285a70a0e0f2495288ee831b014422f8fed176600a459a81a9183605fc1b08355005600c40198b6501722f7c1468c0902ce126c8be821f09462802014c95d031a06a460d8bb3008a00a460493511d9a2d921bdc58b18f106360d48c1b06de2ecc37386df06be0d5422a8c25232622b4607854f0a3e302424a935116ca0634601876308721d3c57741a98c160dba0bfc1a9184a0d7c1aa845506de2ecc192832307fe284c50a8a17080e10e42ae854f0ab6300c4f38a19143a05fc0e6837b0c2627e44758a1e87ff210c1af835508aa0dbc5d980b907fe182c4688c1b184a1b9c36f832318061d8c21c874f15c10ffe05c86130056063c7cb41a990862cd41b784930932303c0d480b9249a3d1c29e85c08353210c59a8499181e30941af835508aa0dbc5d98323142a10e4601817f0c264c1c35b8c2082ff182c1ff817f0351210e5108843008a00947f64a5ba19e3022510c36f0a9e22b2477c02b2085170659a8323005e302424d905f0b8122b601281272085210e191845f08ba25ec60784951811170660f8bb306be0d8c1918b9503860674556447980963eca1ffcc1f17660d7c1b18323172a070c0ce89f886df0d7c1aa8455176617045b2847911de300c52d83ff1836180c0b389f106de28cc1fe85b9864e0c9414e436f8646286c1b78325144216e43cb88ac8b731be442143ff976611e44778c03064a0c8c2dc8a6f0e9606441ff4a6f8ec228ca477cbb308f223bc52dc5b9144525768c98c0e91df2ecc21c8c248b8346fc23cc4790b8223460c6875f80560b247ef45c18b82306c5d9832706522d9405c8045005230249a88c0f08be009401045c188f217040c9851b21bd06a62c281a88b832ecc2e08c1f0bfa11e41af836316ca13343af8b95038605640ce819114a1170623c857f188a2d9405c9055232613343b08c09181e16ec2e08459092a4cc223ccbb308f216e63038c2488f3300c1af8355089a2ecc37386df064a0c8c612843915be2b9c4cf83bf077a0f045438ac915ee020c3b185b90b6e1a145b280b90b5e11e45788af3098a302423384d31fa1220664782d3214e4e9c108834911ea006c008841d235206e41b5814515691e06160827d0c7e49cc1fd82388da318ec3a8464382b23782316c35906ca11421d7c0c5075e3ea22cac70f0dd50cee79085f91e39089e19d8643047104de80e809521a604dc66790d311dd04de25a862d012a137422d86d10b2a2344150822700ee0b4c94281371c4a36ac2bb816100fa1e043de413785420b4c9428077093200f426e845b06924e9c00d820700221a94424885310aa1e843e3863700fa1adc34987cf026e36da113c8d10542126426e845b1a8625741138349274e34bc00d801100f222024aecd49274615dc1398d2e91a3126426e845b0d4e350c6a482c1044e0d249d38d2f0036004403c857711031a94424878190aa296c3e745958da218b404a895d0f02429c4408043271a01dc24c84dd08b60aa45d68dfd02d64e0403e88d122fa16543de86fb0a12299e94087ce8f03257415086d10c5a126404a84dd1a82350c6a482d306924e9c1cc801b002e00441088781032a34dc697876b109221547d38a5b8d2618da4aec6d10c5a025423d86910d4e35046a18d4905a60acc1a493a70036005c0088211042619743c081951a6e296c34d8a668f0313745af8b5b09321e04424884d10aa21b43678fe109e2149c6a585f321191e0693c846b0a0e189488680a5028a29ba368c7530c5a025436886a7214e1e04440ce13055237da3c0d31f0f020aa45dd88808f032eac44046a780ee126401e84dd08b61a9a368cb5b16be22046a146a79f9601fc3de87c10f7e21543da886b0c6e1b3c02d84f10d2603b41be87cf021613dc2e487d11efa14aa316d0a7012a2f243538dfa812b407425a80950c5a1b4486987808c5b2a8c04a84dd21a618b44ae8ca323ae34224aec095154618b485384dd21a625749a88b2505424e0c169928506924e9c7d8801b002201f4597cfb90d492c9686993b31fa12a8e368809521a61e0486980950da245542668aa3164a2cbc3a9938c965f0594154936b19b52c9626690d3164e2c9465193a722b6007c10986250c76423c3648fdb09d232aa551c0950da213744ae8aa31fa2181c3a980009547434c0b280810f7e21ac97b9363167613e4685495da1a60254368880d8d6e32ba3d4c63b24611e0624a87808da30254316d0a72741025680e84b5012913e6274917e88ef03140ca42ab895211da04ac2ab09f2126426e850d23ae02543a9839f8d6e3bf204ac4f909321374155850d23ae00f404a8ec502ca01f43de87c10f7e0b4c8538349056621543da886b1cce18dc02d84f105521a6c0e78a5b27622a8a04ac2ab099a0d249d382b3274a0c9400d801f04261a343ad8755073e055c0b281591856372c84780951fb50e7e24c807d0d6e)) (q (ReplayFast.packedGroup 6 0x141c2d14e1b80a247ac97480b891a7099c7a54523898e148a13aca1f11a502560e2809484bf09d412f4de185ce4d1a1a0c031068130c628d93168f5b180c3d64a6f991e29ba50bc0c518611ce620787388503009c50b42278502089a0a4c20d264d011e023814891db01444764a47815a291a6e8c2bf24e52f1e0148bc69b9713348c34d77a6a2476a67fc50b217930fe24f81230a3e4bca2a3c5470be130f67a380fa983b17ec00048938b9a03ea440d1d11b9503ee07d800721a604ec748461f84ce017207dc0fb0c3e35dc0558de11d211b4631986d08faf11ac44985a68c3f33fc003861f0926126c8848ec68c3f03ec440807f0c3e3b748ea92031c3637440589135018a3a4426182a51cbe00c47bb820d1839187e266888100fe0a843eb8ed31dc61a3427584cd00fe0a8461f8c3d0e0e1d542cc84c50b0a187c84747d7899a1f5c440cecd1dba220472f8007187e30f48898e5c9d9b1efc43580071d9a3b3c26a8ee5a6ca13c2766c8811cbe001c7728ec71f4e001c3e0884d08d6220472f80fb01620afc7668e1a9dcb127c8404ecd8c4a1efc43587c31eb6180c0b390da91031f0442687b519fe01ec07d8c3d1dca0a9474880b1274e0d24169801f1d9a3d2c76784e511ea47ec0a58ec71fb611a428388809d9b0a94748821d08d63b32772ccff1ef200f4767800701f63b940588fa79d221aec9828ee29dcb001c03d80fb1dca02e27bcc7c10f6a001c67f80fb00ba099c74880b11c364c047638d751d9e3b967fb8e5c9aeb296c9da4c699f4a1a2a509d1670d1503ee67f8c69000e3b4c77184cd09a2132476e8d771d8e126c07d8e91142635d47674a139dc6448c89f8e5e81f7001c7fa8a1300a20a8476780fb14b6386a762cff5009a0b7c11a934c98d333fc6f08e9118d20a848708ec7000e3b147698ee30d161a34312846b109221547728ecf1dcf18dc32490a49dcb0484271865705ba47943564ed3a71a001a762c007093643847634c699bc23a4467f800718d235dc762849b1d9b12d47634ec59d22284c0038e5da71a3b8a509c00700fe1ef442a8ff505be13ac01b805114263b3a634cde118d23a42632c4eb18c9378609d80069a970af404584c50022052c14e4c9589aa12648e94c7988760002634c02b06a531967f382e7002e006426280a302960a7a5d6c51b175930be24b937e984312542344c1f855e3b9a60dc2b520c9303e0b5923a97cf41d411d4b158f362c5257dc7870f1a1e1457d4b158f2e2c525f2c301071645ba5efd15701012ece87c846c84a705dc8bb4113813e028c006825902264b4c1294bad8b0a05ec2de4bab8daa2e6644b87c723a90ebe2c783ae972b3de40c286e708e64c625c5c6fb10d221842bd85d507a206748da424b8a0e092a5b2c0b1026d187e30f8b9296b706048bb4b3f808a4d5259ac45900ee15dc59a45238a463b4a59ac7cf0f7a480a592c4e9037a0dec14880a2964306f42f648258a0e1b5230bc6170e662092588c04518d12bce1068ee484df0cbc8ee826e91331c5c30a889895e32bc415382a51cad2bc674482a91c952bbe36986b295cf2b9c5778af50f1a2c42577c78b0f3a2bf2573c79b0f321e1c57c4ae180620cfc11f40f581e603d404f42858cae0a14339888307260152556c0a10842027a551c027234601c239cc739074529be2728b8a94b7126426a91d6949318149884a19883225762098748891b0144272848c8dcf0614091914087930c9419481ab02de0532001c00307921b9c2e08c088dcf1aec4fe8c5680071704001439b8d264a8211cc2bf04fa18fc11c4003864a28649418aa3155a1af435d8bfd0052048c5378003170d0c662518a5a8007099c014812309360714191895d1492448c02f92271f961f143de8507000a00e440087dd01be43cc111834702ae06140b783730fa21f4c40d92e70dce000c18c8b2118ca2e6401d839b21f52ab624d8029024629bc0e2832315c22d94607895d1492489c26a86a70f7a1f043df850710aa1ed4426886b01be11ac0c291851fc2306a373c6e706be2ab464a4ae18dce0d7c61286b718422ab62718657260e4b0a551cb350d7a2d4a537c323065200ac9784a5b8cae19e2524c95d00fd28861938323006208f20c3c18724f9287e193832908be4aba50cc0251431287626691e2943302bc0144a17864e0c8c31f91b0879300cc01481230791280619283291401284e26a84fb0905132e2658f6c940305cc0a648858c7a22124fec327064a45a24fdc4eb1e6e403405149f9a2fa01fc0ab85c493cf132431e868680530c9c192829f05ce00a435e86bb1929257615085b891ef0aec2dc48ef886a258a0e5c1cb039e071c54341cb9492072c51e4843864e0c94908402f8a3e00ba39dc4cb185d1b7e158915e805300a42e0c327064a14f6159829c87ff1efc42587bb21e10f2628f904286df126c59f418d9f9e491205ec57b033a17f426b83d724ce056400480bf017a01f43de87c30f7e1f7443083d10fe621ac1a585d50bae1cec0ee92f7080e1e343b6849911ee221c296417f8c261592014c029183e135c0bf836f0be62ecc0c6845f06c62cd41e48fed005600c40198b6517be302424d8fd104421b221e4c05103190d8e22f832706520094866418d981e063424c849514b62cd20c6c029183e2ecc1918329031a2cd401281a91836) (ReplayFast.packedGroup 6 0x1efc435938d25ee160a39dc4ab1d16475c26b8c3c8b0703ec50e8e928957015c0e9c0e5000e135467484970b0613c40e984ab1ac2001c6228c1d01f5160e67480e503a612ac6b0800709aa125c01e8c07180621ac434886d109621543da846908d649d4902805b0c22141c31286490a4e040c8f985670b06160439691808957074c39d849703a612ac3d987bf109601fc23582a115d912ae24b81d3030a001c26a84f10be6164c6038c030a3612ac23588530f8e01fc1508a27899a31a2255c03d092e0174130805b020613542788625144e1f0403f82a1043a12aa513c4d5092e213442c8c21240a1bec0768c1d1f451cee24b803d10d621b43df884b0f6a01fc235805d21e20614091851b0542189413084aba25e39220e9c007092e30146008e8f03a63584255849709aa03ec8e88dbd2406058439d46458d2649d20e9c0071d1e07140e9936509aa125c01e9387192a21ac434886d109621543da8469240a017428480ed06fa14a694f852a83a7071426a8497007a116c6028c011fc217d4435886910da325442588550f6a040c234846b24ea481402e85070a16142430a8529048e0df4015810b209a1f446de88b30f5601e42bc864e81cb001c26a8ce9092e00f46028c011c0603947478a5b23da180c6b0886b10d221b464a802b111e212c42a88610f6a040c082846908d649d4902857300ba141c28585090c2a2fb46de807902ba49542d387331132402c7a040e599d2380c0038497007a03946b080b91aee1efc03e924f02ae36f480188d501f63e242fe92f70002114c64a911f0ed2074c51340e58b26001c26a849708b630146008c45188203ec6de85fd0d924bdc4358b8b01c90e4615c9283041a1a2c34686450c72460c3a085990dd616342624119823236f207ac023014e022a036c4eb008a4254036806f155a03d41c84c2f85aa0a6a613c2311cbd10f6268843c984b18140574b9382d63f7258ec4eb09892a363a38b928ebf17840e144ad88fa345a250d27f1c0102be0578eb283b746ec94640af815e3a848db81da815f076c015917703b6082470884a11d72180c0578ebd261237240ae8577095a3aac8f6886b111e169c3a584d10ebe020c346475fa37e076a0dbc53509c2048c307917b094635cc8ac90cb0ad6148432a872f0dd601542c481b683b7076c2568eaa83b735bc2508eb903b602bc75e8eb326023a84763935109aa38448e88dc922da33d403e873b9a0645f459a87bd0f8221543da937724e912b60578f471d7912860578ebd184a309c27484ac887b138481841db815e3af40b38e1102c247446e440af815e3aac2508d6f03b61cec75041db894235bc75980af1d5610f475c827519ea171c10486131c2217d426b849b248a21ac4348873111e1f7c3fa81db1b9205dc3af84a3151a00020edc8610ae2076a13ac02b014e09d2250cebf19ea3acc26b843d1d7202bc75585c70942384430991d50f861efc7ad886b0daa4724249848d0926141c0938e950cce15b2250cebf19ea0094759843d1d7202bc755811f015a2c742508493185e3a8275fcebf1d4202bc8fd8eaa9d7f3acc21e8eb90bea135c24d92451fa2475c43582a11c221efc4258123240601f493c846b1b92055c0b585070c4a44d40d5800101be12f49768e5587ce1a3a0edc15d03b6213a21ec0af1d5610f47088c25184e139422f84a30a361b9c09186110ada23b4382909e9083220c83c443d9d6610f475f80af1d562104249909b1d42126c2538cf4908302bc755884109ae17f472a8dc925ee21a443085d50a4e21b43da886b10961efc0578eab087a3afc271924f1ade00ac0c784a70cae33d49878490887b10f46e48e55815e3aac2c284f490833efc750443d9d6621041ebc5fd07ad02be0578d6f087a46dc750443d9d66395475c85f5092a10f40578d6f0056136c7f0886b10d221cc44787df10c21fd41048e1122ee055c0bb884f03b6372272ac0af108335bc3fbc2bd22bd10f60578d6f0ae215ec75c8dc90a361fda207c4d10d150de60c08ec2815f02bc75941db833a0d2c2eb81db03ba103c1dd8379087a21044168738985f3f8443587bf1096480c23493251b9112ae6178fe0815f02bc67a8499007a12ac70885fd017a296c97b8c951b923ae4435886d0206031428d817b0f7e212c3da91951fde00c475090f11ca912ae0578cf5093212ac7508edd1fc23b4a76ec1230066147c8268dc910d61efc9018ed3a1463ae2255c0af19ea00f424c84db09563254278886b10d221b43df884b10aa1ed488f846b08d2120c8788f4b0c9b1bec326864b06fa2112255c1c5015e33d46128c270be617d475c86e711564cbc28d938f0e161e2481f8ed3211e1a9c75f82e7206d02be01284ab0bfa02bc70844ab808a3e9c960804509b6171c70884ab1d424d4424a91f70d923f4475c886b0c4a0a848808edd273512ae09384aa9f4f049c02285c71d7e49dc7088fa71d4212ae28f905509563f6430991970cda15b27d3d3511d720f5c8808dc89ef300f464a4ee3a2f244da76ed0191da53b1e24d8cf5092a3b1a769c00105420aa472a875510ed3b3e14f8ecd80360552763d1931d553a461758f369cbf0e149684ad586460e141b54ad384624b22554c6f31f324092553caa715a62aa42e88ad6954f2b5455385cb15552b562e685cf15a9352e2688d4a9cbb))) (q (q (ReplayFast.packedGroup 6 0x96e20683a4846724cc010422d808a02720f2c00719ee126476041b789a21a1a034c0690246114a0a4c157087a06da060c4b9097a17b2043cdeb01f501a61c3870f046612ec0668561010e0304034830104b619d2034c06906ca0de2034c37f00d20c1c14d40698bc608cc25c86b3019a1c3c25d8387010e03042b080690cea034631084a30cb9021e1bf814905621c3c2b08a2d01a208b404382ed06fe03541c38b4d068611cc36c86ed04b2079418580ab055907961c383430db2096411984b903ca028a12cc41504b24c2a158c01706fe1222156c5bf03ca152c091924b08321cec25289f109960ac41568a7d078a298a158ca9f14d629d410e844a855b17ac12984ab0b36160a142c2cf26dd08ce06a8387050a2d347f484732592034411980870e1e07942ae854b0246049c9258419082a231c12985eb0e7636847428e451a563c0447a82a91e2a35d4790428586fe0ab41bc42339ed60c2c069808e845b0dfc06881e525d9021e0438387046618fc5a64087845a055c387837f01aa0e1c191830d04fa397c1a1855d01a61b642df80870a463cc2119c70f0466158433a4233962e08b41bf825b062207d411980ab019a055c1c383231a664bb40a9857d09860972119c3870e1e1574116815701aa42ac2df92d120ba0794052422d8246055c1bf8285097a08b40668152845b08b41588d32845b0a1425d84b905fa0c1c18581570e1e03541c38a2d0b7e4b440698233045a158433a825d20c6105c05142858616055c51782851ed634cc51781570e1e03542ae85be850b055c06a8bf902ae0dfc1c38323019a3dac29182850c824c2a517c387057e4b42516c55d0e1d112e122844a942704dc66649f59a9a04dc6a246418c82054a4f8ca6114f60f1454849efa0b2001a3c9cf310cf51c3e3c9870f0e0a1c2c33d83070d111e4e0918792855b1054156902c918f231c3ca87851535231e54f879915311e4e1c388c7249610541bf83430f264d72463d24b082a0dfc1c38343060e40b2320c4c10c811e4e185902c8e7717ac12980fa8bc71c7420c930a8b071e4c793425b882a1c7c12d930a8a47105c22192ed1a65132e2658a5714b20f1452a44cb8bd637ac55383cd07862aea255c5eb04a629a454083c501f5129669b8a9d14fe0f14532425d84ae0972244c301053d11e600f829e84bb0974034443d8b42167c516437f88260de6091924a850b0a145af8b7b02d22da2142c285187205945e6428582ce05ac5de425384a60a1454985d115350a162e785cd1529094e5288a4f0b96294a117c74123dd074e0db89f10b3627ba0dbc9f5145e1674519411986fe2082072c69b217903061178b4c80d3034c463402f969603046b080691c0600bc1bc40c18182074c74580e501f6046474780070bea33a426b80691c0600bc922886b0f7e480c9388dbc823304646b080691c0600bc15e92388233030467480e501f6001c0e984d70b05039606080e51d1201a47018c071806074c0db8e8a81cb001c0348e03005e03949358f5681cb030467480691c0647446de85231d1e00bc2658d6124061efc4358c3f04a63a2a034c0e51d1601a474481d3023200bc0228fb2823301a474480e51d1612bc0e94069895201a484d8e8e81cb01a474780e51f7e3a22072c11919d212940724119805e01a47478007093612ac4078d6081cb00bc23c4069800e01a474481c5005e030467480e509363a2c255845f11d213946a58d60818300bc5fb406980d2433c6744069806646dc6b08a5b234a3a2a017c02f00d2029c6b04069800e00bc0348e8b00963dfc9c68e9280d30304744802f00d23a3c0568e0326a2001a060d0cf005f01a4747802f1ac2001c060807d0f863d6c08c8e89050a49a407d85f50ae24be42d24285805e35840038ce9018201f43df886b017207140348e8f1d163d5c129c4991dc904660178d61000e33a4060807d0f7e21ac0348e8f03a6126c7458fe11879030601780b91ac201a474781611b7a474450980fa805f001c0348e8f19d200bc74480c11d2613640e98e8b093630741048e030c0647247a3924d10d203ec293802b10c2175412940c1805e3a240e98e8b09c633a424d80691d1e30746038c03018203ec7f0886b109611ac3128657050a19da060c02f1d12074c74584d12166307427186570912178c356402f983a00ba034c1191d1201a40608d60823301a46b080a700d2358408c80a91c0504660e98e8b19d2001c0348d6109ca117c24d8459099e164c6028c01087a03ec97b86c910d6212c93c873b1b7a1614262406982324154034411999d2001c8518e8903a604642c1c49b0b063a2a034ce89000e3104745849500d131060039101232602b42538dbd01f6380c1eb8e92942700045098b4ba6023a22509c0070bf6358467480b909ae126c0e992451d1621ac27280510b061efc74792031b7a1adc8a382e71d25160e26690ad01f600042fd8fd109e20a84509886a8233136426a84d71d263a2c07d845f143901a60348e8b015a04647014069a14602b47018c0718063a2424a8b4b1b7a05642c1917d097e118c0344b4b969601ec70180b901f64bdc43587bf20a2358492791011b79307625184a91d16074c7444b8b858e08ea39dc4d70bfa2e2c97b425384a636f2255c4ab1d16001c39d8e8f0233001c22f84e50b06056408c458380fa) (ReplayFast.packedGroup 6 0xc2c209844e87970dcc37c83cb1f151bfe227916f080a2b6c122882280d32f3437f8ae3022e01a237fcbbb165a2af41b8855f160e0e3c2ac84510a9a2c041db8b030dfe0cc440f887f23e2494c547859b07ea2c325ddcb2d157a0dc42af8b07082a105c2098adb156e2ba412285590a9a2eec5808b0325ca1c648a24b2d8abe2c1c1c785590cda199c2a68b0116122c2c5818c01165a1152600c415082e2b6c55b8f8f25c12fe6186830b157a086c5684bcd83ea28aa5ded1650bad2eee07580f11496153458146ed828a10743764b8f87f2309a361c3310d86096a5c6d24314552d363368abc96970e0c1f5844c965b0c345154b2b882a104c14d42ef85de4b5a3f3c7e71f8d20ce02a84908fcf20cc3f3816c95ff3dd40524047808e401249bc37325a924b6494892d043e24da579c1f51e852b2e07592888d8f0efc3634abb803a004c06d4aad877e1bcc7cc918e8d8b0e0c1f5844e8c630aa403f45ab8032465a292c6050b55145628a8525206918be31786c50c612aa629b9088913b0dcc885450f8bea15c426b82df09d6143c2eb8197014a00dc24191031fc1143e44e850e954f133427592230b32423c58e4a9f94fe2c722e2c5c519752a4631f8e5a8b8b055c54f82af1f62059465a90a3196e2a9c3b084cd152232e426a85c500fe0a843464a91965a2cac5484aa7965a2cac24a8a9119712a7e6618b2d16561adc35e8cc1228632ca54ec33f265229a254cc0c725212a4622f84e515212a5635b80ae80e706bc03946798a0e19e2549c2bb1fc92a4615d8fdb14fe4062540c68309890fde1fb80dc94ff13043684a7d87060e2c11e4a7b803e29d62098415053d29ae52b82c909550c4652b82c5062129a61628ae094cb0dd45544a6394ae1a32530c63f0d0d29663c889a494af1d5c3ae859894ab0844170829894a30af427582e705320a6c00b801f014a052c1bf41878152061a527c4d5093247223ebc68d0d161d2c31287d6945f1d847f28687054240e2354c24f0d523ed222bc0b108ae06ac00a809c945b223c4f8d1df0b4d241630386011c311ba67ad850f90de3f82282c0ab06a5129e24c912088970b9c70d440389363f8442a93728803460c34643ad82ee37321bfc4d10989069e39a825a819703e402340c7875a306a025c2a7054a0a84225863d05da241431f8df51bf6012c0638157175e16e431d86330dd60eb43ab829b080610041c1837e818f18948be849b092a33146fc84a7239d012e2dc8625018e069c025917d09363312063c3ab0b1a032c14e8153002e055c282404b8c4a031c0d3917d0a0a12540258df8834f1ba436e8baf02ae069c2668761211e143a282c07d22fa1f042498495109a37e423685330916141c26085049267323c5e149058c7e37da463cc8d2499112e1508689120a0a9415082a72022231c700875d0e9637f45d785b908960abc0d3857721ee18046fd444b87560a74109844a920b0a8415282a72022396c463cdf50d12083487f92830e823e4a30bc6f50c2d230655681c2910f0b2c15e82988f5f1aec85e8636855f36bc15788871b4d1dae2758ec4855f0abc80e8d2e855f36bc8698cb100f60abc6d48b8f171a12d41598dab0936429c9d383491b4a006c00882131e720aa4454807f1b6a1f0409b884d1b5a11ac3b584e50c4a44dc0ca42af855e234469742af80f60abc25a8dab0ea61ebc24d807d0f824e9c1a4884d0036004435247af9b6223044438da70f5e21344368fe11b66221c6d388c10f5e212442a8d2f21a63ec42748f471b5a18dc09b82d30c921ac46da48c1910e369c697849b092a3ec49ab8dac8f5f34cc5c78b8d02ae11a428382d30f5d221e35e8db684a3094404f47ed82c215dc907476d80622bca39bc8f30e6e1eac33e876c8b67104c1f084508b5b16cc2d647eb8b6243923c1c0312591108621090d887f70fec7c9474387da230207fc1cd01d6068a07cc0ff01f11cee1f7844e8e1f03b4279852d1f1a0432376c3e923851b963bc868c8327064c93e46d981ba038419f81948d9b1d2c87b46798c4a132a321c49724e91906161910c8c4317042a345e38006313a2dfc3250652162c56545838ae217d487b454ba3aa059c3e0917d1a061ed431285072429151e0018c128a472bec58a8afe887b13a430681b5202510462fc8fb6874b01fc8428f4c870f10dc21d8bba83a7179421280fd0efa1b9429d40d3882203ac41140cd8c0218147114069870e01a406680d303a607d41b4845481a7033418280d284bb126c23540cd874a0974066806907da0fbc09180d5029210f438e8bcd192231dc3038a3114661e0c51a443d80d2074e1f583db087a074c98543a584ba0e92265cfc108d90d963a4859884bb01a41f783eb03f20e1c12e8fe517221b4c1ed836508aa0de6180829a84bb15741c381f900d24d641bc806907de0fac21f930b09560974066867884b31054182845484ab38b43218d88819b0334069c06907d60f6c14d40cd80d20fbc1f5871b019a12ac0698387082a096412a44ab89761a32252c7431ea506962fb81a4891303c42e681a50fda1fac443882f0a561b3412d4365882e10641b2444ba75a0ebc896443d84220a721d2c06907da0fbc06a85be86ff105422a437983a611521b2c5470c25074e20a811c829305240e9431189761a3a158c1f908a90ab648282f11201)) (q (ReplayFast.packedGroup 6 0x357c7a787b110aa1aec93a93211b4502ce99d80b31b2e12546c7453f803e004c31f8b8a87030d440738013003a117c1c08341015e14fc73b9173054a02b43e287c12676346440087b5244e099c02f861f0a0e040c00292b48a7f0d04057838106a2039c25d845f015a4cec2b18e7f17fe2ff4673853f0542298c197456388be0d4407380ad26760d040578463003212fc89182a51a422d545a9912509aa189435d8fd1226e34b47f98a788a7f01fc8929227074a1ef428bc6fb04ca21543d7438181ce02c41a880e70976117c1c082b9015a4cec263d0dd22490e06150832f003e0a7431f84bb003e004c72a823e86a3117477c8341015e0d4435d913f1e050d4622e80e706a202a46c2435188ba39b41a080af08be3bc477c80e7094e02b468743418162039a156c4bb0582298a073c0e7015e006425f8f4881cf12ec15680e71eda365a073c4bb1eda0ab407380191d1a32ba073c35112160ab40e280e70702357c133812312020d0447d438189763db2073c21506a2242c0e2812311f60d04480826b01cd0d4622e845f098e0d42156c45d08be145c2b182ad06a34cec77884991a1d0d3e9118c96855b145c2b1890b038a007c0098019003a4acc09188fb06822404156837d0212349c3e887db1efa239438989170ab615242aa92bf121e24342fa9294868319bc33886691226245c48a86ef07021aec46c88e311661e947da835102150ab647d890b003e004c00c801d08be2404135826701ce39dc74082ad01da042c3e887db1efa239438989170ab6155495f890d0bea1caa156c4d51216007c0098019003a243c90285430a7e215c95f890d0f7e167403e40e791f6118400e845f06820ab448b871311b2236c47188f310361e948cc92dd0216241c48780e7069e03ac19187210a7e14ec47f85990b8e23ac398876f1235158e28b82ed038a117400f80130032007422f8ef91e16348499d9123121639fc09188fb0b3e2404156856304d6245c95f87130a86238c48787a525b9167e130866f074a0a84570832e8ac723ec230845f120209ac15689170e26238c3d288a325ba042c304890f01ce171c29d42ad92020bb400f8013003a1cbc2aa866b01ba0ab45f382f922de242228bc4c7095e242a263c013003243d2244cc8b05da11841978a990621115e231845d08c2316c62e8758881b3d742d4440b86b63f121fbc4c70a2e491a1e6c17303563b6a1e3c16920550f1624d8fd28787162494843bf8e36158a197c001054e02ba183cd9d1a7605746a7424d81c20fdc964424985a6115a11bc24d0492002a118c5b721c9069e39e83f50fd5069610682b5046d03961c08f9f01c905b62c584e916410396378872881a703ac204882280d30e3c06980e500d22b6c20a82fd08a901a6072816d01a601a4525838f034a2af412282f1171a0df41f983f107ba0fac5868a8f15d22b8c49b8819103a20b440381a704da2adc20b8a2b17f211520d2c0e501a601a4525838f060e19b4333845308aa2c2458583dd07d6105c38b824f25c22ba45718ab7117a0dcc56540e582da034c0348a4b071e2b440d282310cda199c5848b0b065a2b6c97080e5116a2c3440d83ef07c22b8c574837325bd0cb620a830108a9039637a824f25c2039445a8221105e2b8c20583be846301a45258abd06fa0e3c069816d034a2b4417a8a2b04b208c456d8455015e09141968405082e104c5868ab715d21e54075831d08162c1c41885450f9a1c64581423180d2292c55e837d071e034c0b681a515a2096456d832d161a08c41778ae307da0f6c5478ae903aa102c58388310aa2151441f8b0116061bdc2d0925285df1be410d82ef065d0cb61be83ef15c6086c19682efa3ba0bba118cabd071e034c12c8adb048a2b4417a806914960df40b6823110162c221dfc3db15d108c6586838f01a6096456d81a5087e1c6c32f8b0b0d5e1a6c7238bd10f2a2e446e88633160e37fc2a8854517f22c0457191d9151e170c2d08e3e834b2cac228416d877e28ac1858ad104620edc069806914960e3c39692cb08a22adc20981c7039e2ba45478b07078a2c340b685b503490efe1db80d308a508c61db80d300d2292c1c78453259611441768ab7082a03ac56d823115c64b2410a827d157a0df4122829782163e141364231871e0edc069845108262ba41de8b8d15a106961db8453032a1344161915315a211cc1de8ae282db05ec0bb8f551745034e0348a4b071e1cb438d81c5145607bc0f381fb078e05b41db80d315d20c942098741089e1d8c1598a2681a70edc55b80eb151e0c741df83c3081a04d45718ad1171e0c2c55e916f06fa2b6c08582450fa220b406986cb074d05b61e38069149628ac0f38ab701d607ec58381ef151e07141e680010b3e2b8c23987830d822ba42068135091205b4581810b0a820df406e8abd003608c45f2829682db1f443e987e90fca06940b646c18e821e246258f928b3f01a452581c5145607bc54781e7156e0f1c1e680eb071e0c6c1b9810b0fa21f4c40d8331065a4b9c3608bf916121bfc5a643cd81d60fbc1f08ae315d20dcc08587d10fa620b440d86c2878f01a45258a2b03ce2adc07581fb160e07bc54781c5071e2c342cf83cb15c60f1c1e683db15d2103409a87e6879b0e3c51581ef151e2c341e381fb160e1e5400043c7876e0f341e38ad115d2) (q (ReplayFast.packedGroup 6 0x1cc625d866d0d151bd63ac895b0e621bd4059801f0f0e255c38d8a75065a117422785e314ad1d6639886f5065a1c7420c844f14ae0fcc2dc47318dea0cb4059835d06aa0d5c1c78a5712ae114c3c3879912b6254c30791e48deb0cb405989590f221e143ca895712b6254c1c786f51f211b2e36589588e27007c377d16f0dde113a388c2bb089d1bfe05081e701491bd60fd89008de3007c15d82988ddf104c14f46cb8f22255a361c3591ec91b0638e873d0b3118265788d711ac60a8c6a9406b8ac201aa2e1c9730f2225d2196c0b308ba12fc1968c5124461adc62c45b781663e4c964873d06110d4625d84610d160d4439e8fae819b033477986071c49168626184bb0ab2157c2dd453d89860e3c50c845089df11742778d08891312244e68791139d0cb625d832d26f514563c8893889df117422f8ef309323baa244c7950f32277a22bc9ad0f2a26d2219c9b70f0a26d2196c45d0bc60cb21d7c97f0f1e261a1a8c96d0f0e25a2196c32d003e14f2184c30906831e343cd89e0865b12ec23087411f5e456a188c78d0f2e278a184c9a90f0e2692183c0591249075e0eb8a59134d075e3cd879713bd04c63cd89cc81cf245c3c88918816712ec22e801f08c2075c0598c5b18ba0c42059c0b303ae12ec22f868b0c4a039c3e0884d267611aa073c0e7026202bc0eb84bb0d1618fc346917300fe2ff45ff8a57065d04c600f93a681cf075c07384bb003e11845c38b89062102ce22f80e70262363c0598e3321a60c246388c6d03ae10aa098c0e701661174196813100020c1c1a88d85092a434c0578453086a0d021a8c131060e434c184c32f06110c1e098800101ce02cc6a7830702be36dc0b591011c810c1e07380b31a9e0cb41a8845d1c52075c25d8432826302cc00e8131060e46347204307865a039c05981311a9e0d4422e8e2917b600a40eb84bb075e0abc0b0843282630cb405980e70052075c25d845d026236145c4849508ae367430191ed10d60ebc447884b1a760c1c2bb91c688af00748c64131803a4634196813126a21254059802903ae12ec64883af1bde0564219d0dd22f904c619680b30052117400e8c5d02620ebc6ee918d1dfa15dc30181d70976477c87b432d83ae039c05990d31c76365c057832d1916321c184842b94ae12aa184c0af03ae02cc1848000875f004c00e812702f20ebc3888598865b321c15284891cfd0c2622988ee85ff0e2c196413188ba039c6c28c5d016638a462d84c3097612fc0b3815905fe3bf46ee851508ae04c217fc45d01ce36140598e29097612fc0ab8159207a37720ebc2bb03ad0b3648a86991235075e05982cd00520a8425d846308ba004c00c84bf003a117c0eb807705fe2f5c5ec8e3317b638a41a8807f244e1ef43e087bf0a0e1ed4426886b08d6189434391371c82100c66b812701c2309c7b442ff859a075c05980e700020a8422f816501021f0c3df87f310d60bfc0578453086a242405c842b0d760c24049893d08664e1c1738f16886713bc0e7899900ca247a184c4351212006425f83088857117416681d70166039c150800102ca020417f80af08a610d448480b90f861fcc00c84bf0d763c0c1738309814a25bc0cb82f1209e2544277806713310bfe15080810f7a215422e84bf08be434c17f8ef11a1e025431b8f030c923d8217fc0810f82213422f933b08d6189404087bf10d61f0c7ad84bb05fe180c88d834485ff02cc01483091aea2d5417f430988c612fc22f8c71226e3c4217fc463097e44dc69341d78166039c166845d003212fc22f8d851a9e363c26a849505fe434c04a8caf1b463fd416f9243014a3d84359864903a618dc42b885d10b2212c3dd886d24f211ac44f938723924bdc37d810503ae3e8c4ce42ff88ba039c6c282cd08be363c24a80b31a9e00040578453086a24244cc84af01710b3615080e71b2e00040598e3b02ca02043e187f30f8221343da87bd0fba1f1440b8c871916007c0098019097e0bfc0578453086a242405c82cd09260c24052819703b2040c038828b04f615f4619829f1bd23c841cc834a86130a84009801905960bec1308c0c859b02cc15080e71b2e117477c80011c76059404087c10f6a213417f8453015e10d448482cd190e322c2618463097e11ac3128309012644dc1488ba2861302cc71d82a101ce365c0b280810f821ed442682ff015e10d448480b91332019c4a882f112dd0bfe22e8ef9190e322c22f8f0b0166130c25d8013097e007486981371a424cec791803d08d211ac02d82df0a0e189408180e10d0e372c359870b0fb10b3615080e71b2e117477c8001016638ec0b280810f821ed4642845f1e16322447e9243126210d4219842b015e0c2417f8929125609148698b651a424cec166803d2689039e07385a1058623446438c8b0976118c00f84bf0d161a34383908321421d8a2d0c2bd01ce322c25f84bb11a2000405780b31c7610d42298963054639fc64383908b3f12ec009808b01120d4c95e4563a256266a073c01301ce14140574381877a0f044b543518166117422f8e33069f12547144341895e2662073c2bd0d76039c05980290976007c23083118d161a348508fae81cf12fc1a740b381ce02a41c08b87171202cc31f8311097612fc1c840b386a20e04073845f016602b465783411b2e363c26a80af097e) (ReplayFast.packedGroup 6 0xe3c32f866b05ea0bc41a0895f1206220c8b78af300e21a621a0c23d071e1c6c0c08111065a02cc22e82f505e21ae44af8c5714ae45ba199c23d065a007c1f98333071e1bba199c32d047a0fcc361811104c21a140598463097e117c33a83410cba1acc20a916f0d8a0db424e833313ae1e1c4e9449d93061e1c4c34341822209843428b17047a0fcc19684bb08c6004c25f801d08321cf4362844f06aa0e3489990e501c108f611e82bb068108f611e83418682258c08882f5030110ce00f801321d90ebe0eb80b2847b02cc11e83af05724b240eb423d875e06041a081110166118c22f868513420bc435c86bd047a25bc10a862f114e22bc459885f0bde268c79a8309135219943c58999133e12742af8059123d0ebe1a0811112f20dc41d7868513420cce10f86fd0c5e22c43d38332875f12ec3438341134e044413080b308ba004c00c845f03ae1e544cf855f075e19ac48f85a100e20164682423d8166118c25f83232592075c18486850b6e1c7489b4181897610cc343843308ba0cb46058c090682044413084bb08c6007c00984bf0e9644cc52b8e9b1d1206044d086f105421bd4725823d0a7e0cac6b1816b07b220ec3e280808deb085410f85b712f11bc64d0826108ba007c009823b12c60874725451592c2086c10e8980830311741968c091816295c2298e89097e12ec231913308661c4c22e8e9b0e96007c009838314fa0604725443388ba0cb46058c09003e11847d784330d0a4282219c45d065a302460584611f5e117c74b8341086614542d0c9a70166075c32f87951346267c23e854513391456196811104c211742d0849308be3a5c261801300323a6424c8ceb00de01c41c68af31f222572219c0b306820cb422e83af0de2302460584611f5e12ec009801d0d1a10cc22b85151f9a15442af83f101b91bc622e832d1812302c2308faf016612ec335868d0912145619680b30976117425f840d08a64af470282c9207a358c6df81590a2a24ea206c1fb01cd0ebe4cc866b03ad0d060888261065a02cc2138341075e103437885a103ae1e5c33589b48b43117474c845d08be3a5c24c85a08de30d0425d86868b4318ac675440d868212ec343832d08ba0ebc1a084270222098405980130032075c335840d00e233ac3cb8307860e26d2206c0b30682109c0eb845d0abe16840668797139d0ebe17c811086830cb4059845d075e1034191870b0de21bd42cc873d06811bd6605843718551bc600f83f9266510360888261065a02cc22e83b9081a1a6437886f514ae302421d8bbe8deb302c21d8bc08de30984315469988ba1bc452b8c0b167a099c5f5440d822209841dc832d016611743f2840d0d323a2421d8e130c57004c00c8f82881b044413083b90e960cb405984bb08c6117425f8783086e302c72591331d36060622e8013003a048c06d80e102ae06040b785071ac636fc91d857708190ebe38d83af0646295c3c4928325910ebe009801d0c560ebc2b080e0875f18ac009801d05e60eba378cc091676099c5f446999d1233dc1338e568773007c009863f04790ebe380871b0222098419680b308ba004c00c85e314ae16643c4873d075e1e744c78699077201c4744812d0f9918ae380871b02220984059845d0026006422f85510ab2155403885e314ae16643c4873d075e1a643c789970c5626da34cc45d08be26b44c7862b87720792088c32d01661174378869902221c6c38087db0c5615442a085550bc6295c2cc87890e7a0ebc37a879d12a51bd622e84bf0cce1ab437a87ea8c5718ac3edc7010e360c8c52b85990e7a1cc43c6895a8e632b4c398462b8e361c0422e84bf0c56199c3ed87e50b321cf435687e70fd73b2435c8e888fcf117421b8e990d6e3a7a3f2cc09086e30a23edc8f714ad1bd61db83b90fb6262c4c8847d131918ae009801d0f3a254c179c55f01c1044634c86f105e602cc25d846308be1f9437a8f3508461a2c33a867323ca2e3c3cd85c713a627644c1879d0c2a1bf44e6862b1e761774453894513863df42a7811113751bd637a830901651f9637a80b306121bc43ecc6850c76118c00f84611f020a7234cc6f10dea02cc25d846112a21a6439883090e3a1cf434585b91f5d1a6637a89510166117425f845f0fb20c244d486710cce1e2c4cc86ad1346267c34c85451dde11f44ce47d98dea1bc44a88b8f12f21a144d086fd05e6118c22e845f0e3a3cd439e89a30c2a18ac43288db231e269438085e30b311bc637a80b30de21f640eb47db88ba117c74b84371d811bc637a80b30fb62542179c6f505e62544059801f25fe0a7c37887e50f121e6c4ab47e581661f6e3cb89588f131c6c25d8463097e1d04899916085e7118c00f84bf25fe0a7c37882f30e3619b43ec91370e824582179c6f1003e0a7c7bb86f50166118c23082f3134a0c2479c8f891f0246842e387891cbe1c243cc89791336267c1ba8f3b0bba24f4804899c85e71bd43ed80b306121bc400f829f065a02cc79c91a10f12130c22e879b0f3a0bcc4e68e891e7643043c147db8de2007c14f80b3097e25bc3c689771e724684358879b0cce25ca3ecc4bb0cda1a1a3e6c43b1c251e0e21b84391c091bd6196801f0dea0e2c3778783057612aa3c4c4bb097e1ac433186868f071bd41c5832d003e29ec3b7c44f07c30f843acc3f30539)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x7c00984610032007405980590e3a1cf420c8119257e01ac3cc86eb0e02245a08cc0e700b23cec47f9201121e03c420c91e50b8e1cf438e81f908c6118403586eb0e02046448b406b81ce0d5431082ed05ea113c1f9890280b3022c05981f904c2141c25f845f12360bc44888787122e157c035855b0a8a23ec142890b121e016432f86ad122a0b3425642f18f1602ca0fcc50701ce24040fc82f1123602cc0458787122e19c4336828483f32404283835103f20e2c073801f0edd07e625f83010d62198c33481f88777125c24a8cee875f118c23083230b290e8e2e8808684a30944050438d88361d2217cc735080e0eec1d1415382a601a44d3406f80d20be44f1406b80260064035806e86ef17344e34371892e35da1b6c5f309dd0d9616490188687106439d40ff881203fa158c38d05610cd638e84a486671e3458a41e383c61d0a12bc38f1f21034612b80d08623182c46b430780562fb212fc2e904bd0bc620c8f7a80d31d2c03442ef896215ca156c495270109c6647833484df013c823424588b23b82110d3590c39071e26f8578836305a45d440e7923201a6059879100d1023e0e38135055d01a60d880b305f201a41568419011e09142e1826f08a611541db836d07160e0c365898304420bbc02b833301ce0b2405c426f80d2245c12281b104b7007c17e424580d206c41228305122d091603481b101660be415684190e3a023c229845506aa091402b80e714d602e2122c069036202cc17c82ad0832023c22a838313061be422f84631e6a27641c586cb048e0e34491836d08a60edc137821b06664af41ee893913261cd449b8819105a096c4a2809301cd088603481b101660be41568419011e11541c18983071a248c1c586cb06da114c1db82f1048a09c4110880485fb0c2c14c42ad8f222782110c81b126d07e6142808a80d307e42a881b1071e1c6c04782f9011601a429e845106be10642cc87030ab618ea034c1f90ab601a20fbc51512aa2534110894a80d307e42a881b105f2022c0fb830700d218ec4df89870cda197c2a2855f12b627744e3892706e20dda0fbc1b1071e1c6c04781f71f210a16489890b08ce24320fcc0b3011e06c41c782f90de23e4438d841908a207de1768621055907ce31789b883630ebc0a9808b01661e544cf85510a8a157c2ad899b133a247c4cc846709e603b44d0866d0cbe16844a889a30a5a0df412388891172201c32886b925b1023e0a980b3011e16dc0a9808f0d86023c0a983110aa207dc24e408f8622023c0f9801d0aa2004c0fc80dc811f0c4417c84c308c212fc22f808f06ce0d7c20c841708260d9422089d1132e25242f687050a76261c4e383c11125023e0d88311071e113c00f8285053a0f7c00f808f07b50a160d88311071e113c1f886c507b506c637a80b305f21bc42218311071e0bf43bd877f03620a147c341b1898612fc0d892ea85fb0d0c17e84790deb02cc17c86f1003e30d416a91488de31e544e846ef8936344a361c1f112110c46188879101651a6634c81f303f623f234cc01f0026006400e893503de4afa335c48901650c460598153134a19ac24442f981660be4188466b83f6245a24ec013003a03721b2c4c306d2104c1b2431d83f61152188c7870f0a277a17cc76501660be41888551063a0c1c24e8985011615142ad855f138a26d4492846706e62754336865f12b20ddc4ed43078aa20c8c183449d8f0a02ca1bbc05908fa1c3a18ec78513790c463c2878b139d0c1e38d84c3002600742af87050b321d2420991d901b90be60a980b30f0a269a0a9c0b302a61d9418841d7937a119c4ea41538166109c0eb849d13c602cc23184610cd619b4381865f12b23e044ed815306ee0be412389950e2e15142af831d080e271449280ed1046200c138855b060d19ae24e808b016627540a9855b136a119c2a889bc8c7726dc4eb8467137d18be23389c889df146427745b78f2a267a22bc013003a038c2ac80da82a71e5c22b414f898600740a9823d029d07de0fb89088a331e743c689d082631e7409844ef8f1626a224ec797016511763ce80b288af1e744e744338abe0074009840d8aa203721edc0b30026007406d80e303f2156424443cb803e0f821aec3ef1ebd0d4625f841526a50d0e00f909686830c2c0c0433392d61e444b4432d8026007446e423d8bc23e220f5c013003a036c2a980e28303096414c4149803e044615d829c811f0f6c14e408b88ba178c25d808b0d0e18ec047823d071e19ac38d868d0222098419680b30986118c2cc81eb07d60fc41ee87491f2218ac0c084570a3213bc55d81f50ab205220c0c3eb0abe06020f5c38f09863f344ae844e83030e3c26183f107ba1d247c881c503f607ac48c890711f623f419988fe811f12ec04586870c7618fc346823d065a11840c08351011e3ebc1b48710811f02cc244834108a60d0c0fc808e86a311742f1434189761a341ee80b30912130c3a48419081a1152199c0eb0795060625d868d047a0cb4009801d071a0e0c04783f101b5023e0598489002600747e180da811708f40888261065a02cc25d845d00260ccc219834103020d741aa8a5706a2114c304808f03de022a0c0c23d0302044405982f505e225a44af89030f3209640fd8964868312ec199868b02220984219823d03020cb40098019097e) (ReplayFast.packedGroup 6 0x3f32038c0b3038a117c10081d300e227044e5800308fa317a038c79d1262247c4bc89890d8e267200cc089008e1c040a4811900b2004c00c845f03de07b40f880b3030219b403880d5034e1b020c0c14900b207c40f081ef008e02cc04487010232130c25f80d50d820d7c8f285e90a8207ca023c1530986052402c81ef03ce07ec0fa80890e36046400c84bf08be01a403789cf128e106455d8323093a150402389c50bd217341424149811212ec0a482570d1905260f5808900b2007c0eb8149071e06020a4c1eb03ae12ec34581eb03ae05240598089002600643368071056203542a8823c85631c042dc86c0847b004c00e823d01c1075e044805907fa490c158868503ad0ac61fe80b30aa208c439e80d483af01641fe924301121c0405981190ac6075c36082b083af0e1c310414980d202cc0f5808902320e542ac82f103ae157c2a682570d0a05240f9c1f30f3a158a12bc05900de054c185825683af022408c87010e06075a178c08909760bc438087030d1d0bc61788089072a07ac08c84bb0abe153434681498292130c25f845f07ea1b0422892cb08a6179c1ed80f1016a0a16142849509363452142c2851e0d0bc604480b302a61c042af85b90d8203520f5c1eb08ae0222158c1190ac61e3431d41eb8112016400f838903d601bc0a9834104ad07ae04481eb047b0c8c38d80590976295c96487310a7e454c05c41eb811207ac11e87310b5508f6044871b064610aa0f5c0890e360c8c11e8a5703d508f600c8ad3232d07ae1f58152829f421c003408981120164059806f061201ac0fd8149029e0c341c5831d08a60da452b414f811202cc184806b00b207ec0a480b300d6016418481fb00de12fc22f935914ae114c18286b30c5a08820a4c35506be0bca035c35100d62782078c0f113a20ddc4a440f181e2250c2e5894081e3173c2e889c08113053c0a480890cf601640a980f108320c3418e41a786de23820a7c0890cd503c60a9838b0cf502260a4871d09761cf412c814f01121c242d8832d0ec5022605980f102921e6c044414f81e2109c09880b281e31c7439e8259029204640a780f1130225e4233897d034e08f405941a78e3a1cf412c81a703d509662318461060108f63cc897e829f052425d8089134a0b3420c83550c420bb422783f30d1503c639e8149023203c41668563083202cc3cc81f323fe01640fd832b0ad2492c15883b707e60c340fb88ce81e30dd4379862105da0d7c1aa83250232007c05980f10eb2113a0a4c23d02921e6c05941498292046411e814f026a1c7439e83af12f21bcc1ba80b301e30d7c39e81310efa3cec2ee85c7127a2674078872910422364471899b1efa1e942978553092e043448f4149829e04d431082ed06be0d542278149016508f60a781350c420bb41af8355016608f44d2844f02930edc0a4423d85ee1a144b441498c421af41928149000d053e178866b02a6016420c81fb00d2277c1ba814f132a08f4921902712d60e0412c423d8976023c346414f80d2118c23087451f023e2411e91ff0e1a171c4a389c5201226f2047c06900b207ec20c830b257a0f74579840b1276053c4ca8925011e1d7c4a342f180d20bc217ec359070a0882178c98502a60e0c20c8059016612240fd845107d612aa12ccf9d12b104d638386c0823304d44cc811908ba26b2119c8c30d7d04d608c89ad00b2007c0098019003a0d0c12782f1083202cc12c832506aa18844c58455089e1af40f381ef14022e7449f813504650bc64db811905e226b2127c24f00b1096e18282fc84b31b0405987010f3226ca127c30504b6016208cc1191366093c4db87870165093e12c811913660164059879b13320c340fd838b1f21046608c89b700d215444da855f06d9046612c866713621c5c1c9805900d226d42af8921016619b42a2878d135e26ac4cc80ed061a07ec17f811908aa25c44bd8405049e1aa418d889c84b309641a1c069136909661a189b300b2007c2af80b30aa20db44db878d133207ec1c782590b660a7a1b6c7010026410c36043438e4619ec02c80b300d21e6c3c389b5133226dc38381fb08321b041aa82f38c420bb422a4089811226ea073cccd092a333a044c9b308ce274a02cc0b301120164009801d01ce24243cd89170aa20bca196cfab03d5039e07383230e161b04059805912121e3448d430186461c2c37541f98e7a4582044c089016504c6098899f0f322692044c089122103561b68519133d022602c879d1211016618083cb065a0e0c227830101ce0cb41c1834312360f2c02c890d01aa0f840fc88fd0976004c04484c308c212fc22f8367082e285c9cc81ff11fe14ec2d883a3121d0cb61f081f906590f2e1e580e687c3039c180801f07c2114a1a8c78b0f0e2732180c30106a202cc3c5891086030bb431080e706021c24360891a86a307e407384bb03d6454c23941f981ce004c00e83f503f20fbc17680b30c420d442cf83db23b2492c22880e1071e069c48d8787122d0d461a8891087df07e407383f508a50f6e1fa84c30976118c25f83690826105c8998ba286a30bc407383f500b2246c39e823112190c0602c890c859b1c243604285892e34720fcc0e707ea055c02c890d0d3202cc3c582310e7a246a08cc4bb07de11cc21991531f8501ae3c3879913a101660fc80e708c6)) (q (ReplayFast.packedGroup 6 0x16c278826102060c3c12c86890c4a11ac0668e2884b3106427582df00521cf4239877d03ee111439e90e524ae425a0fdc24f006a072c0e989f51c7e2f3c5e981fb1c4d095e3008e28849f407401a4173806a12d40b941ed896a00d20b9c1ed1bee00d41278df702e6389c35b8e28847313ac397934103ef30cc57f41ed83ee07b401a81cb0472093e009863f006a0afc946910d1fb508e60b98137047105ce0b98dd08473353471f8bcf17a607ee15686011c8d07de0f68035039600f424c8029175e34f40e98dff214a19243298637003a075c42b8dfd0f7e212c03e859d08d107b601a86df09a200d40e581ed1bfa37dc26a82ed007a12648ad8625219211ac4248853109a21543dd886d0c6e481402e8fe1248a03b41238601026e22da0f6c4d122a500d60fb81cb03da00d40fd90a31c0907ee11c8057017212640fd8d3f099a28bc6324239847246dc7024239815e004c54a8e0f143a38345da8bb1042a133401e84d5093217ec922801d1ef20064435886910da192442588550f6a11ac902805d0e5e189410f80ed04c2098c13485ef0d1606dc1b28677117a046401784530ab620ac2168ade83ef00d40e581ed00de1ec442a86370c921aec35e81f18026391c27588410d5900d60f6803503f637cc5db8029222500d60e581ed03e207dc35e80351c0107de0fb80290d7a07e45ed911283f31af435d8e4683ef00f424c8df703f234f20f8c6bd094107b698081ed039607dc0f88239094e08f635e8d4e83e3072c0f681f703e208e669f8e05176a2ec4116c1f3055907c60e581ed03ee07c402b80b903961af424c822d1fc238a435e82390f7a08f211cc6bd039600f424c88550c6e192412787b300ba0bd411c86250c7e449469e424f8f7e08f606a8d4e84731af40148261162e19d4722872f09ce2e6c88786b0845b1af401e849910d621b43df87b500ba0bd403f8d4e83ef00f424c8e251a92382c06a804b224a129c0fb41f183da072c0f881fb094e1aec6a641f183e207ee54a8e0e83e300f424c81f10d7635340fcc0d5009644940fbc7bd1f96145c91341f584ca1eba0f8c6bb1c4d07b68db81d1039607b4348803d09aa12640f781f11c0a07d4435886910da212c42a87b508d618dc902925b00ba17bc0768269254507d627881f38c0202ba0f8c1ed042a135424c805700de1ecc3d887b51096215443686bd0c6e481427886490a4e07c4312846b1c5107c6268868b0d0e0b2471485f308d2141c27586ad0d6207e417486ab2556159a0f7ce0b0d7a39020f6d27f03d737cc35e8e0083a307440f3c6bb1529074670786bd1c8d072e0e593011c41072e0e581e1178600a4852865303ae074471641d7802613ac2668a9f226d07460eb8d45093607840e882a1058201fc70a87c30f7e05ac5c98f5b10d64dd471941d183ae351424d81cb03ce37e40f090a50cb2194c27582df0d662f0c01481eb244e01fc28387c10f861efc4268f5b10d611ac0e88fe10d1238bc3a5873d22f621d43bb8e330dd60dac300833d025248fc1a241eb8552385460f9335185e0abc00d8011165e480a0ebc1cb03c22f0c01482c303ad072e0e58e3083cf078415f827d1ba208e431f910d03a638c416f86b3061e10641ae41e19c0e1af4719408b8ada022c2b541d781561daa0e9c13703950746312863d04ba38820e5c6b71c65072606893a68303434c5098cd482e713ac11c82df0d661cf47318f9282a718fc534415182e60eac0a8414982de4bb209ac0ad045904c618f83210f4104661fc92d081ab012c03f40b3955e2acc2338ab0811f072c0e881cd03922902045c70d09f902261dd8ea3093633b2041c01308464e12037c49911a501ae03481591f9101a67eb82ae80cf0a7c1f1829880b31c841df40138026022a00fd2ad090d004e033801302a5007626a93872206120a00cc4d521d213c2009c0690026019c00e89df0aaa006200ec723003e004c2a8854f0111004e0338059003a1064009824f00de07ec035831d08a602cc034896b07060e2c36583b713be3e744c2406f8026007e033866a8027007402c801f04b6106402c8fcd15e6004a035c08f08a50076033806e8027004c00e8ff080cf019c041806b01aa02ca035c06b07ea01640f7824f08a501ae04180670032004c00e80b300d615542b080dc81e327d46ca80951b0d020e00e808300321574009854f01b9020e03380b3003216d402c81f10ab6020c26184bf0a86184c2f881e30611020e00c855d002600742a780e080e3157407040678976019c1768621026a456a033c019010619c403380f100e1019e00c8083097619bc34582a100b2019c2498507059a489c1aa836100062dcc163828c8107006408c84af0032155c166800308be317c38e873d04b20ee4023862108c611843848f8100b22d143ec85552246099c0fb8b73129e253448e895701060dcc556892c82330064038856101e3157402c80b3026210645794071803a1c7439e825900260382023c00317e10066023808900e2157c00e8019002610340444071803a022422f811900e2006499d814900b2004c0c0828501aa07d40f380f10a8203720c0c059098612fc2f681e701a901c602c80ad0291011e00c8089008e1c040a4871b0232118c230845f0e7a1b047c0825906be18840d391e505da04b431585c70c1e199c2dc807107e6) (ReplayFast.packedGroup 6 0x1d342ad8a1b14160464519434fa3da21b43da8f4f068b1af465743439ad21af46ce4341993a0c7c6ac432d82d2057465a431f892a47b4435884b08d211ac37d886d0f6a21a442a860306190c6e35d8d508347068c18d831f15290c760228f6904f6098425788cb17ee049c0128029018a15f407080dd00420cac0bc82071cbe4b2411182a117f6403c172831c86430aec344431f83461aec18d431d895e00a42b685690c261c84554431ba3820c566b683098d7a368a180c15d0aee0c0434085a683a7181c6ce41a3892a00d40d1860323da21ac434886d109621543da846b08d2189428583150612074c183ca9519e5074e28391ed10e61fd4435888f0c061aec65688d11a0205a421a81df02060c1c660857703a6169a184c495006a47b4435884b08d621b43da803d1e9e017454a803523da21b43da8f4f061235b218ac30d19b21aec672430d892a00f47bc863700ba041c30a8247217a1aec4224309806a47b410f821d10da1ed47a7862510d620dc26888d1005e05a415e868f0e964cf4057430180f2419a17fc62505ef0af420742f39a4a1aec67840ef81de1e82178cd690d76366a0d1c1a3152a3ada0d1c6bb00931af479440358092078401a8ccd1786068a0f0c04903c10b8e2b88b2285a309342c842cda21e018a009c01315010b1e00985ac857f004c86b40f9802603e2158c01306fd09fe0098b1c84fb004c6a5427780262142139c0130ed9097600986d084af004c3a8424f80263fb2126c01323f908f60099040846f004c7a8422180263f6a0fcc01309890086009802080934c0402441f382c20aba09dc26100c101961d482e50535018e0148c3313f5012601a813b1996018c03282c100522f0402441818ec207ba09dc13b00c60194869818083d71eb47204181806a060424a875319a2429416f84eb0c921acc3b2850f19a609cc49782af270e3f3c90140638276093c032803503d6018c24a8e050d7a0d3c031ca9300c507be26a81ef054220244fc41efa73621ac9c385f32599018e03182b083a30b149394069a71245f2031c1d103de07e4012812703e64e1c43587bf109601f4610815700c601a20fcc4d50096489c7e88507008a12bc2f9805900521eb40938f69119621d42b6827b221e08e20f5c1eb198d04ee12780351936434c127813a80cb019401a81f92172060601a818083f343bc66386bb227e33520f8c013008a083415c8f7704fe1db20f5c6bd19ad075e00984cd163a075c53f86db0ca648b431141a38052034e159804880cb034c03290d3006a00a40e588f081d7004c50e40d380ca00d406990d31995034e03282b300ca00d406980eb21a6125426a803519920aa415f40eba1a63312069c065049e00d464d8b5f0052012614484af232e005c0248299212e0b44110872f21390196127806501a603ac1588013099a0a8426a813b00fe3f443e0884d08d6189434387550eb6068c05788510bf638320d1c0290d7607e435e81f10ca62a9a09dc23d1a7d034e032824f006a03ac158813b01a60b8c0d1807f0f822134576846a83470b8c64d8d3f095e353c229825c81a737cc69e8df70096133424a84c680cb093c01a806501a603ae24a82b081a70a8426a80eb0542068c26a81eb1fa2010c11b80d303e6382a069c2a1244e141c26a8fd10be6116c01486bd024e48bc0228025095e232c7b4856d04f639041268bd9018a034a11bcfd1120a00020f5c0130542068c022802508b600a469f8b5f16ba2d646a08d49095e232c0938bf71ed209ec06980c50afa008414782932752403a069c2af1a66065403c88a5147e006c05d80c302123eb41b587d1053e29c41cc841d082643ec5268a830fc210c411b80d28347135466582c71935019612781eb006a04ec1718029059a019424984951f422f0403f87c51002004c0938025008a2954465919704c203fc01088a5040e084c0ca82230afa0cac07085210a2642c459840ff8036030c89c406582760b3417184d500ca03ae6a18e2504ae3f42032c2e309aa019469f8e0b03e63f42032ca5501d61aec91391250d7a141c312868901fe019413e40ff94aa01140128029018a391c83e82e720e60a6c2be814504ed01960ca82f100ca4d7a075c04500522d7c09384af1196291408487d10fd20bc4099857d154a03ac07f81a3158a101422642f19a66065452f42e385520a8c69f42cd89aa331c6658c9b05460b1e24a82bf925e3f42158ce050d7a38a213ecd33211504ee09d802e84bb10dc56240cb80263ddc106827f05c6443c21080ca84b72a3414e424fa03a093c12cc8d114a1093e8e0803521aa331a016c013005a3ddc941820d208a025c048837f00421d1c281929083f70b7c27580a31fea005c914829f009a3cc49a49339062a1d140de8f6e83a71d2c0db41738e3e4cb2066c85707fe217201ac0cd006a00a40b981cb89d64294911865303ad05ce01a80cd049e05cc0e5803d09aa12640e989f503f601fc7e587bd04c2215431b92050c9209644428e2684b301fc3e087b500b603b44268fd10b26489c2358e470c5217ec7d141fb85521d4c70e41eda75e0aba066c1ed006a093c0b981cb03f6033415084d509324294324863710ae21643df886d00fe13c46a486011a9d033610a803d09aa126416f84eb214a1acc91186490cb218dc42b885d10b2212c3dd886d00ba))) (q (q (ReplayFast.packedGroup 6 0x2dac1ca436fa1460d161af836f06be12a41a2854716ce13ac3e484c90c7a279c126847507fe43f2202c49909aa15c42fa8fe110d2215443092750c920a221a2c4a906be000c86783450f92132431e89e70a3a144423a80111e7a0d945c0840487ff004479e434589520ffc00184a906be1f24264863d13ce1474288847500223cf420385710bea092c44887b500de0d12203cb7b080b445c13f43ff86be356486785710bea327412584990dd10a2617384eb0b8e1ad43b28f890512175a1fec4cd031718443b0818b1f4a1a1a1fcc4a707e71af468743f186c23a6a1f7c16b20550fae39683348497132431e89e7049611c21f1c86b10da1efc3da807f05ea01721f0cfe508010f6e0548f6687970e6414d43bb841a10021afc35f099e063c1dd802b20020d7a1dfc74b265d0eee80d847b00f6008a15bc6bd1a59025e15b820d205e096c04b81f887730b546178f390d5d0ce619c8e16875345ac1458a4686bf00ac03d847b16b6090218fc0230482312431f837f063e0d7a1bfc2c520310c7e0118241189202e410a803508a60e1c18f860b1446181c6d186bb015d0c7e2c9831f0d760ee41e58d6a863f164c1d4837f06ed0c36274919a85e30b1495b4241804644fc1204273859627ea120c30d004649fc014863f048243bc593823a8483008c93f80290c7e0bc45b6823b806208349418f77057208fc20d823b070a0904026827285e30bc40118215063e00d2178c02305e249fc01a8d99077e17f410a837707750f2e2fe837685e30bc4186cdd500450bc601a802324fe0bc418683cb21de328a1e5c02324fe0bc431f83cb026e43bc014803523da0f6c43987f50c0613a459380b9193e21d494d81970146027c15c8c191f590f6e72d90ef19410f2e8778cac861b180c10a8057061a360c01881370c7e2db401480b9173608347bb82b91ff10bc66cd813705e10efe6ea8d80877743bc654431ba1a63492186d38710da1ed4434885510d6212c24a837724f211ac285830c8047008c18d83af80520e56275922303ad0c6e18d8023072a0ea409b83af0773428c6b143af8d760ea68518d8287071614110431b80460e5418d827707520e0c869839f952a35b21c1c3950046164c01a839f026e35ac64f85fd07050ea61ca86bb06110e8e15d9018873f32b46cf85fd06e90c6e6ae813706350e563fb8022870f04640578439005d0e0e9c3886d0f6a01bc54a437f8c0e17f47954375807a126426a801d270e21ac434886d06ea212c42a87b50d9249e4902805d0c5242da1bbc03d093213549c3801d10d621a4425885524f211ac24086fb10f90d5609b8e6a86830eac942829d01263b32128c04504a10a260cb88de84c70b7c0b941d38e2e1c6423f40b589ce48947fe40238046074c1318035051202d203ac00f00e902d601490cf016a2db40694289a3da125426a8289095e4d9c1bb42638046074c80e803504c60d041aa8a4f10d22154773434186aa126401e8a4f10d221b442a87b50c6e192402e8261110a04dc6c14263806a074c8f6886b10961254011901d0c0600a41a084690a0e098c1bf8b27092a0b7c27590a50d66192432c8765003a143c01b8cab1e6e08e4475812918650dfe24a84d500320e0433290a484c7098c09b8cac84c700d48f6886b10961254234850906fe18a443687b510d2215443888630c0600f400c8637113e01743918107020a098c09b87171f6a2e0c6d188bd113220ac3a68767085e1e7a1c0c86d0f6a00f48ae837686ff125488e91ec83a7008c86981d286ef21ac434884b10aa11ac30c848283a7008c01a901d1952126401e837703a64c046c041d3a14a19240e9801c86ef04dc6cd436589ce09341b24375892a1354435886910da212c42a87b524f211ac902889f0c524a62180c025008a03140108211057601940bc8124834705a42924125822a0dac0929020823310d463c40238232068c01a83010046433c1b7cd630d7a36121b6c10302fd0d9627392231ea607e21aec169107a213a1a1c6bd1cd90c0612c834306ba4c0465183011aa50d8635e8efc8603293c88c806e834704640d190cf06a2433c35d82cd8d7a3c0a0d1c119006a068c1668301149e0d7e65686bb193d0c06180835da602358a1aad30119450c0643687b5060201bc35d8cac86034c046a942cd96f2366a0d1c035236e068c1808a4f059a33aa180d1b703460c041a8ca951d3d0c0643687b5006a0c0403782cc863b055c6e6430190d6223c30184d111a2395c0b482bd075a1a346dc874b20290b3635d8d0c83470e7c77d4119806a068c08c849500460b341a191ed10d621a4425886108d611a431486270a12141c31287fb0c0612bc26a84eb24460c04093831d069e34c46b5861321c61752180c4eb2446141c31287fb0c0612bc26a83510602049c18e86130aca1af429385d51a750c0627592230a0e18943fd888f0c061a4426a845b16fe2df418e83011a710d462759223069f01142578f69119609ec05342cd9ab2180c8f6886910c22d8425784d5008a3da4465827b014e0b8c6ad40a7805221d41664023895e00a42759223004501b635e8e808047008c053806c8233068c01a825901721a4424a83410686180c8f6886b10d221b442588550f6a11ac23486250c5214241a78c9f16c600f400c863700ba1cbc3248261043a087c44c80af0cee) (ReplayFast.packedGroup 6 0x17f4234846b21e218a410c80ef0f61060600c806b020e02549a890d305da1884136807d0c62493c2e281811a4a307c9a74181872a0604680426d803201ac24a935121a61efc435938725ee181c693809505da18841ca82771a51041e035847b006a010408381f50031041e066849509aa00f4240871900ee116c3de87c10f7e04c43da884d10d63d3444f846908d609a4076840309e618a443c4041803201ac8698041020e07d60fa807e820f0bb431087bf10d64e1c1018a7881a700f424c807709aa1ef43e087bf10aa1ed44359275240a016c02e92f709e203b408382470c0e09b445b880300de3df427b852a80d701ac00c83132602071401480d314b60d540e58e6681a7336c5f581c5005211ec0694313a60201ac00c8beb05da188423d803522860d3c73542e98cc61a2213cc5f50ae2092a0d6c4e904f20a1c0fb406ba60201ac00c84d5035a07141748499007a296c09b8efb214a192493a885710ba21643df87bb10da01f402d81d509e10ba61768621012a434c6848d0d02ce475430187bd0f861f743f990a50cb20b7c8698b3d05660d246f08399032e41c40ee8cb7084e15f4143830e845b059c0e285c70daa213c2b885070f0a1e5c2e981df0a4e0db20d6c06b003211ec01a81ad03eb0a8404ec0b106924e9c16980170626028404e84490da606ac8ba41ad88b611ec01a81ad09aa126403f87bd10aa49d432490a508b611ec01a81ad093213547e886a71e06180477d41ada1320bb43108d09167a02c410191431a1634340d682a10552484c67b41ad80ee01fc3de914d05660b4c34b8a0280d7010400c806b055206b20f7c25d202106b60148395214604dc3a98ec880d7428c020802908f600d400c84d521a606b47e88607072a428c03541ad8052126409b81cb1a1901ae09b8f0280b30b7c0b99142808300640588b94803306b4020805906be2d9c23d80230a8e125426a806b1ad249dc64f803d015e180435b93871ef2007400c8d6d0702040c324872f0a92040627586b105d2443c79680c3009a0402037c45b068501ae1af82e3073d0166020805917ba2f840d6847b00d639449a8803524ee08b466c406b85c62a54729405980b207d402081ad092a0d7c23d803526a207bc6788d7506e20a8415487bf109600bc03e846b02ae01ac31292090d1501660d6804103ea01bc1a282a9005e01bc24a80af0d6e0d84300938710d621b43df884b0f6a01f4234846b21e2055c283862519e6048c02c4361892a13546788eb7019a49d417384eb09f50d1624a807f0f82213423586290f6a1ef442a922709aa3f4405786010bf633c49029299113d0cbe03f87c1109a11ac31287bd10aa0e9453b927480df01bc05786b705c609dc75d4181892a06020fac041035a49dc057847b006a07bc9a8849506be135430386b71fa24e1c75b82a1055221ac173802f0f7e4a14035807c83df125426a81ef0ec200bc05782a926e101be24a84d503de1d8401780af05524de2020c35f008201bc35e8d5e80df06b402086bb0d7a07d424a835f09aa32bc6d1806f09d61ec442a932283eb11ec02092770045016615d82e70d124a149af40418d7a06b435d804100b212540fa82a105ea339c743832f1e9a0b9c83587b305364a1400d801110961a920fac6bd19ce01b603f87c10f6a1ef442a8495244e449437d81f51e9901660d680410d7a129c02c847b00da00d49a88d2680db06b426a8495054a010435e8fd1094e016435d8d2d0d7a17cc253800316aa29e427581b50246474443a806d0002060c1008447025b1104203406d876e018e98e88a880b3016435d836080b3010435d8003094e1af46968b5503ad010635d81ad08f60d140208059006a4d440364059835a1aec1a280410d7a000c7438bff0751010626a8495054a45cc7e892270a0e1af489286250f7a21543e288010006010423d80350c0617cc1af84d5095e01647948175025a19dc33d86490cb21cbc23f8c3300c6149c945412d808a12bc02c828b04f630cc0318e91221e464429b85648083125491384d51fa2071431285070be6125426a812d095e1594293848108fe0014020803f0c923ed433b88bb04c21e941118347015a27a21a2c6bb068a0d8635e82e31d0d0d1635d81ad092a000c23d91730f7e21ac35e9277006a4bdc1ca82771e5506b698081ac86871f3c42a8644835b0d0c0d6835086871aec1a1411b825e046c6e74343835a0b3435d8343068a06b486784a7056d0d160d6930106890d3e35b8e6c868b1aec7354343835a1aec1af830885c7000c1ca41ada6020d140d682e30a8e0e52171c2e3075d02d605a8c5485c7453c17184a716760e52171cbe9072906b6980834506be06b41a1854718160ea4171834f1d390b8e1a2930106863a6c23d8547035a302c1d4803509aa180c8ea82e30f790d0e1a29301035a0d7c1a1836109d6488c35e834f1e010d868b68c5318aa0ea21a1c36108f6135493b80350bfa01142b8834322e61ef41fcc861164506b61af84d508f60fe474d8ceb0932475c01a84051d3a02bc3008fd109e2182443581ad0f7e480c6df43f987f20ffa203d10f15fd0ffe1af84d508f6399c66d849923ae00d41ff8e69080e180473644079fa213c4304886b035a1efc9018db887ff00f424c83e387c63f82171c861008a0b8a1b7c24d21f90d161af834506de)) (q (ReplayFast.packedGroup 6 0x428c0fa90a91cc9007e00f93010032013412089fd003207540e284eb24460b9c35986b10c92194c0d382a126960b5e091804f25d109167bb8e7a834f125c01e807f244e0e943de87c10a1209ac42a87b50906121492d84db01da14a2026c01f2602091400f801908f601341918047168a069c5e3803d0a95013603d80b9212a13ac911801f00320b9c4fd80a10d621acc2128015001a0134329836b02521cbc02781c303aa0b5c153800702f23d6216bc49700320e94892832f04c2189426d826f1cf5075689f8cde803f006498082f322e61f043da87bd10aa13ac91182d702460754683803d0c3e124c45482e70d62192432c8653003e005c0278f89053d007e17384eb20e607a49748f2d1dea1cbc26d801e83ab048c275922300324c0417981d5002e22a4173829f0d62194c7c4804f809e003400a84eb22f61ddc3b881f70dd6148419e80e083ab448c27591730f7a218400c82e71fce41cc97491471a3a0d3426d81d50bee348217ac1ab02910bce627912316890b5e03d80b922e61f1441d82a5260200647f3801705ae388c0b382e720d60a7c15d8399000e4a7477c42d7802e45cc3e187f300f600648918ccf11520b9c835829f0e8a27ec15d841f20da065c00381bd253617e468e42ad82d64a72155c025008a093c27592230752049c2578f690196232c13d82e70d621acc0528667084a2c64309856a81970094022824f18760b1a019c019006609646c84033803231dc63a8ead09d6032c68d913f05ce39e435891230ca63bcc26480330c7a279c1b782aa8197006463b8c75055a032c73c42ad803231d463b80451d5a45cc3de88611152401c21282ad1bc606e480242ad803213ac17386b10cb222a48038425008a31dc63a8127095e3da415688cb0cce3c6458c856b09b615ec2f98b22858f01147b4887521110ab60228c3b095e13ac35886b3014a19642f08c330bca464497d4061a112018214bd0e50f91091600c8241a27e39920fac63f0c7a39920f3c43b0c0a07720f2c2bb02a21a2c2c6858f1f5d0756275819701263fac2eb41d38c0a365a083d20323aa0aba07ac2c5067e41fa075c0c50041038e003838720b63822069c03101c211dc19c40b5832a038a036d06108d5016e26880f48033075400c401d82c2171200cc0d303a6000c0758107093213543df886b09e217cc3de8855240a00f43e087b500b603b402e837d24ea091c036801d00ee006422d90eb0542042c35387d1016a22cc2e4864f0c361f3a069c0eb020e126426a81d30f7e21ac27885f3000601b400e8019042a034c97b86bb016b02d413b8efe816b02d488941d381d601fc150801d21d60062036c107093203ac036884b08d618943df807f0542404400e406d893203ac00c821509aa1ecc42b83711e9a227c902927501da0df4123829701d61ecc7a68019042a0bd403641078032429c0f381f5060e079c35d82b6803b00748538018803b006400e81071d361aec89f8efa820f00740758315020e079c23d816702d600d467b802f03ca090401e83e2820f00741f8800301d6041c24c84d500fa1efc43584f10be600f43e087b500ba09843de885524ea19249028527003a11ec8eb8fe10c0200d400c863f041e19d43968f01036a13a42f483350bd5041e156801d848a074c18a80eb0032085423d8043003a0b1c16b802f02ca057c01a8dc5226a4a34150810700fd0b5e0758019042a01b435d82a7227e3b7a00ec49501d613540b582d7003a00bc17a859d216a3d32122c1d3062a11ec07581e7269e00d400c82f3000605ac0b08b39196a44d426084bd0721074e075807d03ce006410a81d3048a0bce89f82f283a703ac03e87bf10d64e1c30080af01d61aec03e87bf10d64e1c30081d303ce006489f8d2c848b091418942ad83ce0fcc675401d807a03ac24a801d0e2e0ab216bd2270b3a3f420a9c2d70036054a18aca9100310c4e0368106848b03ac03e87c10f6a125400c8215007a017417a810683a7135424a80eb00fa1ef442a81d30f7e21ac3e0884d0f6a45f46818077007a091420142d7867e060c910427382ce059476f424182d6058444080fa8397071494d8435032e09cc17d40eb8482079c07581cb038a11ec18f42418482455400c42c78c7e006213fc4cd206503ae12084cd039600641af863f0d0e133431f9127038a0dfc2298387005213ac13f80eb058e16bc16b83130bfa2a1a189c3130c7e0dfc0ad8b6922250c4e266827f0b0a2d5c88942d79702444a136c581252109060e581c508f6090210cc63f099a42a20e5c1cb03eb44fc00c40cb804e0ae406541e7a1de00620e5c35f0396006423d803505ae0c520eacdd50031072e00c847b006a0b5c0f34181802e41aa077c2bb250902768698cac80832f2c14a8b10804718f426484a908ea00443e4851d1e7a0d944f3401988f60104011801900d70acc04e404180320bb426a806b092a03bc020803d020e01f40c091d5012a0dc41bb884b0c0e0754234846b0d7e48cc46287b110f62154799927483030064035847b006a0bb4077804103ea041e24a84d50f7a1f0442a87b5109a49d47a6889f08d211ac123837d0c2a1bec422404181de006403590d305da188423d8041006a04dc9a88ce503963382077c01900d6125403b84d508b6041c9a88095030200f46ba80cd06e20dd424087bf1096) (q (ReplayFast.packedGroup 6 0x135c02884e30cae4a5c356849109261d9429391e709e10016982800480473dfc02980551e621cbc18c4005801600141218c6709d6000c16f90a50d66062478687770cb206b40fb832f03a600ca002c04f003e002c01180590432010c24d80370c061804057826722e60a94892805f1f961f1491386290c4e001401c8801107614242ce859b04460dcc1a387d10fa6206c1988c6f00761eac214839d07a900de005801f009e008c02c8219093608dc031826722e60a9402f8fcb0f8a489c0818005006e200428382230656007c06f88e72629018e27592230936007c0058ea700c6078405c82e902ce475c84a87c30f7e45f42588f5b10d60a2487b80a70e5e02bc3cb8791144a4af44f94063893613ac9118003036a47446e087ed0a0e04b4031423789ae17d47f08fd110d609a415287bf05ce03bc9018dc08433007c0278023001609e410c860126023bc210cc01f00b213ac005821922e61f0c7ad8237092609048b1856f049508de8b987c31eb60a941338fd11f961af425880051e7e189477889e70e9608e210cce971d4e13241898237043109e6027801f004613ac0059223062a124c18f827922e50c7e9808e96862b17d426b80031fa20c548eb826903ca00d202cc00b063e33b2011c003004608bc0b9849b00b200d430191d502ce1f0c3df917d1eb621ac159828882e713ac16f86b302e64294001800b00b2196401a860323aa059c3e18f5b06263bb43bb8ef1035a07dc1978ec103a61d3c5cb8dd6865f0b049314313a2c6279c2b786cc804713ac16f86b302e64294001800b045e345476c87770ee200d468c865903ee0d6c011872f0626124c3c9917b1f5d0c4e8ea87bf10d61f0c7ad81670c06475c8be88cd06260a22117c4eb05be1acc3b282ed0006002c34884d70bea15c402c803523aa475c3de87c3092621843f98f5b0bae174c36a88c9045a4b6c444404f809e08ba11cc5a30a0e4bf2027c00b16de13ac00182df214a1acc0c48d8b0eee1dc432c865303ee45ec11c81290dd6013c29088eb1e6d06262e3818884f31af43e18f5b04f23bc218fc6bd1a31008e0018d150046341218ac5f509ae3f847e8886b05421efc90190e11bad0c4e1608cf885e7230404f42ef89263f82175c7f51da90ba675291d51ac903ae01280ea845f002c11742d58c0e17f478a42ab886a2ee2144c62521b508a65ef82290a0e41a213fc2a7252509be0578ead25263aba134c1f51c9a0a9c72c425f8b521e542d242599c9a1af473b42439d4a1af478842418d7a3bc2117cd650d7a363a0fac2a903e908660b08dc083eb0a94017418183020b9c4548fe71e72407a0f2c2bb243a07920e5c3b31f5d032e1548e4e8017002c06582c105da18840e584e724460b7c85286b30cb21ddc0d6926303ed07560e981888197032c00581cb03a706f41598de08397002c0c4c2b3185e3e2445441018bfe2e9a065c00b00670b5415983b9185e3ce49a48aef221a08bc943400ba27e096400580191aae359c0658ca704ce2dcc5bb818900664c046bf84971e9e1ecc3dc87b71096205c3f984690a0e04046c981cb025a02e40c0cfe705760602096c87509ce048c0c181b50c1e037c10083370259072e6b38007054607546a381d3039507568e881b500c5040600c8d7f1aae329c24b8d671e9e1ecc42584690a0e1ec443088550f72205c26d857124ea19240ea80070202351c2fc8288820300646538d7f092e355c7a787b110aa136c93a8649240a149c5b98b770246060c06f83370201075642a84db24ea192400c8d6704ce0a8c0ea41d78bf2072a0eac0191b2e10dc17d82cb09d61ac2065c0cb0032002c8e08d668197470406541a9945a1fc2065c00b031200cc0658019095e2dcc5bb8045232e232c13d857d200d032e00c81a91a8e34d42bb8b77095e032c0228d93232e136c2fc81d5000e13ac17388a905761ac408e91e505d107560ce8de507f21fba0d4c01916e62ddc1d441a78e9639749af418980161fdc00c8b730729042e0c484cd057a45dc00883e0819b133434386790b75002e005801f803e0aaa026c4cd0ec209fc33c8686803f06a41ca400b8032007c0058c170a8e075a005c01f0032002c7048cef26023a6424b807b017200f460a8c1100ee116c348803302ce4754681917d0f7a1f043e185070a12142c31288550f6a21347ad82ef1e96496c130837d0486040c08287a10176013431380cd1d5e136c427930324ea1ccc44c40cd8d22171c06680af01d318143a685a6819b142c2848f4111321212026c019182e151c03d8e4f006220a436c84eb04be15f44fd809f05d609ba005c01f0a8e0e5400c801f0d2233bc9808e990066042c72781c500160a84154800705ce22a4835806505361d1400b92e90ef9002e0668497007a01dc22d807f074a489c3e082690a121ed4426925b08d6085c00580e90099042e0188497038a00f400c8c151822048c0a9800702d601f4681917d0f7a1f0428385090fba21543da884d209a3d2c92d82ef1b860df4958804d82161f444598f7d0bde424200fc04d003e00cc00c81a708ca0bcc1ca41a7803e00cc85185e30729013600c801f0066013410c8cde809b013400f8033092e00f426680190d2228bc00382a700fe0e9489292270f7a1f0413286fb10aa1ed485e925b090a49d40769130809b007c0198019099a) (ReplayFast.packedGroup 6 0x135c2fd8005015a042c75b803b1c1d042e26b85fb000a042c12f81a702ea01f40c6831a834f097c2fd8e3f1c3a15c40c4c74f21ed042e86985fb000a042c0ba831b017a4ebc6f6417589ae17ec01d410b8582135c71f8cd5093649147e9886b0c4a1efc9468725020d02b626b85fb1c4e3bec01dd1d523ae1ef43e1849310c21fcc7ad822c806f00dc01d80051e3e01ac198403b8d7a00dc00286b700d63aea01bc0370d7200ea039c22f000d00ee01d80ad021600dc01d80ad02ea2a4c03588ab182e01dc00384cd0c42137c6e182730af6057c727923b0f7a01cc7518cef05fa01ba085c06b1ace05c40854175991e1394310813584421ea477140ad8076074401d8175000e04d40568459006e01dc0358ea304de3ab415483ef1c9e22348778855229a33bc17e839a82eb00ec0c3817500d6359a0bad2770c4200ec01b80ad026a01ac60b81e505763ab42b881891d4601dc26f8cef05fa01bc424888d0306048c0d3938a826b00140ba81350efe4b3c0d988f482eb00ec0ba81d180d608246b341758076001c27280510c4201ec035817505420aa4727928324e63ddc52a874105ca1d8c113812c826b188401d818703a204d408f8d6683a3188408f8188826b323c27280510c4200ec01b876921760aec0f28ead00ca29546e1857102c2060c09684470629047e0588a6f05822c6a056c03b00d63a6201dc6b7006f0014056811f1dee00ec09a8e7d006e08246ca4151a0ae0f3a01bc007054610dc0028c8319020bb416f81511a3e099c891807f006e3c243e285f300a2139440b82fb059623b488a86551f4a44da0a8cc83190201ca01bc07b05460bb402b8267224601fc78487c500a2139440b82fb059600dc88a81e90dfe49746f34135815a047c01d8007000a0f6c6ca82a705be133445582728077047c0028a9305ce047c00280ad026a39f477b8f1b0ae200ec93b8d1e807700140c38d95054a099c03f87c50f8220043da8183024600ec283902901be0174195923c80770014152807f22463c243e18f5b09ca014401d84cb0b460584312874b1bce1a2417a8291228d04d608f800515260b9c08f80051e3615c40028f1b058a00140c38d950c7e0744946874b21ee058489a8de6823f1af4056c005015a01ac75840ad800a17ec26b8151046e0cec19a806b0672308c31081f5067a33cc039c0ad148e061408f828b00e645c409a433d89363f4219dc151046e00140358e53000a13343108c2300323aa42728390846f001411b806b1d6e00bc1898339841235b211bc00500d63adc0178e53046e0f6c6b64151952617ec002833500d6054493b8cf282a33adc2b881871ada135c24d92451fa23f4c43581830542189444781230d124a340a881a6866b01ac74f43339e3e0cc635c8eae823b1dfc967811c863f1adc35e8eba86330acc0f7422f8e9e08ba16fc2df1e350c5687b879715150c4e1549292846f1d3c11b412d894604b402a42fd81123a62174c74107ce1d8a02fc05f0f321e2c55042e79e3617dc78f42e3825a323424842dfa5263c7a16ec4b90d0d07ae29881ea82ef05dc51a878714610b5e647931281d315d407442ad854e0ab213cc49b0d9109ce15c83ba84e313341f041f1850207c2016c843005907ee83e81fa84d30e2417e425f84e62cca0f5c4e903d503e600780f8827f1e5c09f420f8c72083a12cc4cd2265066e38c819a849700c436c4243856a09c2120c7191e8108fe38a873684733c143778eea846f15c42fa822f82d643da111c2a7224908660018c5e83ef1cac565888a83d706d485f41e1806a38aa07cc50101f10756309801f145103e607c853a83a70da4370906d2505007e00f81d303aa4e4c71b41d78b0e0f0a00fc01f067638ea0eac5ff0bee38d20e9c6070f5a17ec71e4189831217dc3008eae83133ad42fd8eac8303288c3c68a3482ef1e643c58a3680ab01548d9836a82eb09bc6b3417382e62c3c3cd8af682e71e5c3ca879115e904fe3c2879515f1001689f8004825b1c843d14121806241da053c20d057208fa031c5132521017e54b87871535016657d852306661e4457e404fa4ae4734811401f82ea07aa002c00511a2007a01cc2c3005605dc7ef401f94a20012005c60321890016002801f00160e82011c12105ba008a00fc00500164c1462f8395000a002c9828d8700723a8c78282a500fe1ef43ee801f05ce0aec077906b0536377c00b839902c215dc09f907280770a9403f87c31eb6097a00fc4eb000a007c00593051a22361c01c8ea31e0a0a94133800705ce22a4358865300760b9c6c3816b1d460a9403f87c31eb6318c62f82d71e0e40ac785403b85ce002c6c38ea300fe1f0c3f987c5102e38ac05c89fb03ae06040de8f0680734c14002800b1e0a318c62f8d87228638ac0b391d50f7a1f741598c2f1bc20e640cb907103aa377a01bc05123d6451c05c40338e9e06c421c81970fc60f52002c2e3003e001401b800b19ba3384983803319c500de002803700164c1473840378016001401b8d550066001400580371aaa007c6ad8ff7089500de01b9305000a002c12c4037a60a00140058037045e05ca01bc4eb05be1acc3b2849b007239cc26b85f50ae200dc8eb81971e5e00d201cced91cee00d430091d502ce1f0c3df917d1eb621ac9ba82890582396201bc4d71ee613c2019c5710bea))))) (q (q (q (ReplayFast.packedGroup 6 0x14026803b01f6021c0ca8439150e48ac02f8a9b071e1e14228841514e61a7c78f8d9f1e4a37c404682a1174100ee002803700520134309801f0582023c77a8f1f1e32364c22c834d02ce01dc01d922b01962a6c0398ad70f020fb473d8ae504360de455f403b82ce001478f80cd00761e5c87b40cd80ee059c065c7850d2a1a7425b408f8d6e023677f8d9f1e4a4d440b391d51e261f043e187bf109a3d6c435828908d6126c02cd3571a51013672186b71c6d00a604787f70216023404780590bfe00a401b804d0ed2032c549800708a60e1c09f86b91ace001c0b282a1070e114c2c28005019a03c4229817b1515033600280cc827f133400286e515f22b3c35c8d6702ca0aa454581751c9d032e01b802900b2023c046810b009a032c35c8d66819700a401b8059011e0234085804d01962a4c4f782a109be1da42ff80810f7a218490586b91b85032e0268769099a17fc00286e51526001c229838713de2b3c57c8a8b0d7216d493980cb1acd01362ff80051d62365421d811d1bce04fc0268176829b1fcc0a640cd95f21de40664177899a00143728fe5000e114c1538ace827f0014758811d1bce10ec2ff813f009b0a8403f87c30fe60134003814da4ca2ee209fc43b1fca001c2298165054e2b2452e85b50f0a2b3208ecc371f2a493a085c08d0052001408e40f1a2224b3c91a8ece811b023c36f82b3011e00dc0148059021616140028a93000e04fc04684f501e1023626680050dca04dc3b48a93000e10e42ff816524ca02340a681bb02ee2b3c53691d90b6a05145608ad907822b0a0bbc585000e0aa411090a709ca39ba0a6c14d15550236372808d15f22a6c55c814503c62bac1de8ae4829b001c15490a7268639ba085c2b3152627bc0028007027e04dc3b48439099a17fc0bb81370ed22a4c003843905da1884002810b099a1b940ce814d24a21a342da8a8a8217377c272810b202105de00286e515f2494455c819d2686377a0bac5b514c1053626686e514a616d4346413f887217fc6ca816500fa1f0c3f98bb9032e06746258de682172e7c12e408f80b217fc0148037000a184c04780070872042c09f845302ea05a43a7814d20562bdc268888d112e1de442a87f515f22b9c3b487010ec6093426984e51e1205dc8e08d1e82ef125c90285d1020105d678d86b91d59053621c85ff0ae21d3c57b877915f21da49378d94827f407402c8029011e001c21c80370c2617fc002813f0ed205346c8816521a604dc68d8f0509ca014403e87c30fe62ee40ef819711d223d418184a3259e0c143938abe829b04fc26f87690bfe00142b881692056223443085d7032e05349a180f0829b05a45cc902a827f17fc0028f1b1b2a15c40b4818882170164014808f000e001408e901d1de605a46bf902b112e1f1c91d90a71cc9023e468802900b200dc0858613011e137c3b485ff0d723ab415d8d670ae2059c00290e71136174c2eb8527032e06746e1817923f2094a047c5ff000a3c6c758857111a236540b3926f23aa1d2c3e187f3186e079c5248de7032e040c0bc80c526b6023c0a683dd1721047674c86b91ded042e46880370c2601642ff8029000a04740858d9126d24ebc1a4877f1a6a0574039413589464932085c5ff000a042c9b493af06921dfc6f1815900e5042e2ff8005021501ce0398a9a823b17fc3b487851e3636542b8926e8217059c9b4877f15360d24039c3df07d204fc5894059805200dc0028e3900e600dc0148e2300b2001471c8bc9178e04dc0f084e5026902ae32a809d84ba44da046c6e515ad01660028e3900b201ce35c8e0880b3407471a8571003e351c0398d4700ee001471c8e350ae2007c3b4808d00b21e5c87b816103d9023671c813703c2139471a85710c26007c22c8bc9178e48ac21f844505a6137c56e8aff0d2e065c5de40598c26007c01dc005023a2be2014c6bd005100be6478c6a805300a401d8037000a1adc01780590fee35b202cc6b7099a17ec002810b013a0b0c05586e503260d4c046800d02fa05d42da86890da6027c92883170cda01620bac0ab06a6003416186e502ee06041c792cb227a114204ec4cd000a02749b6827882171b7c6a6402f9b061b7c74f4029806e184c01d85fb000a1adc08580291d6e35b470784d111a200bc22983870e9e2bdc3bc8ae70e021d8c12684e500323aa2014c6b7275600a40ba818d203a02720c6c5fb09ae4eac922827910d61894447818d09a202ac16186410dca05dc11a933f030106366cd83c71af105d60ba88d1013905d616085fb04f2189434487790eba1d5c0ba80ab24fa0fd40c0417580322e146c688ed09461954463410b8d6e360c80e8e9e815b06a40ee403b807600dc00286b7021602b470780191d521394549802f02ca01f43e187f3020206741c18dc6815b1adc26b85fb005200148698175003206340d382a100fe3f4419e87c30926340468b8b4f0fe649340b2805109ca0404299819704ba0c0c05641a7831a006486984d70bf600140d9816500fa1efc43592451a2e2d3c0d341b38032310c76881a789ca07ba0c6d0d3000a1d841608a430da6189413c8b4f04b905d60148bd5006a23c4272833d054207ba085c6b7007600dc0028e271d3e434c00c8d0d1dde02f427283831bb502b633b867b0caa1cb412b86eb0eaa0b7201dc6b7006e) (ReplayFast.packedGroup 6 0xb4c278886b10d21efc430807d011a32aa073c2d31936332401a816b268606f41024087800207a40c3805901ce40740ad800506920e6400c81ef010e334465e820b1a49021e2498399037e226c00c82d30016081410d8d290326135c043421b8016124c16984d9041632fc0438cb88417124c105828507ae3292105d343249a107429c81c2840b326c01a8cd3031201f20f7c1bf10d607b466892f71a4507b60058fe1258e13c20dfc7bf0fbe01f464c8cab0696326a0adc16319fa33440ad8cbc82c7058c1968cc881cf061c80e80e683634d8469240e783d2061c0008059000a07740df8495092634cc23284e905a64e9c00b80a5032e01f43e187f3117e039c11c933b036233e20dfcd33032a0acc27482d306924e9c52a801b002e004405281c1037e0ed400c8f8703da35cc65241ed99f6340a0afc15f0b8907a6035818683bb203465641d9834a345a0e5c07d0f863d6c5d981ada40e16a20c3c001000a0c1a0c0c0a9030e13940a6c27d11d10006000814d0002001405780190d6e48320a6c059015e1194014402f89b2135c75d4001a03a00bc02c849b08ca18840028277029a00640c0884705aa491443581ad005200020d6c01903b900063df884b00fa11ac0b28625148600020a6c14d030313946478318811f001479240838e3a020a017d01d005d01a602888e9023e0bcc245849101a20afa02ac88f0aee4712017c00500b218840478055093600640c0802f00d601a401a816723ae340c8be88470a0e18940ec4069830201ac2328069005206b48ea8e46835b126c3df886b1fc23caa034c49b030201ac00c802f00d1060624d801908ca13648eb806b006a24cc034802903020b4c9a18349274e0acc52a82d7028a03dc008828721260c3a0c0c49b09b2475c08387bf10d63f84722405580d6015400c8465030200a4788418189d20064633849b05a64e9c1598a55002e084c052865d037a07046198255035a1cbc971917c80ab01ac0c084e50032319c9a183490566295420e84a300aa1cbc926835b050e19ec29981cb0385060600c8c67093601a6169934306920acc52a81bd038230cc0d6832f1a6645d4034408f80b21884047806b030211940f181e58052368a0f1c0191e8e36320c0c4d90032126c0c08b6f006a4724435884b08d211ac283862503b2077623280291b1d076627482d306924e9c1598a550036005c0088689014a1bb455a8c328303136423284a31e8e4e7c014924510d221840c08da0811f00646c4805108ca35cc04741d19fc2367a047c0291b3900b60168f6680b3001402c808f06a10166851808f00b200648fd8ea48367135c694408f80b2188425a808e835313949a18349029608820d3c4cd09ca0c440d4823d03821dea047c1a70032023c13b81b2811f069c00c808f09ca0c620d9c0291de1069e0d380191e8e3baa0d4c60b24bd069e0148efc81971c84065405980b2069c0028019152a3aa20d3c00500b247ec74f80591529058e0b48163055d069635b8d188327006468b418d84260a620c4c5f509ae1ef43df886110d60bbc0434059896a01620bbc0370001047e27280510a7214d4179402389c62d440114059a03a016428680591b0600647fb8d7c80b305dc00c811f214e0d3c03580590d6e3bc202cc4d9031218c43de88610d6e38a430191d709263d1c0c0805883131364709860323aa475c3de849310c2493429a82d3010e03ea0c0c2d3010d05f630790ae82ef006400281759dde3d1c0148f02827f005c6b9411f8032188409f811f0d6e3bc409f84d923ae124c00c808f0c421234926865b05a64d0c9b480fd1e620cbc58c411f823e05360358034823f1adc08f8e28827f006409f91d502ce1ef43ee80051dde4ebc9a183491bb6065c639413f8032001477790bb1c4d042e59f858b068103e626f819d0bf201e422c85070a1614240bf852717c6104433e867f11362284413888f0fbe1fd4418884f06960be40ee4041808a06f402080ea81e315dc0b092172405034e223844106d503361418aa281971c7c2474027867e0114013820d056a0694010820b22a1023e6478c4c811b128c043d24d040a23d2039c57102ce17e4930405f803603e202ccf01093634aa026c49f249900ee38f871b0ce500de980802880671c2c1744029806600a40028333006600a4002831e806700cc36f8033099a00a401b803b1c6e364c02680fb0872016402f85f317590166014803b1b263bd401b8e37009a03ec0b2807d0f861fcc3e288010872001478f8033099a01640ec81030566404413982710c4a39ec00d820700220aa41144059832e04dc9a18f06807700a401d8005006601643a980fb0c0e10e435b80fb1b3e017e0b2807d029a1f0a01dc029006e001401d4059805200dc002803b0c0e013407d84390d6e367c6f8924f00321f0c78987f31772065c9a1404d952600ca01dc6b71c8500ce80e8037003e00a401d804d00b231f478c8d9302ce47543e287c310761fcc7ad805f01f610e43a781b10346077c87b81970a0e040c2b78f71018a2e8c019839905520f4c73d824506560ec416780d280bf0b0463e82ed0c423b2a02cc04d007600dc00f82ed0c4200a400286b71dfe367c792935123aa3c4c3e187bf1eb621ac02f80fb119a491402c405f99260b04765404d806e00a4002804c807700dc309801f0052)) (q (ReplayFast.packedGroup 6 0x46ca42cd80022dd2162c00118f50b0e0008c608583000471c42bf8002321a15bc00119010ad60008bee852300045f9428980023212143c001194d0a160008d4684fb000469a42798002365a13ac001191509ce0008c8284e3000463e426f80022f22136c0011d31097e0008eb084ab0004756425380023052126c001182109160008c16848700046c8423f800231d211cc0011e3908de0008d92846b00047904233800238da117c0011a3908b60008d0684530004774422780023bca111c0011de908860008ef884370004711420b80023142102c0011ded07be0008f1e83db000468f41e980023c6a0f2c0011e45078e0008eae83bb000470441d9800238ea0eac0011bb107460008de6839300046dd41bf800237a20dcc001197506ce0008dde836300046e141a980023c220d3c0011e0d06960008d108327000473741898002361a0c3c0011e0906060008ea282ef0004631417580023c2a0adc0011a3505360008d20829300046674147800233ba089c001168d03ee0008e6481cf000473d40cb8002393a05ec0011cfd024e0008cde811f00046fd4087800239e2024c0011aad00e60008e7c806b00045fa402f800235fa011c0011acd00660008b768007000493b8e08800300040118005010e0124047804524ee12bc001801923aa1f0c7ad81271ed200bc24691930cce00a43098f2b104a15b2017c093005d0066043800500320004022804900463c3c6b980291e5100be0478035008611640018019000212bc86980770092021c0028eb71d52059c8ea8603249a464c3de87c30f8e149c0178ebb10c23d6c2b885830822174c36a88670dee06843c28509047e08ca01ac087000a00640118174800700042579277008a023c02480870006001401c8e3f17aa00d4025924d237a01fc29c8bc50311023e043800500460004047827523260792047c0190002021c00291c11b190126001808f010e001405e8019009102f600090d304ee02f201cc0870002434c01c40bd806e02ba055c45900ee475404687bc811f139400084af008a032c04740878d76021c000408f81561232043d0d31529016614e9105004100e6002800124ee383a011d0cf0001002e05491ca80034c04002800100b20b3400086bb00b1000600280010016008c0c9402d8356052489a816f0762130408940238016006400081a48017002c468800b075a00b40008005001613941588b4f0006008c3d4808e8047002c01680050002340405e8cd51982008c69286031e8e00e469482eb112d00b635d802c8073139426882bd056237342b7815713e100b600588d10045002e002802d00020adc005402d8d76002a000c087000200e44688019000a1aec63580e7005a39d2073c00500323b4424d82670546022e17f8146810f00e42728c8f0116000c12e808e807300e404380fb0001023e2728c8f099a0af4347917904b1022e04780e700020bb424d88d101723d1c04540fb800a0c22047c0e7010e03ec00280391b3638fc0288d73011e0bfc13c40fb81ce021c01c80010936001407d814d09da12c4268849b057a0c743eb414d80a2001417f849b078a11ac426886d239246f207dc2ed017235e46a688e90c0605a40cb904f0fe6078c43781d081cf021c01c80010d7a06040028da2817b1394054814c8073000401c80938d76006400280498d7a3c5a01cc0390002000c0028c8f09ca021c02482a7054a069c04980e7017a012a073c2a700060ff40bb40bd84f202f431283a3044216146e9409381f63a0c1d18221018e09b2024c039093644943128003191e1394771403980f600041768f47007202e424d808a8073021c0008039000a012201cc0871e8e00e40008093054a000c00286bd04863a1a049c49b000a449403f92270c4a1f143df8507100221ac7f0818302462a7406f8e830656099c91e914a8117128c0ea40878d76000201cc07b00020bb40028039017223a40cb8f470d76097c03e87c30f7e1fcc435801f248a135c58f80fb2536390a01ccf4700a2139464780010936001447684a30cb6493429c86bb010e451c01c804909ae000c00285f5067a0a9c1528e6105ca3eea01cc00501f6023c95c822302d61f0c3df8f5b10d600e2043c0010936001459b807d22fa1f0c3df8f5b10d6021c7f08048810f001407d808f00734dd4795400b8046061c3a9803903d2008c0c3800100b2002c00281dc8017021c24980050116002c6918d2507ae4ebc65e400ba49a149c16080050016059c8ea87bd10c2039c69484d70ae2160c0c492a90baa1d2c0498cc117224d6a073d1d50f7a4934293807708b2136435b8d2b011b2184046408b88ca00a466b4087800a021c0d891d51f9e07b2043c00519a207b443587bf275e041a01cc187000a14d42708051243607242484023800a006400081d9030e06a40c380870072061c0008621011600646898023036102362b8930d2299022e04381e9030e000402c8621000a039c00c808d1942340467c934f09b2022a046c2d3274e005c186808d09b206ca046c2d3274e005c1868011040e006c1a483b10566295485380e702d2180c00c808b194a34545a08cdd23aa15c415491d70f8a49844008467233e08a2045c2d3274e005c186821306920ec41d982b314aa039c647934305ae06e404684931e620c3c925838f0c26022c33d408d8c06) (ReplayFast.packedGroup 6 0x11c02884e5013e065c64780711d964d5400380e70bf20aaa038c11f026901a664782b90b72031a031c03f09ca014400e8063059601a415d82bd0572001c01180b9050a0124096809f102a065c3f9929b0bf23d1c11b406980c61394034829500e223441d6825b056101c603182950b720b8401180b91e8e0144272809f050a323c07b802100620124038805305e501c67658145000e05a415189ea80d316e403182cb09ca01446478005003a4a0c14e80111ae601c401180b9050a012411b8069013e17e47658197000e4a6c91b812c80e3014414e82131ae616e427283ad056201c439f8b9080e3139402885910dba13fc17180d12499018e27291eb11ea02e446882b1057a052c14d403f85da40741698621007e006400293a706920acc1678017026e018c0c4403f807e014464782ed0c420b4c1a482b300c735cc03180f2807f0074002803f05da1884169901d067247543e087b5109a01c40bb90a7274e0d24159801b002e004410880ad092602d428385210a262ecc0c686250e821a2205ac2110022006c15980d30252467c9b483b1272e02d2069c0110036495c06e826907ca4e5a056d17d08d21894283910d0d12029420e86ed06d101c6169849724b63d341aa8469020609843128507214e4e9c1599257061e11cc344403fa03a00fc142815d02d20cfa01fc16b067e045a00ec15b260208b400e807104120a1c11791d1037205842bb8079024621d41758203028e06d4307800503da116417482ef0132001c15380810f7a1f0442a884d015a124c2348b930c4a08ec04986271e8e069426e87cf0cfe1a4c01f40ad84120a1c11791d103720584175820305d2183c0da887502460264003857704120a1c0a3812305d20bac0638093029a1d3c21b82a525de1f143e1883b1eb60ab42d483d90732141c195856d24ae1cbc7d6829e81330aec0c18a5501a502462c581bd09d200142f88c3506f6055405c801509a23fec11e877a80e3052400e822f015a051c03882bb057a001c05c8435164a114c1884071803a08bc05681470292056c17482eb14aa04240498071001a005c14c829d05ca024404c919f23720a1c0b382a513ca27ac4fb81cd14120f7c229410985d20bac063c63f047501c600281ed260208b40ad801d045e02b452a8f47034a13740a3917b029213a422c82e905d601c431286331f5e197411e84d10d060a1c05c807702ce0a948ea8bb3141a28443de86930b2d01c600e822f015a051c980822d029213a406384d111a237340db8071047a001c118811908a60a8c18b40c7828e052400e822f02b60a1c05c816723aa4a3c3e181970fe6079c0a64071803a08bc056814702b60524274930909a223440158dcd036e08f400391830462053408c845307f60a8c00d860500e22b22056c005274e04fc19d401d800a4c0411682e905d6056c00e901d06920acc169806b06760a1c0e1806383e60d0c1d985210319007600281ed09be15c4174811305de0bac0a380ad050e058c00382bb1d9606e400e81490bf249bc08e8b3501e21bdc33f867d06e21f2a00ec459028e02b41438163000e0ba417582bb1d96007403b800503da018c04992ef054a1ef4084914c80c7031c95380630475042600281ed0cfa19fc0b18007030607140a380ad050e0ba417582bb1d96007452a8065233e15c408982ef010228e43e181091eb61f441b783718a12142c3d54163828e02b41b88286815b15c4268820911a20eb415e8149000e06e40b185f9086a06740564371854e4a4c0a6436f8b4a17dc0a6436186c20954869815a851f0a3c010436d8d364a821b4d19f01b90d7e1af82ce86cb07a41b0c6b904710d6e4688006825b099c071405386b60d9c029812c86bf1ae413c40c381ba037c061932a831b06343754355892e11aa1a9c1a301790d4613c86b900450d3e877803883e7144c0f9434d8ae23d8a1a3c1a304690b0e38b8719090e0b0a1a2c005040906b6424888d035a11b21a1c0c505a60acc1a493a72686295416b814500222ad219fd3af000d0cf6167813703110cee86981ed026e069219cc2c1026e07820e1d0d30372045c1a493430732065c0838fbd20e1025611981ef012a069a079cc8f09ca0acc1a493a7268603dc008841d03860d6c07980fd272a493441986610d110cd6103888686670a9c93d4331a4ce002497a42c98592016a197c26721ba0892196d123030d0ca621d843514c90c9e323823a863f0aec02c403f890611fc01f824085b310d412582fb0d422cd2141c267054a092e34b82fa83e714cc18240d5a3aa035208bc16703e5033608b8129233e0b648374075804a01ec19f8283019a01d431280db0496055c2838bb281a7034c100431da2020a1a18dc45920f50c662248006862f2b1c5624315a4ee051a0fcc58503f10b4616881f88623065469989ec82bb05740b3827c861f0acc1874309800e043c0e440ab8bf202aa034c4e500d100b61e4802c8503170418c40278502009a183c2b910ed00de2e3803683f727f40fd41eb8b0e07aa182c58d24d90c0647b8300809f0c9c02740ff865203fa181cd7b10ad038e21a82a305f5000600080e285ff00041a6414f8002053a17ec00113dd0be60008ba485df00045a142eb80022d12174c00116910b9e0008b9e85bf000463b40078002001a16ec00116e50b560008b70859f))) (q (q (ReplayFast.packedGroup 6 0x124c0338091054a05e4093801300ea010c02b806f03920a4401c809781a2039a03ac49324ee01d2048d27700b2055c017862522fa124c009812702f2019c03e87bd10c21f144008075008a465c331848d04c2049c01286250cda15a42b6852700be17cc070832b045607241a7931b01cd019e02c8157005e000c02b806f0c4a49dc8be849300fa1ef43ee87c510020114137804b004e00940bc8013232e023c15782ff04c20242009c4e9008a049c456917b232e19b42b4856d0e42177c2ee85db058e3ebc5888013071900be02c91c105ba006415d8065032205e413e8067095e0b1c02b806f24ee470414282370bf20b3c26f8577024e433c01782cd05aa01640ab8045232e19b42b485270baa218407c81ac80cf01648e0819102f209f415d806514aa049c01291c1219e00bc00c90d324ee0a1416e8045058e3da4030828b095e05fc11b80fd012e11540ce80b280b3462c05d801b1e8a0114012824f022a000c8e0927700ae027c037812701be0cac02c8285003209f40ae81f10092019c00382a3086a034c0a890fa80cf0cdc0334059813e049c06f805700de462c00d8f45008a00941278115015a016419b80a10aee01140129277020e1ef43ee831e81430b9c033cfad00cd016604f805700de02b409380df0656462c05d801b1e8a0114012824f022a000c00382a701021ef43ee80ed086a20e41cc805905ce028202cc057013e01bc0038003054e434c0568081024e037c08a8f452316006c05d87bd0fba03b421a802524ee01142bb921903320a9c1958839073202043de87dd25060a7c02c92c905ca2d2c51e8a8501ca2a22076c045004a093c93b826f055e43ec069c3990143028414f409fa31602ec00d8f45008a00941278115238249dc13b80d304de0a1411982af03e203dc2bd808f000e0bf44b387bd0fba05041cc809f053d034e93b91c11e8a462c05d82770036034c00c823704fa03b43ee87ef01ee001c17e819d238203fe080827881ef0aec7ea80fe81db06742bd901702860bf41cc811081a7000c7a2918b0176034c93380e983a2037635c81be81a7000c13b81ef04ee022e35c82348007434c00191c10046034c003824503e2032c04587bd0fba03740f180e90f8a20040fa8127008a0094010820721a646bc06540e9817603141cb81b081bb470486980230006034c003824503e2032c04587bd0fba00940b2862124ee015c13b804100de06c40ca812710ea15dc06e80bb027a065c06ac0a11621034e86982bb00ca091431082c700ae434c867826d05762954122862100ca04940c8806f02ae0c040d891c10046097c1298003049a078c068c5f9024e49dc25780f901e102d607581271ed246b492b40ada4ee045c17c8c2d000d0286022809f85ca0b840304097815a008a048d05300b1022e0b2923a80df0d840f4406da1a6164c0e2805480c7074409b81b280ab00fc00293010bc6086c102805504da40749d38137005e005c11491d51ae61f0c07982231eb620941a14055807e00149808047840a1ae4110403f807e011c00e805500c6134400288d1075a00ac0a791b9012e064c01c81c9092e137403c857700da0d54037884880db001401c8291056a116431281b70e9602f4302920f0b4e14242858a671119018e031821902ee031c0c9406380c60124034c2dd0032031a031c497000a01dc021816723aa340c8be87bd0f8218943da8f4d24b60984082812100bb21542858509092e116414880392502137495086cf0f9e4c0c3258575048101561378bc7018e023a01fc047007e007402a81e103ba448c14288d1000e0a8c0454055808e00fc00e805d0f7a20443d887f9106a21248ea80551e9e062446884d1057a001c151812d066a0cba02ac01d0112008c0c088d1075a11ac01e8007029e06c431281b700aa1d2c000924880bb011c01f8005003a018c034808904be008c0c083ad09ba027c0d84055857a1344036805d0c4a1ecc612805480d321540488267000a116403480b909a2028446880070546022c0d483ad036601e42bb82f70c4a100410382250ffa204c096824b0d421f3a045c267092e022a050c43506b501a642a80910b72099c10a800500d20a8c00388d1014102b621d827881430b3c00c81891d96125c26e827d013f01e42bb806e8123001415d82bd000e0b3c0c4849725423d3c3dc88170d3604b2031c215008e00fc002801d00ee01ec8ea80b90f8a1f1c40b806304ce0a9489181a900d20aec003812d086a0b6414181b30d420c6c59281a680d329544ff828d070a0e2c1c98a0514120ca45074063803a47543e087c31eb61ed401f807b0172059c021807710c2215410a8047000a11642a382450112097c0c0917d1a063d2c367803d09ba496c3138507043e087410b852701da1e840818063057627ac7658a05015e06c41f280e9140e090409c834c80c701ec05c80632592114c0008a1480c701ec05c85670c26114c00080910621011e01f8005003a018c03d80b9008e077412f91d50f7a21847a384a303c615c42fc84df2551011e002807b01720144272809f032e02841658077191e116406a87c50f7a1f0c40b87f3008e01a40968007057623dc765807080d321841608f47094608cc926857109be453429386950bb1011e034808f00d20144272809f032e011c15d8007055617e47a380e6808f) (ReplayFast.packedGroup 6 0x14d40d480c122da007401c805901ae0b3a02cd12321a20812013c005087a06d430785eb0a6a3b5c2b7816d018245b400e805d00b2099c0c9808703920184024816124061ef43e087b5109a009a030c60f036a030406b405d8c1e3b5c0da80c100964b1402dc1d72151016621e81b50c1e17ac29a8ed70b12030496281eb22da007402586b902ea02f406b8faf04f21a1c34582a5074a0884027c2bb052d012e0028621056e1ae415f4047892e1b3c2428f4b08d211ac1238cfe808b05d413c80bd224202ba017c14d000249dc0ec400f8ef6070400740218042039a013c45b007a01dc09887dd0392434407d849722fa496c23492b100b90086891822280370d6c104802100ae0152008c02b0a0a08241ad81dd0042015c15e915f00aa0952007c4230145002601482be80030084003802505920094010800700120004274858b037a3ffc022830d0b7e0eac17282e10192055400780608003002400280250002141c0108007005e0eac087806f02ce23dc07782bb053a006c008809b219e000c03e8d0317661f0c24986251eb6013c0138250805f0b7400c80090042001c15d8eca8013001401280010012146c0374009804a012c017804b04fa05742fc819d000a0b3c26f8079008e012416682d5004a000428380210256430c4468891001202fc3ee88611f3621340e3834b241619f428f8739000620c42368629104d012e0ae80250002141c02582ff00b601642d2405b838a225c3e3810680b3164c0e2801e8097012c0ae80250002141c010807d0f863d6c02d8c470c0a001c15f827500b1016e00280e880970094869804b03c609143108021000e016615d8065058d012e01280010a0e2eaa023d0ef0049009e16f86d504e1009600e80211526001a010c025004e051c01090a70125009e012800503da1ae40a64025804e0092020cc8f02ed009e28d8000804b00840138087004a47040244025a1a6032c0008507054e009495d4027876e011410680eb03a607c2012c7c31eb60d4a010c1c50042146c00082eb004a001427c833b09ca0e0c07940258042146c0008025050e0aa40b281c50172020401387c303721fcc28d8001028e0bac27c822f186e0532012c7f700430084002806e804300740008507008a08541db81c502d2009429081270a3e000c01082a1008e01ec6078b290f7a1f0c24987dd1eb6465c0d19129009601040ca80db017606fc0b4857701e2486487d85a9039e0f0451d404b80420a84000850700e6303c3e18f5b068d011e86980472382008a023c047238200be0178236808f0084000851f000605a428380450bf204ac8c48895112e124c8e088170fea465c130929b1daa038c0cb827d0596029406280eb09820a4c0aa40218002147c00181690a0e0114869805b0042008c257919704c200bc11b85f9025622544488897102e21343fa80e308da4a6c16588f8805f01142579197003200941278875119609ec61980d48043434c000851f0006016c010804502d2141c6078bdf16521f0c31284931eb6465c0d18261015e303c3e2883b102e05a421a80e305961a243a583cb07a9009e01381650639009e8808027000a133419d84e503f1009e1db8147086a05ec8244021876e07d415180228027164c8e080548007000c1368005008d000e105834500d6086c09b822909ca01b414082268003001400980070006008415380452382016493b8001032a03ac1038157041a009c047807d0f8a200405a4027808a470402c801324ee00040ca80eb041a0104003800300420a9c0628025024e0384195820700ae01bc0ab843500fe1f143e18817100220ec3f983cf07b21cd401380b501cd009e1cc8435054e065409981570bf20aac0ef81970342067c5d183a7098220c405287d5059604341be82fa8043470402c801324ee00040ca80c5004a049c070832b00ae01bc0038003050a10d40208027046e0d743a782788003004c02c815700064704867927704ee008410d82c1050a012c119845900fa05ec26f87c50f7a0abc40b83d121a649dc0228f6904c20004125402180b20084017800302f60372017c17b03a100868e0800304ee008416781ef023a0792010d1c10006004c003805904ee009c0ab80210f7a1fbc03e8237033a03fa013c2a3054e012400c81f080431f740228013238201640128277000e055c0138019046e07c40ce9017009202ec010802f0ffe1fcc07f402f824e0114033402780b2000c13b815700fa1f1440b808b0026001c0018435008a0cc489d824a802701640c8802f00b2055c00190cf008a004c105802701f60a9497787c50f7a200403a81d5004a049c0488067a276019a048c05700de15dc3ee8045063d01d6001805902ae433c01780130416009c07d805700de0eac97787c31eb61f1440082a5041649dc10d85e3008a0aec52a810b00ca0a7411182070022213c3a583210c4a04ec112404fa4ee0aec1a0810b0ade2c143a5801f24dd004e15d806514aa004c09380f500b205e4012802f0086015c03781570006011403e87c50f7a20043ee84af232e09840278075039200d414880390aee0c7c92b8ad510ea025a03ac2bb054a019c351829c80cf081c8d59256809f0aec0328a5500b205e4012802f02ae000c93b804504de012c04782af0aee0c7c10391ab009d004e15d805902ae00bc001862522fa)) (q (ReplayFast.packedGroup 6 0x14010800f008a00040118003092e0094018833300fe001c150876127361ecc70f4031804a003c01180030086011400084970042164c018807b08f61f143de87c1107621543da884d1e9a496c863846b04c2040c28386250df60bc451091952482001c27c82fd065610d4153884707b220e490292750e6a18540cd40258c4200940634023a14600866ea8003000a0084011823f05be031a011c63f0086003c0228001092e085403b803d02ce47548be8d030f8a1ef43e087c30a0e142441d88550f6a21343f98f4d24b6011c130826b04ca040c082871905e24904003832b086a0a9c1ec88390c2e166c98181f7209d008610a800f008a0004017803502ce475426e87bd0f8221543da8dd50006125c8be8d031e9a496c3268642801f008400781230c7e054c01880a725060ae4191803304762c143709135060d00860c2800f0062002c23d851b0c22048c99792b31f2e42ac917825900be441c107400f88f6003c26681850016146c30881230dce30c49c785bd035e4b249ce400fa60249dc006803d0016003c0178017004600dc2b88497000a082401a80150246012c18985f70ed2001c0108527009e141c3f683cd0039013e10480150016008c18980070306009431080df066e0aec52a80651e5a0dac1b3921f0185008626d86d724b1003e980804f001e49dc006800b0041003e980807b24ee003423d80050006125c8918043001e021c01c805d04fe0bd41d58006809f4c04104800b005209e2022c0050582007c35c81d8801f003c022404d801e07d2025c00f015d00ee00780b8806f003c1364035801e097a017c00f04a900b6007824c804b003c1224023801e078a00fc00f03b9007600781b08033003c0c04017801e032a00ac023001f01ac0078015046600147a38338802b003c2e380050672007c01481d8801f003c00a8019000a0742007c01905da1884002800f003a07ba007c005002e056400c8025000e0b4c7bb834900720e640078966804b001400c875300da07a200fc015009a14cc93484e5099218f41fb82d10d0d00661768621003a006400a80f280331a4400b82ed0c4200640ac801d012a493c3de87dd10b60d2a00ecf47000a0ce427c802480330054031401780d600141768011067a005431080f3000a0bb40088f4706790056853801502e2005c0d580b1001600b4091816f003209d416f8271006a07f41898318802f092400ac005002a005c00f801c804f428c001401f84ee428c0144017805e079200ac2ed0c4223b432d84e50076001402984a3003a005c12e8014803b001400e8f47004d007600e801f006e08e403681d8803b00744548f8903f60c2c617402f826e05d200ec01d000a007e11a82ed0c42025447684a3249a14e4014865b0c7a00ec00a401d803a007c30982ed0c4200bc98288ed0946493429c865b00761dfc1b5872f0ada141c80e8ae704f208e45d581d880770bb4310835705b60b5a017c03702ea04dc025401f85a6007401d801f0a9a00bc2b0924d006e025200fc01f0c2605cc57380050ef100ee01d804b800a079201dc2ed0c4204dc0ba88f511da06ec32d919e805f15642a68305003a0bb431084eb0e5a00bc3598773019900be37586532149009e19c802580da07a409b8186803b010409b826304e5005e020813704e5005601d91a6801f3ef41a5400d801e003404982eb05d2002c01783270051003600e82e900020bac2668149031600341438015028e0a94003802f086e005c195800d050e00040a4801d115606e40af89670f8a20ec1df83d8802f00040a486e700390056000806b0291003600680a9001f00940a4400d901e0072005c04b000a06d42748027186a183c02780a900162e6c63f800f002a003400b8083047a0a74097808503fd013e0278005059e4cdc1a8404f800a013c8b68593003a4cdc02d8059004e30d4030825f035208148919283007101868b6804f0b26007402d8059266e183c013804b036a13a4030818104da022426e806723a2048c0d8816101022ca47ee87bd0a0e189442a86430d9e192429380b70bd20fac2b34067800a4cdc030860f004e30d438e804b036a13a415092830536032c21181f50ef6046c2c492eb013101860028027186a018415286b900cd01760c981c909ba480c02e8b3480cf4a0c05e4061a2da013c2c9801d00b6016403f86b9051205d411084dd00ba2cd48e881be80bb12cc3e0884d0f7a215401e83552246431c161937c80b3001401381b500b1016e002860f004e1c7402581b509d249a402d86e30b1208f43ba92eb0236373c1ac865d08dd016e0028027186a0172027c4e9009e016c2bf91f480b7001499b805a80bb1dec7fd8423203d016e1b28254809f06d402782770486183c054904a809f009c00281b5009e01660288ffb0ef616240be404f809e016499b825480b3016c002916d0afe18347f18527266e097c0c0826d0112016202dc04b04060c52027d16d009e09dc00e404f809e09dc1968226809f00140138c3504ee013a02cc4cd06061b3a027d283010d009e0138005087a4cdc8b6804b03d606d430792c501823b5c2c485eb0a4e14d412a816d036200740c0803d00b209b431a81db009e1a1a02cc18104be022406b92590046215c7d781610f7e47843454027836a183c76b80c1258a012c02d8005087a183c01381b50bd6) (q (ReplayFast.packedGroup 4 0x24001800503b208d40f284df001a08e400d80ab04f10036476865509ca001c020809c801347ec27280070082002c01488ed0caa002400682390dce4cbc3858256801b003c8fd800b0052082400380410946493429c800904f249dc0068077046a00140f284df0a4e048c22c80510ae2031c05e82a504ce45cc3e287bd102e21848a6808d0d2a092c2f985d9084e065c47a82011f5a055c397856d0a0e0364067828f039500268fd800b0011003e8fd800b00520882003c007001e004400a400fa602003c02280070006004c00b87f7000e00141af40178002015c00e80011e9e1ec442a87b9102e001424b835b003604b41b681e88027000c009801724fe003c0228001000e015c00ec03f0485005e0038c4900d1004e003800f0092004c6e6818f010d001e00780450002015c0038017003a4c040019123007e021a00ec00f008a001c00b80270b26000403b845b092e010c89180050072137400e87bd0f8221543da884d0c86481492d90c708d6185408286fb00450076199924f0611005e003800f008a005c01091d5005e493c03f801d021e0132010c007002e00b40078045000201dc22d87bd0f8221543da884d000a4c0401a800309ba125c92d90c708d6481408286fb0c4e00842c980239f46071c0cd40218002015c01f802e800f) (ReplayFast.packedGroup 2 0x2001c00281a900321ae40ba4001800647ec000800b0052012a000c003003e000402b84e5002200ec038838300aa00ba001d1fb0012000c0028f4709464934293800d064a0b141b18bc7143e0adc01584df05ba00ec03880ab11aa08fa006c4a3249a149c8fd8f470052)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok33578 : (runProg 6 (evenMask 217) (s33578,get4 s33578 0) p33578).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H4_R1_H3_R1_H3_R1_H4_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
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
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z113 := (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))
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
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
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
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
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
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z673 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z675 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z685 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z686 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z699 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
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
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z725 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z727 := (m.upC 14 0 [15, 12, 30] (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z731 := (m.upC 14 0 [15, 10, 46] (by decide))
  have Z734 := (m.upC 14 0 [15, 30, 46] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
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
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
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
  have Z887 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z890 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z909 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z914 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z918 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z935 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z938 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z947 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z951 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z973 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z977 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1006 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1069 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1073 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1079 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1092 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1106 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1109 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1112 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1123 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1130 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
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
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1233 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1239 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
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
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1331 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1360 := (m.pinC 26 0 (by decide))
  have Z1361 := (m.pinC 26 1 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24] (by decide))
  have Z1365 := (m.upC 26 0 [27, 10] (by decide))
  have Z1367 := (m.upC 26 0 [24, 30] (by decide))
  have Z1368 := (m.upC 26 0 [24, 18] (by decide))
  have Z1369 := (m.upC 26 0 [24, 10] (by decide))
  have Z1372 := (m.upC 26 0 [30, 10] (by decide))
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
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1451 := (m.upC 28 0 [29, 30, 60] (by decide))
  have Z1457 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1463 := (m.upC 28 0 [30, 12, 60] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1522 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1523 := (m.lowC 29 0 [28, 31, 25, 13, 61] (by decide))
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
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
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
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1610 := (m.upC 31 0 [30, 29, 63] (by decide))
  have Z1616 := (m.upC 31 0 [30, 15, 63] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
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
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1894 := (m.upC 36 1 [38, 32] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2155 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2159 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2162 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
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
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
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
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2350 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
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
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2403 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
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
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2564 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2578 := (m.upC 49 1 [51, 53, 57] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2581 := (m.upC 49 1 [51, 57, 33] (by decide))
  have Z2582 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2585 := (m.upC 49 1 [53, 57, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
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
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2714 := (m.upC 52 0 [54, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2816 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2867 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2868 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2879 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2919 := (m.upC 56 0 [58, 60] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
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
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3161 := (m.upC 61 0 [60, 63, 45] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3215 := (m.upC 62 0 [63, 60, 30] (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3281 := (m.upC 63 0 [59, 55, 47] (by decide))
  have Z3282 := (m.upC 63 0 [59, 55, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3287 := (m.lowC 63 0 [62, 61, 59, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3340 := (m.bitC 2 0 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3343 := (m.bitC 2 2 (by decide))
  have Z3347 := (m.bitC 2 4 (by decide))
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
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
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
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3483 := (m.bitC 16 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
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
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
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
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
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
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3891 := (m.bitC 63 4 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z4000 := (m.poolC true [7, 25] [32] 0 1 (by decide))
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
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 49] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4264 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4268 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [19, 49] [32] 0 1 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4313 := (m.poolC true [21, 22] [4] 0 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [21, 49] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [25, 49] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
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
  have Z4640 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [47, 49] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [47, 50] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [49, 59] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [49, 61] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [49, 62] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [50, 59] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 61] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [50, 62] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 50] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 49, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 49] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5874 := (m.poolC false [3] [24, 58] 0 1 (by decide))
  have Z5894 := (m.poolC false [15] [24, 58] 0 1 (by decide))
  have Z5898 := (m.poolC false [17] [24, 58] 0 1 (by decide))
  have Z5906 := (m.poolC false [23] [24, 58] 0 1 (by decide))
  have Z5918 := (m.poolC false [34] [24, 58] 0 1 (by decide))
  have Z5919 := (m.poolC false [34] [24, 58] 1 0 (by decide))
  have Z5930 := (m.poolC false [45] [24, 58] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [24] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [58] 0 1 (by decide))
  have Z5965 := (m.poolC false [3, 12] [24] 0 0 (by decide))
  have Z5966 := (m.poolC false [3, 12] [24] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 12] [58] 0 1 (by decide))
  have Z5969 := (m.poolC false [3, 15] [24] 0 0 (by decide))
  have Z5973 := (m.poolC false [3, 17] [24] 0 0 (by decide))
  have Z5981 := (m.poolC false [3, 23] [24] 0 0 (by decide))
  have Z5982 := (m.poolC false [3, 23] [24] 1 0 (by decide))
  have Z5985 := (m.poolC false [3, 29] [24] 0 0 (by decide))
  have Z5988 := (m.poolC false [3, 29] [58] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [24] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [58] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [24] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [58] 0 1 (by decide))
  have Z5997 := (m.poolC false [3, 39] [24] 0 0 (by decide))
  have Z5998 := (m.poolC false [3, 39] [24] 1 0 (by decide))
  have Z5999 := (m.poolC false [3, 39] [58] 0 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [58] 0 1 (by decide))
  have Z6005 := (m.poolC false [3, 45] [24] 0 0 (by decide))
  have Z6021 := (m.poolC false [3, 54] [24] 0 0 (by decide))
  have Z6024 := (m.poolC false [3, 54] [58] 0 1 (by decide))
  have Z6025 := (m.poolC false [3, 63] [24] 0 0 (by decide))
  have Z6026 := (m.poolC false [3, 63] [24] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [58] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [58] 0 1 (by decide))
  have Z6041 := (m.poolC false [5, 15] [24] 0 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [24] 1 0 (by decide))
  have Z6043 := (m.poolC false [5, 15] [58] 0 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [58] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [58] 0 1 (by decide))
  have Z6053 := (m.poolC false [5, 23] [24] 0 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [24] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [58] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 29] [58] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [24] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [58] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [58] 0 1 (by decide))
  have Z6069 := (m.poolC false [5, 39] [24] 0 0 (by decide))
  have Z6070 := (m.poolC false [5, 39] [24] 1 0 (by decide))
  have Z6071 := (m.poolC false [5, 39] [58] 0 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [58] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 45] [24] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 45] [58] 0 1 (by decide))
  have Z6081 := (m.poolC false [5, 46] [24] 0 0 (by decide))
  have Z6083 := (m.poolC false [5, 46] [58] 0 0 (by decide))
  have Z6084 := (m.poolC false [5, 46] [58] 0 1 (by decide))
  have Z6093 := (m.poolC false [5, 54] [24] 0 0 (by decide))
  have Z6096 := (m.poolC false [5, 54] [58] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 63] [24] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [58] 0 1 (by decide))
  have Z6233 := (m.poolC false [12, 15] [24] 0 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [24] 1 0 (by decide))
  have Z6236 := (m.poolC false [12, 15] [58] 0 1 (by decide))
  have Z6237 := (m.poolC false [12, 17] [24] 0 0 (by decide))
  have Z6245 := (m.poolC false [12, 23] [24] 0 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [24] 1 0 (by decide))
  have Z6249 := (m.poolC false [12, 29] [24] 0 0 (by decide))
  have Z6258 := (m.poolC false [12, 34] [24] 1 0 (by decide))
  have Z6261 := (m.poolC false [12, 39] [24] 0 0 (by decide))
  have Z6262 := (m.poolC false [12, 39] [24] 1 0 (by decide))
  have Z6264 := (m.poolC false [12, 39] [58] 0 1 (by decide))
  have Z6269 := (m.poolC false [12, 45] [24] 0 0 (by decide))
  have Z6273 := (m.poolC false [12, 46] [24] 0 0 (by decide))
  have Z6285 := (m.poolC false [12, 54] [24] 0 0 (by decide))
  have Z6289 := (m.poolC false [12, 63] [24] 0 0 (by decide))
  have Z6293 := (m.poolC false [15, 17] [24] 0 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [24] 1 0 (by decide))
  have Z6295 := (m.poolC false [15, 17] [58] 0 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [58] 0 1 (by decide))
  have Z6301 := (m.poolC false [15, 23] [24] 0 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [24] 1 0 (by decide))
  have Z6303 := (m.poolC false [15, 23] [58] 0 0 (by decide))
  have Z6304 := (m.poolC false [15, 23] [58] 0 1 (by decide))
  have Z6305 := (m.poolC false [15, 29] [24] 0 0 (by decide))
  have Z6306 := (m.poolC false [15, 29] [24] 1 0 (by decide))
  have Z6308 := (m.poolC false [15, 29] [58] 0 1 (by decide))
  have Z6310 := (m.poolC false [15, 33] [24] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 33] [58] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 34] [58] 0 1 (by decide))
  have Z6317 := (m.poolC false [15, 39] [24] 0 0 (by decide))
  have Z6318 := (m.poolC false [15, 39] [24] 1 0 (by decide))
  have Z6320 := (m.poolC false [15, 39] [58] 0 1 (by decide))
  have Z6325 := (m.poolC false [15, 45] [24] 0 0 (by decide))
  have Z6328 := (m.poolC false [15, 45] [58] 0 1 (by decide))
  have Z6341 := (m.poolC false [15, 54] [24] 0 0 (by decide))
  have Z6342 := (m.poolC false [15, 54] [24] 1 0 (by decide))
  have Z6343 := (m.poolC false [15, 54] [58] 0 0 (by decide))
  have Z6344 := (m.poolC false [15, 54] [58] 0 1 (by decide))
  have Z6345 := (m.poolC false [15, 63] [24] 0 0 (by decide))
  have Z6347 := (m.poolC false [15, 63] [58] 0 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [58] 0 1 (by decide))
  have Z6353 := (m.poolC false [17, 23] [24] 0 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [24] 1 0 (by decide))
  have Z6355 := (m.poolC false [17, 23] [58] 0 0 (by decide))
  have Z6357 := (m.poolC false [17, 29] [24] 0 0 (by decide))
  have Z6358 := (m.poolC false [17, 29] [24] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 29] [58] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [24] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [58] 0 1 (by decide))
  have Z6365 := (m.poolC false [17, 34] [24] 0 0 (by decide))
  have Z6369 := (m.poolC false [17, 39] [24] 0 0 (by decide))
  have Z6370 := (m.poolC false [17, 39] [24] 1 0 (by decide))
  have Z6371 := (m.poolC false [17, 39] [58] 0 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [58] 0 1 (by decide))
  have Z6377 := (m.poolC false [17, 45] [24] 0 0 (by decide))
  have Z6381 := (m.poolC false [17, 46] [24] 0 0 (by decide))
  have Z6393 := (m.poolC false [17, 54] [24] 0 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [24] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [58] 0 1 (by decide))
  have Z6449 := (m.poolC false [23, 29] [24] 0 0 (by decide))
  have Z6450 := (m.poolC false [23, 29] [24] 1 0 (by decide))
  have Z6451 := (m.poolC false [23, 29] [58] 0 0 (by decide))
  have Z6452 := (m.poolC false [23, 29] [58] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 33] [24] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 33] [58] 0 1 (by decide))
  have Z6457 := (m.poolC false [23, 34] [24] 0 0 (by decide))
  have Z6458 := (m.poolC false [23, 34] [24] 1 0 (by decide))
  have Z6461 := (m.poolC false [23, 39] [24] 0 0 (by decide))
  have Z6462 := (m.poolC false [23, 39] [24] 1 0 (by decide))
  have Z6463 := (m.poolC false [23, 39] [58] 0 0 (by decide))
  have Z6464 := (m.poolC false [23, 39] [58] 0 1 (by decide))
  have Z6469 := (m.poolC false [23, 45] [24] 0 0 (by decide))
  have Z6470 := (m.poolC false [23, 45] [24] 1 0 (by decide))
  have Z6473 := (m.poolC false [23, 46] [24] 0 0 (by decide))
  have Z6474 := (m.poolC false [23, 46] [24] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 54] [24] 1 0 (by decide))
  have Z6488 := (m.poolC false [23, 54] [58] 0 1 (by decide))
  have Z6490 := (m.poolC false [23, 63] [24] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [58] 0 1 (by decide))
  have Z6494 := (m.poolC false [29, 33] [24] 1 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [58] 0 1 (by decide))
  have Z6497 := (m.poolC false [29, 34] [24] 0 0 (by decide))
  have Z6501 := (m.poolC false [29, 39] [24] 0 0 (by decide))
  have Z6502 := (m.poolC false [29, 39] [24] 1 0 (by decide))
  have Z6503 := (m.poolC false [29, 39] [58] 0 0 (by decide))
  have Z6504 := (m.poolC false [29, 39] [58] 0 1 (by decide))
  have Z6509 := (m.poolC false [29, 45] [24] 0 0 (by decide))
  have Z6512 := (m.poolC false [29, 45] [58] 0 1 (by decide))
  have Z6513 := (m.poolC false [29, 46] [24] 0 0 (by decide))
  have Z6514 := (m.poolC false [29, 46] [24] 1 0 (by decide))
  have Z6516 := (m.poolC false [29, 46] [58] 0 1 (by decide))
  have Z6525 := (m.poolC false [29, 54] [24] 0 0 (by decide))
  have Z6528 := (m.poolC false [29, 54] [58] 0 1 (by decide))
  have Z6529 := (m.poolC false [29, 63] [24] 0 0 (by decide))
  have Z6530 := (m.poolC false [29, 63] [24] 1 0 (by decide))
  have Z6531 := (m.poolC false [29, 63] [58] 0 0 (by decide))
  have Z6532 := (m.poolC false [29, 63] [58] 0 1 (by decide))
  have Z6536 := (m.poolC false [33, 34] [58] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [24] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [58] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 46] [24] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 46] [58] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 54] [24] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 54] [58] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 63] [24] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 63] [58] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 39] [24] 1 0 (by decide))
  have Z6571 := (m.poolC false [34, 39] [58] 0 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [58] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 45] [24] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 45] [58] 0 1 (by decide))
  have Z6593 := (m.poolC false [34, 54] [24] 0 0 (by decide))
  have Z6596 := (m.poolC false [34, 54] [58] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 63] [24] 1 0 (by decide))
  have Z6599 := (m.poolC false [34, 63] [58] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 63] [58] 0 1 (by decide))
  have Z6605 := (m.poolC false [39, 45] [24] 0 0 (by decide))
  have Z6606 := (m.poolC false [39, 45] [24] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 45] [58] 0 1 (by decide))
  have Z6609 := (m.poolC false [39, 46] [24] 0 0 (by decide))
  have Z6610 := (m.poolC false [39, 46] [24] 1 0 (by decide))
  have Z6612 := (m.poolC false [39, 46] [58] 0 1 (by decide))
  have Z6621 := (m.poolC false [39, 54] [24] 0 0 (by decide))
  have Z6622 := (m.poolC false [39, 54] [24] 1 0 (by decide))
  have Z6624 := (m.poolC false [39, 54] [58] 0 1 (by decide))
  have Z6625 := (m.poolC false [39, 63] [24] 0 0 (by decide))
  have Z6626 := (m.poolC false [39, 63] [24] 1 0 (by decide))
  have Z6627 := (m.poolC false [39, 63] [58] 0 0 (by decide))
  have Z6628 := (m.poolC false [39, 63] [58] 0 1 (by decide))
  have Z6665 := (m.poolC false [45, 54] [24] 0 0 (by decide))
  have Z6669 := (m.poolC false [45, 63] [24] 0 0 (by decide))
  have Z6672 := (m.poolC false [45, 63] [58] 0 1 (by decide))
  have Z6684 := (m.poolC false [46, 54] [58] 0 1 (by decide))
  have Z6710 := (m.poolC false [54, 63] [24] 1 0 (by decide))
  have Z6712 := (m.poolC false [54, 63] [58] 0 1 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 29] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 45] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 12, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 45] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 46] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 45, 46] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 45, 54] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 45, 63] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 46, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 45, 54] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 54] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [12, 17, 39] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 23, 54] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 29, 33] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [12, 29, 39] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [12, 29, 46] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [12, 29, 54] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 33, 54] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 33, 63] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 34, 45] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 39, 54] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 45, 54] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 46, 54] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 29, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 29, 54] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 45, 54] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 46, 54] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 29, 46] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 45, 63] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 46, 54] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 46, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 29, 54] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 45, 54] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 46, 54] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 46] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 46] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 54] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [29, 39, 46] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 39, 54] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [29, 45, 54] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [29, 46, 54] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 46, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 54, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 45, 54] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 46, 54] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 46, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 45, 54] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 54, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 45, 54] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [45, 46, 54] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [45, 54, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [46, 54, 63] [] 0 0 (by decide))
  intro h2 h8 h38 h56 h71 h74 h85 h104 h108 h116 h118 h128
  have u2 := negOk (f:=f) (i:=2) (fun eq => h2 ((cell (p:=z) (x:=1) (s:=0) (by decide) (by decide)).mp eq))
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u71 := posOk (f:=f) (i:=71) ((cell (p:=z) (x:=6) (s:=1) (by decide) (by decide)).mpr h71)
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u85 := posOk (f:=f) (i:=85) ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mpr h85)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u118 := posOk (f:=f) (i:=118) ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mpr h118)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := (R u71 Z300 71)
  have u10 := (R u74 Z459 74)
  have u21 := (R u85 Z1042 85)
  have u27 := Z1360
  have u91 := Z1361
  have u37 := Z1871
  have u101 := Z1872
  have u44 := (R u108 Z2223 108)
  have u52 := (R u116 Z2647 116)
  have u117 := (R u118 (R u101 (R u85 Z2736 85) 101) 118)
  have u54 := (R u118 Z2753 118)
  have u120 := (R u56 Z2859 56)
  have u57 := Z2912
  have u121 := Z2913
  have u69 := (R u101 (R u71 (R u65 Z233 65) 71) 101)
  have good : Claims4 f s33578 := ⟨⟨⟨⟨⟨⟨(R u1 Z8 1),Z3495,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z826,(R Z4789 u8 8),Z826,Z826⟩,⟨Z1550,Z6449,Z1550,Z1550⟩,⟨Z2449,(R Z7410 u128 128),Z2449,Z2449⟩⟩,⟨⟨(R (R Z272 u2 2) u38 38),Z3715,(R (R Z272 u2 2) u38 38),(R (R Z272 u2 2) u38 38)⟩,⟨(R u116 Z1030 116),Z5135,(R u116 Z1030 116),(R u116 Z1030 116)⟩,⟨Z1787,(R Z6622 u104 104),Z1787,Z1787⟩,⟨(R (R Z2722 u21 21) u54 54),(R Z7556 u128 128),(R (R Z2722 u21 21) u54 54),(R (R Z2722 u21 21) u54 54)⟩⟩,⟨⟨Z560,(R Z3988 u8 8),Z560,Z560⟩,⟨Z1232,Z5760,Z1232,Z1232⟩,⟨(R u121 Z2106 121),Z6837,(R u121 Z2106 121),(R u121 Z2106 121)⟩,⟨(R u121 Z2973 121),(R Z7762 u128 128),(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩,⟨⟨(R u74 Z708 74),Z4448,(R u74 Z708 74),(R u74 Z708 74)⟩,⟨(R u27 Z1404 27),Z6084,(R u27 Z1404 27),(R u27 Z1404 27)⟩,⟨(R u101 Z2307 101),Z6995,(R u101 Z2307 101),(R u101 Z2307 101)⟩,Z3263⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3570,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z901,(R Z4842 u8 8),Z901,Z901⟩,⟨(R u91 Z1596 91),Z6486,(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨(R u121 Z2529 121),Z7444,(R u121 Z2529 121),(R u121 Z2529 121)⟩⟩,⟨⟨(R u71 (R Z349 u69 69) 71),Z3757,(R u71 (R Z349 u69 69) 71),(R u71 (R Z349 u69 69) 71)⟩,⟨Z1095,Z5191,Z1095,Z1095⟩,⟨Z1848,Z6720,Z1848,Z1848⟩,⟨(R u56 Z2816 56),(R Z7651 u128 128),(R u56 Z2816 56),(R u56 Z2816 56)⟩⟩,⟨⟨(R u74 Z603 74),Z4084,(R u74 Z603 74),(R u74 Z603 74)⟩,⟨(R u57 (R u27 Z1270 27) 57),Z5919,(R u57 (R u27 Z1270 27) 57),(R u57 (R u27 Z1270 27) 57)⟩,⟨(R u108 (R u74 Z2159 74) 108),(R (R Z6862 u104 104) u128 128),(R u108 (R u74 Z2159 74) 108),(R u108 (R u74 Z2159 74) 108)⟩,⟨(R u121 (R u91 Z3041 91) 121),(R (R Z7811 u104 104) u128 128),(R u121 (R u91 Z3041 91) 121),(R u121 (R u91 Z3041 91) 121)⟩⟩,⟨⟨Z734,Z4532,Z734,Z734⟩,⟨Z1463,Z6269,Z1463,Z1463⟩,⟨Z2348,(R Z7030 u128 128),Z2348,Z2348⟩,Z3317⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3614,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z935,Z4914,Z935,Z935⟩,⟨Z1635,Z6525,Z1635,Z1635⟩,⟨(R u116 Z2581 116),(R Z7478 u128 128),(R u116 Z2581 116),(R u116 Z2581 116)⟩⟩,⟨⟨(R Z429 u10 10),Z3823,(R Z429 u10 10),(R Z429 u10 10)⟩,⟨(R u118 Z1136 118),Z5442,(R u118 Z1136 118),(R u118 Z1136 118)⟩,⟨(R u101 Z1895 101),Z6777,(R u101 Z1895 101),(R u101 Z1895 101)⟩,⟨(R u57 Z2914 57),Z7688,(R u57 Z2914 57),(R u57 Z2914 57)⟩⟩,⟨⟨Z643,Z4224,Z643,Z643⟩,⟨(R u74 Z1353 74),Z5996,(R u74 Z1353 74),(R u74 Z1353 74)⟩,⟨(R u108 Z2252 108),Z6935,(R u108 Z2252 108),(R u108 Z2252 108)⟩,(R u121 Z3138 121)⟩,⟨⟨(R u71 Z770 71),Z4624,(R u71 Z770 71),(R u71 Z770 71)⟩,⟨Z1507,Z6312,Z1507,Z1507⟩,⟨Z2379,Z7334,Z2379,Z2379⟩,Z3375⟩⟩,⟨⟨⟨Z175,Z3661,Z175,Z175⟩,⟨Z989,Z5093,Z989,Z989⟩,⟨(R u101 (R u65 Z1703 65) 101),(R Z6571 u104 104),(R u101 (R u65 Z1703 65) 101),(R u101 (R u65 Z1703 65) 101)⟩,⟨(R u116 Z2676 116),Z7520,(R u116 Z2676 116),(R u116 Z2676 116)⟩⟩,⟨⟨(R u74 Z509 74),Z3862,(R u74 Z509 74),(R u74 Z509 74)⟩,⟨(R u85 (R u71 Z1186 71) 85),Z5606,(R u85 (R u71 Z1186 71) 85),(R u85 (R u71 Z1186 71) 85)⟩,⟨(R u101 Z1995 101),Z6800,(R u101 Z1995 101),(R u101 Z1995 101)⟩,⟨(R u121 Z2935 121),(R Z7722 u128 128),(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨Z680,Z4320,Z680,Z680⟩,⟨(R u91 Z1384 91),Z6048,(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨(R u108 Z2269 108),Z6971,(R u108 Z2269 108),(R u108 Z2269 108)⟩,(R u118 Z3204 118)⟩,⟨⟨Z805,Z4728,Z805,Z805⟩,⟨Z1530,Z6355,Z1530,Z1530⟩,⟨Z2418,Z7364,Z2418,Z2418⟩,Z3445⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3514,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R Z852 u21 21),(R Z4802 u8 8),(R Z852 u21 21),(R Z852 u21 21)⟩,⟨(R u27 Z1559 27),Z6454,(R u27 Z1559 27),(R u27 Z1559 27)⟩,⟨(R Z2460 u44 44),(R Z7426 u104 104),(R Z2460 u44 44),(R Z2460 u44 44)⟩⟩,⟨⟨(R Z295 u69 69),Z3721,(R Z295 u69 69),(R Z295 u69 69)⟩,⟨(R u116 Z1034 116),Z5145,(R u116 Z1034 116),(R u116 Z1034 116)⟩,⟨Z1812,(R (R Z6627 u104 104) u128 128),Z1812,Z1812⟩,⟨(R (R u118 (R Z2801 u117 117) 118) u120 120),Z7633,(R (R u118 (R Z2801 u117 117) 118) u120 120),(R (R u118 (R Z2801 u117 117) 118) u120 120)⟩⟩,⟨⟨(R (R Z587 u10 10) u44 44),(R Z4008 u8 8),(R (R Z587 u10 10) u44 44),(R (R Z587 u10 10) u44 44)⟩,⟨Z1239,Z5778,Z1239,Z1239⟩,⟨Z2122,Z6842,Z2122,Z2122⟩,⟨(R u121 Z2978 121),(R Z7774 u104 104),(R u121 Z2978 121),(R u121 Z2978 121)⟩⟩,⟨⟨Z712,Z4472,Z712,Z712⟩,⟨(R u91 Z1424 91),(R Z6100 u128 128),(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨(R u101 Z2316 101),Z7003,(R u101 Z2316 101),(R u101 Z2316 101)⟩,Z3271⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3577,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R Z908 u2 2),(R Z4861 u8 8),(R Z908 u2 2),(R Z908 u2 2)⟩,⟨Z1608,Z6494,Z1608,Z1608⟩,⟨Z2561,(R Z7452 u128 128),Z2561,Z2561⟩⟩,⟨⟨(R u71 Z381 71),Z3776,(R u71 Z381 71),(R u71 Z381 71)⟩,⟨Z1112,Z5215,Z1112,Z1112⟩,⟨(R u116 (R u108 Z1858 108) 116),Z6725,(R u116 (R u108 Z1858 108) 116),(R u116 (R u108 Z1858 108) 116)⟩,⟨Z2824,Z7658,Z2824,Z2824⟩⟩,⟨⟨(R u108 (R u74 Z607 74) 108),Z4128,(R u108 (R u74 Z607 74) 108),(R u108 (R u74 Z607 74) 108)⟩,⟨(R u121 (R u91 Z1296 91) 121),Z5965,(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,⟨Z2188,Z6876,Z2188,Z2188⟩,⟨(R (R Z3076 u44 44) u52 52),(R Z7842 u128 128),(R (R Z3076 u44 44) u52 52),(R (R Z3076 u44 44) u52 52)⟩⟩,⟨⟨(R Z750 u7 7),Z4552,(R Z750 u7 7),(R Z750 u7 7)⟩,⟨(R u85 Z1475 85),Z6293,(R u85 Z1475 85),(R u85 Z1475 85)⟩,⟨(R Z2354 u38 38),Z7296,(R Z2354 u38 38),(R Z2354 u38 38)⟩,Z3340⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3632,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u27 Z947 27),Z5005,(R u27 Z947 27),(R u27 Z947 27)⟩,⟨Z1646,(R Z6531 u128 128),Z1646,Z1646⟩,⟨Z2594,Z7501,Z2594,Z2594⟩⟩,⟨⟨(R u65 Z443 65),Z3830,(R u65 Z443 65),(R u65 Z443 65)⟩,⟨(R u118 Z1141 118),Z5457,(R u118 Z1141 118),(R u118 Z1141 118)⟩,⟨(R u118 (R u101 Z1937 101) 118),Z6782,(R u118 (R u101 Z1937 101) 118),(R u118 (R u101 Z1937 101) 118)⟩,⟨(R u57 Z2918 57),Z7695,(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨Z656,Z4252,Z656,Z656⟩,⟨(R u27 Z1367 27),(R Z6000 u104 104),(R u27 Z1367 27),(R u27 Z1367 27)⟩,⟨(R u108 Z2257 108),Z6940,(R u108 Z2257 108),(R u108 Z2257 108)⟩,(R Z3155 u117 117)⟩,⟨⟨Z780,Z4652,Z780,Z780⟩,⟨Z1513,(R Z6320 u104 104),Z1513,Z1513⟩,⟨Z2383,(R Z7342 u128 128),Z2383,Z2383⟩,Z3401⟩⟩,⟨⟨⟨Z187,Z3689,Z187,Z187⟩,⟨Z1003,Z5099,Z1003,Z1003⟩,⟨(R (R Z1734 u2 2) u38 38),Z6593,(R (R Z1734 u2 2) u38 38),(R (R Z1734 u2 2) u38 38)⟩,⟨(R u116 Z2683 116),Z7526,(R u116 Z2683 116),(R u116 Z2683 116)⟩⟩,⟨⟨(R u27 Z515 27),Z3868,(R u27 Z515 27),(R u27 Z515 27)⟩,⟨(R u71 Z1193 71),Z5671,(R u71 Z1193 71),(R u71 Z1193 71)⟩,⟨(R u101 (R u71 Z1999 71) 101),Z6818,(R u101 (R u71 Z1999 71) 101),(R u101 (R u71 Z1999 71) 101)⟩,⟨(R u121 Z2942 121),(R Z7733 u104 104),(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨Z687,Z4360,Z687,Z687⟩,⟨(R u91 Z1389 91),Z6060,(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨(R u108 Z2273 108),Z6976,(R u108 Z2273 108),(R u108 Z2273 108)⟩,Z3219⟩,⟨⟨Z812,(R Z4741 u8 8),Z812,Z812⟩,⟨Z1536,Z6362,Z1536,Z1536⟩,⟨Z2430,(R (R Z7376 u104 104) u128 128),Z2430,Z2430⟩,Z3460⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3545,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u85 (R u65 Z868 65) 85),(R Z4811 u8 8),(R u85 (R u65 Z868 65) 85),(R u85 (R u65 Z868 65) 85)⟩,⟨(R u27 Z1570 27),(R Z6461 u104 104),(R u27 Z1570 27),(R u27 Z1570 27)⟩,⟨(R u108 Z2474 108),(R Z7433 u128 128),(R u108 Z2474 108),(R u108 Z2474 108)⟩⟩,⟨⟨(R u71 Z332 71),Z3745,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u85 Z1070 85),Z5163,(R u85 Z1070 85),(R u85 Z1070 85)⟩,⟨Z1817,(R Z6672 u128 128),Z1817,Z1817⟩,⟨Z2806,Z7638,Z2806,Z2806⟩⟩,⟨⟨(R (R Z591 u10 10) u44 44),(R Z4024 u8 8),(R (R Z591 u10 10) u44 44),(R (R Z591 u10 10) u44 44)⟩,⟨(R Z1250 u120 120),Z5851,(R Z1250 u120 120),(R Z1250 u120 120)⟩,⟨(R u108 Z2145 108),(R Z6848 u104 104),(R u108 Z2145 108),(R u108 Z2145 108)⟩,⟨(R u121 Z2982 121),(R Z7786 u128 128),(R u121 Z2982 121),(R u121 Z2982 121)⟩⟩,⟨⟨(R u74 Z716 74),Z4496,(R u74 Z716 74),(R u74 Z716 74)⟩,⟨(R u91 Z1428 91),Z6237,(R u91 Z1428 91),(R u91 Z1428 91)⟩,⟨Z2325,(R Z7010 u104 104),Z2325,Z2325⟩,(R u56 Z3275 56)⟩⟩,⟨⟨⟨(R u74 (R u65 Z69 65) 74),Z3593,(R u74 (R u65 Z69 65) 74),(R u74 (R u65 Z69 65) 74)⟩,⟨Z920,(R Z4886 u8 8),Z920,Z920⟩,⟨Z1617,(R Z6502 u104 104),Z1617,Z1617⟩,⟨(R (R Z2567 u52 52) u54 54),Z7459,(R (R Z2567 u52 52) u54 54),(R (R Z2567 u52 52) u54 54)⟩⟩,⟨⟨(R u71 Z387 71),Z3783,(R u71 Z387 71),(R u71 Z387 71)⟩,⟨(R u85 Z1124 85),Z5259,(R u85 Z1124 85),(R u85 Z1124 85)⟩,⟨(R u37 Z1879 37),Z6764,(R u37 Z1879 37),(R u37 Z1879 37)⟩,⟨(R (R Z2855 u117 117) u120 120),(R Z7665 u104 104),(R (R Z2855 u117 117) u120 120),(R (R Z2855 u117 117) u120 120)⟩⟩,⟨⟨(R u108 Z611 108),Z4148,(R u108 Z611 108),(R u108 Z611 108)⟩,⟨(R Z1330 u10 10),Z5973,(R Z1330 u10 10),(R Z1330 u10 10)⟩,⟨(R u108 Z2197 108),Z6920,(R u108 Z2197 108),(R u108 Z2197 108)⟩,Z3105⟩,⟨⟨Z757,Z4572,Z757,Z757⟩,⟨(R u85 Z1487 85),Z6301,(R u85 Z1487 85),(R u85 Z1487 85)⟩,⟨Z2367,Z7301,Z2367,Z2367⟩,Z3351⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3639,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u91 Z967 91),Z5066,(R u91 Z967 91),(R u91 Z967 91)⟩,⟨(R Z1655 u128 128),(R Z6540 u104 104),(R Z1655 u128 128),(R Z1655 u128 128)⟩,⟨(R Z2619 u52 52),Z7506,(R Z2619 u52 52),(R Z2619 u52 52)⟩⟩,⟨⟨(R u74 Z497 74),Z3839,(R u74 Z497 74),(R u74 Z497 74)⟩,⟨(R u85 Z1176 85),Z5472,(R u85 Z1176 85),(R u85 Z1176 85)⟩,⟨(R u118 (R u101 Z1941 101) 118),Z6787,(R u118 (R u101 Z1941 101) 118),(R u118 (R u101 Z1941 101) 118)⟩,⟨(R u57 Z2926 57),Z7703,(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨(R Z668 u69 69),Z4272,(R Z668 u69 69),(R Z668 u69 69)⟩,⟨(R u27 Z1374 27),(R Z6025 u128 128),(R u27 Z1374 27),(R u27 Z1374 27)⟩,⟨(R u108 Z2261 108),Z6947,(R u108 Z2261 108),(R u108 Z2261 108)⟩,(R Z3179 u54 54)⟩,⟨⟨Z787,Z4672,Z787,Z787⟩,⟨Z1522,Z6342,Z1522,Z1522⟩,⟨Z2401,Z7348,Z2401,Z2401⟩,Z3432⟩⟩,⟨⟨⟨Z191,Z3694,Z191,Z191⟩,⟨(R Z1014 u52 52),Z5105,(R Z1014 u52 52),(R Z1014 u52 52)⟩,⟨Z1759,(R Z6600 u128 128),Z1759,Z1759⟩,⟨(R u116 Z2693 116),Z7533,(R u116 Z2693 116),(R u116 Z2693 116)⟩⟩,⟨⟨(R u27 Z531 27),Z3876,(R u27 Z531 27),(R u27 Z531 27)⟩,⟨(R u56 Z1208 56),Z5718,(R u56 Z1208 56),(R u56 Z1208 56)⟩,⟨(R (R Z2033 u8 8) u38 38),Z6823,(R (R Z2033 u8 8) u38 38),(R (R Z2033 u8 8) u38 38)⟩,⟨(R u57 Z2949 57),(R Z7740 u128 128),(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩,⟨⟨Z699,Z4384,Z699,Z699⟩,⟨(R u27 Z1396 27),(R Z6069 u104 104),(R u27 Z1396 27),(R u27 Z1396 27)⟩,⟨(R u37 Z2278 37),Z6982,(R u37 Z2278 37),(R u37 Z2278 37)⟩,Z3251⟩,⟨⟨Z818,(R Z4761 u8 8),Z818,Z818⟩,⟨Z1540,(R Z6370 u104 104),Z1540,Z1540⟩,⟨Z2434,Z7390,Z2434,Z2434⟩,Z3470⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3563,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z890,(R Z4829 u8 8),Z890,Z890⟩,⟨(R u91 Z1586 91),Z6469,(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨(R u57 Z2497 57),Z7438,(R u57 Z2497 57),(R u57 Z2497 57)⟩⟩,⟨⟨(R u71 Z343 71),Z3750,(R u71 Z343 71),(R u71 Z343 71)⟩,⟨(R (R u85 (R Z1091 u69 69) 85) u117 117),Z5176,(R (R u85 (R Z1091 u69 69) 85) u117 117),(R (R u85 (R Z1091 u69 69) 85) u117 117)⟩,⟨Z1825,Z6715,Z1825,Z1825⟩,⟨(R u56 Z2811 56),(R Z7644 u104 104),(R u56 Z2811 56),(R u56 Z2811 56)⟩⟩,⟨⟨Z596,(R Z4044 u8 8),Z596,Z596⟩,⟨Z1254,Z5894,Z1254,Z1254⟩,⟨(R u108 Z2155 108),(R Z6855 u128 128),(R u108 Z2155 108),(R u108 Z2155 108)⟩,⟨(R u57 (R u27 Z3015 27) 57),(R Z7803 u104 104),(R u57 (R u27 Z3015 27) 57),(R u57 (R u27 Z3015 27) 57)⟩⟩,⟨⟨Z725,Z4516,Z725,Z725⟩,⟨Z1447,Z6258,Z1447,Z1447⟩,⟨Z2336,Z7022,Z2336,Z2336⟩,(R u56 Z3281 56)⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3602,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z931,Z4906,Z931,Z931⟩,⟨Z1622,Z6512,Z1622,Z1622⟩,⟨(R u118 Z2574 118),(R Z7466 u104 104),(R u118 Z2574 118),(R u118 Z2574 118)⟩⟩,⟨⟨(R Z405 u104 104),Z3789,(R Z405 u104 104),(R Z405 u104 104)⟩,⟨(R u118 (R u85 Z1128 85) 118),Z5297,(R u118 (R u85 Z1128 85) 118),(R u118 (R u85 Z1128 85) 118)⟩,⟨(R u101 Z1889 101),Z6770,(R u101 Z1889 101),(R u101 Z1889 101)⟩,⟨(R u56 Z2868 56),(R Z7677 u128 128),(R u56 Z2868 56),(R u56 Z2868 56)⟩⟩,⟨⟨Z630,Z4180,Z630,Z630⟩,⟨(R u74 Z1347 74),Z5988,(R u74 Z1347 74),(R u74 Z1347 74)⟩,⟨(R u108 Z2205 108),Z6927,(R u108 Z2205 108),(R u108 Z2205 108)⟩,(R u57 Z3118 57)⟩,⟨⟨(R u71 Z761 71),Z4596,(R u71 Z761 71),(R u71 Z761 71)⟩,⟨Z1501,Z6305,Z1501,Z1501⟩,⟨Z2375,Z7310,Z2375,Z2375⟩,Z3357⟩⟩,⟨⟨⟨Z161,Z3645,Z161,Z161⟩,⟨(R u91 Z979 91),Z5086,(R u91 Z979 91),(R u91 Z979 91)⟩,⟨(R u37 (R u1 Z1666 1) 37),Z6564,(R u37 (R u1 Z1666 1) 37),(R u37 (R u1 Z1666 1) 37)⟩,⟨(R u116 Z2627 116),Z7513,(R u116 Z2627 116),(R u116 Z2627 116)⟩⟩,⟨⟨(R u74 Z503 74),Z3858,(R u74 Z503 74),(R u74 Z503 74)⟩,⟨Z1181,Z5508,Z1181,Z1181⟩,⟨(R u37 Z1961 37),Z6794,(R u37 Z1961 37),(R u37 Z1961 37)⟩,⟨(R u121 Z2930 121),(R Z7710 u104 104),(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨Z673,Z4308,Z673,Z673⟩,⟨(R u91 Z1380 91),Z6041,(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨(R u108 Z2265 108),Z6953,(R u108 Z2265 108),(R u108 Z2265 108)⟩,Z3194⟩,⟨⟨(R Z798 u8 8),Z4700,(R Z798 u8 8),(R Z798 u8 8)⟩,⟨Z1526,(R Z6347 u128 128),Z1526,Z1526⟩,⟨Z2408,(R Z7354 u104 104),Z2408,Z2408⟩,Z3437⟩⟩,⟨⟨⟨(R u37 (R u1 Z212 1) 37),Z3708,(R u37 (R u1 Z212 1) 37),(R u37 (R u1 Z212 1) 37)⟩,⟨(R u116 Z1022 116),Z5126,(R u116 Z1022 116),(R u116 Z1022 116)⟩,⟨Z1763,(R Z6609 u104 104),Z1763,Z1763⟩,⟨(R (R u116 Z2698 116) u120 120),(R Z7540 u104 104),(R (R u116 Z2698 116) u120 120),(R (R u116 Z2698 116) u120 120)⟩⟩,⟨⟨(R u91 Z554 91),Z3891,(R u91 Z554 91),(R u91 Z554 91)⟩,⟨(R u56 Z1219 56),Z5737,(R u56 Z1219 56),(R u56 Z1219 56)⟩,⟨(R u57 Z2080 57),Z6830,(R u57 Z2080 57),(R u57 Z2080 57)⟩,⟨(R u57 Z2953 57),(R (R Z7747 u104 104) u128 128),(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨(R u74 Z703 74),Z4428,(R u74 Z703 74),(R u74 Z703 74)⟩,⟨(R u27 Z1400 27),Z6078,(R u27 Z1400 27),(R u27 Z1400 27)⟩,⟨(R u37 Z2290 37),Z6990,(R u37 Z2290 37),(R u37 Z2290 37)⟩,(R Z3258 u128 128)⟩,⟨⟨Z822,(R Z4771 u8 8),Z822,Z822⟩,⟨Z1544,Z6381,Z1544,Z1544⟩,⟨Z2439,Z7402,Z2439,Z2439⟩,Z3488⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3508,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z828,(R Z4799 u8 8),Z828,Z828⟩,⟨Z1551,Z6450,Z1551,Z1551⟩,⟨Z2450,Z7423,Z2450,Z2450⟩⟩,⟨⟨Z287,Z3716,Z287,Z287⟩,⟨(R u116 Z1031 116),Z5138,(R u116 Z1031 116),(R u116 Z1031 116)⟩,⟨Z1788,(R Z6624 u104 104),Z1788,Z1788⟩,⟨(R u118 Z2796 118),Z7559,(R u118 Z2796 118),(R u118 Z2796 118)⟩⟩,⟨⟨Z565,(R Z3992 u8 8),Z565,Z565⟩,⟨Z1233,Z5767,Z1233,Z1233⟩,⟨(R u121 Z2109 121),(R Z6838 u128 128),(R u121 Z2109 121),(R u121 Z2109 121)⟩,⟨(R u121 Z2974 121),(R Z7768 u128 128),(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩,⟨⟨(R u74 Z709 74),Z4460,(R u74 Z709 74),(R u74 Z709 74)⟩,⟨(R u91 Z1421 91),Z6093,(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨(R u101 Z2310 101),Z6999,(R u101 Z2310 101),(R u101 Z2310 101)⟩,Z3265⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3572,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R Z904 u2 2),(R Z4852 u8 8),(R Z904 u2 2),(R Z904 u2 2)⟩,⟨(R u91 Z1597 91),Z6488,(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨(R Z2537 u117 117),(R Z7445 u104 104),(R Z2537 u117 117),(R Z2537 u117 117)⟩⟩,⟨⟨(R u71 (R Z350 u69 69) 71),Z3762,(R u71 (R Z350 u69 69) 71),(R u71 (R Z350 u69 69) 71)⟩,⟨Z1106,Z5208,Z1106,Z1106⟩,⟨(R u116 (R u108 Z1852 108) 116),Z6721,(R u116 (R u108 Z1852 108) 116),(R u116 (R u108 Z1852 108) 116)⟩,⟨Z2817,(R Z7652 u104 104),Z2817,Z2817⟩⟩,⟨⟨(R u108 (R u74 Z604 74) 108),Z4112,(R u108 (R u74 Z604 74) 108),(R u108 (R u74 Z604 74) 108)⟩,⟨(R u121 (R u91 Z1284 91) 121),Z5930,(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,⟨(R u74 Z2161 74),Z6869,(R u74 Z2161 74),(R u74 Z2161 74)⟩,⟨Z3052,(R (R Z7817 u104 104) u128 128),Z3052,Z3052⟩⟩,⟨⟨(R Z745 u7 7),Z4536,(R Z745 u7 7),(R Z745 u7 7)⟩,⟨(R Z1469 u21 21),Z6273,(R Z1469 u21 21),(R Z1469 u21 21)⟩,⟨(R Z2350 u38 38),(R Z7036 u128 128),(R Z2350 u38 38),(R Z2350 u38 38)⟩,Z3321⟩⟩,⟨⟨⟨(R Z113 u7 7),Z3615,(R Z113 u7 7),(R Z113 u7 7)⟩,⟨(R u27 Z938 27),Z4922,(R u27 Z938 27),(R u27 Z938 27)⟩,⟨Z1640,Z6528,Z1640,Z1640⟩,⟨(R u116 Z2582 116),Z7481,(R u116 Z2582 116),(R u116 Z2582 116)⟩⟩,⟨⟨(R u74 (R u65 Z434 65) 74),Z3826,(R u74 (R u65 Z434 65) 74),(R u74 (R u65 Z434 65) 74)⟩,⟨(R u118 Z1137 118),Z5453,(R u118 Z1137 118),(R u118 Z1137 118)⟩,⟨(R u101 Z1898 101),(R Z6778 u128 128),(R u101 Z1898 101),(R u101 Z1898 101)⟩,⟨(R u57 Z2915 57),(R Z7689 u104 104),(R u57 Z2915 57),(R u57 Z2915 57)⟩⟩,⟨⟨Z644,Z4228,Z644,Z644⟩,⟨Z1355,(R Z5997 u104 104),Z1355,Z1355⟩,⟨(R u108 Z2254 108),Z6936,(R u108 Z2254 108),(R u108 Z2254 108)⟩,(R u121 Z3143 121)⟩,⟨⟨Z773,Z4640,Z773,Z773⟩,⟨Z1508,Z6316,Z1508,Z1508⟩,⟨Z2380,(R Z7335 u104 104),Z2380,Z2380⟩,Z3376⟩⟩,⟨⟨⟨Z184,Z3663,Z184,Z184⟩,⟨Z992,Z5095,Z992,Z992⟩,⟨(R u101 (R u65 Z1704 65) 101),(R Z6572 u104 104),(R u101 (R u65 Z1704 65) 101),(R u101 (R u65 Z1704 65) 101)⟩,⟨(R u116 Z2677 116),(R Z7521 u128 128),(R u116 Z2677 116),(R u116 Z2677 116)⟩⟩,⟨⟨(R u74 Z510 74),Z3863,(R u74 Z510 74),(R u74 Z510 74)⟩,⟨(R u85 Z1187 85),Z5616,(R u85 Z1187 85),(R u85 Z1187 85)⟩,⟨(R u101 Z1996 101),Z6801,(R u101 Z1996 101),(R u101 Z1996 101)⟩,⟨(R u121 Z2939 121),Z7725,(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨Z681,Z4328,Z681,Z681⟩,⟨(R u91 Z1385 91),Z6053,(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨(R u108 Z2270 108),Z6972,(R u108 Z2270 108),(R u108 Z2270 108)⟩,(R Z3207 u128 128)⟩,⟨⟨Z806,Z4732,Z806,Z806⟩,⟨Z1531,Z6357,Z1531,Z1531⟩,⟨Z2420,(R Z7371 u104 104),Z2420,Z2420⟩,Z3446⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z3528,(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,⟨(R u65 Z859 65),(R Z4806 u8 8),(R u65 Z859 65),(R u65 Z859 65)⟩,⟨(R u27 Z1564 27),Z6456,(R u27 Z1564 27),(R u27 Z1564 27)⟩,⟨(R u108 Z2462 108),Z7428,(R u108 Z2462 108),(R u108 Z2462 108)⟩⟩,⟨⟨(R Z296 u69 69),Z3724,(R Z296 u69 69),(R Z296 u69 69)⟩,⟨(R u116 Z1035 116),Z5147,(R u116 Z1035 116),(R u116 Z1035 116)⟩,⟨Z1813,(R (R Z6628 u104 104) u128 128),Z1813,Z1813⟩,⟨(R (R u118 (R Z2802 u117 117) 118) u120 120),Z7634,(R (R u118 (R Z2802 u117 117) 118) u120 120),(R (R u118 (R Z2802 u117 117) 118) u120 120)⟩⟩,⟨⟨(R (R Z588 u10 10) u44 44),(R Z4012 u8 8),(R (R Z588 u10 10) u44 44),(R (R Z588 u10 10) u44 44)⟩,⟨Z1241,Z5782,Z1241,Z1241⟩,⟨Z2134,Z6843,Z2134,Z2134⟩,⟨(R u121 Z2979 121),(R (R Z7775 u104 104) u128 128),(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨Z713,Z4476,Z713,Z713⟩,⟨(R u91 Z1425 91),Z6233,(R u91 Z1425 91),(R u91 Z1425 91)⟩,⟨(R u101 Z2317 101),Z7004,(R u101 Z2317 101),(R u101 Z2317 101)⟩,(R u56 Z3272 56)⟩⟩,⟨⟨⟨(R u74 (R u65 Z66 65) 74),Z3579,(R u74 (R u65 Z66 65) 74),(R u74 (R u65 Z66 65) 74)⟩,⟨(R Z909 u2 2),(R Z4867 u8 8),(R Z909 u2 2),(R Z909 u2 2)⟩,⟨Z1609,Z6496,Z1609,Z1609⟩,⟨(R (R Z2562 u52 52) u54 54),(R Z7453 u104 104),(R (R Z2562 u52 52) u54 54),(R (R Z2562 u52 52) u54 54)⟩⟩,⟨⟨(R u71 Z382 71),Z3778,(R u71 Z382 71),(R u71 Z382 71)⟩,⟨(R (R Z1117 u21 21) u54 54),Z5221,(R (R Z1117 u21 21) u54 54),(R (R Z1117 u21 21) u54 54)⟩,⟨(R u108 Z1859 108),Z6726,(R u108 Z1859 108),(R u108 Z1859 108)⟩,⟨Z2850,(R Z7659 u128 128),Z2850,Z2850⟩⟩,⟨⟨Z608,Z4136,Z608,Z608⟩,⟨Z1307,Z5966,Z1307,Z1307⟩,⟨(R Z2193 u44 44),(R Z6877 u128 128),(R Z2193 u44 44),(R Z2193 u44 44)⟩,⟨(R (R Z3077 u44 44) u52 52),(R Z7848 u128 128),(R (R Z3077 u44 44) u52 52),(R (R Z3077 u44 44) u52 52)⟩⟩,⟨⟨(R u71 Z752 71),Z4560,(R u71 Z752 71),(R u71 Z752 71)⟩,⟨(R u85 Z1481 85),Z6294,(R u85 Z1481 85),(R u85 Z1481 85)⟩,⟨(R Z2355 u38 38),Z7297,(R Z2355 u38 38),(R Z2355 u38 38)⟩,Z3341⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3633,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u27 Z951 27),Z5020,(R u27 Z951 27),(R u27 Z951 27)⟩,⟨Z1649,(R Z6532 u128 128),Z1649,Z1649⟩,⟨Z2606,Z7502,Z2606,Z2606⟩⟩,⟨⟨(R u65 Z450 65),Z3833,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1148,Z5458,Z1148,Z1148⟩,⟨(R u101 Z1938 101),Z6783,(R u101 Z1938 101),(R u101 Z1938 101)⟩,⟨(R u57 Z2919 57),(R Z7696 u128 128),(R u57 Z2919 57),(R u57 Z2919 57)⟩⟩,⟨⟨Z660,Z4256,Z660,Z660⟩,⟨(R u27 Z1368 27),Z6005,(R u27 Z1368 27),(R u27 Z1368 27)⟩,⟨(R u108 Z2258 108),Z6941,(R u108 Z2258 108),(R u108 Z2258 108)⟩,Z3158⟩,⟨⟨Z781,Z4656,Z781,Z781⟩,⟨Z1519,Z6325,Z1519,Z1519⟩,⟨Z2388,Z7343,Z2388,Z2388⟩,Z3403⟩⟩,⟨⟨⟨Z188,Z3690,Z188,Z188⟩,⟨Z1006,Z5100,Z1006,Z1006⟩,⟨(R (R Z1735 u2 2) u38 38),Z6596,(R (R Z1735 u2 2) u38 38),(R (R Z1735 u2 2) u38 38)⟩,⟨(R u116 Z2687 116),Z7529,(R u116 Z2687 116),(R u116 Z2687 116)⟩⟩,⟨⟨(R u27 Z518 27),Z3873,(R u27 Z518 27),(R u27 Z518 27)⟩,⟨(R u71 Z1194 71),Z5692,(R u71 Z1194 71),(R u71 Z1194 71)⟩,⟨(R u101 (R u71 Z2000 71) 101),Z6819,(R u101 (R u71 Z2000 71) 101),(R u101 (R u71 Z2000 71) 101)⟩,⟨(R u121 Z2945 121),Z7735,(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨Z691,Z4364,Z691,Z691⟩,⟨(R u91 Z1393 91),Z6062,(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨(R u108 Z2274 108),Z6977,(R u108 Z2274 108),(R u108 Z2274 108)⟩,Z3231⟩,⟨⟨Z813,(R Z4753 u8 8),Z813,Z813⟩,⟨Z1537,Z6364,Z1537,Z1537⟩,⟨Z2431,Z7383,Z2431,Z2431⟩,Z3462⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3547,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u85 (R u65 Z875 65) 85),(R Z4826 u8 8),(R u85 (R u65 Z875 65) 85),(R u85 (R u65 Z875 65) 85)⟩,⟨(R u91 Z1580 91),(R Z6462 u104 104),(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨(R (R Z2485 u104 104) u128 128),Z7434,(R (R Z2485 u104 104) u128 128),(R (R Z2485 u104 104) u128 128)⟩⟩,⟨⟨(R u71 Z334 71),Z3746,(R u71 Z334 71),(R u71 Z334 71)⟩,⟨(R u85 Z1073 85),Z5165,(R u85 Z1073 85),(R u85 Z1073 85)⟩,⟨Z1818,Z6684,Z1818,Z1818⟩,⟨(R u56 Z2807 56),Z7641,(R u56 Z2807 56),(R u56 Z2807 56)⟩⟩,⟨⟨(R u74 Z592 74),(R Z4028 u8 8),(R u74 Z592 74),(R u74 Z592 74)⟩,⟨(R Z1251 u120 120),Z5852,(R Z1251 u120 120),(R Z1251 u120 120)⟩,⟨(R u108 (R u74 Z2147 74) 108),Z6850,(R u108 (R u74 Z2147 74) 108),(R u108 (R u74 Z2147 74) 108)⟩,⟨(R u57 (R u27 Z3003 27) 57),Z7789,(R u57 (R u27 Z3003 27) 57),(R u57 (R u27 Z3003 27) 57)⟩⟩,⟨⟨Z717,Z4504,Z717,Z717⟩,⟨(R u91 Z1429 91),Z6245,(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨Z2329,(R Z7011 u104 104),Z2329,Z2329⟩,Z3276⟩⟩,⟨⟨⟨(R u74 (R u65 Z70 65) 74),Z3595,(R u74 (R u65 Z70 65) 74),(R u74 (R u65 Z70 65) 74)⟩,⟨Z927,(R Z4887 u8 8),Z927,Z927⟩,⟨Z1618,(R Z6503 u104 104),Z1618,Z1618⟩,⟨(R u118 (R u116 Z2568 116) 118),(R Z7460 u128 128),(R u118 (R u116 Z2568 116) 118),(R u118 (R u116 Z2568 116) 118)⟩⟩,⟨⟨Z390,Z3784,Z390,Z390⟩,⟨(R u118 (R u85 Z1125 85) 118),Z5262,(R u118 (R u85 Z1125 85) 118),(R u118 (R u85 Z1125 85) 118)⟩,⟨(R u37 Z1880 37),Z6767,(R u37 Z1880 37),(R u37 Z1880 37)⟩,⟨(R (R Z2856 u117 117) u120 120),(R (R Z7666 u104 104) u128 128),(R (R Z2856 u117 117) u120 120),(R (R Z2856 u117 117) u120 120)⟩⟩,⟨⟨Z618,Z4152,Z618,Z618⟩,⟨(R Z1331 u10 10),Z5981,(R Z1331 u10 10),(R Z1331 u10 10)⟩,⟨(R u108 Z2198 108),Z6921,(R u108 Z2198 108),(R u108 Z2198 108)⟩,(R u57 Z3110 57)⟩,⟨⟨(R u71 Z758 71),Z4580,(R u71 Z758 71),(R u71 Z758 71)⟩,⟨(R u85 Z1493 85),Z6302,(R u85 Z1493 85),(R u85 Z1493 85)⟩,⟨Z2369,Z7302,Z2369,Z2369⟩,Z3352⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3641,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u91 Z971 91),Z5072,(R u91 Z971 91),(R u91 Z971 91)⟩,⟨(R Z1656 u128 128),Z6550,(R Z1656 u128 128),(R Z1656 u128 128)⟩,⟨(R u116 Z2621 116),Z7510,(R u116 Z2621 116),(R u116 Z2621 116)⟩⟩,⟨⟨(R u74 Z499 74),Z3840,(R u74 Z499 74),(R u74 Z499 74)⟩,⟨(R u85 (R u71 Z1177 71) 85),Z5481,(R u85 (R u71 Z1177 71) 85),(R u85 (R u71 Z1177 71) 85)⟩,⟨Z1958,Z6788,Z1958,Z1958⟩,⟨(R u57 Z2927 57),(R Z7704 u128 128),(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨(R Z669 u69 69),Z4288,(R Z669 u69 69),(R Z669 u69 69)⟩,⟨(R u27 Z1377 27),(R Z6026 u128 128),(R u27 Z1377 27),(R u27 Z1377 27)⟩,⟨(R u108 Z2262 108),Z6949,(R u108 Z2262 108),(R u108 Z2262 108)⟩,(R Z3180 u54 54)⟩,⟨⟨Z789,Z4684,Z789,Z789⟩,⟨Z1523,Z6343,Z1523,Z1523⟩,⟨Z2403,Z7351,Z2403,Z2403⟩,Z3433⟩⟩,⟨⟨⟨Z192,Z3696,Z192,Z192⟩,⟨Z1018,Z5108,Z1018,Z1018⟩,⟨Z1760,(R Z6605 u104 104),Z1760,Z1760⟩,⟨(R (R u116 Z2694 116) u120 120),Z7534,(R (R u116 Z2694 116) u120 120),(R (R u116 Z2694 116) u120 120)⟩⟩,⟨⟨(R u91 Z544 91),Z3880,(R u91 Z544 91),(R u91 Z544 91)⟩,⟨(R u56 Z1210 56),Z5732,(R u56 Z1210 56),(R u56 Z1210 56)⟩,⟨(R u57 Z2067 57),Z6827,(R u57 Z2067 57),(R u57 Z2067 57)⟩,⟨(R u57 Z2950 57),(R Z7742 u104 104),(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨Z700,Z4412,Z700,Z700⟩,⟨(R u27 Z1397 27),(R Z6070 u104 104),(R u27 Z1397 27),(R u27 Z1397 27)⟩,⟨(R u37 Z2281 37),(R Z6984 u104 104),(R u37 Z2281 37),(R u37 Z2281 37)⟩,Z3252⟩,⟨⟨Z819,(R Z4765 u8 8),Z819,Z819⟩,⟨Z1541,(R Z6371 u104 104),Z1541,Z1541⟩,⟨Z2435,Z7399,Z2435,Z2435⟩,Z3472⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3564,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z894,(R Z4831 u8 8),Z894,Z894⟩,⟨(R u91 Z1590 91),Z6470,(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨(R u57 Z2499 57),Z7439,(R u57 Z2499 57),(R u57 Z2499 57)⟩⟩,⟨⟨(R u71 Z346 71),Z3752,(R u71 Z346 71),(R u71 Z346 71)⟩,⟨(R (R u85 (R Z1092 u69 69) 85) u117 117),Z5177,(R (R u85 (R Z1092 u69 69) 85) u117 117),(R (R u85 (R Z1092 u69 69) 85) u117 117)⟩,⟨Z1831,Z6716,Z1831,Z1831⟩,⟨(R u56 Z2813 56),Z7646,(R u56 Z2813 56),(R u56 Z2813 56)⟩⟩,⟨⟨(R u108 Z598 108),(R Z4048 u8 8),(R u108 Z598 108),(R u108 Z598 108)⟩,⟨(R u57 (R u27 Z1258 27) 57),Z5898,(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,⟨(R u108 (R u74 Z2156 74) 108),(R Z6857 u104 104),(R u108 (R u74 Z2156 74) 108),(R u108 (R u74 Z2156 74) 108)⟩,⟨(R u121 (R u91 Z3029 91) 121),(R Z7806 u104 104),(R u121 (R u91 Z3029 91) 121),(R u121 (R u91 Z3029 91) 121)⟩⟩,⟨⟨Z727,Z4520,Z727,Z727⟩,⟨Z1450,(R Z6261 u104 104),Z1450,Z1450⟩,⟨Z2341,Z7025,Z2341,Z2341⟩,(R u56 Z3282 56)⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3603,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z932,Z4908,Z932,Z932⟩,⟨Z1626,Z6513,Z1626,Z1626⟩,⟨(R u118 (R u116 Z2578 116) 118),(R (R Z7467 u104 104) u128 128),(R u118 (R u116 Z2578 116) 118),(R u118 (R u116 Z2578 116) 118)⟩⟩,⟨⟨Z406,Z3791,Z406,Z406⟩,⟨(R u118 (R u85 Z1130 85) 118),Z5361,(R u118 (R u85 Z1130 85) 118),(R u118 (R u85 Z1130 85) 118)⟩,⟨(R u101 Z1890 101),(R Z6771 u104 104),(R u101 Z1890 101),(R u101 Z1890 101)⟩,⟨(R u56 Z2869 56),Z7680,(R u56 Z2869 56),(R u56 Z2869 56)⟩⟩,⟨⟨Z639,Z4184,Z639,Z639⟩,⟨Z1348,Z5990,Z1348,Z1348⟩,⟨Z2222,(R Z6931 u128 128),Z2222,Z2222⟩,(R u57 Z3123 57)⟩,⟨⟨(R u71 Z764 71),Z4612,(R u71 Z764 71),(R u71 Z764 71)⟩,⟨Z1504,Z6306,Z1504,Z1504⟩,⟨Z2376,(R Z7312 u104 104),Z2376,Z2376⟩,Z3359⟩⟩,⟨⟨⟨(R (R Z163 u2 2) u8 8),Z3647,(R (R Z163 u2 2) u8 8),(R (R Z163 u2 2) u8 8)⟩,⟨(R u91 Z980 91),Z5088,(R u91 Z980 91),(R u91 Z980 91)⟩,⟨(R u37 (R u1 Z1672 1) 37),(R Z6566 u128 128),(R u37 (R u1 Z1672 1) 37),(R u37 (R u1 Z1672 1) 37)⟩,⟨(R u116 Z2630 116),(R Z7514 u104 104),(R u116 Z2630 116),(R u116 Z2630 116)⟩⟩,⟨⟨(R u74 Z506 74),Z3859,(R u74 Z506 74),(R u74 Z506 74)⟩,⟨(R u71 Z1182 71),Z5550,(R u71 Z1182 71),(R u71 Z1182 71)⟩,⟨(R u37 Z1969 37),Z6796,(R u37 Z1969 37),(R u37 Z1969 37)⟩,⟨(R u121 Z2932 121),(R (R Z7711 u104 104) u128 128),(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨Z674,Z4312,Z674,Z674⟩,⟨(R u91 Z1381 91),Z6042,(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨(R u108 Z2266 108),Z6954,(R u108 Z2266 108),(R u108 Z2266 108)⟩,(R u118 Z3201 118)⟩,⟨⟨(R Z799 u8 8),Z4704,(R Z799 u8 8),(R Z799 u8 8)⟩,⟨Z1527,(R Z6348 u128 128),Z1527,Z1527⟩,⟨Z2409,Z7360,Z2409,Z2409⟩,Z3439⟩⟩,⟨⟨⟨Z247,Z3710,Z247,Z247⟩,⟨(R u116 Z1025 116),Z5129,(R u116 Z1025 116),(R u116 Z1025 116)⟩,⟨Z1765,(R Z6610 u104 104),Z1765,Z1765⟩,⟨(R (R u116 Z2699 116) u120 120),(R Z7541 u104 104),(R (R u116 Z2699 116) u120 120),(R (R u116 Z2699 116) u120 120)⟩⟩,⟨⟨(R u91 Z555 91),(R Z3976 u8 8),(R u91 Z555 91),(R u91 Z555 91)⟩,⟨(R Z1222 u8 8),Z5750,(R Z1222 u8 8),(R Z1222 u8 8)⟩,⟨Z2086,(R Z6831 u104 104),Z2086,Z2086⟩,⟨(R u57 Z2954 57),Z7757,(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨(R u74 Z704 74),Z4432,(R u74 Z704 74),(R u74 Z704 74)⟩,⟨(R u27 Z1401 27),Z6080,(R u27 Z1401 27),(R u27 Z1401 27)⟩,⟨(R u37 Z2291 37),(R Z6991 u128 128),(R u37 Z2291 37),(R u37 Z2291 37)⟩,(R Z3259 u128 128)⟩,⟨⟨Z823,(R Z4773 u8 8),Z823,Z823⟩,⟨Z1545,Z6393,Z1545,Z1545⟩,⟨Z2443,(R Z7403 u104 104),Z2443,Z2443⟩,Z3489⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z3509,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z829,(R Z4800 u8 8),Z829,Z829⟩,⟨Z1553,Z6451,Z1553,Z1553⟩,⟨Z2451,Z7424,Z2451,Z2451⟩⟩,⟨⟨Z293,Z3718,Z293,Z293⟩,⟨Z1032,Z5139,Z1032,Z1032⟩,⟨Z1789,(R (R Z6625 u104 104) u128 128),Z1789,Z1789⟩,⟨(R u118 Z2797 118),(R Z7560 u128 128),(R u118 Z2797 118),(R u118 Z2797 118)⟩⟩,⟨⟨Z570,(R Z3996 u8 8),Z570,Z570⟩,⟨Z1235,Z5772,Z1235,Z1235⟩,⟨Z2112,Z6839,Z2112,Z2112⟩,⟨(R u121 Z2976 121),(R Z7770 u104 104),(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩,⟨⟨(R u74 Z710 74),Z4464,(R u74 Z710 74),(R u74 Z710 74)⟩,⟨(R u91 Z1422 91),Z6096,(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨(R u101 Z2311 101),(R Z7000 u128 128),(R u101 Z2311 101),(R u101 Z2311 101)⟩,(R u56 Z3266 56)⟩⟩,⟨⟨⟨(R u74 (R u65 Z63 65) 74),Z3574,(R u74 (R u65 Z63 65) 74),(R u74 (R u65 Z63 65) 74)⟩,⟨(R Z906 u2 2),(R Z4856 u8 8),(R Z906 u2 2),(R Z906 u2 2)⟩,⟨(R u91 Z1598 91),(R Z6490 u128 128),(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨Z2541,Z7447,Z2541,Z2541⟩⟩,⟨⟨(R u71 (R Z352 u69 69) 71),Z3763,(R u71 (R Z352 u69 69) 71),(R u71 (R Z352 u69 69) 71)⟩,⟨Z1107,Z5212,Z1107,Z1107⟩,⟨(R u108 Z1853 108),Z6722,(R u108 Z1853 108),(R u108 Z1853 108)⟩,⟨Z2819,Z7654,Z2819,Z2819⟩⟩,⟨⟨(R u74 Z605 74),Z4116,(R u74 Z605 74),(R u74 Z605 74)⟩,⟨(R u121 (R u91 Z1293 91) 121),Z5954,(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,⟨(R u74 Z2162 74),Z6872,(R u74 Z2162 74),(R u74 Z2162 74)⟩,⟨(R (R Z3073 u44 44) u52 52),Z7835,(R (R Z3073 u44 44) u52 52),(R (R Z3073 u44 44) u52 52)⟩⟩,⟨⟨Z747,Z4544,Z747,Z747⟩,⟨Z1470,Z6285,Z1470,Z1470⟩,⟨(R Z2351 u38 38),Z7293,(R Z2351 u38 38),(R Z2351 u38 38)⟩,Z3337⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3616,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u27 Z941 27),Z4956,(R u27 Z941 27),(R u27 Z941 27)⟩,⟨Z1643,(R Z6529 u128 128),Z1643,Z1643⟩,⟨(R u118 Z2585 118),(R Z7482 u128 128),(R u118 Z2585 118),(R u118 Z2585 118)⟩⟩,⟨⟨(R u74 (R u65 Z437 65) 74),Z3828,(R u74 (R u65 Z437 65) 74),(R u74 (R u65 Z437 65) 74)⟩,⟨(R u118 Z1139 118),Z5454,(R u118 Z1139 118),(R u118 Z1139 118)⟩,⟨(R (R u101 (R Z1904 u69 69) 101) u117 117),Z6779,(R (R u101 (R Z1904 u69 69) 101) u117 117),(R (R u101 (R Z1904 u69 69) 101) u117 117)⟩,⟨(R u57 Z2916 57),Z7691,(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨Z647,Z4244,Z647,Z647⟩,⟨(R u27 Z1362 27),(R Z5998 u104 104),(R u27 Z1362 27),(R u27 Z1362 27)⟩,⟨(R u108 Z2255 108),Z6937,(R u108 Z2255 108),(R u108 Z2255 108)⟩,(R u121 Z3144 121)⟩,⟨⟨Z777,Z4644,Z777,Z777⟩,⟨Z1509,(R Z6317 u104 104),Z1509,Z1509⟩,⟨Z2381,Z7337,Z2381,Z2381⟩,Z3378⟩⟩,⟨⟨⟨Z185,Z3666,Z185,Z185⟩,⟨Z995,Z5096,Z995,Z995⟩,⟨Z1712,Z6578,Z1712,Z1712⟩,⟨(R u116 Z2681 116),(R Z7523 u104 104),(R u116 Z2681 116),(R u116 Z2681 116)⟩⟩,⟨⟨(R u74 Z511 74),Z3864,(R u74 Z511 74),(R u74 Z511 74)⟩,⟨(R u85 (R u71 Z1188 71) 85),Z5637,(R u85 (R u71 Z1188 71) 85),(R u85 (R u71 Z1188 71) 85)⟩,⟨(R u101 (R u71 Z1997 71) 101),Z6804,(R u101 (R u71 Z1997 71) 101),(R u101 (R u71 Z1997 71) 101)⟩,⟨(R u121 Z2940 121),(R Z7726 u128 128),(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨Z685,Z4344,Z685,Z685⟩,⟨(R u91 Z1387 91),Z6054,(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨(R u108 Z2271 108),Z6973,(R u108 Z2271 108),(R u108 Z2271 108)⟩,Z3211⟩,⟨⟨Z809,(R Z4736 u8 8),Z809,Z809⟩,⟨Z1532,Z6358,Z1532,Z1532⟩,⟨Z2427,(R Z7372 u104 104),Z2427,Z2427⟩,Z3452⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3530,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u85 (R u65 Z862 65) 85),(R Z4808 u8 8),(R u85 (R u65 Z862 65) 85),(R u85 (R u65 Z862 65) 85)⟩,⟨(R u27 Z1565 27),Z6457,(R u27 Z1565 27),(R u27 Z1565 27)⟩,⟨Z2465,Z7429,Z2465,Z2465⟩⟩,⟨⟨(R Z297 u69 69),Z3742,(R Z297 u69 69),(R Z297 u69 69)⟩,⟨Z1036,Z5150,Z1036,Z1036⟩,⟨Z1814,Z6665,Z1814,Z1814⟩,⟨(R (R u118 (R Z2803 u117 117) 118) u120 120),(R Z7635 u104 104),(R (R u118 (R Z2803 u117 117) 118) u120 120),(R (R u118 (R Z2803 u117 117) 118) u120 120)⟩⟩,⟨⟨(R (R Z589 u10 10) u44 44),(R Z4016 u8 8),(R (R Z589 u10 10) u44 44),(R (R Z589 u10 10) u44 44)⟩,⟨Z1244,Z5788,Z1244,Z1244⟩,⟨(R (R Z2140 u10 10) u44 44),Z6846,(R (R Z2140 u10 10) u44 44),(R (R Z2140 u10 10) u44 44)⟩,⟨(R u121 Z2980 121),Z7782,(R u121 Z2980 121),(R u121 Z2980 121)⟩⟩,⟨⟨(R u74 Z714 74),Z4484,(R u74 Z714 74),(R u74 Z714 74)⟩,⟨(R u91 Z1426 91),Z6234,(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨(R u101 Z2320 101),Z7007,(R u101 Z2320 101),(R u101 Z2320 101)⟩,(R u56 Z3273 56)⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3589,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z914,(R Z4869 u8 8),Z914,Z914⟩,⟨Z1610,Z6497,Z1610,Z1610⟩,⟨(R (R Z2563 u52 52) u54 54),Z7455,(R (R Z2563 u52 52) u54 54),(R (R Z2563 u52 52) u54 54)⟩⟩,⟨⟨(R u71 Z384 71),Z3780,(R u71 Z384 71),(R u71 Z384 71)⟩,⟨(R u85 Z1122 85),Z5237,(R u85 Z1122 85),(R u85 Z1122 85)⟩,⟨(R u116 Z1860 116),Z6729,(R u116 Z1860 116),(R u116 Z1860 116)⟩,⟨(R (R Z2853 u117 117) u120 120),(R Z7661 u104 104),(R (R Z2853 u117 117) u120 120),(R (R Z2853 u117 117) u120 120)⟩⟩,⟨⟨(R u108 Z609 108),Z4140,(R u108 Z609 108),(R u108 Z609 108)⟩,⟨(R Z1328 u10 10),Z5968,(R Z1328 u10 10),(R Z1328 u10 10)⟩,⟨(R Z2194 u44 44),(R Z6883 u128 128),(R Z2194 u44 44),(R Z2194 u44 44)⟩,(R u116 (R u108 Z3092 108) 116)⟩,⟨⟨Z754,Z4564,Z754,Z754⟩,⟨(R u85 Z1482 85),Z6295,(R u85 Z1482 85),(R u85 Z1482 85)⟩,⟨Z2358,Z7298,Z2358,Z2358⟩,Z3343⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3635,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u27 Z953 27),Z5063,(R u27 Z953 27),(R u27 Z953 27)⟩,⟨Z1653,Z6536,Z1653,Z1653⟩,⟨Z2613,Z7503,Z2613,Z2613⟩⟩,⟨⟨(R u74 Z488 74),Z3835,(R u74 Z488 74),(R u74 Z488 74)⟩,⟨(R Z1173 u7 7),Z5462,(R Z1173 u7 7),(R Z1173 u7 7)⟩,⟨(R u118 (R u101 Z1939 101) 118),Z6784,(R u118 (R u101 Z1939 101) 118),(R u118 (R u101 Z1939 101) 118)⟩,⟨(R u57 Z2924 57),(R Z7697 u104 104),(R u57 Z2924 57),(R u57 Z2924 57)⟩⟩,⟨⟨(R Z665 u69 69),Z4264,(R Z665 u69 69),(R Z665 u69 69)⟩,⟨(R u27 Z1369 27),Z6021,(R u27 Z1369 27),(R u27 Z1369 27)⟩,⟨(R u108 Z2259 108),Z6944,(R u108 Z2259 108),(R u108 Z2259 108)⟩,Z3161⟩,⟨⟨Z783,Z4664,Z783,Z783⟩,⟨Z1520,Z6328,Z1520,Z1520⟩,⟨Z2389,(R Z7345 u104 104),Z2389,Z2389⟩,Z3408⟩⟩,⟨⟨⟨Z189,Z3691,Z189,Z189⟩,⟨(R Z1011 u52 52),Z5101,(R Z1011 u52 52),(R Z1011 u52 52)⟩,⟨(R (R Z1737 u2 2) u38 38),(R Z6598 u128 128),(R (R Z1737 u2 2) u38 38),(R (R Z1737 u2 2) u38 38)⟩,⟨(R u116 Z2688 116),(R Z7530 u128 128),(R u116 Z2688 116),(R u116 Z2688 116)⟩⟩,⟨⟨(R u27 Z522 27),Z3874,(R u27 Z522 27),(R u27 Z522 27)⟩,⟨Z1201,Z5710,Z1201,Z1201⟩,⟨(R u56 Z2019 56),Z6820,(R u56 Z2019 56),(R u56 Z2019 56)⟩,⟨Z2946,Z7736,Z2946,Z2946⟩⟩,⟨⟨(R Z694 u10 10),Z4368,(R Z694 u10 10),(R Z694 u10 10)⟩,⟨Z1394,Z6064,Z1394,Z1394⟩,⟨(R u108 Z2275 108),Z6980,(R u108 Z2275 108),(R u108 Z2275 108)⟩,Z3233⟩,⟨⟨Z814,(R Z4757 u8 8),Z814,Z814⟩,⟨Z1538,Z6365,Z1538,Z1538⟩,⟨Z2432,Z7386,Z2432,Z2432⟩,Z3463⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3548,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z883,(R Z4827 u8 8),Z883,Z883⟩,⟨(R u91 Z1584 91),(R Z6463 u104 104),(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨(R u57 Z2490 57),Z7435,(R u57 Z2490 57),(R u57 Z2490 57)⟩⟩,⟨⟨(R u71 Z335 71),Z3747,(R u71 Z335 71),(R u71 Z335 71)⟩,⟨(R u85 Z1079 85),Z5171,(R u85 Z1079 85),(R u85 Z1079 85)⟩,⟨Z1819,(R Z6710 u128 128),Z1819,Z1819⟩,⟨(R u56 Z2808 56),(R Z7642 u128 128),(R u56 Z2808 56),(R u56 Z2808 56)⟩⟩,⟨⟨(R u74 Z593 74),(R Z4032 u8 8),(R u74 Z593 74),(R u74 Z593 74)⟩,⟨(R Z1252 u120 120),Z5872,(R Z1252 u120 120),(R Z1252 u120 120)⟩,⟨(R u74 Z2150 74),Z6851,(R u74 Z2150 74),(R u74 Z2150 74)⟩,⟨(R u57 (R u27 Z3012 27) 57),(R Z7790 u128 128),(R u57 (R u27 Z3012 27) 57),(R u57 (R u27 Z3012 27) 57)⟩⟩,⟨⟨Z721,Z4508,Z721,Z721⟩,⟨(R u91 Z1430 91),Z6246,(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨Z2330,(R Z7014 u104 104),Z2330,Z2330⟩,(R u56 Z3278 56)⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3598,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z929,(R Z4888 u8 8),Z929,Z929⟩,⟨Z1620,(R Z6504 u104 104),Z1620,Z1620⟩,⟨(R u116 Z2570 116),(R Z7462 u104 104),(R u116 Z2570 116),(R u116 Z2570 116)⟩⟩,⟨⟨Z391,Z3786,Z391,Z391⟩,⟨(R u85 Z1126 85),Z5270,(R u85 Z1126 85),(R u85 Z1126 85)⟩,⟨(R u37 Z1885 37),Z6768,(R u37 Z1885 37),(R u37 Z1885 37)⟩,⟨(R Z2858 u117 117),Z7673,(R Z2858 u117 117),(R Z2858 u117 117)⟩⟩,⟨⟨Z621,Z4164,Z621,Z621⟩,⟨Z1344,Z5982,Z1344,Z1344⟩,⟨(R u108 Z2201 108),(R Z6924 u104 104),(R u108 Z2201 108),(R u108 Z2201 108)⟩,(R u57 Z3112 57)⟩,⟨⟨(R u71 Z759 71),Z4584,(R u71 Z759 71),(R u71 Z759 71)⟩,⟨Z1496,Z6303,Z1496,Z1496⟩,⟨Z2371,Z7305,Z2371,Z2371⟩,Z3353⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3642,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u91 Z973 91),Z5073,(R u91 Z973 91),(R u91 Z973 91)⟩,⟨(R Z1657 u128 128),Z6552,(R Z1657 u128 128),(R Z1657 u128 128)⟩,⟨(R u116 Z2623 116),(R Z7511 u128 128),(R u116 Z2623 116),(R u116 Z2623 116)⟩⟩,⟨⟨(R u74 Z501 74),Z3841,(R u74 Z501 74),(R u74 Z501 74)⟩,⟨(R u85 Z1178 85),Z5487,(R u85 Z1178 85),(R u85 Z1178 85)⟩,⟨(R u37 Z1959 37),Z6791,(R u37 Z1959 37),(R u37 Z1959 37)⟩,⟨(R u57 Z2928 57),(R Z7706 u104 104),(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨(R Z670 u69 69),Z4292,(R Z670 u69 69),(R Z670 u69 69)⟩,⟨(R u91 Z1378 91),(R Z6028 u128 128),(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨(R u108 Z2263 108),Z6950,(R u108 Z2263 108),(R u108 Z2263 108)⟩,(R u118 Z3192 118)⟩,⟨⟨Z790,Z4688,Z790,Z790⟩,⟨Z1524,Z6344,Z1524,Z1524⟩,⟨Z2404,(R Z7352 u128 128),Z2404,Z2404⟩,Z3434⟩⟩,⟨⟨⟨Z193,Z3701,Z193,Z193⟩,⟨(R u116 Z1019 116),Z5113,(R u116 Z1019 116),(R u116 Z1019 116)⟩,⟨Z1761,(R Z6606 u104 104),Z1761,Z1761⟩,⟨(R (R u116 Z2695 116) u120 120),Z7537,(R (R u116 Z2695 116) u120 120),(R (R u116 Z2695 116) u120 120)⟩⟩,⟨⟨(R u91 Z546 91),Z3881,(R u91 Z546 91),(R u91 Z546 91)⟩,⟨(R u56 Z1214 56),Z5735,(R u56 Z1214 56),(R u56 Z1214 56)⟩,⟨(R u57 Z2074 57),(R Z6828 u128 128),(R u57 Z2074 57),(R u57 Z2074 57)⟩,⟨(R u57 Z2951 57),(R Z7743 u104 104),(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨Z701,Z4416,Z701,Z701⟩,⟨(R u27 Z1398 27),(R Z6071 u104 104),(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨(R u37 Z2284 37),Z6986,(R u37 Z2284 37),(R u37 Z2284 37)⟩,Z3253⟩,⟨⟨Z820,(R Z4766 u8 8),Z820,Z820⟩,⟨Z1542,(R Z6372 u104 104),Z1542,Z1542⟩,⟨Z2437,Z7400,Z2437,Z2437⟩,Z3475⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3568,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z896,(R Z4835 u8 8),Z896,Z896⟩,⟨(R u91 Z1591 91),Z6473,(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨(R u121 Z2516 121),Z7442,(R u121 Z2516 121),(R u121 Z2516 121)⟩⟩,⟨⟨(R u71 (R Z347 u69 69) 71),Z3754,(R u71 (R Z347 u69 69) 71),(R u71 (R Z347 u69 69) 71)⟩,⟨(R (R u85 (R Z1093 u69 69) 85) u117 117),Z5181,(R (R u85 (R Z1093 u69 69) 85) u117 117),(R (R u85 (R Z1093 u69 69) 85) u117 117)⟩,⟨(R (R Z1844 u44 44) u52 52),Z6717,(R (R Z1844 u44 44) u52 52),(R (R Z1844 u44 44) u52 52)⟩,⟨(R u56 Z2814 56),Z7647,(R u56 Z2814 56),(R u56 Z2814 56)⟩⟩,⟨⟨(R u108 Z600 108),Z4060,(R u108 Z600 108),(R u108 Z600 108)⟩,⟨(R u57 (R u27 Z1267 27) 57),Z5906,(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,⟨(R u108 Z2157 108),(R Z6858 u104 104),(R u108 Z2157 108),(R u108 Z2157 108)⟩,⟨(R u121 (R u91 Z3038 91) 121),(R (R Z7807 u104 104) u128 128),(R u121 (R u91 Z3038 91) 121),(R u121 (R u91 Z3038 91) 121)⟩⟩,⟨⟨Z728,Z4524,Z728,Z728⟩,⟨Z1451,(R Z6262 u104 104),Z1451,Z1451⟩,⟨Z2342,(R Z7026 u128 128),Z2342,Z2342⟩,(R u56 Z3284 56)⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3604,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z933,Z4910,Z933,Z933⟩,⟨Z1628,Z6514,Z1628,Z1628⟩,⟨(R u118 (R u116 Z2579 116) 118),Z7474,(R u118 (R u116 Z2579 116) 118),(R u118 (R u116 Z2579 116) 118)⟩⟩,⟨⟨(R u1 Z417 1),Z3792,(R u1 Z417 1),(R u1 Z417 1)⟩,⟨(R u118 (R u85 Z1131 85) 118),Z5381,(R u118 (R u85 Z1131 85) 118),(R u118 (R u85 Z1131 85) 118)⟩,⟨(R u101 Z1891 101),Z6773,(R u101 Z1891 101),(R u101 Z1891 101)⟩,⟨(R u56 Z2879 56),(R Z7681 u128 128),(R u56 Z2879 56),(R u56 Z2879 56)⟩⟩,⟨⟨Z640,Z4212,Z640,Z640⟩,⟨(R u74 Z1349 74),Z5992,(R u74 Z1349 74),(R u74 Z1349 74)⟩,⟨(R u108 Z2250 108),Z6932,(R u108 Z2250 108),(R u108 Z2250 108)⟩,(R u121 Z3132 121)⟩,⟨⟨(R u71 Z765 71),Z4616,(R u71 Z765 71),(R u71 Z765 71)⟩,⟨Z1505,Z6308,Z1505,Z1505⟩,⟨Z2377,Z7332,Z2377,Z2377⟩,Z3372⟩⟩,⟨⟨⟨(R (R Z164 u2 2) u8 8),Z3651,(R (R Z164 u2 2) u8 8),(R (R Z164 u2 2) u8 8)⟩,⟨(R u91 Z982 91),Z5091,(R u91 Z982 91),(R u91 Z982 91)⟩,⟨(R u101 (R u65 Z1692 65) 101),(R Z6568 u128 128),(R u101 (R u65 Z1692 65) 101),(R u101 (R u65 Z1692 65) 101)⟩,⟨Z2646,Z7516,Z2646,Z2646⟩⟩,⟨⟨(R u74 Z507 74),Z3860,(R u74 Z507 74),(R u74 Z507 74)⟩,⟨Z1183,Z5571,Z1183,Z1183⟩,⟨(R u37 Z1970 37),Z6797,(R u37 Z1970 37),(R u37 Z1970 37)⟩,⟨(R u121 Z2933 121),Z7718,(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨Z675,Z4313,Z675,Z675⟩,⟨(R u91 Z1382 91),Z6043,(R u91 Z1382 91),(R u91 Z1382 91)⟩,⟨(R u108 Z2267 108),Z6957,(R u108 Z2267 108),(R u108 Z2267 108)⟩,(R u118 Z3202 118)⟩,⟨⟨(R Z801 u8 8),Z4708,(R Z801 u8 8),(R Z801 u8 8)⟩,⟨Z1528,Z6353,Z1528,Z1528⟩,⟨Z2414,(R Z7361 u128 128),Z2414,Z2414⟩,Z3441⟩⟩,⟨⟨⟨(R (R (R Z269 u2 2) u8 8) u38 38),Z3712,(R (R (R Z269 u2 2) u8 8) u38 38),(R (R (R Z269 u2 2) u8 8) u38 38)⟩,⟨(R u116 Z1028 116),Z5131,(R u116 Z1028 116),(R u116 Z1028 116)⟩,⟨Z1773,(R Z6612 u104 104),Z1773,Z1773⟩,⟨(R u37 Z2712 37),(R Z7544 u104 104),(R u37 Z2712 37),(R u37 Z2712 37)⟩⟩,⟨⟨(R u91 Z557 91),(R Z3980 u8 8),(R u91 Z557 91),(R u91 Z557 91)⟩,⟨Z1229,Z5751,Z1229,Z1229⟩,⟨(R u121 Z2093 121),Z6833,(R u121 Z2093 121),(R u121 Z2093 121)⟩,⟨(R u57 Z2955 57),(R Z7758 u128 128),(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨Z706,Z4436,Z706,Z706⟩,⟨(R u27 Z1402 27),Z6081,(R u27 Z1402 27),(R u27 Z1402 27)⟩,⟨(R u37 Z2296 37),Z6992,(R u37 Z2296 37),(R u37 Z2296 37)⟩,(R Z3260 u128 128)⟩,⟨⟨Z824,(R Z4783 u8 8),Z824,Z824⟩,⟨Z1546,(R Z6398 u128 128),Z1546,Z1546⟩,⟨Z2444,Z7405,Z2444,Z2444⟩,Z3491⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z3512,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z830,(R Z4801 u8 8),Z830,Z830⟩,⟨(R u27 Z1554 27),Z6452,(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨Z2455,Z7425,Z2455,Z2455⟩⟩,⟨⟨(R Z294 u69 69),Z3719,(R Z294 u69 69),(R Z294 u69 69)⟩,⟨(R u116 Z1033 116),Z5141,(R u116 Z1033 116),(R u116 Z1033 116)⟩,⟨Z1791,(R (R Z6626 u104 104) u128 128),Z1791,Z1791⟩,⟨(R (R u118 (R Z2800 u117 117) 118) u120 120),(R Z7566 u128 128),(R (R u118 (R Z2800 u117 117) 118) u120 120),(R (R u118 (R Z2800 u117 117) 118) u120 120)⟩⟩,⟨⟨Z582,(R Z4000 u8 8),Z582,Z582⟩,⟨Z1238,Z5773,Z1238,Z1238⟩,⟨Z2117,(R Z6840 u104 104),Z2117,Z2117⟩,⟨(R u121 Z2977 121),(R Z7771 u104 104),(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨Z711,Z4468,Z711,Z711⟩,⟨(R u91 Z1423 91),(R Z6098 u128 128),(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨(R u101 Z2313 101),(R Z7001 u104 104),(R u101 Z2313 101),(R u101 Z2313 101)⟩,(R u56 Z3269 56)⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3575,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R Z907 u2 2),(R Z4858 u8 8),(R Z907 u2 2),(R Z907 u2 2)⟩,⟨Z1606,(R Z6492 u128 128),Z1606,Z1606⟩,⟨Z2551,Z7451,Z2551,Z2551⟩⟩,⟨⟨(R u71 Z380 71),Z3775,(R u71 Z380 71),(R u71 Z380 71)⟩,⟨Z1109,Z5214,Z1109,Z1109⟩,⟨(R u116 Z1854 116),(R Z6723 u104 104),(R u116 Z1854 116),(R u116 Z1854 116)⟩,⟨Z2821,Z7655,Z2821,Z2821⟩⟩,⟨⟨(R u108 (R u74 Z606 74) 108),Z4120,(R u108 (R u74 Z606 74) 108),(R u108 (R u74 Z606 74) 108)⟩,⟨(R u121 (R u91 Z1295 91) 121),Z5956,(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,⟨Z2170,(R Z6873 u128 128),Z2170,Z2170⟩,⟨(R Z3074 u52 52),(R Z7836 u128 128),(R Z3074 u52 52),(R Z3074 u52 52)⟩⟩,⟨⟨(R Z749 u7 7),Z4548,(R Z749 u7 7),(R Z749 u7 7)⟩,⟨(R Z1473 u21 21),(R Z6289 u128 128),(R Z1473 u21 21),(R Z1473 u21 21)⟩,⟨(R Z2353 u38 38),Z7295,(R Z2353 u38 38),(R Z2353 u38 38)⟩,Z3339⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3620,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u27 Z945 27),Z4999,(R u27 Z945 27),(R u27 Z945 27)⟩,⟨Z1644,(R Z6530 u128 128),Z1644,Z1644⟩,⟨(R u118 Z2586 118),(R Z7488 u128 128),(R u118 Z2586 118),(R u118 Z2586 118)⟩⟩,⟨⟨(R u74 (R u65 Z441 65) 74),Z3829,(R u74 (R u65 Z441 65) 74),(R u74 (R u65 Z441 65) 74)⟩,⟨(R u118 Z1140 118),Z5455,(R u118 Z1140 118),(R u118 Z1140 118)⟩,⟨(R u101 Z1936 101),Z6781,(R u101 Z1936 101),(R u101 Z1936 101)⟩,⟨(R u57 Z2917 57),Z7692,(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨Z654,Z4248,Z654,Z654⟩,⟨(R u27 Z1365 27),(R Z5999 u104 104),(R u27 Z1365 27),(R u27 Z1365 27)⟩,⟨(R u108 Z2256 108),(R Z6938 u104 104),(R u108 Z2256 108),(R u108 Z2256 108)⟩,(R u121 Z3150 121)⟩,⟨⟨Z778,Z4648,Z778,Z778⟩,⟨Z1510,(R Z6318 u104 104),Z1510,Z1510⟩,⟨Z2382,Z7341,Z2382,Z2382⟩,Z3380⟩⟩,⟨⟨⟨Z186,Z3670,Z186,Z186⟩,⟨Z1001,Z5097,Z1001,Z1001⟩,⟨Z1726,Z6580,Z1726,Z1726⟩,⟨(R u116 Z2682 116),Z7525,(R u116 Z2682 116),(R u116 Z2682 116)⟩⟩,⟨⟨Z512,Z3866,Z512,Z512⟩,⟨(R u85 (R u71 Z1190 71) 85),Z5656,(R u85 (R u71 Z1190 71) 85),(R u85 (R u71 Z1190 71) 85)⟩,⟨(R u101 Z1998 101),(R Z6805 u128 128),(R u101 Z1998 101),(R u101 Z1998 101)⟩,⟨(R u121 Z2941 121),(R Z7732 u128 128),(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨Z686,Z4348,Z686,Z686⟩,⟨(R u91 Z1388 91),Z6056,(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨(R u108 Z2272 108),(R Z6974 u104 104),(R u108 Z2272 108),(R u108 Z2272 108)⟩,Z3215⟩,⟨⟨Z811,(R Z4738 u8 8),Z811,Z811⟩,⟨Z1533,Z6360,Z1533,Z1533⟩,⟨Z2429,(R Z7375 u104 104),Z2429,Z2429⟩,Z3456⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3539,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u65 Z866 65),(R Z4810 u8 8),(R u65 Z866 65),(R u65 Z866 65)⟩,⟨(R u27 Z1566 27),Z6458,(R u27 Z1566 27),(R u27 Z1566 27)⟩,⟨(R u108 Z2468 108),Z7432,(R u108 Z2468 108),(R u108 Z2468 108)⟩⟩,⟨⟨(R Z298 u69 69),Z3743,(R Z298 u69 69),(R Z298 u69 69)⟩,⟨(R u85 Z1069 85),Z5156,(R u85 Z1069 85),(R u85 Z1069 85)⟩,⟨Z1815,(R Z6669 u128 128),Z1815,Z1815⟩,⟨(R u118 (R Z2804 u117 117) 118),Z7637,(R u118 (R Z2804 u117 117) 118),(R u118 (R Z2804 u117 117) 118)⟩⟩,⟨⟨(R Z590 u44 44),(R Z4020 u8 8),(R Z590 u44 44),(R Z590 u44 44)⟩,⟨(R Z1249 u120 120),Z5850,(R Z1249 u120 120),(R Z1249 u120 120)⟩,⟨(R u108 Z2144 108),(R Z6847 u128 128),(R u108 Z2144 108),(R u108 Z2144 108)⟩,⟨(R u121 Z2981 121),Z7785,(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨(R u74 Z715 74),Z4488,(R u74 Z715 74),(R u74 Z715 74)⟩,⟨(R u91 Z1427 91),Z6236,(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨(R u101 Z2322 101),(R Z7008 u128 128),(R u101 Z2322 101),(R u101 Z2322 101)⟩,Z3274⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3591,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z918,(R Z4874 u8 8),Z918,Z918⟩,⟨Z1616,(R Z6501 u104 104),Z1616,Z1616⟩,⟨(R (R Z2564 u52 52) u54 54),Z7456,(R (R Z2564 u52 52) u54 54),(R (R Z2564 u52 52) u54 54)⟩⟩,⟨⟨(R u71 Z385 71),Z3782,(R u71 Z385 71),(R u71 Z385 71)⟩,⟨(R u85 Z1123 85),Z5258,(R u85 Z1123 85),(R u85 Z1123 85)⟩,⟨(R u116 (R u108 Z1864 108) 116),(R Z6730 u128 128),(R u116 (R u108 Z1864 108) 116),(R u116 (R u108 Z1864 108) 116)⟩,⟨(R (R Z2854 u117 117) u120 120),(R Z7662 u104 104),(R (R Z2854 u117 117) u120 120),(R (R Z2854 u117 117) u120 120)⟩⟩,⟨⟨(R u108 Z610 108),Z4144,(R u108 Z610 108),(R u108 Z610 108)⟩,⟨Z1329,Z5969,Z1329,Z1329⟩,⟨(R Z2195 u44 44),Z6917,(R Z2195 u44 44),(R Z2195 u44 44)⟩,(R u116 (R u108 Z3098 108) 116)⟩,⟨⟨(R u71 Z755 71),Z4568,(R u71 Z755 71),(R u71 Z755 71)⟩,⟨Z1483,Z6296,Z1483,Z1483⟩,⟨Z2365,(R Z7299 u104 104),Z2365,Z2365⟩,Z3347⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3637,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u27 Z954 27),Z5065,(R u27 Z954 27),(R u27 Z954 27)⟩,⟨(R Z1654 u128 128),(R Z6538 u104 104),(R Z1654 u128 128),(R Z1654 u128 128)⟩,⟨(R Z2616 u52 52),(R Z7504 u104 104),(R Z2616 u52 52),(R Z2616 u52 52)⟩⟩,⟨⟨(R u74 Z492 74),Z3837,(R u74 Z492 74),(R u74 Z492 74)⟩,⟨(R u85 Z1175 85),Z5463,(R u85 Z1175 85),(R u85 Z1175 85)⟩,⟨(R u101 Z1940 101),(R Z6785 u104 104),(R u101 Z1940 101),(R u101 Z1940 101)⟩,⟨(R u57 Z2925 57),Z7700,(R u57 Z2925 57),(R u57 Z2925 57)⟩⟩,⟨⟨(R Z666 u69 69),Z4268,(R Z666 u69 69),(R Z666 u69 69)⟩,⟨(R u27 Z1372 27),Z6024,(R u27 Z1372 27),(R u27 Z1372 27)⟩,⟨(R u108 Z2260 108),(R Z6945 u128 128),(R u108 Z2260 108),(R u108 Z2260 108)⟩,Z3174⟩,⟨⟨Z784,Z4668,Z784,Z784⟩,⟨Z1521,Z6341,Z1521,Z1521⟩,⟨Z2392,Z7347,Z2392,Z2392⟩,Z3410⟩⟩,⟨⟨⟨Z190,Z3692,Z190,Z190⟩,⟨(R Z1013 u52 52),Z5102,(R Z1013 u52 52),(R Z1013 u52 52)⟩,⟨Z1755,(R Z6599 u128 128),Z1755,Z1755⟩,⟨(R u116 Z2689 116),(R Z7531 u104 104),(R u116 Z2689 116),(R u116 Z2689 116)⟩⟩,⟨⟨(R u27 Z528 27),Z3875,(R u27 Z528 27),(R u27 Z528 27)⟩,⟨Z1202,Z5715,Z1202,Z1202⟩,⟨(R u56 Z2028 56),(R Z6821 u104 104),(R u56 Z2028 56),(R u56 Z2028 56)⟩,⟨(R u57 Z2948 57),Z7739,(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R u74 Z698 74),Z4380,(R u74 Z698 74),(R u74 Z698 74)⟩,⟨(R u27 Z1395 27),Z6068,(R u27 Z1395 27),(R u27 Z1395 27)⟩,⟨Z2276,(R Z6981 u128 128),Z2276,Z2276⟩,Z3234⟩,⟨⟨Z817,(R Z4759 u8 8),Z817,Z817⟩,⟨Z1539,(R Z6369 u104 104),Z1539,Z1539⟩,⟨Z2433,(R Z7387 u128 128),Z2433,Z2433⟩,Z3469⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3550,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z887,(R Z4828 u8 8),Z887,Z887⟩,⟨(R u91 Z1585 91),(R Z6464 u104 104),(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨(R u57 Z2493 57),(R Z7436 u104 104),(R u57 Z2493 57),(R u57 Z2493 57)⟩⟩,⟨⟨(R u71 Z336 71),Z3749,(R u71 Z336 71),(R u71 Z336 71)⟩,⟨(R u85 (R Z1089 u69 69) 85),Z5175,(R u85 (R Z1089 u69 69) 85),(R u85 (R Z1089 u69 69) 85)⟩,⟨Z1822,(R Z6712 u128 128),Z1822,Z1822⟩,⟨(R u56 Z2810 56),Z7643,(R u56 Z2810 56),(R u56 Z2810 56)⟩⟩,⟨⟨(R u108 (R u74 Z595 74) 108),(R Z4040 u8 8),(R u108 (R u74 Z595 74) 108),(R u108 (R u74 Z595 74) 108)⟩,⟨(R Z1253 u120 120),Z5874,(R Z1253 u120 120),(R Z1253 u120 120)⟩,⟨(R u108 Z2154 108),Z6854,(R u108 Z2154 108),(R u108 Z2154 108)⟩,⟨(R u57 (R u27 Z3014 27) 57),(R Z7796 u128 128),(R u57 (R u27 Z3014 27) 57),(R u57 (R u27 Z3014 27) 57)⟩⟩,⟨⟨Z724,Z4512,Z724,Z724⟩,⟨Z1446,Z6249,Z1446,Z1446⟩,⟨Z2335,(R (R Z7015 u104 104) u128 128),Z2335,Z2335⟩,(R u56 Z3279 56)⟩⟩,⟨⟨⟨Z88,Z3599,Z88,Z88⟩,⟨Z930,(R Z4902 u8 8),Z930,Z930⟩,⟨Z1621,Z6509,Z1621,Z1621⟩,⟨(R u116 Z2571 116),(R Z7463 u104 104),(R u116 Z2571 116),(R u116 Z2571 116)⟩⟩,⟨⟨Z396,Z3787,Z396,Z396⟩,⟨(R u85 Z1127 85),Z5276,(R u85 Z1127 85),(R u85 Z1127 85)⟩,⟨(R (R u37 Z1888 37) u38 38),Z6769,(R (R u37 Z1888 37) u38 38),(R (R u37 Z1888 37) u38 38)⟩,⟨(R u56 Z2867 56),Z7676,(R u56 Z2867 56),(R u56 Z2867 56)⟩⟩,⟨⟨Z625,Z4168,Z625,Z625⟩,⟨(R u74 Z1345 74),Z5985,(R u74 Z1345 74),(R u74 Z1345 74)⟩,⟨(R u108 Z2203 108),Z6926,(R u108 Z2203 108),(R u108 Z2203 108)⟩,(R u57 Z3116 57)⟩,⟨⟨Z760,Z4588,Z760,Z760⟩,⟨Z1500,Z6304,Z1500,Z1500⟩,⟨Z2374,(R Z7306 u128 128),Z2374,Z2374⟩,Z3355⟩⟩,⟨⟨⟨Z141,Z3644,Z141,Z141⟩,⟨(R u91 Z977 91),Z5076,(R u91 Z977 91),(R u91 Z977 91)⟩,⟨(R Z1658 u128 128),Z6562,(R Z1658 u128 128),(R Z1658 u128 128)⟩,⟨(R u116 Z2626 116),Z7512,(R u116 Z2626 116),(R u116 Z2626 116)⟩⟩,⟨⟨(R u74 Z502 74),Z3854,(R u74 Z502 74),(R u74 Z502 74)⟩,⟨(R u71 Z1180 71),Z5493,(R u71 Z1180 71),(R u71 Z1180 71)⟩,⟨(R u37 Z1960 37),(R Z6792 u128 128),(R u37 Z1960 37),(R u37 Z1960 37)⟩,⟨(R u57 Z2929 57),(R Z7707 u104 104),(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨Z671,Z4304,Z671,Z671⟩,⟨(R u91 Z1379 91),Z6040,(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨(R u108 Z2264 108),(R Z6951 u104 104),(R u108 Z2264 108),(R u108 Z2264 108)⟩,(R u118 Z3193 118)⟩,⟨⟨Z796,Z4692,Z796,Z796⟩,⟨Z1525,(R Z6345 u128 128),Z1525,Z1525⟩,⟨Z2406,Z7353,Z2406,Z2406⟩,Z3436⟩⟩,⟨⟨⟨(R u37 (R u1 Z201 1) 37),Z3707,(R u37 (R u1 Z201 1) 37),(R u37 (R u1 Z201 1) 37)⟩,⟨Z1021,Z5114,Z1021,Z1021⟩,⟨Z1762,(R Z6608 u104 104),Z1762,Z1762⟩,⟨(R (R u116 Z2696 116) u120 120),(R Z7538 u128 128),(R (R u116 Z2696 116) u120 120),(R (R u116 Z2696 116) u120 120)⟩⟩,⟨⟨(R u91 Z550 91),Z3883,(R u91 Z550 91),(R u91 Z550 91)⟩,⟨(R u56 Z1216 56),Z5736,(R u56 Z1216 56),(R u56 Z1216 56)⟩,⟨(R u57 Z2076 57),Z6829,(R u57 Z2076 57),(R u57 Z2076 57)⟩,⟨(R u57 Z2952 57),(R Z7746 u104 104),(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨(R u74 Z702 74),Z4420,(R u74 Z702 74),(R u74 Z702 74)⟩,⟨(R u27 Z1399 27),(R Z6072 u104 104),(R u27 Z1399 27),(R u27 Z1399 27)⟩,⟨(R u37 Z2285 37),Z6987,(R u37 Z2285 37),(R u37 Z2285 37)⟩,Z3257⟩,⟨⟨Z821,(R Z4769 u8 8),Z821,Z821⟩,⟨Z1543,Z6377,Z1543,Z1543⟩,⟨Z2438,Z7401,Z2438,Z2438⟩,Z3483⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3569,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z898,(R Z4837 u8 8),Z898,Z898⟩,⟨(R u91 Z1592 91),Z6474,(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨(R u121 Z2523 121),(R Z7443 u128 128),(R u121 Z2523 121),(R u121 Z2523 121)⟩⟩,⟨⟨(R u71 (R Z348 u69 69) 71),Z3756,(R u71 (R Z348 u69 69) 71),(R u71 (R Z348 u69 69) 71)⟩,⟨(R (R u85 (R Z1094 u69 69) 85) u117 117),Z5190,(R (R u85 (R Z1094 u69 69) 85) u117 117),(R (R u85 (R Z1094 u69 69) 85) u117 117)⟩,⟨(R u108 Z1846 108),Z6719,(R u108 Z1846 108),(R u108 Z1846 108)⟩,⟨(R u56 Z2815 56),Z7650,(R u56 Z2815 56),(R u56 Z2815 56)⟩⟩,⟨⟨(R u74 Z602 74),Z4080,(R u74 Z602 74),(R u74 Z602 74)⟩,⟨(R u57 (R u27 Z1269 27) 57),Z5918,(R u57 (R u27 Z1269 27) 57),(R u57 (R u27 Z1269 27) 57)⟩,⟨(R u108 (R u74 Z2158 74) 108),(R Z6861 u104 104),(R u108 (R u74 Z2158 74) 108),(R u108 (R u74 Z2158 74) 108)⟩,⟨(R u121 (R u91 Z3040 91) 121),(R Z7810 u104 104),(R u121 (R u91 Z3040 91) 121),(R u121 (R u91 Z3040 91) 121)⟩⟩,⟨⟨Z731,Z4528,Z731,Z731⟩,⟨Z1457,(R Z6264 u104 104),Z1457,Z1457⟩,⟨Z2345,Z7029,Z2345,Z2345⟩,Z3287⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3613,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z934,Z4911,Z934,Z934⟩,⟨Z1634,Z6516,Z1634,Z1634⟩,⟨(R u118 (R u116 Z2580 116) 118),Z7477,(R u118 (R u116 Z2580 116) 118),(R u118 (R u116 Z2580 116) 118)⟩⟩,⟨⟨(R u1 Z424 1),Z3805,(R u1 Z424 1),(R u1 Z424 1)⟩,⟨(R u118 Z1134 118),Z5402,(R u118 Z1134 118),(R u118 Z1134 118)⟩,⟨(R u101 Z1894 101),Z6774,(R u101 Z1894 101),(R u101 Z1894 101)⟩,⟨(R u56 (R (R Z2881 u52 52) u54 54) 56),(R Z7687 u128 128),(R u56 (R (R Z2881 u52 52) u54 54) 56),(R u56 (R (R Z2881 u52 52) u54 54) 56)⟩⟩,⟨⟨Z642,Z4216,Z642,Z642⟩,⟨(R u74 Z1350 74),Z5994,(R u74 Z1350 74),(R u74 Z1350 74)⟩,⟨(R u108 Z2251 108),Z6934,(R u108 Z2251 108),(R u108 Z2251 108)⟩,(R u121 Z3137 121)⟩,⟨⟨(R u71 Z768 71),Z4620,(R u71 Z768 71),(R u71 Z768 71)⟩,⟨Z1506,Z6310,Z1506,Z1506⟩,⟨Z2378,Z7333,Z2378,Z2378⟩,Z3373⟩⟩,⟨⟨⟨(R (R Z167 u2 2) u8 8),Z3658,(R (R Z167 u2 2) u8 8),(R (R Z167 u2 2) u8 8)⟩,⟨Z985,Z5092,Z985,Z985⟩,⟨(R u101 (R u65 Z1698 65) 101),(R Z6570 u104 104),(R u101 (R u65 Z1698 65) 101),(R u101 (R u65 Z1698 65) 101)⟩,⟨(R u116 Z2675 116),Z7517,(R u116 Z2675 116),(R u116 Z2675 116)⟩⟩,⟨⟨(R u74 Z508 74),Z3861,(R u74 Z508 74),(R u74 Z508 74)⟩,⟨(R u71 Z1184 71),Z5601,(R u71 Z1184 71),(R u71 Z1184 71)⟩,⟨(R u37 Z1972 37),(R Z6798 u104 104),(R u37 Z1972 37),(R u37 Z1972 37)⟩,⟨(R u121 Z2934 121),Z7721,(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨Z679,Z4316,Z679,Z679⟩,⟨(R u91 Z1383 91),Z6044,(R u91 Z1383 91),(R u91 Z1383 91)⟩,⟨(R u108 Z2268 108),(R Z6958 u128 128),(R u108 Z2268 108),(R u108 Z2268 108)⟩,Z3203⟩,⟨⟨(R Z803 u8 8),Z4724,(R Z803 u8 8),(R Z803 u8 8)⟩,⟨Z1529,Z6354,Z1529,Z1529⟩,⟨Z2415,(R Z7362 u104 104),Z2415,Z2415⟩,Z3443⟩⟩,⟨⟨⟨(R (R (R Z270 u2 2) u8 8) u38 38),Z3713,(R (R (R Z270 u2 2) u8 8) u38 38),(R (R (R Z270 u2 2) u8 8) u38 38)⟩,⟨Z1029,Z5132,Z1029,Z1029⟩,⟨Z1786,(R Z6621 u104 104),Z1786,Z1786⟩,⟨(R u37 Z2714 37),(R (R Z7545 u104 104) u128 128),(R u37 Z2714 37),(R u37 Z2714 37)⟩⟩,⟨⟨(R u91 Z558 91),(R Z3984 u8 8),(R u91 Z558 91),(R u91 Z558 91)⟩,⟨Z1230,Z5752,Z1230,Z1230⟩,⟨(R u121 Z2102 121),Z6834,(R u121 Z2102 121),(R u121 Z2102 121)⟩,⟨(R u57 Z2956 57),Z7761,(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨Z707,Z4444,Z707,Z707⟩,⟨(R u27 Z1403 27),Z6083,(R u27 Z1403 27),(R u27 Z1403 27)⟩,⟨(R u101 Z2304 101),(R Z6993 u104 104),(R u101 Z2304 101),(R u101 Z2304 101)⟩,(R Z3262 u128 128)⟩,⟨⟨Z825,(R Z4784 u8 8),Z825,Z825⟩,⟨Z1549,(R Z6400 u128 128),Z1549,Z1549⟩,⟨Z2445,Z7409,Z2445,Z2445⟩,Z3493⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p33578 ok33578)
